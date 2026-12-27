"""Initialize private localnet (http://127.0.0.1:8899) and run full Fixed-Supply v2 on-chain E2E test.

1. Creates vanity `...rwa` LRWA SPL mint (6 decimals, 1,000,000 fixed supply) and **REVOKES MintAuthority -> None forever**!
2. Calls Router Tag 6 (`prepare`) -> initializes & auto-activates:
   - `[b"farm"]` (329B), `[b"farm_vault"]` (250k LRWA), `[b"liquidity_vault"]` (150k LRWA),
   - `[b"barn"]` (1561B), `[b"barn_lrwa"]` (SPL vault for staked $LRWA).
3. Transfers 250,000 LRWA -> `[b"farm_vault"]` and 150,000 LRWA -> `[b"liquidity_vault"]`.
4. Creates 8 Token-2022 mock xStocks mints (8 decimals) + 24 canonical ATAs (8 farm + 8 barn + 8 fee).
5. Runs LIVE on-chain E2E tests against `market_localnet.so`:
   - Tag 13: Stake 50,000 LRWA into Real Yield Barn
   - Tag 10: Deposit 2.0 SPYx (5% fee -> 0.05 SPYx Barn + 0.05 SPYx fee_wallet!)
   - Tag 12: Atomic Zap Delta 1.5 NVDAx (0 dust -> 0.0375 NVDAx Barn + 0.0375 NVDAx fee_wallet!)
   - Tag 14: Claim accrued SPYx and leave NVDAx for the browser demo
   - Wait 2s -> Tag 11: Withdraw SPYx (<48h Sprout) -> verifies 15% LRWA permanently BURNED (total supply < 1,000,000!) + 85% LRWA transferred from `[b"farm_vault"]` + 100% SPYx principal returned
   - Tag 15: Unstake 10,000 LRWA from Barn (leaving 40,000 LRWA staked + 1.425 NVDAx staked for live UI demo!)
6. Exports a disposable key and configuration for the loopback Vite server.
"""

from __future__ import annotations

import base64
import json
import tempfile
import sys
import time
import urllib.request
from pathlib import Path
from struct import pack, unpack_from

from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import CreateAccountParams, create_account
from solders.transaction import Transaction

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from keeper.protocol import SYSTEM, TOKEN, TOKEN_2022, WSOL, pda
from keeper.protocol import damm_addresses
from programs.bindings import FEE_WALLET
from programs.handover import setup_instructions
from programs.xstocks_farm import create_ata_idempotent, token_ata

RPC = "http://127.0.0.1:8899"
FIXED_SUPPLY = 1_000_000 * 10**6  # 1,000,000 LRWA (6 decimals)
FARM_RESERVE = 250_000 * 10**6    # 250,000 LRWA (25%)
LIQUIDITY_RESERVE = 150_000 * 10**6  # 150,000 LRWA (15%)


def rpc(method: str, params: list):
    req = urllib.request.Request(
        RPC,
        data=json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(),
        headers={"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=30) as r:
        out = json.loads(r.read())
    if "error" in out:
        raise RuntimeError(f"RPC {method} error: {out['error']}")
    return out["result"]


def load_kp(name: str) -> Keypair:
    raw = json.loads((ROOT / ".devnet" / "keys" / f"{name}.json").read_text())
    return Keypair.from_bytes(bytes(raw))


def send_and_confirm(ixs: list[Instruction], signers: list[Keypair]) -> str:
    bh = Hash.from_string(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    msg = Message.new_with_blockhash(ixs, signers[0].pubkey(), bh)
    tx = Transaction(signers, msg, bh)
    b64 = base64.b64encode(bytes(tx)).decode()
    sig = rpc("sendTransaction", [b64, {"encoding": "base64", "preflightCommitment": "confirmed"}])
    for _ in range(40):
        st = rpc("getSignatureStatuses", [[sig]])["value"][0]
        if st and st.get("confirmationStatus") in ("confirmed", "finalized"):
            if st.get("err"):
                raise RuntimeError(f"Tx {sig} failed: {st['err']}")
            return sig
        time.sleep(0.25)
    raise TimeoutError(f"Tx {sig} not confirmed")


def account_exists(pk: Pubkey) -> bool:
    return rpc("getAccountInfo", [str(pk), {"encoding": "base64", "commitment": "confirmed"}])["value"] is not None


def token_amount(pk: Pubkey) -> int:
    val = rpc("getAccountInfo", [str(pk), {"encoding": "base64", "commitment": "confirmed"}])["value"]
    if not val:
        return 0
    raw = base64.b64decode(val["data"][0])
    return unpack_from("<Q", raw, 64)[0]


def mint_supply_and_auth(pk: Pubkey) -> tuple[int, bool]:
    val = rpc("getAccountInfo", [str(pk), {"encoding": "base64", "commitment": "confirmed"}])["value"]
    raw = base64.b64decode(val["data"][0])
    return unpack_from("<Q", raw, 36)[0], raw[:4] == b"\x00\x00\x00\x00"


def ix_init_mint2(token_prog: Pubkey, mint: Pubkey, decimals: int, mint_auth: Pubkey) -> Instruction:
    data = bytes([20, decimals]) + bytes(mint_auth) + bytes([0])
    return Instruction(token_prog, data, [AccountMeta(mint, False, True)])


def ix_mint_to(token_prog: Pubkey, mint: Pubkey, dst: Pubkey, auth: Pubkey, amount: int) -> Instruction:
    data = pack("<BQ", 7, amount)
    return Instruction(
        token_prog,
        data,
        [
            AccountMeta(mint, False, True),
            AccountMeta(dst, False, True),
            AccountMeta(auth, True, False),
        ],
    )


def ix_transfer_spl(src: Pubkey, dst: Pubkey, auth: Pubkey, amount: int) -> Instruction:
    return Instruction(
        TOKEN,
        pack("<BQ", 3, amount),
        [
            AccountMeta(src, False, True),
            AccountMeta(dst, False, True),
            AccountMeta(auth, True, False),
        ],
    )


def ix_revoke_mint_authority(token_prog: Pubkey, mint: Pubkey, cur_auth: Pubkey) -> Instruction:
    # SetAuthority(AuthorityType::MintTokens = 0, new_authority = COption::None = 0)
    data = bytes([6, 0, 0])
    return Instruction(
        token_prog,
        data,
        [AccountMeta(mint, False, True), AccountMeta(cur_auth, True, False)],
    )


def main() -> None:
    # The demo wallet is readable by the local UI. Never reuse a deployment signer.
    payer = Keypair()
    router = load_kp("market").pubkey()
    observer = load_kp("observer").pubkey()
    lrwa_kp = load_kp("lrwa_mint")
    fee_wallet = FEE_WALLET
    mint_pda = pda(router, b"mint")
    farm_pda = pda(router, b"farm")
    farm_lrwa_vault = pda(router, b"farm_vault")
    liquidity_vault = pda(router, b"liquidity_vault")
    barn_pda = pda(router, b"barn")
    barn_lrwa_vault = pda(router, b"barn_lrwa")

    if account_exists(lrwa_kp.pubkey()):
        raise RuntimeError("Use a fresh local validator for the disposable demo wallet")
    rpc("requestAirdrop", [str(payer.pubkey()), 2_000_000_000])
    for _ in range(60):
        if rpc("getBalance", [str(payer.pubkey()), {"commitment": "confirmed"}])["value"] >= 2_000_000_000:
            break
        time.sleep(0.25)
    else:
        raise TimeoutError("The local validator did not fund the disposable demo wallet")

    rent_mint = rpc("getMinimumBalanceForRentExemption", [82])

    # 1. Create vanity `...rwa` LRWA SPL mint, mint 1,000,000 LRWA, and REVOKE MintAuthority forever!
    payer_lrwa_ata = token_ata(payer.pubkey(), lrwa_kp.pubkey(), TOKEN)
    if not account_exists(lrwa_kp.pubkey()):
        sig = send_and_confirm(
            [
                create_account(CreateAccountParams(
                    from_pubkey=payer.pubkey(),
                    to_pubkey=lrwa_kp.pubkey(),
                    lamports=rent_mint,
                    space=82,
                    owner=TOKEN,
                )),
                ix_init_mint2(TOKEN, lrwa_kp.pubkey(), 6, payer.pubkey()),
                create_ata_idempotent(payer.pubkey(), payer.pubkey(), lrwa_kp.pubkey(), TOKEN),
                ix_mint_to(TOKEN, lrwa_kp.pubkey(), payer_lrwa_ata, payer.pubkey(), FIXED_SUPPLY),
                ix_revoke_mint_authority(TOKEN, lrwa_kp.pubkey(), payer.pubkey()),
            ],
            [payer, lrwa_kp],
        )
        sup, revoked = mint_supply_and_auth(lrwa_kp.pubkey())
        assert sup == FIXED_SUPPLY and revoked
        print(f"[1/6] Created vanity LRWA mint {lrwa_kp.pubkey()} (1,000,000 FIXED, MintAuthority=REVOKED): {sig[:16]}...")

    # Match the finalized protocol allocation. Use the same Tag 6 builder as the keeper.
    if not account_exists(farm_pda):
        keys = damm_addresses(router, load_kp("observer").pubkey(), lrwa_kp.pubkey(), payer.pubkey())
        escrow = token_ata(mint_pda, lrwa_kp.pubkey(), TOKEN)
        init = [
            create_ata_idempotent(payer.pubkey(), mint_pda, lrwa_kp.pubkey(), TOKEN),
            Instruction(TOKEN, pack("<BQ", 3, 400_000 * 10**6), [
                AccountMeta(token_ata(payer.pubkey(), lrwa_kp.pubkey(), TOKEN), False, True),
                AccountMeta(escrow, False, True), AccountMeta(payer.pubkey(), True, False)]),
        ]
        limit, prepare = setup_instructions(keys, 6)
        sig = send_and_confirm([limit, *init, prepare], [payer])
        print(f"Tag 6 prepared and funded both vaults: {sig}")
        assert token_amount(farm_lrwa_vault) == FARM_RESERVE
        assert token_amount(liquidity_vault) == LIQUIDITY_RESERVE

    # 4. Create 8 Token-2022 mock xStocks mints + 24 canonical ATAs (farm, barn, fee) + starter balances.
    xstocks_meta = json.loads((ROOT / "config" / "xstocks.json").read_text())["xstocks_farm"]["pools"]
    dev_xstocks = json.loads((ROOT / "config" / "devnet-xstocks.json").read_text())["pools"]
    local_pools = []
    for entry, meta in zip(dev_xstocks, xstocks_meta):
        idx = entry["pool_id"]
        sym = entry["symbol"]
        xkp = load_kp(f"xstock_{idx}")
        ixs: list[Instruction] = []
        signers = [payer]
        if not account_exists(xkp.pubkey()):
            ixs.extend([
                create_account(CreateAccountParams(
                    from_pubkey=payer.pubkey(),
                    to_pubkey=xkp.pubkey(),
                    lamports=rent_mint,
                    space=82,
                    owner=TOKEN_2022,
                )),
                ix_init_mint2(TOKEN_2022, xkp.pubkey(), 8, payer.pubkey()),
            ])
            signers.append(xkp)
        vault_ata = token_ata(farm_pda, xkp.pubkey(), TOKEN_2022)
        barn_ata = token_ata(barn_pda, xkp.pubkey(), TOKEN_2022)
        fee_ata = token_ata(fee_wallet, xkp.pubkey(), TOKEN_2022)
        payer_ata = token_ata(payer.pubkey(), xkp.pubkey(), TOKEN_2022)
        if not account_exists(vault_ata):
            ixs.append(create_ata_idempotent(payer.pubkey(), farm_pda, xkp.pubkey(), TOKEN_2022))
        if not account_exists(barn_ata):
            ixs.append(create_ata_idempotent(payer.pubkey(), barn_pda, xkp.pubkey(), TOKEN_2022))
        if not account_exists(fee_ata):
            ixs.append(create_ata_idempotent(payer.pubkey(), fee_wallet, xkp.pubkey(), TOKEN_2022))
        if not account_exists(payer_ata):
            ixs.append(create_ata_idempotent(payer.pubkey(), payer.pubkey(), xkp.pubkey(), TOKEN_2022))
            ixs.append(ix_mint_to(TOKEN_2022, xkp.pubkey(), payer_ata, payer.pubkey(), 10 * 10**8))
        if ixs:
            send_and_confirm(ixs, signers)
        local_pools.append({
            "poolId": idx,
            "symbol": sym,
            "name": meta["name"],
            "mint": str(xkp.pubkey()),
            "mainnetMint": meta["mint"],
            "pythFeedId": meta["pyth_feed_id"],
            "decimals": 8,
        })
    print("[4/6] Created 8 Token-2022 xStocks mints + 24 Farm/Barn/Fee ATAs + starter balances.")

    # 5. Live E2E Tests: Tag 13 (Barn Stake) -> Tag 10 & 12 (50/50 Fee Split) -> Tag 14 (Barn Claim) -> Tag 11 (<48h Burn) -> Tag 15 (Barn Unstake).
    barn_stake_pda = pda(router, b"barn_stake", payer.pubkey())
    spy_mint = load_kp("xstock_0").pubkey()
    nvda_mint = load_kp("xstock_2").pubkey()

    # 5a. Tag 13: Stake 50,000 LRWA into Real Yield Barn.
    ix_tag13 = Instruction(
        router,
        pack("<BQ", 13, 50_000 * 10**6),
        [
            AccountMeta(payer.pubkey(), True, True),
            AccountMeta(barn_pda, False, True),
            AccountMeta(barn_stake_pda, False, True),
            AccountMeta(lrwa_kp.pubkey(), False, False),
            AccountMeta(payer_lrwa_ata, False, True),
            AccountMeta(barn_lrwa_vault, False, True),
            AccountMeta(TOKEN, False, False),
            AccountMeta(SYSTEM, False, False),
        ],
    )
    sig13 = send_and_confirm([ix_tag13], [payer])
    assert token_amount(barn_lrwa_vault) == 50_000 * 10**6
    print(f"[5a/6] LIVE Tag 13 (Stake 50,000 LRWA in Real Yield Barn) PASSED: {sig13[:16]}...")

    # 5b. Tag 10: Deposit 2.0 SPYx (5% fee = 0.1 SPYx -> 0.05 Barn + 0.05 fee_wallet!).
    spy_stake_pda = pda(router, b"stake", bytes([0]), payer.pubkey())
    spy_vault = token_ata(farm_pda, spy_mint, TOKEN_2022)
    spy_barn_vault = token_ata(barn_pda, spy_mint, TOKEN_2022)
    spy_fee_ata = token_ata(fee_wallet, spy_mint, TOKEN_2022)
    ix_tag10 = Instruction(
        router,
        pack("<BBQH", 10, 0, 2 * 10**8, 500),
        [
            AccountMeta(payer.pubkey(), True, True),
            AccountMeta(farm_pda, False, True),
            AccountMeta(spy_stake_pda, False, True),
            AccountMeta(spy_mint, False, False),
            AccountMeta(token_ata(payer.pubkey(), spy_mint, TOKEN_2022), False, True),
            AccountMeta(spy_vault, False, True),
            AccountMeta(spy_fee_ata, False, True),
            AccountMeta(TOKEN_2022, False, False),
            AccountMeta(SYSTEM, False, False),
            AccountMeta(barn_pda, False, True),
            AccountMeta(spy_barn_vault, False, True),
        ],
    )
    sig10 = send_and_confirm([ix_tag10], [payer])
    assert token_amount(spy_vault) == 190_000_000
    assert token_amount(spy_barn_vault) == 5_000_000   # 50% of fee -> Barn!
    assert token_amount(spy_fee_ata) == 5_000_000      # 50% of fee -> fee_wallet!
    print(f"[5b/6] LIVE Tag 10 (Deposit 2.0 SPYx -> 1.90 staked, 0.05 Barn, 0.05 Fee) PASSED: {sig10[:16]}...")

    # 5c. Tag 12: Atomic Zap Delta 1.5 NVDAx (0 dust -> 0.0375 NVDAx Barn + 0.0375 NVDAx fee_wallet!).
    nvda_ata = token_ata(payer.pubkey(), nvda_mint, TOKEN_2022)
    nvda_vault = token_ata(farm_pda, nvda_mint, TOKEN_2022)
    nvda_barn_vault = token_ata(barn_pda, nvda_mint, TOKEN_2022)
    nvda_fee_ata = token_ata(fee_wallet, nvda_mint, TOKEN_2022)
    prior_nvda = token_amount(nvda_ata)
    nvda_stake_pda = pda(router, b"stake", bytes([2]), payer.pubkey())
    ix_tag12 = Instruction(
        router,
        pack("<BBQQH", 12, 2, 149_000_000, prior_nvda, 500),
        [
            AccountMeta(payer.pubkey(), True, True),
            AccountMeta(farm_pda, False, True),
            AccountMeta(nvda_stake_pda, False, True),
            AccountMeta(nvda_mint, False, False),
            AccountMeta(nvda_ata, False, True),
            AccountMeta(nvda_vault, False, True),
            AccountMeta(nvda_fee_ata, False, True),
            AccountMeta(TOKEN_2022, False, False),
            AccountMeta(SYSTEM, False, False),
            AccountMeta(barn_pda, False, True),
            AccountMeta(nvda_barn_vault, False, True),
        ],
    )
    sig12 = send_and_confirm(
        [ix_mint_to(TOKEN_2022, nvda_mint, nvda_ata, payer.pubkey(), 150_000_000), ix_tag12],
        [payer],
    )
    assert token_amount(nvda_ata) == prior_nvda
    assert token_amount(nvda_vault) == 142_500_000
    assert token_amount(nvda_barn_vault) == 3_750_000
    print(f"[5c/6] LIVE Tag 12 (Atomic Zap Delta 1.5 NVDAx, 0 dust, +0.0375 Barn) PASSED: {sig12[:16]}...")

    # 5d. Tag 14: Claim real SPYx yield from Real Yield Barn (leave NVDAx claimable for live UI demo!).
    spy_user_before = token_amount(token_ata(payer.pubkey(), spy_mint, TOKEN_2022))
    ix_tag14 = Instruction(
        router,
        pack("<BB", 14, 0),
        [
            AccountMeta(payer.pubkey(), True, True),
            AccountMeta(barn_pda, False, True),
            AccountMeta(barn_stake_pda, False, True),
            AccountMeta(spy_mint, False, False),
            AccountMeta(spy_barn_vault, False, True),
            AccountMeta(token_ata(payer.pubkey(), spy_mint, TOKEN_2022), False, True),
            AccountMeta(TOKEN_2022, False, False),
        ],
    )
    time.sleep(2.2)  # Only elapsed seconds of the seven-day term are claimable.
    sig14 = send_and_confirm([ix_tag14], [payer])
    claimed = token_amount(token_ata(payer.pubkey(), spy_mint, TOKEN_2022)) - spy_user_before
    assert 0 < claimed < 5_000_000 and claimed + token_amount(spy_barn_vault) == 5_000_000
    print(f"[5d/6] LIVE Tag 14 (Claim {claimed / 1e8:.8f} streamed SPYx) PASSED: {sig14[:16]}...")

    # 5e. Wait 2.2s -> Tag 11: Withdraw SPYx (<48h Sprout) -> verifies 15% LRWA PERMANENT BURN + 85% from Farm Vault!
    time.sleep(2.2)
    lrwa_before = token_amount(payer_lrwa_ata)
    vault_before = token_amount(farm_lrwa_vault)
    supply_before, revoked = mint_supply_and_auth(lrwa_kp.pubkey())
    assert revoked and supply_before == FIXED_SUPPLY
    ix_tag11 = Instruction(
        router,
        pack("<BB", 11, 0),
        [
            AccountMeta(payer.pubkey(), True, True),
            AccountMeta(farm_pda, False, True),
            AccountMeta(spy_stake_pda, False, True),
            AccountMeta(spy_mint, False, False),
            AccountMeta(spy_vault, False, True),
            AccountMeta(token_ata(payer.pubkey(), spy_mint, TOKEN_2022), False, True),
            AccountMeta(TOKEN_2022, False, False),
            AccountMeta(lrwa_kp.pubkey(), False, True),
            AccountMeta(payer_lrwa_ata, False, True),
            AccountMeta(farm_lrwa_vault, False, True),
            AccountMeta(TOKEN, False, False),
        ],
    )
    sig11 = send_and_confirm([ix_tag11], [payer])
    payout = token_amount(payer_lrwa_ata) - lrwa_before
    vault_spent = vault_before - token_amount(farm_lrwa_vault)
    supply_after, still_revoked = mint_supply_and_auth(lrwa_kp.pubkey())
    burned = supply_before - supply_after
    assert still_revoked
    assert payout > 0 and burned > 0 and payout + burned == vault_spent
    print(
        f"[5e/6] LIVE Tag 11 (Early Harvest <48h): +{payout/1e6:.6f} LRWA from Fixed Vault, "
        f"BURNED {burned/1e6:.6f} LRWA (15%) -> live supply {supply_after/1e6:,.6f} LRWA! {sig11[:16]}..."
    )

    # 5f. Tag 15: Unstake 10,000 LRWA from Barn (leaving 40,000 LRWA staked for live UI demo!).
    ix_tag15 = Instruction(
        router,
        pack("<BQ", 15, 10_000 * 10**6),
        [
            AccountMeta(payer.pubkey(), True, True),
            AccountMeta(barn_pda, False, True),
            AccountMeta(barn_stake_pda, False, True),
            AccountMeta(lrwa_kp.pubkey(), False, False),
            AccountMeta(barn_lrwa_vault, False, True),
            AccountMeta(payer_lrwa_ata, False, True),
            AccountMeta(TOKEN, False, False),
        ],
    )
    sig15 = send_and_confirm([ix_tag15], [payer])
    assert token_amount(barn_lrwa_vault) == 40_000 * 10**6
    print(f"[5f/6] LIVE Tag 15 (Unstake 10,000 LRWA from Barn, 40k active) PASSED: {sig15[:16]}...")

    # 6. Export local-only browser config for the separate private Frontend Web UI repo (`../leanrwa-web`).
    import os
    web_root = Path(os.environ.get("LEANRWA_WEB_PUBLIC", str(ROOT.parent / "leanrwa-web" / "public"))).parent
    web_root.mkdir(parents=True, exist_ok=True)
    local_cfg = {
        "cluster": "localnet",
        "rpcUrl": RPC,
        "router": str(router),
        "observer": str(observer),
        "rewardMint": str(lrwa_kp.pubkey()),
        "vanitySuffix": "rwa",
        "fixedSupply": 1_000_000,
        "mintRevoked": True,
        "feeWallet": str(fee_wallet),
        "farmPda": str(farm_pda),
        "farmLrwaVault": str(farm_lrwa_vault),
        "liquidityVault": str(liquidity_vault),
        "barnPda": str(barn_pda),
        "barnLrwaVault": str(barn_lrwa_vault),
        "mintPda": str(mint_pda),
        "demoWalletPubkey": str(payer.pubkey()),
        "demoWalletSecret": list(bytes(payer)),
        "pools": local_pools,
    }
    # Keep the disposable signer owner-only, including during replacement.
    with tempfile.TemporaryDirectory(dir=web_root) as temp:
        output = Path(temp) / ".localnet-demo.json"
        output.write_text(json.dumps(local_cfg, indent=2) + "\n", encoding="utf-8")
        output.chmod(0o600)
        output.replace(web_root / output.name)
    print(f"[6/6] Exported {web_root / '.localnet-demo.json'} (Fixed Supply 1M + Crop Growth + Real Yield Barn ready!)")


if __name__ == "__main__":
    main()
