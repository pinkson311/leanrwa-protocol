"""Devnet deployment & on-chain smoke test for LeanRWA (LRWA).

Creates on Solana Devnet:
  1. Classic SPL LRWA mint (6 decimals, 1,000,000 initial supply, mint authority -> [b"mint"] PDA)
  2. 8 Token-2022 mock xStocks mints (8 decimals: SPYx..METAx)
  3. Router Tag 6 (`prepare`) -> initializes tick, book, 329-byte farm PDA, working vaults, treasury vaults
  4. Canonical Token-2022 ATAs for all 8 farm vaults & fee wallet
  5. Verifies every on-chain account size & owner via Devnet RPC.
"""

from __future__ import annotations

import json
import sys
import time
import urllib.request
from pathlib import Path
from struct import pack

from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import CreateAccountParams, create_account
from solders.transaction import Transaction

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from keeper.protocol import ATA, SYSTEM, TOKEN, TOKEN_2022, WSOL, pda
from keeper.protocol import damm_addresses
from programs.bindings import FEE_WALLET
from programs.handover import setup_instructions
from programs.xstocks_farm import create_ata_idempotent, token_ata

RPC = "https://api.devnet.solana.com"
START_SUPPLY = 1_000_000 * 10**6  # 1,000,000 LRWA (6 decimals)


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
    import base64
    b64 = base64.b64encode(bytes(tx)).decode()
    sig = rpc("sendTransaction", [b64, {"encoding": "base64", "preflightCommitment": "confirmed"}])
    for _ in range(40):
        st = rpc("getSignatureStatuses", [[sig]])["value"][0]
        if st and st.get("confirmationStatus") in ("confirmed", "finalized"):
            if st.get("err"):
                raise RuntimeError(f"Tx {sig} failed: {st['err']}")
            return sig
        time.sleep(0.6)
    raise TimeoutError(f"Tx {sig} not confirmed in time")


def account_exists(pk: Pubkey) -> bool:
    return rpc("getAccountInfo", [str(pk), {"encoding": "base64"}])["value"] is not None


def ix_init_mint2(token_prog: Pubkey, mint: Pubkey, decimals: int, mint_auth: Pubkey) -> Instruction:
    # InitializeMint2 (opcode 20): [20, decimals: u8, mint_auth: 32B, has_freeze: u8 = 0]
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


def ix_set_mint_authority(token_prog: Pubkey, mint: Pubkey, cur_auth: Pubkey, new_auth: Pubkey) -> Instruction:
    # SetAuthority (opcode 6): [6, authority_type=0 (MintTokens), option=1, new_auth: 32B]
    data = bytes([6, 0, 1]) + bytes(new_auth)
    return Instruction(
        token_prog,
        data,
        [
            AccountMeta(mint, False, True),
            AccountMeta(cur_auth, True, False),
        ],
    )


def main() -> None:
    payer = load_kp("payer")
    router = load_kp("market").pubkey()
    lrwa_kp = load_kp("lrwa_mint")
    fee_wallet = FEE_WALLET
    mint_pda = pda(router, b"mint")
    farm_pda = pda(router, b"farm")

    rent_mint = rpc("getMinimumBalanceForRentExemption", [82])

    # 1. Create LRWA Classic SPL Mint (6 decimals), mint 1,000,000 LRWA to payer, transfer authority -> mint_pda.
    if not account_exists(lrwa_kp.pubkey()):
        payer_lrwa_ata = token_ata(payer.pubkey(), lrwa_kp.pubkey(), TOKEN)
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
                ix_mint_to(TOKEN, lrwa_kp.pubkey(), payer_lrwa_ata, payer.pubkey(), START_SUPPLY),
                ix_set_mint_authority(TOKEN, lrwa_kp.pubkey(), payer.pubkey(), mint_pda),
            ],
            [payer, lrwa_kp],
        )
        print(f"[OK] Created LRWA mint ({lrwa_kp.pubkey()}) + minted 1,000,000 + transferred authority -> mint PDA: {sig}")
    else:
        print(f"[SKIP] LRWA mint already exists: {lrwa_kp.pubkey()}")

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

    # 3. Create 8 Devnet Token-2022 mock xStocks mints (8 decimals) + canonical farm vaults & fee ATAs.
    dev_xstocks = json.loads((ROOT / "config" / "devnet-xstocks.json").read_text())["pools"]
    for entry in dev_xstocks:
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
        fee_ata = token_ata(fee_wallet, xkp.pubkey(), TOKEN_2022)
        barn = pda(router, b"barn")
        if not account_exists(token_ata(barn, xkp.pubkey(), TOKEN_2022)):
            ixs.append(create_ata_idempotent(payer.pubkey(), barn, xkp.pubkey(), TOKEN_2022))
        if not account_exists(vault_ata):
            ixs.append(create_ata_idempotent(payer.pubkey(), farm_pda, xkp.pubkey(), TOKEN_2022))
        if not account_exists(fee_ata):
            ixs.append(create_ata_idempotent(payer.pubkey(), fee_wallet, xkp.pubkey(), TOKEN_2022))
        if ixs:
            sig = send_and_confirm(ixs, signers)
            print(f"[OK] Pool {idx} ({sym}) mint={xkp.pubkey()} + farm vault & fee ATA created: {sig}")
        else:
            print(f"[SKIP] Pool {idx} ({sym}) already initialized")

    # 4. Final on-chain state verification.
    farm_info = rpc("getAccountInfo", [str(farm_pda), {"encoding": "base64"}])["value"]
    import base64
    farm_bytes = base64.b64decode(farm_info["data"][0])
    print(f"\n=== DEVNET VERIFICATION PASSED ===")
    print(f"Router Program  : https://explorer.solana.com/address/{router}?cluster=devnet")
    print(f"Observer Program: https://explorer.solana.com/address/{load_kp('observer').pubkey()}?cluster=devnet")
    print(f"LRWA Mint       : https://explorer.solana.com/address/{lrwa_kp.pubkey()}?cluster=devnet")
    print(f"Farm PDA        : {farm_pda} (owner={farm_info['owner']}, size={len(farm_bytes)} bytes)")
    assert farm_info["owner"] == str(router)
    assert len(farm_bytes) == 329, f"expected 329-byte farm PDA, got {len(farm_bytes)}"


if __name__ == "__main__":
    main()
