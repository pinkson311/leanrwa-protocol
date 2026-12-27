"""Offline instruction builders for Fixed-Supply 8-Pool Multi-xStocks Farm + Real Yield Barn.

Supports:
  - Creating canonical Token-2022 ATAs for all 8 `[b"farm"]` vaults, 8 `[b"barn"]` vaults,
    and 8 fixed fee-wallet ATAs across SPYx..METAx.
  - Router Tag 10: Direct xStock deposit (`[10, pool_id, gross, fee_bps]`, 11 accts, 50% fee -> Barn).
  - Router Tag 11: Full xStock withdrawal + Fixed-Vault LRWA harvest with Crop Growth & <48h burn (11 accts).
  - Router Tag 12: Atomic SOL-Zap deposit delta (`[12, pool_id, min_gross, prior, fee_bps]`, 11 accts).
  - Router Tag 13: Real Yield Barn stake `$LRWA` (`[13, amount: u64]`, 8 accts).
  - Router Tag 14: Real Yield Barn claim real `xStock` yield (`[14, pool_id: u8]`, 7 accts).
  - Router Tag 15: Real Yield Barn unstake `$LRWA` (`[15, amount: u64]`, 7 accts).
"""

from __future__ import annotations

import argparse
from struct import pack
import sys
from pathlib import Path

from solders.instruction import AccountMeta, Instruction
from solders.pubkey import Pubkey

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from keeper.protocol import ATA, SYSTEM, TOKEN, TOKEN_2022, pda
from programs.bindings import FEE_WALLET

XSTOCK_DECIMALS = 8
LRWA_DECIMALS = 6
XSTOCK_POOLS = (
    ("SPYx", Pubkey.from_string("XsoCS1TfEyfFhfvj8EtZ528L3CaKBDBRqRapnBbDF2W")),
    ("QQQx", Pubkey.from_string("Xs8S1uUs1zvS2p7iwtsG3b6fkhpvmwz4GYU3gWAmWHZ")),
    ("NVDAx", Pubkey.from_string("Xsc9qvGR1efVDFGLrVsmkzv3qi45LTBjeUKSPmx9qEh")),
    ("TSLAx", Pubkey.from_string("XsDoVfqeBukxuZHWhdvWHBhgEHjGNst4MLodqsJHzoB")),
    ("GOOGLx", Pubkey.from_string("XsCPL9dNWBMvFtTmwcCA5v3xWPSMEBCszbQdiLLq6aN")),
    ("GLDx", Pubkey.from_string("Xsv9hRk1z5ystj9MhnA7Lq4vjSsLwzL2nxrwmwtD3re")),
    ("COINx", Pubkey.from_string("Xs7ZdzSHLU9ftNJsii5fCeJhoRWSC32SQGzGQtePxNu")),
    ("METAx", Pubkey.from_string("Xsa62P5mvPszXL1krVUnU5ar38bBSVcWAB6fmPCo5Zu")),
)
POOL_BY_SYMBOL = {sym.upper(): idx for idx, (sym, _) in enumerate(XSTOCK_POOLS)}

JITO_DONT_FRONT = Pubkey.from_string("jitodontfront111111111111111111111111111111")

ZAP_PRESETS: dict[str, tuple[str, ...]] = {
    "single_spy": ("SPYx",),
    "single_nvda": ("NVDAx",),
    "pair_core": ("SPYx", "GLDx"),
    "pair_ai": ("NVDAx", "TSLAx"),
    "trio_flagship": ("SPYx", "NVDAx", "TSLAx"),
    "basket5_rwa": ("SPYx", "NVDAx", "TSLAx", "GOOGLx", "GLDx"),
}


def resolve_pool(pool: int | str) -> tuple[int, str, Pubkey]:
    if isinstance(pool, int):
        if not 0 <= pool < len(XSTOCK_POOLS):
            raise ValueError(f"pool_id out of range: {pool}")
        sym, mint = XSTOCK_POOLS[pool]
        return pool, sym, mint
    key = pool.strip()
    if key.isdigit():
        return resolve_pool(int(key))
    upper = key.upper()
    if upper not in POOL_BY_SYMBOL:
        valid = ", ".join(sym for sym, _ in XSTOCK_POOLS)
        raise ValueError(f"unknown xStock pool: {pool!r} (expected {valid}, or 0..{len(XSTOCK_POOLS) - 1})")
    idx = POOL_BY_SYMBOL[upper]
    sym, mint = XSTOCK_POOLS[idx]
    return idx, sym, mint


def token_ata(owner: Pubkey, mint: Pubkey, token_program: Pubkey = TOKEN_2022) -> Pubkey:
    return pda(ATA, owner, token_program, mint)


def farm_addresses(
    router: Pubkey,
    reward_mint: Pubkey,
    fee_wallet: Pubkey,
    pool: int | str,
    wallet: Pubkey | None = None,
) -> dict[str, Pubkey]:
    pool_id, _, xstock_mint = resolve_pool(pool)
    farm_pda = pda(router, b"farm")
    farm_lrwa_vault = pda(router, b"farm_vault")
    liquidity_vault = pda(router, b"liquidity_vault")
    barn_pda = pda(router, b"barn")
    barn_lrwa_vault = pda(router, b"barn_lrwa")
    mint_pda = pda(router, b"mint")
    out = {
        "router": router,
        "farm": farm_pda,
        "farm_lrwa_vault": farm_lrwa_vault,
        "liquidity_vault": liquidity_vault,
        "barn": barn_pda,
        "barn_lrwa_vault": barn_lrwa_vault,
        "mint_pda": mint_pda,
        "reward_mint": reward_mint,
        "fee_wallet": fee_wallet,
        "xstock_mint": xstock_mint,
        "farm_vault": token_ata(farm_pda, xstock_mint, TOKEN_2022),
        "barn_xstock_vault": token_ata(barn_pda, xstock_mint, TOKEN_2022),
        "fee_ata": token_ata(fee_wallet, xstock_mint, TOKEN_2022),
    }
    if wallet is not None:
        out["wallet"] = wallet
        out["stake"] = pda(router, b"stake", bytes([pool_id]), wallet)
        out["barn_stake"] = pda(router, b"barn_stake", wallet)
        out["user_xstock_ata"] = token_ata(wallet, xstock_mint, TOKEN_2022)
        out["user_reward_ata"] = token_ata(wallet, reward_mint, TOKEN)
    return out


def create_ata_idempotent(
    payer: Pubkey,
    owner: Pubkey,
    mint: Pubkey,
    token_program: Pubkey = TOKEN_2022,
) -> Instruction:
    ata = token_ata(owner, mint, token_program)
    return Instruction(
        ATA,
        bytes([1]),
        [
            AccountMeta(payer, True, True),
            AccountMeta(ata, False, True),
            AccountMeta(owner, False, False),
            AccountMeta(mint, False, False),
            AccountMeta(SYSTEM, False, False),
            AccountMeta(token_program, False, False),
        ],
    )


def init_vault_instructions(
    router: Pubkey,
    fee_wallet: Pubkey,
    payer: Pubkey,
    pools: tuple[int | str, ...] | None = None,
) -> list[Instruction]:
    """Create canonical Token-2022 ATAs for farm vaults, Barn vaults, and fee wallet."""
    farm_pda = pda(router, b"farm")
    barn_pda = pda(router, b"barn")
    selected = [resolve_pool(p)[2] for p in pools] if pools is not None else [m for _, m in XSTOCK_POOLS]
    ixs: list[Instruction] = []
    for xstock_mint in selected:
        ixs.append(create_ata_idempotent(payer, farm_pda, xstock_mint, TOKEN_2022))
        ixs.append(create_ata_idempotent(payer, barn_pda, xstock_mint, TOKEN_2022))
        ixs.append(create_ata_idempotent(payer, fee_wallet, xstock_mint, TOKEN_2022))
    return ixs


def _deposit_accounts(a: dict[str, Pubkey]) -> list[AccountMeta]:
    return [
        AccountMeta(a["wallet"], True, True),
        AccountMeta(a["farm"], False, True),
        AccountMeta(a["stake"], False, True),
        AccountMeta(a["xstock_mint"], False, False),
        AccountMeta(a["user_xstock_ata"], False, True),
        AccountMeta(a["farm_vault"], False, True),
        AccountMeta(a["fee_ata"], False, True),
        AccountMeta(TOKEN_2022, False, False),
        AccountMeta(SYSTEM, False, False),
        AccountMeta(a["barn"], False, True),
        AccountMeta(a["barn_xstock_vault"], False, True),
    ]


def deposit_instruction(
    router: Pubkey,
    reward_mint: Pubkey,
    fee_wallet: Pubkey,
    wallet: Pubkey,
    pool: int | str,
    gross_raw: int,
    fee_bps: int = 500,
) -> Instruction:
    """Build Router Tag 10 instruction for direct xStock deposit (11 accounts)."""
    pool_id, _, _ = resolve_pool(pool)
    if gross_raw < 1_000_000 or gross_raw >= 1 << 64:
        raise ValueError("gross_raw must be a u64 of at least 1_000_000 units (0.01 xStock)")
    if fee_bps != 500:
        raise ValueError("fixed deposit fee is 500 bps")
    a = farm_addresses(router, reward_mint, fee_wallet, pool_id, wallet)
    data = pack("<BBQH", 10, pool_id, gross_raw, fee_bps)
    return Instruction(router, data, _deposit_accounts(a))


def deposit_delta_instruction(
    router: Pubkey,
    reward_mint: Pubkey,
    fee_wallet: Pubkey,
    wallet: Pubkey,
    pool: int | str,
    min_gross_raw: int,
    prior_balance_raw: int = 0,
    fee_bps: int = 500,
) -> Instruction:
    """Build Router Tag 12 instruction for zero-dust atomic SOL-Zap deposits (11 accounts)."""
    pool_id, _, _ = resolve_pool(pool)
    if min_gross_raw <= 0 or min_gross_raw >= 1 << 64:
        raise ValueError("min_gross_raw must be a positive u64")
    if prior_balance_raw < 0 or prior_balance_raw >= 1 << 64:
        raise ValueError("prior_balance_raw must be a u64")
    if fee_bps != 500:
        raise ValueError("fixed deposit fee is 500 bps")
    a = farm_addresses(router, reward_mint, fee_wallet, pool_id, wallet)
    data = pack("<BBQQH", 12, pool_id, min_gross_raw, prior_balance_raw, fee_bps)
    return Instruction(router, data, _deposit_accounts(a))


def withdraw_instruction(
    router: Pubkey,
    reward_mint: Pubkey,
    fee_wallet: Pubkey,
    wallet: Pubkey,
    pool: int | str,
) -> Instruction:
    """Build Router Tag 11 instruction to withdraw full xStock + harvest Fixed-Vault LRWA."""
    pool_id, _, _ = resolve_pool(pool)
    a = farm_addresses(router, reward_mint, fee_wallet, pool_id, wallet)
    data = pack("<BB", 11, pool_id)
    accounts = [
        AccountMeta(a["wallet"], True, True),
        AccountMeta(a["farm"], False, True),
        AccountMeta(a["stake"], False, True),
        AccountMeta(a["xstock_mint"], False, False),
        AccountMeta(a["farm_vault"], False, True),
        AccountMeta(a["user_xstock_ata"], False, True),
        AccountMeta(TOKEN_2022, False, False),
        AccountMeta(a["reward_mint"], False, True),
        AccountMeta(a["user_reward_ata"], False, True),
        AccountMeta(a["farm_lrwa_vault"], False, True),
        AccountMeta(TOKEN, False, False),
    ]
    return Instruction(router, data, accounts)


def barn_stake_instruction(
    router: Pubkey,
    reward_mint: Pubkey,
    fee_wallet: Pubkey,
    wallet: Pubkey,
    amount_raw: int,
) -> Instruction:
    """Build Router Tag 13: Stake $LRWA in the Real Yield Barn (8 accounts)."""
    if amount_raw <= 0 or amount_raw >= 1 << 64:
        raise ValueError("amount_raw must be a positive u64")
    a = farm_addresses(router, reward_mint, fee_wallet, 0, wallet)
    return Instruction(
        router,
        pack("<BQ", 13, amount_raw),
        [
            AccountMeta(a["wallet"], True, True),
            AccountMeta(a["barn"], False, True),
            AccountMeta(a["barn_stake"], False, True),
            AccountMeta(a["reward_mint"], False, False),
            AccountMeta(a["user_reward_ata"], False, True),
            AccountMeta(a["barn_lrwa_vault"], False, True),
            AccountMeta(TOKEN, False, False),
            AccountMeta(SYSTEM, False, False),
        ],
    )


def barn_claim_instruction(
    router: Pubkey,
    reward_mint: Pubkey,
    fee_wallet: Pubkey,
    wallet: Pubkey,
    pool: int | str,
) -> Instruction:
    """Build Router Tag 14: Claim accrued real xStock fees from the Barn (7 accounts)."""
    pool_id, _, _ = resolve_pool(pool)
    a = farm_addresses(router, reward_mint, fee_wallet, pool_id, wallet)
    return Instruction(
        router,
        pack("<BB", 14, pool_id),
        [
            AccountMeta(a["wallet"], True, True),
            AccountMeta(a["barn"], False, True),
            AccountMeta(a["barn_stake"], False, True),
            AccountMeta(a["xstock_mint"], False, False),
            AccountMeta(a["barn_xstock_vault"], False, True),
            AccountMeta(a["user_xstock_ata"], False, True),
            AccountMeta(TOKEN_2022, False, False),
        ],
    )


def barn_unstake_instruction(
    router: Pubkey,
    reward_mint: Pubkey,
    fee_wallet: Pubkey,
    wallet: Pubkey,
    amount_raw: int,
) -> Instruction:
    """Build Router Tag 15: Unstake $LRWA from the Real Yield Barn (7 accounts)."""
    if amount_raw <= 0 or amount_raw >= 1 << 64:
        raise ValueError("amount_raw must be a positive u64")
    a = farm_addresses(router, reward_mint, fee_wallet, 0, wallet)
    return Instruction(
        router,
        pack("<BQ", 15, amount_raw),
        [
            AccountMeta(a["wallet"], True, True),
            AccountMeta(a["barn"], False, True),
            AccountMeta(a["barn_stake"], False, True),
            AccountMeta(a["reward_mint"], False, False),
            AccountMeta(a["barn_lrwa_vault"], False, True),
            AccountMeta(a["user_reward_ata"], False, True),
            AccountMeta(TOKEN, False, False),
        ],
    )


def split_sol_basket(total_lamports: int, pools: tuple[int | str, ...] | list[int | str]) -> list[tuple[int, str, Pubkey, int]]:
    """Split a SOL deposit equally across 1..=5 target xStocks pools (1 Jito Bundle)."""
    if not 1 <= len(pools) <= 5:
        raise ValueError("an atomic Jito bundle supports 1 to 5 xStocks legs")
    if total_lamports < len(pools):
        raise ValueError("total_lamports too small to split across selected pools")
    resolved = [resolve_pool(p) for p in pools]
    if len({pid for pid, _, _ in resolved}) != len(resolved):
        raise ValueError("duplicate pools in basket")
    base = total_lamports // len(resolved)
    rem = total_lamports % len(resolved)
    return [
        (pid, sym, mint, base + (1 if i < rem else 0))
        for i, (pid, sym, mint) in enumerate(resolved)
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description="Inspect derived 8-pool Multi-xStocks farm & Barn PDAs.")
    parser.add_argument("--router", required=True, help="Router program pubkey")
    parser.add_argument("--reward-mint", required=True, help="LRWA reward mint pubkey")
    parser.add_argument("--fee-wallet", default=str(FEE_WALLET), choices=[str(FEE_WALLET)], help="Fixed LeanRWA recipient")
    parser.add_argument("--wallet", help="Optional staker wallet pubkey")
    args = parser.parse_args()

    router = Pubkey.from_string(args.router)
    reward_mint = Pubkey.from_string(args.reward_mint)
    fee_wallet = Pubkey.from_string(args.fee_wallet)
    wallet = Pubkey.from_string(args.wallet) if args.wallet else None

    for pool_id, (sym, _) in enumerate(XSTOCK_POOLS):
        addrs = farm_addresses(router, reward_mint, fee_wallet, pool_id, wallet)
        print(f"=== Pool {pool_id}: {sym} ===")
        for k, v in addrs.items():
            print(f"  {k:18s}: {v}")


if __name__ == "__main__":
    main()
