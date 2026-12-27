# 8-Pool Multi-xStocks Farm & Real Yield Barn ABI

Implemented in `programs/farm/src/` and statically linked into the Router (`programs/treasury`).

## Account Layouts (Little-Endian)

| Account | Seeds | Size | Version | Fields |
| --- | --- | ---: | :---: | --- |
| `farm` | `[b"farm"]` | `329 B` | `3` | `@0` ver, `@9` last, `@33` issued (`≤250K`), `@41` peak reward commitment, `@49` supply (`≤1M`), `@57` peak, `@65` claimed, `@73..329` 8×32B sub-pools (`total: u64`, `index: u128`, `remainder: u64`) |
| `stake` | `[b"stake", pool_id, wallet]` | `58 B` | `4` | `@0` ver, `@1` balance (`u64`), `@9` checkpoint (`u128`), `@25` unpaid (`u128`), `@41` pool_id (`u8`), `@42` staked_at (`u64`) |
| `barn` | `[b"barn"]` | `1,689 B` | `3` | `@0` ver (`3`), `@1` `total_staked` (`u64`), `@9` `last` (`u64`), `@17` `active` (`u64`), `@25..601` 8×72B per-mint state (`acc_per_share: u128`, `total_rewards: u64`, `total_claimed: u64`, `carry: u64`, `stream { start, budget, released, pending: u64 }`), `@601..1689` 8×136B UTC midnight snapshots (`day: u64`, `acc_per_share: [u128; 8]` at slot `day % 8`) |
| `barn_stake` | `[b"barn_stake", wallet]` | `265 B` | `2` | `@0` ver (`2`), `@1` `staked` (`u64`), `@9` `checkpoints` (`[u128; 8]`), `@137` `unpaid_scaled` (`[u128; 8]`) |

## Router Instruction Tags (`10–15`)

| Router Tag | Action | Data Layout | Accounts |
| :---: | --- | --- | ---: |
| `10` | Direct xStock deposit (50% fee → Barn) | `[10, pool_id: u8, gross: u64, fee_bps: u16]` (`12 B`) | `11+` |
| `11` | Withdraw full xStock + harvest `$LRWA` (Crop Growth + `<48h` 15% burn) | `[11, pool_id: u8]` (`2 B`) | `11+` |
| `12` | Atomic SOL-Zap `deposit_delta` (zero dust, reverts if `< min_gross`) | `[12, pool_id: u8, min_gross: u64, prior: u64, fee_bps: u16]` (`20 B`) | `11+` |
| `13` | Real Yield Barn stake `$LRWA` | `[13, amount: u64]` (`9 B`) | `8` |
| `14` | Real Yield Barn claim real xStock fees (pro-rata capped if vault impaired) | `[14, pool_id: u8]` (`2 B`) | `7+` |
| `15` | Real Yield Barn unstake `$LRWA` (`0` lockup, `0` fee) | `[15, amount: u64]` (`9 B`) | `7` |

Tags 10 and 12 require `fee_bps = 500` and `gross ≥ 1,000,000` raw units (`0.01` xStock; `fee = floor(gross / 20)`). Tag 11 returns the full net xStock stake (or pro-rata if the issuer shrinks the shared vault via `PermanentDelegate`). Optional trailing Token-2022 `TransferHook` accounts (up to 16, deduplicated) are supported on `10`, `11`, `12`, and `14`.

## Barn v3 Rules

- **No v1/v2 upgrade:** Barn v3 rejects v1 (`201 B`) and v2 (`1,561 B`) `barn` accounts. There is no automatic migration or in-place upgrade of funded legacy Barn accounts.
- **Fixed fee split & anti-instant capture:** When `barn.total_staked > 0`, `share = floor(fee / 2)` credits that mint's Barn stream queue and `fee - share` goes to `fee_wallet`. When `barn.total_staked == 0`, `100%` of `fee` goes to `fee_wallet`. Same-timestamp stake-and-exit captures `0`.
- **Clock & empty pause:** `advance` requires a monotonic Unix timestamp (`now >= last`, `now != 0`); handlers clamp `now.max(barn.last)`. `active` advances only while `total_staked > 0`; streams pause while empty and empty intervals create no retroactive credit.
- **Queued dust rollover:** Incoming `share` accumulates in `pending` (`queued = pending + share`). If `queued >= (left >> 4)`, `left + queued` rolls into a fresh 7-day linear term (`start = active`, `released = 0`, `pending = 0`). Otherwise `pending = queued` without extending the active stream, and promotes automatically at `min(start + WINDOW, active')` when the active stream finishes.
- **UTC midnight snapshots & APY:** `advance` updates at most eight UTC midnight `acc_per_share` snapshots in place at `601 + (day % 8) * 136`, indexing the current UTC day boundary and the seven prior completed UTC days (live accrual since the current UTC midnight stays in `acc_per_share`). Any hypothetical APY derived from these snapshots assumes daily reinvestment and an unchanged fee rate; Barn yield is not auto-compounded.

## Tests

```sh
cargo test --locked --manifest-path programs/farm/Cargo.toml --features local-fixture,integrated
```
