# LeanRWA Protocol Specification

This document describes the on-chain rules, invariants, and instruction flows of the **LeanRWA (`$LRWA`)** Solana programs (`programs/treasury`, `programs/farm`, and `programs/observation`).

## 1. Fixed-Supply Invariant (`1,000,000 LRWA`, Mint Revoked)

- Genesis mints exactly **`1,000,000,000,000`** base units (`1,000,000 LRWA`, `6` decimals) using a classic SPL Token mint (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`).
- [Lean Launch](https://github.com/Lean-Client/lean-launch/blob/main/web/INTERFACE.md) mode 1 hands mint authority to the Router mint PDA. Tag 6 revokes that authority, accepts an already sealed mint, and rejects any other mint authority or active freeze authority.
- `validate_mints()` in `programs/treasury/src/lib.rs` and `validate_fixed_lrwa_mint()` in `programs/farm/src/fixture.rs` assert `mint_data[0..4] == [0; 4]` and `mint_data[46..50] == [0; 4]` when validating the sealed mint. Supply can only stay constant or decrease via permanent SPL `Burn`.

## 2. Genesis Allocation & Vault Custody (`Tag 6 prepare`)

The handover client and mainnet `original_nft` check enforce Lean Launch Instant DAMM v2 (`5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq`), `25–45 SOL` soft/hard cap, 24h pro-rata fill, `0%` team token allocation, `95%` SOL into LP, the exact DAMM v2 fee schedule (quote-only wSOL, `50%` cliff, `10×60s` periods, `48M` reduction, dynamic fee bounds, zeroed bytes `676..708`), and the `350K` contributors / `250K` LP (opening spot **+33% above presale**) / `400K` protocol split. Tag 6 takes 18 accounts including the mint PDA’s writable LRWA associated token account, accepts `before >= 400,000 LRWA` and SPL-burns any donated surplus via the `[b"mint"]` PDA so `issuer_x == 0`, and transfers `250K` and `150K` atomically with mint revocation. Failure rolls back both transfers and authority changes. The production farm remains inactive until Tag 3 binds the finalized LP receipt, setting `farm.last = now + 86,400` (`FARM_WARMUP_SECS`) and committing `RateState` at `now.max(pool_activation + 86,400)`. See [account order](../programs/handover.py).

| Vault / PDA | Seeds | Owner | Purpose |
| --- | --- | --- | --- |
| `farm` | `[b"farm"]` | Router | 329-byte 8-pool ledger (`version = 3`) |
| `farm_vault` | `[b"farm_vault"]` | SPL Token (`owner = farm`) | Holds `250,000 LRWA` fixed farming reserve |
| `liquidity_vault` | `[b"liquidity_vault"]` | SPL Token (`owner = mint`) | Holds `150,000 LRWA` elastic expansion reserve |
| `barn` | `[b"barn"]` | Router | 1,689-byte Real Yield Barn v3 stream ledger & 8-slot UTC midnight ring buffer (`version = 3`) |
| `barn_lrwa` | `[b"barn_lrwa"]` | SPL Token (`owner = barn`) | Holds staked `$LRWA` principal |
| `tick` | `[b"tick"]` | Router | 34-byte DAMM settlement clock & dust state |
| `book` | `[b"book"]` | Router | 65-byte Treasury sale & buyback budget state |

## 3. Multi-xStocks Farming & Crop Growth

- Eight equal-weight Token-2022 sub-pools (`SPYx`, `QQQx`, `NVDAx`, `TSLAx`, `GOOGLx`, `GLDx`, `COINx`, `METAx`, all `8` decimals) live inside the single 329-byte `farm` PDA.
- Tier 0 base emission is **`1,200 LRWA/day`** (`150 LRWA/day` per active pool). Unused pools accrue zero emissions.
- Peak commitment thresholds sit at `125,000`, `187,500`, `218,750`, … (half of remaining `250,000 LRWA` vault).
- Each `stake` PDA (`[b"stake", pool_id, wallet]`, `58` bytes, `version = 4`) stores a stake-weighted `staked_at` Unix timestamp at offset `42..50`:
  - `< 48h` (**Sprout**): `1.0×` base reward, **15% of earned `$LRWA` permanently burned** from `[b"farm_vault"]`.
  - `48h–72h` (**Seedling**): `1.0×`, `0%` burn.
  - `3d–10d` (**Growing**): `1.5×` reward (capped by `farm_vault` balance).
  - `≥ 11d` (**Golden Harvest**): `2.0×` reward (capped by `farm_vault` balance; up to `2,400 LRWA/day` / `300/plot` at Tier 0).
- The budget commits `claimed + 2 × (issued − claimed)`, where claimed includes burns. Tiers use the highest commitment reached, stored at bytes 41–48. A harvest settles the base, charges the actual payout and burn, and releases any unused bonus without reversing a halving. At least one base unit stays in a fully funded vault. Check all outstanding liabilities before migrating any legacy ledger.
- Staked xStock principal is always returned `100%` intact with zero exit fee.

Both deposit tags require 500 bps on chain. The fee is `floor(gross / 20)` in raw xStock units. The minimum gross is `1,000,000` raw units (`0.01` xStock) to deter dust sniping. During the 24-hour farm warmup (`now < farm.last`), deposits succeed with `weighted_staked_at` anchored at `now.max(farm.last)` and accrue `0` LRWA until `farm.last`. Tag 11 returns the full net stake (or pro-rata only if issuer `PermanentDelegate` reduces the shared vault below tracked deposits), and optional trailing Token-2022 `TransferHook` accounts (capped at 16, deduplicated) are forwarded cleanly for `Tag 10/11/12/14`. Only LRWA rewards are subject to the early burn.

## 4. Real Yield Barn v3 (`Tags 13, 14, 15`)

- **v3 layout & compatibility:** `[b"barn"]` is `1,689` bytes (`version = 3`: `total_staked`, `last`, `active`, 8×72B per-mint `acc_per_share`/`total_rewards`/`total_claimed`/`carry`/streams with `pending`, and 8×136B UTC midnight snapshots) and `[b"barn_stake", wallet]` is `265` bytes (`version = 2`: `staked`, `checkpoints`, `unpaid_scaled`). v1 (`201`-byte) and v2 (`1,561`-byte) `barn` accounts are rejected; there is no automatic migration or in-place upgrade.
- **Fixed fee rules:** On every farm deposit (`Tag 10` or `Tag 12`, fixed `500 bps`, `gross ≥ 1,000,000` raw units, `fee = floor(gross / 20)`), when `barn.total_staked > 0`, `share = floor(fee / 2)` credits the Barn and `fee - share` transfers to `fee_wallet`'s canonical ATA. When `barn.total_staked == 0`, `100%` of the fee transfers to `fee_wallet` so zero funds are stranded.
- **Anti-instant capture & queued dust rollover:** Incoming positive `share` accumulates in `pending` (`queued = pending + share`). Only when `queued >= (left >> 4)` (1/16 of unreleased active balance) does that mint roll `left + queued` into a fresh 7-day (`604,800s`) linear stream (`start = active`, `released = 0`, `pending = 0`). Smaller dust fees stay queued in `pending` without extending the active stream and promote automatically at `finish = min(start + WINDOW, active')` when the active stream finishes. `advance` enforces `total_claimed <= total_rewards`, `budget + pending <= total_rewards`, and `budget == released -> pending == 0`.
- **Clock & empty pause:** `advance` requires a monotonic Unix timestamp (`now >= last`, `now != 0`); handlers clamp `now.max(barn.last)` to tolerate minor validator clock drift. `active` advances only while `total_staked > 0`; time spent in an empty Barn pauses all streams and creates no retroactive credit for subsequent stakers.
- **UTC midnight snapshots & hypothetical APY:** `advance` records at most eight UTC midnight `acc_per_share` snapshots in a ring buffer (`day % 8`), indexing the current UTC day boundary (`day * 86_400`) and the seven prior completed UTC days while live accrual since the current UTC midnight sits in `acc_per_share`. Any hypothetical APY computed from indexed fees assumes daily reinvestment and an unchanged fee rate; Barn rewards are claimed manually per mint and are not auto-compounded.
- **Staking & exit accounting:** `$LRWA` stakers can stake (`Tag 13`), claim real xStock fees per pool (`Tag 14`, capped pro-rata by `due * vault_bal / outstanding` if an issuer shrinks `barn_xstock_vault`, skipping CPI when `actual_payout == 0`), and unstake (`Tag 15`) anytime with `0` lockup and `0%` withdrawal fee. On complete exit while other stakers remain, sub-unit scaled remainders (`< 1` raw unit) recycle into remaining stakers while whole unpaid tokens remain claimable by the exiting wallet.

## 5. Liquidity Reserve and Treasury (`Tags 0, 1, 2, 3, 7`)

- **Observer (`DAMMOBS2`, `168 B`, `ATHREF03`):** Samples Meteora DAMM v2 spot with fixed equal-weight `60s` buckets (`15` slots = `900s`, `60s–240s` accepted cadence), `±20%` per-sample clamp relative to published `price`, a 24-hour floating launch warmup (`head.at < warmup_end || stamp < warmup_end`), and 12-row confirmed ATH promotion (post-warmup `high` rises only after 12 consecutive gap-free publications above the new floor).
- **Expansion (`Tag 2`):** At `95%–100%` of Confirmed ATH (`0.1% / 6h`) or breakout above Confirmed ATH (`1/10` gain per `3h`, breakout gain capped at `100%`), transfers `$LRWA` from `[b"liquidity_vault"]` (`90%` working LP, `10%` Treasury), capped at `1,500 LRWA` per tick and bounded by remaining reserve balance.
- **Contraction (`Tag 2`):** At `≥ 10%` below Running ATH, executes permanent SPL `Burn` (`1/10` drawdown per `6h`, capped at `1,500 LRWA` per tick) from working LP, respecting the `0.1%` inventory floor.
- **Spot Divergence & Treasury (`Tag 0` / `Tag 1`):** `Tag 0` and `Tag 1` require `now >= pool_activation + 86,400` (`E::Custom(3)`). Sells pending `$LRWA` above `95%` Running ATH (unconfirmed rally `price > high` permitted under `ATHREF03`); executes `24` quarter-hour buyback-and-burn turns at `≤ 80%` Running ATH. `Tag 0`, `Tag 1`, and `Tag 2` hard-revert (`E::Custom(2)`) if live DAMM spot diverges more than `±5%` from the 15-minute median, preventing tick-skipping sandwich attacks.
- **External Issuer & Venue Risks:** All 8 Backed xStocks Token-2022 mints retain live `PermanentDelegate`, `TransferHook` authority, `FreezeAuthority`, and `PausableConfig` controls; Meteora DAMM v2 (`cpamdp...`) remains upgradeable. Mainnet builds (`scripts/build_mainnet.sh`) hardcode the 8 xStocks mints and forbid `localnet-auto-activate`.

## 6. Pre-Launch Operational Checklist

1. **Mainnet-fork dry run:** Replay `Tag 6` + `Tag 3` against a real finalized `Lean Instant` (`5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq`) sale on a mainnet fork before deploying to Mainnet.
2. **Redundant keeper/observer senders:** Operate at least two independent RPC + Jito/SWQoS sender paths so observations stay inside the `60s–240s` `DAMMOBS2` window during congestion.
3. **Pre-create all 24 xStock ATAs:** Immediately after launch, create idempotent Token-2022 ATAs for `farm_vault`, `fee_wallet`, and `barn_xstock_vault` across all 8 pools so first-time users never hit missing-ATA failures or transaction-size limits.
4. **`fee_wallet` hygiene (`5PijEukeCgW5pbg6rp3K9T8V8tJkebgwnAcfUud77Cdm`):** Because the Router is permanently frozen (`upgrade_authority = None`), never close any of the 8 xStock ATAs on `fee_wallet` and never enable Token-2022 `MemoTransfer` on them (doing so would DoS farm deposits).
5. **Keypair isolation:** Move deploy and vanity keypairs off development laptops onto a dedicated offline / hardware host before mainnet deployment, and keep `.devnet/` gitignored.
