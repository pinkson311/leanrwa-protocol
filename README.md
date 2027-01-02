<p align="center">
  <img src="docs/emblem.svg" width="96" height="96" alt="LeanRWA">
</p>

<h1 align="center">LeanRWA</h1>

<p align="center"><strong>Fixed-supply RWA yield farming, Real Yield Barn, and MEV-protected SOL Zap on Solana.</strong></p>

<p align="center">
  <a href="#overview">Overview</a> &nbsp;·&nbsp;
  <a href="#how-it-works">How it works</a> &nbsp;·&nbsp;
  <a href="#xstocks-pools">xStocks pools</a> &nbsp;·&nbsp;
  <a href="docs/protocol.md">Protocol rules</a> &nbsp;·&nbsp;
  <a href="programs/farm/README.md">Farm &amp; Barn ABI</a> &nbsp;·&nbsp;
  <a href="zap/README.md">SOL Zap SDK</a> &nbsp;·&nbsp;
  <a href="proofs/README.md">Lean 4 proofs</a> &nbsp;·&nbsp;
  <a href="docs/testing.md">Build and test</a>
</p>

## Overview

**LeanRWA (`$LRWA`)** is a Solana protocol under development combining a fixed-cap, mint-revoked token (`1,000,000 LRWA`), an **8-pool Token-2022 xStocks farm** with **Crop Growth multipliers** and **15% early-harvest burns**, a **Real Yield Barn** distributing xStock deposit fees to `$LRWA` stakers, and a **150,000 LRWA liquidity reserve** over Meteora DAMM v2.

| Property | Specification |
| --- | --- |
| **Token Supply** | `1,000,000 LRWA` fixed hard cap (6 decimals) — strictly deflationary via burns |
| **Mint &amp; Freeze Authority** | Both must be `None` by the end of preparation (Tag 6) |
| **Fair Launch Venue** | [Lean Launch Instant DAMM v2](https://leanclient.app/presales) · `25 SOL` soft cap / `45 SOL` hard cap · 24h pro-rata · `0%` team |
| **Vanity Mint Support** | Custom Base58 suffix grinder (`scripts/grind_vanity.sh`, e.g. `...LRWA`, `...rwa`) |
| **Farm Reserve** | `250,000 LRWA` pre-funded PDA vault (`[b"farm_vault"]`), asymptotic halving, zero minting |
| **Liquidity Reserve** | `150,000 LRWA` pre-funded PDA vault (`[b"liquidity_vault"]`), expansions transfer, contractions SPL-burn |
| **Program upgrade authority** | Permanently frozen (`upgrade_authority = None`) for Lean Launch mode 1 handover; verify on-chain `ProgramData` hashes before mainnet use. |

### Genesis Allocation

| Allocation | Amount | Share | Custody / Destination |
| --- | ---: | ---: | --- |
| Fair Launch Contributors | `350,000 LRWA` | `35%` | Pro-rata claimable via Lean Launch Instant receipt (`25–45 SOL`) |
| Meteora DAMM v2 `LRWA/SOL` LP | `250,000 LRWA` | `25%` | Paired with `95%` of accepted SOL (`23.75–42.75 SOL`, opening spot **+33% above presale**) |
| Fixed Farm Reward Vault | `250,000 LRWA` | `25%` | `[b"farm_vault"]` SPL vault owned by `[b"farm"]` PDA |
| Liquidity Reserve Vault | `150,000 LRWA` | `15%` | `[b"liquidity_vault"]` SPL vault owned by `[b"mint"]` PDA |
| Team / Insiders | `0 LRWA` | `0%` | `0%` token allocation (`fee_wallet` receives LP fees and 50% of farm deposit fees) |

---

## How it works

### 1. 8-Pool xStocks Farm &amp; Crop Growth

Farmers stake any of 8 verified Token-2022 US equity xStocks (`8` decimals) directly (**Tag 10**) or via a 1-click MEV-protected SOL Zap (**Tag 12**). All 8 pools share **`1,200 LRWA/day` base** equally (**`150 LRWA/day` per plot**, scaling up to **`2,400 LRWA/day` / `300/plot`** at 2.0× Golden Harvest). Emissions halve as peak committed rewards reach 125K, 187.5K, 218.75K and later thresholds. Each pending base unit reserves its full 2× payout.

| Growth Stage | Hold Duration | Reward Multiplier | Early-Harvest Burn | Principal Penalty |
| --- | --- | :---: | :---: | :---: |
| **Sprout** | `< 48 hours` | `1.0×` | **15% of earned `$LRWA` permanently burned** | `0%` |
| **Seedling** | `48h – 72h` | `1.0×` | `0%` | `0%` |
| **Growing** | `3d – 10d` | `1.5×` | `0%` | `0%` |
| **Golden Harvest** | `≥ 11 days` | `2.0×` | `0%` | `0%` |

Both deposit routes charge 5% once, rounded down to whole raw units with a minimum deposit of `0.01` xStock (`1,000,000` raw units). Withdrawal returns the full net stake with no second fee (or pro-rata only if the underlying issuer shrinks the shared vault via `PermanentDelegate`). Optional trailing Token-2022 `TransferHook` accounts (up to 16, deduplicated) are forwarded automatically if ever enabled. Farm emissions wait for a 24-hour delayed start (`FARM_WARMUP_SECS = 86,400`) after Tag 3 adoption.

Top-ups recalculate `staked_at` via stake-weighted average timestamp so a dust deposit on Day 0 cannot inflate a large deposit on Day 11.

### 2. Real Yield Barn

Stake LRWA with **Tag 13**, claim earned xStocks per mint with **Tag 14**, and withdraw LRWA with **Tag 15**. There is no lockup or unstake fee.

- Each farm deposit pays 5%. While LRWA is staked, half the fee rounded down funds a seven-day stream in the deposited xStock. The rest goes to the fee wallet. With no stake, existing streams pause and the fee wallet receives the full new fee.
- Incoming fee shares accumulate in `pending`. Only when `queued >= left / 16` does that mint roll `left + queued` into a fresh 7-active-day schedule. Smaller dust fees stay queued without extending the active stream and promote automatically when the active stream finishes. Earned rewards remain claimable.
- Current APY projects the daily rate. The seven-day estimate uses indexed earnings per LRWA across seven completed UTC days. Both use current prices and assume daily reinvestment at a constant rate. Claims are manual.

[Barn v3](programs/farm/README.md) requires fresh 1,689-byte accounts. Funded v1 (201 B) and v2 (1,561 B) accounts are rejected and cannot be upgraded in place.

### 3. Liquidity Reserve &amp; Buyback Treasury

The **Observer** publishes a 15-minute equal-weight 60s-bucket lower median spot price from Meteora DAMM v2 (`DAMMOBS2` / `ATHREF03`), with `±20%` per-sample clamping, a 24h floating launch warmup, and 12-row confirmed ATH promotion. The **Router** adjusts working liquidity permissionlessly without touching user wallets:

| 15-Min Filtered Median Price | Protocol Action |
| --- | --- |
| **≥ 95% of Confirmed ATH** | Expands strictly from the pre-funded `150,000 LRWA` `[b"liquidity_vault"]` (`90%` working LP, `10%` Treasury), capped at `100%` breakout rate and `1,500 LRWA` per tick. Never mints new supply. |
| **≤ 90% of Running ATH (≥ 10% drop)** | Executes permanent **SPL Burn** directly from working liquidity (`1/10` of drawdown per 6h, capped at `1,500 LRWA` per tick). Takes priority over expansion. |
| **≤ 80% of Running ATH (≥ 20% drop)** | Treasury spends accounted WSOL proceeds across `24` quarter-hour turns to buy and permanently burn `$LRWA`. All expansions, burns, and treasury trades require live spot within `±5%` of the 15-min median. |

---

## xStocks Pools

All 8 whitelisted pools use canonical Token-2022 ATAs with `8` decimals and live Pyth Hermes equity USD feeds:

| Pool ID | Symbol | Underlying Asset | Mainnet Token-2022 Mint | Base / 2.0× Daily |
| :---: | --- | --- | --- | ---: |
| `0` | **SPYx** | S&amp;P 500 ETF xStock | `XsoCS1TfEyfFhfvj8EtZ528L3CaKBDBRqRapnBbDF2W` | `150` / `300 LRWA` |
| `1` | **QQQx** | Nasdaq-100 ETF xStock | `Xs8S1uUs1zvS2p7iwtsG3b6fkhpvmwz4GYU3gWAmWHZ` | `150` / `300 LRWA` |
| `2` | **NVDAx** | NVIDIA Corp. xStock | `Xsc9qvGR1efVDFGLrVsmkzv3qi45LTBjeUKSPmx9qEh` | `150` / `300 LRWA` |
| `3` | **TSLAx** | Tesla Inc. xStock | `XsDoVfqeBukxuZHWhdvWHBhgEHjGNst4MLodqsJHzoB` | `150` / `300 LRWA` |
| `4` | **GOOGLx** | Alphabet Inc. xStock | `XsCPL9dNWBMvFtTmwcCA5v3xWPSMEBCszbQdiLLq6aN` | `150` / `300 LRWA` |
| `5` | **GLDx** | SPDR Gold Trust xStock | `Xsv9hRk1z5ystj9MhnA7Lq4vjSsLwzL2nxrwmwtD3re` | `150` / `300 LRWA` |
| `6` | **COINx** | Coinbase Global xStock | `Xs7ZdzSHLU9ftNJsii5fCeJhoRWSC32SQGzGQtePxNu` | `150` / `300 LRWA` |
| `7` | **METAx** | Meta Platforms xStock | `Xsa62P5mvPszXL1krVUnU5ar38bBSVcWAB6fmPCo5Zu` | `150` / `300 LRWA` |

---

## Architecture

| Component | Path | Responsibility |
| --- | --- | --- |
| **Router &amp; Liquidity Management** | [`programs/treasury/src/lib.rs`](programs/treasury/src/lib.rs) | Enforces `MintAuthority == None`, dispatches Tags `0–15`, manages DAMM v2 working LP &amp; Treasury buybacks |
| **8-Pool xStocks Farm** | [`programs/farm/src/stream.rs`](programs/farm/src/stream.rs) | Fixed-vault asymptotic halving, Crop Growth `1.0×→2.0×`, `<48h` 15% SPL burn, stake-weighted timestamps |
| **Real Yield Barn** | [`programs/farm/src/barn.rs`](programs/farm/src/barn.rs) | Barn v3 (`1,689 B`) per-mint 7-day queued dust-rollover fee streams (`Tag 13` stake, `Tag 14` pro-rata-capped claim, `Tag 15` unstake), anti-instant capture, 8-slot UTC midnight snapshots |
| **Price Observer** | [`programs/observation/src/filter.rs`](programs/observation/src/filter.rs) | Samples Meteora DAMM v2 spot every 60–240s into 15 fixed 60s equal-weight buckets (`±20%` clamp, 24h warmup) and publishes `ATHREF03` confirmed ATH feed |
| **MEV-Protected SOL Zap** | [`zap/src/mevZap.ts`](zap/src/mevZap.ts) | Atomic 1–5 leg Jupiter swaps with Jito `jitodontfront`, `bundleOnly`, Pyth ≤1% guard &amp; `Tag 12` zero-dust stake |
| **Keeper Client** | [`keeper/`](keeper/) | Validates on-chain state, screens eligible ticks/buybacks, and simulates unsigned transactions |

---

## Mainnet Release &amp; Independent Verification

Both mainnet programs are permanently frozen (`upgrade_authority = None`, `zero_pad = 0 B`). Public bindings, derived PDAs, compiler hashes, and source pins are committed in [`config/mainnet.json`](config/mainnet.json), [`config/accounts.json`](config/accounts.json), and [`config/build.json`](config/build.json).

| Role | On-chain Address | ProgramData | ELF Bytes | SHA-256 (`ProgramData[45..]`) | Deploy TX |
| --- | --- | --- | ---: | --- | --- |
| **Router (`market.so`)** | `5vsEH6KAoQGun8czfsf1zbJ8eseqFA3tLMxXry1c1VZ3` | `cYHQR9UfFnu7HxMURHZ8Q7PeqdS55F7QC1GZqP5rT6N` | `301,048` | `da6064e4612600b18f3d87799907e9ac60e2b79a4e45e4907d732c435d74b01e` | `3UR7LGbj2c8rMwzFKAsR6HZMDUUkkc4jGBcgTUYGuFDHWUA2B7DKn2fPmJvigyqNr5Wnna1qeFEC8sG8qNgHefZ2` |
| **Observer (`observer.so`)** | `48uY62U55Xztip8ATK1Nr2iJsYGerHYGQuh5J3fxcHCe` | `43FzJN6dSBmkrKYgTJbJJmVaiovRT2LptBrJTaqJVnPW` | `88,384` | `c92c16ecac68f24c097ad71988130c244a1dda589115040717896f1d941c94d1` | `5UH92dk2Sxa3BFfPB4axzXoQeLmp4mcXdY1jU4Htgd7rL3XQ7hn3N5eL93FUGaPuSVwysArp3g7YKDEaEmWbcsN4` |
| **Community LP (`leanrwa_community_lp.so`)** | `C9UQm9xpLq6QcNbXKdw3CseVBiv8WAgsS1U2vRLwz4Y` | `6qWyBkHUMYNXbKHPGmsMzxVnjWdFhzPDy7Ly6fn1eRUg` | `211,712` | `4d016eddbbdceacef5660bd4a8d4c94c540312ca9da841a861308dbaacf03e37` | `zyUtwpFZatP82PgKyPCxqLE9JypJyauib4LXMoQTh2gYGwg44FBZSG5PwfFGkZ1U3NFvwqJ8xJy4K7ujJfMnN4Y` |

- **`$LRWA` Mint:** `ZyiVERkaDkcs9x2puDE3pB4qhFd4tKHHLJaiz2ALRWA` (`6` decimals, `1,000,000` fixed cap, `FreezeAuthority = None`, metadata `BkXwLKQCKaBExsvDPRJX2UiATpQ6SsYugbNhKXgdZMhy`, `isMutable = false`).
- **Lean Launch Instant DAMM v2 Sale:** [`8z5c5DpMmV8QJCH75LHUsAgqhcJTzw94effm3RmsbRkM`](https://leanclient.app/presales/8z5c5DpMmV8QJCH75LHUsAgqhcJTzw94effm3RmsbRkM) (announce TX `2Y4s8icV3Zwfn3A6H8Nw11Z2crBLF7muVz9nFMNweEMQHPNukeuj5rEmkStwZV3UGXzEBaxMkUS7qYfMaQoZRrQp`).

- **Pool #2 Hybrid Permanent Community LP:** `4STB1iey5u2fbjKQ43zpt6yLoxKXQnsbxd6Q3PZvHpQT` (fixed 2% static OnlyB Meteora DAMM v2 config `HQ6vW45Kug23h2A4LkyUqB4UFfGx4LqY1uZLLfQemEjU`; permanently locked Protocol Vault `4sqbza3eUkToomZFruoe3CK6M1xMWMhUW1W8XYM5GqGa`, OtterSec build upgrade TX `VyiwASx13osptmC5AKQv6dwNh5L7hoTPN4jMZJ8j9swkMSQSxPRU6Jg3wMGvRGB5Tz2EqSeYhWsNTfx67UMgJLX`, init TX `2bVg2oZPoeVzWyjZu2uN7BW8kqpyA5DwWp5hgyrhkew5DNe9X3gyCdZdaMdzJ3dvaUnAj7NdSQNWXUEXBKLUwUSL`; record in [`config/community-lp.json`](config/community-lp.json); OtterSec status at `https://verify.osec.io/status/C9UQm9xpLq6QcNbXKdw3CseVBiv8WAgsS1U2vRLwz4Y`).

Community LP (`C9UQm9xpLq6QcNbXKdw3CseVBiv8WAgsS1U2vRLwz4Y`) is built reproducibly via OtterSec Verified Build (`solana-verify 0.6.2`, Solana `4.4.2`, `--arch v3`):

```sh
solana-verify build --mount-path programs/community-lp --library-name leanrwa_community_lp --arch v3
```

Router and Observer were built deterministically via `scripts/build_mainnet.sh` on `darwin-arm64` using Solana `platform-tools v1.57` (exact compiler hashes recorded in [`config/build.json`](config/build.json)):

```sh
# 1. Reproduce stripped ELFs (add --online if crates are not cached locally)
bash scripts/build_mainnet.sh --online
shasum -a 256 .devnet/mainnet/market.so .devnet/mainnet/observer.so

# 2. Verify live on-chain ProgramData[45..] matches byte-for-byte
solana program dump 5vsEH6KAoQGun8czfsf1zbJ8eseqFA3tLMxXry1c1VZ3 /tmp/onchain-market.so
solana program dump 48uY62U55Xztip8ATK1Nr2iJsYGerHYGQuh5J3fxcHCe /tmp/onchain-observer.so
cmp .devnet/mainnet/market.so /tmp/onchain-market.so
cmp .devnet/mainnet/observer.so /tmp/onchain-observer.so

# 3. Replay all 6 Lean 4 models & verify the 77 sBPF words of Barn::split_and_credit_fee
python3 proofs/replay.py ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean farm observer rates router barn lp_fees
python3 proofs/barn/verify_elf.py .devnet/mainnet/market.so
```

On Linux, [`programs/release/build_sbf.py`](programs/release/build_sbf.py) (`python3 programs/release/build_sbf.py mainnet --published`) uses the same locked Cargo recipe and pins Linux `platform-tools v1.57` hashes directly.

---

## Build and test

See [test commands and release checks](docs/testing.md) and the [Lean models](proofs/README.md). Mainnet builds (`scripts/build_mainnet.sh`) hardcode the 8 Backed xStocks mints and pin crate metadata for path-independent reproducibility. Note: all 8 Backed xStocks Token-2022 mints retain live issuer controls (`PermanentDelegate`, `TransferHook` authority, `FreezeAuthority`, `PausableConfig`), and Meteora DAMM v2 remains upgradeable. Formal Lean 4 proofs cover the 7 abstract mathematical models (6 under `proofs/` plus `programs/community-lp/proofs/`), Barn v3 ABI/fixed-width arithmetic, and the exact 77 sBPF instructions of `Barn::split_and_credit_fee`; remaining Rust/CPI/account checks are verified via unit, LiteSVM, and integration tests.

[MIT License](LICENSE)
