# Lean 4 Formal Proofs (`Lean 4.36.0`)

Six standalone mathematical model specifications and machine-checked **zero-`sorry`** proofs verified under `Lean 4.36.0` (`-DwarningAsError=true`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

| Claim | Directory | Verified Properties |
| --- | --- | --- |
| **Farm, Crop Growth &amp; Real Yield Barn** | [`proofs/farm/`](farm/README.md) | Launch NFT handover binding, fixed 5% deposit fee conservation, `1,000,000 LRWA` fixed-supply non-increase, `250K` vault safety (`payout + burn ≤ vault`), `<48h` exact `15%` burn, stake-weighted timestamp anti-gaming, Real Yield Barn `50/50` fee conservation &amp; zero orphan fees, asymptotic halving bound |
| **Barn v3** | [`proofs/barn/`](barn/README.md) | Per-mint seven-day queued dust-rollover streaming model (`Bounty`/`Solution`), v3 PDA byte ABI (`1,689 B`, `Abi`), checked `u64`/`u128` arithmetic (`Fixed`), and 77-instruction sBPF equivalence for `Barn::split_and_credit_fee` (`FeeCode` + `verify_elf.py`) |
| **Price Observer** | [`proofs/observer/`](observer/README.md) | Equal-weight 60s bucket 15-minute lower median, `±20%` per-sample clamp, 24h warmup floating baseline, 12-row confirmed ATH (`ATHREF03` / `DAMMOBS2`) |
| **Liquidity Adjustment Rates** | [`proofs/rates/`](rates/README.md) | Breakout expansion, band expansion, burn priority (`≥ 10%` drawdown), confirmed ATH ratchet (`≥ 15%`) |
| **Router &amp; Treasury Accounting** | [`proofs/router/`](router/README.md) | Settlement accounting, spot-divergence revert, working LP bounds, buyback budget conservation |
| **LP Fee Claims** | [`proofs/lp_fees/`](lp_fees/README.md) | Tag 7 endpoint checks for price, pool and per-position liquidity, plus per-asset conservation across consecutive claims. Covers the numeric model only. |
| **Community LP (Pool #2)** | [`programs/community-lp/proofs/`](../programs/community-lp/proofs/README.md) | 50/50 fee split conservation, permanent Vault/member lock monotonicity, fee &amp; donation accounting, `expected_unlocked` snapshot self-lock, 1% active wSOL compound cap + `≤ +3%` spot guard, and 30-day disabled-pool reserve rescue (model-level `Nat` proofs). |

For `barn`, `replay.py` additionally checks `Abi.target`, `Fixed.target`, and `FeeCode.target`, and [`proofs/barn/verify_elf.py`](barn/verify_elf.py) ties `FeeCode.code` to the compiled `Barn::split_and_credit_fee` routine (77 sBPF instructions) in `market.so`, `market_localnet.so`, and the mainnet dry-run binary. These proofs do **not** claim whole-binary sBPF equivalence: account validation, CPI calls, Token-2022 extensions, anti-manipulation bounds, and upgrade authority lie outside the machine-code proof and are covered by the Rust/Python/LiteSVM test suites and [VM regression](../programs/treasury/tests/fixed_vm.py). Note also that `proofs/farm/` proves abstract `Nat` model properties (`ownerIsInstant`, `validTerms`, `validFees`, `acceptsDeposit` with `1,000,000` raw minimum, fee split, cap bounds) and `proofs/rates/` proves the `100%` breakout rate cap (`360 * amount ≤ supply`) and `720 * burn ≤ supply`.

## Replay &amp; Axiom Audit

```sh
LEAN_BIN=$(ls ~/.elan/toolchains/*/bin/lean | head -n 1)
python3 proofs/replay.py "$LEAN_BIN" farm observer rates router barn lp_fees
python3 proofs/barn/verify_elf.py .devnet/deploy/market.so .devnet/deploy/market_localnet.so
```

`replay.py` compiles every `Bounty.lean`, `Bounty/Sanity.lean`, and `Solution.lean` (plus `Abi.lean`, `Fixed.lean`, and `FeeCode.lean` for `barn`) in a clean temporary directory with `-DwarningAsError=true`, confirms each target theorem matches its specification type, and audits `#print axioms` to guarantee zero `sorryAx` and zero custom axioms.
