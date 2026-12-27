# LeanRWA Barn 7-Day Per-Mint Streaming Proofs

Machine-checked Lean 4.36.0 formal verification suite for the seven-day per-mint Barn streaming mechanism in [`programs/farm/src/barn.rs`](../../programs/farm/src/barn.rs) (`window = 604_800` active seconds, `scale = 10 ^ 18`). Every module compiles under `-DwarningAsError=true` with zero `sorry` and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Verification Layers

| Layer | Files | Proved Scope |
| --- | --- | --- |
| **Mathematical Model** | [`Bounty.lean`](Bounty.lean), [`Bounty/Sanity.lean`](Bounty/Sanity.lean), [`Solution.lean`](Solution.lean) | Natural-number state-transition model: linear floor vesting, checkpoint telescoping, zero-stake pause and claim non-reset, 50/50 fee split and rollover, index quotient/remainder split, wallet claim carry and full-exit preservation, and inductive scaled credit conservation (`totalClaimed * scale + sumOwed + carry + unreleased * scale = totalRewards * scale`) |
| **v2 Serialized ABI** | [`Abi.lean`](Abi.lean) | Exact `barn.rs` v2 byte layout (`BARN_LEN = 1561`, `BARN_POS_LEN = 265`, `HISTORY = 473`, `SNAPSHOT = 136`, tags `2`), width-parametric little-endian round-trips, field bounds and pairwise offset disjointness, canonical `pack`/`unpack` round-trips and rejection of invalid length/tag/invariants, and 8-slot UTC snapshot non-interference |
| **Fixed-Width Arithmetic** | [`Fixed.lean`](Fixed.lean) | Checked Rust-width `u64`/`u128` (`BitVec 64` / `BitVec 128`) soundness against `Bounty`, overflow-freedom bounds under invariants, and exact underflow/overflow/precondition rejection branches for `vestedW`, `distributeIndexW`, `advanceToW`, `creditFeeW`, `settleOneW`, `stakeOneW`, `unstakeOneW`, and `claimOneW` |
| **sBPF Routine Equivalence** | [`FeeCode.lean`](FeeCode.lean), [`verify_elf.py`](verify_elf.py) | Symbolic execution and equivalence proof for the exact 55-instruction `Barn::split_and_credit_fee` sBPF routine against `Fixed.creditFeeW` and `Bounty.creditFee` across all mint indices (`i < 8` and `i ≥ 8`), success paths, and error/overflow branches (`InvalidArgument`, `InvalidAccountData`, `ArithmeticOverflow`), plus Barn/Result write-range disjointness. `verify_elf.py` checks that these exact 55 words occur once at an aligned offset in executable `PT_LOAD` and have an internal sBPF `call` site in each compiled ELF (`market.so`, `market_localnet.so`) |

> **Scope note:** `FeeCode.lean` + `verify_elf.py` cover the compiled sBPF instructions of `Barn::split_and_credit_fee` only. They do not claim whole-binary sBPF equivalence for the remaining routines (`advance`, `stake`, `unstake`, `claim`, account-loader glue, or SPL Token CPI calls). Those remaining transitions are covered by the host/integration test suites and the six-checkpoint LiteSVM cross-check below.

## Replay Locally

```sh
python3 proofs/replay.py "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" barn
python3 proofs/barn/verify_elf.py .devnet/deploy/market.so .devnet/deploy/market_localnet.so
```

## Cross-check with the program

From the repository root, install the [test dependencies](../../docs/testing.md), then run

```sh
bash scripts/build_devnet.sh
bash scripts/build_localnet.sh
.venv/bin/python -B proofs/barn/compare.py ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
```

[Trace.lean](Trace.lean), the [Rust test](../../programs/farm/tests/barn_trace.rs) and the [LiteSVM test](../../programs/treasury/tests/fixed_vm.py) replay one two-wallet scenario. The comparison checks cumulative payments to both wallets, the remaining balance, budget, released amount, per-share index change and carry. The VM uses the local test binary and reads the vault balance from its token account. The model and host test derive the balance from funding less payouts.

The six checkpoints cover a same-second exit, a day-three rollover, expiry, a 1:2 split, both exits, and a repeated claim. The last raw unit stays in the vault until the first full exit recycles the fraction to the remaining holder. These checks cover a finite trace and complement the general proofs about model arithmetic.
