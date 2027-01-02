# LP fee claim accounting

[Tag 7](../../programs/treasury/src/lib.rs#L175-L177) calls
[`claim_fees`](../../programs/treasury/src/lp_fees.rs#L63-L113).
[The Lean model](Bounty.lean) checks the numeric conditions on the snapshots
taken before and after both DAMM fee collections.

- `ClaimLaw` characterizes exactly when those checks accept a pair of snapshots.
  Both positions start with positive liquidity. Pool square-root price, total
  pool liquidity, working liquidity and passive liquidity each stay constant.
  For each asset independently, the vault debit equals the destination credit.
- `HistoryLaw` proves these equalities for any finite run of consecutive
  accepted claims. Cumulative payouts fit the initial vault balances and
  destination balances stay within the unsigned 64-bit range. A swap, other
  transfer or rebalance between claims starts a new run.

Balances are 64-bit words. Liquidity and square-root price are 128-bit words.
The executable check models both fallible subtractions per asset. The
specification expresses conservation by exact addition over natural numbers.
[Sanity tests](Bounty/Sanity.lean) cover zero and nonzero payouts, the largest
64-bit balance, underflow, a wrapped credit, offsetting errors across assets
and a one-unit shift between positions.

## Scope

The model assumes successful account validation, correct decoding of the same
accounts and two successful DAMM calls. It compares the endpoints of the whole
instruction. It does not verify intermediate states, determine fees owed, prove
the Rust or sBPF implementation equivalent, or restrict signatures in other
router instructions. A proof of these checks alone cannot establish a fee-only
LP signer policy or an LP lock.

## Replay

From the repository root, run the following with Lean 4.36.0.

```sh
python3 proofs/replay.py ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean lp_fees
```
