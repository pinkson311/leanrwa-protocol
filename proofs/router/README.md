# Router &amp; Treasury Accounting Proof

Lean 4.36.0 formal model and zero-`sorry` proof for DAMM v2 settlement accounting and buyback treasury invariants. Expansion moves at most the remaining reserve into working liquidity and treasury. Physical supply stays fixed on releases and falls on burns. The induction starts from a capped state.

```sh
python3 proofs/replay.py ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean router
```
