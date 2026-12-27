# LeanRWA v2 Farm, Crop Growth & Real Yield Barn Proof

Machine-checked Lean 4.36.0 formal specification (`Bounty.lean`), sanity witnesses (`Bounty/Sanity.lean`), and zero-sorry proof (`Solution.lean`) covering:

1. **Launch Handover Binding (`Binding`):** Modeled checks on the finalized receipt and DAMM v2 position NFT custody.
2. **Deposit Fee Conservation (`DepositConservation`):** `net > 0`, `net + fee = gross`, and `fee = floor(gross / 20) > 0` for all accepted deposits with `gross ≥ 20` and `bps = 500`.
3. **Fixed Supply &amp; Crop Growth (`FixedVaultAndCropGrowth`):**
   - `payout + burn ≤ vaultAvailable` on every exit (vault never overdraws).
   - `< 48h` Sprout exits conserve `payout + burn = min(baseDue, vault)` with exact `15%` burn.
   - `≥ 48h` exits burn `0 LRWA`.
   - Mint-revoked supply is strictly non-increasing (`supply' ≤ supply ≤ 1,000,000 LRWA`).
   - `ReserveLaw` proves that reachable budgets keep spent plus twice outstanding base strictly below 250K. Starting fully funded, each grant must fit capacity and each exit must cover at most the outstanding base. Under those premises, every exit can pay the full growth amount including any early burn. Index arithmetic and serialized state are tested separately.
4. **Anti-Gaming Timestamps (`WeightedTimestampSafe`):** `oldTs ≤ weightedStakedAt ≤ now` for all top-ups.
5. **Real Yield Barn Conservation (`BarnConservation`):** `barnFee + walletFee = fee`, zero orphaned fees when `totalStaked = 0`, exact `50/50` split when `totalStaked > 0`.
6. **Asymptotic Halving Bound (`HalvingBounded`):** Every halving threshold satisfies `halvingThreshold t ≤ 250,000 LRWA`.

## Replay Locally

```sh
python3 proofs/replay.py ~/.elan/bin/lean farm
```
