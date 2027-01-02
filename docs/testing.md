# Build and test LeanRWA

Run from the protocol root with Rust, Node.js, Python 3.11+ and Lean 4.36.0. Use the pinned Solana platform tools v1.57 for sBPF. The repository contains local and devnet bindings. Do not use historical upstream addresses, binaries, checksums or deployment records as evidence of a LeanRWA launch.

## Address compatibility

Use a fresh deployment and a fresh test ledger. The Router, SDK, keeper and web client derive the LRWA liquidity vault with the single seed `liquidity_vault` and the Router program ID. A different seed produces a different account. Never upgrade an existing funded vault in place with this build. Barn v3 (`barn` 1,689 B, `barn_stake` 265 B, version `3`) also has no automatic migration or in-place upgrade from funded v1 (`201 B`, version `1`) or v2 (`1,561 B`, version `2`) Barn accounts; v1 and v2 accounts are rejected on deserialization. Regenerate any private demo configuration and compare all derived accounts before funding.

The historical v4 comparison uses the LeanRWA request domain `leanrwa/interval/v1`. Old pending requests cannot be replayed. Production uses the v5 DAMM interface.

## Host tests and model proofs

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r keeper/requirements.txt
.venv/bin/python -B -m unittest programs/test*.py keeper/test*.py
cargo test --locked --manifest-path programs/farm/Cargo.toml --features local-fixture,integrated
cargo test --locked --manifest-path programs/treasury/Cargo.toml --features local-fixture,integrated,damm-v2
cargo test --locked --manifest-path programs/observation/Cargo.toml --features damm-v2
cargo test --offline --locked --manifest-path programs/community-lp/Cargo.toml
python3 proofs/replay.py ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean farm observer rates router barn lp_fees
(cd zap && npm ci && npm test)
```

The [reserve regression](../programs/farm/tests/reserve.rs) compares opposite withdrawal orders after 120 days with all eight plots active. The [Barn stream suite](../programs/farm/tests/barn_stream.rs) checks the exact scaled conservation invariant across randomized multi-owner/multi-pool transitions, v3 account round-trips, v1/v2 ABI rejection, same-timestamp anti-instant capture, late joins, no retroactive claims, day-3 linear rollover and queued dust-rollover (`< 1/16`) protection, empty-barn clock pause, claim-frequency invariance, exact 1/3 and 2/3 final exit payouts in both orders, UTC midnight ring-buffer snapshots (current vs seven completed UTC days), and tiny/huge amount bounds. The [Lean proofs](../proofs/README.md) cover the mathematical models, plus for Barn v3 the serialized v3 ABI (`Abi.lean`), checked `u64`/`u128` arithmetic (`Fixed.lean`), and the 77-instruction sBPF machine code of `Barn::split_and_credit_fee` (`FeeCode.lean` + `verify_elf.py`). Whole-binary sBPF equivalence for the remaining routines (`advance`, `stake`, `unstake`, `claim`, account loading, and CPI calls) is not formally proved and is checked via tests and LiteSVM traces.

## Run the programs in LiteSVM

```sh
bash scripts/build_devnet.sh
bash scripts/build_localnet.sh
python3 proofs/barn/verify_elf.py .devnet/deploy/market.so .devnet/deploy/market_localnet.so
.venv/bin/python -B programs/treasury/tests/fixed_vm.py
# Compare the same six checkpoints across the model, Rust and LiteSVM.
.venv/bin/python -B proofs/barn/compare.py ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
```

Both scripts export the validated test bindings under `LEANRWA_*` and remap local paths in the binaries. Both read the Farm and LP recipient from `config/fee-wallet.txt`. The VM checks short funding rollback, mint revocation, vault funding, activation state, Tags 10–15 and a zero-rate Tag 2 with keeper account order. The fixture uses synthetic market accounts. A zero-rate tick makes no external swap.

Only the local build automatically activates the farm. On a fresh private validator with the local programs loaded and matching test keys in `.devnet/keys`, run `.venv/bin/python scripts/localnet_init.py`. This requests local SOL, creates a disposable demo signer and writes the ignored `.localnet-demo.json` in the sibling web project. Do not reuse that signer on other clusters. The devnet initializer only prepares custody. Production activation needs Tag 3.

## Before release

- Verify the actual [Lean Launch interface](https://github.com/Lean-Client/lean-launch/blob/main/web/INTERFACE.md), allocation, Instant sale settings and finalized receipt. Exercise Tag 6 and Tag 3 together against the intended venue.
- Test real DAMM liquidity changes, reserve exhaustion, fee collection, sales and buybacks in both token orders. The upstream VM scripts predate the fixed-supply layout and are insufficient as release evidence.
- Pin the intended program, mint, observer, xStock and pool bindings. Compare the recipient in `config/fee-wallet.txt` with the release manifest. The Router uses this public address directly for the Farm and LP destinations. Compare each ELF with its deployed program and verify upgrade authorities. The release builder hashes the stripped ELF. For the launcher and keeper, verify any trailing allocation is zero-filled and hash the entire deployed ProgramData payload starting at byte 45, including padding.
- Test price scaling, swap routes, signatures, confirmation and failure handling with the deployed web handler, Jupiter and Jito. Unit tests mock remote services.
- Start from a funded fresh ledger. A pre-existing ledger must be reconciled against pending base and maximum bonuses before any upgrade.
