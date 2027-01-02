#!/usr/bin/env bash
# End-to-end offline verification for LeanRWA Hybrid Permanent Community LP.
# Runs rustfmt, clippy, unit tests, 2-pass reproducible sBPF v3 build (--locked),
# LiteSVM tests against the pinned mainnet Meteora DAMM v2 binary, and
# Lean 4.36.0 proof + axiom verification.
# Only publishes .local/community_lp.so after EVERY check succeeds.
set -euo pipefail

cd "$(dirname "$0")"
ROOT="$(cd ../.. && pwd)"
LOCAL="$ROOT/.local"
TOOLS="${SOLANA_PLATFORM_TOOLS:-$HOME/.cache/solana/v1.57/platform-tools}"
LEAN_BIN="${LEAN:-$(ls "$HOME"/.elan/toolchains/*v4.36.0*/bin/lean 2>/dev/null | head -n 1 || echo "$HOME/.elan/bin/lean")}"
PYTHON_BIN="${PYTHON:-$ROOT/.venv/bin/python}"
DAMM_SO="$LOCAL/damm-current-readonly.so"
EXPECTED_DAMM_SHA256="d4fc8fcaab6d71d1515be7350324d5b767ccc3a68d16fd272809503b79e3c72f"
OUT_SO="$LOCAL/community_lp.so"

mkdir -p "$LOCAL"

test -f "$DAMM_SO" || { echo "ERROR: missing $DAMM_SO" >&2; exit 1; }
ACTUAL_DAMM_SHA256="$(shasum -a 256 "$DAMM_SO" | awk '{print $1}')"
if [[ "$ACTUAL_DAMM_SHA256" != "$EXPECTED_DAMM_SHA256" ]]; then
  echo "ERROR: DAMM fixture SHA-256 mismatch ($ACTUAL_DAMM_SHA256 != $EXPECTED_DAMM_SHA256)" >&2
  exit 1
fi

echo "=== 1. Rust fmt, clippy, and unit tests ==="
cargo fmt --check
cargo clippy --offline --locked --all-targets -- -D warnings
cargo test --offline --locked

echo "=== 2. Reproducible 2-pass sBPF v3 build (--locked) ==="
export CARGO_INCREMENTAL=0
export SOURCE_DATE_EPOCH=0
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$ROOT=/src/leanrwa"$'\x1f'"--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo"
export PATH="$TOOLS/rust/bin:$TOOLS/llvm/bin:$PATH"

for pass in 1 2; do
  TARGET="$LOCAL/community-lp-target-$pass"
  "$TOOLS/rust/bin/cargo" build --offline --locked --release \
    --manifest-path "$ROOT/programs/community-lp/Cargo.toml" \
    --target sbpfv3-solana-solana \
    --target-dir "$TARGET"
  "$TOOLS/llvm/bin/llvm-objcopy" --strip-all \
    "$TARGET/sbpfv3-solana-solana/release/leanrwa_community_lp.so" \
    "$LOCAL/community_lp-$pass.so"
done

cmp -s "$LOCAL/community_lp-1.so" "$LOCAL/community_lp-2.so" || {
  echo "ERROR: non-deterministic community_lp.so build" >&2
  exit 1
}

CANDIDATE_SO="$LOCAL/community_lp-1.so"
"$PYTHON_BIN" -B - "$CANDIDATE_SO" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
b = Path(sys.argv[1]).read_bytes()
assert b[16:20] == bytes([3, 0, 247, 0]) and b[48:52] == bytes([3, 0, 0, 0]), "Not sBPF v3!"
print(f"[OK] Candidate sBPF v3 build: {len(b)} bytes | SHA-256={sha256(b).hexdigest()}")
PY

echo "=== 3. LiteSVM verification against pinned mainnet Meteora DAMM v2 ==="
"$PYTHON_BIN" -B tests/vm.py "$CANDIDATE_SO" "$DAMM_SO"

echo "=== 4. Lean 4.36.0 proof & axiom audit ==="
"$LEAN_BIN" --version | grep "version 4.36.0"
WORK="$(mktemp -d /tmp/lrwa-community-lp-proof-XXXXXX)"
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/Bounty"
cp proofs/Bounty.lean "$WORK/Bounty.lean"
cp proofs/Bounty/Sanity.lean "$WORK/Bounty/Sanity.lean"
cp proofs/Solution.lean "$WORK/Solution.lean"

(
  cd "$WORK"
  "$LEAN_BIN" -j1 -DwarningAsError=true -o Bounty.olean Bounty.lean
  LEAN_PATH="$WORK" "$LEAN_BIN" -j1 -DwarningAsError=true -o Bounty/Sanity.olean Bounty/Sanity.lean
  LEAN_PATH="$WORK" "$LEAN_BIN" -j1 -DwarningAsError=true -o Solution.olean Solution.lean
  AXIOMS="$(printf 'import Solution\n#print axioms Solution.target\n' | LEAN_PATH="$WORK" "$LEAN_BIN" --stdin -j1 -DwarningAsError=true)"
  echo "$AXIOMS"
  if echo "$AXIOMS" | grep -q "sorryAx"; then
    echo "ERROR: sorryAx detected!" >&2
    exit 1
  fi
  if echo "$AXIOMS" | grep -Ev "^'Solution\.target' (depends on axioms: \[(Classical\.choice|Quot\.sound|propext)(, (Classical\.choice|Quot\.sound|propext))*\]|does not depend on any axioms)$"; then
    echo "ERROR: unexpected axioms detected!" >&2
    exit 1
  fi
)

cp "$CANDIDATE_SO" "$OUT_SO"
"$PYTHON_BIN" -B - "$OUT_SO" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
b = Path(sys.argv[1]).read_bytes()
print(f"[OK] Published verified artifact: {len(b)} bytes | SHA-256={sha256(b).hexdigest()}")
PY

echo "=== ALL COMMUNITY-LP CHECKS PASSED ==="
