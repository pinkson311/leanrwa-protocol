#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
ADDRESSES="$ROOT/config/mainnet.json"
OUT="$ROOT/.devnet/mainnet"
OFFLINE_FLAG="--offline"
PYTHON="${PYTHON:-$ROOT/.venv/bin/python}"
if [ ! -x "$PYTHON" ]; then
  PYTHON="python3"
fi

while [ "$#" -gt 0 ]; do
  case "$1" in
    --addresses) ADDRESSES="$2"; shift 2 ;;
    --out) OUT="$2"; shift 2 ;;
    --online) OFFLINE_FLAG=""; shift ;;
    *) echo "Unknown argument: $1" >&2; exit 2 ;;
  esac
done

TOOLS="$HOME/.cache/solana/v1.57/platform-tools"
if [ ! -x "$TOOLS/rust/bin/cargo" ] || [ ! -x "$TOOLS/rust/bin/rustc" ]; then
  echo "ERROR: Solana platform-tools v1.57 not found at $TOOLS" >&2
  exit 1
fi

mkdir -p "$OUT"
chmod 700 "$OUT"

# Defense-in-depth: unset devnet xStock overrides (mainnet builds also ignore them at compile time).
unset LEANRWA_XSTOCK_0 LEANRWA_XSTOCK_1 LEANRWA_XSTOCK_2 LEANRWA_XSTOCK_3 \
      LEANRWA_XSTOCK_4 LEANRWA_XSTOCK_5 LEANRWA_XSTOCK_6 LEANRWA_XSTOCK_7

bindings="$("$PYTHON" -B "$ROOT/programs/bindings.py" --addresses "$ADDRESSES")"
while IFS= read -r line; do
  export "$line"
done <<< "$bindings"

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Pin local crate -C metadata so checkout path never changes ThinLTO symbol layout.
WRAPPER="$WORK/rustc-wrapper"
cat > "$WRAPPER" <<'PY'
#!/usr/bin/env python3
import os, sys

METADATA = {
    "farm_lab": "leanrwa-v2-farm_lab",
    "treasury_lab": "leanrwa-v2-treasury_lab",
    "observation_lab": "leanrwa-v2-observation_lab",
}
args = sys.argv[1:]
crate = None
for i, arg in enumerate(args):
    if arg == "--crate-name":
        crate = args[i + 1]
    elif arg.startswith("--crate-name="):
        crate = arg.split("=", 1)[1]
if crate in METADATA:
    value = "metadata=" + METADATA[crate]
    for i, arg in enumerate(args):
        if arg.startswith("metadata=") and args[i - 1] == "-C":
            args[i] = value
        elif arg.startswith("-Cmetadata="):
            args[i] = "-C" + value
os.execvp(args[0], args)
PY
chmod 700 "$WRAPPER"

export RUSTC_WRAPPER="$WRAPPER"
export CARGO_INCREMENTAL=0
export SOURCE_DATE_EPOCH=0
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$ROOT=/src/leanrwa"$'\x1f'"--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo"
export PATH="$TOOLS/rust/bin:$TOOLS/llvm/bin:$PATH"

cd "$ROOT"
for pass in 1 2; do
  TARGET="$WORK/target-$pass"
  echo "=== Mainnet reproducible build pass $pass/2 ==="
  "$TOOLS/rust/bin/cargo" build --locked $OFFLINE_FLAG --release \
    --manifest-path programs/treasury/Cargo.toml \
    --target sbpfv3-solana-solana \
    --target-dir "$TARGET" \
    --features mainnet,damm-v2
  "$TOOLS/llvm/bin/llvm-objcopy" --strip-all \
    "$TARGET/sbpfv3-solana-solana/release/treasury_lab.so" \
    "$WORK/market-$pass.so"

  "$TOOLS/rust/bin/cargo" build --locked $OFFLINE_FLAG --release \
    --manifest-path programs/observation/Cargo.toml \
    --target sbpfv3-solana-solana \
    --target-dir "$TARGET" \
    --features mainnet,damm-v2
  "$TOOLS/llvm/bin/llvm-objcopy" --strip-all \
    "$TARGET/sbpfv3-solana-solana/release/observation_lab.so" \
    "$WORK/observer-$pass.so"
done

for role in market observer; do
  cmp -s "$WORK/$role-1.so" "$WORK/$role-2.so" || {
    echo "ERROR: non-deterministic build for $role.so" >&2
    exit 1
  }
  "$PYTHON" -B - "$WORK/$role-1.so" "$ROOT" "$HOME" <<'PY'
import sys
from pathlib import Path

blob = Path(sys.argv[1]).read_bytes()
assert blob[:4] == b"\x7fELF", "not an ELF binary"
assert int.from_bytes(blob[48:52], "little") == 3, "expected sBPF v3 (e_flags=3)"
for leak in (sys.argv[2].encode(), sys.argv[3].encode() + b"/", b"/Users/"):
    assert leak not in blob, f"path leak found: {leak!r}"
PY
  install -m 0755 "$WORK/$role-1.so" "$OUT/$role.so"
done

ls -lh "$OUT/market.so" "$OUT/observer.so"
shasum -a 256 "$OUT/market.so" "$OUT/observer.so"
