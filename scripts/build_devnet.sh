#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

TOOLS="$HOME/.cache/solana/v1.57/platform-tools"
if [ ! -x "$TOOLS/rust/bin/cargo" ] || [ ! -x "$TOOLS/rust/bin/rustc" ]; then
  echo "ERROR: Solana platform-tools v1.57 not found at $TOOLS" >&2
  exit 1
fi

export CARGO="$TOOLS/rust/bin/cargo"
export RUSTC="$TOOLS/rust/bin/rustc"
export PATH="$TOOLS/rust/bin:$TOOLS/llvm/bin:$PATH"
export CARGO_TARGET_DIR="$ROOT/.devnet/target"
# Keep workstation paths out of panic locations in the stripped binaries.
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$ROOT=/src/leanrwa"$'\x1f'"--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo"

mkdir -p .devnet/deploy

# Capture the exit status before exporting anything. A failed config read
# must never fall through to a build with inherited addresses.
bindings="$(.venv/bin/python -B programs/bindings.py --devnet)"
while IFS= read -r line; do
  export "$line"
done <<< "$bindings"

echo "=== Building treasury_lab.so (Router + 8-Pool Multi-xStocks Farm, sbpfv3) ==="
"$CARGO" build --locked --release \
  --manifest-path programs/treasury/Cargo.toml \
  --target sbpfv3-solana-solana \
  --features devnet,damm-v2

"$TOOLS/llvm/bin/llvm-objcopy" --strip-all \
  "$CARGO_TARGET_DIR/sbpfv3-solana-solana/release/treasury_lab.so" \
  "$ROOT/.devnet/deploy/market.so"

echo "=== Building observation_lab.so (Observer, sbpfv3) ==="
"$CARGO" build --locked --release \
  --manifest-path programs/observation/Cargo.toml \
  --target sbpfv3-solana-solana \
  --features devnet,damm-v2

"$TOOLS/llvm/bin/llvm-objcopy" --strip-all \
  "$CARGO_TARGET_DIR/sbpfv3-solana-solana/release/observation_lab.so" \
  "$ROOT/.devnet/deploy/observer.so"

ls -lh "$ROOT/.devnet/deploy/market.so" "$ROOT/.devnet/deploy/observer.so"
shasum -a 256 "$ROOT/.devnet/deploy/market.so" "$ROOT/.devnet/deploy/observer.so"
