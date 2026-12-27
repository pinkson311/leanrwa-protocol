#!/usr/bin/env bash
# Grind a custom Solana vanity token mint address suffix (e.g. "rwa", "RWA", "LRWA", "farm").
# Note: Base58 excludes lowercase 'l', uppercase 'I', uppercase 'O', and digit '0'.
set -euo pipefail

export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
SUFFIX="${1:-LRWA}"
OUT_DIR="${2:-.devnet/vanity}"

mkdir -p "$OUT_DIR"
echo "Grinding Solana vanity keypair ending with '$SUFFIX' into $OUT_DIR ..."
(cd "$OUT_DIR" && solana-keygen grind --ends-with "${SUFFIX}:1")
ls -lh "$OUT_DIR"/*"${SUFFIX}"*.json
