#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

PAYER=".devnet/keys/payer.json"
PAYER_PUB=$(solana-keygen pubkey "$PAYER")
echo "Deployer: $PAYER_PUB"
solana balance --url devnet "$PAYER_PUB"

echo "=== Deploying observer.so to Devnet ==="
solana program deploy \
  --url devnet \
  --keypair "$PAYER" \
  --program-id .devnet/keys/observer.json \
  .devnet/deploy/observer.so

echo "=== Deploying market.so (Router + 8-Pool Multi-xStocks Farm) to Devnet ==="
solana program deploy \
  --url devnet \
  --keypair "$PAYER" \
  --program-id .devnet/keys/market.json \
  .devnet/deploy/market.so

echo "=== Initializing LRWA Mint, Router Tag 6 (prepare), and 8 Devnet Token-2022 xStocks Vaults ==="
.venv/bin/python scripts/devnet_init.py
