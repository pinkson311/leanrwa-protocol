# LeanRWA Configuration Files

Public protocol configuration inputs (no private keys or secrets):

| File | Description |
| --- | --- |
| [`fee-wallet.txt`](fee-wallet.txt) | Public recipient for Farm and LP fees, compiled into the Router. No signer is needed to receive fees. |
| [`mainnet.json`](mainnet.json) | Frozen mainnet Router, Observer, `$LRWA` vanity mint, and fee wallet bindings |
| [`accounts.json`](accounts.json) | Derived mainnet PDAs, Meteora DAMM v2 pool, vaults, and Lean Launch handover accounts (`programs/handover.py --addresses config/mainnet.json`) |
| [`build.json`](build.json) | Reproducible mainnet build manifest: source SHA-256 pins, compiler hashes, stripped ELF hashes, and on-chain deployment signatures |
| [`community-lp.json`](community-lp.json) | Pool #2 Hybrid Permanent Community LP (`C9UQm9xp...`) mainnet addresses, OtterSec `solana-verify` build record, source SHA-256 pins, and deployment/init signatures |
| [`xstocks.json`](xstocks.json) | Fixed-supply `1,000,000 LRWA` tokenomics, `35/25/25/15/0` genesis split, Crop Growth stages, Real Yield Barn terms, MEV Zap config, and all 8 verified mainnet Token-2022 xStocks mints + Pyth Hermes feed IDs |
| [`token-metadata.json`](token-metadata.json) | Public `$LRWA` token metadata (`LeanRWA`, symbol `LRWA`, `6` decimals) |
| [`devnet.json`](devnet.json) | Localnet/devnet program &amp; vanity `...rwa` mint build bindings |
| [`devnet-xstocks.json`](devnet-xstocks.json) | Localnet mock Token-2022 xStocks mint addresses |
