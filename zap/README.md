# `@leanrwa/mev-zap` — MEV-Protected SOL Zap & Barn SDK

TypeScript SDK for 1-click atomic SOL zaps into 1–5 Token-2022 xStocks plots plus Real Yield Barn instructions (`Tags 10–15`).

Both direct and delta deposits require the fixed 500 bps fee. The on-chain gross must reach 20 raw units. Withdrawals have no protocol fee.

## Integration

The default SOL entry path uses [Jupiter Swap v2 Build](https://developers.jup.ag/docs/swap/build) behind the web server’s `/api/jupiter/build` endpoint. Set `JUPITER_API_KEY` only on that server. Provide verified release addresses, a mainnet RPC and current Token-2022 scaling factors. The SDK fails closed on unsupported routes. [Jito submission](https://docs.jito.wtf/lowlatencytxnsend/) requires signed transactions. A submission receipt alone does not establish confirmation.

## Execution checks

1. **Jito `jitodontfront` Marker:** Injects `jitodontfront111111111111111111111111111111` to the transaction for Jito ordering checks. This does not guarantee protection against all MEV.
2. **Atomic Jito Bundles (`bundleOnly=true` / `sendBundle`):** Submits 1–5 legs privately to Jito Block Engine, bypassing the public mempool.
3. **Pyth Hermes Equity Fair-Price Guard:** Validates every Jupiter quote against live Pyth US equity/ETF USD feeds (default `≤ 100 bps` max negative deviation).
4. **On-Chain Zero-Dust `Tag 12` (`deposit_delta`):** Stakes exact `live_ata - prior_balance` in the same v0 transaction and reverts atomically (`Custom(7)`) if swap output falls below `min_gross`.

## Run Tests

```sh
npm install
npm test
```
