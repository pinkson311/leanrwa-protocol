import { PublicKey } from "@solana/web3.js";

export const TOKEN_PROGRAM_ID = new PublicKey(
  "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
);
export const TOKEN_2022_PROGRAM_ID = new PublicKey(
  "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
);
export const ASSOCIATED_TOKEN_PROGRAM_ID = new PublicKey(
  "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"
);
export const WSOL_MINT = new PublicKey(
  "So11111111111111111111111111111111111111112"
);

/**
 * Official Jito `jitodontfront` marker pubkey.
 * Including this pubkey as a read-only non-signer account on a transaction sent
 * to Jito Block Engine instructs Jito validators to reject any bundle that
 * attempts to place transactions ahead of it (anti-frontrun / anti-sandwich).
 */
export const JITO_DONT_FRONT = new PublicKey(
  "jitodontfront111111111111111111111111111111"
);

export const JITO_TIP_ACCOUNTS: readonly PublicKey[] = [
  new PublicKey("96gYZGLnJYVFmbjzopPSU6QiEV5fGqZNyN9nmNhvrZU5"),
  new PublicKey("HFqU5x63VTqvQss8hp11i4wVV8bD44PvwucfZ2bU7gRe"),
  new PublicKey("Cw8CFyM9FkoMi7K7Crf6HNQqf4uEMzpKw6QNghXLvLkY"),
  new PublicKey("ADaUMid9yfUytqMBgopwjb2DTLSokTSzL1zt6iGPaS49"),
  new PublicKey("DfXygSm4jCyNCybVYYK6DwvWqjKee8pbDmJGcLWNDXjh"),
  new PublicKey("ADuUkR4vqLUMWXxW9gh6D6L8pMSawimctcNZ5pGwDcEt"),
  new PublicKey("DttWaMuVvTiduZRnguLF7jNxTgiMBZ1hyAumKUiL2KRL"),
  new PublicKey("3AVi9Tg9Uo68tJfuvoKvqKNWKkC5wPdSSdeBnizKZ6jT"),
];

export const DEFAULT_JITO_BLOCK_ENGINE_URL =
  "https://mainnet.block-engine.jito.wtf/api/v1";
export const DEFAULT_JUPITER_API_URL = "https://lite-api.jup.ag/swap/v1";
export const DEFAULT_JUPITER_PRICE_URL = "https://api.jup.ag/price/v3";
export const DEFAULT_PYTH_HERMES_URL = "https://hermes.pyth.network";

/**
 * Canonical Solana stablecoin intermediate hops allowed when Jupiter Swap v2
 * builds user-owned ATA setup instructions for SOL <-> xStock routes.
 */
export const ALLOWED_INTERMEDIATE_MINTS: readonly {
  readonly mint: PublicKey;
  readonly tokenProgram: PublicKey;
}[] = [
  {
    mint: new PublicKey("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"), // USDC
    tokenProgram: TOKEN_PROGRAM_ID,
  },
  {
    mint: new PublicKey("Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB"), // USDT
    tokenProgram: TOKEN_PROGRAM_ID,
  },
  {
    mint: new PublicKey("USDSwr9ApdHk5bvJKMjzff41FfuX8bSxdKcR81vTwcA"), // USDS
    tokenProgram: TOKEN_PROGRAM_ID,
  },
  {
    mint: new PublicKey("2u1tszSeqZ3qBWF3uNGPFc8TzMk2tdiwknnRMWGWjGWH"), // USDG
    tokenProgram: TOKEN_2022_PROGRAM_ID,
  },
];

export const SOL_PYTH_FEED_ID =
  "0xef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d";

export const XSTOCK_DECIMALS = 8;

export interface XStockPoolConfig {
  readonly poolId: number;
  readonly symbol: XStockSymbol;
  readonly name: string;
  readonly mint: PublicKey;
  readonly pythFeedId: string;
  readonly decimals: number;
}

export type XStockSymbol =
  | "SPYx"
  | "QQQx"
  | "NVDAx"
  | "TSLAx"
  | "GOOGLx"
  | "GLDx"
  | "COINx"
  | "METAx";

export const XSTOCK_POOLS: readonly XStockPoolConfig[] = [
  {
    poolId: 0,
    symbol: "SPYx",
    name: "SP500 xStock",
    mint: new PublicKey("XsoCS1TfEyfFhfvj8EtZ528L3CaKBDBRqRapnBbDF2W"),
    pythFeedId:
      "0x19e09bb805456ada3979a7d1cbb4b6d63babc3a0f8e8a9509f68afa5c4c11cd5",
    decimals: 8,
  },
  {
    poolId: 1,
    symbol: "QQQx",
    name: "Nasdaq-100 xStock",
    mint: new PublicKey("Xs8S1uUs1zvS2p7iwtsG3b6fkhpvmwz4GYU3gWAmWHZ"),
    pythFeedId:
      "0x9695e2b96ea7b3859da9ed25b7a46a920a776e2fdae19a7bcfdf2b219230452d",
    decimals: 8,
  },
  {
    poolId: 2,
    symbol: "NVDAx",
    name: "NVIDIA xStock",
    mint: new PublicKey("Xsc9qvGR1efVDFGLrVsmkzv3qi45LTBjeUKSPmx9qEh"),
    pythFeedId:
      "0xb1073854ed24cbc755dc527418f52b7d271f6cc967bbf8d8129112b18860a593",
    decimals: 8,
  },
  {
    poolId: 3,
    symbol: "TSLAx",
    name: "Tesla xStock",
    mint: new PublicKey("XsDoVfqeBukxuZHWhdvWHBhgEHjGNst4MLodqsJHzoB"),
    pythFeedId:
      "0x16dad506d7db8da01c87581c87ca897a012a153557d4d578c3b9c9e1bc0632f1",
    decimals: 8,
  },
  {
    poolId: 4,
    symbol: "GOOGLx",
    name: "Alphabet xStock",
    mint: new PublicKey("XsCPL9dNWBMvFtTmwcCA5v3xWPSMEBCszbQdiLLq6aN"),
    pythFeedId:
      "0x5a48c03e9b9cb337801073ed9d166817473697efff0d138874e0f6a33d6d5aa6",
    decimals: 8,
  },
  {
    poolId: 5,
    symbol: "GLDx",
    name: "Gold xStock",
    mint: new PublicKey("Xsv9hRk1z5ystj9MhnA7Lq4vjSsLwzL2nxrwmwtD3re"),
    pythFeedId:
      "0xe190f467043db04548200354889dfe0d9d314c08b8d4e62fabf4d5a3140fecca",
    decimals: 8,
  },
  {
    poolId: 6,
    symbol: "COINx",
    name: "Coinbase xStock",
    mint: new PublicKey("Xs7ZdzSHLU9ftNJsii5fCeJhoRWSC32SQGzGQtePxNu"),
    pythFeedId:
      "0xfee33f2a978bf32dd6b662b65ba8083c6773b494f8401194ec1870c640860245",
    decimals: 8,
  },
  {
    poolId: 7,
    symbol: "METAx",
    name: "Meta xStock",
    mint: new PublicKey("Xsa62P5mvPszXL1krVUnU5ar38bBSVcWAB6fmPCo5Zu"),
    pythFeedId:
      "0x78a3e3b8e676a8f73c439f5d749737034b139bbbe899ba5775216fba596607fe",
    decimals: 8,
  },
];

/**
 * Curated presets for UI tabs: Single (1), Pair (2), Trio (3), Basket (5).
 * Every preset has <= 5 legs so it executes inside 1 atomic Jito Bundle.
 */
export const ZAP_PRESETS: Record<string, readonly XStockSymbol[]> = {
  single_spy: ["SPYx"],
  single_nvda: ["NVDAx"],
  pair_core: ["SPYx", "GLDx"],
  pair_ai: ["NVDAx", "TSLAx"],
  trio_flagship: ["SPYx", "NVDAx", "TSLAx"],
  basket5_rwa: ["SPYx", "NVDAx", "TSLAx", "GOOGLx", "GLDx"],
};

export function getPoolConfig(pool: number | XStockSymbol): XStockPoolConfig {
  const found =
    typeof pool === "number"
      ? XSTOCK_POOLS[pool]
      : XSTOCK_POOLS.find((p) => p.symbol === pool);
  if (!found) {
    throw new Error(`Unknown xStock pool: ${String(pool)}`);
  }
  return found;
}
