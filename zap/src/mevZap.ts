import {
  AddressLookupTableAccount,
  Connection,
  ComputeBudgetProgram,
  SystemProgram,
  PublicKey,
  TransactionInstruction,
  TransactionMessage,
  VersionedTransaction,
} from "@solana/web3.js";
import {
  ASSOCIATED_TOKEN_PROGRAM_ID,
  DEFAULT_JITO_BLOCK_ENGINE_URL,
  DEFAULT_JUPITER_API_URL,
  DEFAULT_PYTH_HERMES_URL,
  SOL_PYTH_FEED_ID,
  TOKEN_2022_PROGRAM_ID,
  TOKEN_PROGRAM_ID,
  WSOL_MINT,
  XSTOCK_DECIMALS,
  XStockPoolConfig,
  XStockSymbol,
  getPoolConfig,
} from "./config.js";
import {
  ProtocolAddresses,
  attachJitoDontFront,
  buildDepositDeltaInstruction,
  buildJitoTipInstruction,
  buildWithdrawInstruction,
  createAtaIdempotentInstruction,
  deriveFarmPdas,
} from "./instructions.js";

export interface PythPrice {
  priceUsd: number;
  confUsd: number;
  publishTime: number;
}

export interface JupiterQuoteResponse {
  inputMint: string;
  outputMint: string;
  inAmount: string;
  outAmount: string;
  otherAmountThreshold: string;
  slippageBps: number;
  priceImpactPct: string;
  routePlan: unknown[];
}

interface SerializedIx {
  programId: string;
  accounts: { pubkey: string; isSigner: boolean; isWritable: boolean }[];
  data: string;
}

interface JupiterSwapInstructionsResponse {
  computeBudgetInstructions?: SerializedIx[];
  setupInstructions?: SerializedIx[];
  swapInstruction: SerializedIx;
  cleanupInstruction?: SerializedIx;
  addressLookupTableAddresses?: string[];
}

export interface SolZapOptions {
  connection: Connection;
  protocol: ProtocolAddresses;
  wallet: PublicKey;
  /** Total SOL to zap in lamports (must be >= 10_000_000 per leg recommended). */
  totalSolLamports: bigint;
  /** 1 to 5 target xStocks (fits cleanly inside 1 atomic Jito Bundle). */
  pools: readonly (number | XStockSymbol)[];
  /** Fixed 500 bps deposit fee. Other wire values are rejected. */
  feeBps?: number;
  /** Tight DEX swap slippage cap in bps (default 40 = 0.40%). */
  slippageBps?: number;
  /**
   * Max allowed deviation between Jupiter quote and live Pyth fair equity price
   * in bps (default 100 = 1.00%). Blocks execution during off-hours manipulation.
   */
  maxPythDeviationBps?: number;
  /** Jito validator tip in lamports placed on the final tx (default 50_000 = 0.00005 SOL). */
  jitoTipLamports?: number;
  /** Optional ScaledUiAmount multipliers per pool (defaults to 1.0). */
  scaledMultipliers?: Partial<Record<XStockSymbol, number>>;
  /** Same-origin proxy for Jupiter Swap v2. Keep the Jupiter key on the server. */
  jupiterBuildUrl?: string;
  /** Legacy v1 base URL, only used if explicitly supplied. */
  jupiterApiUrl?: string;
  pythHermesUrl?: string;
}

export interface ZapLegQuote {
  pool: XStockPoolConfig;
  solLamports: bigint;
  quote: JupiterQuoteResponse;
  minOutRaw: bigint;
  expectedFairOutRaw: bigint;
  deviationBps: number;
}

export interface BuiltZapBundle {
  legs: ZapLegQuote[];
  transactions: VersionedTransaction[];
  blockhash: string;
  lastValidBlockHeight: number;
}

export function splitSolLamports(
  totalLamports: bigint,
  pools: readonly (number | XStockSymbol)[]
): { pool: XStockPoolConfig; lamports: bigint }[] {
  if (pools.length < 1 || pools.length > 5) {
    throw new RangeError(
      "An atomic Jito bundle supports 1 to 5 xStocks legs per zap"
    );
  }
  const resolved = pools.map((p) => getPoolConfig(p));
  const ids = new Set(resolved.map((p) => p.poolId));
  if (ids.size !== resolved.length) {
    throw new Error("Duplicate xStock pool in basket");
  }
  const n = BigInt(resolved.length);
  if (totalLamports < n) {
    throw new RangeError("totalLamports too small to split across pools");
  }
  const base = totalLamports / n;
  const rem = totalLamports % n;
  return resolved.map((pool, i) => ({
    pool,
    lamports: base + (BigInt(i) < rem ? 1n : 0n),
  }));
}

/**
 * Verify that the quoted DEX output is within `maxDeviationBps` of the Pyth
 * fair-value equity price to bound adverse execution at quote time.
 */
export function assertFairPriceDeviation(
  quotedOutRaw: bigint,
  expectedFairOutRaw: bigint,
  maxDeviationBps: number
): number {
  if (quotedOutRaw <= 0n || expectedFairOutRaw <= 0n) {
    throw new Error("Invalid non-positive quote or fair-value estimate");
  }
  const diff =
    expectedFairOutRaw > quotedOutRaw
      ? expectedFairOutRaw - quotedOutRaw
      : 0n;
  const deviationBps = Number((diff * 10_000n) / expectedFairOutRaw);
  if (diff * 10_000n > expectedFairOutRaw * BigInt(maxDeviationBps)) {
    throw new Error(
      `MEV/Price Guard triggered: quote is ${deviationBps} bps below Pyth fair value (max ${maxDeviationBps} bps)`
    );
  }
  return deviationBps;
}

export async function fetchPythPrices(
  feedIds: readonly string[],
  hermesUrl: string = DEFAULT_PYTH_HERMES_URL
): Promise<Map<string, PythPrice>> {
  const unique = [...new Set(feedIds.map((id) => id.toLowerCase()))];
  const params = unique.map((id) => `ids[]=${encodeURIComponent(id)}`).join("&");
  const res = await fetch(`${hermesUrl}/v2/updates/price/latest?${params}`);
  if (!res.ok) {
    throw new Error(`Pyth Hermes error ${res.status}: ${await res.text()}`);
  }
  const json = (await res.json()) as {
    parsed: {
      id: string;
      price: { price: string; conf: string; expo: number; publish_time: number };
    }[];
  };
  const out = new Map<string, PythPrice>();
  for (const item of json.parsed ?? []) {
    const scale = 10 ** item.price.expo;
    out.set(`0x${item.id.toLowerCase()}`, {
      priceUsd: Number(item.price.price) * scale,
      confUsd: Number(item.price.conf) * scale,
      publishTime: item.price.publish_time,
    });
  }
  return out;
}

export async function fetchJupiterQuote(
  inputMint: PublicKey,
  outputMint: PublicKey,
  amountRaw: bigint,
  slippageBps: number,
  jupiterApiUrl: string = DEFAULT_JUPITER_API_URL
): Promise<JupiterQuoteResponse> {
  const qs = new URLSearchParams({
    inputMint: inputMint.toBase58(),
    outputMint: outputMint.toBase58(),
    amount: amountRaw.toString(),
    slippageBps: String(slippageBps),
    restrictIntermediateTokens: "true",
    maxAccounts: "42",
  });
  const res = await fetch(`${jupiterApiUrl}/quote?${qs.toString()}`);
  if (!res.ok) {
    throw new Error(`Jupiter quote error ${res.status}: ${await res.text()}`);
  }
  return (await res.json()) as JupiterQuoteResponse;
}

async function fetchJupiterSwapInstructions(
  quoteResponse: JupiterQuoteResponse,
  userPublicKey: PublicKey,
  jupiterApiUrl: string = DEFAULT_JUPITER_API_URL
): Promise<JupiterSwapInstructionsResponse> {
  const res = await fetch(`${jupiterApiUrl}/swap-instructions`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({
      quoteResponse,
      userPublicKey: userPublicKey.toBase58(),
      wrapAndUnwrapSol: true,
      dynamicComputeUnitLimit: true,
      useSharedAccounts: false,
    }),
  });
  if (!res.ok) {
    throw new Error(
      `Jupiter swap-instructions error ${res.status}: ${await res.text()}`
    );
  }
  return (await res.json()) as JupiterSwapInstructionsResponse;
}

function deserializeIx(ix: SerializedIx): TransactionInstruction {
  return new TransactionInstruction({
    programId: new PublicKey(ix.programId),
    keys: ix.accounts.map((a) => ({
      pubkey: new PublicKey(a.pubkey),
      isSigner: a.isSigner,
      isWritable: a.isWritable,
    })),
    data: Buffer.from(ix.data, "base64"),
  });
}

async function loadLookupTables(
  connection: Connection,
  addresses: readonly string[]
): Promise<AddressLookupTableAccount[]> {
  if (!addresses.length) return [];
  const keys = [...new Set(addresses)].map((a) => new PublicKey(a));
  const infos = await connection.getMultipleAccountsInfo(keys);
  const tables: AddressLookupTableAccount[] = [];
  for (let i = 0; i < keys.length; i++) {
    const info = infos[i];
    if (!info) throw new Error("Missing address lookup table");
    {
      tables.push(
        new AddressLookupTableAccount({
          key: keys[i],
          state: AddressLookupTableAccount.deserialize(info.data),
        })
      );
    }
  }
  return tables;
}

async function readTokenBalanceRaw(
  connection: Connection,
  tokenAccount: PublicKey
): Promise<bigint> {
  const info = await connection.getAccountInfo(tokenAccount);
  if (!info) return 0n;
  if (!info.owner.equals(TOKEN_2022_PROGRAM_ID) || info.data.length < 165) throw new Error("Invalid xStock ATA");
  return info.data.readBigUInt64LE(64);
}

/**
 * Fetch Token-2022 ScaledUiAmount multiplier on-chain so xStocks with accrued
 * dividends or splits (e.g. SPYx ~1.00977) pass the Pyth fair-value guard.
 * Returns 1.0 when the connection does not expose parsed Token-2022 data.
 */
export async function fetchScaledUiMultiplier(
  connection: Connection,
  mint: PublicKey,
  nowSec: number = Date.now() / 1000,
  strict: boolean = true
): Promise<number> {
  const fn = (connection as Partial<Pick<Connection, "getParsedAccountInfo">>).getParsedAccountInfo;
  if (typeof fn !== "function") {
    if (strict) throw new Error("Connection cannot verify Token-2022 scaledUiAmount multiplier");
    return 1.0;
  }
  const res = await fn.call(connection, mint, "confirmed");
  const info = res?.value;
  if (!info || !info.owner.equals(TOKEN_2022_PROGRAM_ID) || !("parsed" in info.data)) {
    if (strict) throw new Error("Missing or unparsed Token-2022 xStock mint");
    return 1.0;
  }
  const parsed = (info.data as { parsed?: { info?: { extensions?: { extension: string; state?: Record<string, string | number> }[] } } }).parsed?.info;
  const scale = parsed?.extensions?.find((e) => e.extension === "scaledUiAmountConfig")?.state;
  if (!scale) {
    if (strict) throw new Error("Missing xStock scaledUiAmountConfig extension");
    return 1.0;
  }
  const effective = Number(scale.newMultiplierEffectiveTimestamp);
  const value = Number(effective > 0 && effective <= nowSec ? scale.newMultiplier : scale.multiplier);
  if (!Number.isFinite(value) || value <= 0) {
    throw new Error("Invalid xStock scaledUiAmount multiplier");
  }
  return value;
}

const JUPITER_V6_PROGRAM_ID = "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4";

function assertFreshPythPrice(price: PythPrice): void {
  const age = Date.now() / 1000 - price.publishTime;
  if (![price.priceUsd, price.confUsd, age].every(Number.isFinite)
      || age < -5 || age > 60 || price.confUsd < 0 || price.confUsd > price.priceUsd * 0.01) {
    throw new Error("Stale or uncertain Pyth price. Try during market hours.");
  }
}

/**
 * Build a 1..=5 leg MEV-protected atomic SOL Zap bundle:
 *  - Quotes Jupiter with tight slippage (`40 bps` default)
 *  - Validates every leg against live Pyth Hermes equity USD prices (`<= 100 bps` default)
 *  - Adds `jitodontfront` to every transaction
 *  - Appends Router Tag 12 (`deposit_delta`) in the SAME tx (zero leftover dust + on-chain `min_gross` guard)
 *  - Attaches Jito tip to the final tx for atomic block-builder inclusion
 */
export async function buildProtectedSolZapBundle(
  opts: SolZapOptions
): Promise<BuiltZapBundle> {
  const feeBps = opts.feeBps ?? 500;
  const slippageBps = opts.slippageBps ?? 40;
  const maxPythDeviationBps = opts.maxPythDeviationBps ?? 100;
  const jitoTipLamports = opts.jitoTipLamports ?? 50_000;
  if (![feeBps, slippageBps, maxPythDeviationBps, jitoTipLamports].every(Number.isSafeInteger)
      || feeBps !== 500 || slippageBps < 0 || slippageBps > 100
      || maxPythDeviationBps < 0 || maxPythDeviationBps > 100 || jitoTipLamports < 1000) {
    throw new Error("Invalid fee, slippage, guard or tip");
  }
  const buildUrl = opts.jupiterBuildUrl ?? "/api/jupiter/build";
  const builds: JupiterSwapInstructionsResponse[] = [];
  const pythHermesUrl = opts.pythHermesUrl ?? DEFAULT_PYTH_HERMES_URL;

  const splits = splitSolLamports(opts.totalSolLamports, opts.pools);

  // 1. Fetch live Pyth prices for SOL + every target xStock equity.
  const pythMap = await fetchPythPrices(
    [SOL_PYTH_FEED_ID, ...splits.map((s) => s.pool.pythFeedId)],
    pythHermesUrl
  );
  const solPrice = pythMap.get(SOL_PYTH_FEED_ID.toLowerCase());
  if (!solPrice || solPrice.priceUsd <= 0) {
    throw new Error("Missing live Pyth SOL/USD price");
  }

  // 2. Fetch Jupiter quotes & enforce Pyth fair-value price guard per leg.
  const legQuotes: ZapLegQuote[] = [];
  for (const { pool, lamports } of splits) {
    const eqPrice = pythMap.get(pool.pythFeedId.toLowerCase());
    if (!eqPrice || eqPrice.priceUsd <= 0) {
      throw new Error(`Missing live Pyth equity price for ${pool.symbol}`);
    }
    const query = new URLSearchParams({
      inputMint: WSOL_MINT.toBase58(), outputMint: pool.mint.toBase58(),
      amount: String(lamports), taker: opts.wallet.toBase58(),
      slippageBps: String(slippageBps), maxAccounts: "32",
    });
    let quote: JupiterQuoteResponse;
    if (opts.jupiterApiUrl && !opts.jupiterBuildUrl) {
      quote = await fetchJupiterQuote(WSOL_MINT, pool.mint, lamports, slippageBps, opts.jupiterApiUrl);
      builds.push(await fetchJupiterSwapInstructions(quote, opts.wallet, opts.jupiterApiUrl));
    } else {
      const res = await fetch(`${buildUrl}?${query}`, {signal: AbortSignal.timeout(12_000)});
      if (!res.ok) throw new Error(`Jupiter build unavailable (${res.status})`);
      const built = await res.json() as JupiterQuoteResponse & JupiterSwapInstructionsResponse & {
        addressesByLookupTableAddress?: Record<string, string[]>;
        otherInstructions?: SerializedIx[];
        tipInstruction?: SerializedIx;
      };
      if (!built.swapInstruction || built.tipInstruction || built.otherInstructions?.length)
        throw new Error("Unsupported Jupiter route instructions");
      quote = built;
      builds.push({...built, addressLookupTableAddresses: Object.keys(built.addressesByLookupTableAddress ?? {})});
    }
    if (quote.inputMint !== WSOL_MINT.toBase58() || quote.outputMint !== pool.mint.toBase58()
        || quote.inAmount !== String(lamports) || quote.slippageBps !== slippageBps
        || !quote.routePlan?.length || BigInt(quote.otherAmountThreshold) > BigInt(quote.outAmount)
        || BigInt(quote.otherAmountThreshold) < BigInt(quote.outAmount)*BigInt(10_000-slippageBps)/10_000n)
      throw new Error("Jupiter quote does not match the requested swap");
    for (const price of [solPrice, eqPrice]) {
      assertFreshPythPrice(price);
    }
    const mult =
      opts.scaledMultipliers?.[pool.symbol] ??
      (await fetchScaledUiMultiplier(opts.connection, pool.mint));
    if (!Number.isFinite(mult) || mult <= 0) throw new Error("Invalid scaled UI multiplier");
    const solUsdValue = (Number(lamports) / 1e9) * solPrice.priceUsd;
    const expectedRawFloat =
      (solUsdValue / (eqPrice.priceUsd * mult)) * 10 ** XSTOCK_DECIMALS;
    const expectedFairOutRaw = BigInt(Math.floor(expectedRawFloat));
    const quotedOutRaw = BigInt(quote.outAmount);
    const minOutRaw = BigInt(quote.otherAmountThreshold);
    // Apply the price floor to the worst allowed fill, not just the displayed estimate.
    assertFairPriceDeviation(minOutRaw, expectedFairOutRaw, maxPythDeviationBps);
    const deviationBps = assertFairPriceDeviation(
      quotedOutRaw,
      expectedFairOutRaw,
      maxPythDeviationBps
    );
    legQuotes.push({
      pool,
      solLamports: lamports,
      quote,
      minOutRaw,
      expectedFairOutRaw,
      deviationBps,
    });
  }

  // 3. Build one VersionedTransaction (v0) per leg sharing the same recent blockhash.
  const { blockhash, lastValidBlockHeight } =
    await opts.connection.getLatestBlockhash("confirmed");

  const transactions: VersionedTransaction[] = [];
  for (let i = 0; i < legQuotes.length; i++) {
    const leg = legQuotes[i];
    const pdas = deriveFarmPdas(opts.protocol, leg.pool.poolId, opts.wallet);
    const priorBalance = await readTokenBalanceRaw(
      opts.connection,
      pdas.userXstockAta
    );
    const swapRes = builds[i];
    if (swapRes.swapInstruction.programId !== JUPITER_V6_PROGRAM_ID)
      throw new Error("Unexpected swap program");
    const luts = await loadLookupTables(
      opts.connection,
      swapRes.addressLookupTableAddresses ?? []
    );

    const instructions: TransactionInstruction[] = [];
    // Use our own limit for the complete transaction including farm settlement.
    instructions.push(attachJitoDontFront(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 })));
    instructions.push(createAtaIdempotentInstruction(opts.wallet, opts.wallet, leg.pool.mint, TOKEN_2022_PROGRAM_ID));
    const getMulti = (opts.connection as Partial<Pick<Connection, "getMultipleAccountsInfo">>).getMultipleAccountsInfo;
    if (typeof getMulti === "function") {
      const targetAtas = [
        { ata: pdas.farmVault, owner: pdas.farm },
        { ata: pdas.feeAta, owner: opts.protocol.feeWallet },
        { ata: pdas.barnXstockVault, owner: pdas.barn },
      ];
      const infos = await getMulti.call(opts.connection, targetAtas.map((t) => t.ata), "confirmed");
      for (let k = 0; k < targetAtas.length; k++) {
        if (!infos[k]) {
          instructions.push(
            createAtaIdempotentInstruction(opts.wallet, targetAtas[k].owner, leg.pool.mint, TOKEN_2022_PROGRAM_ID)
          );
        }
      }
    }
    const wsol = PublicKey.findProgramAddressSync(
      [opts.wallet.toBuffer(), TOKEN_PROGRAM_ID.toBuffer(), WSOL_MINT.toBuffer()],
      ASSOCIATED_TOKEN_PROGRAM_ID
    )[0];
    let wrapped = 0n;
    for (const setup of swapRes.setupInstructions ?? []) {
      const ix = deserializeIx(setup);
      if (ix.programId.equals(SystemProgram.programId) && ix.data.length === 12 &&
          ix.data.readUInt32LE(0) === 2 && ix.keys[0]?.pubkey.equals(opts.wallet) &&
          ix.keys[1]?.pubkey.equals(wsol)) {
        wrapped += ix.data.readBigUInt64LE(4);
      } else if (ix.programId.equals(TOKEN_PROGRAM_ID) && ix.data.length === 1 &&
                 ix.data[0] === 17 && ix.keys[0]?.pubkey.equals(wsol)) {
        // SyncNative
      } else if (ix.programId.equals(ASSOCIATED_TOKEN_PROGRAM_ID) &&
                 ix.keys[0]?.pubkey.equals(opts.wallet) && ix.keys[2]?.pubkey.equals(opts.wallet) &&
                 (ix.keys[1]?.pubkey.equals(wsol) || ix.keys[1]?.pubkey.equals(pdas.userXstockAta))) {
        // Rebuild as idempotent, including when the output ATA already exists.
        if (ix.keys[1].pubkey.equals(wsol))
          instructions.push(createAtaIdempotentInstruction(opts.wallet, opts.wallet, WSOL_MINT, TOKEN_PROGRAM_ID));
        continue;
      } else throw new Error("Unsupported Jupiter setup");
      instructions.push(ix);
    }
    if (wrapped !== leg.solLamports) throw new Error("Incorrect native SOL input");
    instructions.push(deserializeIx(swapRes.swapInstruction));
    if (swapRes.cleanupInstruction) {
      const ix = deserializeIx(swapRes.cleanupInstruction);
      if (!ix.programId.equals(TOKEN_PROGRAM_ID) || ix.data.length !== 1 || ix.data[0] !== 9 ||
          !ix.keys[0]?.pubkey.equals(wsol) || !ix.keys[1]?.pubkey.equals(opts.wallet) ||
          !ix.keys[2]?.pubkey.equals(opts.wallet)) throw new Error("Unsupported Jupiter cleanup");
      instructions.push(ix);
    }
    // Atomic Router Tag 12 (`deposit_delta`): stakes 100% of swap output, reverts if < minOutRaw.
    instructions.push(
      buildDepositDeltaInstruction(
        opts.protocol,
        opts.wallet,
        leg.pool.poolId,
        leg.minOutRaw,
        priorBalance,
        feeBps
      )
    );
    // Attach Jito validator tip on the final transaction of the bundle.
    if (i === legQuotes.length - 1) {
      instructions.push(buildJitoTipInstruction(opts.wallet, jitoTipLamports));
    }

    const msg = new TransactionMessage({
      payerKey: opts.wallet,
      recentBlockhash: blockhash,
      instructions,
    }).compileToV0Message(luts);
    const tx = new VersionedTransaction(msg);
    if (msg.header.numRequiredSignatures !== 1 || tx.serialize().length > 1232)
      throw new Error("Unsupported signer or transaction size");
    transactions.push(tx);
  }

  return {
    legs: legQuotes,
    transactions,
    blockhash,
    lastValidBlockHeight,
  };
}

/**
 * Build a 1-click MEV-protected Zap Out tx:
 *   Router Tag 11 (withdraw xStock + transfer LRWA) -> Jupiter Swap (xStock -> SOL) + `jitodontfront` + Pyth guard + Jito tip.
 */
export async function buildProtectedZapOutTx(opts: {
  connection: Connection;
  protocol: ProtocolAddresses;
  wallet: PublicKey;
  pool: number | XStockSymbol;
  stakedPrincipalRaw: bigint;
  expectedOutRaw?: bigint;
  slippageBps?: number;
  maxPythDeviationBps?: number;
  jitoTipLamports?: number;
  scaledMultiplier?: number;
  jupiterBuildUrl?: string;
  jupiterApiUrl?: string;
  pythHermesUrl?: string;
}): Promise<{ tx: VersionedTransaction; quote: JupiterQuoteResponse }> {
  const poolCfg = getPoolConfig(opts.pool);
  const slippageBps = opts.slippageBps ?? 40;
  const maxPythDeviationBps = opts.maxPythDeviationBps ?? 100;
  const jitoTipLamports = opts.jitoTipLamports ?? 50_000;
  if (![slippageBps, maxPythDeviationBps, jitoTipLamports].every(Number.isSafeInteger)
      || slippageBps < 0 || slippageBps > 100
      || maxPythDeviationBps < 0 || maxPythDeviationBps > 100 || jitoTipLamports < 1000) {
    throw new Error("Invalid slippage, guard or tip");
  }
  if (opts.stakedPrincipalRaw <= 0n || opts.stakedPrincipalRaw > 0xffff_ffff_ffff_ffffn) {
    throw new RangeError("stakedPrincipalRaw must be a positive u64");
  }
  const swapAmountRaw = opts.expectedOutRaw ?? opts.stakedPrincipalRaw;
  if (swapAmountRaw <= 0n || swapAmountRaw > opts.stakedPrincipalRaw) {
    throw new RangeError("expectedOutRaw must be positive and at most stakedPrincipalRaw");
  }
  const pythHermesUrl = opts.pythHermesUrl ?? DEFAULT_PYTH_HERMES_URL;
  const buildUrl = opts.jupiterBuildUrl ?? "/api/jupiter/build";

  // 1. Validate live Pyth fair value before trusting any swap route.
  const pythMap = await fetchPythPrices([SOL_PYTH_FEED_ID, poolCfg.pythFeedId], pythHermesUrl);
  const solPrice = pythMap.get(SOL_PYTH_FEED_ID.toLowerCase());
  const eqPrice = pythMap.get(poolCfg.pythFeedId.toLowerCase());
  if (!solPrice || solPrice.priceUsd <= 0 || !eqPrice || eqPrice.priceUsd <= 0) {
    throw new Error(`Missing live Pyth price for SOL or ${poolCfg.symbol}`);
  }
  assertFreshPythPrice(solPrice);
  assertFreshPythPrice(eqPrice);
  const mult = opts.scaledMultiplier ?? (await fetchScaledUiMultiplier(opts.connection, poolCfg.mint));
  if (!Number.isFinite(mult) || mult <= 0) throw new Error("Invalid scaled UI multiplier");

  // 2. Fetch Jupiter v2 /build (or explicitly supplied v1 endpoint).
  let quote: JupiterQuoteResponse;
  let swapRes: JupiterSwapInstructionsResponse;
  if (opts.jupiterApiUrl && !opts.jupiterBuildUrl) {
    quote = await fetchJupiterQuote(
      poolCfg.mint, WSOL_MINT, swapAmountRaw, slippageBps, opts.jupiterApiUrl
    );
    swapRes = await fetchJupiterSwapInstructions(quote, opts.wallet, opts.jupiterApiUrl);
  } else {
    const query = new URLSearchParams({
      inputMint: poolCfg.mint.toBase58(),
      outputMint: WSOL_MINT.toBase58(),
      amount: String(swapAmountRaw),
      taker: opts.wallet.toBase58(),
      slippageBps: String(slippageBps),
      maxAccounts: "32",
    });
    const res = await fetch(`${buildUrl}?${query}`, { signal: AbortSignal.timeout(12_000) });
    if (!res.ok) throw new Error(`Jupiter build unavailable (${res.status})`);
    const built = await res.json() as JupiterQuoteResponse & JupiterSwapInstructionsResponse & {
      addressesByLookupTableAddress?: Record<string, string[]>;
      otherInstructions?: SerializedIx[];
      tipInstruction?: SerializedIx;
    };
    if (!built.swapInstruction || built.tipInstruction || built.otherInstructions?.length) {
      throw new Error("Unsupported Jupiter route instructions");
    }
    quote = built;
    swapRes = {
      ...built,
      addressLookupTableAddresses: Object.keys(built.addressesByLookupTableAddress ?? {}),
    };
  }
  if (quote.inputMint !== poolCfg.mint.toBase58() || quote.outputMint !== WSOL_MINT.toBase58()
      || quote.inAmount !== String(swapAmountRaw) || quote.slippageBps !== slippageBps
      || !quote.routePlan?.length || BigInt(quote.otherAmountThreshold) > BigInt(quote.outAmount)
      || BigInt(quote.otherAmountThreshold) < BigInt(quote.outAmount) * BigInt(10_000 - slippageBps) / 10_000n) {
    throw new Error("Jupiter quote does not match the requested swap");
  }
  const expectedFairOutLamports = BigInt(
    Math.floor(((Number(swapAmountRaw) / 10 ** XSTOCK_DECIMALS) * eqPrice.priceUsd * mult / solPrice.priceUsd) * 1e9)
  );
  assertFairPriceDeviation(BigInt(quote.otherAmountThreshold), expectedFairOutLamports, maxPythDeviationBps);
  assertFairPriceDeviation(BigInt(quote.outAmount), expectedFairOutLamports, maxPythDeviationBps);
  if (swapRes.swapInstruction.programId !== JUPITER_V6_PROGRAM_ID) {
    throw new Error("Unexpected swap program");
  }

  const luts = await loadLookupTables(
    opts.connection,
    swapRes.addressLookupTableAddresses ?? []
  );
  const wsol = PublicKey.findProgramAddressSync(
    [opts.wallet.toBuffer(), TOKEN_PROGRAM_ID.toBuffer(), WSOL_MINT.toBuffer()],
    ASSOCIATED_TOKEN_PROGRAM_ID
  )[0];
  const pdas = deriveFarmPdas(opts.protocol, poolCfg.poolId, opts.wallet);

  // 3. Build guarded transaction: ignore untrusted computeBudgetInstructions & allowlist setup/cleanup.
  const instructions: TransactionInstruction[] = [
    attachJitoDontFront(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 })),
    createAtaIdempotentInstruction(opts.wallet, opts.wallet, opts.protocol.rewardMint, TOKEN_PROGRAM_ID),
    createAtaIdempotentInstruction(opts.wallet, opts.wallet, poolCfg.mint, TOKEN_2022_PROGRAM_ID),
    buildWithdrawInstruction(opts.protocol, opts.wallet, poolCfg.poolId),
  ];
  for (const setup of swapRes.setupInstructions ?? []) {
    const ix = deserializeIx(setup);
    if (ix.programId.equals(ASSOCIATED_TOKEN_PROGRAM_ID)
        && ix.keys[0]?.pubkey.equals(opts.wallet) && ix.keys[2]?.pubkey.equals(opts.wallet)
        && (ix.keys[1]?.pubkey.equals(wsol) || ix.keys[1]?.pubkey.equals(pdas.userXstockAta))) {
      if (ix.keys[1].pubkey.equals(wsol)) {
        instructions.push(createAtaIdempotentInstruction(opts.wallet, opts.wallet, WSOL_MINT, TOKEN_PROGRAM_ID));
      }
      continue;
    }
    throw new Error("Unsupported Jupiter setup");
  }
  instructions.push(deserializeIx(swapRes.swapInstruction));
  if (swapRes.cleanupInstruction) {
    const ix = deserializeIx(swapRes.cleanupInstruction);
    if (!ix.programId.equals(TOKEN_PROGRAM_ID) || ix.data.length !== 1 || ix.data[0] !== 9
        || !ix.keys[0]?.pubkey.equals(wsol) || !ix.keys[1]?.pubkey.equals(opts.wallet)
        || !ix.keys[2]?.pubkey.equals(opts.wallet)) {
      throw new Error("Unsupported Jupiter cleanup");
    }
    instructions.push(ix);
  }
  instructions.push(buildJitoTipInstruction(opts.wallet, jitoTipLamports));

  const { blockhash } = await opts.connection.getLatestBlockhash("confirmed");
  const msg = new TransactionMessage({
    payerKey: opts.wallet,
    recentBlockhash: blockhash,
    instructions,
  }).compileToV0Message(luts);
  const tx = new VersionedTransaction(msg);
  if (msg.header.numRequiredSignatures !== 1 || tx.serialize().length > 1232) {
    throw new Error("Unsupported signer or transaction size");
  }

  return { tx, quote };
}

/**
 * Submit 1..=5 signed VersionedTransactions atomically through Jito Block Engine
 * (`sendBundle` for multi-leg baskets, or `sendTransaction?bundleOnly=true` for 1 tx).
 * Never broadcasts to the public mempool.
 */
export async function sendProtectedViaJito(
  signedTransactions: readonly VersionedTransaction[],
  jitoBlockEngineUrl: string = DEFAULT_JITO_BLOCK_ENGINE_URL
): Promise<string> {
  if (signedTransactions.length < 1 || signedTransactions.length > 5) {
    throw new RangeError("Jito supports 1 to 5 transactions per bundle");
  }
  const encoded = signedTransactions.map((tx) =>
    Buffer.from(tx.serialize()).toString("base64")
  );
  const isSingle = encoded.length === 1;
  const endpoint = isSingle
    ? `${jitoBlockEngineUrl}/transactions?bundleOnly=true`
    : `${jitoBlockEngineUrl}/bundles`;
  const body = isSingle
    ? {
        jsonrpc: "2.0",
        id: 1,
        method: "sendTransaction",
        params: [encoded[0], { encoding: "base64" }],
      }
    : {
        jsonrpc: "2.0",
        id: 1,
        method: "sendBundle",
        params: [encoded, { encoding: "base64" }],
      };

  const res = await fetch(endpoint, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  });
  const json = (await res.json()) as {
    result?: string;
    error?: { code: number; message: string };
  };
  if (!res.ok || json.error || !json.result) {
    throw new Error(
      `Jito submission failed: ${json.error?.message ?? res.statusText}`
    );
  }
  return json.result;
}
