import {
  AccountMeta,
  PublicKey,
  SystemProgram,
  TransactionInstruction,
} from "@solana/web3.js";
import {
  ASSOCIATED_TOKEN_PROGRAM_ID,
  JITO_DONT_FRONT,
  JITO_TIP_ACCOUNTS,
  TOKEN_2022_PROGRAM_ID,
  TOKEN_PROGRAM_ID,
  XStockPoolConfig,
  XStockSymbol,
  getPoolConfig,
} from "./config.js";

export interface ProtocolAddresses {
  router: PublicKey;
  rewardMint: PublicKey;
  feeWallet: PublicKey;
}

export function deriveAta(
  owner: PublicKey,
  mint: PublicKey,
  tokenProgram: PublicKey = TOKEN_2022_PROGRAM_ID
): PublicKey {
  return PublicKey.findProgramAddressSync(
    [owner.toBuffer(), tokenProgram.toBuffer(), mint.toBuffer()],
    ASSOCIATED_TOKEN_PROGRAM_ID
  )[0];
}

export function deriveFarmPdas(
  protocol: ProtocolAddresses,
  pool: number | XStockSymbol,
  wallet: PublicKey
): {
  config: XStockPoolConfig;
  farm: PublicKey;
  farmLrwaVault: PublicKey;
  liquidityVault: PublicKey;
  barn: PublicKey;
  barnLrwaVault: PublicKey;
  barnStake: PublicKey;
  barnXstockVault: PublicKey;
  mintPda: PublicKey;
  stake: PublicKey;
  farmVault: PublicKey;
  feeAta: PublicKey;
  userXstockAta: PublicKey;
  userRewardAta: PublicKey;
} {
  const config = getPoolConfig(pool);
  const [farm] = PublicKey.findProgramAddressSync(
    [Buffer.from("farm")],
    protocol.router
  );
  const [farmLrwaVault] = PublicKey.findProgramAddressSync(
    [Buffer.from("farm_vault")],
    protocol.router
  );
  const [liquidityVault] = PublicKey.findProgramAddressSync(
    [Buffer.from("liquidity_vault")],
    protocol.router
  );
  const [barn] = PublicKey.findProgramAddressSync(
    [Buffer.from("barn")],
    protocol.router
  );
  const [barnLrwaVault] = PublicKey.findProgramAddressSync(
    [Buffer.from("barn_lrwa")],
    protocol.router
  );
  const [barnStake] = PublicKey.findProgramAddressSync(
    [Buffer.from("barn_stake"), wallet.toBuffer()],
    protocol.router
  );
  const [mintPda] = PublicKey.findProgramAddressSync(
    [Buffer.from("mint")],
    protocol.router
  );
  const [stake] = PublicKey.findProgramAddressSync(
    [Buffer.from("stake"), Buffer.from([config.poolId]), wallet.toBuffer()],
    protocol.router
  );
  return {
    config,
    farm,
    farmLrwaVault,
    liquidityVault,
    barn,
    barnLrwaVault,
    barnStake,
    barnXstockVault: deriveAta(barn, config.mint, TOKEN_2022_PROGRAM_ID),
    mintPda,
    stake,
    farmVault: deriveAta(farm, config.mint, TOKEN_2022_PROGRAM_ID),
    feeAta: deriveAta(protocol.feeWallet, config.mint, TOKEN_2022_PROGRAM_ID),
    userXstockAta: deriveAta(wallet, config.mint, TOKEN_2022_PROGRAM_ID),
    userRewardAta: deriveAta(wallet, protocol.rewardMint, TOKEN_PROGRAM_ID),
  };
}

export function createAtaIdempotentInstruction(
  payer: PublicKey,
  owner: PublicKey,
  mint: PublicKey,
  tokenProgram: PublicKey = TOKEN_2022_PROGRAM_ID
): TransactionInstruction {
  const ata = deriveAta(owner, mint, tokenProgram);
  return new TransactionInstruction({
    programId: ASSOCIATED_TOKEN_PROGRAM_ID,
    keys: [
      { pubkey: payer, isSigner: true, isWritable: true },
      { pubkey: ata, isSigner: false, isWritable: true },
      { pubkey: owner, isSigner: false, isWritable: false },
      { pubkey: mint, isSigner: false, isWritable: false },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
      { pubkey: tokenProgram, isSigner: false, isWritable: false },
    ],
    data: Buffer.from([1]), // CreateIdempotent
  });
}

/** Minimum farm deposit (0.01 xStock at 8 decimals) to deter dust sniping. */
export const MIN_DEPOSIT_GROSS = 1_000_000n;

function depositKeys(
  wallet: PublicKey,
  pdas: ReturnType<typeof deriveFarmPdas>,
  extraAccounts: readonly AccountMeta[] = []
) {
  return [
    { pubkey: wallet, isSigner: true, isWritable: true },
    { pubkey: pdas.farm, isSigner: false, isWritable: true },
    { pubkey: pdas.stake, isSigner: false, isWritable: true },
    { pubkey: pdas.config.mint, isSigner: false, isWritable: false },
    { pubkey: pdas.userXstockAta, isSigner: false, isWritable: true },
    { pubkey: pdas.farmVault, isSigner: false, isWritable: true },
    { pubkey: pdas.feeAta, isSigner: false, isWritable: true },
    { pubkey: TOKEN_2022_PROGRAM_ID, isSigner: false, isWritable: false },
    { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    { pubkey: pdas.barn, isSigner: false, isWritable: true },
    { pubkey: pdas.barnXstockVault, isSigner: false, isWritable: true },
    ...extraAccounts,
  ];
}

/**
 * Router Tag 10: Direct xStock deposit (`[10, pool_id: u8, gross: u64, fee_bps: u16]`, 11+ accounts).
 */
export function buildDepositInstruction(
  protocol: ProtocolAddresses,
  wallet: PublicKey,
  pool: number | XStockSymbol,
  grossRaw: bigint,
  feeBps: number = 500,
  extraAccounts: readonly AccountMeta[] = []
): TransactionInstruction {
  if (grossRaw < MIN_DEPOSIT_GROSS || grossRaw > 0xffff_ffff_ffff_ffffn) {
    throw new RangeError("grossRaw must be a u64 of at least 1,000,000 units (0.01 xStock)");
  }
  if (feeBps !== 500) {
    throw new RangeError("Fixed deposit fee is 500 bps");
  }
  const pdas = deriveFarmPdas(protocol, pool, wallet);
  const data = Buffer.alloc(12);
  data.writeUInt8(10, 0);
  data.writeUInt8(pdas.config.poolId, 1);
  data.writeBigUInt64LE(grossRaw, 2);
  data.writeUInt16LE(feeBps, 10);
  return new TransactionInstruction({
    programId: protocol.router,
    keys: depositKeys(wallet, pdas, extraAccounts),
    data,
  });
}

/**
 * Router Tag 12: Zero-dust atomic SOL-Zap deposit delta (11+ accounts).
 */
export function buildDepositDeltaInstruction(
  protocol: ProtocolAddresses,
  wallet: PublicKey,
  pool: number | XStockSymbol,
  minGrossRaw: bigint,
  priorBalanceRaw: bigint = 0n,
  feeBps: number = 500,
  extraAccounts: readonly AccountMeta[] = []
): TransactionInstruction {
  if (minGrossRaw <= 0n || minGrossRaw > 0xffff_ffff_ffff_ffffn) {
    throw new RangeError("minGrossRaw must be a positive u64");
  }
  if (priorBalanceRaw < 0n || priorBalanceRaw > 0xffff_ffff_ffff_ffffn) {
    throw new RangeError("priorBalanceRaw must be a u64");
  }
  if (feeBps !== 500) {
    throw new RangeError("Fixed deposit fee is 500 bps");
  }
  const pdas = deriveFarmPdas(protocol, pool, wallet);
  const data = Buffer.alloc(20);
  data.writeUInt8(12, 0);
  data.writeUInt8(pdas.config.poolId, 1);
  data.writeBigUInt64LE(minGrossRaw, 2);
  data.writeBigUInt64LE(priorBalanceRaw, 10);
  data.writeUInt16LE(feeBps, 18);
  return new TransactionInstruction({
    programId: protocol.router,
    keys: depositKeys(wallet, pdas, extraAccounts),
    data,
  });
}

/**
 * Router Tag 11: Full xStock withdrawal + Fixed-Vault LRWA harvest (Crop Growth & <48h burn).
 */
export function buildWithdrawInstruction(
  protocol: ProtocolAddresses,
  wallet: PublicKey,
  pool: number | XStockSymbol,
  extraAccounts: readonly AccountMeta[] = []
): TransactionInstruction {
  const pdas = deriveFarmPdas(protocol, pool, wallet);
  return new TransactionInstruction({
    programId: protocol.router,
    keys: [
      { pubkey: wallet, isSigner: true, isWritable: true },
      { pubkey: pdas.farm, isSigner: false, isWritable: true },
      { pubkey: pdas.stake, isSigner: false, isWritable: true },
      { pubkey: pdas.config.mint, isSigner: false, isWritable: false },
      { pubkey: pdas.farmVault, isSigner: false, isWritable: true },
      { pubkey: pdas.userXstockAta, isSigner: false, isWritable: true },
      { pubkey: TOKEN_2022_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: protocol.rewardMint, isSigner: false, isWritable: true },
      { pubkey: pdas.userRewardAta, isSigner: false, isWritable: true },
      { pubkey: pdas.farmLrwaVault, isSigner: false, isWritable: true },
      { pubkey: TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
      ...extraAccounts,
    ],
    data: Buffer.from([11, pdas.config.poolId]),
  });
}

/**
 * Router Tag 13: Stake fixed-supply $LRWA in the Real Yield Barn (8 accounts).
 */
export function buildBarnStakeInstruction(
  protocol: ProtocolAddresses,
  wallet: PublicKey,
  amountRaw: bigint
): TransactionInstruction {
  if (amountRaw <= 0n || amountRaw > 0xffff_ffff_ffff_ffffn) {
    throw new RangeError("amountRaw must be a positive u64");
  }
  const pdas = deriveFarmPdas(protocol, 0, wallet);
  const data = Buffer.alloc(9);
  data.writeUInt8(13, 0);
  data.writeBigUInt64LE(amountRaw, 1);
  return new TransactionInstruction({
    programId: protocol.router,
    keys: [
      { pubkey: wallet, isSigner: true, isWritable: true },
      { pubkey: pdas.barn, isSigner: false, isWritable: true },
      { pubkey: pdas.barnStake, isSigner: false, isWritable: true },
      { pubkey: protocol.rewardMint, isSigner: false, isWritable: false },
      { pubkey: pdas.userRewardAta, isSigner: false, isWritable: true },
      { pubkey: pdas.barnLrwaVault, isSigner: false, isWritable: true },
      { pubkey: TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    ],
    data,
  });
}

/**
 * Router Tag 14: Claim real xStock fee yield from the Real Yield Barn (7+ accounts).
 */
export function buildBarnClaimInstruction(
  protocol: ProtocolAddresses,
  wallet: PublicKey,
  pool: number | XStockSymbol,
  extraAccounts: readonly AccountMeta[] = []
): TransactionInstruction {
  const pdas = deriveFarmPdas(protocol, pool, wallet);
  return new TransactionInstruction({
    programId: protocol.router,
    keys: [
      { pubkey: wallet, isSigner: true, isWritable: true },
      { pubkey: pdas.barn, isSigner: false, isWritable: true },
      { pubkey: pdas.barnStake, isSigner: false, isWritable: true },
      { pubkey: pdas.config.mint, isSigner: false, isWritable: false },
      { pubkey: pdas.barnXstockVault, isSigner: false, isWritable: true },
      { pubkey: pdas.userXstockAta, isSigner: false, isWritable: true },
      { pubkey: TOKEN_2022_PROGRAM_ID, isSigner: false, isWritable: false },
      ...extraAccounts,
    ],
    data: Buffer.from([14, pdas.config.poolId]),
  });
}

/**
 * Router Tag 15: Unstake $LRWA from the Real Yield Barn (7 accounts, 0 lockup).
 */
export function buildBarnUnstakeInstruction(
  protocol: ProtocolAddresses,
  wallet: PublicKey,
  amountRaw: bigint
): TransactionInstruction {
  if (amountRaw <= 0n || amountRaw > 0xffff_ffff_ffff_ffffn) {
    throw new RangeError("amountRaw must be a positive u64");
  }
  const pdas = deriveFarmPdas(protocol, 0, wallet);
  const data = Buffer.alloc(9);
  data.writeUInt8(15, 0);
  data.writeBigUInt64LE(amountRaw, 1);
  return new TransactionInstruction({
    programId: protocol.router,
    keys: [
      { pubkey: wallet, isSigner: true, isWritable: true },
      { pubkey: pdas.barn, isSigner: false, isWritable: true },
      { pubkey: pdas.barnStake, isSigner: false, isWritable: true },
      { pubkey: protocol.rewardMint, isSigner: false, isWritable: false },
      { pubkey: pdas.barnLrwaVault, isSigner: false, isWritable: true },
      { pubkey: pdas.userRewardAta, isSigner: false, isWritable: true },
      { pubkey: TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
    ],
    data,
  });
}

/**
 * Inject Jito's `jitodontfront` read-only marker account onto a swap instruction
 * so Jito Block Engine validators reject any frontrunning/sandwich attempt.
 */
export function attachJitoDontFront(
  ix: TransactionInstruction
): TransactionInstruction {
  const alreadyPresent = ix.keys.some((k) => k.pubkey.equals(JITO_DONT_FRONT));
  if (alreadyPresent) return ix;
  return new TransactionInstruction({
    programId: ix.programId,
    keys: [
      ...ix.keys,
      { pubkey: JITO_DONT_FRONT, isSigner: false, isWritable: false },
    ],
    data: ix.data,
  });
}

export function buildJitoTipInstruction(
  payer: PublicKey,
  tipLamports: number,
  tipAccountIndex?: number
): TransactionInstruction {
  if (!Number.isInteger(tipLamports) || tipLamports < 1_000) {
    throw new RangeError("Jito tip must be at least 1,000 lamports");
  }
  const idx =
    tipAccountIndex !== undefined
      ? ((tipAccountIndex % JITO_TIP_ACCOUNTS.length) +
          JITO_TIP_ACCOUNTS.length) %
        JITO_TIP_ACCOUNTS.length
      : Math.floor(Math.random() * JITO_TIP_ACCOUNTS.length);
  return SystemProgram.transfer({
    fromPubkey: payer,
    toPubkey: JITO_TIP_ACCOUNTS[idx],
    lamports: tipLamports,
  });
}
