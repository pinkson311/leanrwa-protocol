import assert from "node:assert/strict";
import test from "node:test";
import { PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import {
  JITO_DONT_FRONT,
  TOKEN_2022_PROGRAM_ID,
  TOKEN_PROGRAM_ID,
  XSTOCK_POOLS,
  ZAP_PRESETS,
  assertFairPriceDeviation,
  attachJitoDontFront,
  buildBarnClaimInstruction,
  buildBarnStakeInstruction,
  buildBarnUnstakeInstruction,
  buildDepositDeltaInstruction,
  buildDepositInstruction,
  buildJitoTipInstruction,
  buildWithdrawInstruction,
  deriveFarmPdas,
  splitSolLamports,
} from "../dist/index.js";

const protocol = {
  router: new PublicKey(Buffer.alloc(32, 11)),
  rewardMint: new PublicKey(Buffer.alloc(32, 22)),
  feeWallet: new PublicKey(Buffer.alloc(32, 33)),
};
const wallet = new PublicKey(Buffer.alloc(32, 44));

test("the liquidity vault matches the router PDA used by the keeper", () => {
  const {liquidityVault} = deriveFarmPdas(protocol, 0, wallet);
  assert.equal(liquidityVault.toBase58(), "Er4q84dfLd3MaQrxM8PD9dpJZK1RP3uCo4kUWDNTdqHm");
});

test("8 verified xStocks pools & all presets fit 1 Jito bundle (<=5 legs)", () => {
  assert.equal(XSTOCK_POOLS.length, 8);
  for (const [name, symbols] of Object.entries(ZAP_PRESETS)) {
    assert.ok(symbols.length >= 1 && symbols.length <= 5, name);
    const legs = splitSolLamports(1_000_000_003n, symbols);
    assert.equal(
      legs.reduce((s, l) => s + l.lamports, 0n),
      1_000_000_003n
    );
  }
  assert.throws(() => splitSolLamports(1_000_000_000n, ["SPYx", "SPYx"]));
  assert.throws(() =>
    splitSolLamports(1_000_000_000n, [
      "SPYx",
      "QQQx",
      "NVDAx",
      "TSLAx",
      "GOOGLx",
      "GLDx",
    ])
  );
});

test("Router Tag 10, 11, 12, 13, 14, 15 wire layouts match Fixed-Supply + Barn Rust ABI", () => {
  const ix10 = buildDepositInstruction(protocol, wallet, "NVDAx", 150_000_000n, 500);
  assert.equal(ix10.data.length, 12);
  assert.equal(ix10.data.readUInt8(0), 10);
  assert.equal(ix10.data.readUInt8(1), 2);
  assert.equal(ix10.data.readBigUInt64LE(2), 150_000_000n);
  assert.equal(ix10.data.readUInt16LE(10), 500);
  assert.equal(ix10.keys.length, 11);
  assert.ok(ix10.keys[7].pubkey.equals(TOKEN_2022_PROGRAM_ID));

  const ix12 = buildDepositDeltaInstruction(
    protocol,
    wallet,
    "GLDx",
    99_500_000n,
    12_345n,
    500
  );
  assert.equal(ix12.data.length, 20);
  assert.equal(ix12.data.readUInt8(0), 12);
  assert.equal(ix12.data.readUInt8(1), 5);
  assert.equal(ix12.data.readBigUInt64LE(2), 99_500_000n);
  assert.equal(ix12.data.readBigUInt64LE(10), 12_345n);
  assert.equal(ix12.data.readUInt16LE(18), 500);
  assert.equal(ix12.keys.length, 11);
  const pdas = deriveFarmPdas(protocol, "GLDx", wallet);
  assert.ok(ix12.keys[2].pubkey.equals(pdas.stake));
  assert.ok(ix12.keys[5].pubkey.equals(pdas.farmVault));
  assert.ok(ix12.keys[6].pubkey.equals(pdas.feeAta));
  assert.ok(ix12.keys[9].pubkey.equals(pdas.barn));
  assert.ok(ix12.keys[10].pubkey.equals(pdas.barnXstockVault));

  const ix11 = buildWithdrawInstruction(protocol, wallet, "TSLAx");
  const tslaPdas = deriveFarmPdas(protocol, "TSLAx", wallet);
  assert.deepEqual([...ix11.data], [11, 3]);
  assert.equal(ix11.keys.length, 11);
  assert.ok(ix11.keys[6].pubkey.equals(TOKEN_2022_PROGRAM_ID));
  assert.ok(ix11.keys[9].pubkey.equals(tslaPdas.farmLrwaVault));
  assert.equal(ix11.keys[9].isWritable, true);
  assert.ok(ix11.keys[10].pubkey.equals(TOKEN_PROGRAM_ID));

  const ix13 = buildBarnStakeInstruction(protocol, wallet, 50_000_000_000n);
  assert.equal(ix13.data.readUInt8(0), 13);
  assert.equal(ix13.data.readBigUInt64LE(1), 50_000_000_000n);
  assert.equal(ix13.keys.length, 8);
  assert.ok(ix13.keys[1].pubkey.equals(pdas.barn));
  assert.ok(ix13.keys[5].pubkey.equals(pdas.barnLrwaVault));

  const ix14 = buildBarnClaimInstruction(protocol, wallet, "TSLAx");
  assert.deepEqual([...ix14.data], [14, 3]);
  assert.equal(ix14.keys.length, 7);
  assert.ok(ix14.keys[4].pubkey.equals(tslaPdas.barnXstockVault));

  const ix15 = buildBarnUnstakeInstruction(protocol, wallet, 10_000_000_000n);
  assert.equal(ix15.data.readUInt8(0), 15);
  assert.equal(ix15.data.readBigUInt64LE(1), 10_000_000_000n);
  assert.equal(ix15.keys.length, 7);
});

test("attachJitoDontFront injects anti-frontrun marker idempotently", () => {
  const baseIx = new TransactionInstruction({
    programId: SystemProgram.programId,
    keys: [{ pubkey: wallet, isSigner: true, isWritable: true }],
    data: Buffer.alloc(0),
  });
  const guarded = attachJitoDontFront(baseIx);
  assert.equal(guarded.keys.length, 2);
  assert.ok(guarded.keys[1].pubkey.equals(JITO_DONT_FRONT));
  assert.equal(guarded.keys[1].isSigner, false);
  assert.equal(guarded.keys[1].isWritable, false);
  assert.equal(attachJitoDontFront(guarded).keys.length, 2);

  const tipIx = buildJitoTipInstruction(wallet, 50_000, 0);
  assert.ok(tipIx.programId.equals(SystemProgram.programId));
});

test("Pyth fair-value guard blocks sandwiched / manipulated quotes", () => {
  assert.equal(assertFairPriceDeviation(99_500_000n, 100_000_000n, 100), 50);
  assert.equal(assertFairPriceDeviation(101_000_000n, 100_000_000n, 100), 0);
  assert.throws(
    () => assertFairPriceDeviation(98_500_000n, 100_000_000n, 100),
    /MEV\/Price Guard triggered/
  );
});

test("a 1% minimum price guard compares the full fraction", () => {
  assert.throws(() => assertFairPriceDeviation(98_999_999n, 100_000_000n, 100), /Price Guard/);
});

test("v2 basket builds guarded v0 swaps, intermediate ATAs, deposits and Jito payload offline", async t => {
  const {WSOL_MINT, buildProtectedSolZapBundle, sendProtectedViaJito,
         ASSOCIATED_TOKEN_PROGRAM_ID, createAtaIdempotentInstruction} = await import("../dist/index.js");
  const {Keypair} = await import("@solana/web3.js");
  const signer = Keypair.generate();
  const owner = signer.publicKey;
  const usdc = new PublicKey("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
  const wsol = PublicKey.findProgramAddressSync(
    [owner.toBuffer(), TOKEN_PROGRAM_ID.toBuffer(), WSOL_MINT.toBuffer()],
    ASSOCIATED_TOKEN_PROGRAM_ID)[0];
  const connection = {
    getLatestBlockhash: async () => ({blockhash: String(PublicKey.default),lastValidBlockHeight: 20}),
    getAccountInfo: async () => null,
  };
  let scenario = "ok";
  const args = {wallet:owner, protocol, connection, totalSolLamports:2_000_000_000n, pools:[0,2],
    scaledMultipliers: {SPYx: 1, NVDAx: 1}};
  const toJson = ix => ({programId: String(ix.programId), data: ix.data.toString("base64"),
    accounts: ix.keys.map(k => ({...k,pubkey: String(k.pubkey)}))});
  t.mock.method(globalThis, "fetch", async (url, init) => {
    if (url.includes("/price/v3")) {
      const updatedAt = new Date(scenario === "stale" ? 1000 : Date.now()).toISOString();
      const body = {[String(WSOL_MINT)]: {usdPrice: 100, liquidity: 500_000_000, blockId: 123}};
      for (const i of args.pools) {
        body[String(XSTOCK_POOLS[i].mint)] = {
          usdPrice: 100, blockId: 123, stockData: {id: "xstocks", price: 100, updatedAt},
        };
      }
      return Response.json(body);
    }
    if (url.endsWith("/bundles")) {
      const request=JSON.parse(init.body);
      assert.equal(request.method,"sendBundle");
      assert.equal(request.params[0].length,2);
      return Response.json({result:"fixture-bundle"});
    }
    const q = new URL(url,"https://leanrwa.invalid").searchParams;
    assert.equal(q.get("amount"),"1000000000");
    assert.equal(q.get("taker"),String(owner));
    const transfer = SystemProgram.transfer({fromPubkey:owner,toPubkey:wsol,lamports:1_000_000_000});
    const usdcAta = createAtaIdempotentInstruction(owner, owner, usdc, TOKEN_PROGRAM_ID);
    const badAta = createAtaIdempotentInstruction(owner, Keypair.generate().publicKey, usdc, TOKEN_PROGRAM_ID);
    return Response.json({
      inputMint:String(WSOL_MINT), outputMint:scenario==="wrong"?String(owner):q.get("outputMint"),
      inAmount:q.get("amount"), outAmount:"100000000", otherAmountThreshold:"99600000",
      slippageBps:40,
      routePlan:[
        {swapInfo:{inputMint:String(WSOL_MINT), outputMint:String(usdc)}},
        {swapInfo:{inputMint:String(usdc), outputMint:q.get("outputMint")}},
      ],
      setupInstructions:[toJson(transfer), toJson(scenario==="badAta" ? badAta : usdcAta)],
      swapInstruction:{programId:"JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4",
        accounts:[{pubkey:String(owner),isSigner:true,isWritable:true}],data:"AA=="},
    });
  });
  const {transactions} = await buildProtectedSolZapBundle(args);
  assert.equal(transactions.length,2);
  for (const tx of transactions) {
    assert.ok(tx.message.staticAccountKeys.some(k=>k.equals(JITO_DONT_FRONT)));
    assert.ok(tx.message.staticAccountKeys.some(k=>k.equals(usdc)));
    const stake = tx.message.compiledInstructions.find(i=>tx.message.staticAccountKeys[i.programIdIndex].equals(protocol.router));
    assert.equal(stake.data[0],12);
    assert.equal(Buffer.from(stake.data).readBigUInt64LE(2),99_600_000n);
    tx.sign([signer]);
  }
  assert.equal(await sendProtectedViaJito(transactions),"fixture-bundle");
  scenario="wrong";
  await assert.rejects(buildProtectedSolZapBundle(args), /does not match/);
  scenario="badAta";
  await assert.rejects(buildProtectedSolZapBundle(args), /Unsupported Jupiter setup/);
  scenario="stale";
  await assert.rejects(buildProtectedSolZapBundle(args), /Stale/);
});

test("direct and delta deposits reject a changed fee and dust below 0.01 xStock", () => {
  for (const bps of [0,250,499,501]) {
    assert.throws(() => buildDepositInstruction(protocol,wallet,"SPYx",100_000_000n,bps),/500 bps/);
    assert.throws(() => buildDepositDeltaInstruction(protocol,wallet,"SPYx",100_000_000n,0n,bps),/500 bps/);
  }
  assert.throws(() => buildDepositInstruction(protocol,wallet,"SPYx",999_999n));
  assert.equal(buildDepositInstruction(protocol,wallet,"SPYx",1_000_000n).data.readBigUInt64LE(2), 1_000_000n);
});

test("buildProtectedZapOutTx enforces Jupiter price guard, program pin, and setup allowlist", async t => {
  const {WSOL_MINT, buildProtectedZapOutTx} = await import("../dist/index.js");
  const {Keypair} = await import("@solana/web3.js");
  const signer = Keypair.generate();
  const owner = signer.publicKey;
  const connection = {
    getLatestBlockhash: async () => ({blockhash: String(PublicKey.default), lastValidBlockHeight: 20}),
  };
  let scenario = "ok";
  const args = {
    wallet: owner,
    protocol,
    connection,
    pool: 0,
    stakedPrincipalRaw: 100_000_000n,
    scaledMultiplier: 1.0,
  };
  const maliciousSetup = {
    programId: String(SystemProgram.programId),
    accounts: [{pubkey: String(owner), isSigner: true, isWritable: true}],
    data: "AA==",
  };
  t.mock.method(globalThis, "fetch", async (url) => {
    if (url.includes("/price/v3")) {
      const updatedAt = new Date(scenario === "stale" ? 1000 : Date.now()).toISOString();
      return Response.json({
        [String(WSOL_MINT)]: {usdPrice: 100, liquidity: 500_000_000, blockId: 123},
        [String(XSTOCK_POOLS[0].mint)]: {usdPrice: 100, blockId: 123, stockData: {id: "xstocks", price: 100, updatedAt}},
      });
    }
    return Response.json({
      inputMint: String(XSTOCK_POOLS[0].mint),
      outputMint: String(WSOL_MINT),
      inAmount: "100000000",
      outAmount: "1000000000",
      otherAmountThreshold: "996000000",
      slippageBps: 40,
      routePlan: [{}],
      setupInstructions: scenario === "setup" ? [maliciousSetup] : [],
      swapInstruction: {
        programId: scenario === "prog" ? String(SystemProgram.programId) : "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4",
        accounts: [{pubkey: String(owner), isSigner: true, isWritable: true}],
        data: "AA==",
      },
    });
  });
  const {tx} = await buildProtectedZapOutTx(args);
  assert.ok(tx.message.staticAccountKeys.some(k => k.equals(JITO_DONT_FRONT)));
  scenario = "setup";
  await assert.rejects(buildProtectedZapOutTx(args), /Unsupported Jupiter setup/);
  scenario = "prog";
  await assert.rejects(buildProtectedZapOutTx(args), /Unexpected swap program/);
  scenario = "stale";
  await assert.rejects(buildProtectedZapOutTx(args), /Stale/);
});

test("buildProtectedSolZapBundle auto-creates missing protocol ATAs and fetchScaledUiMultiplier fails closed", async t => {
  const {ASSOCIATED_TOKEN_PROGRAM_ID, WSOL_MINT,
         buildProtectedSolZapBundle, buildProtectedZapOutTx, fetchScaledUiMultiplier} =
    await import("../dist/index.js");
  const {Keypair} = await import("@solana/web3.js");
  const owner = Keypair.generate().publicKey;
  const wsol = PublicKey.findProgramAddressSync(
    [owner.toBuffer(), TOKEN_PROGRAM_ID.toBuffer(), WSOL_MINT.toBuffer()],
    ASSOCIATED_TOKEN_PROGRAM_ID)[0];
  const pdas = deriveFarmPdas(protocol, 0, owner);
  const checkedKeys = [];
  const connection = {
    getLatestBlockhash: async () => ({blockhash: String(PublicKey.default), lastValidBlockHeight: 20}),
    getAccountInfo: async () => null,
    getMultipleAccountsInfo: async (keys) => {
      checkedKeys.push(...keys.map(String));
      // Simulate only farmVault existing; feeAta and barnXstockVault missing.
      return keys.map(k => k.equals(pdas.farmVault) ? {owner: TOKEN_2022_PROGRAM_ID, data: Buffer.alloc(165)} : null);
    },
    getParsedAccountInfo: async () => ({value: null}),
  };
  await assert.rejects(fetchScaledUiMultiplier(connection, XSTOCK_POOLS[0].mint), /Missing or unparsed/);
  const noExt = {getParsedAccountInfo: async () => ({value: {owner: TOKEN_2022_PROGRAM_ID, data: {parsed: {info: {extensions: []}}}}})};
  await assert.rejects(fetchScaledUiMultiplier(noExt, XSTOCK_POOLS[0].mint), /scaledUiAmountConfig/);
  const validExt = {getParsedAccountInfo: async () => ({value: {owner: TOKEN_2022_PROGRAM_ID, data: {parsed: {info: {
    extensions: [{extension: "scaledUiAmountConfig", state: {multiplier: "1.02", newMultiplier: "1.05", newMultiplierEffectiveTimestamp: "0"}}]
  }}}}})};
  assert.equal(await fetchScaledUiMultiplier(validExt, XSTOCK_POOLS[0].mint), 1.02);

  const transfer = SystemProgram.transfer({fromPubkey: owner, toPubkey: wsol, lamports: 1_000_000_000});
  const toJson = ix => ({programId: String(ix.programId), data: ix.data.toString("base64"),
    accounts: ix.keys.map(k => ({...k, pubkey: String(k.pubkey)}))});
  t.mock.method(globalThis, "fetch", async (url) => {
    if (url.includes("/price/v3")) {
      const updatedAt = new Date().toISOString();
      return Response.json({
        [String(WSOL_MINT)]: {usdPrice: 100, liquidity: 500_000_000, blockId: 123},
        [String(XSTOCK_POOLS[0].mint)]: {usdPrice: 100, blockId: 123, stockData: {id: "xstocks", price: 100, updatedAt}},
      });
    }
    const q = new URL(url, "https://leanrwa.invalid").searchParams;
    const isOut = q.get("inputMint") === String(XSTOCK_POOLS[0].mint);
    return Response.json({
      inputMint: q.get("inputMint"), outputMint: q.get("outputMint"),
      inAmount: q.get("amount"),
      outAmount: isOut ? "500000000" : "100000000",
      otherAmountThreshold: isOut ? "498000000" : "99600000",
      slippageBps: 40, routePlan: [{}],
      setupInstructions: isOut ? [] : [toJson(transfer)],
      swapInstruction: {programId: "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4",
        accounts: [{pubkey: String(owner), isSigner: true, isWritable: true}], data: "AA=="},
    });
  });

  const {transactions} = await buildProtectedSolZapBundle({
    wallet: owner, protocol, connection, totalSolLamports: 1_000_000_000n, pools: [0],
    scaledMultipliers: {SPYx: 1},
  });
  assert.deepEqual(checkedKeys, [String(pdas.farmVault), String(pdas.feeAta), String(pdas.barnXstockVault)]);
  const ataCreates = transactions[0].message.compiledInstructions.filter(
    i => transactions[0].message.staticAccountKeys[i.programIdIndex].equals(ASSOCIATED_TOKEN_PROGRAM_ID)
  );
  // userXstockAta + missing feeAta + missing barnXstockVault = 3 idempotent ATA creates.
  assert.equal(ataCreates.length, 3);

  const {quote} = await buildProtectedZapOutTx({
    wallet: owner, protocol, connection, pool: 0,
    stakedPrincipalRaw: 100_000_000n, expectedOutRaw: 50_000_000n, scaledMultiplier: 1.0,
  });
  assert.equal(quote.inAmount, "50000000");
  await assert.rejects(buildProtectedZapOutTx({
    wallet: owner, protocol, connection, pool: 0,
    stakedPrincipalRaw: 100_000_000n, expectedOutRaw: 100_000_001n, scaledMultiplier: 1.0,
  }), /expectedOutRaw/);
});

test("security hardening: allowlisted intermediate ATAs, oracle stockData.id/liquidity checks, and pythHermesUrl override", async t => {
  const {
    ALLOWED_INTERMEDIATE_MINTS,
    ASSOCIATED_TOKEN_PROGRAM_ID,
    SOL_PYTH_FEED_ID,
    WSOL_MINT,
    buildProtectedSolZapBundle,
    buildProtectedZapOutTx,
    createAtaIdempotentInstruction,
    fetchJupiterPrices,
  } = await import("../dist/index.js");
  const {Keypair} = await import("@solana/web3.js");
  const owner = Keypair.generate().publicKey;
  const attacker = Keypair.generate().publicKey;
  const junkMint = Keypair.generate().publicKey;
  const usdc = ALLOWED_INTERMEDIATE_MINTS[0];
  const wsol = PublicKey.findProgramAddressSync(
    [owner.toBuffer(), TOKEN_PROGRAM_ID.toBuffer(), WSOL_MINT.toBuffer()],
    ASSOCIATED_TOKEN_PROGRAM_ID)[0];
  const usdcAta = PublicKey.findProgramAddressSync(
    [owner.toBuffer(), usdc.tokenProgram.toBuffer(), usdc.mint.toBuffer()],
    ASSOCIATED_TOKEN_PROGRAM_ID)[0];
  const connection = {
    getLatestBlockhash: async () => ({blockhash: String(PublicKey.default), lastValidBlockHeight: 20}),
    getAccountInfo: async () => null,
  };
  const toJson = ix => ({programId: String(ix.programId), data: ix.data.toString("base64"),
    accounts: ix.keys.map(k => ({...k, pubkey: String(k.pubkey)}))});
  const transfer = SystemProgram.transfer({fromPubkey: owner, toPubkey: wsol, lamports: 1_000_000_000});

  let mode = "usdc_ok";
  t.mock.method(globalThis, "fetch", async (url) => {
    if (url.includes("hermes.invalid")) {
      const nowSec = Math.floor(Date.now() / 1000);
      return Response.json({parsed: [SOL_PYTH_FEED_ID, XSTOCK_POOLS[0].pythFeedId].map(id => ({
        id: id.slice(2), price: {expo: 0, price: "100", conf: "0", publish_time: nowSec},
      }))});
    }
    if (url.includes("/price/v3")) {
      const updatedAt = new Date().toISOString();
      const solEntry = mode === "low_liq"
        ? {usdPrice: 100, liquidity: 999_999, blockId: 123}
        : {usdPrice: 100, liquidity: 500_000_000, blockId: 123};
      const stockEntry = mode === "no_stock"
        ? {usdPrice: 100, liquidity: 2_000_000, blockId: 123}
        : mode === "bad_stock_id"
          ? {usdPrice: 100, blockId: 123, stockData: {id: "other", price: 100, updatedAt}}
          : {usdPrice: 100, blockId: 123, stockData: {id: "xstocks", price: 100, updatedAt}};
      return Response.json({[String(WSOL_MINT)]: solEntry, [String(XSTOCK_POOLS[0].mint)]: stockEntry});
    }
    const q = new URL(url, "https://leanrwa.invalid").searchParams;
    const isOut = q.get("inputMint") === String(XSTOCK_POOLS[0].mint);
    let extraAta = createAtaIdempotentInstruction(owner, owner, usdc.mint, usdc.tokenProgram);
    let routeMint = usdc.mint;
    if (mode === "attacker_owner") {
      extraAta = createAtaIdempotentInstruction(owner, attacker, usdc.mint, usdc.tokenProgram);
    } else if (mode === "junk_in_route") {
      routeMint = junkMint;
      extraAta = createAtaIdempotentInstruction(owner, owner, junkMint, TOKEN_PROGRAM_ID);
    } else if (mode === "wrong_prog") {
      extraAta = createAtaIdempotentInstruction(owner, owner, usdc.mint, TOKEN_2022_PROGRAM_ID);
    } else if (mode === "non_canonical") {
      extraAta.keys[1].pubkey = attacker;
    } else if (mode === "bad_ata_data") {
      extraAta.data = Buffer.from([2]);
    }
    const routePlan = [
      {swapInfo: {inputMint: q.get("inputMint"), outputMint: String(routeMint)}},
      {swapInfo: {inputMint: String(routeMint), outputMint: q.get("outputMint")}},
    ];
    return Response.json({
      inputMint: q.get("inputMint"), outputMint: q.get("outputMint"),
      inAmount: q.get("amount"),
      outAmount: isOut ? "1000000000" : "100000000",
      otherAmountThreshold: isOut ? "996000000" : "99600000",
      slippageBps: 40, routePlan,
      setupInstructions: isOut ? [toJson(extraAta)] : [toJson(transfer), toJson(extraAta)],
      swapInstruction: {programId: "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4",
        accounts: [{pubkey: String(owner), isSigner: true, isWritable: true}], data: "AA=="},
    });
  });

  // Valid USDC hop succeeds on both Zap In and Zap Out and emits CreateIdempotent (data=[1]).
  const zapIn = await buildProtectedSolZapBundle({
    wallet: owner, protocol, connection, totalSolLamports: 1_000_000_000n, pools: [0],
    scaledMultipliers: {SPYx: 1},
  });
  const inUsdcIx = zapIn.transactions[0].message.compiledInstructions.find(i =>
    zapIn.transactions[0].message.staticAccountKeys[i.programIdIndex].equals(ASSOCIATED_TOKEN_PROGRAM_ID) &&
    zapIn.transactions[0].message.staticAccountKeys[i.accountKeyIndexes[1]].equals(usdcAta));
  assert.ok(inUsdcIx);
  assert.deepEqual([...inUsdcIx.data], [1]);

  const zapOut = await buildProtectedZapOutTx({
    wallet: owner, protocol, connection, pool: 0, stakedPrincipalRaw: 100_000_000n, scaledMultiplier: 1.0,
  });
  const outUsdcIx = zapOut.tx.message.compiledInstructions.find(i =>
    zapOut.tx.message.staticAccountKeys[i.programIdIndex].equals(ASSOCIATED_TOKEN_PROGRAM_ID) &&
    zapOut.tx.message.staticAccountKeys[i.accountKeyIndexes[1]].equals(usdcAta));
  assert.ok(outUsdcIx);
  assert.deepEqual([...outUsdcIx.data], [1]);

  // Explicit pythHermesUrl override still works for both Zap In and Zap Out.
  const pythIn = await buildProtectedSolZapBundle({
    wallet: owner, protocol, connection, totalSolLamports: 1_000_000_000n, pools: [0],
    scaledMultipliers: {SPYx: 1}, pythHermesUrl: "https://hermes.invalid",
  });
  assert.equal(pythIn.transactions.length, 1);
  const pythOut = await buildProtectedZapOutTx({
    wallet: owner, protocol, connection, pool: 0, stakedPrincipalRaw: 100_000_000n,
    scaledMultiplier: 1.0, pythHermesUrl: "https://hermes.invalid",
  });
  assert.ok(pythOut.tx);

  // Reject attacker owner, untrusted mint even if listed in routePlan, wrong token program, non-canonical PDA, bad ATA data.
  for (const bad of ["attacker_owner", "junk_in_route", "wrong_prog", "non_canonical", "bad_ata_data"]) {
    mode = bad;
    await assert.rejects(buildProtectedSolZapBundle({
      wallet: owner, protocol, connection, totalSolLamports: 1_000_000_000n, pools: [0],
      scaledMultipliers: {SPYx: 1},
    }), /Unsupported Jupiter setup/, bad);
    await assert.rejects(buildProtectedZapOutTx({
      wallet: owner, protocol, connection, pool: 0, stakedPrincipalRaw: 100_000_000n, scaledMultiplier: 1.0,
    }), /Unsupported Jupiter setup/, bad);
  }

  // Oracle hardening: missing stockData, wrong stockData.id, illiquid SOL.
  mode = "no_stock";
  assert.equal((await fetchJupiterPrices([WSOL_MINT, XSTOCK_POOLS[0].mint])).get(XSTOCK_POOLS[0].mint.toBase58()), undefined);
  await assert.rejects(buildProtectedSolZapBundle({
    wallet: owner, protocol, connection, totalSolLamports: 1_000_000_000n, pools: [0],
    scaledMultipliers: {SPYx: 1},
  }), /Missing live reference equity price/);

  mode = "bad_stock_id";
  assert.equal((await fetchJupiterPrices([WSOL_MINT, XSTOCK_POOLS[0].mint])).get(XSTOCK_POOLS[0].mint.toBase58()), undefined);

  mode = "low_liq";
  assert.equal((await fetchJupiterPrices([WSOL_MINT, XSTOCK_POOLS[0].mint])).get(WSOL_MINT.toBase58()), undefined);
  await assert.rejects(buildProtectedSolZapBundle({
    wallet: owner, protocol, connection, totalSolLamports: 1_000_000_000n, pools: [0],
    scaledMultipliers: {SPYx: 1},
  }), /Missing live reference SOL\/USD price/);
});
