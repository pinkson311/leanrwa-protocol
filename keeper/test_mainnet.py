"""Public LeanRWA configuration, metadata, and reproducible build source checks."""
import json
import unittest
from pathlib import Path

from solders.pubkey import Pubkey

from keeper.protocol import CP, WSOL, unique_fields
from programs.bindings import devnet_bindings, keys_for_build
from programs.release import build_sbf

CONFIG = Path(__file__).resolve().parents[1] / "config"


def derive(owner, *seeds):
    return Pubkey.find_program_address([bytes(seed) for seed in seeds], owner)[0]


class PublicConfigTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = CONFIG / "devnet.json"
        cls.inputs = json.loads(cls.path.read_bytes(), object_pairs_hook=unique_fields)
        cls.bindings = keys_for_build(cls.path.read_bytes())

    def test_liquidity_vault_matches_public_sdk_vector(self):
        from keeper.protocol import damm_addresses
        router = Pubkey.from_bytes(bytes([11]) * 32)
        keys = damm_addresses(router, self.bindings["OBSERVER"], self.bindings["X"],
                              self.bindings["FEE_WALLET"])
        self.assertEqual(str(keys["liquidity_vault"]), "Er4q84dfLd3MaQrxM8PD9dpJZK1RP3uCo4kUWDNTdqHm")

    def test_devnet_needs_complete_independent_bindings(self):
        raw = self.path.read_bytes()
        stocks = json.loads((CONFIG / "devnet-xstocks.json").read_text())
        keys = devnet_bindings(raw, json.dumps(stocks))
        self.assertEqual(len(keys), 15)
        for invalid in [stocks["pools"][:-1], list(reversed(stocks["pools"]))]:
            with self.assertRaisesRegex(ValueError, "eight ordered"):
                devnet_bindings(raw, json.dumps(dict(stocks, pools=invalid)))
        stocks["pools"][0]["mint"] = stocks["pools"][1]["mint"]
        with self.assertRaisesRegex(ValueError, "duplicate"):
            devnet_bindings(raw, json.dumps(stocks))

    def test_fee_wallet_matches_reviewed_address(self):
        expected = "5PijEukeCgW5pbg6rp3K9T8V8tJkebgwnAcfUud77Cdm"
        self.assertEqual(str(self.bindings["FEE_WALLET"]), expected)
        self.assertIn("config/fee-wallet.txt", build_sbf.source_pins())
        with self.assertRaisesRegex(ValueError, "fee_wallet differs"):
            keys_for_build(json.dumps(dict(self.inputs, fee_wallet=str(Pubkey.new_unique()))))

    def test_public_build_bindings_and_source_pins(self):
        self.assertEqual(set(self.inputs), {"cluster", "market", "observer", "x", "fee_wallet"})
        for role, field in (("ROUTER", "market"), ("OBSERVER", "observer"),
                            ("X", "x"), ("FEE_WALLET", "fee_wallet")):
            self.assertEqual(str(self.bindings[role]), self.inputs[field])
        pins = build_sbf.source_pins()
        self.assertIn("programs/farm/src/stream.rs", pins)
        self.assertIn("programs/farm/src/barn.rs", pins)
        self.assertIn("programs/farm/src/fixture.rs", pins)
        self.assertIn("programs/treasury/src/lib.rs", pins)

    def test_mint_metadata_and_xstocks_config(self):
        meta = json.loads((CONFIG / "token-metadata.json").read_bytes(), object_pairs_hook=unique_fields)
        self.assertEqual(meta["name"], "LeanRWA")
        self.assertEqual(meta["symbol"], "LRWA")
        xstocks = json.loads((CONFIG / "xstocks.json").read_bytes(), object_pairs_hook=unique_fields)
        self.assertEqual(xstocks["token"]["initial_supply"], 1000000)
        self.assertEqual(xstocks["token"]["mint_authority"], "revoked")
        self.assertEqual(xstocks["fair_launch"]["soft_cap_sol"], 25)
        self.assertEqual(xstocks["fair_launch"]["hard_cap_sol"], 45)
        self.assertEqual(xstocks["fair_launch"]["allocations"]["pool_tokens"], 250000)
        self.assertEqual(xstocks["fair_launch"]["allocations"]["contributors"], 350000)
        self.assertEqual(xstocks["fair_launch"]["allocations"]["farm_reward_vault"], 250000)
        self.assertEqual(xstocks["fair_launch"]["allocations"]["liquidity_reserve_vault"], 150000)
        self.assertEqual(xstocks["fair_launch"]["allocations"]["team"], 0)
        self.assertEqual(xstocks["real_yield_barn"]["version"], 3)
        self.assertEqual(xstocks["real_yield_barn"]["barn_account_bytes"], 1689)
        self.assertEqual(xstocks["real_yield_barn"]["minimum_gross_raw"], 1000000)
        self.assertEqual(xstocks["xstocks_farm"]["minimum_gross_raw"], 1000000)
        self.assertEqual(xstocks["xstocks_farm"]["warmup_seconds"], 86400)
        self.assertEqual(xstocks["xstocks_farm"]["daily_emission_tier0_total"], 1200)
        self.assertEqual(xstocks["xstocks_farm"]["daily_emission_tier0_per_pool"], 150)
        self.assertEqual(
            [(p["pool_id"], p["symbol"], p["decimals"]) for p in xstocks["xstocks_farm"]["pools"]],
            [
                (0, "SPYx", 8),
                (1, "QQQx", 8),
                (2, "NVDAx", 8),
                (3, "TSLAx", 8),
                (4, "GOOGLx", 8),
                (5, "GLDx", 8),
                (6, "COINx", 8),
                (7, "METAx", 8),
            ],
        )

    def test_damm_pair_and_vaults_derivation(self):
        x = self.bindings["X"]
        a, b = sorted([bytes(x), bytes(WSOL)], reverse=True)
        pool = derive(CP, b"cpool", a, b)
        self.assertEqual(pool, self.bindings["POOL"])
        self.assertEqual(derive(CP, b"token_vault", bytes(x), bytes(pool)), self.bindings["VAULT_X"])
        self.assertEqual(derive(CP, b"token_vault", bytes(WSOL), bytes(pool)), self.bindings["VAULT_Y"])


if __name__ == "__main__":
    unittest.main()
