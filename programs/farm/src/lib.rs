#![allow(unexpected_cfgs)]
#[cfg(any(
    all(feature = "mainnet", feature = "devnet"),
    all(feature = "mainnet", feature = "local-fixture"),
    all(feature = "devnet", feature = "local-fixture"),
))]
compile_error!("Choose at most one of mainnet, devnet, or local-fixture.");
pub mod barn;
#[cfg(feature = "accounts")]
mod fixture;
pub mod stream;
#[cfg(feature = "integrated")]
pub use fixture::FEE as FEE_WALLET;
#[cfg(feature = "integrated")]
pub use fixture::{activate, reconcile, FARM_LEN, FARM_TAG, XSTOCK_DECIMALS, XSTOCK_MINTS};
#[cfg(feature = "accounts")]
pub use fixture::{checkpoint, market_delta, process};
#[cfg(all(feature = "accounts", not(feature = "integrated")))]
solana_program_entrypoint::entrypoint!(process);
#[cfg(all(target_os = "solana", not(feature = "accounts")))]
compile_error!("Select the integrated router or the isolated fixture.");
