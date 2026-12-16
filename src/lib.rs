#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::wildcard_enum_match_arm))]

pub use flk_ir::arena;
pub use flk_ir::types;
pub use flk_kernel as kernel;
pub use flk_frontend::parse;
pub use flk_frontend::receipt;
#[cfg(feature = "native-io")]
pub use flk_frontend::io;
#[cfg(feature = "native-io")]
pub use flk_frontend::daemon;
