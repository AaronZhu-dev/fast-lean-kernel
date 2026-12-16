#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::wildcard_enum_match_arm))]

pub use flk_ir::arena;
pub use flk_ir::types;
pub use flk_kernel as kernel;
pub use flk_builtins_audit as builtins_pin;
pub use flk_frontend::parse;
pub use flk_frontend::receipt;
pub use flk_frontend::snapshot;
#[cfg(feature = "native-io")]
pub use flk_frontend::io;
#[cfg(feature = "native-io")]
pub use flk_frontend::daemon;
