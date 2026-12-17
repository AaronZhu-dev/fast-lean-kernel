#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::wildcard_enum_match_arm))]

pub(crate) use flk_ir::arena;
pub(crate) use flk_ir::types;
pub(crate) use flk_kernel as kernel;

#[cfg(feature = "native-io")]
pub mod daemon;
#[cfg(feature = "native-io")]
pub mod io;
pub mod parse;
pub mod receipt;
pub mod snapshot;
