//! Zero-copy streaming lean4export v3.1.0 NDJSON parser (Role 1 Exclusive Territory).
//! FORBIDDEN: serde / serde_json!

use crate::arena::intern::GlobalArena;
use crate::types::KernelError;

/// Parse raw NDJSON bytes into `GlobalArena`.
pub fn parse_ndjson(_bytes: &[u8]) -> Result<GlobalArena, KernelError> {
    Err(KernelError::new("UNIMPLEMENTED", "Role 1: ndjson parser pending M1"))
}
