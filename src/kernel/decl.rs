//! Top-level Declaration Checker & Arena Entry Points.
//! OWNER: Role 3 (`inductive-spec`) + Role 0 (`lead`) integration.

use crate::types::KernelOutcome;
use memmap2::Mmap;
use std::fs::File;

pub fn check_file(path: &str) -> KernelOutcome {
    let file = match File::open(path) {
        Ok(f) => f,
        Err(e) => return KernelOutcome::Declined(format!("cannot open {path}: {e}")),
    };
    let meta = match file.metadata() {
        Ok(m) => m,
        Err(e) => return KernelOutcome::Declined(format!("metadata error {path}: {e}")),
    };
    if meta.len() == 0 {
        return KernelOutcome::Rejected(crate::types::KernelError::new("EMPTY_INPUT", "empty file"));
    }
    // SAFETY: read-only memory mapping of immutable input file during process lifetime.
    let mmap = match unsafe { Mmap::map(&file) } {
        Ok(m) => m,
        Err(e) => return KernelOutcome::Declined(format!("mmap error {path}: {e}")),
    };
    check_ndjson_bytes(&mmap)
}

pub fn check_ndjson_bytes(bytes: &[u8]) -> KernelOutcome {
    match crate::parse::ndjson::parse_ndjson(bytes) {
        Ok(_arena) => KernelOutcome::Declined("M0 skeleton: declaration checker not implemented yet".into()),
        Err(e) if e.code == "UNIMPLEMENTED" => KernelOutcome::Declined(e.detail),
        Err(e) => KernelOutcome::Rejected(e),
    }
}
