//! Minimal C ABI bindings for embedding `fast-lean-kernel`.
//!
//! All kernel verification logic remains 100% safe Rust in `flk-ir`, `flk-kernel`,
//! `flk-builtins-audit`, and `flk-frontend`; `unsafe` in this crate is strictly confined
//! to validating C pointer/length pairs at the FFI boundary.

#![deny(unsafe_op_in_unsafe_fn)]
#![cfg_attr(not(test), deny(clippy::wildcard_enum_match_arm))]

use core::ffi::c_char;

use flk_builtins_audit::verify_builtins;
use flk_frontend::parse::kproof::load_kproof_bytes;
use flk_frontend::parse::ndjson::check_ndjson_bytes_with_config;
use flk_frontend::snapshot::decode_snapshot_bytes;
use flk_ir::arena::intern::GlobalArena;
use flk_ir::types::KernelOutcome;
use flk_kernel::decl::{topo_sort_olean_arena, CheckConfig};
use flk_kernel::{check_arena_v2_consuming, CheckPolicy};

pub const FLK_STATUS_ACCEPTED: i32 = 0;
pub const FLK_STATUS_REJECTED: i32 = 1;
pub const FLK_STATUS_DECLINED: i32 = 2;
pub const FLK_STATUS_INVALID_ARG: i32 = -1;

const VERSION_CSTR: &[u8] = concat!(env!("CARGO_PKG_VERSION"), "\0").as_bytes();

fn write_err(err_buf: Option<&mut [u8]>, msg: &str) {
    let Some(buf) = err_buf else {
        return;
    };
    if buf.is_empty() {
        return;
    }
    let max_copy = buf.len() - 1;
    let src = msg.as_bytes();
    let n = src.len().min(max_copy);
    buf[..n].copy_from_slice(&src[..n]);
    buf[n] = 0;
}

fn map_outcome(outcome: KernelOutcome, err_buf: Option<&mut [u8]>) -> i32 {
    match outcome {
        KernelOutcome::Accepted => {
            write_err(err_buf, "");
            FLK_STATUS_ACCEPTED
        }
        KernelOutcome::Rejected(err) => {
            write_err(err_buf, &format!("{}: {}", err.code, err.detail));
            FLK_STATUS_REJECTED
        }
        KernelOutcome::Declined(reason) => {
            write_err(err_buf, &reason);
            FLK_STATUS_DECLINED
        }
    }
}

/// Return a NUL-terminated static UTF-8 version string (`CARGO_PKG_VERSION`).
#[no_mangle]
pub extern "C" fn flk_version() -> *const c_char {
    VERSION_CSTR.as_ptr().cast::<c_char>()
}

/// Verify a `lean4export` v3.1.0 NDJSON buffer in memory.
///
/// # Safety
/// - When `len > 0`, `data` must point to `len` readable bytes valid for the duration of the call.
/// - When `err_buf` is non-null and `err_buf_len > 0`, `err_buf` must point to `err_buf_len`
///   writable bytes valid for the duration of the call.
#[no_mangle]
pub unsafe extern "C" fn flk_verify_ndjson(
    data: *const u8,
    len: usize,
    strict_arena: bool,
    threads: u32,
    err_buf: *mut u8,
    err_buf_len: usize,
) -> i32 {
    let err_slice = if err_buf.is_null() || err_buf_len == 0 {
        None
    } else {
        // SAFETY: Caller guarantees `err_buf` is valid for `err_buf_len` writable bytes.
        Some(unsafe { std::slice::from_raw_parts_mut(err_buf, err_buf_len) })
    };
    if len > 0 && data.is_null() {
        write_err(
            err_slice,
            "INVALID_ARG: null data pointer with non-zero length",
        );
        return FLK_STATUS_INVALID_ARG;
    }
    let bytes: &[u8] = if len == 0 {
        &[]
    } else {
        // SAFETY: Caller guarantees `data` is valid for `len` readable bytes.
        unsafe { std::slice::from_raw_parts(data, len) }
    };
    let config = CheckConfig {
        num_threads: threads as usize,
        policy: if strict_arena {
            CheckPolicy::StrictArena
        } else {
            CheckPolicy::OleanLibrary
        },
        ..CheckConfig::default()
    };
    let (outcome, _) = check_ndjson_bytes_with_config(bytes, config);
    map_outcome(outcome, err_slice)
}

/// Verify a standalone `KPRF\x01` binary proof bundle in memory.
///
/// # Safety
/// - When `len > 0`, `data` must point to `len` readable bytes valid for the duration of the call.
/// - When `err_buf` is non-null and `err_buf_len > 0`, `err_buf` must point to `err_buf_len`
///   writable bytes valid for the duration of the call.
#[no_mangle]
pub unsafe extern "C" fn flk_verify_kproof(
    data: *const u8,
    len: usize,
    check_builtins: bool,
    threads: u32,
    err_buf: *mut u8,
    err_buf_len: usize,
) -> i32 {
    let err_slice = if err_buf.is_null() || err_buf_len == 0 {
        None
    } else {
        // SAFETY: Caller guarantees `err_buf` is valid for `err_buf_len` writable bytes.
        Some(unsafe { std::slice::from_raw_parts_mut(err_buf, err_buf_len) })
    };
    if len > 0 && data.is_null() {
        write_err(
            err_slice,
            "INVALID_ARG: null data pointer with non-zero length",
        );
        return FLK_STATUS_INVALID_ARG;
    }
    let bytes: &[u8] = if len == 0 {
        &[]
    } else {
        // SAFETY: Caller guarantees `data` is valid for `len` readable bytes.
        unsafe { std::slice::from_raw_parts(data, len) }
    };
    let mut arena = GlobalArena::new_uninterned();
    if let Err(err) = load_kproof_bytes(bytes, &mut arena) {
        return map_outcome(KernelOutcome::Rejected(err), err_slice);
    }
    if let Err(err) = topo_sort_olean_arena(&mut arena) {
        return map_outcome(KernelOutcome::Rejected(err), err_slice);
    }
    if check_builtins {
        if let Err(err) = verify_builtins(&arena) {
            return map_outcome(KernelOutcome::Rejected(err), err_slice);
        }
    }
    let config = CheckConfig {
        num_threads: threads as usize,
        policy: CheckPolicy::StrictArena,
        ..CheckConfig::default()
    };
    let (outcome, _) = check_arena_v2_consuming(&mut arena, config);
    map_outcome(outcome, err_slice)
}

/// Authenticate and validate an in-memory `FLKSNAP\x01` snapshot payload.
///
/// # Safety
/// - When `len > 0`, `data` must point to `len` readable bytes valid for the duration of the call.
/// - When `err_buf` is non-null and `err_buf_len > 0`, `err_buf` must point to `err_buf_len`
///   writable bytes valid for the duration of the call.
#[no_mangle]
pub unsafe extern "C" fn flk_verify_snapshot(
    data: *const u8,
    len: usize,
    threads: u32,
    err_buf: *mut u8,
    err_buf_len: usize,
) -> i32 {
    let err_slice = if err_buf.is_null() || err_buf_len == 0 {
        None
    } else {
        // SAFETY: Caller guarantees `err_buf` is valid for `err_buf_len` writable bytes.
        Some(unsafe { std::slice::from_raw_parts_mut(err_buf, err_buf_len) })
    };
    if len > 0 && data.is_null() {
        write_err(
            err_slice,
            "INVALID_ARG: null data pointer with non-zero length",
        );
        return FLK_STATUS_INVALID_ARG;
    }
    let bytes: &[u8] = if len == 0 {
        &[]
    } else {
        // SAFETY: Caller guarantees `data` is valid for `len` readable bytes.
        unsafe { std::slice::from_raw_parts(data, len) }
    };
    match decode_snapshot_bytes(bytes, threads.max(1) as usize) {
        Ok(_) => {
            write_err(err_slice, "");
            FLK_STATUS_ACCEPTED
        }
        Err(err) => map_outcome(KernelOutcome::Rejected(err), err_slice),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::CStr;

    #[test]
    fn ffi_version_and_ndjson_kproof_snapshot_contracts() {
        // SAFETY: `flk_version` returns a static NUL-terminated UTF-8 string.
        let ver = unsafe { CStr::from_ptr(flk_version()) }
            .to_str()
            .expect("valid UTF-8 version");
        assert!(!ver.is_empty());

        let mut err_buf = [0u8; 256];
        let null_rc = unsafe {
            flk_verify_ndjson(
                std::ptr::null(),
                10,
                true,
                1,
                err_buf.as_mut_ptr(),
                err_buf.len(),
            )
        };
        assert_eq!(null_rc, FLK_STATUS_INVALID_ARG);

        let valid = b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
                      {\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n\
                      {\"ie\":0,\"sort\":0}\n\
                      {\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n";
        let ok_rc = unsafe {
            flk_verify_ndjson(
                valid.as_ptr(),
                valid.len(),
                true,
                1,
                err_buf.as_mut_ptr(),
                err_buf.len(),
            )
        };
        assert_eq!(ok_rc, FLK_STATUS_ACCEPTED);
        assert_eq!(err_buf[0], 0);

        let bad_kp = b"GARBAGE";
        let kp_rc = unsafe {
            flk_verify_kproof(
                bad_kp.as_ptr(),
                bad_kp.len(),
                true,
                1,
                err_buf.as_mut_ptr(),
                err_buf.len(),
            )
        };
        assert_eq!(kp_rc, FLK_STATUS_REJECTED);
        assert_ne!(err_buf[0], 0);

        let snap_rc = unsafe {
            flk_verify_snapshot(
                bad_kp.as_ptr(),
                bad_kp.len(),
                1,
                err_buf.as_mut_ptr(),
                err_buf.len(),
            )
        };
        assert_eq!(snap_rc, FLK_STATUS_REJECTED);
    }
}
