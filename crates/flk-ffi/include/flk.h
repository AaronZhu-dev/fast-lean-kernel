#ifndef FLK_FFI_H
#define FLK_FFI_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Return codes shared by all verification entrypoints. */
#define FLK_STATUS_ACCEPTED     0
#define FLK_STATUS_REJECTED     1
#define FLK_STATUS_DECLINED     2
#define FLK_STATUS_INVALID_ARG -1

/* Return a NUL-terminated static UTF-8 version string (do not free). */
const char *flk_version(void);

/*
 * Verify a lean4export v3.1.0 NDJSON buffer in memory.
 * - data / len: UTF-8 NDJSON payload (non-NULL when len > 0).
 * - strict_arena: true for strict Arena semantics, false for OleanLibrary policy.
 * - threads: worker thread count (0 = auto-detect cores, 1 = single-threaded).
 * - err_buf / err_buf_len: optional caller buffer receiving a NUL-terminated UTF-8
 *   diagnostic on non-zero return (may be NULL or 0).
 */
int32_t flk_verify_ndjson(
    const uint8_t *data,
    size_t len,
    bool strict_arena,
    uint32_t threads,
    uint8_t *err_buf,
    size_t err_buf_len
);

/*
 * Verify a standalone KPRF\x01 binary proof bundle in memory.
 * - verify_builtins: when true, runs canonical Lean 4 primitive pinning before checking.
 */
int32_t flk_verify_kproof(
    const uint8_t *data,
    size_t len,
    bool verify_builtins,
    uint32_t threads,
    uint8_t *err_buf,
    size_t err_buf_len
);

/*
 * Authenticate and structurally validate a FLKSNAP\x01 snapshot buffer in memory
 * (Merkle root + parallel 16 MiB SHA-256 stripes + arena bounds).
 */
int32_t flk_verify_snapshot(
    const uint8_t *data,
    size_t len,
    uint32_t threads,
    uint8_t *err_buf,
    size_t err_buf_len
);

#ifdef __cplusplus
}
#endif

#endif /* FLK_FFI_H */
