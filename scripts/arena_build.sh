#!/usr/bin/env bash
# Lean Kernel Arena build script for fast-lean-kernel.
#
# Builds the release binary with `-C target-cpu=native` (unless overridden in RUSTFLAGS)
# and optional LLVM Profile-Guided Optimization trained solely on Lean's standard `Init`
# module exported by the host Lean toolchain (`lean --print-prefix`). If `leanexport` or
# a matching `llvm-profdata` is unavailable in the container, falls back cleanly to a
# native release build.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$REPO_ROOT"

TRAIN_INIT=0
if [[ "${1:-}" == "--train-init" ]]; then
  TRAIN_INIT=1
fi

HOST_TARGET="$(rustc -vV | sed -n 's/^host: //p')"
RUSTC_LLVM_VERSION="$(rustc -vV | sed -n 's/^LLVM version: //p' | head -n 1)"

if [[ "${RUSTFLAGS:-}" != *"target-cpu="* ]]; then
  export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-C target-cpu=native"
fi

BUILD_CMD=(cargo build --release --locked)
BINARY="$REPO_ROOT/target/release/fast-lean-kernel"

find_matching_profdata() {
  local sysroot candidate ver
  sysroot="$(rustc --print sysroot 2>/dev/null || true)"
  local candidates=()
  if [[ -n "$sysroot" && -n "$HOST_TARGET" ]]; then
    candidates+=("$sysroot/lib/rustlib/$HOST_TARGET/bin/llvm-profdata")
  fi
  if command -v llvm-profdata >/dev/null 2>&1; then
    candidates+=("$(command -v llvm-profdata)")
  fi
  for candidate in "${candidates[@]}"; do
    [[ -x "$candidate" ]] || continue
    ver="$("$candidate" --version 2>&1 | sed -nE 's/.*LLVM version ([0-9]+(\.[0-9]+)*).*/\1/p' | head -n 1 || true)"
    if [[ -z "$RUSTC_LLVM_VERSION" || "$ver" == "$RUSTC_LLVM_VERSION" ]]; then
      printf '%s\n' "$candidate"
      return 0
    fi
  done
  return 1
}

find_leanexport() {
  if command -v lean >/dev/null 2>&1; then
    local prefix
    prefix="$(lean --print-prefix 2>/dev/null || true)"
    if [[ -n "$prefix" && -x "$prefix/bin/leanexport" ]]; then
      printf '%s\n' "$prefix/bin/leanexport"
      return 0
    fi
  fi
  if command -v leanexport >/dev/null 2>&1; then
    command -v leanexport
    return 0
  fi
  return 1
}

if [[ "$TRAIN_INIT" == "1" ]]; then
  PROFDATA="$(find_matching_profdata || true)"
  LEANEXPORT="$(find_leanexport || true)"
  if [[ -n "$PROFDATA" && -n "$LEANEXPORT" ]]; then
    PROFILE_DIR="$(mktemp -d)"
    trap 'rm -rf -- "$PROFILE_DIR"' EXIT
    mkdir -p "$PROFILE_DIR/raw"
    INIT_NDJSON="$PROFILE_DIR/init.ndjson"
    if "$LEANEXPORT" Init > "$INIT_NDJSON" && [[ -s "$INIT_NDJSON" ]]; then
      # Keep -pgo-instr-select=false in both Stage 1 and Stage 3 to avoid LLVM 23
      # select-counter corruption while retaining full block/edge/call PGO.
      PGO_COMMON="-Cllvm-args=-pgo-instr-select=false"
      RUSTFLAGS="$RUSTFLAGS $PGO_COMMON -Cprofile-generate=$PROFILE_DIR/raw" "${BUILD_CMD[@]}"
      LLVM_PROFILE_FILE="$PROFILE_DIR/raw/%p-%m.profraw" \
        "$BINARY" --strict-arena -j 4 -- "$INIT_NDJSON" >/dev/null
      if "$PROFDATA" merge -o "$PROFILE_DIR/merged.profdata" "$PROFILE_DIR"/raw/*.profraw; then
        RUSTFLAGS="$RUSTFLAGS $PGO_COMMON -Cprofile-use=$PROFILE_DIR/merged.profdata" "${BUILD_CMD[@]}"
        exit 0
      fi
    fi
    echo "[arena_build] PGO training skipped; falling back to native release build" >&2
  else
    echo "[arena_build] matching llvm-profdata or leanexport unavailable; building native release" >&2
  fi
fi

"${BUILD_CMD[@]}"
