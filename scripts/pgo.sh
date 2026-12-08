#!/usr/bin/env bash
# Two-stage LLVM Profile-Guided Optimization (PGO) build driver for fast-lean-kernel.
#
# Usage:
#   scripts/pgo.sh [--tests DIR] [--out-dir DIR] [--offline]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

CARGO_BIN="${CARGO:-cargo}"
RUSTC_BIN="${RUSTC:-rustc}"

TESTS_DIR=""
TESTS_EXPLICIT=0
OUT_DIR=""
CARGO_BUILD_ARGS=()

usage() {
  cat <<'EOF'
Usage: scripts/pgo.sh [--tests DIR] [--out-dir DIR] [--offline]

Options:
  --tests DIR     Directory of NDJSON profiling fixtures (defaults to ~/arena-assets
                  or /root/fast-lean-kernel-assets if present, else synthetic fixtures)
  --out-dir DIR   Directory for raw/merged PGO profiles (default: <target>/pgo)
  --offline       Pass --offline to cargo build invocations
  -h, --help      Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --tests)
      if [[ $# -lt 2 || -z "$2" ]]; then
        echo "error: --tests requires a directory argument" >&2
        exit 2
      fi
      TESTS_DIR="$2"
      TESTS_EXPLICIT=1
      shift 2
      ;;
    --tests=*)
      TESTS_DIR="${1#--tests=}"
      if [[ -z "$TESTS_DIR" ]]; then
        echo "error: --tests= requires a non-empty directory argument" >&2
        exit 2
      fi
      TESTS_EXPLICIT=1
      shift
      ;;
    --out-dir)
      if [[ $# -lt 2 || -z "$2" ]]; then
        echo "error: --out-dir requires a directory argument" >&2
        exit 2
      fi
      OUT_DIR="$2"
      shift 2
      ;;
    --out-dir=*)
      OUT_DIR="${1#--out-dir=}"
      if [[ -z "$OUT_DIR" ]]; then
        echo "error: --out-dir= requires a non-empty directory argument" >&2
        exit 2
      fi
      shift
      ;;
    --offline)
      CARGO_BUILD_ARGS+=(--offline)
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "error: unknown option '$1'" >&2
      usage >&2
      exit 2
      ;;
  esac
done

find_llvm_profdata() {
  if [[ -n "${LLVM_PROFDATA:-}" ]]; then
    if [[ -x "$LLVM_PROFDATA" ]] || command -v "$LLVM_PROFDATA" >/dev/null 2>&1; then
      printf '%s\n' "$LLVM_PROFDATA"
      return 0
    fi
    echo "error: LLVM_PROFDATA='$LLVM_PROFDATA' is not executable or in PATH" >&2
    return 1
  fi

  local sysroot host candidate
  sysroot="$("$RUSTC_BIN" --print sysroot 2>/dev/null || true)"
  host="$("$RUSTC_BIN" -vV 2>/dev/null | sed -n 's/^host: //p' | head -n 1 || true)"

  if [[ -n "$sysroot" && -n "$host" ]]; then
    for candidate in \
      "$sysroot/lib/rustlib/$host/bin/llvm-profdata" \
      "$sysroot/lib/rustlib/$host/bin/llvm-profdata.exe"
    do
      if [[ -x "$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
    done
  fi

  if [[ -n "$sysroot" && -d "$sysroot/lib/rustlib" ]]; then
    candidate="$(find "$sysroot/lib/rustlib" -maxdepth 3 -type f \( -name 'llvm-profdata' -o -name 'llvm-profdata.exe' \) 2>/dev/null | head -n 1 || true)"
    if [[ -n "$candidate" && -x "$candidate" ]]; then
      printf '%s\n' "$candidate"
      return 0
    fi
  fi

  if command -v llvm-profdata >/dev/null 2>&1; then
    command -v llvm-profdata
    return 0
  fi

  echo "error: llvm-profdata not found in rustup sysroot (${sysroot:-unknown}) or PATH." >&2
  echo "Install the matching rustup llvm-tools component and retry:" >&2
  echo "  rustup component add llvm-tools" >&2
  echo "(or llvm-tools-preview, or set LLVM_PROFDATA=/path/to/llvm-profdata matching rustc's LLVM version)" >&2
  return 1
}

if ! command -v "$CARGO_BIN" >/dev/null 2>&1; then
  if [[ -z "${CARGO:-}" && -n "${HOME:-}" && -x "$HOME/.cargo/bin/cargo" ]]; then
    export PATH="$HOME/.cargo/bin:$PATH"
  fi
fi

if ! command -v "$CARGO_BIN" >/dev/null 2>&1; then
  echo "error: cargo executable '$CARGO_BIN' not found in PATH" >&2
  exit 1
fi
if ! command -v "$RUSTC_BIN" >/dev/null 2>&1; then
  echo "error: rustc executable '$RUSTC_BIN' not found in PATH" >&2
  exit 1
fi

LLVM_PROFDATA_BIN="$(find_llvm_profdata)"

TARGET_DIR="${CARGO_TARGET_DIR:-$REPO_ROOT/target}"
mkdir -p "$TARGET_DIR"
TARGET_DIR="$(cd "$TARGET_DIR" && pwd)"

if [[ -z "$OUT_DIR" ]]; then
  OUT_DIR="$TARGET_DIR/pgo"
fi
mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd)"

PROFRAW_DIR="$OUT_DIR/profraw"
MERGED_PROFDATA="$OUT_DIR/merged.profdata"
rm -rf "$PROFRAW_DIR" "$MERGED_PROFDATA"
mkdir -p "$PROFRAW_DIR"

if [[ "$TESTS_EXPLICIT" -eq 1 ]]; then
  if [[ ! -d "$TESTS_DIR" ]]; then
    echo "error: --tests directory does not exist: $TESTS_DIR" >&2
    exit 2
  fi
  TESTS_DIR="$(cd "$TESTS_DIR" && pwd)"
else
  for candidate_dir in "${HOME:-}/arena-assets" "/root/fast-lean-kernel-assets"; do
    if [[ -n "$candidate_dir" && -d "$candidate_dir" ]]; then
      TESTS_DIR="$(cd "$candidate_dir" && pwd)"
      break
    fi
  done
fi

WORKLOAD_FILES=()
if [[ -n "$TESTS_DIR" ]]; then
  if [[ -f "$TESTS_DIR/good/init-prelude.ndjson" ]]; then
    WORKLOAD_FILES+=("$TESTS_DIR/good/init-prelude.ndjson")
  fi
  search_root="$TESTS_DIR"
  if [[ -d "$TESTS_DIR/good" ]]; then
    search_root="$TESTS_DIR/good"
  fi
  while IFS= read -r fixture; do
    if [[ "$fixture" != "$TESTS_DIR/good/init-prelude.ndjson" ]]; then
      WORKLOAD_FILES+=("$fixture")
    fi
    if [[ "${#WORKLOAD_FILES[@]}" -ge 25 ]]; then
      break
    fi
  done < <(find "$search_root" -maxdepth 3 -type f -name '*.ndjson' -size -4M 2>/dev/null | LC_ALL=C sort)

  if [[ "${#WORKLOAD_FILES[@]}" -eq 0 ]]; then
    echo "error: no .ndjson profiling fixtures found under $TESTS_DIR" >&2
    exit 2
  fi
else
  SYNTH_DIR="$OUT_DIR/fixtures"
  mkdir -p "$SYNTH_DIR"
  SYNTH_FILE="$SYNTH_DIR/synthetic-prelude.ndjson"
  cat > "$SYNTH_FILE" <<'EOF'
{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"idProp"}}
{"in":3,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":3,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":1,"type":0,"body":3,"binderInfo":"default"}}
{"ie":5,"lam":{"name":3,"type":1,"body":1,"binderInfo":"default"}}
{"ie":6,"lam":{"name":1,"type":0,"body":5,"binderInfo":"default"}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"def":{"name":2,"levelParams":[],"type":4,"value":6,"hints":"abbrev","safety":"safe","all":[2]}}
EOF
  WORKLOAD_FILES+=("$SYNTH_FILE")
fi

BASE_RUSTFLAGS="${RUSTFLAGS:-}"
STAGE1_BIN="$TARGET_DIR/release/fast-lean-kernel"

echo "[pgo] Stage 1/3: building instrumented release binary..."
(
  cd "$REPO_ROOT"
  RUSTFLAGS="${BASE_RUSTFLAGS:+$BASE_RUSTFLAGS }-Cprofile-generate=${PROFRAW_DIR}" \
    CARGO_TARGET_DIR="$TARGET_DIR" \
    "$CARGO_BIN" build --release ${CARGO_BUILD_ARGS[@]+"${CARGO_BUILD_ARGS[@]}"}
)

echo "[pgo] Stage 2/3: running profiling workload (${#WORKLOAD_FILES[@]} NDJSON fixture(s))..."
run_workload_case() {
  local extra_flags=("$@")
  local rc=0
  LLVM_PROFILE_FILE="$PROFRAW_DIR/flk-%p-%m.profraw" \
    "$STAGE1_BIN" "${extra_flags[@]}" >/dev/null || rc=$?
  if [[ "$rc" -gt 2 ]]; then
    echo "error: profiling run exited abnormally ($rc): $STAGE1_BIN ${extra_flags[*]}" >&2
    exit "$rc"
  fi
}

for fixture in "${WORKLOAD_FILES[@]}"; do
  run_workload_case "$fixture"
done
# Also exercise the multi-threaded parallel DAG & session-cache path.
run_workload_case -j 0 "${WORKLOAD_FILES[0]}"

shopt -s nullglob
PROFRAW_FILES=("$PROFRAW_DIR"/*.profraw)
shopt -u nullglob

if [[ "${#PROFRAW_FILES[@]}" -eq 0 ]]; then
  echo "error: profiling workload generated no .profraw files in $PROFRAW_DIR" >&2
  exit 1
fi

echo "[pgo] Merging ${#PROFRAW_FILES[@]} raw profile(s) with $LLVM_PROFDATA_BIN..."
if ! "$LLVM_PROFDATA_BIN" merge -o "$MERGED_PROFDATA" "${PROFRAW_FILES[@]}"; then
  rustc_ver="$("$RUSTC_BIN" -vV 2>/dev/null | sed -n 's/^LLVM version: //p' | head -n 1 || echo unknown)"
  echo "error: llvm-profdata merge failed (rustc LLVM=${rustc_ver}, tool=${LLVM_PROFDATA_BIN})." >&2
  echo "If this is an LLVM version mismatch, install rustup's matching llvm-tools component:" >&2
  echo "  rustup component add llvm-tools" >&2
  echo "or point LLVM_PROFDATA to an llvm-profdata binary matching LLVM ${rustc_ver}." >&2
  exit 1
fi

echo "[pgo] Stage 3/3: building PGO-optimized release binary..."
(
  cd "$REPO_ROOT"
  RUSTFLAGS="${BASE_RUSTFLAGS:+$BASE_RUSTFLAGS }-Cprofile-use=${MERGED_PROFDATA} -Ctarget-cpu=native" \
    CARGO_TARGET_DIR="$TARGET_DIR" \
    "$CARGO_BIN" build --release ${CARGO_BUILD_ARGS[@]+"${CARGO_BUILD_ARGS[@]}"}
)

echo "[pgo] Done."
echo "  profile: $MERGED_PROFDATA"
echo "  binary:  $STAGE1_BIN"
