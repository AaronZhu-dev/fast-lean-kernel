//! End-to-end CLI integration tests executing the compiled `fast-lean-kernel` binary.

use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

const BIN: &str = env!("CARGO_BIN_EXE_fast-lean-kernel");

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let p = std::env::temp_dir().join(format!(
                "flk-cli-e2e-{prefix}-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("failed to create temp dir {}: {e}", p.display()),
            }
        }
    }

    fn path(&self) -> &Path {
        &self.0
    }

    fn write_file(&self, rel: &str, contents: &[u8]) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, contents).unwrap();
        path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_bin(args: &[&str], envs: &[(&str, Option<&str>)], stdin_bytes: Option<&[u8]>) -> Output {
    let mut cmd = Command::new(BIN);
    cmd.args(args)
        .env_remove("IN")
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_INIT_LIB");
    for &(k, v) in envs {
        match v {
            Some(val) => {
                cmd.env(k, val);
            }
            None => {
                cmd.env_remove(k);
            }
        }
    }
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn fast-lean-kernel");
    if let Some(bytes) = stdin_bytes {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin.write_all(bytes).expect("write stdin");
    }
    child.wait_with_output().expect("wait fast-lean-kernel")
}

// Valid tiny NDJSON: `axiom myProp : Sort 0` and `def myDef : Sort 1 := Sort 0`.
const VALID_NDJSON: &[u8] = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"myProp"}}
{"in":2,"str":{"pre":0,"str":"myDef"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"def":{"name":2,"levelParams":[],"type":1,"value":0,"hints":"abbrev","safety":"safe","all":[2]}}
"#;

// Unsound NDJSON: `def badDef : Sort 0 := Sort 0` (Sort 0 has type Sort 1, not Sort 0).
const INVALID_TYPE_MISMATCH_NDJSON: &[u8] = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"badDef"}}
{"ie":0,"sort":0}
{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"abbrev","safety":"safe","all":[1]}}
"#;

// Compiler-trust axiom: `axiom Lean.trustCompiler : Sort 0`.
const TRUST_COMPILER_NDJSON: &[u8] = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Lean"}}
{"in":2,"str":{"pre":1,"str":"trustCompiler"}}
{"ie":0,"sort":0}
{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}
"#;

// Minimal synthetic `.olean` (4.36.0) builder for E2E module closure tests.
const BASE_ADDR: u64 = 0x40000;

struct OleanBuilder(Vec<u8>);

impl OleanBuilder {
    fn new() -> Self {
        let mut b = vec![0; 96];
        b[..6].copy_from_slice(b"olean\x02");
        b[7..13].copy_from_slice(b"4.36.0");
        b[40..80].fill(b'a');
        b[80..88].copy_from_slice(&BASE_ADDR.to_le_bytes());
        Self(b)
    }

    fn at(&self) -> u64 {
        BASE_ADDR + self.0.len() as u64
    }

    fn ctor(&mut self, tag: u8, fields: &[u64], scalars: &[u8]) -> u64 {
        let at = self.at();
        let n = (8 + fields.len() * 8 + scalars.len()).next_multiple_of(8);
        self.0
            .extend([0, 0, 0, 0, n as u8, 0, fields.len() as u8, tag]);
        for &p in fields {
            self.0.extend(p.to_le_bytes());
        }
        self.0.extend(scalars);
        self.0.resize(self.0.len().next_multiple_of(8), 0);
        at
    }

    fn string(&mut self, s: &str) -> u64 {
        let at = self.at();
        self.0.extend([0, 0, 0, 0, 1, 0, 0, 249]);
        let n = s.len() as u64 + 1;
        for k in [n, n, s.chars().count() as u64] {
            self.0.extend(k.to_le_bytes());
        }
        self.0.extend(s.as_bytes());
        self.0.push(0);
        self.0.resize(self.0.len().next_multiple_of(8), 0);
        at
    }

    fn name(&mut self, segs: impl IntoIterator<Item = impl AsRef<str>>) -> u64 {
        let mut p = 1;
        for seg in segs {
            let s = self.string(seg.as_ref());
            p = self.ctor(1, &[p, s], &[0; 8]);
        }
        p
    }

    fn array(&mut self, fields: &[u64]) -> u64 {
        let p = self.at();
        let n = fields.len() as u64;
        self.0.extend([0, 0, 0, 0, 1, 0, 0, 246]);
        self.0.extend(n.to_le_bytes());
        self.0.extend(n.to_le_bytes());
        for &v in fields {
            self.0.extend(v.to_le_bytes());
        }
        p
    }

    fn build(imports: &[&str], constant: &str) -> Vec<u8> {
        let mut b = Self::new();
        let mut items = Vec::new();
        for imp in imports {
            let n = b.name(imp.split('.'));
            items.push(b.ctor(0, &[n], &[0, 1, 0]));
        }
        let imports = b.array(&items);
        let name = b.name([constant]);
        let sort = b.ctor(3, &[1], &[0; 8]);
        let common = b.ctor(0, &[name, 1, sort], &[]);
        let val = b.ctor(0, &[common], &[0]);
        let wrapper = b.ctor(0, &[val], &[]);
        let names = b.array(&[name]);
        let constants = b.array(&[wrapper]);
        let empty = b.array(&[]);
        let root = b.ctor(0, &[imports, names, constants, empty, empty], &[1]);
        b.0[88..96].copy_from_slice(&root.to_le_bytes());
        b.0
    }
}

fn write_olean(root: &Path, module: &str, imports: &[&str], constant: &str) {
    let mut path = root.to_path_buf();
    for seg in module.split('.') {
        path.push(seg);
    }
    path.set_extension("olean");
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, OleanBuilder::build(imports, constant)).unwrap();
}

// Strict dependency-free RFC 8259 JSON parser for validating `--json` CLI output.
#[derive(Debug, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn as_f64(&self) -> Option<f64> {
        match self {
            JsonVal::Num(n) => Some(*n),
            _ => None,
        }
    }

    fn as_array(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(xs) => Some(xs),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn parse(input: &'a str) -> Result<JsonVal, String> {
        let mut p = Self {
            src: input.as_bytes(),
            pos: 0,
        };
        p.skip_ws();
        let val = p.parse_val()?;
        p.skip_ws();
        if p.pos != p.src.len() {
            return Err(format!("trailing bytes at offset {}", p.pos));
        }
        Ok(val)
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len()
            && matches!(self.src[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn expect(&mut self, b: u8) -> Result<(), String> {
        match self.peek() {
            Some(c) if c == b => {
                self.pos += 1;
                Ok(())
            }
            other => Err(format!(
                "expected {:?}, got {other:?} at {}",
                b as char, self.pos
            )),
        }
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => {
                if self.src[self.pos..].starts_with(b"null") {
                    self.pos += 4;
                    Ok(JsonVal::Null)
                } else {
                    Err("invalid null".into())
                }
            }
            Some(b't') => {
                if self.src[self.pos..].starts_with(b"true") {
                    self.pos += 4;
                    Ok(JsonVal::Bool(true))
                } else {
                    Err("invalid true".into())
                }
            }
            Some(b'f') => {
                if self.src[self.pos..].starts_with(b"false") {
                    self.pos += 5;
                    Ok(JsonVal::Bool(false))
                } else {
                    Err("invalid false".into())
                }
            }
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b'[') => self.parse_arr(),
            Some(b'{') => self.parse_obj(),
            Some(b'-' | b'0'..=b'9') => self.parse_num(),
            other => Err(format!("unexpected byte {other:?} at {}", self.pos)),
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = self
                        .peek()
                        .ok_or_else(|| "unterminated escape".to_string())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .src
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "short unicode escape".to_string())?;
                            self.pos += 4;
                            let code = u32::from_str_radix(
                                std::str::from_utf8(hex).map_err(|e| e.to_string())?,
                                16,
                            )
                            .map_err(|e| e.to_string())?;
                            let ch = char::from_u32(code)
                                .ok_or_else(|| format!("unsupported \\u escape {code:#x}"))?;
                            out.push(ch);
                        }
                        other => return Err(format!("invalid escape \\{other}")),
                    }
                }
                c if c < 0x20 => return Err("unescaped control char".into()),
                _ => {
                    self.pos -= 1;
                    let rest =
                        std::str::from_utf8(&self.src[self.pos..]).map_err(|e| e.to_string())?;
                    let ch = rest.chars().next().unwrap();
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err("unterminated string".into())
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(b'0'..=b'9') = self.peek() {
            self.pos += 1;
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            while let Some(b'0'..=b'9') = self.peek() {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while let Some(b'0'..=b'9') = self.peek() {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.src[start..self.pos]).map_err(|e| e.to_string())?;
        let n = s
            .parse::<f64>()
            .map_err(|e| format!("bad number {s}: {e}"))?;
        if !n.is_finite() {
            return Err("non-finite JSON number".into());
        }
        Ok(JsonVal::Num(n))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.expect(b'[')?;
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                other => return Err(format!("expected ',' or ']' in array, got {other:?}")),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.expect(b'{')?;
        self.skip_ws();
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            self.expect(b':')?;
            let val = self.parse_val()?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                other => return Err(format!("expected ',' or '}}' in object, got {other:?}")),
            }
        }
    }
}

#[test]
fn cli_help_exits_zero() {
    for flag in ["--help", "-h"] {
        let out = run_bin(&[flag], &[], None);
        assert_eq!(out.status.code(), Some(0), "flag={flag}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("Usage: fast-lean-kernel"));
        assert!(stdout.contains("--olean"));
        assert!(stdout.contains("--lean-path"));
        assert!(stdout.contains("--json"));
        assert!(stdout.contains("--strict-arena"));
    }
}

#[test]
fn ndjson_valid_via_positional_arg_exits_zero() {
    let dir = TempDir::new("pos");
    let file = dir.write_file("valid.ndjson", VALID_NDJSON);
    let path_str = file.to_str().unwrap();

    let out = run_bin(&[path_str], &[], None);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn ndjson_valid_via_in_env_var_exits_zero() {
    let dir = TempDir::new("env");
    let file = dir.write_file("valid.ndjson", VALID_NDJSON);
    let path_str = file.to_str().unwrap();

    let out = run_bin(&[], &[("IN", Some(path_str))], None);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn ndjson_valid_via_stdin_and_json_exits_zero() {
    let out = run_bin(&["--json"], &[], Some(VALID_NDJSON));
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = std::str::from_utf8(&out.stdout).expect("utf8 json");
    let json = JsonParser::parse(stdout).expect("valid json output");
    assert_eq!(
        json.get("kernel").and_then(JsonVal::as_str),
        Some("fast-lean-kernel")
    );
    let run = &json.get("runs").and_then(JsonVal::as_array).unwrap()[0];
    assert_eq!(run.get("module").and_then(JsonVal::as_str), Some("<stdin>"));
    assert_eq!(run.get("ok").and_then(JsonVal::as_bool), Some(true));
    assert_eq!(
        run.get("outcome").and_then(JsonVal::as_str),
        Some("accepted")
    );
    assert_eq!(
        run.get("policy").and_then(JsonVal::as_str),
        Some("strict_arena")
    );
    assert_eq!(run.get("constants").and_then(JsonVal::as_f64), Some(2.0));
    assert!(run.get("peak_rss_mib").and_then(JsonVal::as_f64).unwrap() >= 0.0);
}

#[test]
fn ndjson_invalid_type_mismatch_exits_one() {
    let dir = TempDir::new("bad");
    let file = dir.write_file("bad.ndjson", INVALID_TYPE_MISMATCH_NDJSON);
    let path_str = file.to_str().unwrap();

    let out = run_bin(&[path_str], &[], None);
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("REJECTED:"), "stderr={stderr}");
}

#[test]
fn ndjson_trust_compiler_strict_arena_exits_two() {
    let dir = TempDir::new("trust");
    let file = dir.write_file("trust.ndjson", TRUST_COMPILER_NDJSON);
    let path_str = file.to_str().unwrap();

    let strict = run_bin(&["--strict-arena", path_str], &[], None);
    assert_eq!(strict.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&strict.stderr);
    assert!(stderr.contains("DECLINED:"), "stderr={stderr}");

    let allow = run_bin(&["--allow-unsafe", path_str], &[], None);
    assert_eq!(allow.status.code(), Some(0));
}

#[test]
fn missing_file_and_bad_cli_flags_exit_nonzero_cleanly() {
    let dir = TempDir::new("errors");
    let missing = dir.path().join("does-not-exist.ndjson");
    let missing_out = run_bin(&[missing.to_str().unwrap()], &[], None);
    assert_ne!(missing_out.status.code(), Some(0));
    let missing_err = String::from_utf8_lossy(&missing_out.stderr);
    assert!(!missing_err.contains("panicked"), "stderr={missing_err}");

    let valid = dir.write_file("ok.ndjson", VALID_NDJSON);
    for bad_args in [
        vec!["--no-such-flag"],
        vec!["--threads", "not_a_number"],
        vec!["--lean-path"],
        vec!["--olean"],
        vec!["--olean", "Init.Prelude", valid.to_str().unwrap()],
    ] {
        let out = run_bin(&bad_args, &[], None);
        assert_eq!(out.status.code(), Some(2), "args={bad_args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("error:"),
            "args={bad_args:?} stderr={stderr}"
        );
        assert!(
            !stderr.contains("panicked"),
            "args={bad_args:?} stderr={stderr}"
        );
    }
}

#[test]
fn olean_missing_module_with_json_emits_valid_json_and_exits_one() {
    let dir = TempDir::new("missing-olean");
    let root = dir.path().to_str().unwrap();

    let out = run_bin(
        &["--olean", "Missing.Module", "--lean-path", root, "--json"],
        &[],
        None,
    );
    assert_eq!(out.status.code(), Some(1));
    let stdout = std::str::from_utf8(&out.stdout).expect("utf8 json");
    let json = JsonParser::parse(stdout).expect("valid json output");
    assert_eq!(
        json.get("kernel").and_then(JsonVal::as_str),
        Some("fast-lean-kernel")
    );
    let runs = json.get("runs").and_then(JsonVal::as_array).unwrap();
    assert_eq!(runs.len(), 1);
    let run = &runs[0];
    assert_eq!(
        run.get("module").and_then(JsonVal::as_str),
        Some("Missing.Module")
    );
    assert_eq!(
        run.get("modules").and_then(JsonVal::as_array),
        Some(&[JsonVal::Str("Missing.Module".into())][..])
    );
    assert_eq!(
        run.get("policy").and_then(JsonVal::as_str),
        Some("olean_library")
    );
    assert_eq!(run.get("ok").and_then(JsonVal::as_bool), Some(false));
    assert_eq!(
        run.get("outcome").and_then(JsonVal::as_str),
        Some("rejected")
    );
    assert_eq!(run.get("constants").and_then(JsonVal::as_f64), Some(0.0));
    assert!(run.get("wall_s").and_then(JsonVal::as_f64).unwrap() > 0.0);
    assert!(run.get("peak_rss_mib").and_then(JsonVal::as_f64).unwrap() >= 0.0);
    assert!(!run
        .get("error")
        .and_then(JsonVal::as_str)
        .unwrap()
        .is_empty());
}

#[test]
fn lean_path_splits_colon_semicolon_and_repeatable_flags() {
    let dir = TempDir::new("lean-path");
    let root1 = dir.path().join("lib1");
    let root2 = dir.path().join("lib2");
    write_olean(&root1, "ModA", &[], "ModA.ax");
    write_olean(&root2, "ModB", &["ModA"], "ModB.ax");

    // Without root1, resolving ModB's import ModA must fail.
    let fail = run_bin(
        &["--olean", "ModB", "--lean-path", root2.to_str().unwrap()],
        &[],
        None,
    );
    assert_eq!(fail.status.code(), Some(1));

    // Platform `join_paths` (colon on Unix, semicolon on Windows).
    let joined = std::env::join_paths([&root1, &root2]).unwrap();
    let joined_str = joined.to_str().unwrap();
    let ok_joined = run_bin(
        &["--olean", "ModB", "--lean-path", joined_str, "--json"],
        &[],
        None,
    );
    assert_eq!(
        ok_joined.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&ok_joined.stderr)
    );
    let json = JsonParser::parse(std::str::from_utf8(&ok_joined.stdout).unwrap()).unwrap();
    let run = &json.get("runs").and_then(JsonVal::as_array).unwrap()[0];
    assert_eq!(run.get("ok").and_then(JsonVal::as_bool), Some(true));
    assert_eq!(
        run.get("modules_loaded").and_then(JsonVal::as_f64),
        Some(2.0)
    );
    assert_eq!(run.get("constants").and_then(JsonVal::as_f64), Some(2.0));

    // Semicolon-separated list also works on Unix inside a single --lean-path value.
    let semi = format!("{};{}", root1.display(), root2.display());
    let ok_semi = run_bin(&["--olean", "ModB", "--lean-path", &semi], &[], None);
    assert_eq!(ok_semi.status.code(), Some(0));

    // Repeatable --lean-path flags remain supported.
    let ok_rep = run_bin(
        &[
            "--olean",
            "ModB",
            "--lean-path",
            root1.to_str().unwrap(),
            "--lean-path",
            root2.to_str().unwrap(),
        ],
        &[],
        None,
    );
    assert_eq!(ok_rep.status.code(), Some(0));

    // Fallback via LEAN_PATH env var when --lean-path is omitted.
    let mut env_path = OsString::new();
    env_path.push(&joined);
    let ok_env = run_bin(
        &["--olean", "ModB"],
        &[("LEAN_PATH", Some(env_path.to_str().unwrap()))],
        None,
    );
    assert_eq!(ok_env.status.code(), Some(0));
}

#[test]
fn olean_multiple_modules_json_lists_all_modules_and_policy() {
    let dir = TempDir::new("multi-mod");
    let root1 = dir.path().join("r1");
    let root2 = dir.path().join("r2");
    write_olean(&root1, "Shared", &[], "Shared.ax");
    write_olean(&root1, "ModOne", &["Shared"], "ModOne.ax");
    write_olean(&root2, "ModTwo", &["Shared"], "ModTwo.ax");

    let joined = std::env::join_paths([&root1, &root2]).unwrap();
    let joined_str = joined.to_str().unwrap();
    let out_default = run_bin(
        &[
            "--olean",
            "ModOne",
            "--olean",
            "ModTwo",
            "--lean-path",
            joined_str,
            "--json",
        ],
        &[],
        None,
    );
    assert_eq!(
        out_default.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out_default.stderr)
    );
    let json = JsonParser::parse(std::str::from_utf8(&out_default.stdout).unwrap()).unwrap();
    let run = &json.get("runs").and_then(JsonVal::as_array).unwrap()[0];
    assert_eq!(
        run.get("module").and_then(JsonVal::as_str),
        Some("ModOne,ModTwo")
    );
    assert_eq!(
        run.get("modules").and_then(JsonVal::as_array),
        Some(&[JsonVal::Str("ModOne".into()), JsonVal::Str("ModTwo".into())][..])
    );
    assert_eq!(
        run.get("policy").and_then(JsonVal::as_str),
        Some("olean_library")
    );
    assert_eq!(
        run.get("modules_loaded").and_then(JsonVal::as_f64),
        Some(3.0)
    );
    assert_eq!(run.get("constants").and_then(JsonVal::as_f64), Some(3.0));
    assert_eq!(run.get("ok").and_then(JsonVal::as_bool), Some(true));

    // With --strict-arena, policy reflects strict_arena cleanly.
    let out_strict = run_bin(
        &[
            "--strict-arena",
            "--olean",
            "ModOne",
            "--olean",
            "ModTwo",
            "--lean-path",
            joined_str,
            "--json",
        ],
        &[],
        None,
    );
    assert_eq!(out_strict.status.code(), Some(0));
    let json_strict = JsonParser::parse(std::str::from_utf8(&out_strict.stdout).unwrap()).unwrap();
    let run_strict = &json_strict.get("runs").and_then(JsonVal::as_array).unwrap()[0];
    assert_eq!(
        run_strict.get("policy").and_then(JsonVal::as_str),
        Some("strict_arena")
    );
    assert_eq!(
        run_strict.get("modules").and_then(JsonVal::as_array),
        Some(&[JsonVal::Str("ModOne".into()), JsonVal::Str("ModTwo".into())][..])
    );
}
