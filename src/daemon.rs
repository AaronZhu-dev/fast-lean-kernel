#![forbid(unsafe_code)]

//! Bounded JSONL transport independent of the kernel and its checkpoint API.
//! Counters include every nonblank request, including protocol errors and stats.
//! Backend implementations own proof checking and rollback; backend panics are not
//! recovered (the release profile aborts on panic).

use std::io::{self, BufRead, Write};
use std::time::Instant;

pub const MAX_REQUEST_LINE_BYTES: usize = 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckRequest {
    pub id: Option<String>,
    pub kproof: String,
    pub allowed_axioms: Option<Vec<String>>,
    pub roots: Option<Vec<String>>,
    pub threads: Option<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckOutcome {
    Accepted,
    Rejected,
    Declined,
    Error,
}

impl CheckOutcome {
    fn label(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::Rejected => "rejected",
            Self::Declined => "declined",
            Self::Error => "error",
        }
    }

    fn exit_code(self) -> u8 {
        match self {
            Self::Accepted => 0,
            Self::Rejected => 1,
            Self::Declined | Self::Error => 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckResponse {
    pub outcome: CheckOutcome,
    pub decls: u64,
    pub elapsed_ms: u64,
    pub parse_ms: u64,
    pub used_axioms: Vec<String>,
    pub disallowed_axioms: Vec<String>,
    pub error: Option<String>,
}

impl CheckResponse {
    pub fn error(message: impl Into<String>) -> Self {
        Self {
            outcome: CheckOutcome::Error,
            decls: 0,
            elapsed_ms: 0,
            parse_ms: 0,
            used_axioms: Vec::new(),
            disallowed_axioms: Vec::new(),
            error: Some(message.into()),
        }
    }

    fn json(&self, id: Option<&str>) -> String {
        let mut output = format!(
            "{{\"ok\":{},\"outcome\":\"{}\",\"exit_code\":{},\"decls\":{},\"elapsed_ms\":{},\"parse_ms\":{},\"used_axioms\":{},\"disallowed_axioms\":{},\"error\":{}",
            self.outcome == CheckOutcome::Accepted,
            self.outcome.label(),
            self.outcome.exit_code(),
            self.decls,
            self.elapsed_ms,
            self.parse_ms,
            json_strings(&self.used_axioms),
            json_strings(&self.disallowed_axioms),
            self.error.as_deref().map(json_string).unwrap_or_else(|| "null".into()),
        );
        append_id(&mut output, id);
        output.push('}');
        output
    }
}

pub trait DaemonBackend {
    fn check_kproof(&mut self, req: &CheckRequest) -> CheckResponse;
    fn rollback_after_check(&mut self);
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct DaemonSummary {
    pub requests: u64,
    pub accepted: u64,
    pub rejected: u64,
    pub declined: u64,
    pub errors: u64,
    pub uptime_ms: u64,
}

enum Request {
    Invalid(Option<String>, &'static str),
    Ping(Option<String>),
    Stats(Option<String>),
    Shutdown(Option<String>),
    Check(CheckRequest),
}

fn append_id(output: &mut String, id: Option<&str>) {
    if let Some(id) = id {
        output.push_str(",\"id\":");
        output.push_str(&json_string(id));
    }
}

fn json_string(value: &str) -> String {
    use std::fmt::Write;
    let mut output = String::from("\"");
    for character in value.chars() {
        match character {
            '"' => output.push_str("\\\""),
            '\\' => output.push_str("\\\\"),
            '\n' => output.push_str("\\n"),
            '\r' => output.push_str("\\r"),
            '\t' => output.push_str("\\t"),
            '\u{08}' => output.push_str("\\b"),
            '\u{0c}' => output.push_str("\\f"),
            control if control <= '\u{1f}' => {
                write!(output, "\\u{:04x}", control as u32).expect("String write");
            }
            other => output.push(other),
        }
    }
    output.push('"');
    output
}

fn json_strings(values: &[String]) -> String {
    format!(
        "[{}]",
        values
            .iter()
            .map(|value| json_string(value))
            .collect::<Vec<_>>()
            .join(",")
    )
}

struct Parser<'a> {
    input: &'a str,
    offset: usize,
}

type ParseResult<T> = Result<T, &'static str>;

impl<'a> Parser<'a> {
    fn whitespace(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.offset += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.input.as_bytes().get(self.offset).copied()
    }

    fn consume(&mut self, byte: u8) -> bool {
        self.whitespace();
        if self.peek() == Some(byte) {
            self.offset += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, byte: u8) -> ParseResult<()> {
        if self.consume(byte) {
            Ok(())
        } else {
            Err("unexpected JSON token")
        }
    }

    fn hex_quad(&mut self) -> ParseResult<u32> {
        let mut value = 0;
        for _ in 0..4 {
            let digit = self
                .peek()
                .and_then(|byte| (byte as char).to_digit(16))
                .ok_or("invalid Unicode escape")?;
            value = (value << 4) | digit;
            self.offset += 1;
        }
        Ok(value)
    }

    fn string(&mut self) -> ParseResult<String> {
        self.expect(b'"')?;
        let mut value = String::new();
        loop {
            match self.peek().ok_or("unterminated string")? {
                b'"' => {
                    self.offset += 1;
                    return Ok(value);
                }
                b'\\' => {
                    self.offset += 1;
                    let escaped = self.peek().ok_or("unterminated escape")?;
                    self.offset += 1;
                    value.push(match escaped {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{08}',
                        b'f' => '\u{0c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let mut code = self.hex_quad()?;
                            if (0xd800..=0xdbff).contains(&code) {
                                if !self.input[self.offset..].starts_with("\\u") {
                                    return Err("missing low surrogate");
                                }
                                self.offset += 2;
                                let low = self.hex_quad()?;
                                if !(0xdc00..=0xdfff).contains(&low) {
                                    return Err("invalid low surrogate");
                                }
                                code = 0x10000 + ((code - 0xd800) << 10) + low - 0xdc00;
                            }
                            char::from_u32(code).ok_or("invalid Unicode scalar")?
                        }
                        _ => return Err("invalid string escape"),
                    });
                }
                0..=31 => return Err("unescaped control character"),
                _ => {
                    let character = self.input[self.offset..]
                        .chars()
                        .next()
                        .ok_or("invalid string")?;
                    self.offset += character.len_utf8();
                    value.push(character);
                }
            }
        }
    }

    fn strings(&mut self) -> ParseResult<Vec<String>> {
        self.expect(b'[')?;
        let mut values = Vec::new();
        if self.consume(b']') {
            return Ok(values);
        }
        loop {
            values.push(self.string()?);
            if self.consume(b']') {
                return Ok(values);
            }
            self.expect(b',')?;
        }
    }

    fn threads(&mut self) -> ParseResult<usize> {
        self.whitespace();
        if !matches!(self.peek(), Some(b'1'..=b'9')) {
            return Err("threads must be a positive integer");
        }
        let mut value = 0usize;
        while let Some(digit @ b'0'..=b'9') = self.peek() {
            value = value
                .checked_mul(10)
                .and_then(|value| value.checked_add((digit - b'0') as usize))
                .ok_or("threads out of range")?;
            self.offset += 1;
        }
        Ok(value)
    }

    fn request(mut self) -> ParseResult<Request> {
        self.expect(b'{')?;
        let mut cmd = None;
        let mut request = CheckRequest {
            id: None,
            kproof: String::new(),
            allowed_axioms: None,
            roots: None,
            threads: None,
        };
        let mut seen = 0u8;
        if !self.consume(b'}') {
            loop {
                let key = self.string()?;
                self.expect(b':')?;
                let bit = match key.as_str() {
                    "cmd" => 1,
                    "id" => 2,
                    "kproof" => 4,
                    "allowed_axioms" => 8,
                    "roots" => 16,
                    "threads" => 32,
                    _ => return Err("unknown request field"),
                };
                if seen & bit != 0 {
                    return Err("duplicate request field");
                }
                seen |= bit;
                match key.as_str() {
                    "cmd" => cmd = Some(self.string()?),
                    "id" => request.id = Some(self.string()?),
                    "kproof" => request.kproof = self.string()?,
                    "allowed_axioms" => request.allowed_axioms = Some(self.strings()?),
                    "roots" => request.roots = Some(self.strings()?),
                    "threads" => request.threads = Some(self.threads()?),
                    _ => unreachable!(),
                }
                if self.consume(b'}') {
                    break;
                }
                self.expect(b',')?;
            }
        }
        self.whitespace();
        if self.offset != self.input.len() {
            return Err("trailing JSON data");
        }
        match cmd.as_deref() {
            Some("ping") => Ok(Request::Ping(request.id)),
            Some("stats") => Ok(Request::Stats(request.id)),
            Some("shutdown") => Ok(Request::Shutdown(request.id)),
            Some("check") | None => {
                if request.kproof.is_empty() {
                    return Ok(Request::Invalid(
                        request.id,
                        "check requires nonempty kproof",
                    ));
                }
                Ok(Request::Check(request))
            }
            _ => Ok(Request::Invalid(request.id, "unknown command")),
        }
    }
}

fn read_line<R: BufRead>(reader: &mut R, line: &mut Vec<u8>) -> io::Result<bool> {
    line.clear();
    loop {
        let buffer = match reader.fill_buf() {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            result => result?,
        };
        if buffer.is_empty() {
            return Ok(!line.is_empty());
        }
        let newline = buffer.iter().position(|&byte| byte == b'\n');
        let length = newline.unwrap_or(buffer.len());
        let keep = length.min((MAX_REQUEST_LINE_BYTES + 1).saturating_sub(line.len()));
        line.extend_from_slice(&buffer[..keep]);
        reader.consume(length + usize::from(newline.is_some()));
        if newline.is_some() {
            return Ok(true);
        }
    }
}

/// Serve until shutdown, EOF, or an I/O failure. Every returned backend result
/// is rolled back before output, including when writing or flushing fails.
/// The byte limit excludes LF; an optional CR counts towards the limit.
/// IDs are echoed after successful field parsing, including command validation
/// errors. Malformed JSON or invalid field schemas do not have a trusted ID.
pub fn serve_stdio<R: BufRead, W: Write, B: DaemonBackend>(
    mut reader: R,
    writer: &mut W,
    backend: &mut B,
) -> io::Result<DaemonSummary> {
    let started = Instant::now();
    let mut summary = DaemonSummary::default();
    let mut line = Vec::new();
    while read_line(&mut reader, &mut line)? {
        if line.len() <= MAX_REQUEST_LINE_BYTES
            && line.iter().all(|byte| matches!(byte, b' ' | b'\t' | b'\r'))
        {
            continue;
        }
        summary.requests += 1;
        summary.uptime_ms = started.elapsed().as_millis().min(u64::MAX as u128) as u64;
        let request = if line.len() > MAX_REQUEST_LINE_BYTES {
            Err("request line exceeds 1 MiB")
        } else {
            std::str::from_utf8(&line)
                .map_err(|_| "invalid UTF-8")
                .and_then(|input| Parser { input, offset: 0 }.request())
        };
        let mut shutdown = false;
        let response = match request {
            Ok(Request::Invalid(id, error)) => {
                summary.errors += 1;
                CheckResponse::error(error).json(id.as_deref())
            }
            Ok(Request::Check(request)) => {
                let response = backend.check_kproof(&request);
                backend.rollback_after_check();
                match response.outcome {
                    CheckOutcome::Accepted => summary.accepted += 1,
                    CheckOutcome::Rejected => summary.rejected += 1,
                    CheckOutcome::Declined => summary.declined += 1,
                    CheckOutcome::Error => summary.errors += 1,
                }
                response.json(request.id.as_deref())
            }
            Ok(Request::Ping(id)) => {
                let mut output =
                    String::from("{\"ok\":true,\"cmd\":\"ping\",\"version\":\"kproof-daemon-v1\"");
                append_id(&mut output, id.as_deref());
                output.push('}');
                output
            }
            Ok(Request::Stats(id)) => {
                let mut output = format!(
                    "{{\"ok\":true,\"cmd\":\"stats\",\"requests\":{},\"accepted\":{},\"rejected\":{},\"declined\":{},\"errors\":{},\"uptime_ms\":{}",
                    summary.requests, summary.accepted, summary.rejected, summary.declined, summary.errors, summary.uptime_ms,
                );
                append_id(&mut output, id.as_deref());
                output.push('}');
                output
            }
            Ok(Request::Shutdown(id)) => {
                shutdown = true;
                let mut output = String::from("{\"ok\":true,\"cmd\":\"shutdown\"");
                append_id(&mut output, id.as_deref());
                output.push('}');
                output
            }
            Err(error) => {
                summary.errors += 1;
                CheckResponse::error(error).json(None)
            }
        };
        writer.write_all(response.as_bytes())?;
        writer.write_all(b"\n")?;
        writer.flush()?;
        if shutdown {
            break;
        }
    }
    summary.uptime_ms = started.elapsed().as_millis().min(u64::MAX as u128) as u64;
    Ok(summary)
}
