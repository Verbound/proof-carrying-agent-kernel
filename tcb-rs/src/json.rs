//! Zero-dependency JSON parser and Python-compatible canonical serializer.
//!
//! Canonical form matches Python's
//! `json.dumps(obj, sort_keys=True, separators=(",", ":"))` (default
//! `ensure_ascii=True`) byte-for-byte for the value kinds the Verbound kernel
//! digests: sorted object keys, no whitespace, `\\uXXXX` escapes for all
//! non-ASCII (surrogate pairs for astral code points), and CPython's float
//! `repr` formatting.
//!
//! Strings are stored as UTF-16 code units so that lone surrogates (which
//! Python's `json` accepts and re-emits) round-trip exactly.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;

/// Arbitrary-precision decimal: value = (-1)^neg * int(digits) * 10^exp.
/// `digits` holds significant digits only (no leading/trailing zeros), or is
/// empty for zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decimal {
    pub neg: bool,
    pub digits: String,
    pub exp: i64,
}

#[derive(Clone, Debug)]
pub enum JsonValue {
    Null,
    Bool(bool),
    /// Integer literal, normalized (no leading zeros, `-0` -> `0`). Arbitrary precision.
    Int(String),
    /// Non-integer number literal (contained `.` or exponent), evaluated as IEEE-754 double
    /// exactly as Python's `json.loads` does.
    Float(f64),
    Str(Vec<u16>),
    Array(Vec<JsonValue>),
    Object(BTreeMap<Vec<u16>, JsonValue>),
}

impl PartialEq for JsonValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (JsonValue::Null, JsonValue::Null) => true,
            (JsonValue::Bool(a), JsonValue::Bool(b)) => a == b,
            (JsonValue::Int(a), JsonValue::Int(b)) => a == b,
            (JsonValue::Float(a), JsonValue::Float(b)) => a.to_bits() == b.to_bits(),
            (JsonValue::Str(a), JsonValue::Str(b)) => a == b,
            (JsonValue::Array(a), JsonValue::Array(b)) => a == b,
            (JsonValue::Object(a), JsonValue::Object(b)) => a == b,
            _ => false,
        }
    }
}

// ---------------------------------------------------------------------------
// UTF-16 helpers
// ---------------------------------------------------------------------------

pub fn u16_from_str(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

pub fn str_from_u16(v: &[u16]) -> String {
    String::from_utf16_lossy(v)
}

/// Returns true if `v` contains an unpaired UTF-16 surrogate code unit.
pub fn has_unpaired_surrogate(v: &[u16]) -> bool {
    std::char::decode_utf16(v.iter().copied()).any(|r| r.is_err())
}

/// Lossless UTF-16LE byte encoding of JSON string code units for exact
/// byte-slice identity comparisons (preserves unpaired surrogates).
pub fn u16_to_le_bytes(v: &[u16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(v.len() * 2);
    for &u in v {
        out.extend_from_slice(&u.to_le_bytes());
    }
    out
}

/// Lossy display string decoded from UTF-16LE bytes (for error text only).
pub fn display_from_u16_le_bytes(b: &[u8]) -> String {
    let units: Vec<u16> = b
        .chunks_exact(2)
        .map(|c| u16::from_le_bytes([c[0], c[1]]))
        .collect();
    String::from_utf16_lossy(&units)
}

/// Compare two UTF-16 strings by Unicode code point sequence, matching
/// Python's string ordering (used by `sort_keys=True`).
pub fn cmp_code_points(a: &[u16], b: &[u16]) -> Ordering {
    let mut ia = a.iter().copied().peekable();
    let mut ib = b.iter().copied().peekable();
    loop {
        let na = next_code_point(&mut ia);
        let nb = next_code_point(&mut ib);
        match (na, nb) {
            (None, None) => return Ordering::Equal,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (Some(x), Some(y)) => {
                if x != y {
                    return x.cmp(&y);
                }
            }
        }
    }
}

fn next_code_point<I: Iterator<Item = u16>>(it: &mut std::iter::Peekable<I>) -> Option<u32> {
    let u = it.next()?;
    if (0xD800..0xDC00).contains(&u) {
        if let Some(&lo) = it.peek() {
            if (0xDC00..0xE000).contains(&lo) {
                it.next();
                return Some(0x10000 + (((u as u32) - 0xD800) << 10) + ((lo as u32) - 0xDC00));
            }
        }
    }
    Some(u as u32)
}

// ---------------------------------------------------------------------------
// Decimal helpers
// ---------------------------------------------------------------------------

fn parse_decimal_literal(lit: &str) -> Decimal {
    let mut s = lit;
    let mut neg = false;
    if let Some(r) = s.strip_prefix('-') {
        neg = true;
        s = r;
    } else if let Some(r) = s.strip_prefix('+') {
        s = r;
    }
    let (mant, exp_part) = match s.find(['e', 'E']) {
        Some(i) => (&s[..i], Some(&s[i + 1..])),
        None => (s, None),
    };
    let mut exp: i64 = exp_part.map(|e| e.parse::<i64>().unwrap_or(0)).unwrap_or(0);
    let mut digits = String::new();
    if let Some(dot) = mant.find('.') {
        digits.push_str(&mant[..dot]);
        let frac = &mant[dot + 1..];
        digits.push_str(frac);
        exp -= frac.len() as i64;
    } else {
        digits.push_str(mant);
    }
    let trimmed = digits.trim_start_matches('0').to_string();
    let mut d = trimmed;
    while d.ends_with('0') {
        d.pop();
        exp += 1;
    }
    if d.is_empty() {
        return Decimal { neg: false, digits: String::new(), exp: 0 };
    }
    Decimal { neg, digits: d, exp }
}

impl Decimal {
    pub fn is_zero(&self) -> bool {
        self.digits.is_empty()
    }

    fn abs_cmp(&self, other: &Decimal) -> Ordering {
        if self.is_zero() || other.is_zero() {
            return match (self.is_zero(), other.is_zero()) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Less,
                _ => Ordering::Greater,
            };
        }
        let mag_a = self.digits.len() as i64 + self.exp;
        let mag_b = other.digits.len() as i64 + other.exp;
        if mag_a != mag_b {
            return mag_a.cmp(&mag_b);
        }
        let n = self.digits.len().max(other.digits.len());
        let a = self.digits.as_bytes();
        let b = other.digits.as_bytes();
        for i in 0..n {
            let da = if i < a.len() { a[i] } else { b'0' };
            let db = if i < b.len() { b[i] } else { b'0' };
            if da != db {
                return da.cmp(&db);
            }
        }
        Ordering::Equal
    }

    pub fn cmp_value(&self, other: &Decimal) -> Ordering {
        if self.is_zero() && other.is_zero() {
            return Ordering::Equal;
        }
        if self.neg != other.neg {
            return if self.neg { Ordering::Less } else { Ordering::Greater };
        }
        let c = self.abs_cmp(other);
        if self.neg { c.reverse() } else { c }
    }

    /// Exact decimal expansion (like Python `format(d, "f")`), or None if it
    /// would exceed `max_len` characters.
    pub fn to_plain(&self, max_len: usize) -> Option<String> {
        if self.is_zero() {
            return Some("0".to_string());
        }
        let mut out = String::new();
        if self.neg {
            out.push('-');
        }
        if self.exp >= 0 {
            let zeros = self.exp as usize;
            if out.len() + self.digits.len() + zeros > max_len {
                return None;
            }
            out.push_str(&self.digits);
            out.extend(std::iter::repeat('0').take(zeros));
        } else {
            let point = self.digits.len() as i64 + self.exp; // digits before point
            if point > 0 {
                let p = point as usize;
                out.push_str(&self.digits[..p]);
                out.push('.');
                out.push_str(&self.digits[p..]);
            } else {
                let zeros = (-point) as usize;
                if out.len() + 2 + zeros + self.digits.len() > max_len {
                    return None;
                }
                out.push_str("0.");
                out.extend(std::iter::repeat('0').take(zeros));
                out.push_str(&self.digits);
            }
        }
        Some(out)
    }

    pub fn zero() -> Decimal {
        Decimal { neg: false, digits: String::new(), exp: 0 }
    }

    /// Exact addition of two non-negative finite decimals.
    /// Returns None if either operand is negative or exponent alignment exceeds bounds.
    pub fn checked_add_nonneg(&self, other: &Decimal) -> Option<Decimal> {
        if (self.neg && !self.is_zero()) || (other.neg && !other.is_zero()) {
            return None;
        }
        if self.is_zero() {
            return Some(other.clone());
        }
        if other.is_zero() {
            return Some(self.clone());
        }
        let min_exp = self.exp.min(other.exp);
        let shift_a = self.exp.checked_sub(min_exp)?;
        let shift_b = other.exp.checked_sub(min_exp)?;
        if shift_a > 10_000 || shift_b > 10_000 {
            return None;
        }
        let len_a = self.digits.len() + shift_a as usize;
        let len_b = other.digits.len() + shift_b as usize;
        let max_len = len_a.max(len_b);
        let ab = self.digits.as_bytes();
        let bb = other.digits.as_bytes();
        let mut rev = Vec::with_capacity(max_len + 1);
        let mut carry: u8 = 0;
        for pos in 0..max_len {
            let da = if pos < shift_a as usize {
                0
            } else {
                let idx_from_right = pos - shift_a as usize;
                if idx_from_right < ab.len() { ab[ab.len() - 1 - idx_from_right] - b'0' } else { 0 }
            };
            let db = if pos < shift_b as usize {
                0
            } else {
                let idx_from_right = pos - shift_b as usize;
                if idx_from_right < bb.len() { bb[bb.len() - 1 - idx_from_right] - b'0' } else { 0 }
            };
            let s = da + db + carry;
            rev.push(b'0' + (s % 10));
            carry = s / 10;
        }
        if carry > 0 {
            rev.push(b'0' + carry);
        }
        rev.reverse();
        let mut exp = min_exp;
        let mut end = rev.len();
        while end > 0 && rev[end - 1] == b'0' {
            end -= 1;
            exp = exp.checked_add(1)?;
        }
        let mut start = 0;
        while start < end && rev[start] == b'0' {
            start += 1;
        }
        if start == end {
            return Some(Decimal::zero());
        }
        let digits = String::from_utf8(rev[start..end].to_vec()).ok()?;
        Some(Decimal { neg: false, digits, exp })
    }
}

/// Numeric value used for comparisons (capability max_amount, policy amounts).
#[derive(Clone, Debug)]
pub enum Num {
    Finite(Decimal),
    PosInf,
    NegInf,
}

impl Num {
    /// Parse a decimal string as Python `Decimal(str)` would for the forms the
    /// kernel emits (`format(d, "f")`), plus `Infinity`/`-Infinity`.
    pub fn parse(s: &str) -> Option<Num> {
        let t = s.trim();
        let low = t.to_ascii_lowercase();
        match low.as_str() {
            "infinity" | "+infinity" | "inf" | "+inf" => return Some(Num::PosInf),
            "-infinity" | "-inf" => return Some(Num::NegInf),
            _ => {}
        }
        let body = t.strip_prefix(['+', '-']).unwrap_or(t);
        if body.is_empty() {
            return None;
        }
        let (mant, exp) = match body.find(['e', 'E']) {
            Some(i) => (&body[..i], &body[i + 1..]),
            None => (body, ""),
        };
        if !exp.is_empty() {
            let e = exp.strip_prefix(['+', '-']).unwrap_or(exp);
            if e.is_empty() || !e.bytes().all(|c| c.is_ascii_digit()) || e.len() > 9 {
                return None;
            }
        } else if body.find(['e', 'E']).is_some() {
            return None;
        }
        let mut seen_dot = false;
        let mut seen_digit = false;
        for c in mant.chars() {
            if c == '.' {
                if seen_dot {
                    return None;
                }
                seen_dot = true;
            } else if c.is_ascii_digit() {
                seen_digit = true;
            } else {
                return None;
            }
        }
        if !seen_digit {
            return None;
        }
        Some(Num::Finite(parse_decimal_literal(t)))
    }

    pub fn cmp_value(&self, other: &Num) -> Ordering {
        match (self, other) {
            (Num::PosInf, Num::PosInf) | (Num::NegInf, Num::NegInf) => Ordering::Equal,
            (Num::PosInf, _) | (_, Num::NegInf) => Ordering::Greater,
            (Num::NegInf, _) | (_, Num::PosInf) => Ordering::Less,
            (Num::Finite(a), Num::Finite(b)) => a.cmp_value(b),
        }
    }

    pub fn is_negative(&self) -> bool {
        match self {
            Num::NegInf => true,
            Num::PosInf => false,
            Num::Finite(d) => d.neg && !d.is_zero(),
        }
    }
}

// ---------------------------------------------------------------------------
// Float formatting (CPython repr)
// ---------------------------------------------------------------------------

/// Format a finite double exactly as Python's `repr(float)` / `json.dumps`.
pub fn python_float_repr(x: f64) -> String {
    if x.is_nan() {
        return "NaN".to_string();
    }
    if x.is_infinite() {
        return if x > 0.0 { "Infinity".to_string() } else { "-Infinity".to_string() };
    }
    let neg = x.is_sign_negative();
    let sci = format!("{:e}", x.abs());
    let (mant, exp_s) = sci.split_once('e').expect("LowerExp always contains e");
    let exp: i32 = exp_s.parse().expect("exponent integer");
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    if (-4..16).contains(&exp) {
        if exp >= 0 {
            let e = exp as usize;
            if digits.len() <= e + 1 {
                out.push_str(&digits);
                out.extend(std::iter::repeat('0').take(e + 1 - digits.len()));
                out.push_str(".0");
            } else {
                out.push_str(&digits[..e + 1]);
                out.push('.');
                out.push_str(&digits[e + 1..]);
            }
        } else {
            out.push_str("0.");
            out.extend(std::iter::repeat('0').take((-exp - 1) as usize));
            out.push_str(&digits);
        }
    } else {
        out.push_str(&digits[..1]);
        if digits.len() > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        out.push(if exp < 0 { '-' } else { '+' });
        let ae = exp.unsigned_abs();
        if ae < 10 {
            out.push('0');
        }
        out.push_str(&ae.to_string());
    }
    out
}

// ---------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonError {
    pub message: String,
    pub offset: usize,
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at byte {}", self.message, self.offset)
    }
}

pub fn parse(input: &str) -> Result<JsonValue, JsonError> {
    let mut p = Parser { b: input.as_bytes(), i: 0, depth: 0 };
    p.skip_ws();
    let v = p.value()?;
    p.skip_ws();
    if p.i != p.b.len() {
        return Err(p.err("trailing characters after JSON value"));
    }
    Ok(v)
}

const MAX_DEPTH: usize = 256;

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn err(&self, m: &str) -> JsonError {
        JsonError { message: m.to_string(), offset: self.i }
    }

    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }

    fn literal(&mut self, lit: &str, v: JsonValue) -> Result<JsonValue, JsonError> {
        if self.b[self.i..].starts_with(lit.as_bytes()) {
            self.i += lit.len();
            Ok(v)
        } else {
            Err(self.err("invalid literal"))
        }
    }

    fn value(&mut self) -> Result<JsonValue, JsonError> {
        match self.peek() {
            None => Err(self.err("unexpected end of input")),
            Some(b'n') => self.literal("null", JsonValue::Null),
            Some(b't') => self.literal("true", JsonValue::Bool(true)),
            Some(b'f') => self.literal("false", JsonValue::Bool(false)),
            Some(b'N') => self.literal("NaN", JsonValue::Float(f64::NAN)),
            Some(b'I') => self.literal("Infinity", JsonValue::Float(f64::INFINITY)),
            Some(b'"') => Ok(JsonValue::Str(self.string()?)),
            Some(b'[') => self.array(),
            Some(b'{') => self.object(),
            Some(c) if c == b'-' || c.is_ascii_digit() => self.number(),
            Some(_) => Err(self.err("unexpected character")),
        }
    }

    fn array(&mut self) -> Result<JsonValue, JsonError> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(self.err("maximum nesting depth exceeded"));
        }
        self.i += 1;
        let mut out = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.i += 1;
            self.depth -= 1;
            return Ok(JsonValue::Array(out));
        }
        loop {
            self.skip_ws();
            out.push(self.value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Array(out));
                }
                _ => return Err(self.err("expected ',' or ']' in array")),
            }
        }
    }

    fn object(&mut self) -> Result<JsonValue, JsonError> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(self.err("maximum nesting depth exceeded"));
        }
        self.i += 1;
        let mut out: BTreeMap<Vec<u16>, JsonValue> = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.i += 1;
            self.depth -= 1;
            return Ok(JsonValue::Object(out));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(self.err("expected string key in object"));
            }
            let k = self.string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(self.err("expected ':' after object key"));
            }
            self.i += 1;
            self.skip_ws();
            let v = self.value()?;
            out.insert(k, v);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Object(out));
                }
                _ => return Err(self.err("expected ',' or '}' in object")),
            }
        }
    }

    fn hex4(&mut self) -> Result<u16, JsonError> {
        if self.i + 4 > self.b.len() {
            return Err(self.err("truncated \\u escape"));
        }
        let mut v: u16 = 0;
        for _ in 0..4 {
            let c = self.b[self.i];
            let d = match c {
                b'0'..=b'9' => c - b'0',
                b'a'..=b'f' => c - b'a' + 10,
                b'A'..=b'F' => c - b'A' + 10,
                _ => return Err(self.err("invalid \\u escape")),
            };
            v = (v << 4) | d as u16;
            self.i += 1;
        }
        Ok(v)
    }

    fn string(&mut self) -> Result<Vec<u16>, JsonError> {
        self.i += 1; // opening quote
        let mut out: Vec<u16> = Vec::new();
        loop {
            let c = match self.peek() {
                None => return Err(self.err("unterminated string")),
                Some(c) => c,
            };
            match c {
                b'"' => {
                    self.i += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.i += 1;
                    let e = match self.peek() {
                        None => return Err(self.err("unterminated escape")),
                        Some(e) => e,
                    };
                    self.i += 1;
                    match e {
                        b'"' => out.push(b'"' as u16),
                        b'\\' => out.push(b'\\' as u16),
                        b'/' => out.push(b'/' as u16),
                        b'b' => out.push(0x08),
                        b'f' => out.push(0x0c),
                        b'n' => out.push(0x0a),
                        b'r' => out.push(0x0d),
                        b't' => out.push(0x09),
                        b'u' => out.push(self.hex4()?),
                        _ => return Err(self.err("invalid escape")),
                    }
                }
                0x00..=0x1f => return Err(self.err("control character in string")),
                _ => {
                    // Decode one UTF-8 scalar and re-encode as UTF-16.
                    let start = self.i;
                    let len = utf8_len(c).ok_or_else(|| self.err("invalid UTF-8"))?;
                    if start + len > self.b.len() {
                        return Err(self.err("truncated UTF-8"));
                    }
                    let s = std::str::from_utf8(&self.b[start..start + len])
                        .map_err(|_| self.err("invalid UTF-8"))?;
                    for u in s.encode_utf16() {
                        out.push(u);
                    }
                    self.i += len;
                }
            }
        }
    }

    fn number(&mut self) -> Result<JsonValue, JsonError> {
        let start = self.i;
        if self.peek() == Some(b'-') {
            self.i += 1;
        }
        // Optional leading '-' for Python's non-standard -Infinity / -NaN.
        if self.b[self.i..].starts_with(b"Infinity") {
            self.i += 8;
            return Ok(JsonValue::Float(f64::NEG_INFINITY));
        }
        if self.b[self.i..].starts_with(b"NaN") {
            self.i += 3;
            return Ok(JsonValue::Float(f64::NAN));
        }
        match self.peek() {
            Some(b'0') => self.i += 1,
            Some(c) if (b'1'..=b'9').contains(&c) => {
                while matches!(self.peek(), Some(d) if d.is_ascii_digit()) {
                    self.i += 1;
                }
            }
            _ => return Err(self.err("invalid number")),
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.i += 1;
            if !matches!(self.peek(), Some(d) if d.is_ascii_digit()) {
                return Err(self.err("expected digit after decimal point"));
            }
            while matches!(self.peek(), Some(d) if d.is_ascii_digit()) {
                self.i += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.i += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.i += 1;
            }
            if !matches!(self.peek(), Some(d) if d.is_ascii_digit()) {
                return Err(self.err("expected digit in exponent"));
            }
            while matches!(self.peek(), Some(d) if d.is_ascii_digit()) {
                self.i += 1;
            }
        }
        let lit = std::str::from_utf8(&self.b[start..self.i]).unwrap();
        if is_float {
            let f: f64 = lit.parse().map_err(|_| self.err("invalid float"))?;
            Ok(JsonValue::Float(f))
        } else {
            let neg = lit.starts_with('-');
            let digits = lit.trim_start_matches('-').trim_start_matches('0');
            if digits.is_empty() {
                Ok(JsonValue::Int("0".to_string()))
            } else if neg {
                Ok(JsonValue::Int(format!("-{}", digits)))
            } else {
                Ok(JsonValue::Int(digits.to_string()))
            }
        }
    }
}

fn utf8_len(c: u8) -> Option<usize> {
    match c {
        0x00..=0x7f => Some(1),
        0xc2..=0xdf => Some(2),
        0xe0..=0xef => Some(3),
        0xf0..=0xf4 => Some(4),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Serializer
// ---------------------------------------------------------------------------

impl JsonValue {
    /// Compact serialization with sorted keys, matching Python
    /// `json.dumps(v, sort_keys=True, separators=(",", ":"))`.
    pub fn canonical(&self) -> String {
        let mut s = String::new();
        self.write_canonical(&mut s);
        s
    }

    fn write_canonical(&self, out: &mut String) {
        match self {
            JsonValue::Null => out.push_str("null"),
            JsonValue::Bool(true) => out.push_str("true"),
            JsonValue::Bool(false) => out.push_str("false"),
            JsonValue::Int(n) => out.push_str(n),
            JsonValue::Float(f) => out.push_str(&python_float_repr(*f)),
            JsonValue::Str(s) => write_json_string(s, out),
            JsonValue::Array(a) => {
                out.push('[');
                for (i, v) in a.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    v.write_canonical(out);
                }
                out.push(']');
            }
            JsonValue::Object(o) => {
                let mut keys: Vec<&Vec<u16>> = o.keys().collect();
                keys.sort_by(|a, b| cmp_code_points(a, b));
                out.push('{');
                for (i, k) in keys.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_string(k, out);
                    out.push(':');
                    o[*k].write_canonical(out);
                }
                out.push('}');
            }
        }
    }

    pub fn as_object(&self) -> Option<&BTreeMap<Vec<u16>, JsonValue>> {
        match self {
            JsonValue::Object(o) => Some(o),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&Vec<JsonValue>> {
        match self {
            JsonValue::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_u16(&self) -> Option<&[u16]> {
        match self {
            JsonValue::Str(s) => Some(s.as_slice()),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<String> {
        match self {
            JsonValue::Str(s) => Some(str_from_u16(s)),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        self.as_object().and_then(|o| o.get(&u16_from_str(key)))
    }

    pub fn is_null(&self) -> bool {
        matches!(self, JsonValue::Null)
    }
}

fn write_json_string(s: &[u16], out: &mut String) {
    out.push('"');
    for &u in s {
        match u {
            0x22 => out.push_str("\\\""),
            0x5c => out.push_str("\\\\"),
            0x08 => out.push_str("\\b"),
            0x0c => out.push_str("\\f"),
            0x0a => out.push_str("\\n"),
            0x0d => out.push_str("\\r"),
            0x09 => out.push_str("\\t"),
            0x20..=0x7e => out.push(u as u8 as char),
            _ => out.push_str(&format!("\\u{:04x}", u)),
        }
    }
    out.push('"');
}

/// Build a JSON string value from a Rust &str.
pub fn jstr(s: &str) -> JsonValue {
    JsonValue::Str(u16_from_str(s))
}

/// Escape a Rust string as a JSON string literal (for CLI output).
pub fn json_quote(s: &str) -> String {
    let mut out = String::new();
    write_json_string(&u16_from_str(s), &mut out);
    out
}
