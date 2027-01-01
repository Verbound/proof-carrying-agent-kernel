#!/usr/bin/env bash
# scripts/reproduce.sh - rerun the Verbound kernel checks from a checkout of this repo.
#
# Supported platform: Linux x86_64 with glibc.
# Prerequisites on PATH: bash, curl, sha256sum, unzip, tar, git, python3 (>=3.9) with
#                        the venv module, a C linker (cc), and rustup.
# Network access needed: github.com (Verus and elan releases), static.rust-lang.org
#                        (Rust 1.100.1), crates.io (locked Rust crates),
#                        releases.lean-lang.org / github.com (Lean 4.37.1),
#                        pypi.org (cryptography==43.0.0 wheel).
# Disk space needed:     approximately 5 GB across .reproduce/, RUSTUP_HOME, CARGO_HOME,
#                        tcb-rs/target/, and spec-lean/.lake/.
#
# What this script installs, and where (no sudo; no curl|sh; no vendored binaries; no telemetry):
#   .reproduce/verus/          Verus 0.2026.12.20.7c69201, downloaded from the upstream
#                              GitHub release and checked against a pinned sha256.
#   .reproduce/elan/           elan 4.5.0 + Lean 4.37.1 (only if elan is not already on PATH),
#                              elan release tarball checked against a pinned sha256.
#   .reproduce/venv/           Python venv with cryptography==43.0.0 pinned.
#   .reproduce/logs/           Per-step command logs.
#   RUSTUP_HOME                If rustup is present and 1.100.1 is not installed, runs
#                              "rustup toolchain install 1.100.1 --profile minimal"
#                              (does not change your default toolchain). rustup itself is
#                              NOT installed by this script.
#   CARGO_HOME, tcb-rs/target/, spec-lean/.lake/
#                              Locked Rust crate downloads and build artifacts; Lean build
#                              artifacts.
#
# Usage: scripts/reproduce.sh [--verus-only] [--offline-tools DIR] [--keep-going]
#   --verus-only         Run only the Verus source check and text scan.
#   --offline-tools DIR  Use DIR/verus-0.2026.12.20.7c69201-x86-linux.zip (and/or the
#                        elan tarball) if present (still sha256-checked) instead of downloading.
#   --keep-going         Continue remaining steps after a mismatch or failure.
set -uo pipefail

VERUS_VERSION="0.2026.12.20.7c69201"
VERUS_ASSET="verus-0.2026.12.20.7c69201-x86-linux.zip"
VERUS_URL="https://github.com/verus-lang/verus/releases/download/release/0.2026.12.20.7c69201/${VERUS_ASSET}"
VERUS_SHA256="eadaef1792343e7bb8c220d63411d228d898085f5a66bca79e15754cf443b365"
RUST_TOOLCHAIN="1.100.1"
LEAN_TOOLCHAIN="leanprover/lean4:v4.37.1"
ELAN_VERSION="4.5.0"
ELAN_ASSET="elan-x86_64-unknown-linux-gnu.tar.gz"
ELAN_URL="https://github.com/leanprover/elan/releases/download/v${ELAN_VERSION}/${ELAN_ASSET}"
ELAN_SHA256="797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4"
RUSTUP_INIT_URL="https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init"
RUSTUP_INIT_SHA256="dd881cd289f588cae10e098b675fe77e2dc66cba7246a2ef2381f33a0f363c13"
PY_CRYPTOGRAPHY_VER="43.0.0"
PY_CRYPTOGRAPHY="cryptography==${PY_CRYPTOGRAPHY_VER}"

EXPECT_VERUS="verification results:: 200 verified, 0 errors"
EXPECT_UNIT=41
EXPECT_PY=128

VERUS_ONLY=0; KEEP_GOING=0; OFFLINE_DIR=""
while [ $# -gt 0 ]; do
  case "$1" in
    --verus-only) VERUS_ONLY=1 ;;
    --keep-going) KEEP_GOING=1 ;;
    --offline-tools) shift; OFFLINE_DIR="${1:-}" ;;
    -h|--help) sed -n '2,35p' "$0"; exit 0 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
  shift
done

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK="$ROOT/.reproduce"
LOGS="$WORK/logs"
mkdir -p "$WORK" "$LOGS"
cd "$ROOT" || exit 1

declare -a NAMES=() RESULTS=() DETAILS=()
FAILED=0
record() { NAMES+=("$1"); RESULTS+=("$2"); DETAILS+=("$3"); [ "$2" = PASS ] || FAILED=1; }
die() { echo "reproduce.sh: $*" >&2; record "setup" FAIL "$*"; summary; exit 1; }

summary() {
  echo
  echo "===== reproduce.sh summary ====="
  local i
  for i in "${!NAMES[@]}"; do
    printf '%-28s %-5s %s\n' "${NAMES[$i]}" "${RESULTS[$i]}" "${DETAILS[$i]}"
  done
  if [ "$FAILED" -eq 0 ]; then
    echo "RESULT: all recorded steps matched the expected output"
  else
    echo "RESULT: MISMATCH OR FAILURE (see $LOGS)"
  fi
}

step_end() {
  record "$1" "$2" "$3"
  if [ "$2" != PASS ] && [ "$KEEP_GOING" -eq 0 ]; then summary; exit 1; fi
}

# ---------- 0. platform and prerequisites ----------
os="$(uname -s)"; arch="$(uname -m)"
if [ "$os" != Linux ] || [ "$arch" != x86_64 ]; then
  die "unsupported platform $os/$arch; this script supports Linux x86_64 only"
fi
for c in curl sha256sum unzip tar git python3 cc; do
  command -v "$c" >/dev/null 2>&1 || die "missing required command: $c"
done
# shellcheck source=/dev/null
pretty_os="$(. /etc/os-release 2>/dev/null && printf '%s' "${PRETTY_NAME:-unknown}")"
glibc_ver="$(ldd --version 2>/dev/null | head -1)"
record "platform" PASS "$os $arch; $pretty_os; $glibc_ver"

# ---------- 1. rustup + Rust 1.100.1 ----------
if ! command -v rustup >/dev/null 2>&1; then
  die "rustup not found. Download $RUSTUP_INIT_URL, verify sha256 $RUSTUP_INIT_SHA256, then run: chmod +x rustup-init && ./rustup-init -y --no-modify-path --default-toolchain none --profile minimal"
fi
if ! rustup toolchain list 2>/dev/null | grep -q "^${RUST_TOOLCHAIN}"; then
  rustup toolchain install "$RUST_TOOLCHAIN" --profile minimal >"$LOGS/rustup.log" 2>&1 \
    || die "rustup toolchain install $RUST_TOOLCHAIN failed (see $LOGS/rustup.log)"
fi
record "rust-toolchain" PASS "$(rustup run "$RUST_TOOLCHAIN" rustc --version 2>/dev/null)"

# ---------- 2. Verus download + checksum ----------
ZIP="$WORK/$VERUS_ASSET"
if [ ! -f "$ZIP" ] && [ -n "$OFFLINE_DIR" ] && [ -f "$OFFLINE_DIR/$VERUS_ASSET" ]; then
  cp "$OFFLINE_DIR/$VERUS_ASSET" "$ZIP"
fi
if [ ! -f "$ZIP" ]; then
  curl -sSfL --retry 3 -o "$ZIP.part" "$VERUS_URL" || die "download failed: $VERUS_URL"
  mv "$ZIP.part" "$ZIP"
fi
got="$(sha256sum "$ZIP" | cut -d' ' -f1)"
if [ "$got" != "$VERUS_SHA256" ]; then
  rm -f "$ZIP"
  die "Verus zip sha256 mismatch: got $got, expected $VERUS_SHA256"
fi
record "verus-checksum" PASS "$VERUS_ASSET sha256 $got"
rm -rf "$WORK/verus"; mkdir -p "$WORK/verus"
unzip -q "$ZIP" -d "$WORK/verus" || die "unzip failed"
VERUS="$WORK/verus/verus-x86-linux/verus"
chmod +x "$VERUS" "$WORK/verus/verus-x86-linux/rust_verify" "$WORK/verus/verus-x86-linux/z3" 2>/dev/null || true
vver="$("$VERUS" --version 2>&1)" || die "verus --version failed: $vver"
echo "$vver" | grep -q "Version: ${VERUS_VERSION}$" || die "unexpected Verus version: $vver"
echo "$vver" | grep -q "Toolchain: ${RUST_TOOLCHAIN}-x86_64-unknown-linux-gnu" || die "unexpected Verus toolchain: $vver"
record "verus-version" PASS "$(printf '%s' "$vver" | tr '\n' ' ' | tr -s ' ')"

# ---------- 3. Verus source check ----------
"$VERUS" --crate-type=lib tcb-rs/src/decision_core.rs >"$LOGS/verus.log" 2>&1
vrc=$?
vline="$(grep -E '^verification results::' "$LOGS/verus.log" | tail -1)"
if [ $vrc -eq 0 ] && [ "$vline" = "$EXPECT_VERUS" ]; then
  step_end "verus-source-check" PASS "$vline"
else
  step_end "verus-source-check" FAIL "exit $vrc; got '${vline:-no results line}' (see $LOGS/verus.log)"
fi

# Text scan (not proof): forbidden proof-escape tokens in decision_core.rs outside // comments
scan="$(grep -n -E '\b(admit|assume|external_body|assume_specification)\b' tcb-rs/src/decision_core.rs | grep -v -E '^[0-9]+:[[:space:]]*//' || true)"
if [ -z "$scan" ]; then
  record "text-scan (not proof)" PASS "no admit/assume/external_body/assume_specification tokens outside // comments in decision_core.rs"
else
  record "text-scan (not proof)" FAIL "tokens found: $(printf '%s' "$scan" | head -3 | tr '\n' ' ')"
fi

if [ "$VERUS_ONLY" -eq 1 ]; then summary; exit $FAILED; fi

# ---------- 4. Rust build and tests (pinned toolchain, locked deps) ----------
( cd tcb-rs && rustup run "$RUST_TOOLCHAIN" cargo build --release --locked ) >"$LOGS/cargo-build.log" 2>&1
brc=$?
if [ $brc -eq 0 ]; then
  record "cargo-build" PASS "release, --locked"
else
  step_end "cargo-build" FAIL "exit $brc (see $LOGS/cargo-build.log)"
fi

( cd tcb-rs && rustup run "$RUST_TOOLCHAIN" cargo test --locked ) >"$LOGS/cargo-test.log" 2>&1
trc=$?
unit="$(grep -E '^test result:' "$LOGS/cargo-test.log" | head -1)"
n_ok="$(grep -c -E '^test result: ok\.' "$LOGS/cargo-test.log")"
n_res="$(grep -c -E '^test result:' "$LOGS/cargo-test.log")"
n_ign="$(grep -E '^test result:' "$LOGS/cargo-test.log" | grep -cv '0 ignored' || true)"
parity_ok=1
for v in "tests/parity_vectors.json:41" "tests/cert_parity_vectors.json:17" "tests/stock_parity_vectors.json:28"; do
  f="tcb-rs/${v%%:*}"; want="${v##*:}"
  n="$(python3 -c "import json,sys; d=json.load(open(sys.argv[1])); print(len(d['vectors']) if isinstance(d, dict) else len(d))" "$f" 2>/dev/null)"
  [ "$n" = "$want" ] || parity_ok=0
done
if [ $trc -eq 0 ] && echo "$unit" | grep -q "ok\. ${EXPECT_UNIT} passed; 0 failed; 0 ignored" && [ "$n_ok" = "$n_res" ] && [ "$n_ign" -eq 0 ] && [ "$parity_ok" = 1 ]; then
  step_end "cargo-test" PASS "${EXPECT_UNIT} unit tests passed; 3/3 parity suites passed; 0 ignored (vector files: 41 v0.2, 17 Ed25519, 28 stock-ledger)"
else
  step_end "cargo-test" FAIL "exit $trc; first result '$unit'; ok suites $n_ok/$n_res; ignored suites $n_ign; vector counts ok=$parity_ok"
fi

# ---------- 5. Lean ----------
if ! command -v elan >/dev/null 2>&1; then
  ETGZ="$WORK/$ELAN_ASSET"
  if [ ! -f "$ETGZ" ] && [ -n "$OFFLINE_DIR" ] && [ -f "$OFFLINE_DIR/$ELAN_ASSET" ]; then
    cp "$OFFLINE_DIR/$ELAN_ASSET" "$ETGZ"
  fi
  if [ ! -f "$ETGZ" ]; then
    curl -sSfL --retry 3 -o "$ETGZ.part" "$ELAN_URL" || die "download failed: $ELAN_URL"
    mv "$ETGZ.part" "$ETGZ"
  fi
  egot="$(sha256sum "$ETGZ" | cut -d' ' -f1)"
  if [ "$egot" != "$ELAN_SHA256" ]; then
    rm -f "$ETGZ"
    die "elan tarball sha256 mismatch: got $egot, expected $ELAN_SHA256"
  fi
  record "elan-checksum" PASS "$ELAN_ASSET sha256 $egot"
  mkdir -p "$WORK/elan-dist" "$WORK/elan"
  tar --no-same-owner -xzf "$ETGZ" -C "$WORK/elan-dist" || die "elan extract failed"
  ELAN_HOME="$WORK/elan" "$WORK/elan-dist/elan-init" -y --no-modify-path --default-toolchain none >"$LOGS/elan.log" 2>&1 || die "elan install failed"
  export ELAN_HOME="$WORK/elan"
  export PATH="$WORK/elan/bin:$PATH"
fi
lt="$(tr -d '[:space:]' < spec-lean/lean-toolchain)"
if [ "$lt" != "$LEAN_TOOLCHAIN" ]; then
  step_end "lean-toolchain" FAIL "spec-lean/lean-toolchain is '$lt'"
fi
( cd spec-lean && lake build ) >"$LOGS/lake.log" 2>&1
lrc=$?
lver="$( cd spec-lean && lean --version 2>/dev/null )"
if [ $lrc -eq 0 ] && grep -q 'Build completed successfully' "$LOGS/lake.log" && echo "$lver" | grep -q 'version 4.37.1'; then
  step_end "lean-build" PASS "$lver"
else
  step_end "lean-build" FAIL "exit $lrc; $lver (see $LOGS/lake.log)"
fi

# ---------- 6. Python (venv with cryptography pinned) ----------
if [ ! -x "$WORK/venv/bin/python" ]; then
  python3 -m venv "$WORK/venv" >"$LOGS/venv.log" 2>&1 || die "python3 -m venv failed (install python3-venv)"
  "$WORK/venv/bin/pip" install --no-input -q "$PY_CRYPTOGRAPHY" >>"$LOGS/venv.log" 2>&1 || die "pip install $PY_CRYPTOGRAPHY failed (see $LOGS/venv.log)"
fi
PY="$WORK/venv/bin/python"
cver="$("$PY" -c 'import cryptography; print(cryptography.__version__)' 2>/dev/null)"
if [ "$cver" != "$PY_CRYPTOGRAPHY_VER" ]; then
  die "venv cryptography version is '$cver', expected '$PY_CRYPTOGRAPHY_VER'"
fi
record "python-env" PASS "$("$PY" --version 2>&1); venv cryptography $cver"
"$PY" -W error::ResourceWarning -m unittest discover -s verbound_kernel -p 'test_*.py' >"$LOGS/python.log" 2>&1
prc=$?
ran="$(grep -E '^Ran [0-9]+ tests?' "$LOGS/python.log" | tail -1)"
if [ $prc -eq 0 ] && echo "$ran" | grep -q "^Ran ${EXPECT_PY} tests" && grep -q "^OK$" "$LOGS/python.log" && ! grep -qi "skipped" "$LOGS/python.log"; then
  step_end "python-tests" PASS "$ran; OK; 0 skipped"
else
  step_end "python-tests" FAIL "exit $prc; $ran (see $LOGS/python.log)"
fi

# ---------- 7. examples (exit status only; outputs include timings and are not compared) ----------
ex_fail=""
for ex in "examples/mcp_attack_traces.py" "examples/bench_overhead.py"; do
  "$PY" -W error::ResourceWarning "$ex" >"$LOGS/example-$(printf '%s' "$ex" | tr ' /' '__').log" 2>&1 || ex_fail="$ex_fail $ex"
done
"$PY" -W error::ResourceWarning -m verbound_kernel.benchmark >"$LOGS/example-benchmark.log" 2>&1 || ex_fail="$ex_fail -m verbound_kernel.benchmark"
if [ -z "$ex_fail" ]; then
  record "examples" PASS "3 scripts exited 0 (output not compared)"
else
  step_end "examples" FAIL "nonzero exit:$ex_fail"
fi

summary
exit $FAILED
