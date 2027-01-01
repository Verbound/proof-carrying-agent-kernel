//! Verbound `verbound-tcb`: Rust Layer 1 verifier prototype (`std`-only v0.2 core + `ed25519-dalek` certificates; in v0.7 the crate uses `vstd` for the `decision_core.rs` module, in addition to `ed25519-dalek`).
//!
//! Modules:
//! * [\`crypto\`]: SHA-256, HMAC-SHA256, `ct_eq` (`ct_eq` has no data-dependent early return on equal-length inputs — a source-level property, not Verus-proved; a length mismatch returns early; not proved constant-time; compiled timing is not measured; corrected in v0.14.0 from "constant-time comparison").
//! * [\`json\`]: JSON parser and Python-compatible canonical serializer.
//! * [\`verifier\`]: capability chains, action proofs, causal ledger, policy lineage.

pub mod crypto;
pub mod decision_core;
pub mod json;
pub mod verifier;

#[cfg(test)]
mod tests {
    use crate::crypto::*;
    use crate::json::{parse, python_float_repr, u16_from_str, JsonKey, JsonValue};
    use crate::verifier::*;
    use std::collections::BTreeSet;

    fn p(s: &str) -> JsonValue {
        parse(s).expect("fixture parses")
    }

    fn arr(v: &JsonValue) -> Vec<JsonValue> {
        v.as_array().unwrap().clone()
    }

    fn key(byte: u8) -> Vec<u8> {
        vec![byte; 32]
    }

    // ---------------- crypto ----------------

    #[test]
    fn sha256_fips_vectors() {
        assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        assert_eq!(
            sha256_hex(b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );
        let million_a = vec![b'a'; 1_000_000];
        assert_eq!(sha256_hex(&million_a), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
    }

    #[test]
    fn sha256_incremental_matches_oneshot() {
        let data: Vec<u8> = (0..1000u32).map(|i| (i * 7 % 251) as u8).collect();
        for chunk in [1usize, 3, 63, 64, 65, 127, 200] {
            let mut s = Sha256::new();
            for c in data.chunks(chunk) {
                s.update(c);
            }
            assert_eq!(s.finalize(), sha256(&data), "chunk {}", chunk);
        }
    }

    #[test]
    fn hmac_rfc4231_vectors() {
        // RFC 4231 test cases 1, 2, 3, 4, 6, 7.
        assert_eq!(
            hmac_sha256_hex(&[0x0b; 20], b"Hi There"),
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
        );
        assert_eq!(
            hmac_sha256_hex(b"Jefe", b"what do ya want for nothing?"),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
        );
        assert_eq!(
            hmac_sha256_hex(&[0xaa; 20], &[0xdd; 50]),
            "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
        );
        let k4: Vec<u8> = (1..=25u8).collect();
        assert_eq!(
            hmac_sha256_hex(&k4, &[0xcd; 50]),
            "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
        );
        let k6 = [0xaa; 131];
        assert_eq!(
            hmac_sha256_hex(&k6, b"Test Using Larger Than Block-Size Key - Hash Key First"),
            "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
        );
        assert_eq!(
            hmac_sha256_hex(&k6, b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm."),
            "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"
        );
    }

    #[test]
    fn ct_eq_basic() {
        assert!(ct_eq(b"abc", b"abc"));
        assert!(!ct_eq(b"abc", b"abd"));
        assert!(!ct_eq(b"abc", b"ab"));
        assert!(ct_eq(b"", b""));
    }

    #[test]
    fn hex_roundtrip() {
        assert_eq!(hex_encode(&[0, 1, 255, 16]), "0001ff10");
        assert_eq!(hex_decode("0001FF10"), Some(vec![0, 1, 255, 16]));
        assert_eq!(hex_decode("abc"), None);
        assert_eq!(hex_decode("zz"), None);
    }

    #[test]
    fn bytes_eq_no_early_exit_basic() {
        use crate::decision_core::bytes_eq_no_early_exit as eq;
        let v = |b: &[u8]| b.to_vec();
        assert!(eq(&v(b"abc"), &v(b"abc")));
        assert!(eq(&v(&[0, 128, 255]), &v(&[0, 128, 255])));
        assert!(!eq(&v(b"xbc"), &v(b"abc")));
        assert!(!eq(&v(b"abx"), &v(b"abc")));
        assert!(!eq(&v(b"xbx"), &v(b"abc")));
        assert!(!eq(&v(b"ab"), &v(b"abc")));
        assert!(!eq(&v(b"abc"), &v(b"ab")));
        assert!(eq(&v(b""), &v(b"")));
        assert!(!eq(&v(b""), &v(b"a")));
        assert!(!eq(&v(b"a"), &v(b"")));
    }

    // ---------------- json ----------------

    #[test]
    fn canonical_json_sorts_keys_and_escapes_like_python() {
        let v = p(r#"{"b":1,"a":"é\u2028/\u0001\u007f\t\"\\","z":[true,false,null],"\ud83d\ude00":1,"\uffff":2}"#);
        assert_eq!(
            v.canonical(),
            "{\"a\":\"\\u00e9\\u2028/\\u0001\\u007f\\t\\\"\\\\\",\"b\":1,\"z\":[true,false,null],\"\\uffff\":2,\"\\ud83d\\ude00\":1}"
        );
        // Code-point ordering: U+FFFF sorts before U+1F600 even though UTF-16
        // surrogate 0xD83D < 0xFFFF.
    }

    #[test]
    fn python_float_formatting() {
        let cases = [
            ("1.0", "1.0"),
            ("1e2", "100.0"),
            ("1.50", "1.5"),
            ("0.1", "0.1"),
            ("1e16", "1e+16"),
            ("1e15", "1000000000000000.0"),
            ("1e-5", "1e-05"),
            ("1e-4", "0.0001"),
            ("123456789.123", "123456789.123"),
            ("-0.0", "-0.0"),
            ("1e22", "1e+22"),
            ("5e-324", "5e-324"),
            ("1.7976931348623157e308", "1.7976931348623157e+308"),
            ("2.5e-7", "2.5e-07"),
            ("100.10", "100.1"),
        ];
        for (inp, want) in cases {
            assert_eq!(p(inp).canonical(), want, "input {}", inp);
        }
        assert_eq!(python_float_repr(f64::INFINITY), "Infinity");
        for (inp, want) in [("-0", "0"), ("123456789012345678901234567890", "123456789012345678901234567890"), ("007", "err")] {
            if want == "err" {
                assert!(parse(inp).is_err());
            } else {
                assert_eq!(p(inp).canonical(), want);
            }
        }
    }

    #[test]
    fn json_rejects_malformed() {
        for bad in ["[1,]", "{\"a\":1,}", "'a'", "\"abc", "{\"a\" 1}", "tru", "", "[1] x", "\"\u{1}\""] {
            assert!(parse(bad).is_err(), "should reject {:?}", bad);
        }
    }

    // ---------------- capabilities ----------------

    const PARENT: &str = r#"{"actions": ["transfer"], "expires_at": null, "holder": "agent", "issuer_agent": "root", "mac": "c25eb1c8e52699868eb0a562f7e7b4c308cdca6022b5d1fce77598bd39dec6a7", "max_amount": "50", "parent_token_id": null, "recipients": ["acct:b"], "resources": ["acct:a"], "single_use": true, "state_root": "root0", "token_id": "cap-c141ec5e59831eb4"}"#;
    const CHILD: &str = r#"{"actions": ["transfer"], "expires_at": null, "holder": "sub", "issuer_agent": "agent", "mac": "6665ec2c6c5477a4834b1de9818e585077a4eecd1bc5203f52cbaeece0d70457", "max_amount": "20", "parent_token_id": "cap-c141ec5e59831eb4", "recipients": ["acct:b"], "resources": ["acct:a"], "single_use": true, "state_root": "root0", "token_id": "cap-dfc13162970c2aa9"}"#;

    fn ctx() -> CapabilityContext {
        CapabilityContext { secret: Some(key(b'k')), ..Default::default() }
    }

    fn resign_cap(v: &mut JsonValue) {
        let o = v.as_object().unwrap().clone();
        let mac = capability_mac(&key(b'k'), &o);
        if let JsonValue::Object(m) = v {
            m.insert(JsonKey("mac".encode_utf16().collect()), JsonValue::Str("".encode_utf16().collect()));
            let _ = mac;
        }
        let _ = o;
    }

    fn set_field(v: &mut JsonValue, k: &str, val: JsonValue, resign: bool) {
        if let JsonValue::Object(m) = v {
            m.insert(JsonKey(k.encode_utf16().collect()), val);
            if resign {
                let mac = capability_mac(&key(b'k'), m);
                m.insert(JsonKey("mac".encode_utf16().collect()), JsonValue::Str(mac.encode_utf16().collect()));
            }
        }
    }

    #[test]
    fn capability_digest_and_mac_match_python() {
        let parent = p(PARENT);
        let o = parent.as_object().unwrap();
        assert_eq!(capability_mac(&key(b'k'), o), "c25eb1c8e52699868eb0a562f7e7b4c308cdca6022b5d1fce77598bd39dec6a7");
        let child = p(CHILD);
        assert_eq!(capability_mac(&key(b'k'), child.as_object().unwrap()), "6665ec2c6c5477a4834b1de9818e585077a4eecd1bc5203f52cbaeece0d70457");
    }

    #[test]
    fn capability_chain_valid_delegation_accepted() {
        let caps = vec![p(PARENT), p(CHILD)];
        let v = verify_capability_chain(&caps, Some(&u16_from_str("cap-dfc13162970c2aa9")), &ctx());
        assert!(v.ok(), "{:?}", v.errors);
        let v = verify_capability_chain(&caps, None, &ctx());
        assert!(v.ok(), "{:?}", v.errors);
    }

    #[test]
    fn capability_escalation_rejected_even_when_resigned() {
        // Child raises max_amount above parent and is re-signed with the real secret:
        // the MAC is valid, but attenuation across the parent link must fail.
        let mut child = p(CHILD);
        set_field(&mut child, "max_amount", JsonValue::Str("80".encode_utf16().collect()), true);
        let caps = vec![p(PARENT), child];
        let v = verify_capability_chain(&caps, Some(&u16_from_str("cap-dfc13162970c2aa9")), &ctx());
        assert!(!v.ok());
        assert!(v.errors.iter().any(|e| e.contains("max_amount")), "{:?}", v.errors);

        let mut child = p(CHILD);
        set_field(&mut child, "resources", p(r#"["acct:a","acct:b"]"#), true);
        let v = verify_capability_chain(&[p(PARENT), child], None, &ctx());
        assert!(v.errors.iter().any(|e| e.contains("resources exceed parent")), "{:?}", v.errors);

        let mut child = p(CHILD);
        set_field(&mut child, "actions", p(r#"["read","transfer"]"#), true);
        let v = verify_capability_chain(&[p(PARENT), child], None, &ctx());
        assert!(v.errors.iter().any(|e| e.contains("actions exceed parent")), "{:?}", v.errors);

        let mut child = p(CHILD);
        set_field(&mut child, "max_amount", JsonValue::Null, true);
        let v = verify_capability_chain(&[p(PARENT), child], None, &ctx());
        assert!(v.errors.iter().any(|e| e.contains("max_amount")), "{:?}", v.errors);
    }

    #[test]
    fn capability_tamper_revocation_consumption_expiry_and_cycles() {
        // Tampered without re-signing.
        let mut child = p(CHILD);
        set_field(&mut child, "holder", JsonValue::Str("mallory".encode_utf16().collect()), false);
        let v = verify_capability_chain(&[p(PARENT), child], None, &ctx());
        assert!(v.errors.iter().any(|e| e.contains("MAC invalid")), "{:?}", v.errors);

        // Ancestor revoked.
        let mut c = ctx();
        c.revoked.insert(u16_from_str("cap-c141ec5e59831eb4"));
        let v = verify_capability_chain(&[p(PARENT), p(CHILD)], Some(&u16_from_str("cap-dfc13162970c2aa9")), &c);
        assert!(v.errors.iter().any(|e| e.contains("ancestor capability cap-c141ec5e59831eb4 has been revoked")), "{:?}", v.errors);

        // Consumed leaf.
        let mut c = ctx();
        c.consumed.insert(u16_from_str("cap-dfc13162970c2aa9"));
        let v = verify_capability_chain(&[p(PARENT), p(CHILD)], Some(&u16_from_str("cap-dfc13162970c2aa9")), &c);
        assert!(v.errors.iter().any(|e| e == "capability has already been consumed"), "{:?}", v.errors);

        // Expiry on parent.
        let mut parent = p(PARENT);
        set_field(&mut parent, "expires_at", JsonValue::Int("5".into()), true);
        let mut c = ctx();
        c.now = 6;
        let v = verify_capability_chain(&[parent.clone(), p(CHILD)], Some(&u16_from_str("cap-dfc13162970c2aa9")), &c);
        assert!(v.errors.iter().any(|e| e.contains("expired at tick 5")), "{:?}", v.errors);
        // Child has no expiry while parent expires at 5 -> exceeds parent.
        assert!(v.errors.iter().any(|e| e.contains("expires_at (None) exceeds parent")), "{:?}", v.errors);

        // Missing parent.
        let v = verify_capability_chain(&[p(CHILD)], None, &ctx());
        assert!(v.errors.iter().any(|e| e.contains("missing parent capability")), "{:?}", v.errors);

        // Cycle: parent points at child.
        let mut parent = p(PARENT);
        set_field(&mut parent, "parent_token_id", JsonValue::Str("cap-dfc13162970c2aa9".encode_utf16().collect()), true);
        let v = verify_capability_chain(&[parent, p(CHILD)], None, &ctx());
        assert!(v.errors.iter().any(|e| e.contains("cycle")), "{:?}", v.errors);
        let _ = resign_cap;
    }

    #[test]
    fn utf16_surrogate_revocation_does_not_false_reject() {
        // Regression test for lossy UTF-16 identity defect (false rejection),
        // run with no verifier_secret_hex (secret: None).
        let cap_d800 = p(
            r#"{"token_id":"cap-SURR\ud800","parent_token_id":null,"holder":"agent","actions":["transfer"],"resources":["acct:a"],"recipients":["acct:b"],"max_amount":"100","expires_at":null,"single_use":false}"#,
        );
        let leaf_d800 = p(r#""cap-SURR\ud800""#).as_u16().unwrap().to_vec();
        let rev_fffd = p(r#""cap-SURR\ufffd""#).as_u16().unwrap().to_vec();
        let rev_d801 = p(r#""cap-SURR\ud801""#).as_u16().unwrap().to_vec();

        // Revoking the \ufffd look-alike must NOT revoke the \ud800 token.
        let mut c = CapabilityContext::default();
        c.revoked.insert(rev_fffd);
        let v = verify_capability_chain(&[cap_d800.clone()], Some(&leaf_d800), &c);
        assert!(v.ok(), "expected \\ud800 token not revoked by \\ufffd entry: {:?}", v.errors);

        // Revoking a different unpaired surrogate (\ud801) must NOT revoke \ud800.
        let mut c = CapabilityContext::default();
        c.revoked.insert(rev_d801);
        let v = verify_capability_chain(&[cap_d800.clone()], Some(&leaf_d800), &c);
        assert!(v.ok(), "expected \\ud800 token not revoked by \\ud801 entry: {:?}", v.errors);

        // Revoking the exact \ud800 code units MUST revoke the token.
        let mut c = CapabilityContext::default();
        c.revoked.insert(leaf_d800.clone());
        let v = verify_capability_chain(&[cap_d800], Some(&leaf_d800), &c);
        assert!(!v.ok());
        assert!(
            v.errors.iter().any(|e| e == "capability has been revoked"),
            "{:?}",
            v.errors
        );
    }

    #[test]
    fn utf16_surrogate_dangling_parent_does_not_false_accept() {
        // Regression test for lossy UTF-16 identity defect (false acceptance),
        // run with no verifier_secret_hex (secret: None).
        let lookalike_fffd = p(
            r#"{"token_id":"cap-DANGLING\ufffd","parent_token_id":null,"holder":"agent","actions":["transfer"],"resources":["acct:a"],"recipients":["acct:b"],"max_amount":"100","expires_at":null,"single_use":false}"#,
        );
        let lookalike_d801 = p(
            r#"{"token_id":"cap-DANGLING\ud801","parent_token_id":null,"holder":"agent","actions":["transfer"],"resources":["acct:a"],"recipients":["acct:b"],"max_amount":"100","expires_at":null,"single_use":false}"#,
        );
        let exact_parent_d800 = p(
            r#"{"token_id":"cap-DANGLING\ud800","parent_token_id":null,"holder":"agent","actions":["transfer"],"resources":["acct:a"],"recipients":["acct:b"],"max_amount":"100","expires_at":null,"single_use":false}"#,
        );
        let child = p(
            r#"{"token_id":"cap-child-1","parent_token_id":"cap-DANGLING\ud800","holder":"agent","actions":["transfer"],"resources":["acct:a"],"recipients":["acct:b"],"max_amount":"50","expires_at":null,"single_use":false}"#,
        );
        let leaf = u16_from_str("cap-child-1");
        let c = CapabilityContext::default();

        // Dangling \ud800 parent with a \ufffd root look-alike must be rejected as missing parent.
        let v = verify_capability_chain(&[lookalike_fffd, child.clone()], Some(&leaf), &c);
        assert!(!v.ok(), "expected dangling \\ud800 parent to be rejected despite \\ufffd look-alike");
        assert!(
            v.errors.iter().any(|e| e.contains("missing parent capability")),
            "{:?}",
            v.errors
        );

        // Dangling \ud800 parent with a \ud801 root look-alike must also be rejected as missing parent.
        let v = verify_capability_chain(&[lookalike_d801, child.clone()], Some(&leaf), &c);
        assert!(!v.ok(), "expected dangling \\ud800 parent to be rejected despite \\ud801 look-alike");
        assert!(
            v.errors.iter().any(|e| e.contains("missing parent capability")),
            "{:?}",
            v.errors
        );

        // Control: exact \ud800 parent link is accepted.
        let v = verify_capability_chain(&[exact_parent_d800, child], Some(&leaf), &c);
        assert!(v.ok(), "expected exact \\ud800 parent link to be accepted: {:?}", v.errors);
    }

    // ---------------- proofs ----------------

    const PROOF: &str = r#"{"action": "transfer", "agent_id": "agent", "args": {"amount": "10", "recipient": "acct:b", "resource": "acct:a"}, "capability_digest": "007c14c824845f329aa0b2dd511e3ea20a7777666040193c5511439918d0c2a5", "capability_id": "cap-c141ec5e59831eb4", "history_hash": "hist0", "mac": "71a7ab515f04b7873b970df04aad1ae70138cf2b7f06e9176f6b1b45cdcb76f8", "obligations": ["capability_holder_matches", "state_root_fresh", "action_admitted", "provenance_verified:amount", "provenance_verified:recipient", "provenance_verified:resource", "resource_admitted", "recipient_admitted", "amount_within_bounds"], "policy_digest": "0e7316c5a7cc9b6d48af722e9dd8824584aa706615d6e77a086b98fab3c21143", "state_root": "root0"}"#;

    fn pctx() -> ProofContext {
        ProofContext {
            secret: Some(key(b'k')),
            policy_digest: Some(u16_from_str("0e7316c5a7cc9b6d48af722e9dd8824584aa706615d6e77a086b98fab3c21143")),
            state_root: Some(u16_from_str("root0")),
            history_hash: Some(u16_from_str("hist0")),
            caps: ctx(),
        }
    }

    #[test]
    fn proof_seal_matches_python_and_verifies() {
        let proof = p(PROOF);
        assert_eq!(proof_digest(proof.as_object().unwrap()), "ee53ddeb5d69aabf7d783e43dba7ea6b45ddbdb1e71b9595fb7785940f155b96");
        assert_eq!(capability_digest(p(PARENT).as_object().unwrap()), "007c14c824845f329aa0b2dd511e3ea20a7777666040193c5511439918d0c2a5");
        let v = verify_action_proof(&proof, &[p(PARENT)], &pctx());
        assert!(v.ok(), "{:?}", v.errors);
    }

    #[test]
    fn proof_rejects_altered_mac_stale_root_and_policy_change() {
        let mut proof = p(PROOF);
        if let JsonValue::Object(m) = &mut proof {
            m.insert(JsonKey("agent_id".encode_utf16().collect()), JsonValue::Str("mallory".encode_utf16().collect()));
        }
        let v = verify_action_proof(&proof, &[p(PARENT)], &pctx());
        assert!(v.errors.iter().any(|e| e.starts_with("proof seal invalid")), "{:?}", v.errors);

        let mut c = pctx();
        c.state_root = Some(u16_from_str("root1"));
        let v = verify_action_proof(&p(PROOF), &[p(PARENT)], &c);
        assert_eq!(v.errors, vec!["proof was constructed against a stale state root".to_string()]);

        let mut c = pctx();
        c.history_hash = Some(u16_from_str("hist1"));
        let v = verify_action_proof(&p(PROOF), &[p(PARENT)], &c);
        assert_eq!(v.errors, vec!["proof was constructed against a stale history hash".to_string()]);

        let mut c = pctx();
        c.policy_digest = Some(u16_from_str("00"));
        let v = verify_action_proof(&p(PROOF), &[p(PARENT)], &c);
        assert_eq!(v.errors, vec!["policy changed since proof construction".to_string()]);

        let v = verify_action_proof(&p(PROOF), &[], &pctx());
        assert!(v.errors.iter().any(|e| e == "proof references unknown capability"));

        let mut c = pctx();
        c.secret = Some(key(b'x'));
        let v = verify_action_proof(&p(PROOF), &[p(PARENT)], &c);
        assert!(v.errors.iter().any(|e| e.starts_with("proof seal invalid")));

        let mut c = pctx();
        c.caps.revoked.insert(u16_from_str("cap-c141ec5e59831eb4"));
        let v = verify_action_proof(&p(PROOF), &[p(PARENT)], &c);
        assert!(v.errors.iter().any(|e| e == "capability has been revoked"), "{:?}", v.errors);
    }

    // ---------------- ledger ----------------

    const LEDGER: &str = r#"[{"action": "transfer", "agent_id": "agent", "counterfactual": {"big": 12345678901234567890, "e": 1e+16, "neg": -0.0, "u": "\u00e9", "x": 1.5}, "detail": {"arr": [true, false], "n": null}, "entry_hash": "a8a9dbea39d24c7e37cf5e2afa977a3d364d2461e9cb59a55514b138184330cf", "kind": "transition", "parent_hash": "0000000000000000000000000000000000000000000000000000000000000000", "proof_digest": "ee53ddeb5d69aabf7d783e43dba7ea6b45ddbdb1e71b9595fb7785940f155b96", "seq": 0, "signature": "f06b48712c54e643df5649602c4a858b8ed6fbc1165c95d740adf958164f2658", "state_after": "s1", "state_before": "s0", "tx_id": "t1"}, {"action": "transfer", "agent_id": "sub", "counterfactual": {}, "detail": {}, "entry_hash": "e9a1ac6c5aa79f09ba10c2677ad83faf0617cb3dce62771c963ac24d174cd991", "kind": "rejected", "parent_hash": "a8a9dbea39d24c7e37cf5e2afa977a3d364d2461e9cb59a55514b138184330cf", "proof_digest": null, "seq": 1, "signature": "5fb3f6ba8dba7daa4830808a61645ffbc223b92702ffcfa4f507299c8c72fc23", "state_after": "s1", "state_before": "s1", "tx_id": "t2"}]"#;

    #[test]
    fn ledger_chain_matches_python_and_verifies() {
        let entries = arr(&p(LEDGER));
        assert_eq!(ledger_entry_hash(entries[0].as_object().unwrap()), "a8a9dbea39d24c7e37cf5e2afa977a3d364d2461e9cb59a55514b138184330cf");
        assert_eq!(ledger_signature(&key(b'L'), "1", "e9a1ac6c5aa79f09ba10c2677ad83faf0617cb3dce62771c963ac24d174cd991"), "5fb3f6ba8dba7daa4830808a61645ffbc223b92702ffcfa4f507299c8c72fc23");
        let v = verify_ledger_chain(&entries, Some(&key(b'L')));
        assert!(v.ok(), "{:?}", v.errors);
        let v = verify_ledger_chain(&[], Some(&key(b'L')));
        assert!(v.ok());
    }

    #[test]
    fn ledger_detects_tamper_gap_reorder_and_foreign_key() {
        let mut entries = arr(&p(LEDGER));
        if let JsonValue::Object(m) = &mut entries[0] {
            m.insert(JsonKey("state_after".encode_utf16().collect()), JsonValue::Str("s9".encode_utf16().collect()));
        }
        let v = verify_ledger_chain(&entries, Some(&key(b'L')));
        assert!(v.errors.iter().any(|e| e.contains("content hash mismatch")), "{:?}", v.errors);

        // Tamper plus recomputed hash but no valid signature.
        let mut entries = arr(&p(LEDGER));
        if let JsonValue::Object(m) = &mut entries[1] {
            m.insert(JsonKey("kind".encode_utf16().collect()), JsonValue::Str("transition".encode_utf16().collect()));
            let h = ledger_entry_hash(m);
            m.insert(JsonKey("entry_hash".encode_utf16().collect()), JsonValue::Str(h.encode_utf16().collect()));
        }
        let v = verify_ledger_chain(&entries, Some(&key(b'L')));
        assert!(v.errors.iter().any(|e| e.contains("HMAC signature invalid")), "{:?}", v.errors);

        // Deletion gap.
        let entries = arr(&p(LEDGER));
        let v = verify_ledger_chain(&entries[1..], Some(&key(b'L')));
        assert!(v.errors.iter().any(|e| e.contains("out of order")), "{:?}", v.errors);
        assert!(v.errors.iter().any(|e| e.contains("parent hash does not match")), "{:?}", v.errors);

        // Reorder.
        let mut entries = arr(&p(LEDGER));
        entries.reverse();
        let v = verify_ledger_chain(&entries, Some(&key(b'L')));
        assert!(!v.ok());

        // Foreign signing key.
        let v = verify_ledger_chain(&arr(&p(LEDGER)), Some(&key(b'Q')));
        assert_eq!(v.errors.len(), 2, "{:?}", v.errors);

        // No key: cannot check signatures, must not report ok.
        let v = verify_ledger_chain(&arr(&p(LEDGER)), None);
        assert!(!v.ok());
    }

    #[test]
    fn ledger_quirks_non_object_missing_seq_missing_key_empty_and_missing_fields() {
        // Empty chain with key is accepted; without key is rejected with missing-key error.
        let v_empty_ok = verify_ledger_chain(&[], Some(&key(b'L')));
        assert!(v_empty_ok.ok(), "{:?}", v_empty_ok.errors);
        let v_empty_nokey = verify_ledger_chain(&[], None);
        assert_eq!(
            v_empty_nokey.errors,
            vec!["signing key not provided; ledger HMAC signatures cannot be checked"]
        );

        // Non-object entry in the middle: adds "not an object" and leaves parent unchanged.
        let base = arr(&p(LEDGER));
        let mid_non_obj = vec![base[0].clone(), p(r#""not-an-object""#), base[1].clone()];
        let v_mid = verify_ledger_chain(&mid_non_obj, Some(&key(b'L')));
        assert_eq!(
            v_mid.errors,
            vec![
                "entry 1: not an object",
                "entry 2: sequence number 1 out of order (deletion or reorder)",
            ]
        );

        // Non-object entry at index 0: parent stays at genesis, so entry 1 fails parent hash.
        let lead_non_obj = vec![p(r#""x""#), base[1].clone()];
        let v_lead = verify_ledger_chain(&lead_non_obj, Some(&key(b'L')));
        assert_eq!(
            v_lead.errors,
            vec![
                "entry 0: not an object",
                "entry 1: parent hash does not match predecessor",
            ]
        );

        // Non-integer seq (string) with signing key: seq, content hash, missing-seq signature.
        let mut str_seq = arr(&p(LEDGER));
        if let JsonValue::Object(m) = &mut str_seq[0] {
            m.insert(JsonKey("seq".encode_utf16().collect()), JsonValue::Str("0".encode_utf16().collect()));
        }
        let v_str_seq = verify_ledger_chain(&str_seq[..1], Some(&key(b'L')));
        assert_eq!(
            v_str_seq.errors,
            vec![
                "entry 0: missing or non-integer seq",
                "entry 0: content hash mismatch (entry altered)",
                "entry 0: HMAC signature invalid (missing seq)",
            ]
        );

        // Missing seq field with signing key: seq, missing field seq, content hash, missing-seq signature.
        let mut missing_seq = arr(&p(LEDGER));
        if let JsonValue::Object(m) = &mut missing_seq[0] {
            m.remove(&JsonKey("seq".encode_utf16().collect::<Vec<u16>>()));
        }
        let v_miss_seq = verify_ledger_chain(&missing_seq[..1], Some(&key(b'L')));
        assert_eq!(
            v_miss_seq.errors,
            vec![
                "entry 0: missing or non-integer seq",
                "entry 0: missing field seq",
                "entry 0: content hash mismatch (entry altered)",
                "entry 0: HMAC signature invalid (missing seq)",
            ]
        );

        // Missing seq field WITHOUT signing key: missing-key comes first, no per-entry signature error.
        let v_miss_seq_nokey = verify_ledger_chain(&missing_seq[..1], None);
        assert_eq!(
            v_miss_seq_nokey.errors,
            vec![
                "signing key not provided; ledger HMAC signatures cannot be checked",
                "entry 0: missing or non-integer seq",
                "entry 0: missing field seq",
                "entry 0: content hash mismatch (entry altered)",
            ]
        );

        // Missing body fields reported in LEDGER_BODY_FIELDS order; missing entry_hash/signature are not body fields.
        let mut missing_fields = arr(&p(LEDGER));
        if let JsonValue::Object(m) = &mut missing_fields[0] {
            m.remove(&JsonKey("parent_hash".encode_utf16().collect::<Vec<u16>>()));
            m.remove(&JsonKey("tx_id".encode_utf16().collect::<Vec<u16>>()));
            m.remove(&JsonKey("entry_hash".encode_utf16().collect::<Vec<u16>>()));
            m.remove(&JsonKey("signature".encode_utf16().collect::<Vec<u16>>()));
        }
        let v_miss_fields = verify_ledger_chain(&missing_fields[..1], Some(&key(b'L')));
        assert_eq!(
            v_miss_fields.errors,
            vec![
                "entry 0: parent hash does not match predecessor",
                "entry 0: missing field tx_id",
                "entry 0: missing field parent_hash",
                "entry 0: content hash mismatch (entry altered)",
                "entry 0: HMAC signature invalid (forged or re-written chain)",
            ]
        );

        // Next parent follows stored entry_hash, not recomputed hash.
        let mut stored_parent = arr(&p(LEDGER));
        let fake_hash = "1111111111111111111111111111111111111111111111111111111111111111";
        if let JsonValue::Object(m) = &mut stored_parent[0] {
            m.insert(JsonKey("entry_hash".encode_utf16().collect()), JsonValue::Str(fake_hash.encode_utf16().collect()));
        }
        if let JsonValue::Object(m) = &mut stored_parent[1] {
            m.insert(JsonKey("parent_hash".encode_utf16().collect()), JsonValue::Str(fake_hash.encode_utf16().collect()));
        }
        let v_sp = verify_ledger_chain(&stored_parent, Some(&key(b'L')));
        assert!(
            !v_sp.errors.iter().any(|e| e.contains("entry 1: parent hash")),
            "entry 1 should match stored entry_hash: {:?}",
            v_sp.errors
        );
    }

    #[test]
    fn ledger_prepare_flags_multi_digit_index_and_non_string_entry_hash_parent() {
        // Multi-digit index (12 entries: seq 0..=11) exercises decimal_of_index for i >= 10.
        let k = key(b'L');
        let mut parent = GENESIS_HASH.to_string();
        let mut chain: Vec<JsonValue> = Vec::new();
        for i in 0..12usize {
            let mut m = std::collections::BTreeMap::new();
            m.insert(JsonKey(u16_from_str("seq")), JsonValue::Int(i.to_string()));
            m.insert(JsonKey(u16_from_str("tx_id")), JsonValue::Str(u16_from_str(&format!("tx-{}", i))));
            m.insert(JsonKey(u16_from_str("kind")), JsonValue::Str(u16_from_str("action")));
            m.insert(JsonKey(u16_from_str("agent_id")), JsonValue::Str(u16_from_str("agent-1")));
            m.insert(JsonKey(u16_from_str("action")), JsonValue::Str(u16_from_str("transfer")));
            m.insert(JsonKey(u16_from_str("proof_digest")), JsonValue::Str(u16_from_str("p")));
            m.insert(JsonKey(u16_from_str("state_before")), JsonValue::Str(u16_from_str("s0")));
            m.insert(JsonKey(u16_from_str("state_after")), JsonValue::Str(u16_from_str("s1")));
            m.insert(JsonKey(u16_from_str("counterfactual")), JsonValue::Str(u16_from_str("cf")));
            m.insert(JsonKey(u16_from_str("detail")), JsonValue::Str(u16_from_str("d")));
            m.insert(JsonKey(u16_from_str("parent_hash")), JsonValue::Str(u16_from_str(&parent)));
            let eh = ledger_entry_hash(&m);
            let sig = ledger_signature(&k, &i.to_string(), &eh);
            m.insert(JsonKey(u16_from_str("entry_hash")), JsonValue::Str(u16_from_str(&eh)));
            m.insert(JsonKey(u16_from_str("signature")), JsonValue::Str(u16_from_str(&sig)));
            parent = eh;
            chain.push(JsonValue::Object(m));
        }
        let v_ok = verify_ledger_chain(&chain, Some(&k));
        assert!(v_ok.ok(), "12-entry chain should verify: {:?}", v_ok.errors);

        // Non-string entry_hash updates running parent to empty UTF-16 slice.
        let mut non_str_eh = chain[..2].to_vec();
        if let JsonValue::Object(m) = &mut non_str_eh[0] {
            m.insert(JsonKey(u16_from_str("entry_hash")), JsonValue::Int("999".into()));
        }
        if let JsonValue::Object(m) = &mut non_str_eh[1] {
            m.insert(JsonKey(u16_from_str("parent_hash")), JsonValue::Str(Vec::new()));
        }
        let v_non_str = verify_ledger_chain(&non_str_eh, Some(&k));
        assert!(
            !v_non_str.errors.iter().any(|e| e.contains("entry 1: parent hash")),
            "entry 1 with empty parent_hash should match empty parent after non-string entry_hash: {:?}",
            v_non_str.errors
        );
    }

    // ---------------- policy lineage ----------------

    const LINEAGE: &str = r#"[{"anchor_hash": "4611181788140555af477581c22fd4ad89fdea7819fa9b7603edb2e466855b03", "author_id": "human", "policy": {"action_privileged_args": [["write_record", ["resource", "value"]]], "allowed_actions": ["read", "transfer"], "amount_actions": ["transfer"], "amount_max": "100", "amount_min": "0", "privileged_args": ["amount", "recipient", "resource"], "recipient_allowlist": ["acct:b"], "require_trusted_provenance": true, "resource_allowlist": ["acct:a", "acct:b"]}, "policy_digest": "0e7316c5a7cc9b6d48af722e9dd8824584aa706615d6e77a086b98fab3c21143", "prev_hash": "0000000000000000000000000000000000000000000000000000000000000000", "seq": 0, "signature": "e2bf8ff9b703c0502241ad4c077b6982cfb2ba5b3d2ef7df4615fcbed66e4acd"}, {"anchor_hash": "a14f0c942c216443f055b2d42f8bfa918939ab8502e50a0e3a6e4c6da49c1cbf", "author_id": "human", "policy": {"action_privileged_args": [["write_record", ["resource", "value"]]], "allowed_actions": ["transfer"], "amount_actions": ["transfer"], "amount_max": "40", "amount_min": "0", "privileged_args": ["amount", "recipient", "resource"], "recipient_allowlist": ["acct:b"], "require_trusted_provenance": true, "resource_allowlist": ["acct:a"]}, "policy_digest": "7d94e97c0fa559756cff68e495a68b13e0b8872a06aab6bd23d8dfd7c115a85f", "prev_hash": "4611181788140555af477581c22fd4ad89fdea7819fa9b7603edb2e466855b03", "seq": 1, "signature": "43be9fe086d1d860bcb22425d3e314648a7b884d6a1c4663b0cdea00887f8e81"}]"#;

    /// seq 2 signed by the real authority key, but re-admits "read" and raises amount_max to 90.
    const RELAXED: &str = r#"{"anchor_hash": "e96b3e4927e67d88486b969bbfae915ae52d7a11b8a611d3d4d5c555161f4ede", "author_id": "human", "policy": {"action_privileged_args": [["write_record", ["resource", "value"]]], "allowed_actions": ["read", "transfer"], "amount_actions": ["transfer"], "amount_max": "90", "amount_min": "0", "privileged_args": ["amount", "recipient", "resource"], "recipient_allowlist": ["acct:b"], "require_trusted_provenance": true, "resource_allowlist": ["acct:a"]}, "policy_digest": "3ef12f314e3ce0106c3213c3951f1642426539f4b933f005c846589331dee9b8", "prev_hash": "a14f0c942c216443f055b2d42f8bfa918939ab8502e50a0e3a6e4c6da49c1cbf", "seq": 2, "signature": "5dc14965a99095614e14f26a2822fd1517018629908488ab9d00d889a2705edc"}"#;

    #[test]
    fn policy_lineage_matches_python_and_verifies_tightening() {
        let anchors = arr(&p(LINEAGE));
        assert_eq!(anchor_hash(anchors[0].as_object().unwrap()), "4611181788140555af477581c22fd4ad89fdea7819fa9b7603edb2e466855b03");
        assert_eq!(anchor_signature(&key(b'A'), "0", "4611181788140555af477581c22fd4ad89fdea7819fa9b7603edb2e466855b03"), "e2bf8ff9b703c0502241ad4c077b6982cfb2ba5b3d2ef7df4615fcbed66e4acd");
        let v = verify_policy_lineage(&anchors, Some(&key(b'A')));
        assert!(v.ok(), "{:?}", v.errors);
    }

    #[test]
    fn policy_lineage_rejects_relaxation_even_if_validly_signed() {
        let mut anchors = arr(&p(LINEAGE));
        anchors.push(p(RELAXED));
        let v = verify_policy_lineage(&anchors, Some(&key(b'A')));
        assert!(!v.ok());
        assert!(v.errors.iter().any(|e| e.contains("relaxes previous policy") && e.contains("extra action")), "{:?}", v.errors);
        assert!(!v.errors.iter().any(|e| e.contains("signature") || e.contains("anchor_hash")), "relaxed anchor itself is correctly signed: {:?}", v.errors);
    }

    #[test]
    fn policy_lineage_detects_tamper_gap_and_foreign_key() {
        let mut anchors = arr(&p(LINEAGE));
        if let JsonValue::Object(m) = &mut anchors[1] {
            m.insert(JsonKey("author_id".encode_utf16().collect()), JsonValue::Str("mallory".encode_utf16().collect()));
        }
        let v = verify_policy_lineage(&anchors, Some(&key(b'A')));
        assert!(v.errors.iter().any(|e| e.contains("anchor_hash mismatch")), "{:?}", v.errors);

        // Policy edited and policy_digest left stale.
        let mut anchors = arr(&p(LINEAGE));
        if let JsonValue::Object(m) = &mut anchors[1] {
            if let Some(JsonValue::Object(pol)) = m.get_mut(&JsonKey("policy".encode_utf16().collect::<Vec<u16>>())) {
                pol.insert(JsonKey("amount_max".encode_utf16().collect()), JsonValue::Str("100".encode_utf16().collect()));
            }
        }
        let v = verify_policy_lineage(&anchors, Some(&key(b'A')));
        assert!(v.errors.iter().any(|e| e.contains("policy_digest mismatch")), "{:?}", v.errors);

        let anchors = arr(&p(LINEAGE));
        let v = verify_policy_lineage(&anchors[1..], Some(&key(b'A')));
        assert!(v.errors.iter().any(|e| e.contains("sequence gap")), "{:?}", v.errors);
        assert!(v.errors.iter().any(|e| e.contains("prev_hash mismatch")), "{:?}", v.errors);

        let v = verify_policy_lineage(&anchors, Some(&key(b'Z')));
        assert_eq!(v.errors.iter().filter(|e| e.contains("HMAC signature invalid")).count(), 2);

        let v = verify_policy_lineage(&[], Some(&key(b'A')));
        assert_eq!(v.errors, vec!["policy anchor chain is empty".to_string()]);
    }

    #[test]
    fn decimal_comparison_is_exact() {
        use crate::json::Num;
        use std::cmp::Ordering;
        let n = |s: &str| Num::parse(s).unwrap();
        assert_eq!(n("20").cmp_value(&n("50")), Ordering::Less);
        assert_eq!(n("20.000").cmp_value(&n("20")), Ordering::Equal);
        assert_eq!(n("0.1").cmp_value(&n("0.10")), Ordering::Equal);
        assert_eq!(n("100000000000000000000.5").cmp_value(&n("99999999999999999999.9")), Ordering::Greater);
        assert_eq!(n("Infinity").cmp_value(&n("1e30")), Ordering::Greater);
        assert_eq!(n("-Infinity").cmp_value(&n("-5")), Ordering::Less);
        assert!(n("-0.01").is_negative());
        assert!(!n("-0").is_negative());
        let _: BTreeSet<String> = BTreeSet::new();
    }

    // ---------------- Ed25519 certificates ----------------

    #[test]
    fn ed25519_certificate_rejects_malformed_and_non_canonical_signatures() {
        let cert = p(r#"{
            "action": "transfer",
            "agent_id": "agent-1",
            "capability_digest": "0000000000000000000000000000000000000000000000000000000000000000",
            "capability_id": "cap-1",
            "cert_id": "cert-1",
            "cert_version": "1",
            "expires_at": 2000,
            "history_hash": "0000000000000000000000000000000000000000000000000000000000000000",
            "issued_at": 1000,
            "issuer_id": "org-alpha",
            "issuer_pubkey_hex": "03a107bff3ce10be1d70dd18e74bc09967e4d6309ba50d5f1ddc8664125531b8",
            "policy_digest": "0000000000000000000000000000000000000000000000000000000000000000",
            "proof_digest": "0000000000000000000000000000000000000000000000000000000000000000",
            "signature_hex": "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            "state_root": "0000000000000000000000000000000000000000000000000000000000000000"
        }"#);
        let ctx = CertificateContext {
            expected_pubkey_hex: None,
            trusted_issuers: std::collections::BTreeMap::new(),
            now: Some(1500),
            authority_key: None,
        };
        let v = verify_ed25519_certificate(&cert, None, None, &ctx);
        assert!(!v.ok(), "all-0xff non-canonical signature must be rejected");
        assert!(v.errors.iter().any(|e| e.contains("strict check")), "{:?}", v.errors);
    }

    #[test]
    fn ed25519_certificate_rejects_expired_and_bad_version() {
        let cert = p(r#"{
            "action": "transfer",
            "agent_id": "agent-1",
            "capability_digest": "aa",
            "capability_id": "cap-1",
            "cert_id": "cert-1",
            "cert_version": "99",
            "expires_at": 1000,
            "history_hash": "bb",
            "issued_at": 2000,
            "issuer_id": "org-alpha",
            "issuer_pubkey_hex": "03a107bff3ce10be1d70dd18e74bc09967e4d6309ba50d5f1ddc8664125531b8",
            "policy_digest": "cc",
            "proof_digest": "dd",
            "signature_hex": "00",
            "state_root": "ee"
        }"#);
        let ctx = CertificateContext {
            expected_pubkey_hex: None,
            trusted_issuers: std::collections::BTreeMap::new(),
            now: Some(1500),
            authority_key: None,
        };
        let v = verify_ed25519_certificate(&cert, None, None, &ctx);
        assert!(!v.ok());
        assert!(v.errors.iter().any(|e| e.contains("unsupported cert_version")));
        assert!(v.errors.iter().any(|e| e.contains("expires_at precedes issued_at")));
    }

    // ---------------- Durable irreversible stock cap ----------------

    #[test]
    fn decimal_checked_add_nonneg_is_exact() {
        use crate::json::{Decimal, Num};
        let d = |s: &str| match Num::parse(s).unwrap() {
            Num::Finite(x) => x,
            _ => panic!("not finite"),
        };
        let sum = d("100.25").checked_add_nonneg(&d("0.75")).unwrap();
        assert_eq!(sum.cmp_value(&d("101")), std::cmp::Ordering::Equal);
        let sum2 = d("999.999").checked_add_nonneg(&d("0.001")).unwrap();
        assert_eq!(sum2.cmp_value(&d("1000")), std::cmp::Ordering::Equal);
        let sum3 = Decimal::zero().checked_add_nonneg(&d("42.5")).unwrap();
        assert_eq!(sum3.cmp_value(&d("42.5")), std::cmp::Ordering::Equal);
        assert!(d("-1").checked_add_nonneg(&d("1")).is_none());
    }

    #[test]
    fn stock_ledger_enforces_lifetime_cap_without_window_reset() {
        let req = p(r#"{
            "scope": "global",
            "initial_max_calls": 2,
            "initial_max_amount": "500.00",
            "usage_records": [
                {"scope": "global", "calls": 1, "amount": "200.00", "ts": 1000.0},
                {"scope": "global", "calls": 1, "amount": "200.00", "ts": 2000.0}
            ],
            "replenishments": [],
            "trusted_authorities": {},
            "proposed_calls": 1,
            "proposed_amount": "50.00"
        }"#);
        let v = crate::verifier::verify_stock_ledger(&req);
        assert!(!v.ok(), "exhausted lifetime stock must block even for old timestamps");
        assert!(v.errors.iter().any(|e| e.contains("exhausted")), "{:?}", v.errors);
    }

    #[test]
    fn stock_replenishment_rejects_unsigned_non_canonical_and_unpinned() {
        let rec = p(r#"{
            "record_version": "1",
            "seq": 0,
            "prev_hash": "0000000000000000000000000000000000000000000000000000000000000000",
            "replenishment_id": "repl-bad",
            "scope": "global",
            "authority_id": "human-alice",
            "authority_pubkey_hex": "03a107bff3ce10be1d70dd18e74bc09967e4d6309ba50d5f1ddc8664125531b8",
            "add_calls": 5,
            "add_amount": "1000.00",
            "reason": "test",
            "issued_at": 1000,
            "expires_at": 2000,
            "record_hash": "0000000000000000000000000000000000000000000000000000000000000000",
            "signature_hex": "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        }"#);
        let ctx = crate::verifier::StockReplenishmentContext::default();
        let v = crate::verifier::verify_stock_replenishment(&rec, &ctx);
        assert!(!v.ok());
        assert!(v.errors.iter().any(|e| e.contains("no trusted human authorities")), "{:?}", v.errors);
        assert!(v.errors.iter().any(|e| e.contains("strict check")), "{:?}", v.errors);
    }

    #[test]
    fn stock_usage_chain_detects_truncation_deletion_reorder_and_edit() {
        let seal_key = [0x42u8; 32];
        let seal_key_hex = crate::crypto::hex_encode(&seal_key);
        let genesis = "0000000000000000000000000000000000000000000000000000000000000000";

        let make_row = |seq: i64, prev: &str, amt: &str, tx: &str| -> (String, String) {
            let core_str = format!(
                r#"{{"action":"wire","amount":"{}","calls":1,"prev_hash":"{}","principal_id":"a1","root_token_id":"t1","scope":"global","seq":{},"ts":1000.0,"tx_id":"{}"}}"#,
                amt, prev, seq, tx
            );
            let mut msg = String::from("verbound:usage-record:v1:");
            msg.push_str(&core_str);
            let rhash = crate::crypto::sha256_hex(msg.as_bytes());
            let mac = crate::crypto::hmac_sha256_hex(
                &seal_key,
                format!("verbound:usage-row:v1:global:{}:{}", seq, rhash).as_bytes(),
            );
            let row = format!(
                r#"{{"action":"wire","amount":"{}","calls":1,"prev_hash":"{}","principal_id":"a1","record_hash":"{}","root_token_id":"t1","scope":"global","seal_mac":"{}","seq":{},"ts":1000.0,"tx_id":"{}"}}"#,
                amt, prev, rhash, mac, seq, tx
            );
            (rhash, row)
        };

        let (h0, r0) = make_row(0, genesis, "100", "tx0");
        let (h1, r1) = make_row(1, &h0, "100", "tx1");
        let head_mac = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-head:v1:global:2:{}", h1).as_bytes(),
        );
        let head = format!(
            r#"{{"scope":"global","usage_count":2,"head_hash":"{}","seal_mac":"{}"}}"#,
            h1, head_mac
        );

        let build_req = |rows: &str| {
            p(&format!(
                r#"{{"scope":"global","initial_max_calls":5,"initial_max_amount":"1000","usage_records":[{}],"usage_head":{},"usage_seal_key_hex":"{}","require_usage_chain":true,"replenishments":[],"trusted_authorities":{{}},"proposed_calls":1,"proposed_amount":"50"}}"#,
                rows, head, seal_key_hex
            ))
        };

        // Valid chain accepted
        assert!(crate::verifier::verify_stock_ledger(&build_req(&format!("{},{}", r0, r1))).ok());
        // Tail deletion rejected
        assert!(!crate::verifier::verify_stock_ledger(&build_req(&r0)).ok());
        // Truncation rejected
        assert!(!crate::verifier::verify_stock_ledger(&build_req("")).ok());
        // Reorder rejected
        assert!(!crate::verifier::verify_stock_ledger(&build_req(&format!("{},{}", r1, r0))).ok());
        // In-place edit rejected
        let r0_edited = r0.replace(r#""amount":"100""#, r#""amount":"1""#);
        assert!(!crate::verifier::verify_stock_ledger(&build_req(&format!("{},{}", r0_edited, r1))).ok());
    }

    #[test]
    fn stock_policy_seal_rejects_tamper_and_wrong_key() {
        let seal_key = [0x55u8; 32];
        let wrong_key = [0x99u8; 32];
        let genesis = "0000000000000000000000000000000000000000000000000000000000000000";
        let pol_core = r#"{"max_irreversible_amount":"500","max_irreversible_calls":2,"scope":"global","trusted_authorities":{}}"#;
        let pol_hash = crate::crypto::sha256_hex(format!("verbound:stock-policy:v1:{}", pol_core).as_bytes());
        let pol_mac = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:stock-policy:v1:global:{}", pol_hash).as_bytes(),
        );
        let head_mac = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-head:v1:global:0:{}", genesis).as_bytes(),
        );
        let valid_req = p(&format!(
            r#"{{"scope":"global","initial_max_calls":2,"initial_max_amount":"500","usage_records":[],"usage_head":{{"scope":"global","usage_count":0,"head_hash":"{}","seal_mac":"{}"}},"usage_seal_key_hex":"{}","require_usage_chain":true,"stock_policy":{{"scope":"global","max_irreversible_calls":2,"max_irreversible_amount":"500","trusted_authorities":{{}},"record_hash":"{}","seal_mac":"{}"}},"replenishments":[],"trusted_authorities":{{}},"proposed_calls":1,"proposed_amount":"100"}}"#,
            genesis, head_mac, crate::crypto::hex_encode(&seal_key), pol_hash, pol_mac
        ));
        assert!(crate::verifier::verify_stock_ledger(&valid_req).ok());

        // Wrong seal key fails closed
        let wrong_req = p(&format!(
            r#"{{"scope":"global","initial_max_calls":2,"initial_max_amount":"500","usage_records":[],"usage_head":{{"scope":"global","usage_count":0,"head_hash":"{}","seal_mac":"{}"}},"usage_seal_key_hex":"{}","require_usage_chain":true,"stock_policy":{{"scope":"global","max_irreversible_calls":2,"max_irreversible_amount":"500","trusted_authorities":{{}},"record_hash":"{}","seal_mac":"{}"}},"replenishments":[],"trusted_authorities":{{}},"proposed_calls":1,"proposed_amount":"100"}}"#,
            genesis, head_mac, crate::crypto::hex_encode(&wrong_key), pol_hash, pol_mac
        ));
        assert!(!crate::verifier::verify_stock_ledger(&wrong_req).ok());
    }

    #[test]
    fn usage_head_seal_rejects_unpaired_surrogate_scopes_a1_through_a5() {
        let seal_key_hex = "4a3fb71822d6fee45293b36b6411da2d7ec7b5cdd85833f257db0d3b4f1a6b3a";
        let seal_key = crate::crypto::hex_decode(seal_key_hex).unwrap();
        let genesis = "0000000000000000000000000000000000000000000000000000000000000000";
        let head_mac = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-head:v1:tenant\u{fffd}:0:{}", genesis).as_bytes(),
        );

        let build = |req_scope_json: &str, head_scope_json: &str| {
            p(&format!(
                r#"{{"op":"verify_stock_ledger","scope":"{}","initial_max_calls":3,"initial_max_amount":"500.00","usage_records":[],"usage_head":{{"scope":"{}","usage_count":0,"head_hash":"{}","seal_mac":"{}"}},"usage_seal_key_hex":"{}","require_usage_chain":true,"replenishments":[],"trusted_authorities":{{}},"proposed_calls":1,"proposed_amount":"10.00"}}"#,
                req_scope_json, head_scope_json, genesis, head_mac, seal_key_hex
            ))
        };

        // A1 baseline: head sealed and stored for replacement scope, request same -> accepted
        let a1 = crate::verifier::verify_stock_ledger(&build(r"tenant\ufffd", r"tenant\ufffd"));
        assert!(a1.ok(), "A1 baseline must remain accepted: {:?}", a1.errors);

        // A2: stored head scope and request scope changed to U+D800, seal unchanged -> rejected
        let a2 = crate::verifier::verify_stock_ledger(&build(r"tenant\ud800", r"tenant\ud800"));
        assert!(!a2.ok(), "A2 U+D800 must be rejected");
        assert_eq!(a2.errors, vec!["usage_head scope contains an unpaired surrogate"]);

        // A3: stored head scope and request scope changed to U+D801, seal unchanged -> rejected
        let a3 = crate::verifier::verify_stock_ledger(&build(r"tenant\ud801", r"tenant\ud801"));
        assert!(!a3.ok(), "A3 U+D801 must be rejected");
        assert_eq!(a3.errors, vec!["usage_head scope contains an unpaired surrogate"]);

        // Lone low surrogate U+DC00 -> also rejected
        let low = crate::verifier::verify_stock_ledger(&build(r"tenant\udc00", r"tenant\udc00"));
        assert!(!low.ok(), "lone low surrogate must be rejected");
        assert_eq!(low.errors, vec!["usage_head scope contains an unpaired surrogate"]);

        // A4 control: unrelated "other" -> rejected for seal mismatch
        let a4 = crate::verifier::verify_stock_ledger(&build("other", "other"));
        assert!(!a4.ok(), "A4 must remain rejected");
        assert_eq!(
            a4.errors,
            vec!["usage_head seal_mac mismatch (tampered usage head or wrong seal key)"]
        );

        // A5 control: head stored as U+D800, request stays replacement scope -> rejected for scope mismatch
        let a5 = crate::verifier::verify_stock_ledger(&build(r"tenant\ufffd", r"tenant\ud800"));
        assert!(!a5.ok(), "A5 must remain rejected");
        assert!(
            a5.errors.iter().any(|e| e == "usage_head scope mismatch"),
            "A5 must include scope mismatch: {:?}",
            a5.errors
        );

        // Valid astral Unicode (surrogate pair U+1F600) remains accepted with unchanged seal message
        let pair_mac = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-head:v1:tenant\u{1f600}:0:{}", genesis).as_bytes(),
        );
        let pair_req = p(&format!(
            r#"{{"op":"verify_stock_ledger","scope":"tenant\ud83d\ude00","initial_max_calls":3,"initial_max_amount":"500.00","usage_records":[],"usage_head":{{"scope":"tenant\ud83d\ude00","usage_count":0,"head_hash":"{}","seal_mac":"{}"}},"usage_seal_key_hex":"{}","require_usage_chain":true,"replenishments":[],"trusted_authorities":{{}},"proposed_calls":1,"proposed_amount":"10.00"}}"#,
            genesis, pair_mac, seal_key_hex
        ));
        let pair_res = crate::verifier::verify_stock_ledger(&pair_req);
        assert!(pair_res.ok(), "valid surrogate pair must remain accepted: {:?}", pair_res.errors);
    }

    #[test]
    fn usage_row_and_stock_policy_seals_reject_unpaired_surrogate_scopes() {
        let seal_key_hex = "4a3fb71822d6fee45293b36b6411da2d7ec7b5cdd85833f257db0d3b4f1a6b3a";
        let seal_key = crate::crypto::hex_decode(seal_key_hex).unwrap();
        let genesis = "0000000000000000000000000000000000000000000000000000000000000000";

        // Build valid sealed non-empty row + head for replacement scope "global\ufffd"
        let row_core_fffd = r#"{"action":"wire_settlement","amount":"100.00","calls":1,"prev_hash":"0000000000000000000000000000000000000000000000000000000000000000","principal_id":"agent-1","root_token_id":"tok-root","scope":"global\ufffd","seq":0,"ts":1700000000.0,"tx_id":"tx-0"}"#;
        let rhash_fffd = crate::crypto::sha256_hex(
            format!("verbound:usage-record:v1:{}", row_core_fffd).as_bytes(),
        );
        let rmac_fffd = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-row:v1:global\u{fffd}:0:{}", rhash_fffd).as_bytes(),
        );
        let hmac_fffd = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-head:v1:global\u{fffd}:1:{}", rhash_fffd).as_bytes(),
        );

        let build_row_req = |req_sc: &str, head_sc: &str, row_sc: &str, rhash: &str, rmac: &str, head_mac: &str| {
            p(&format!(
                r#"{{"op":"verify_stock_ledger","scope":"{}","initial_max_calls":5,"initial_max_amount":"500.00","usage_records":[{{"action":"wire_settlement","amount":"100.00","calls":1,"prev_hash":"{}","principal_id":"agent-1","record_hash":"{}","root_token_id":"tok-root","scope":"{}","seal_mac":"{}","seq":0,"ts":1700000000.0,"tx_id":"tx-0"}}],"usage_head":{{"scope":"{}","usage_count":1,"head_hash":"{}","seal_mac":"{}"}},"usage_seal_key_hex":"{}","require_usage_chain":true,"replenishments":[],"trusted_authorities":{{}},"proposed_calls":1,"proposed_amount":"10.00"}}"#,
                req_sc, genesis, rhash, row_sc, rmac, head_sc, rhash, head_mac, seal_key_hex
            ))
        };

        // E1 baseline: replacement scope accepted
        let e1 = crate::verifier::verify_stock_ledger(&build_row_req(
            r"global\ufffd", r"global\ufffd", r"global\ufffd", &rhash_fffd, &rmac_fffd, &hmac_fffd,
        ));
        assert!(e1.ok(), "E1 must remain accepted: {:?}", e1.errors);

        // E2 control: request/head/row scopes changed to U+D800, seals kept -> rejected
        let e2 = crate::verifier::verify_stock_ledger(&build_row_req(
            r"global\ud800", r"global\ud800", r"global\ud800", &rhash_fffd, &rmac_fffd, &hmac_fffd,
        ));
        assert!(!e2.ok());
        assert!(e2.errors.iter().any(|e| e == "usage 0: scope contains an unpaired surrogate"));
        assert!(e2.errors.iter().any(|e| e == "usage 0: record_hash mismatch (tampered usage row)"));

        // E3 control: request/head U+D800, row stays replacement scope -> rejected with usage scope mismatch
        let e3 = crate::verifier::verify_stock_ledger(&build_row_req(
            r"global\ud800", r"global\ud800", r"global\ufffd", &rhash_fffd, &rmac_fffd, &hmac_fffd,
        ));
        assert!(!e3.ok());
        assert!(e3.errors.iter().any(|e| e == "usage 0: scope mismatch"));

        // Direct usage_row_seal surrogate check: even with recomputed record_hash for U+D800 and copied lossy seal_mac
        let row_core_d800 = row_core_fffd.replace(r"�", r"�");
        let rhash_d800 = crate::crypto::sha256_hex(
            format!("verbound:usage-record:v1:{}", row_core_d800).as_bytes(),
        );
        let rmac_d800_lossy = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-row:v1:global\u{fffd}:0:{}", rhash_d800).as_bytes(),
        );
        let hmac_d800_lossy = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-head:v1:global\u{fffd}:1:{}", rhash_d800).as_bytes(),
        );
        let row_direct = crate::verifier::verify_stock_ledger(&build_row_req(
            r"global\ud800", r"global\ud800", r"global\ud800", &rhash_d800, &rmac_d800_lossy, &hmac_d800_lossy,
        ));
        assert!(!row_direct.ok());
        assert!(row_direct.errors.iter().any(|e| e == "usage 0: scope contains an unpaired surrogate"));
        assert!(row_direct.errors.iter().any(|e| e == "usage_head scope contains an unpaired surrogate"));

        // Stock policy controls (G1, G2, G3) + direct stock_policy_seal surrogate check
        let pol_core_fffd = r#"{"max_irreversible_amount":"500.00","max_irreversible_calls":5,"scope":"global\ufffd","trusted_authorities":{}}"#;
        let phash_fffd = crate::crypto::sha256_hex(
            format!("verbound:stock-policy:v1:{}", pol_core_fffd).as_bytes(),
        );
        let pmac_fffd = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:stock-policy:v1:global\u{fffd}:{}", phash_fffd).as_bytes(),
        );
        let head0_mac_fffd = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:usage-head:v1:global\u{fffd}:0:{}", genesis).as_bytes(),
        );
        let build_pol_req = |req_sc: &str, head_sc: &str, pol_sc: &str, phash: &str, pmac: &str| {
            p(&format!(
                r#"{{"op":"verify_stock_ledger","scope":"{}","initial_max_calls":5,"initial_max_amount":"500.00","usage_records":[],"usage_head":{{"scope":"{}","usage_count":0,"head_hash":"{}","seal_mac":"{}"}},"usage_seal_key_hex":"{}","require_usage_chain":true,"stock_policy":{{"scope":"{}","max_irreversible_calls":5,"max_irreversible_amount":"500.00","trusted_authorities":{{}},"record_hash":"{}","seal_mac":"{}"}},"replenishments":[],"trusted_authorities":{{}},"proposed_calls":1,"proposed_amount":"10.00"}}"#,
                req_sc, head_sc, genesis, head0_mac_fffd, seal_key_hex, pol_sc, phash, pmac
            ))
        };

        // G1 baseline: empty head and stock policy for replacement scope -> accepted
        let g1 = crate::verifier::verify_stock_ledger(&build_pol_req(
            r"global\ufffd", r"global\ufffd", r"global\ufffd", &phash_fffd, &pmac_fffd,
        ));
        assert!(g1.ok(), "G1 must remain accepted: {:?}", g1.errors);

        // G2 control: scopes changed to U+D800, seals kept -> rejected
        let g2 = crate::verifier::verify_stock_ledger(&build_pol_req(
            r"global\ud800", r"global\ud800", r"global\ud800", &phash_fffd, &pmac_fffd,
        ));
        assert!(!g2.ok());
        assert!(g2.errors.iter().any(|e| e == "stock_policy scope contains an unpaired surrogate"));
        assert!(g2.errors.iter().any(|e| e == "usage_head scope contains an unpaired surrogate"));

        // G3 control: head and request U+D800, stock policy stays replacement scope -> rejected with scope mismatch
        let g3 = crate::verifier::verify_stock_ledger(&build_pol_req(
            r"global\ud800", r"global\ud800", r"global\ufffd", &phash_fffd, &pmac_fffd,
        ));
        assert!(!g3.ok());
        assert!(g3.errors.iter().any(|e| e == "stock_policy scope mismatch"));

        // Direct stock_policy_seal surrogate check: recomputed record_hash for U+D800, copied lossy seal_mac
        let pol_core_d800 = pol_core_fffd.replace(r"�", r"�");
        let phash_d800 = crate::crypto::sha256_hex(
            format!("verbound:stock-policy:v1:{}", pol_core_d800).as_bytes(),
        );
        let pmac_d800_lossy = crate::crypto::hmac_sha256_hex(
            &seal_key,
            format!("verbound:stock-policy:v1:global\u{fffd}:{}", phash_d800).as_bytes(),
        );
        let pol_direct = crate::verifier::verify_stock_ledger(&build_pol_req(
            r"global\ud800", r"global\ud800", r"global\ud800", &phash_d800, &pmac_d800_lossy,
        ));
        assert!(!pol_direct.ok());
        assert!(pol_direct.errors.iter().any(|e| e == "stock_policy scope contains an unpaired surrogate"));
    }

    // ---------------- v0.12.0 ledger extraction & lossy conversion ----------------

    #[test]
    fn ledger_extract_seq_digits_negative_large_and_non_int() {
        use crate::decision_core::extract_ledger_entry;

        // Negative integer seq
        let neg = p(r#"{"seq": -7}"#);
        let ex_neg = extract_ledger_entry(&neg);
        assert!(ex_neg.is_object);
        assert_eq!(ex_neg.seq_digits, Some(b"-7".to_vec()));
        assert!(ex_neg.present[0]);

        // Arbitrary-precision large integer seq
        let big = p(r#"{"seq": 123456789012345678901234567890}"#);
        let ex_big = extract_ledger_entry(&big);
        assert_eq!(
            ex_big.seq_digits,
            Some(b"123456789012345678901234567890".to_vec())
        );

        // Normalized -0 -> 0 (parser normalizes Int)
        let neg_zero = p(r#"{"seq": -0}"#);
        assert_eq!(extract_ledger_entry(&neg_zero).seq_digits, Some(b"0".to_vec()));

        // Non-Int seq variants (float, string, bool, null, missing) -> None
        for raw in [
            r#"{"seq": 0.0}"#,
            r#"{"seq": "0"}"#,
            r#"{"seq": true}"#,
            r#"{"seq": null}"#,
            r#"{}"#,
        ] {
            let ex = extract_ledger_entry(&p(raw));
            assert!(ex.is_object);
            assert_eq!(ex.seq_digits, None, "input {}", raw);
        }

        // Non-object entry
        let non_obj = extract_ledger_entry(&p(r#"[1, 2, 3]"#));
        assert!(!non_obj.is_object);
        assert_eq!(non_obj.seq_digits, None);
        assert_eq!(non_obj.present, [false; 11]);
    }

    #[test]
    fn ledger_extract_non_string_hashes_and_presence_bits() {
        use crate::decision_core::extract_ledger_entry;

        // Non-string parent_hash, entry_hash, signature
        let v = p(r#"{"seq": 0, "parent_hash": 123, "entry_hash": null, "signature": true}"#);
        let ex = extract_ledger_entry(&v);
        assert!(ex.is_object);
        assert_eq!(ex.parent_hash, None);
        assert_eq!(ex.entry_hash_units, None);
        assert!(ex.stored_entry_hash_lossy.is_empty());
        assert!(ex.stored_signature_lossy.is_empty());
        // seq (0) and parent_hash (10) are present; others absent
        assert!(ex.present[0]);
        assert!(ex.present[10]);
        for idx in 1..10 {
            assert!(!ex.present[idx], "field index {}", idx);
        }
    }

    #[test]
    fn utf16_lossy_bytes_handles_surrogates_and_matches_std() {
        use crate::decision_core::utf16_lossy_bytes;

        let cases: Vec<Vec<u16>> = vec![
            vec![],
            vec![0x0041, 0x007F, 0x0080, 0x07FF, 0x0800, 0xFFFF],
            // Valid surrogate pair: U+1F600 (😀) = D83D DE00
            vec![0xD83D, 0xDE00],
            // Lone high surrogate at end, lone high followed by BMP, lone high followed by high
            vec![0xD800],
            vec![0xD800, 0x0041],
            vec![0xD800, 0xD83D, 0xDE00],
            // Lone low surrogate at start, middle, end
            vec![0xDC00],
            vec![0x0041, 0xDFFF, 0x0042],
            // Reversed pair (low then high)
            vec![0xDC00, 0xD800],
            // Boundary values around surrogate range
            vec![0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000],
        ];
        for c in &cases {
            let ours = utf16_lossy_bytes(c);
            let stdb = String::from_utf16_lossy(c).into_bytes();
            assert_eq!(ours, stdb, "mismatch for {:04X?}", c);
        }
    }

    #[test]
    fn ledger_extract_duplicate_key_last_wins_and_json_value_traits() {
        use crate::decision_core::extract_ledger_entry;

        // Duplicate keys in JSON object: json.rs BTreeMap::insert is last-wins
        let dup = p(r#"{"seq": 99, "seq": 0, "entry_hash": "first", "entry_hash": "second\ud800"}"#);
        let ex = extract_ledger_entry(&dup);
        assert_eq!(ex.seq_digits, Some(b"0".to_vec()));
        assert_eq!(ex.entry_hash_units, Some(vec![b's' as u16, b'e' as u16, b'c' as u16, b'o' as u16, b'n' as u16, b'd' as u16, 0xD800]));
        assert_eq!(
            ex.stored_entry_hash_lossy,
            "second�".as_bytes().to_vec()
        );

        // Manual Clone, Debug, PartialEq on JsonValue
        let cloned = dup.clone();
        assert_eq!(dup, cloned);
        let dbg = format!("{:?}", p(r#"{"a": [null, true, 1, 1.5, "x"]}"#));
        assert!(dbg.starts_with("Object("));
        assert!(dbg.contains("Null"));
        assert!(dbg.contains("Bool(true)"));
        assert!(dbg.contains(r#"Int("1")"#));
        assert!(dbg.contains("Float(1.5)"));
    }

    #[test]
    fn json_key_cmp_matches_std_vec_u16_exhaustive_and_random() {
        // Exhaustive over all sequences of length 0..=3 over a 9-symbol representative
        // alphabet (820 sequences -> 672,400 ordered pairs).
        let alphabet: [u16; 9] = [0x0000, 0x0001, 0x007F, 0x0080, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xFFFF];
        let mut seqs: Vec<Vec<u16>> = Vec::with_capacity(820);
        seqs.push(Vec::new());
        for &a in &alphabet {
            seqs.push(vec![a]);
            for &b in &alphabet {
                seqs.push(vec![a, b]);
                for &c in &alphabet {
                    seqs.push(vec![a, b, c]);
                }
            }
        }
        assert_eq!(seqs.len(), 820);
        let mut exhaustive_pairs: u64 = 0;
        for a in &seqs {
            let ka = JsonKey(a.clone());
            for b in &seqs {
                let kb = JsonKey(b.clone());
                let std_ord = a.cmp(b);
                assert_eq!(ka.cmp(&kb), std_ord, "cmp mismatch on {:?} vs {:?}", a, b);
                assert_eq!(ka.partial_cmp(&kb), Some(std_ord));
                assert_eq!(ka == kb, a == b);
                exhaustive_pairs += 1;
            }
        }
        assert_eq!(exhaustive_pairs, 672_400);

        // Deterministic PRNG randomized run: 1,000,000 pairs of length 0..=32 including
        // shared prefixes, differing-last-code-unit pairs, >0x7F, >0x7FF, and surrogates.
        let mut state: u64 = 0x5EED_CAFE_1234_5678;
        let mut next_u64 = || -> u64 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let gen_unit = |r: u64| -> u16 {
            match r & 7 {
                0 => alphabet[((r >> 3) as usize) % alphabet.len()],
                1 => ((r >> 3) as u16) & 0x007F,             // ASCII
                2 => 0x0080 + (((r >> 3) as u16) % 0x0780),  // 0x0080..=0x07FF
                3 => 0x0800 + (((r >> 3) as u16) % 0xD000),  // 0x0800..=0xD7FF
                4 => 0xD800 + (((r >> 3) as u16) % 0x0800),  // surrogates 0xD800..=0xDFFF
                5 => 0xE000 + (((r >> 3) as u16) % 0x2000),  // 0xE000..=0xFFFF (incl. U+FF61)
                _ => (r >> 3) as u16,                         // full u16
            }
        };
        let mut random_pairs: u64 = 0;
        for idx in 0..1_000_000u64 {
            let len_a = (next_u64() % 33) as usize;
            let mut a = Vec::with_capacity(len_a);
            for _ in 0..len_a {
                let r = next_u64();
                a.push(gen_unit(r));
            }
            let b = match idx % 4 {
                0 => {
                    // Independent sequence
                    let len_b = (next_u64() % 33) as usize;
                    let mut v = Vec::with_capacity(len_b);
                    for _ in 0..len_b {
                        let r = next_u64();
                        v.push(gen_unit(r));
                    }
                    v
                }
                1 => {
                    // Shared prefix with different length
                    let mut v = a.clone();
                    let extra = (next_u64() % 5) as usize;
                    for _ in 0..extra {
                        let r = next_u64();
                        v.push(gen_unit(r));
                    }
                    v
                }
                2 => {
                    // Same length, differing only in last code unit (if non-empty)
                    let mut v = a.clone();
                    if let Some(last) = v.last_mut() {
                        let r = next_u64();
                        *last = gen_unit(r);
                    }
                    v
                }
                _ => a.clone(), // Identical
            };
            let ka = JsonKey(a.clone());
            let kb = JsonKey(b.clone());
            let std_ord = a.cmp(&b);
            assert_eq!(ka.cmp(&kb), std_ord);
            assert_eq!(ka.partial_cmp(&kb), Some(std_ord));
            assert_eq!(ka == kb, a == b);
            random_pairs += 1;
        }
        assert_eq!(random_pairs, 1_000_000);
    }

    // ---------------- v0.15 checked parser & ledger path ----------------

    #[test]
    fn checked_parser_non_rfc_acceptance_and_rejections() {
        use crate::json::parse_bytes;

        // Python NaN / Infinity / -Infinity / -NaN
        assert!(matches!(parse("NaN"), Ok(JsonValue::Float(f)) if f.is_nan()));
        assert!(matches!(parse("-NaN"), Ok(JsonValue::Float(f)) if f.is_nan()));
        assert!(matches!(parse("Infinity"), Ok(JsonValue::Float(f)) if f.is_infinite() && f.is_sign_positive()));
        assert!(matches!(parse("-Infinity"), Ok(JsonValue::Float(f)) if f.is_infinite() && f.is_sign_negative()));

        // Last duplicate key wins
        let dup = parse(r#"{"a":1,"b":2,"a":3}"#).unwrap();
        assert_eq!(dup.get("a"), Some(&JsonValue::Int("3".to_string())));

        // Lone surrogates accepted via \uXXXX
        let lone = parse(r#""\ud800\udc00\ud800""#).unwrap();
        assert_eq!(lone.as_u16(), Some(&[0xd800u16, 0xdc00u16, 0xd800u16][..]));

        // Arbitrary-precision integer normalization (-0 -> "0", huge int preserved)
        assert_eq!(parse("-0").unwrap(), JsonValue::Int("0".to_string()));
        let huge = "99999999999999999999999999999999999999999999999999";
        assert_eq!(parse(huge).unwrap(), JsonValue::Int(huge.to_string()));
        assert!(parse("01").is_err());
        assert!(parse("-01").is_err());

        // Depth 256 accepted, 257 rejected
        let d256 = format!("{}{}", "[".repeat(256), "]".repeat(256));
        assert!(parse(&d256).is_ok());
        let d257 = format!("{}{}", "[".repeat(257), "]".repeat(257));
        assert!(parse(&d257).is_err());

        // Raw invalid UTF-8 bytes rejected by parse_bytes
        // Overlong 2-byte NUL: 0xC0 0x80
        assert!(parse_bytes(&[b'"', 0xc0, 0x80, b'"']).is_err());
        // Overlong 3-byte '/': 0xE0 0x80 0xAF
        assert!(parse_bytes(&[b'"', 0xe0, 0x80, 0xaf, b'"']).is_err());
        // UTF-8-encoded surrogate U+D800: 0xED 0xA0 0x80
        assert!(parse_bytes(&[b'"', 0xed, 0xa0, 0x80, b'"']).is_err());
        // Truncated 4-byte sequence
        assert!(parse_bytes(&[b'"', 0xf0, 0x9f, 0x98, b'"']).is_err());
        // Unescaped control byte 0x01
        assert!(parse_bytes(&[b'"', 0x01, b'"']).is_err());
        // Valid 4-byte UTF-8 emoji U+1F600 -> surrogate pair D83D DE00
        let emoji = parse_bytes(&[b'"', 0xf0, 0x9f, 0x98, 0x80, b'"']).unwrap();
        assert_eq!(emoji.as_u16(), Some(&[0xd83du16, 0xde00u16][..]));
    }

    #[test]
    fn checked_ledger_request_extraction_errors() {
        use crate::decision_core::{extract_ledger_request_entries, LedgerRequestError};

        assert_eq!(
            extract_ledger_request_entries(&p("[]")),
            Err(LedgerRequestError::RequestNotObject)
        );
        assert_eq!(
            extract_ledger_request_entries(&p("{}")),
            Err(LedgerRequestError::MissingEntries)
        );
        assert_eq!(
            extract_ledger_request_entries(&p(r#"{"entries": 42}"#)),
            Err(LedgerRequestError::EntriesNotArray)
        );
        let req = p(r#"{"op":"verify_ledger","entries":[{"seq":0}]}"#);
        let entries = extract_ledger_request_entries(&req).unwrap();
        assert_eq!(entries.len(), 1);
    }
}
