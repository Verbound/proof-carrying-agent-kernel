import Lean.Data.Json
import VerboundSpec.DecisionCore

/-!
# verbound-decide-lean — Compiled Native CLI for the Lean 4 Layer 1 Decision Core

Reads a single JSON request object or a JSON array of request objects from stdin
and emits JSON verdicts from `VerboundSpec.DecisionCore`.

**TCB note:** JSON parsing (`Lean.Data.Json`), decimal string parsing, the Lean 4
runtime/compiler, and all cryptographic boolean flags (`mac_valid`, `proof_mac_valid`,
digest/hash/signature match flags) are outside the machine-checked theorems in
`VerboundSpec.DecisionCore`.
-/

open Lean (Json)
open VerboundSpec.DecisionCore

namespace VerboundSpec.Main

private def parseDecimalString (s : String) : Except String DecNum := do
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty then
    throw "empty decimal string"
  let (neg, body) :=
    if trimmed.startsWith "-" then (true, (trimmed.drop 1).toString)
    else if trimmed.startsWith "+" then (false, (trimmed.drop 1).toString)
    else (false, trimmed)
  let parts := body.splitOn "."
  match parts with
  | [intPart] =>
    if intPart.isEmpty || !intPart.all Char.isDigit then
      throw s!"invalid integer decimal: {s}"
    match intPart.toNat? with
    | some n =>
      let c : Int := if neg then -(Int.ofNat n) else Int.ofNat n
      pure { coeff := c, scale := 0 }
    | none => throw s!"invalid integer decimal: {s}"
  | [intPart, fracPart] =>
    if (intPart.isEmpty && fracPart.isEmpty) ||
       !intPart.all Char.isDigit || !fracPart.all Char.isDigit then
      throw s!"invalid decimal: {s}"
    let combined := (if intPart.isEmpty then "0" else intPart) ++ fracPart
    match combined.toNat? with
    | some n =>
      let c : Int := if neg then -(Int.ofNat n) else Int.ofNat n
      pure { coeff := c, scale := fracPart.length }
    | none => throw s!"invalid decimal: {s}"
  | _ => throw s!"invalid decimal (multiple dots): {s}"

private def parseDecNumJson (j : Json) : Except String DecNum :=
  match j with
  | Json.str s => parseDecimalString s
  | Json.num n => parseDecimalString (toString n)
  | _ => throw "expected decimal string or number"

private def getField? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | Except.ok v => some v
  | Except.error _ => none

private def getStrField (j : Json) (k : String) : Except String String := do
  let v ← j.getObjVal? k
  v.getStr?

private def getOptStrField (j : Json) (k : String) : Except String (Option String) :=
  match getField? j k with
  | none => pure none
  | some Json.null => pure none
  | some v => some <$> v.getStr?

private def getBoolField (j : Json) (k : String) (default : Bool := false) : Except String Bool :=
  match getField? j k with
  | none => pure default
  | some Json.null => pure default
  | some v => v.getBool?

private def getIntField (j : Json) (k : String) (default : Int := 0) : Except String Int :=
  match getField? j k with
  | none => pure default
  | some Json.null => pure default
  | some v => v.getInt?

private def getOptIntField (j : Json) (k : String) : Except String (Option Int) :=
  match getField? j k with
  | none => pure none
  | some Json.null => pure none
  | some v => some <$> v.getInt?

private def getOptDecField (j : Json) (k : String) : Except String (Option DecNum) :=
  match getField? j k with
  | none => pure none
  | some Json.null => pure none
  | some v => some <$> parseDecNumJson v

private def getStrListField (j : Json) (k : String) : Except String (List String) :=
  match getField? j k with
  | none => pure []
  | some Json.null => pure []
  | some v => do
    let arr ← v.getArr?
    arr.toList.mapM (fun x => x.getStr?)

private def parseCapToken (j : Json) : Except String CapToken := do
  let tokenId ← getStrField j "token_id"
  let parentTokenId ← getOptStrField j "parent_token_id"
  let holder ← getStrField j "holder"
  let actions ← getStrListField j "actions"
  let resources ← getStrListField j "resources"
  let recipients ← getStrListField j "recipients"
  let maxAmount ← getOptDecField j "max_amount"
  let expiresAt ← getOptIntField j "expires_at"
  let singleUse ← getBoolField j "single_use" false
  let macValid ← getBoolField j "mac_valid" false
  pure {
    tokenId, parentTokenId, holder, actions, resources, recipients,
    maxAmount, expiresAt, singleUse, macValid
  }

private def parseCapList (j : Json) (k : String) : Except String (List CapToken) := do
  let v ← j.getObjVal? k
  let arr ← v.getArr?
  arr.toList.mapM parseCapToken

private def parseActionPrivilegedArgs (j : Json) : Except String (List (String × List String)) :=
  match getField? j "action_privileged_args" with
  | none => pure []
  | some Json.null => pure []
  | some v => do
    let arr ← v.getArr?
    arr.toList.mapM fun pair => do
      let p ← pair.getArr?
      if p.size != 2 then
        throw "action_privileged_args entry must be a 2-element array"
      let act ← p[0]!.getStr?
      let argsArr ← p[1]!.getArr?
      let args ← argsArr.toList.mapM (fun x => x.getStr?)
      pure (act, args)

private def parsePolicyView (j : Json) : Except String PolicyView := do
  let allowedActions ← getStrListField j "allowed_actions"
  let resourceAllowlist ← getStrListField j "resource_allowlist"
  let recipientAllowlist ← getStrListField j "recipient_allowlist"
  let amountMin ← match getField? j "amount_min" with
    | some v => parseDecNumJson v
    | none => pure { coeff := 0, scale := 0 }
  let amountMax ← match getField? j "amount_max" with
    | some v => parseDecNumJson v
    | none => pure { coeff := 0, scale := 0 }
  let amountActions ← getStrListField j "amount_actions"
  let privilegedArgs ← getStrListField j "privileged_args"
  let actionPrivilegedArgs ← parseActionPrivilegedArgs j
  let requireTrustedProvenance ← getBoolField j "require_trusted_provenance" true
  pure {
    allowedActions, resourceAllowlist, recipientAllowlist,
    amountMin, amountMax, amountActions,
    privilegedArgs, actionPrivilegedArgs, requireTrustedProvenance
  }

private def parsePolicyAnchor (j : Json) : Except String PolicyAnchorInput := do
  let polJson ← j.getObjVal? "policy"
  let policy ← parsePolicyView polJson
  let sigValid ← getBoolField j "sig_valid" false
  let hashValid ← getBoolField j "hash_valid" false
  let prevHashValid ← getBoolField j "prev_hash_valid" false
  let seqValid ← getBoolField j "seq_valid" false
  pure { policy, sigValid, hashValid, prevHashValid, seqValid }

private def handleRequest (req : Json) : Json :=
  let res : Except String Bool := do
    let op ← getStrField req "op"
    match op with
    | "decide_capability_chain" =>
      let caps ← parseCapList req "capabilities"
      let leafId ← getOptStrField req "leaf_token_id"
      let now ← getIntField req "now" 0
      let revoked ← getStrListField req "revoked"
      let consumed ← getStrListField req "consumed"
      pure (decideCapabilityChain caps leafId now revoked consumed)
    | "decide_action_proof" =>
      let pJson ← req.getObjVal? "proof"
      let action ← getStrField pJson "action"
      let agentId ← getStrField pJson "agent_id"
      let capabilityId ← getStrField pJson "capability_id"
      let proofMacValid ← getBoolField pJson "proof_mac_valid" false
      let policyDigestMatch ← getBoolField pJson "policy_digest_match" false
      let stateRootMatch ← getBoolField pJson "state_root_match" false
      let historyHashMatch ← getBoolField pJson "history_hash_match" false
      let capDigestMatch ← getBoolField pJson "cap_digest_match" false
      let proof : ActionProofInput := {
        action, agentId, capabilityId,
        proofMacValid, policyDigestMatch, stateRootMatch, historyHashMatch, capDigestMatch
      }
      let caps ← parseCapList req "capabilities"
      let now ← getIntField req "now" 0
      let revoked ← getStrListField req "revoked"
      let consumed ← getStrListField req "consumed"
      pure (decideActionProof proof caps now revoked consumed)
    | "decide_policy_refinement" =>
      let baseJson ← req.getObjVal? "base"
      let refJson ← req.getObjVal? "refined"
      let base ← parsePolicyView baseJson
      let refined ← parsePolicyView refJson
      pure (decidePolicyRefinement base refined)
    | "decide_policy_lineage" =>
      let ancVal ← req.getObjVal? "anchors"
      let ancArr ← ancVal.getArr?
      let anchors ← ancArr.toList.mapM parsePolicyAnchor
      pure (decidePolicyLineage anchors)
    | other => throw s!"unknown op: {other}"
  match res with
  | Except.ok ok =>
    Json.mkObj [
      ("ok", Json.bool ok),
      ("decision_core", Json.str "VerboundSpec.DecisionCore")
    ]
  | Except.error err =>
    Json.mkObj [
      ("ok", Json.bool false),
      ("error", Json.str err),
      ("decision_core", Json.str "VerboundSpec.DecisionCore")
    ]

end VerboundSpec.Main

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  match Json.parse input with
  | Except.error err =>
    let out := Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"json parse error: {err}")]
    IO.println out.compress
    return 1
  | Except.ok (Json.arr items) =>
    let results := items.map VerboundSpec.Main.handleRequest
    IO.println (Json.arr results).compress
    return 0
  | Except.ok obj =>
    let out := VerboundSpec.Main.handleRequest obj
    IO.println out.compress
    return 0
