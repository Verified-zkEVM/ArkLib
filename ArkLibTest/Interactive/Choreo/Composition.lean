/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Composition
import Mathlib.Data.ZMod.Basic

/-!
# Acceptance tests for `Choreo.Composition` (Slice 3)

1. Plain-mode `Choreo.bind`: `#guard_msgs` evaluation and `Choreo.bind_verifier_eq_append`.
2. Oracle-mode multi-round Sumcheck (`sumcheckNScript`) via `Choreo.bind`, `#guard_msgs` over
   `ZMod 17`, and `Choreo.bind_oracleVerifier_agrees_append`.
3. Statement-dependent `OutputCompatibility` + `Choreo.bind_oracleVerifier_acceptAgrees_append`
   and `OracleVerifier.AcceptAgrees` security transfer (`soundness_iff`, `rbrSoundness_iff`).
4. Mixed plain-then-oracle composition via `Choreo.toOracleMode` + `Choreo.bind`, with
   `#guard_msgs` over `ZMod 17`.
5. Axiom-cleanliness guards (`Lean.collectAxioms`).
-/

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace Choreo.CompositionTests

/-! ### 1. Plain-mode `Choreo.bind` test -/

section PlainBindTest

/-- Stage 1: prover sends `x : ZMod 17`, verifier challenges `c`, checks `x = claim`, outputs
`(x, c)`. -/
def plainStage1 (claim : ZMod 17) :
    PlainChoreo Unit Unit (ZMod 17 × ZMod 17)
      (Protocol.message (ZMod 17) fun _ => Protocol.challenge (ZMod 17) Protocol.done) :=
  .plainSendDet (ZMod 17) (fun () => ⟨claim, ()⟩) fun x =>
  .challenge (ZMod 17) fun c =>
  .finish (OracleMap.id .empty) do
    VProg.check "x_eq_claim" (decide (x = claim))
    pure (x, c)

/-- Stage 2: prover sends `y : ZMod 17`, verifier checks `y = mid.1 + mid.2`, outputs `y`. -/
def plainStage2 (mid : ZMod 17 × ZMod 17) :
    PlainChoreo Unit Unit (ZMod 17)
      (Protocol.message (ZMod 17) fun _ => Protocol.done) :=
  .plainSendDet (ZMod 17) (fun () => ⟨mid.1 + mid.2, ()⟩) fun y =>
  .finish (OracleMap.id .empty) do
    VProg.check "sum_ok" (decide (y = mid.1 + mid.2))
    pure y

def plainComposed (claim : ZMod 17) :
    PlainChoreo Unit Unit (ZMod 17)
      (FreeM.append
        (Protocol.message (ZMod 17) fun _ => Protocol.challenge (ZMod 17) Protocol.done)
        fun _ => Protocol.message (ZMod 17) fun _ => Protocol.done) :=
  (plainStage1 claim).bind plainStage2

/-- info: true -/
#guard_msgs in
#eval
  let ev := (plainComposed 5).eval ()
    (Generic.Transcript.append _ (fun _ => _)
      (⟨(5 : ZMod 17), ⟨(9 : ZMod 17), ⟨⟩⟩⟩)
      (⟨(14 : ZMod 17), ⟨⟩⟩))
  ev.1.all Check.holds && (ev.2.1 == (14 : ZMod 17))

/-- info: true -/
#guard_msgs in
#eval
  let ev := (plainComposed 5).eval ()
    (Generic.Transcript.append _ (fun _ => _)
      (⟨(5 : ZMod 17), ⟨(9 : ZMod 17), ⟨⟩⟩⟩)
      (⟨(13 : ZMod 17), ⟨⟩⟩))
  ev.1 == [⟨"x_eq_claim", true⟩, ⟨"sum_ok", false⟩]

/-- Compiled plain verifier of `plainComposed` equals `Verifier.append` of the stage
verifiers. -/
theorem plainComposed_verifier_eq_append :
    Choreo.verifier plainComposed =
      (Choreo.verifier plainStage1).append (fun _ => Choreo.verifier plainStage2) :=
  Choreo.bind_verifier_eq_append plainStage1 plainStage2

/-- Path-dependent prefix choreography sending a boolean flag `b`. -/
def branchPrefix : PlainChoreo Unit Unit Bool
    (Protocol.message Bool fun _ => Protocol.done) :=
  .plainSendDet Bool (fun () => ⟨true, ()⟩) fun b => .plainDone b

/-- Path-indexed suffix protocol: finishes on `true`, sends one `ZMod 17` value on `false`. -/
def branchProto : Path (Protocol.message Bool fun _ => Protocol.done) → Protocol
  | ⟨true, _⟩ => Protocol.done
  | ⟨false, _⟩ => Protocol.message (ZMod 17) fun _ => Protocol.done

/-- Path-dependent suffix choreography exercising `Choreo.bindPath` branching. -/
def branchSuffix :
    (path : Path (Protocol.message Bool fun _ => Protocol.done)) →
    Bool → PlainChoreo Unit Unit (ZMod 17) (branchProto path)
  | ⟨true, _⟩, _ => .plainDone 6
  | ⟨false, _⟩, _ =>
      .plainSendDet (ZMod 17) (fun () => ⟨15, ()⟩) fun z => .plainDone (z + 1)

def branchComposed :
    PlainChoreo Unit Unit (ZMod 17)
      (FreeM.append (Protocol.message Bool fun _ => Protocol.done) branchProto) :=
  branchPrefix.bindPath branchSuffix

/-- info: true -/
#guard_msgs in
#eval
  let p1 := Protocol.message Bool fun _ => Protocol.done
  let trT : Transcript p1 := ⟨true, ⟨⟩⟩
  let trF : Transcript p1 := ⟨false, ⟨⟩⟩
  let evT := branchComposed.eval () (Generic.Transcript.append p1 branchProto trT ⟨⟩)
  let evF := branchComposed.eval ()
    (Generic.Transcript.append p1 branchProto trF ⟨(15 : ZMod 17), ⟨⟩⟩)
  evT.1.isEmpty && (evT.2.1 == (6 : ZMod 17)) && evF.1.isEmpty && (evF.2.1 == (16 : ZMod 17))

end PlainBindTest

/-! ### 2. Multi-round oracle Sumcheck (`sumcheckNScript`) over `ZMod 17` -/

section OracleBindTest

/-- Concrete multivariate evaluation oracle on `Fin n → R`. -/
structure EvalFn (R : Type) (n : ℕ) where
  eval : (Fin n → R) → R

@[reducible]
instance (R : Type) (n : ℕ) : OracleInterface (EvalFn R n) where
  Query := Fin n → R
  spec := fun _ => R
  answer f pt := f.eval pt

/-- Oracle slot for a multivariate polynomial evaluation oracle. -/
@[reducible]
def mvSlot (R : Type) (n : ℕ) : Slot where
  X := EvalFn R n
  I := inferInstance

/-- Abstract univariate evaluation carrier over `R`. -/
structure UnivCarrier (R : Type) : Type 1 where
  U : Type
  evalAt : U → R → R

@[reducible]
def UnivCarrier.toInterface {R : Type} (C : UnivCarrier R) : OracleInterface C.U where
  Query := R
  spec := fun _ => R
  answer u r := C.evalAt u r

/-- Computable univariate polynomial carrier as a coefficient vector. -/
structure PolyVec (R : Type) (deg : ℕ) where
  coeffs : Fin (deg + 1) → R

/-- Evaluate a `PolyVec` at a point `x : R`. -/
def PolyVec.eval {R : Type} [CommSemiring R] {deg : ℕ} (p : PolyVec R deg) (x : R) : R :=
  ∑ i : Fin (deg + 1), p.coeffs i * x ^ (i : ℕ)

@[reducible]
def polyVecCarrier (R : Type) [CommSemiring R] (deg : ℕ) : UnivCarrier R where
  U := PolyVec R deg
  evalAt := PolyVec.eval

/-- Degree-1 computable polynomial `c0 + (c1 - c0) * X`. -/
def PolyVec.linear {R : Type} [CommRing R] (c0 c1 : R) : PolyVec R 1 where
  coeffs := ![c0, c1 - c0]

/-- Carrier-generic 1-round oracle Sumcheck choreography. -/
def sumcheckRoundScript {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U)
    (h_f : Handle (.base (mvSlot R n).bundle) (mvSlot R n))
    (stmt : R × List R) :
    Choreo .oracle (.base (mvSlot R n).bundle) (mvSlot R n).bundle Unit Unit (R × List R)
      (OracleProtocol.oracle C.U C.toInterface (OracleProtocol.challenge R OracleProtocol.done)) :=
  .sendOracleRaw C.U C.toInterface (fun () f => pure (roundFn f stmt.2, ())) fun h_g =>
  .challenge R fun r =>
  .finish (fwd h_f) do
    let v0 ← VProg.ask h_g 0
    let v1 ← VProg.ask h_g 1
    VProg.check "sum_eq_claim" (decide (v0 + v1 = stmt.1))
    let vr ← VProg.ask h_g r
    pure (vr, stmt.2 ++ [r])

/-- Protocol shape for `k` Sumcheck rounds over carrier `C`. -/
def sumcheckNProto (R : Type) (C : UnivCarrier R) : ℕ → OracleProtocol
  | 0 => OracleProtocol.done
  | k + 1 =>
      FreeM.append
        (OracleProtocol.oracle C.U C.toInterface (OracleProtocol.challenge R OracleProtocol.done))
        (fun _ => sumcheckNProto R C k)

/-- `k`-round Sumcheck built by recursive `Choreo.bind`. -/
def sumcheckNScript {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) :
    (k : ℕ) → R × List R →
    Choreo .oracle (.base (mvSlot R n).bundle) (mvSlot R n).bundle Unit Unit (R × List R)
      (sumcheckNProto R C k)
  | 0, stmt => .done stmt (OracleMap.id _)
  | k + 1, stmt =>
      (sumcheckRoundScript C n roundFn (OracleMap.id _) stmt).bind
        (sumcheckNScript C n roundFn k)

/-- `sumcheckRoundScript`'s projected `outputMap` is statement-free (`rfl`). -/
theorem sumcheckRound_outputMap_statementFree {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U)
    (stmt₁ stmt₂ : R × List R)
    (v : ViewTranscript (OracleProtocol.oracle C.U C.toInterface
      (OracleProtocol.challenge R OracleProtocol.done))) :
    (Choreo.oracleVerifier (sumcheckRoundScript C n roundFn (OracleMap.id _))).outputMap
      stmt₁ v =
    (Choreo.oracleVerifier (sumcheckRoundScript C n roundFn (OracleMap.id _))).outputMap
      stmt₂ v :=
  rfl

/-- One-step `sumcheckNScript (k + 1)` satisfies full `OracleVerifier.Agrees` with
`OracleVerifier.append`. -/
theorem sumcheckSucc_agrees_append {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) (k : ℕ)
    (hfree : ∀ stmt₁ stmt₂ v,
      (Choreo.oracleVerifier (sumcheckNScript C n roundFn k)).outputMap stmt₁ v =
      (Choreo.oracleVerifier (sumcheckNScript C n roundFn k)).outputMap stmt₂ v) :
    OracleVerifier.Agrees
      (Choreo.oracleVerifier (sumcheckNScript C n roundFn (k + 1)))
      ((Choreo.oracleVerifier (sumcheckRoundScript C n roundFn (OracleMap.id _))).append
        (fun _ => Choreo.oracleVerifier (sumcheckNScript C n roundFn k))
        (Choreo.OutputCompatibility.ofSuffixStatementFree
          (Choreo.oracleVerifier (sumcheckRoundScript C n roundFn (OracleMap.id _)))
          (fun _ => Choreo.oracleVerifier (sumcheckNScript C n roundFn k))
          (fun _ v =>
            (Choreo.oracleVerifier (sumcheckNScript C n roundFn k)).outputMap (0, []) v)
          (fun _ mid v => hfree mid (0, []) v))) :=
  Choreo.bind_oracleVerifier_agrees_append
    (sumcheckRoundScript C n roundFn (OracleMap.id _))
    (sumcheckNScript C n roundFn k)
    (fun v => (Choreo.oracleVerifier (sumcheckNScript C n roundFn k)).outputMap (0, []) v)
    (fun mid v => hfree mid (0, []) v)

/-- Assumption-free 2-round `sumcheckNScript 2` satisfies full `OracleVerifier.Agrees` with
`OracleVerifier.append`. -/
theorem sumcheck2_agrees_append {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) :
    OracleVerifier.Agrees
      (Choreo.oracleVerifier (sumcheckNScript C n roundFn 2))
      ((Choreo.oracleVerifier (sumcheckRoundScript C n roundFn (OracleMap.id _))).append
        (fun _ => Choreo.oracleVerifier (sumcheckNScript C n roundFn 1))
        (Choreo.OutputCompatibility.ofSuffixStatementFree
          (Choreo.oracleVerifier (sumcheckRoundScript C n roundFn (OracleMap.id _)))
          (fun _ => Choreo.oracleVerifier (sumcheckNScript C n roundFn 1))
          (fun _ v =>
            (Choreo.oracleVerifier (sumcheckNScript C n roundFn 1)).outputMap (0, []) v)
          (fun _ _ _ => rfl))) :=
  sumcheckSucc_agrees_append C n roundFn 1 (fun _ _ _ => rfl)

private def poly2 : EvalFn (ZMod 17) 2 := ⟨fun x => 1 + 2 * x 0 + 3 * x 1⟩

private def roundFn2 (f : EvalFn (ZMod 17) 2) (rs : List (ZMod 17)) : PolyVec (ZMod 17) 1 :=
  match rs with
  | [] =>
      let s0 := f.eval ![0, 0] + f.eval ![0, 1]
      let s1 := f.eval ![1, 0] + f.eval ![1, 1]
      PolyVec.linear s0 s1
  | r0 :: _ => PolyVec.linear (f.eval ![r0, 0]) (f.eval ![r0, 1])

-- Total sum over `{0, 1}^2` of `1 + 2*x0 + 3*x1` is `1 + 4 + 3 + 6 = 14`.
-- With `r0 = 2`, `r1 = 3`: round 1 polynomial at 0 is `2 + 3 = 5`, at 1 is `6 + 3 = 9` (wait:
-- `(1+0+0)+(1+0+3)=5`, `(1+2+0)+(1+2+3)=9`, sum `14`; at `r0=2`, `(5 + 4*2) = 13`).
-- Round 2 polynomial at 0 is `1+4+0=5`, at 1 is `1+4+3=8`, sum `13`; at `r1=3`, `5 + 3*3 = 14`.
/-- info: true -/
#guard_msgs in
#eval
  let ev := (sumcheckNScript (polyVecCarrier (ZMod 17) 1) 2 roundFn2 2 (14, [])).eval
    poly2
    (Generic.Transcript.append _ (fun _ => _)
      ⟨roundFn2 poly2 [], ⟨(2 : ZMod 17), ⟨⟩⟩⟩
      (Generic.Transcript.append _ (fun _ => _)
        ⟨roundFn2 poly2 [2], ⟨(3 : ZMod 17), ⟨⟩⟩⟩
        ⟨⟩))
  ev.1.all Check.holds && (ev.2.1.1 == (14 : ZMod 17)) && (ev.2.1.2 == [2, 3])

/-- info: true -/
#guard_msgs in
#eval
  let ev := (sumcheckNScript (polyVecCarrier (ZMod 17) 1) 2 roundFn2 2 (15, [])).eval
    poly2
    (Generic.Transcript.append _ (fun _ => _)
      ⟨roundFn2 poly2 [], ⟨(2 : ZMod 17), ⟨⟩⟩⟩
      (Generic.Transcript.append _ (fun _ => _)
        ⟨roundFn2 poly2 [2], ⟨(3 : ZMod 17), ⟨⟩⟩⟩
        ⟨⟩))
  ev.1 == [⟨"sum_eq_claim", false⟩, ⟨"sum_eq_claim", true⟩]

end OracleBindTest

/-! ### 3. Statement-dependent `OutputCompatibility` and `AcceptAgrees` -/

section AcceptAgreesTest

/-- Prefix oracle stage: prover publicly sends a boolean bit `b`; output statement records `b`. -/
def tagPrefix (stmt : Bool) :
    Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit Bool (OracleProtocol.message Bool fun _ => OracleProtocol.done) :=
  .send Bool (fun () _ => pure ⟨stmt, ()⟩) fun b =>
  .finish (OracleMap.id _) do
    VProg.check "tag_match" (decide (b = stmt))
    pure b

/-- Suffix oracle stage whose output bundle forwarding depends on the intermediate boolean `b`
(negating the oracle outputs when `b = false`). Hence `OutputCompatibility.ofSuffixStatementFree`
does NOT apply, but `OutputCompatibility.ofStatement` and `AcceptAgrees` do! -/
def tagSuffix (b : Bool) :
    Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17) (OracleProtocol.challenge (ZMod 17) OracleProtocol.done) :=
  .challenge (ZMod 17) fun r =>
  .finish
    (if b then OracleMap.id _
     else
       { f := fun f => ⟨fun x => -f.eval x⟩
         impl.toFun := fun q =>
           (fun r : ZMod 17 => -r) <$> liftM ((mvSlot (ZMod 17) 1).bundle.spec.query q)
         law := fun _ _ => rfl })
    (VProg.ask (c₀ := .base (mvSlot (ZMod 17) 1).bundle) (o := mvSlot (ZMod 17) 1)
      (OracleMap.id _) ![r])

/-- Unique intermediate statement predicted from `(stmt, v)`. -/
def tagCompat :
    OracleVerifier.OutputCompatibility
      (Choreo.oracleVerifier tagPrefix) (fun _ => Choreo.oracleVerifier tagSuffix) :=
  OracleVerifier.OutputCompatibility.ofStatement
    (Choreo.oracleVerifier tagPrefix) (fun _ => Choreo.oracleVerifier tagSuffix)
    (fun stmt _ => stmt)
    (fun stmt v data t ht => by
      let v₁ := (Generic.Transcript.split
        (OracleProtocol.message Bool fun _ => OracleProtocol.done)
        (fun _ => OracleProtocol.challenge (ZMod 17) OracleProtocol.done) v).1
      have hv₁ : ∃ b : Bool, v₁ = ⟨b, ⟨⟩⟩ := ⟨v₁.1, by rcases v₁ with ⟨b, ⟨⟩⟩; rfl⟩
      rcases hv₁ with ⟨b, hb⟩
      change (Choreo.oracleVerifier tagPrefix).verifyWith stmt v₁
        ((OracleVerifier.prefixRoute _).f data) = some t at ht
      rw [hb] at ht
      simp only [OracleVerifier.verifyWith, Choreo.oracleVerifier, Choreo.verifyAux,
        Choreo.verifyAuxMode, tagPrefix, VProg.run, Bind.bind, VProg.bind, VProg.check,
        Pure.pure, OptionT.run_mk] at ht
      cases hdec : decide (b = stmt)
      · simp only [hdec, Bool.false_eq_true, ↓reduceIte] at ht
        change none = some t at ht
        cases ht
      · simp only [hdec, ↓reduceIte] at ht
        change some b = some t at ht
        cases ht
        exact of_decide_eq_true hdec)

/-- Even when `outputMap` depends on the intermediate statement, `Choreo.bind` `AcceptAgrees`
with `OracleVerifier.append` and transfers both `soundness` and `rbrSoundness`. -/
theorem tagBind_soundness_iff
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles
        (FreeM.append (OracleProtocol.message Bool fun _ => OracleProtocol.done)
          fun _ => OracleProtocol.challenge (ZMod 17) OracleProtocol.done)))
    (inLang : Set (Bool × (mvSlot (ZMod 17) 1).bundle.Data))
    (outLang : Set (OracleVerifier.Output (ZMod 17) (mvSlot (ZMod 17) 1).bundle))
    (ε : ℝ≥0∞) :
    (Choreo.oracleVerifier (fun st => (tagPrefix st).bind tagSuffix)).soundness
        oracle inLang outLang ε ↔
      ((Choreo.oracleVerifier tagPrefix).append
          (fun _ => Choreo.oracleVerifier tagSuffix) tagCompat).soundness
        oracle inLang outLang ε :=
  (Choreo.bind_oracleVerifier_acceptAgrees_append tagPrefix tagSuffix tagCompat).soundness_iff
    oracle inLang outLang ε

/-- `tagPrefix.bind tagSuffix` also transfers `rbrSoundness` to `OracleVerifier.append`. -/
theorem tagBind_rbrSoundness_iff
    (inLang : Set (Bool × (mvSlot (ZMod 17) 1).bundle.Data))
    (outLang : Set (OracleVerifier.Output (ZMod 17) (mvSlot (ZMod 17) 1).bundle))
    (draw : QueryImpl (challengeSpec oracleRoles
      (FreeM.append (OracleProtocol.message Bool fun _ => OracleProtocol.done)
        fun _ => OracleProtocol.challenge (ZMod 17) OracleProtocol.done)) ProbComp)
    (ε : ChallengeNode oracleRoles
      (FreeM.append (OracleProtocol.message Bool fun _ => OracleProtocol.done)
        fun _ => OracleProtocol.challenge (ZMod 17) OracleProtocol.done) → ℝ≥0∞) :
    (Choreo.oracleVerifier (fun st => (tagPrefix st).bind tagSuffix)).rbrSoundness
        inLang outLang draw ε ↔
      ((Choreo.oracleVerifier tagPrefix).append
          (fun _ => Choreo.oracleVerifier tagSuffix) tagCompat).rbrSoundness
        inLang outLang draw ε :=
  (Choreo.bind_oracleVerifier_acceptAgrees_append tagPrefix tagSuffix tagCompat).rbrSoundness_iff
    inLang outLang draw ε

-- Rejecting tag (`b = false` for `stmt = true`): both verifiers reject (`decisionOn = none`),
-- while their raw `outputMap.f` differs (`16` vs `1` in `ZMod 17`), separating `AcceptAgrees`
-- from full `Agrees`.
/-- info: true -/
#guard_msgs in
#eval
  let p1 := OracleProtocol.message Bool fun _ => OracleProtocol.done
  let p2 := OracleProtocol.challenge (ZMod 17) OracleProtocol.done
  let Vbind := Choreo.oracleVerifier (fun st => (tagPrefix st).bind tagSuffix)
  let Vapp := (Choreo.oracleVerifier tagPrefix).append
    (fun _ => Choreo.oracleVerifier tagSuffix) tagCompat
  let f : EvalFn (ZMod 17) 1 := ⟨fun _ => 1⟩
  let tr : OracleTranscript (FreeM.append p1 fun _ => p2) :=
    Generic.Transcript.append p1 (fun _ => p2) ⟨false, ⟨⟩⟩ ⟨(0 : ZMod 17), ⟨⟩⟩
  let v := toView (FreeM.append p1 fun _ => p2) tr
  let msgs := viewMessages (FreeM.append p1 fun _ => p2) tr
  let outBind := (Vbind.outputMap true v).f (f, msgs)
  let outApp := (Vapp.outputMap true v).f (f, msgs)
  (Vbind.decisionOn (true, f) tr).isNone &&
    (Vapp.decisionOn (true, f) tr).isNone &&
    outBind.eval ![0] == (16 : ZMod 17) &&
    outApp.eval ![0] == (1 : ZMod 17)

end AcceptAgreesTest

/-! ### 4. Mixed plain-then-oracle composition via `Choreo.toOracleMode` -/

section MixedPlainOracleTest

/-- A `.plain` preprocessing stage over the input multivariate bundle: prover sends an opening
value `u : ZMod 17`, verifier samples `shift : ZMod 17`, checks `u = 0`, and passes
`(stmt.1 + shift * 0, stmt.2)` (leaving claim unchanged here) into an oracle Sumcheck round. -/
def plainPreStage (stmt : ZMod 17 × List (ZMod 17)) :
    Choreo .plain (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17 × List (ZMod 17))
      (Protocol.message (ZMod 17) fun _ => Protocol.challenge (ZMod 17) Protocol.done) :=
  .send (ZMod 17) (fun () _ => pure ⟨0, ()⟩) fun u =>
  .challenge (ZMod 17) fun shift =>
  .finish (OracleMap.id _) do
    VProg.check "u_eq_zero" (decide (u = 0))
    pure (stmt.1 + 0 * shift, stmt.2)

private def roundFn1 (f : EvalFn (ZMod 17) 1) (_ : List (ZMod 17)) : PolyVec (ZMod 17) 1 :=
  PolyVec.linear (f.eval ![0]) (f.eval ![1])

def mixedScript (stmt : ZMod 17 × List (ZMod 17)) :
    Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17 × List (ZMod 17))
      (FreeM.append
        (Protocol.toOracle
          (Protocol.message (ZMod 17) fun _ => Protocol.challenge (ZMod 17) Protocol.done))
        fun _ =>
          OracleProtocol.oracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
            (OracleProtocol.challenge (ZMod 17) OracleProtocol.done)) :=
  (plainPreStage stmt).toOracleMode.bind (sumcheckRoundScript (polyVecCarrier (ZMod 17) 1) 1
    roundFn1 (OracleMap.id _))

private def poly1 : EvalFn (ZMod 17) 1 := ⟨fun x => 3 + 5 * x 0⟩

/-- info: true -/
#guard_msgs in
#eval
  let p1 : Protocol :=
    Protocol.message (ZMod 17) fun _ => Protocol.challenge (ZMod 17) Protocol.done
  let p2 : OracleProtocol :=
    OracleProtocol.oracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
      (OracleProtocol.challenge (ZMod 17) OracleProtocol.done)
  let tr1 : OracleTranscript (Protocol.toOracle p1) := Protocol.toOracleTranscript p1
    (⟨(0 : ZMod 17), ⟨(7 : ZMod 17), ⟨⟩⟩⟩)
  let tr2 : OracleTranscript p2 := ⟨roundFn1 poly1 [], ⟨(4 : ZMod 17), ⟨⟩⟩⟩
  let ev := (mixedScript (11, [])).eval poly1
    (Generic.Transcript.append (Protocol.toOracle p1) (fun _ => p2) tr1 tr2)
  ev.1.all Check.holds && (ev.2.1.1 == (6 : ZMod 17)) && (ev.2.1.2 == [4])

end MixedPlainOracleTest

end Choreo.CompositionTests

/-! ### 5. Axiom checks -/

run_cmd do
  for decl in [``Interactive.Choreo.eval_bind,
      ``Interactive.Choreo.bind_verifier_verify_eq,
      ``Interactive.Choreo.bind_verifier_eq_append,
      ``Interactive.OracleVerifier.AcceptAgrees.toPlain_eq,
      ``Interactive.OracleVerifier.AcceptAgrees.run_eq,
      ``Interactive.OracleVerifier.AcceptAgrees.soundness_iff,
      ``Interactive.OracleVerifier.AcceptAgrees.oracleReduction_completeness_iff,
      ``Interactive.OracleVerifier.AcceptAgrees.knowledgeSoundness_iff,
      ``Interactive.OracleVerifier.AcceptAgrees.rbrSoundness_iff,
      ``Interactive.OracleVerifier.AcceptAgrees.rbrKnowledgeSoundness_iff,
      ``Interactive.Choreo.bind_oracleVerifier_acceptAgrees_append,
      ``Interactive.Choreo.bind_oracleVerifier_agrees_append,
      ``Interactive.Choreo.eval_toOracleMode,
      ``Interactive.Choreo.toOracleMode_oracleVerifier_decisionOn,
      ``Interactive.Choreo.toOracleMode_verifier_verify_eq,
      ``Choreo.CompositionTests.plainComposed_verifier_eq_append,
      ``Choreo.CompositionTests.sumcheckSucc_agrees_append,
      ``Choreo.CompositionTests.sumcheck2_agrees_append,
      ``Choreo.CompositionTests.tagBind_soundness_iff,
      ``Choreo.CompositionTests.tagBind_rbrSoundness_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
