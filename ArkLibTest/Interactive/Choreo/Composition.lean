/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Composition
import Mathlib.Data.ZMod.Basic

/-!
# Acceptance tests for `Choreo.Composition`

1. Plain-mode `Choreo.bind` and `Choreo.bindPath`: `#guard_msgs` evaluation and
   `Choreo.bind_verifier_eq_append` / `Choreo.bindPath_verifier_eq_append`.
2. Oracle-mode multi-round Sumcheck (`sumcheckNScript`) via `Choreo.bind`, `#guard_msgs` over
   `ZMod 17`, and `Choreo.bind_oracleVerifier_agrees_append` for all `k`, with the
   `OutputCompatibility` that `Choreo.oracleAccepts` gives (`OutputCompatibility.ofAccepts`).
3. Statement-dependent `OutputCompatibility`, `Choreo.bind_oracleVerifier_agrees_append`,
   `Choreo.bindPath_oracleVerifier_agrees_append`, and `OracleVerifier.Agrees` security transfer
   (`oracleVerifier_nonAdaptiveSoundness_iff`, `rbrSoundnessUsing_iff`). An `#eval` shows that
   agreeing verifiers may have different output oracles on a rejecting transcript.
4. Mixed plain-then-oracle and oracle-then-plain composition via `Choreo.toOracleMode` and
   `Choreo.bind`, with `#guard_msgs` over `ZMod 17`.
5. Axiom-cleanliness guards (`Lean.collectAxioms`).
-/

open Interactive Choreo Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace Choreo.CompositionTests

/-! ### 1. Plain-mode `Choreo.bind` test -/

section PlainBindTest

/-- Stage 1: prover sends `x : ZMod 17`, verifier challenges `c`, checks `x = claim`, outputs
`(x, c)`. -/
def plainStage1 (claim : ZMod 17) :
    PlainChoreo Unit Unit (ZMod 17 × ZMod 17)
      (ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.challenge (ZMod 17)
        ProtocolSpec.done) :=
  .plainSendDet (ZMod 17) (fun () => ⟨claim, ()⟩) fun x =>
  .challenge (ZMod 17) fun c =>
  .finish (OracleMap.id .empty) do
    VerifierComp.check "x_eq_claim" (decide (x = claim))
    pure (x, c)

/-- Stage 2: prover sends `y : ZMod 17`, verifier checks `y = mid.1 + mid.2`, outputs `y`. -/
def plainStage2 (mid : ZMod 17 × ZMod 17) :
    PlainChoreo Unit Unit (ZMod 17)
      (ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.done) :=
  .plainSendDet (ZMod 17) (fun () => ⟨mid.1 + mid.2, ()⟩) fun y =>
  .finish (OracleMap.id .empty) do
    VerifierComp.check "sum_ok" (decide (y = mid.1 + mid.2))
    pure y

def plainComposed (claim : ZMod 17) :
    PlainChoreo Unit Unit (ZMod 17)
      (FreeM.append
        (ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.challenge (ZMod 17) ProtocolSpec.done)
        fun _ => ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.done) :=
  (plainStage1 claim).bind plainStage2

/-- info: true -/
#guard_msgs in
#eval
  let ev := (plainComposed 5).eval ()
    (Generic.Transcript.append _ (fun _ => _)
      (⟨(5 : ZMod 17), ⟨(9 : ZMod 17), ⟨⟩⟩⟩)
      (⟨(14 : ZMod 17), ⟨⟩⟩))
  ev.1.all VerifierCheck.holds && (ev.2.1 == (14 : ZMod 17))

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
    Interactive.Choreo.verifier plainComposed =
      (Interactive.Choreo.verifier plainStage1).append
        (fun _ => Interactive.Choreo.verifier plainStage2) :=
  Interactive.Choreo.bind_verifier_eq_append plainStage1 plainStage2

/-- Path-dependent prefix choreography sending a boolean flag `b`. -/
def branchPrefix : PlainChoreo Unit Unit Bool
    (ProtocolSpec.message Bool fun _ => ProtocolSpec.done) :=
  .plainSendDet Bool (fun () => ⟨true, ()⟩) fun b => .plainDone b

/-- Path-indexed suffix protocol: finishes on `true`, sends one `ZMod 17` value on `false`. -/
def branchProtocolSpec : Path (ProtocolSpec.message Bool fun _ => ProtocolSpec.done) → ProtocolSpec
  | ⟨true, _⟩ => ProtocolSpec.done
  | ⟨false, _⟩ => ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.done

/-- Path-dependent suffix choreography exercising `Choreo.bindPath` branching. -/
def branchSuffix :
    (path : Path (ProtocolSpec.message Bool fun _ => ProtocolSpec.done)) →
    Bool → PlainChoreo Unit Unit (ZMod 17) (branchProtocolSpec path)
  | ⟨true, _⟩, _ => .plainDone 6
  | ⟨false, _⟩, _ =>
      .plainSendDet (ZMod 17) (fun () => ⟨15, ()⟩) fun z => .plainDone (z + 1)

def branchComposed :
    PlainChoreo Unit Unit (ZMod 17)
      (FreeM.append (ProtocolSpec.message Bool fun _ => ProtocolSpec.done) branchProtocolSpec) :=
  branchPrefix.bindPath branchSuffix

/-- info: true -/
#guard_msgs in
#eval
  let p1 := ProtocolSpec.message Bool fun _ => ProtocolSpec.done
  let trT : Transcript p1 := ⟨true, ⟨⟩⟩
  let trF : Transcript p1 := ⟨false, ⟨⟩⟩
  let evT := branchComposed.eval () (Generic.Transcript.append p1 branchProtocolSpec trT ⟨⟩)
  let evF := branchComposed.eval ()
    (Generic.Transcript.append p1 branchProtocolSpec trF ⟨(15 : ZMod 17), ⟨⟩⟩)
  evT.1.isEmpty && (evT.2.1 == (6 : ZMod 17)) && evF.1.isEmpty && (evF.2.1 == (16 : ZMod 17))

/-- Compiled plain verifier of `branchComposed` equals `Verifier.append` along
`branchProtocolSpec`. -/
theorem branchComposed_verifier_eq_append :
    Choreo.verifier (fun _ : Unit => branchComposed) =
      (Choreo.verifier (fun _ : Unit => branchPrefix)).append
        (fun path => Choreo.verifier (branchSuffix path)) :=
  Choreo.bindPath_verifier_eq_append (fun _ => branchPrefix) branchSuffix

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
def mvSlot (R : Type) (n : ℕ) : OracleSlot where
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
    (h_f : OracleHandle (.base (mvSlot R n).bundle) (mvSlot R n))
    (stmt : R × List R) :
    Interactive.Choreo .oracle (.base (mvSlot R n).bundle) (mvSlot R n).bundle Unit Unit
      (R × List R)
      (OracleProtocolSpec.oracle C.U C.toInterface
        (OracleProtocolSpec.challenge R OracleProtocolSpec.done)) :=
  .sendOracle C.U C.toInterface (fun () f => pure (roundFn f stmt.2, ())) fun h_g =>
  .challenge R fun r =>
  .finish h_f.weaken do
    let v0 ← VerifierComp.query h_g 0
    let v1 ← VerifierComp.query h_g 1
    VerifierComp.check "sum_eq_claim" (decide (v0 + v1 = stmt.1))
    let vr ← VerifierComp.query h_g r
    pure (vr, stmt.2 ++ [r])

/-- Protocol spec for `k` Sum-check rounds over carrier `C`. -/
def sumcheckNProtocolSpec (R : Type) (C : UnivCarrier R) : ℕ → OracleProtocolSpec
  | 0 => OracleProtocolSpec.done
  | k + 1 =>
      FreeM.append
        (OracleProtocolSpec.oracle C.U C.toInterface
          (OracleProtocolSpec.challenge R OracleProtocolSpec.done))
        (fun _ => sumcheckNProtocolSpec R C k)

/-- `k`-round Sumcheck built by recursive `Choreo.bind`. -/
def sumcheckNScript {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) :
    (k : ℕ) → R × List R →
    Interactive.Choreo .oracle (.base (mvSlot R n).bundle) (mvSlot R n).bundle Unit Unit
      (R × List R)
      (sumcheckNProtocolSpec R C k)
  | 0, stmt => .done stmt (OracleMap.id _)
  | k + 1, stmt =>
      (sumcheckRoundScript C n roundFn (OracleMap.id _) stmt).bind
        (sumcheckNScript C n roundFn k)

/-- The verifier of `sumcheckNScript (k + 1)` agrees with `OracleVerifier.append` of the one-round
verifier and the verifier of `sumcheckNScript k`, for every `OutputCompatibility`. -/
theorem sumcheckSucc_agrees_append {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) (k : ℕ)
    (compat : OracleVerifier.OutputCompatibility
      (Interactive.Choreo.oracleVerifier (sumcheckRoundScript C n roundFn (OracleMap.id _)))
      (fun _ => Interactive.Choreo.oracleVerifier (sumcheckNScript C n roundFn k))) :
    OracleVerifier.Agrees
      (Interactive.Choreo.oracleVerifier (sumcheckNScript C n roundFn (k + 1)))
      ((Interactive.Choreo.oracleVerifier
          (sumcheckRoundScript C n roundFn (OracleMap.id _))).append
        (fun _ => Interactive.Choreo.oracleVerifier (sumcheckNScript C n roundFn k)) compat) :=
  Interactive.Choreo.bind_oracleVerifier_agrees_append
    (sumcheckRoundScript C n roundFn (OracleMap.id _))
    (sumcheckNScript C n roundFn k) compat

/-- The verifier of the 2-round `sumcheckNScript 2` agrees with `OracleVerifier.append`, with the
compatibility certificate that the first round's `Choreo.oracleAccepts` gives
(`OutputCompatibility.ofAccepts`). -/
theorem sumcheck2_agrees_append {R : Type} [CommRing R] [DecidableEq R]
    (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) :
    OracleVerifier.Agrees
      (Interactive.Choreo.oracleVerifier (sumcheckNScript C n roundFn 2))
      ((Interactive.Choreo.oracleVerifier
          (sumcheckRoundScript C n roundFn (OracleMap.id _))).append
        (fun _ => Interactive.Choreo.oracleVerifier (sumcheckNScript C n roundFn 1))
        (OracleVerifier.OutputCompatibility.ofAccepts _ _
          (Interactive.Choreo.oracleAccepts
            (sumcheckRoundScript C n roundFn (OracleMap.id _))))) :=
  sumcheckSucc_agrees_append C n roundFn 1 _

private def poly2 : EvalFn (ZMod 17) 2 := ⟨fun x => 1 + 2 * x 0 + 3 * x 1⟩

private def roundFn2 (f : EvalFn (ZMod 17) 2) (rs : List (ZMod 17)) : PolyVec (ZMod 17) 1 :=
  match rs with
  | [] =>
      let s0 := f.eval ![0, 0] + f.eval ![0, 1]
      let s1 := f.eval ![1, 0] + f.eval ![1, 1]
      PolyVec.linear s0 s1
  | r0 :: _ => PolyVec.linear (f.eval ![r0, 0]) (f.eval ![r0, 1])

-- Total sum over `{0, 1}^2` of `1 + 2*x0 + 3*x1` is `1 + 4 + 3 + 6 = 14`.
-- Round 1 polynomial at 0 is `5`, at 1 is `9`, sum `14`; at `r0 = 2`, `5 + 4 * 2 = 13`.
-- Round 2 polynomial at 0 is `1 + 4 + 0 = 5`, at 1 is `1 + 4 + 3 = 8`, sum `13`; at `r1 = 3`,
-- `5 + 3 * 3 = 14`.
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
  ev.1.all VerifierCheck.holds && (ev.2.1.1 == (14 : ZMod 17)) && (ev.2.1.2 == [2, 3])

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

/-! ### 3. Statement-dependent `OutputCompatibility` and `Agrees` -/

section AgreesTest

/-- Prefix oracle stage: prover publicly sends a boolean bit `b`; output statement records `b`. -/
def tagPrefix (stmt : Bool) :
    Interactive.Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit Bool (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done) :=
  .send Bool (fun () _ => pure ⟨stmt, ()⟩) fun b =>
  .finish (OracleMap.id _) do
    VerifierComp.check "tag_match" (decide (b = stmt))
    pure b

/-- Suffix oracle stage whose output bundle forwarding depends on the intermediate boolean `b`
(negating the oracle outputs when `b = false`). Hence `OutputCompatibility.ofStatementFree` does
not apply, but `OutputCompatibility.ofStatement` and `Agrees` do. -/
def tagSuffix (b : Bool) :
    Interactive.Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17) (OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done) :=
  .challenge (ZMod 17) fun r =>
  .finish
    (if b then OracleMap.id _
     else
       { f := fun f => ⟨fun x => -f.eval x⟩
         impl.toFun := fun q =>
           (fun r : ZMod 17 => -r) <$> liftM ((mvSlot (ZMod 17) 1).bundle.spec.query q)
         law := fun _ _ => rfl })
    (VerifierComp.query (c₀ := .base (mvSlot (ZMod 17) 1).bundle) (o := mvSlot (ZMod 17) 1)
      (OracleMap.id _) ![r])

/-- Unique intermediate statement predicted from `(stmt, v)`. -/
def tagCompat :
    OracleVerifier.OutputCompatibility
      (Interactive.Choreo.oracleVerifier tagPrefix)
      (fun _ => Interactive.Choreo.oracleVerifier tagSuffix) :=
  OracleVerifier.OutputCompatibility.ofStatement
    (Interactive.Choreo.oracleVerifier tagPrefix)
    (fun _ => Interactive.Choreo.oracleVerifier tagSuffix)
    (fun stmt _ => stmt)
    (fun stmt v data t ht => by
      let v₁ := (Generic.Transcript.split
        (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)
        (fun _ => OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done) v).1
      have hv₁ : ∃ b : Bool, v₁ = ⟨b, ⟨⟩⟩ := ⟨v₁.1, by rcases v₁ with ⟨b, ⟨⟩⟩; rfl⟩
      rcases hv₁ with ⟨b, hb⟩
      change (Interactive.Choreo.oracleVerifier tagPrefix).verifyWith stmt v₁
        ((OracleVerifier.prefixRoute _).f data) = some t at ht
      rw [hb] at ht
      obtain ⟨hall, hout⟩ := (Interactive.Choreo.oracleVerifier_verifyWith_eq_some_iff tagPrefix
        stmt ((OracleVerifier.prefixRoute _).f data).1 ⟨b, ⟨⟩⟩ t).1 ht
      have hcheck := hall ⟨"tag_match", decide (b = stmt)⟩ (List.mem_singleton_self _)
      change b = t at hout
      exact hout ▸ of_decide_eq_true hcheck)

/-- Even when `outputMap` depends on the intermediate statement, the verifier of `Choreo.bind`
agrees with `OracleVerifier.append`. Thus `OracleVerifier.nonAdaptiveSoundnessWithOracle` transfers
for every stateful oracle, including the uniform instance `OracleVerifier.nonAdaptiveSoundness`. -/
theorem tagBind_nonAdaptiveSoundness_iff
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles
        (FreeM.append (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)
          fun _ => OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done)))
    (inLang : Set (Bool × (mvSlot (ZMod 17) 1).bundle.Data))
    (outLang : Set (OracleVerifier.Output (ZMod 17) (mvSlot (ZMod 17) 1).bundle))
    (ε : ℝ≥0∞) :
    (Interactive.Choreo.oracleVerifier
        (fun st => (tagPrefix st).bind tagSuffix)).nonAdaptiveSoundnessWithOracle
        oracle inLang outLang ε ↔
      ((Interactive.Choreo.oracleVerifier tagPrefix).append
          (fun _ => Interactive.Choreo.oracleVerifier tagSuffix)
          tagCompat).nonAdaptiveSoundnessWithOracle
        oracle inLang outLang ε :=
  (Interactive.Choreo.bind_oracleVerifier_agrees_append
    tagPrefix tagSuffix tagCompat).oracleVerifier_nonAdaptiveSoundness_iff oracle inLang outLang ε

/-- `tagPrefix.bind tagSuffix` also transfers `rbrSoundnessUsing` to `OracleVerifier.append`. -/
theorem tagBind_rbrSoundnessUsing_iff
    (inLang : Set (Bool × (mvSlot (ZMod 17) 1).bundle.Data))
    (outLang : Set (OracleVerifier.Output (ZMod 17) (mvSlot (ZMod 17) 1).bundle))
    (draw : QueryImpl (challengeSpec oracleRoles
      (FreeM.append (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)
        fun _ => OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles
      (FreeM.append (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)
        fun _ => OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done) → ℝ≥0∞) :
    (Interactive.Choreo.oracleVerifier (fun st => (tagPrefix st).bind tagSuffix)).rbrSoundnessUsing
        draw inLang outLang ε ↔
      ((Interactive.Choreo.oracleVerifier tagPrefix).append
          (fun _ => Interactive.Choreo.oracleVerifier tagSuffix) tagCompat).rbrSoundnessUsing
        draw inLang outLang ε :=
  (Interactive.Choreo.bind_oracleVerifier_agrees_append
    tagPrefix tagSuffix tagCompat).rbrSoundnessUsing_iff inLang outLang draw ε

/-- Path-indexed oracle suffix protocol: finishes on `true`, samples `ZMod 17` on `false`. -/
def tagBranchProtocolSpec :
    Path (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done) → OracleProtocolSpec
  | ⟨true, _⟩ => OracleProtocolSpec.done
  | ⟨false, _⟩ => OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done

/-- Path-dependent oracle suffix choreography exercising `Choreo.bindPath` in `.oracle` mode. -/
def tagBranchSuffix :
    (path : Path (OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done)) →
    Bool →
    Interactive.Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17) (tagBranchProtocolSpec path)
  | ⟨true, _⟩, b => .finish (OracleMap.id _) (pure (if b then 1 else 0))
  | ⟨false, _⟩, b =>
      .challenge (ZMod 17) fun r => .finish (OracleMap.id _) (pure (if b then r else 0))

/-- Path-dependent oracle `Choreo.bindPath` agrees with `OracleVerifier.append`, with the
compatibility certificate that `Choreo.oracleAccepts tagPrefix` gives
(`OutputCompatibility.ofAccepts`). -/
theorem tagBranch_agrees_append :
    OracleVerifier.Agrees
      (Interactive.Choreo.oracleVerifier (fun st => (tagPrefix st).bindPath tagBranchSuffix))
      ((Interactive.Choreo.oracleVerifier tagPrefix).append
        (fun path => Interactive.Choreo.oracleVerifier (tagBranchSuffix path))
        (OracleVerifier.OutputCompatibility.ofAccepts _ _
          (Interactive.Choreo.oracleAccepts tagPrefix))) :=
  Interactive.Choreo.bindPath_oracleVerifier_agrees_append tagPrefix tagBranchSuffix _

-- Rejecting tag (`b = false` for `stmt = true`): both verifiers reject (`decisionOn = none`),
-- while their raw `outputMap.f` differs (`16` vs `1` in `ZMod 17`). Agreement does not constrain
-- the output oracles on a rejecting transcript.
/-- info: true -/
#guard_msgs in
#eval
  let p1 := OracleProtocolSpec.message Bool fun _ => OracleProtocolSpec.done
  let p2 := OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done
  let Vbind := Interactive.Choreo.oracleVerifier (fun st => (tagPrefix st).bind tagSuffix)
  let Vapp := (Interactive.Choreo.oracleVerifier tagPrefix).append
    (fun _ => Interactive.Choreo.oracleVerifier tagSuffix) tagCompat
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

end AgreesTest

/-! ### 4. Mixed plain-then-oracle composition via `Choreo.toOracleMode` -/

section MixedPlainOracleTest

/-- A `.plain` preprocessing stage over the input multivariate bundle: prover sends an opening
value `u : ZMod 17`, verifier samples `shift : ZMod 17`, checks `u = 0`, and passes
`(stmt.1 + 0 * shift, stmt.2)` into an oracle Sumcheck round. -/
def plainPreStage (stmt : ZMod 17 × List (ZMod 17)) :
    Interactive.Choreo .plain (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17 × List (ZMod 17))
      (ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.challenge (ZMod 17)
        ProtocolSpec.done) :=
  .send (ZMod 17) (fun () _ => pure ⟨0, ()⟩) fun u =>
  .challenge (ZMod 17) fun shift =>
  .finish (OracleMap.id _) do
    VerifierComp.check "u_eq_zero" (decide (u = 0))
    pure (stmt.1 + 0 * shift, stmt.2)

private def roundFn1 (f : EvalFn (ZMod 17) 1) (_ : List (ZMod 17)) : PolyVec (ZMod 17) 1 :=
  PolyVec.linear (f.eval ![0]) (f.eval ![1])

def mixedScript (stmt : ZMod 17 × List (ZMod 17)) :
    Interactive.Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17 × List (ZMod 17))
      (FreeM.append
        (ProtocolSpec.toOracle
          (ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.challenge (ZMod 17)
            ProtocolSpec.done))
        fun _ =>
          OracleProtocolSpec.oracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
            (OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done)) :=
  (plainPreStage stmt).toOracleMode.bind (sumcheckRoundScript (polyVecCarrier (ZMod 17) 1) 1
    roundFn1 (OracleMap.id _))

private def poly1 : EvalFn (ZMod 17) 1 := ⟨fun x => 3 + 5 * x 0⟩

/-- info: true -/
#guard_msgs in
#eval
  let p1 : ProtocolSpec :=
    ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.challenge (ZMod 17) ProtocolSpec.done
  let p2 : OracleProtocolSpec :=
    OracleProtocolSpec.oracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
      (OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done)
  let tr1 : OracleTranscript (ProtocolSpec.toOracle p1) := ProtocolSpec.toOracleTranscript p1
    (⟨(0 : ZMod 17), ⟨(7 : ZMod 17), ⟨⟩⟩⟩)
  let tr2 : OracleTranscript p2 := ⟨roundFn1 poly1 [], ⟨(4 : ZMod 17), ⟨⟩⟩⟩
  let ev := (mixedScript (11, [])).eval poly1
    (Generic.Transcript.append (ProtocolSpec.toOracle p1) (fun _ => p2) tr1 tr2)
  ev.1.all VerifierCheck.holds && (ev.2.1.1 == (6 : ZMod 17)) && (ev.2.1.2 == [4])

/-- A `.plain` postprocessing stage lifted into `.oracle` mode for oracle-then-plain
composition. -/
def plainPostStage (mid : ZMod 17 × List (ZMod 17)) :
    Interactive.Choreo .plain (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17) (ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.done) :=
  .send (ZMod 17) (fun () _ => pure ⟨mid.1 + 1, ()⟩) fun z =>
  .finish (OracleMap.id _) do
    VerifierComp.check "z_eq_succ" (decide (z = mid.1 + 1))
    pure z

def mixedOracleThenPlain (stmt : ZMod 17 × List (ZMod 17)) :
    Interactive.Choreo .oracle (.base (mvSlot (ZMod 17) 1).bundle) (mvSlot (ZMod 17) 1).bundle
      Unit Unit (ZMod 17)
      (FreeM.append
        (OracleProtocolSpec.oracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
          (OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done))
        fun _ => ProtocolSpec.toOracle (ProtocolSpec.message (ZMod 17) fun _ =>
          ProtocolSpec.done)) :=
  (sumcheckRoundScript (polyVecCarrier (ZMod 17) 1) 1 roundFn1 (OracleMap.id _) stmt).bind
    fun mid => (plainPostStage mid).toOracleMode

/-- info: true -/
#guard_msgs in
#eval
  let p1 : OracleProtocolSpec :=
    OracleProtocolSpec.oracle (PolyVec (ZMod 17) 1) (polyVecCarrier (ZMod 17) 1).toInterface
      (OracleProtocolSpec.challenge (ZMod 17) OracleProtocolSpec.done)
  let p2 : ProtocolSpec := ProtocolSpec.message (ZMod 17) fun _ => ProtocolSpec.done
  let tr1 : OracleTranscript p1 := ⟨roundFn1 poly1 [], ⟨(4 : ZMod 17), ⟨⟩⟩⟩
  let tr2 : OracleTranscript (ProtocolSpec.toOracle p2) :=
    ProtocolSpec.toOracleTranscript p2 ⟨(7 : ZMod 17), ⟨⟩⟩
  let ev := (mixedOracleThenPlain (11, [])).eval poly1
    (Generic.Transcript.append p1 (fun _ => ProtocolSpec.toOracle p2) tr1 tr2)
  ev.1.all VerifierCheck.holds && (ev.2.1 == (7 : ZMod 17))

end MixedPlainOracleTest

end Choreo.CompositionTests

/-! ### 5. Axiom checks -/

run_cmd do
  for decl in [``Interactive.Choreo.eval_bindPath,
      ``Interactive.Choreo.eval_bind,
      ``Interactive.Choreo.bindPath_verifier_verify_eq,
      ``Interactive.Choreo.bindPath_verifier_eq_append,
      ``Interactive.Choreo.bind_verifier_verify_eq,
      ``Interactive.Choreo.bind_verifier_eq_append,
      ``Interactive.OracleVerifier.Agrees.of_verifyWith,
      ``Interactive.OracleVerifier.Agrees.toPlain_eq,
      ``Interactive.OracleVerifier.Agrees.iff_toPlain_eq,
      ``Interactive.OracleVerifier.Agrees.run_eq,
      ``Interactive.OracleVerifier.Agrees.oracleVerifier_nonAdaptiveSoundness_iff,
      ``Interactive.OracleVerifier.Agrees.nonAdaptiveSoundness_iff,
      ``Interactive.OracleVerifier.Agrees.completeness_iff,
      ``Interactive.OracleVerifier.Agrees.oracleReduction_completeness_iff,
      ``Interactive.OracleVerifier.Agrees.nonAdaptiveKnowledgeSoundness_iff,
      ``Interactive.OracleVerifier.Agrees.rbrSoundnessUsing_iff,
      ``Interactive.OracleVerifier.Agrees.rbrKnowledgeSoundnessUsing_iff,
      ``Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing_cast,
      ``Interactive.OracleVerifier.suffixRoute_viewMessages,
      ``Interactive.ProtocolSpec.toOracle,
      ``Interactive.ProtocolSpec.toPlain_toOracle,
      ``Interactive.Choreo.bindPath_oracleVerifier_agrees_append,
      ``Interactive.Choreo.bind_oracleVerifier_agrees_append,
      ``Interactive.Choreo.eval_toOracleMode,
      ``Interactive.Choreo.toOracleMode_oracleVerifier_verifyWith,
      ``Interactive.Choreo.toOracleMode_oracleVerifier_decisionOn,
      ``Choreo.CompositionTests.plainComposed_verifier_eq_append,
      ``Choreo.CompositionTests.branchComposed_verifier_eq_append,
      ``Choreo.CompositionTests.sumcheckSucc_agrees_append,
      ``Choreo.CompositionTests.sumcheck2_agrees_append,
      ``Choreo.CompositionTests.tagBind_nonAdaptiveSoundness_iff,
      ``Choreo.CompositionTests.tagBind_rbrSoundnessUsing_iff,
      ``Choreo.CompositionTests.tagBranch_agrees_append] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
