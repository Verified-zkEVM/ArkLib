/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Spartan.FiatShamir
import ArkLib.ProofSystem.Spartan.Security
import ArkLibTest.ProofSystem.Spartan.FirstSumcheck

/-!
# Spartan as one protocol block, on four constraints

These checks run `Spartan.spartan` over `ZMod 17` on the instance of
`ArkLibTest/ProofSystem/Spartan/FirstSumcheck.lean`: four constraints, `ℓ_m = ℓ_n = 2`,
`ℓ_w = 1`, the public input `x = (2, 6)`, the satisfying witness `w = (3, 9)` and the witness
`(3, 8)`, which fails rows `0`, `2` and `3`. The challenges are fixed: `τ = (3, 5)`, the row
challenges `2` and `7`, the coefficients `ρ = (2, 3, 5)` and the column challenges `4` and `7`.

* **The honest run.** With the satisfying witness, the verifier makes six checks, in the order of
  the paper: `"sum"` twice for the first Sum-check, `"row values"`, `"sum"` twice for the second
  Sum-check and `"final"`. All of them hold, and the verifier accepts.
* **The failing witness.** With the witness `(3, 8)`, the honest prover's first round message
  sums to `∑_y eq(τ, y) G(y) = 16` over the cube, not to the claimed `0`. The first `"sum"` check
  fails and the verifier rejects. A separate check shows that the witness violates R1CS for the
  matrices of the instance.
* **The extractor.** `Spartan.spartanExtract` returns `(3, 9)` on the honest run and `(3, 8)` on
  the run with the failing witness: two different oracle payloads give two different
  extractions. The straight-line extractor `Spartan.spartanStraightLineExtractor` returns the
  same tables. `unitDecoder` is an output decoder that returns an output witness on every
  accepted run. The state-restoration extractor `Spartan.spartanSRExtractor` returns the same
  tables from the completed plain views of the two runs. The Fiat–Shamir extractor
  `Spartan.spartanFiatShamirExtractor` returns the table of the honest run when the verifier log
  reconstructs its view, and fails on the empty verifier log.
* **The expansion.** `rfl` checks the expansion of `spartan` into `Choreo.bind` of the stages.
* **The security theorems.** The examples instantiate the security theorems at this instance.
  The knowledge-soundness example uses `unitDecoder` at the error `13 / 17`, which is below `1`.
  The largest node error is `3 / 17`, so the state-restoration error `Spartan.spartanSRError` is
  at most `3 / 17 + 13 / 17 = 16 / 17` at query budget `1`, which is below `1`. The examples at
  query budget `1` have this error; the Fiat–Shamir form with one extractor has the error
  `spartanSRError F pp`. Over `ZMod 17` the uniform form has the error `(Q + 6) * 3 / 17`, which is
  above `1`, so the uniform examples run over `ZMod 19`, where the error `(Q + 6) * 3 / 19` is
  `18 / 19` at query budget `0`.
  A check with `Lean.collectAxioms` confirms that the round-by-round knowledge soundness theorem,
  the extractor theorem, the knowledge soundness theorem, the node-error bound, the challenge
  count, the bounds of the state-restoration error, the results of the extractors and the
  state-restoration and Fiat–Shamir theorems use no axiom beyond `propext`, `Classical.choice` and
  `Quot.sound`.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Spartan.SpartanTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck
  Sumcheck.Summand
open Spartan.FirstSumcheckTest (F pp M x good bad)

/-- The uniform sampler of `ZMod 17`, the one of `Fin 17`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

/-! ### Challenge handlers -/

/-- The handler of a node that sends the oracle `X` and then stops. It has no challenge. -/
def oracleNoChallenge {X : Type} {I : OracleInterface X}
    (c : ChallengeNode oracleRoles (OracleProtocolSpec.oracle X I OracleProtocolSpec.done)) :
    Id (challengeSpec oracleRoles (OracleProtocolSpec.oracle X I OracleProtocolSpec.done) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The handler of a node that sends the message `X` and then stops. It has no challenge. -/
def messageNoChallenge {X : Type}
    (c : ChallengeNode oracleRoles (OracleProtocolSpec.message X fun _ =>
      OracleProtocolSpec.done)) :
    Id (challengeSpec oracleRoles
      (OracleProtocolSpec.message X fun _ => OracleProtocolSpec.done) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The handler of one challenge `C`, which answers `a`. -/
def challengeAnswer {C : Type} (a : C)
    (c : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :
    Id (challengeSpec oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure a
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The handler of one Sum-check round with degree bound `deg`, which answers `r`. -/
def roundChallenge {deg : ℕ} (r : F) (c : ChallengeNode oracleRoles (roundProtocolSpec F deg)) :
    Id (challengeSpec oracleRoles (roundProtocolSpec F deg) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The handler of two Sum-check rounds with degree bound `deg`, which answers `r₁` and then
`r₂`. -/
def sumcheckChallenges (deg : ℕ) (r₁ r₂ : F) :
    (c : ChallengeNode oracleRoles (sumcheckProtocolSpec F deg 2)) →
      Id (challengeSpec oracleRoles (sumcheckProtocolSpec F deg 2) c) :=
  combineDraw oracleRoles (roundProtocolSpec F deg) _ (roundChallenge r₁) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F deg) _ (roundChallenge r₂) fun _ c => nomatch c.val

/-- The handler of the whole of Spartan: no challenge for the witness, `τ = (3, 5)`, the row
challenges `2` and `7`, no challenge for the row values, `ρ = (2, 3, 5)`, and the column
challenges `4` and `7`. -/
def challenges : QueryImpl (challengeSpec oracleRoles (spartanProtocolSpec F pp)) Id where
  toFun :=
    combineDraw oracleRoles
      (OracleProtocolSpec.oracle (R1CS.Witness F pp.toSizeR1CS) (witnessInterface F pp)
        OracleProtocolSpec.done) _ oracleNoChallenge fun _ =>
    combineDraw oracleRoles (eqPointProtocolSpec F 2) _ (challengeAnswer ![3, 5]) fun _ =>
    combineDraw oracleRoles (sumcheckProtocolSpec F (2 + 1) 2) _ (sumcheckChallenges (2 + 1) 2 7)
      fun _ =>
    combineDraw oracleRoles (rowValuesProtocolSpec F) _ messageNoChallenge fun _ =>
    combineDraw oracleRoles (batchProtocolSpec F) _ (challengeAnswer (matrixValues 2 3 5)) fun _ =>
    combineDraw oracleRoles (checkedSumcheckProtocolSpec F 2 2) _
      (combineDraw oracleRoles (sumcheckProtocolSpec F 2 2) _ (sumcheckChallenges 2 4 7)
        fun _ c => c.val.elim)
      fun _ c => c.val.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of Spartan with the witness `w` against its verifier, on the public
input `x` and the tables of the matrices `M`. -/
def run (w : R1CS.Witness F pp.toSizeR1CS) :
    Outcome oracleRoles (spartanProtocolSpec F pp)
      (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
      (OracleVerifier.Output Unit OracleBundle.empty) :=
  simulateQ (coins + challenges)
    ((Choreo.oracleReduction (spartan F pp)).runOutcome x (encodeMatrices M) w)

/-- The checks of the verifier on the transcript of the run with the witness `w`, as pairs of
name and verdict. -/
def checks (w : R1CS.Witness F pp.toSizeR1CS) : List (String × Bool) :=
  ((spartan F pp x).eval (encodeMatrices M) (run w).1).1.map fun c => (c.name, c.holds)

/-! ### The honest run and the failing witness -/

-- With the satisfying witness, the verifier makes the six checks of the paper, in order, and all
-- of them hold. The verifier accepts.
/-- info: true -/
#guard_msgs in
#eval checks good == [("sum", true), ("sum", true), ("row values", true), ("sum", true),
    ("sum", true), ("final", true)] && (run good).2.2.isSome

-- With the witness `(3, 8)`, the first `"sum"` check fails, and the verifier rejects.
/-- info: true -/
#guard_msgs in
#eval (checks bad).head? == some ("sum", false) && (run bad).2.2.isNone

/-- The witness `(3, 8)` violates R1CS for the matrices of the instance. -/
example : ¬ r1csRelation F pp (x, encodeMatrices M) bad := by
  rw [r1csRelation_encodeMatrices]
  decide

/-- The satisfying witness is in the input relation. -/
example : r1csRelation F pp (x, encodeMatrices M) good := by
  rw [r1csRelation_encodeMatrices]
  decide

/-! ### The extractor -/

-- The extractor reads the witness table from the first message of each run. The two runs send
-- different tables, `(3, 9)` and `(3, 8)`, and the extractor returns them.
/-- info: ([3, 9], [3, 8]) -/
#guard_msgs in
#eval (List.ofFn (spartanExtract (run good).1 : Fin 2 → F),
  List.ofFn (spartanExtract (run bad).1 : Fin 2 → F))

-- The two extractions are the two sent witnesses, and they differ.
/-- info: true -/
#guard_msgs in
#eval decide (spartanExtract (run good).1 = good ∧ spartanExtract (run bad).1 = bad ∧
  spartanExtract (run good).1 ≠ spartanExtract (run bad).1)

/-- The output of the honest prover: its output claim and the output witness `()`. -/
abbrev ProverOut : OracleTranscript (spartanProtocolSpec F pp) → Type :=
  fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit

/-- **A total output decoder.** It reads the prover's claim from its output, returns the output
witness `()` on every accepted run, and passes `()` to the extractor. With this decoder the game
calls the extractor on every accepting run. -/
def unitDecoder : Extractor.OutputDecoder (roles := oracleRoles)
    (protocol := spartanProtocolSpec F pp)
    (ProverOut := ProverOut) (WitOut := fun _ => Unit)
    (OracleVerifier.Output Unit OracleBundle.empty) Unit where
  claim _ out := some out.1
  witness _ _ _ := some ()
  convert _ _ _ := ()

/-- Run the straight-line extractor of Spartan on the instance and the transcript of the run
with the witness `w`. It draws no coins, and the handler `coins` is never asked. -/
def straightLineExtract (w : R1CS.Witness F pp.toSizeR1CS) : Option (List F) :=
  (simulateQ coins (spartanStraightLineExtractor F pp (WitOut := fun _ => Unit)
    (x, encodeMatrices M) (run w).1 ()).run).map fun z => List.ofFn (z : Fin 2 → F)

-- The straight-line extractor returns the table of the first message on both runs: `(3, 9)` on
-- the honest run and `(3, 8)` on the run with the failing witness.
/-- info: (some [3, 9], some [3, 8]) -/
#guard_msgs in
#eval (straightLineExtract good, straightLineExtract bad)

/-- Run the state-restoration extractor of Spartan on the instance and the completed plain view
of the run with the witness `w`, with empty logs. The handler fails on every query, so the outer
`some` shows that the extractor makes none. -/
def srExtract (w : R1CS.Witness F pp.toSizeR1CS) : Option (Option (List F)) :=
  let tr := (spartanProtocolSpec F pp).toPlainTranscript (run w).1
  (simulateQ (⟨fun _ => none⟩ : QueryImpl (unifSpec + (spartanAmbient +
      keyedChallengeSpec (ExtractInput F pp) (spartanProtocolSpec F pp).toPlain)) Option)
    ((spartanSRExtractor F pp (WitOut := fun _ _ => Unit)).extract (x, encodeMatrices M) tr.path
      ⟨tr, rfl⟩ () [] []).run).map (Option.map fun z => List.ofFn (z : Fin 2 → F))

-- The state-restoration extractor returns the table of the first message on both completed plain
-- views, without queries: `(3, 9)` on the honest run and `(3, 8)` on the run with the failing
-- witness.
/-- info: (some (some [3, 9]), some (some [3, 8])) -/
#guard_msgs in
#eval (srExtract good, srExtract bad)

/-! ### The expansion -/

example : spartan F pp = fun x =>
    (Choreo.attachWitness (witnessInterface F pp) x).bind (spartanAfterWitness F pp) :=
  rfl

example : spartanAfterWitness F pp = fun x =>
    ((residualSummand F pp).drawEqPoint 2 Unit x).bind fun c =>
      ((residualSummand F pp).eqWeighted.sumcheck ![0, 1] 2 Unit c).bind fun c =>
        (rowValues F pp c).bind fun c =>
          (batch F pp c).bind
            ((batchedSummand F pp).checkedSumcheck ![0, 1] (batchedFinalEval F pp) 2) :=
  rfl

/-! ### The security theorems -/

example : Choreo.PerfectlyComplete (spartan F pp) {q | r1csRelation F pp q.1 q.2} Set.univ :=
  spartan_perfectlyComplete F pp

example : ∃ E : KnowledgeStateFunction oracleRoles (spartanProtocolSpec F pp)
      (R1CS.Statement F pp.toSizeR1CS × (matrixOracle F pp pp.ℓ_m).Data) (fun _ _ => Unit)
      (fun _ => R1CS.Witness F pp.toSizeR1CS) (r1csRelation F pp)
      (fun stmt tr _ => (Choreo.oracleVerifier (spartan F pp)).validAcceptance stmt tr
        {out | out ∈ Set.univ}),
    E.LocallyBounded ⟨Choreo.uniformDraw (spartanProtocolSpec F pp)⟩ (spartanError F pp) ∧
    ∀ stmt tr, E.extractAlong stmt tr () = some (spartanExtract tr) :=
  spartan_extractAlong F pp

example : (Choreo.oracleVerifier (spartan F pp)).rbrKnowledgeSoundness (r1csRelation F pp)
    (fun _ _ out (_ : Unit) => out ∈ Set.univ)
    (spartanError F pp) :=
  spartan_rbrKnowledgeSoundness F pp

example : (Choreo.oracleVerifier (spartan F pp)).nonAdaptiveSoundness
    (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec F pp)⟩)
    {q | ∃ w, r1csRelation F pp q w} Set.univ
    (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  spartan_nonAdaptiveSoundness F pp

/-- At this instance the soundness error is `(4 · 2 + 2 · 2 + 1) / 17 = 13 / 17`. -/
theorem error_eq :
    (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) = 13 / 17 := by
  rw [ZMod.card, ENNReal.coe_div (by norm_num)]
  norm_num

/-- The error `13 / 17` is below `1`. -/
example : (13 / 17 : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- **Knowledge soundness at this instance**, with the total decoder `unitDecoder`, the
straight-line extractor and error `13 / 17`. The runs in which the verifier accepts and the
first-message table fails R1CS for the instance have probability at most `13 / 17`. -/
example : (Choreo.oracleVerifier (spartan F pp)).nonAdaptiveKnowledgeSoundnessWith
    (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec F pp)⟩)
    {q | r1csRelation F pp q.1 q.2} Set.univ unitDecoder (spartanStraightLineExtractor F pp)
    (13 / 17) := by
  rw [← error_eq]
  exact spartan_nonAdaptiveKnowledgeSoundness F pp unitDecoder

/-! ### State restoration and Fiat–Shamir -/

section Transfers

/-- Equality of the input claims, for proofs only. The Fiat–Shamir cache keys its entries by
input claim and challenge node. -/
noncomputable local instance : DecidableEq (ExtractInput F pp) := Classical.decEq _

/-- Equality of the plain challenge nodes, for proofs only. -/
noncomputable local instance :
    DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec F pp).toPlain) :=
  Classical.decEq _

/-- At this instance the node bound is `max 2 3 / 17 = 3 / 17`, the error of the challenges of
the first Sum-check. -/
theorem nodeError_eq :
    ((((max pp.ℓ_m 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) = 3 / 17 := by
  rw [show max pp.ℓ_m 3 = 3 from rfl, ZMod.card, ENNReal.coe_div (by norm_num)]
  norm_num

/-- The challenge node of the first round of the first Sum-check after the round message `0`. The
oracle message of step 1 and the challenge `τ` have one branch each. -/
def firstSumcheckNode : ChallengeNode oracleRoles (spartanProtocolSpec F pp) :=
  ⟨Sum.inr ⟨(), Sum.inr ⟨(), Sum.inr ⟨Impl.Representation.Message.ofFn fun _ => 0,
    Sum.inl PUnit.unit⟩⟩⟩, rfl⟩

/-- At this instance the node bound `3 / 17` is the largest node error: `firstSumcheckNode` has
error `3 / 17`. -/
example : ⨆ c, spartanError F pp c = 3 / 17 := by
  refine le_antisymm (iSup_le fun c => (spartanError_le F pp c).trans_eq nodeError_eq) ?_
  refine le_iSup_of_le firstSumcheckNode (le_of_eq ?_)
  rw [show spartanError F pp firstSumcheckNode =
      ((((2 + 1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) from rfl, ZMod.card,
    ENNReal.coe_div (by norm_num)]
  norm_num

/-- At this instance every path meets `2 + 2 + 2 = 6` challenges: `τ`, `ρ` and two in each
Sum-check. -/
example : spartanChallenges pp = 6 := rfl

/-- At query budget `1` the state-restoration error is at most `3 / 17 + 13 / 17 = 16 / 17`, by
the closed bound `spartanSRError_le`. -/
theorem srError_one_le : spartanSRError F pp 1 ≤ 16 / 17 := by
  refine (spartanSRError_le F pp 1).trans_eq ?_
  rw [nodeError_eq, error_eq, Nat.cast_one, one_mul, ENNReal.div_add_div_same]
  norm_num

/-- The state-restoration error at query budget `1` is below `1`. -/
example : spartanSRError F pp 1 < 1 := by
  refine srError_one_le.trans_lt ?_
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- With no queries the state-restoration error is at most the path bound `13 / 17`. -/
example : spartanSRError F pp 0 ≤ 13 / 17 :=
  (spartanSRError_zero_le F pp).trans_eq error_eq

/-- The completed plain view of the honest run. -/
abbrev honestView : Transcript (spartanProtocolSpec F pp).toPlain :=
  (spartanProtocolSpec F pp).toPlainTranscript (run good).1

/-- With a verifier log that reconstructs the completed plain view of the honest run, the
Fiat–Shamir extractor returns the table of the first message of that run, `(3, 9)` by the
evaluations above. The example is conditional on the hypothesis `h` that the log reconstructs the
view: it does not construct such a log. -/
example (proverLog verifyLog : QueryLog (spartanAmbient +
      keyedChallengeSpec (ExtractInput F pp) (spartanProtocolSpec F pp).toPlain))
    (h : completeFromLog (x, encodeMatrices M) honestView.path verifyLog =
      some ⟨honestView, rfl⟩) :
    (spartanFiatShamirExtractor F pp (WitOut := fun _ => Unit) (x, encodeMatrices M)
      ⟨honestView.path, ()⟩ () proverLog verifyLog).run =
      pure (some (spartanExtract (run good).1)) := by
  rw [run_spartanFiatShamirExtractor F pp _ _ _ _ _ _ h,
    OracleProtocolSpec.ofPlainTranscript_toPlainTranscript]

/-- The empty verifier log has no entry for the challenge `τ`, so the Fiat–Shamir extractor fails
on the path of the honest run. -/
example (proverLog : QueryLog (spartanAmbient +
      keyedChallengeSpec (ExtractInput F pp) (spartanProtocolSpec F pp).toPlain)) :
    spartanFiatShamirExtractor F pp (WitOut := fun _ => Unit) (x, encodeMatrices M)
      ⟨honestView.path, ()⟩ () proverLog [] = failure :=
  spartanFiatShamirExtractor_missing F pp (WitOut := fun _ => Unit) _ _ () proverLog [] rfl

/-- **State-restoration knowledge soundness at this instance**, over the empty world, at query
budget `1`, with every keyed challenge query counted, the extractor `spartanSRExtractor`, the
output relation `Set.univ` and error `16 / 17`. The output witness types and readers are
arbitrary. -/
example {DecodedWit : Type}
    {Payload WitOut : ExtractInput F pp → PFunctor.FreeM.Path (spartanProtocolSpec F pp).toPlain →
      Type}
    {statement : SROutcome spartanAmbient (ExtractInput F pp) (spartanProtocolSpec F pp).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (spartanProtocolSpec F pp).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, ExtractOutput → DecodedWit → WitOut stmt path} :
    (Choreo.oracleVerifier (spartan F pp)).toPlain.srKnowledgeSoundnessWith (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | r1csRelation F pp q.1 q.2}
      Set.univ statement witness readWitness (spartanSRExtractor F pp) 1 (16 / 17) :=
  (Choreo.oracleVerifier (spartan F pp)).toPlain.srKnowledgeSoundnessWith_mono _ _
    (spartan_srKnowledgeSoundnessWith F pp _ 1 fun _ => trivial) le_rfl srError_one_le

/-- **Fiat–Shamir knowledge soundness at this instance**, over the empty world and the cache of
the keyed challenge oracle, at query budget `1`, with every keyed challenge query counted, the
extractor `spartanFiatShamirExtractor`, an arbitrary output decoder `dec`, the output relation
`Set.univ` and error `16 / 17`. -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (spartanProtocolSpec F pp).toPlain)) → Type}
    (dec : ExtractInput F pp → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (spartanProtocolSpec F pp).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundnessWith (Choreo.oracleVerifier (spartan F pp)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | r1csRelation F pp q.1 q.2} Set.univ 1 dec (spartanFiatShamirExtractor F pp)
      (16 / 17) := fun adv =>
  have h := spartan_fiatShamir_knowledgeSoundnessWith F pp _ dec (fun _ => trivial) 1 adv
  ⟨h.1, h.2.1, h.2.2.trans srError_one_le⟩

/-- **State-restoration knowledge soundness at this instance**, in the form with one extractor:
over the empty world, at query budget `1`, with every keyed challenge query counted, the trivial
read of output witnesses, the output relation `Set.univ` and error `16 / 17`. -/
example {DecodedWit : Type}
    {Payload : ExtractInput F pp → PFunctor.FreeM.Path (spartanProtocolSpec F pp).toPlain → Type}
    {statement : SROutcome spartanAmbient (ExtractInput F pp) (spartanProtocolSpec F pp).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (spartanProtocolSpec F pp).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit} :
    (Choreo.oracleVerifier (spartan F pp)).toPlain.srKnowledgeSoundness (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | r1csRelation F pp q.1 q.2}
      (Set.univ : Set (ExtractOutput × DecodedWit)) statement witness (fun _ _ _ _ => ()) 1
      (16 / 17) :=
  (Choreo.oracleVerifier (spartan F pp)).toPlain.srKnowledgeSoundness_mono _ _
    (spartan_srKnowledgeSoundness F pp _ 1 fun _ => trivial) le_rfl srError_one_le

/-- **Fiat–Shamir knowledge soundness at this instance**, in the form with one extractor: over the
empty world and the cache of the keyed challenge oracle, with every keyed challenge query counted,
an arbitrary output decoder `dec`, the output relation `Set.univ` and error `spartanSRError F pp Q`
at every query budget `Q`, which is at most `16 / 17` at budget `1` (`srError_one_le`). -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (spartanProtocolSpec F pp).toPlain)) → Type}
    (dec : ExtractInput F pp → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (spartanProtocolSpec F pp).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (spartan F pp)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | r1csRelation F pp q.1 q.2} Set.univ dec (spartanSRError F pp) :=
  spartan_fiatShamir_knowledgeSoundness F pp _ dec fun _ => trivial

/-! #### The uniform bound over `ZMod 19`

Over `ZMod 17` the uniform error `(Q + 6) * 3 / 17` is above `1` at every budget. Over `ZMod 19`
it is `18 / 19` at query budget `0`. -/

/-- The field of the uniform examples, `ZMod 19`. -/
abbrev F19 := ZMod 19

/-- `19` is prime. -/
instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 19`, the one of `Fin 19`. -/
instance : SampleableType F19 := inferInstanceAs (SampleableType (Fin 19))

/-- Equality of the input claims over `ZMod 19`, for proofs only. -/
noncomputable local instance : DecidableEq (ExtractInput F19 pp) := Classical.decEq _

/-- Equality of the plain challenge nodes over `ZMod 19`, for proofs only. -/
noncomputable local instance :
    DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec F19 pp).toPlain) :=
  Classical.decEq _

/-- Over `ZMod 19` the node bound is `max 2 3 / 19 = 3 / 19`. -/
theorem nodeError19_eq :
    ((((max pp.ℓ_m 3 : ℕ) : ℝ≥0) / Fintype.card F19 : ℝ≥0) : ℝ≥0∞) = 3 / 19 := by
  rw [show max pp.ℓ_m 3 = 3 from rfl, ZMod.card, ENNReal.coe_div (by norm_num)]
  norm_num

/-- At query budget `0` the uniform error over `ZMod 19` is `(0 + 6) * 3 / 19 = 18 / 19`. -/
theorem uniformError19_zero_eq :
    ((0 + spartanChallenges pp : ℕ) : ℝ≥0∞) * (3 / 19) = 18 / 19 := by
  rw [show 0 + spartanChallenges pp = 6 from rfl, ← mul_div_assoc]
  norm_num

/-- The uniform error `18 / 19` at query budget `0` is below `1`. -/
example : ((0 + spartanChallenges pp : ℕ) : ℝ≥0∞) * (3 / 19) < 1 := by
  rw [uniformError19_zero_eq, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- **Fiat–Shamir knowledge soundness over `ZMod 19` with the uniform node bound** `3 / 19`, over
the empty world and the cache of the keyed challenge oracle, at every query budget `Q`, with error
`(Q + spartanChallenges pp) * 3 / 19`. At query budget `0` that error is `18 / 19`, below `1`
(`uniformError19_zero_eq`). -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (spartanProtocolSpec F19 pp).toPlain)) → Type}
    (dec : ExtractInput F19 pp → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (spartanProtocolSpec F19 pp).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (spartan F19 pp)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | r1csRelation F19 pp q.1 q.2} Set.univ dec
      (fun Q => (Q + spartanChallenges pp : ℕ) * (3 / 19)) :=
  spartan_fiatShamir_knowledgeSoundness_uniform F19 pp _ dec (fun _ => trivial)
    fun c => (spartanError_le F19 pp c).trans_eq nodeError19_eq

/-- **State-restoration knowledge soundness over `ZMod 19` with the uniform node bound** `3 / 19`,
over the empty world, at query budget `0`, with every keyed challenge query counted, the trivial
read of output witnesses, the output relation `Set.univ` and error `18 / 19`
(`uniformError19_zero_eq`). -/
example {DecodedWit : Type}
    {Payload : ExtractInput F19 pp → PFunctor.FreeM.Path (spartanProtocolSpec F19 pp).toPlain →
      Type}
    {statement : SROutcome spartanAmbient (ExtractInput F19 pp)
      (spartanProtocolSpec F19 pp).toPlain Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (spartanProtocolSpec F19 pp).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit} :
    (Choreo.oracleVerifier (spartan F19 pp)).toPlain.srKnowledgeSoundness (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | r1csRelation F19 pp q.1 q.2}
      (Set.univ : Set (ExtractOutput × DecodedWit)) statement witness (fun _ _ _ _ => ()) 0
      (18 / 19) := by
  have h := spartan_srKnowledgeSoundness_uniform F19 pp (outputRelation := Set.univ)
    (counts := fun _ => True)
    (statement := statement) (witness := witness) (StatefulOracle.empty (I := unifSpec)) 0
    (fun _ => trivial) fun c => (spartanError_le F19 pp c).trans_eq nodeError19_eq
  rwa [uniformError19_zero_eq] at h

end Transfers

/--
info: 'Spartan.card_challengeNodesOn_le_spartanChallenges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_challengeNodesOn_le_spartanChallenges

/--
info: 'Spartan.spartanError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartanError_le

/--
info: 'Spartan.spartanSRError_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartanSRError_le_uniform

/--
info: 'Spartan.spartanSRError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartanSRError_le

/--
info: 'Spartan.spartanSRError_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartanSRError_zero_le

/--
info: 'Spartan.run_spartanSRExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_spartanSRExtractor

/--
info: 'Spartan.run_spartanFiatShamirExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_spartanFiatShamirExtractor

/--
info: 'Spartan.spartanFiatShamirExtractor_missing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartanFiatShamirExtractor_missing

/--
info: 'Spartan.spartan_srKnowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartan_srKnowledgeSoundnessWith

/--
info: 'Spartan.spartan_srKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartan_srKnowledgeSoundness

/--
info: 'Spartan.spartan_srKnowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartan_srKnowledgeSoundness_uniform

/--
info: 'Spartan.spartan_fiatShamir_knowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartan_fiatShamir_knowledgeSoundnessWith

/--
info: 'Spartan.spartan_fiatShamir_knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartan_fiatShamir_knowledgeSoundness

/--
info: 'Spartan.spartan_fiatShamir_knowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spartan_fiatShamir_knowledgeSoundness_uniform

-- The theorems rest on the standard axioms only. The check accepts any subset of them.
run_cmd do
  for decl in [``Spartan.spartan_rbrKnowledgeSoundness, ``Spartan.spartan_extractAlong,
      ``Spartan.spartan_nonAdaptiveKnowledgeSoundness, ``Spartan.spartanError_le,
      ``Spartan.card_challengeNodesOn_le_spartanChallenges, ``Spartan.spartanSRError_le_uniform,
      ``Spartan.spartanSRError_le, ``Spartan.spartanSRError_zero_le,
      ``Spartan.run_spartanSRExtractor, ``Spartan.run_spartanFiatShamirExtractor,
      ``Spartan.spartanFiatShamirExtractor_missing, ``Spartan.spartan_srKnowledgeSoundnessWith,
      ``Spartan.spartan_srKnowledgeSoundness, ``Spartan.spartan_srKnowledgeSoundness_uniform,
      ``Spartan.spartan_fiatShamir_knowledgeSoundnessWith,
      ``Spartan.spartan_fiatShamir_knowledgeSoundness,
      ``Spartan.spartan_fiatShamir_knowledgeSoundness_uniform] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Spartan.SpartanTest
