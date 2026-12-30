/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import ArkLib.ProofSystem.Plonk.FiatShamir
import ArkLibTest.ProofSystem.Plonk.Protocol

/-!
# State restoration and Fiat–Shamir for PLONK, over `ZMod 17`

These checks run the theorems of `ArkLib.ProofSystem.Plonk.FiatShamir` on the circuit of
`ArkLibTest/ProofSystem/Plonk/Protocol.lean`: the gate `x₀ + x₀ = x₁` with the public input
`x₀ = 1` and the private assignment `x₁ = 2`, with `N = 2` rows over `ZMod 17`. The honest run
draws `(β, γ) = (1, 4)`, `α = 3` and `ζ = 5`, sends the wires `1`, `1`, `10 + 8X`, and is accepted.

* **The extractors.** On the completed plain view of the honest run, the state-restoration
  extractor `Plonk.plonkSRExtractor` returns the wire table `1`, `1`, `10 + 8X`, and
  `Plonk.plonkCircuitSRExtractor` returns the private assignment `x₁ = 2`. The handler fails on
  every query, so the outer `some` shows that neither extractor makes one. The Fiat–Shamir
  extractors return the same values when the verifier log reconstructs the view, and fail on the
  empty verifier log.
* **The errors.** By the definition of `Plonk.plonkError`, the node errors are `5 / 17` at
  `(β, γ)`, `2 / 17` at `α` and `4 / 17` at `ζ`. The largest node error is the node bound
  `max (3 · 2 - 1) (4 · (2 - 1)) / 17 = 5 / 17` of `Plonk.plonkError_le`, and every path meets at
  most `Plonk.plonkChallenges = 3` challenges. The path bound is `(7 · 2 - 3) / 17 = 11 / 17`, so
  the state-restoration error `Plonk.plonkSRError` is at most `5 / 17 + 11 / 17 = 16 / 17` at
  query budget `1`, which is below `1`. The uniform error
  `(Q + 3) * 5 / 17` is `15 / 17` at query budget `0`, also below `1`.
* **The security theorems.** The examples instantiate the twelve state-restoration and
  Fiat–Shamir theorems, for the wire relation and for the circuit relation, over the empty world
  with every keyed challenge query counted. The examples with a named extractor and with the
  trivial read of output witnesses run at query budget `1` with error `16 / 17`. The Fiat–Shamir
  forms with one extractor have the error `plonkSRError ix`, which is at most `16 / 17` at budget
  `1`. The uniform forms run with the node bound `5 / 17`, at query budget `0` with error
  `15 / 17` for state restoration and at every budget for Fiat–Shamir.
* **Axioms.** `#print axioms` pins the axioms of every theorem of
  `ArkLib.ProofSystem.Plonk.FiatShamir` and of `Plonk.plonkError_le` and
  `Plonk.card_challengeNodesOn_le_plonkChallenges`. A check with `Lean.collectAxioms` confirms that
  they use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Parts of this file were produced with Claude (Anthropic).
-/

namespace ArkLibTest.PlonkFiatShamir

open scoped ENNReal NNReal
open CompPoly Interactive Interaction OracleComp OracleSpec Plonk ArkLibTest.PlonkProtocol

/-! ### The extractors -/

/-- The completed plain view of the accepted honest run. -/
abbrev honestView : Transcript (plonkProtocolSpec ix).toPlain :=
  (plonkProtocolSpec ix).toPlainTranscript (outcome [1, 4, 3, 5]).1

/-- The handler for the extractors: it fails on every query. -/
def noQueries : QueryImpl (unifSpec + (plonkAmbient +
    keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain)) Option :=
  ⟨fun _ => none⟩

-- On the completed plain view of the honest run, the state-restoration extractors make no query
-- and return the wire table `1`, `1`, `10 + 8X` and the private assignment `x₁ = 2`.
/-- info: (some (some [#[1], #[1], #[10, 8]]), some (some [2])) -/
#guard_msgs in
#eval
  ((simulateQ noQueries ((plonkSRExtractor ix (WitOut := fun _ _ => Unit)).extract (x, ())
      honestView.path ⟨honestView, rfl⟩ () [] []).run).map (Option.map wireCoeffs),
    (simulateQ noQueries ((plonkCircuitSRExtractor ix (WitOut := fun _ _ => Unit)).extract (x, ())
      honestView.path ⟨honestView, rfl⟩ () [] []).run).map (Option.map List.ofFn))

/-- Equality of the plain challenge nodes, for proofs only. The Fiat–Shamir cache keys its
entries by input claim and challenge node. -/
noncomputable local instance :
    DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain) :=
  Classical.decEq _

/-- With a verifier log that reconstructs the completed plain view of the honest run, the
Fiat–Shamir extractor returns the wire table of that run. The example is conditional on the
hypothesis `h` that the log reconstructs the view: it does not construct such a log. -/
example (proverLog verifyLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (h : completeFromLog (x, ()) honestView.path verifyLog = some ⟨honestView, rfl⟩) :
    (plonkFiatShamirExtractor ix (WitOut := fun _ => Unit) (x, ())
      ⟨honestView.path, ()⟩ () proverLog verifyLog).run =
      pure (some (outcome [1, 4, 3, 5]).1.1) :=
  (run_plonkFiatShamirExtractor ix _ _ _ _ _ _ h).trans (by
    rw [OracleProtocolSpec.ofPlainTranscript_toPlainTranscript])

/-- With a verifier log that reconstructs the completed plain view of the honest run, the
Fiat–Shamir extractor for the circuit relation returns the private assignment decoded from the
wire table of that run. The example is conditional on the hypothesis `h`. -/
example (proverLog verifyLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (h : completeFromLog (x, ()) honestView.path verifyLog = some ⟨honestView, rfl⟩) :
    (plonkCircuitFiatShamirExtractor ix (WitOut := fun _ => Unit) (x, ())
      ⟨honestView.path, ()⟩ () proverLog verifyLog).run =
      pure (some (circuitWitness ix x (outcome [1, 4, 3, 5]).1.1)) :=
  (run_plonkCircuitFiatShamirExtractor ix _ _ _ _ _ _ h).trans (by
    rw [OracleProtocolSpec.ofPlainTranscript_toPlainTranscript])

/-- The empty verifier log has no entry for the challenge `(β, γ)`, so the Fiat–Shamir extractor
fails on the path of the honest run. -/
example (proverLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain)) :
    plonkFiatShamirExtractor ix (WitOut := fun _ => Unit) (x, ())
      ⟨honestView.path, ()⟩ () proverLog [] = failure :=
  plonkFiatShamirExtractor_missing ix (WitOut := fun _ => Unit) _ _ () proverLog [] rfl

/-- The empty verifier log has no entry for the challenge `(β, γ)`, so the Fiat–Shamir extractor
for the circuit relation fails on the path of the honest run. -/
example (proverLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain)) :
    plonkCircuitFiatShamirExtractor ix (WitOut := fun _ => Unit) (x, ())
      ⟨honestView.path, ()⟩ () proverLog [] = failure :=
  plonkCircuitFiatShamirExtractor_missing ix (WitOut := fun _ => Unit) _ _ () proverLog [] rfl

/-! ### The errors -/

/-- At this instance the node bound is `max (3 · 2 - 1) (4 · (2 - 1)) / 17 = 5 / 17`, the error
of the copy fingerprint. -/
theorem nodeError_eq :
    ((((max (3 * ix.N - 1) (4 * (ix.N - 1)) : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) =
      5 / 17 := by
  rw [show max (3 * ix.N - 1) (4 * (ix.N - 1)) = 5 from rfl, ZMod.card,
    ENNReal.coe_div (by norm_num)]
  norm_num

/-- At this instance the path bound is `(7 · 2 - 3) / 17 = 11 / 17`. -/
theorem pathError_eq :
    ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) = 11 / 17 := by
  rw [show 7 * ix.N - 3 = 11 from rfl, ZMod.card, ENNReal.coe_div (by norm_num)]
  norm_num

/-- At this instance the node bound `5 / 17` is the largest node error: the challenge node
`(β, γ)` has error `5 / 17`. -/
example : ⨆ c, plonkError ix c = 5 / 17 := by
  refine le_antisymm (iSup_le fun c => (plonkError_le ix c).trans_eq nodeError_eq) ?_
  refine le_iSup_of_le βγNode (le_of_eq ?_)
  change ((3 * ix.N - 1 : ℕ) : ℝ≥0∞) / Fintype.card F = 5 / 17
  simp only [ZMod.card, show 3 * ix.N - 1 = 5 from rfl, Nat.cast_ofNat]

/-- `plonkChallenges` is `3`. -/
example : plonkChallenges = 3 := rfl

/-- At query budget `1` the state-restoration error is at most `5 / 17 + 11 / 17 = 16 / 17`, by
the closed bound `plonkSRError_le`. -/
theorem srError_one_le : plonkSRError ix 1 ≤ 16 / 17 := by
  refine (plonkSRError_le ix 1).trans_eq ?_
  rw [nodeError_eq, pathError_eq, Nat.cast_one, one_mul, ENNReal.div_add_div_same]
  norm_num

/-- The state-restoration error at query budget `1` is below `1`. -/
example : plonkSRError ix 1 < 1 := by
  refine srError_one_le.trans_lt ?_
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- With no queries the state-restoration error is at most the path bound `11 / 17`. -/
example : plonkSRError ix 0 ≤ 11 / 17 :=
  (plonkSRError_zero_le ix).trans_eq pathError_eq

/-- At query budget `0` the uniform error with the node bound `5 / 17` is
`(0 + 3) * 5 / 17 = 15 / 17`. -/
theorem uniformError_zero_eq :
    ((0 + plonkChallenges : ℕ) : ℝ≥0∞) * (5 / 17) = 15 / 17 := by
  rw [show 0 + plonkChallenges = 3 from rfl, ← mul_div_assoc]
  norm_num

/-- The uniform error `15 / 17` at query budget `0` is below `1`. -/
example : ((0 + plonkChallenges : ℕ) : ℝ≥0∞) * (5 / 17) < 1 := by
  rw [uniformError_zero_eq, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- Every node error is at most `5 / 17`. -/
theorem plonkError_le_five : ∀ c, plonkError ix c ≤ 5 / 17 :=
  fun c => (plonkError_le ix c).trans_eq nodeError_eq

/-! ### State restoration and Fiat–Shamir for the wire relation -/

/-- **State-restoration knowledge soundness for the wire relation at this instance**, over the
empty world, at query budget `1`, with every keyed challenge query counted, the extractor
`plonkSRExtractor`, the output relation `Set.univ` and error `16 / 17`. The output witness types
and readers are arbitrary. -/
example {DecodedWit : Type}
    {Payload WitOut : ExtractInput ix → PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, ExtractOutput → DecodedWit → WitOut stmt path} :
    (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundnessWith (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | wireRelation ix q.1 q.2}
      Set.univ statement witness readWitness (plonkSRExtractor ix) 1 (16 / 17) :=
  (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundnessWith_mono _ _
    (plonk_srKnowledgeSoundnessWith ix _ 1 fun _ => trivial) le_rfl srError_one_le

/-- **State-restoration knowledge soundness for the wire relation at this instance**, in the form
with one extractor: over the empty world, at query budget `1`, with every keyed challenge query
counted, the trivial read of output witnesses, the output relation `Set.univ` and error
`16 / 17`. -/
example {DecodedWit : Type}
    {Payload : ExtractInput ix → PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit} :
    (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundness (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | wireRelation ix q.1 q.2}
      (Set.univ : Set (ExtractOutput × DecodedWit)) statement witness (fun _ _ _ _ => ()) 1
      (16 / 17) :=
  (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundness_mono _ _
    (plonk_srKnowledgeSoundness ix _ 1 fun _ => trivial) le_rfl srError_one_le

/-- **State-restoration knowledge soundness for the wire relation with the uniform node bound**
`5 / 17`, over the empty world, at query budget `0`, with every keyed challenge query counted, the
trivial read of output witnesses, the output relation `Set.univ` and error `15 / 17`
(`uniformError_zero_eq`). -/
example {DecodedWit : Type}
    {Payload : ExtractInput ix → PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit} :
    (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundness (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | wireRelation ix q.1 q.2}
      (Set.univ : Set (ExtractOutput × DecodedWit)) statement witness (fun _ _ _ _ => ()) 0
      (15 / 17) := by
  have h := plonk_srKnowledgeSoundness_uniform ix (outputRelation := Set.univ)
    (counts := fun _ => True) (statement := statement) (witness := witness)
    (StatefulOracle.empty (I := unifSpec)) 0 (fun _ => trivial) plonkError_le_five
  rwa [uniformError_zero_eq] at h

/-- **Fiat–Shamir knowledge soundness for the wire relation at this instance**, over the empty
world and the cache of the keyed challenge oracle, at query budget `1`, with every keyed challenge
query counted, the extractor `plonkFiatShamirExtractor`, an arbitrary output decoder `dec`, the
output relation `Set.univ` and error `16 / 17`. -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain)) → Type}
    (dec : ExtractInput ix → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundnessWith (Choreo.oracleVerifier (plonk ix)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | wireRelation ix q.1 q.2} Set.univ 1 dec (plonkFiatShamirExtractor ix) (16 / 17) :=
  fun adv =>
    have h := plonk_fiatShamir_knowledgeSoundnessWith ix _ dec (fun _ => trivial) 1 adv
    ⟨h.1, h.2.1, h.2.2.trans srError_one_le⟩

/-- **Fiat–Shamir knowledge soundness for the wire relation at this instance**, in the form with
one extractor: over the empty world and the cache of the keyed challenge oracle, with every keyed
challenge query counted, an arbitrary output decoder `dec`, the output relation `Set.univ` and
error `plonkSRError ix Q` at every query budget `Q`, which is at most `16 / 17` at budget `1`
(`srError_one_le`). -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain)) → Type}
    (dec : ExtractInput ix → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonk ix)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | wireRelation ix q.1 q.2} Set.univ dec (plonkSRError ix) :=
  plonk_fiatShamir_knowledgeSoundness ix _ dec fun _ => trivial

/-- **Fiat–Shamir knowledge soundness for the wire relation with the uniform node bound**
`5 / 17`, over the empty world and the cache of the keyed challenge oracle, at every query budget
`Q`, with error `(Q + plonkChallenges) * 5 / 17`. At query budget `0` that error is `15 / 17`,
below `1` (`uniformError_zero_eq`). -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain)) → Type}
    (dec : ExtractInput ix → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonk ix)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | wireRelation ix q.1 q.2} Set.univ dec
      (fun Q => (Q + plonkChallenges : ℕ) * (5 / 17)) :=
  plonk_fiatShamir_knowledgeSoundness_uniform ix _ dec (fun _ => trivial) plonkError_le_five

/-! ### State restoration and Fiat–Shamir for the circuit relation -/

/-- **State-restoration knowledge soundness for the circuit relation at this instance**, over the
empty world, at query budget `1`, with every keyed challenge query counted, the extractor
`plonkCircuitSRExtractor`, the output relation `Set.univ` and error `16 / 17`. The output witness
types and readers are arbitrary. -/
example {DecodedWit : Type}
    {Payload WitOut : ExtractInput ix → PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, ExtractOutput → DecodedWit → WitOut stmt path} :
    (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundnessWith (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | circuitRelation ix q.1 q.2}
      Set.univ statement witness readWitness (plonkCircuitSRExtractor ix) 1 (16 / 17) :=
  (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundnessWith_mono _ _
    (plonk_circuit_srKnowledgeSoundnessWith ix _ 1 fun _ => trivial) le_rfl srError_one_le

/-- **State-restoration knowledge soundness for the circuit relation at this instance**, in the
form with one extractor: over the empty world, at query budget `1`, with every keyed challenge
query counted, the trivial read of output witnesses, the output relation `Set.univ` and error
`16 / 17`. -/
example {DecodedWit : Type}
    {Payload : ExtractInput ix → PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit} :
    (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundness (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | circuitRelation ix q.1 q.2}
      (Set.univ : Set (ExtractOutput × DecodedWit)) statement witness (fun _ _ _ _ => ()) 1
      (16 / 17) :=
  (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundness_mono _ _
    (plonk_circuit_srKnowledgeSoundness ix _ 1 fun _ => trivial) le_rfl srError_one_le

/-- **State-restoration knowledge soundness for the circuit relation with the uniform node
bound** `5 / 17`, over the empty world, at query budget `0`, with every keyed challenge query
counted, the trivial read of output witnesses, the output relation `Set.univ` and error `15 / 17`
(`uniformError_zero_eq`). -/
example {DecodedWit : Type}
    {Payload : ExtractInput ix → PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit} :
    (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundness (Out := Payload)
      (StatefulOracle.empty (I := unifSpec)) (fun _ => True) {q | circuitRelation ix q.1 q.2}
      (Set.univ : Set (ExtractOutput × DecodedWit)) statement witness (fun _ _ _ _ => ()) 0
      (15 / 17) := by
  have h := plonk_circuit_srKnowledgeSoundness_uniform ix (outputRelation := Set.univ)
    (counts := fun _ => True) (statement := statement) (witness := witness)
    (StatefulOracle.empty (I := unifSpec)) 0 (fun _ => trivial) plonkError_le_five
  rwa [uniformError_zero_eq] at h

/-- **Fiat–Shamir knowledge soundness for the circuit relation at this instance**, over the empty
world and the cache of the keyed challenge oracle, at query budget `1`, with every keyed challenge
query counted, the extractor `plonkCircuitFiatShamirExtractor`, an arbitrary output decoder `dec`,
the output relation `Set.univ` and error `16 / 17`. -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain)) → Type}
    (dec : ExtractInput ix → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundnessWith
      (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | circuitRelation ix q.1 q.2} Set.univ 1 dec (plonkCircuitFiatShamirExtractor ix)
      (16 / 17) :=
  fun adv =>
    have h := plonk_circuit_fiatShamir_knowledgeSoundnessWith ix _ dec (fun _ => trivial) 1 adv
    ⟨h.1, h.2.1, h.2.2.trans srError_one_le⟩

/-- **Fiat–Shamir knowledge soundness for the circuit relation at this instance**, in the form
with one extractor: over the empty world and the cache of the keyed challenge oracle, with every
keyed challenge query counted, an arbitrary output decoder `dec`, the output relation `Set.univ`
and error `plonkSRError ix Q` at every query budget `Q`, which is at most `16 / 17` at budget `1`
(`srError_one_le`). -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain)) → Type}
    (dec : ExtractInput ix → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | circuitRelation ix q.1 q.2} Set.univ dec (plonkSRError ix) :=
  plonk_circuit_fiatShamir_knowledgeSoundness ix _ dec fun _ => trivial

/-- **Fiat–Shamir knowledge soundness for the circuit relation with the uniform node bound**
`5 / 17`, over the empty world and the cache of the keyed challenge oracle, at every query budget
`Q`, with error `(Q + plonkChallenges) * 5 / 17`. At query budget `0` that error is `15 / 17`,
below `1` (`uniformError_zero_eq`). -/
example {DecodedWit : Type}
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain)) → Type}
    (dec : ExtractInput ix → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path (plonkProtocolSpec ix).toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {q | circuitRelation ix q.1 q.2} Set.univ dec
      (fun Q => (Q + plonkChallenges : ℕ) * (5 / 17)) :=
  plonk_circuit_fiatShamir_knowledgeSoundness_uniform ix _ dec (fun _ => trivial)
    plonkError_le_five

/-! ### Axioms -/
/--
info: 'Plonk.plonkError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonkError_le

/--
info: 'Plonk.card_challengeNodesOn_le_plonkChallenges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_challengeNodesOn_le_plonkChallenges

/--
info: 'Plonk.plonkSRError_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonkSRError_le_uniform

/--
info: 'Plonk.plonkSRError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonkSRError_le

/--
info: 'Plonk.plonkSRError_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonkSRError_zero_le

/--
info: 'Plonk.run_plonkSRExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_plonkSRExtractor

/--
info: 'Plonk.run_plonkCircuitSRExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_plonkCircuitSRExtractor

/--
info: 'Plonk.run_plonkFiatShamirExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_plonkFiatShamirExtractor

/--
info: 'Plonk.plonkFiatShamirExtractor_missing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonkFiatShamirExtractor_missing

/--
info: 'Plonk.run_plonkCircuitFiatShamirExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_plonkCircuitFiatShamirExtractor

/--
info: 'Plonk.plonkCircuitFiatShamirExtractor_missing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonkCircuitFiatShamirExtractor_missing

/--
info: 'Plonk.plonk_srKnowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_srKnowledgeSoundnessWith

/--
info: 'Plonk.plonk_srKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_srKnowledgeSoundness

/--
info: 'Plonk.plonk_srKnowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_srKnowledgeSoundness_uniform

/--
info: 'Plonk.plonk_fiatShamir_knowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_fiatShamir_knowledgeSoundnessWith

/--
info: 'Plonk.plonk_fiatShamir_knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_fiatShamir_knowledgeSoundness

/--
info: 'Plonk.plonk_fiatShamir_knowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_fiatShamir_knowledgeSoundness_uniform

/--
info: 'Plonk.plonk_circuit_srKnowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_circuit_srKnowledgeSoundnessWith

/--
info: 'Plonk.plonk_circuit_srKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_circuit_srKnowledgeSoundness

/--
info: 'Plonk.plonk_circuit_srKnowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_circuit_srKnowledgeSoundness_uniform

/--
info: 'Plonk.plonk_circuit_fiatShamir_knowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_circuit_fiatShamir_knowledgeSoundnessWith

/--
info: 'Plonk.plonk_circuit_fiatShamir_knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_circuit_fiatShamir_knowledgeSoundness

/--
info: 'Plonk.plonk_circuit_fiatShamir_knowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms plonk_circuit_fiatShamir_knowledgeSoundness_uniform

-- The theorems rest on the standard axioms only. The check accepts any subset of them.
run_cmd do
  for decl in [``Plonk.plonkError_le, ``Plonk.card_challengeNodesOn_le_plonkChallenges,
      ``Plonk.plonkSRError_le_uniform, ``Plonk.plonkSRError_le, ``Plonk.plonkSRError_zero_le,
      ``Plonk.run_plonkSRExtractor, ``Plonk.run_plonkCircuitSRExtractor,
      ``Plonk.run_plonkFiatShamirExtractor, ``Plonk.plonkFiatShamirExtractor_missing,
      ``Plonk.run_plonkCircuitFiatShamirExtractor, ``Plonk.plonkCircuitFiatShamirExtractor_missing,
      ``Plonk.plonk_srKnowledgeSoundnessWith, ``Plonk.plonk_srKnowledgeSoundness,
      ``Plonk.plonk_srKnowledgeSoundness_uniform, ``Plonk.plonk_fiatShamir_knowledgeSoundnessWith,
      ``Plonk.plonk_fiatShamir_knowledgeSoundness,
      ``Plonk.plonk_fiatShamir_knowledgeSoundness_uniform,
      ``Plonk.plonk_circuit_srKnowledgeSoundnessWith, ``Plonk.plonk_circuit_srKnowledgeSoundness,
      ``Plonk.plonk_circuit_srKnowledgeSoundness_uniform,
      ``Plonk.plonk_circuit_fiatShamir_knowledgeSoundnessWith,
      ``Plonk.plonk_circuit_fiatShamir_knowledgeSoundness,
      ``Plonk.plonk_circuit_fiatShamir_knowledgeSoundness_uniform] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end ArkLibTest.PlonkFiatShamir
