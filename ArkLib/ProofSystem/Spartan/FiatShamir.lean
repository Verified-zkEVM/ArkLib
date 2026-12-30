/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import ArkLib.Interactive.Choreo.MeasuredFiatShamir
public import ArkLib.ProofSystem.Spartan.Security

/-!
# State restoration and Fiat–Shamir for Spartan

This module proves that the plain verifier of `Spartan.spartan` is state-restoration knowledge
sound and that its Fiat–Shamir transform is knowledge sound, when `R` is a finite field and every
challenge is drawn uniformly. The extractor returns the witness that the knowledge state function
of `Spartan.spartan_extractAlong` extracts.

The theorems are instances of the transfer from oracle to plain verifiers
(`ArkLib.Interactive.Choreo.MeasuredFiatShamir`). The state-restoration extractor returns
`spartanExtract` on the oracle transcript of the completed view: the witness table that the prover
sends as an oracle in step 1. It makes no queries. The Fiat–Shamir extractor obtains that view
from the verifier log and fails when a required entry is missing. At query budget `Q` their error
`spartanSRError` is `Q` times the largest node error of `spartanError` plus the largest sum of
node errors along a path. It is at most `(Q + spartanChallenges pp) * e` when every node error is
at most `e` (`spartanSRError_le_uniform`). It is also at most
`Q * max ℓ_m 3 / |R| + (4 ℓ_m + 2 ℓ_n + 1) / |R|` (`spartanSRError_le`).

The uniform bound has the form `(t + k) · κ_rbr` of [ChiesaYogev2024, v1.2, Theorem 31.3.1], with
`t = Q`, `k = spartanChallenges pp` and `κ_rbr = e`, for the unsalted tree variant of the
state-restoration game (`srGame` in `ArkLib.Interactive.Security.StateRestoration.Game`). The
bounds correspond, but this file does not derive the cited theorem. The state-restoration
extractor has the shape of [ChiesaYogev2024, v1.2, Construction 31.3.2]: it returns the output of
the round-by-round extractor on the transcript.

## Main definitions

* `Spartan.spartanSRError`: the state-restoration error at a query budget.
* `Spartan.spartanSRExtractor` and `Spartan.spartanFiatShamirExtractor`: extractors for the plain
  verifier and its Fiat–Shamir transform.

## Main statements

* `Spartan.spartanSRError_le_uniform`, `Spartan.spartanSRError_le`,
  `Spartan.spartanSRError_zero_le`: bounds on the state-restoration error.
* `Spartan.run_spartanSRExtractor`, `Spartan.run_spartanFiatShamirExtractor`,
  `Spartan.spartanFiatShamirExtractor_missing`: the results of the extractors.
* `Spartan.spartan_srKnowledgeSoundnessWith`, `Spartan.spartan_fiatShamir_knowledgeSoundnessWith`:
  state-restoration and Fiat–Shamir knowledge soundness for the named extractors, with error
  `spartanSRError`.
* `Spartan.spartan_srKnowledgeSoundness`, `Spartan.spartan_fiatShamir_knowledgeSoundness`: the
  same with an extractor that exists.
* `Spartan.spartan_srKnowledgeSoundness_uniform`,
  `Spartan.spartan_fiatShamir_knowledgeSoundness_uniform`: the same with error
  `(Q + spartanChallenges pp) * e`.

## Implementation notes

* **Scope.** The theorems concern the interactive protocol `spartan` with its oracle messages, for
  R1CS sizes that are powers of two. The Fiat–Shamir results use the keyed lazy random oracle
  (`keyedChallengeSpec`) with a cache, with no salt. The theorems say nothing about a polynomial
  commitment, the SPARK compiler, zero knowledge or the argument of [spartan].
* **Output witness.** The extractor reads the witness from the transcript and ignores the output
  witness, so the state function has the output witness `Unit`. Every output witness decodes to
  `()`. The terminal relation of the state function is `Set.univ`, so the theorems hold for every
  output relation without a hypothesis.
* **A defined extractor.** `spartan_extractAlong` states only that the knowledge state function
  exists. `spartanSRExtractor` is therefore defined directly, and a private lemma shows that it is
  the completed-view extractor (`KnowledgeStateFunction.plainSRExtractor`) of every such state
  function.
* **Computability.** `spartanSRExtractor` is computable. `spartanSRError` is noncomputable only
  because the error is a real number. The Fiat–Shamir extractor compares input claims and plain
  challenge nodes, and the declarations that use it take decidable equality on both as instance
  arguments. Instance search finds no decidable equality on the plain challenge nodes of
  `spartanProtocolSpec R pp`, so the Fiat–Shamir extractor runs only with an instance that its
  caller supplies.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal
open Interactive Interaction OracleComp OracleSpec PFunctor FreeM

/-! ## The state-restoration error -/

section Error

variable (R : Type) [CommRing R] [Fintype R] (pp : PublicParams)

/-- **The state-restoration error of Spartan** at query budget `Q`: `Q` times the largest node
error `spartanError`, plus the largest sum of node errors along a path of
`spartanProtocolSpec R pp`. It is the error of
`Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness` for the node errors `spartanError`,
read on the oracle protocol (`Choreo.toPlain_srKnowledgeSoundnessWith`).
`spartanSRError_le_uniform` and `spartanSRError_le` bound it. -/
noncomputable def spartanSRError (Q : ℕ) : ℝ≥0∞ :=
  Q * (⨆ c, spartanError R pp c) +
    ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles (spartanProtocolSpec R pp) path, spartanError R pp c

/-- **The uniform bound of the state-restoration error.** If every node error is at most `e`, the
error at query budget `Q` is at most `(Q + spartanChallenges pp) * e`. -/
theorem spartanSRError_le_uniform {e : ℝ≥0∞} (hε : ∀ c, spartanError R pp c ≤ e) (Q : ℕ) :
    spartanSRError R pp Q ≤ (Q + spartanChallenges pp : ℕ) * e :=
  OracleProtocolSpec.srError_le_uniform (spartanProtocolSpec R pp) hε
    (card_challengeNodesOn_le_spartanChallenges R pp) Q

/-- **The closed bound of the state-restoration error.** The error at query budget `Q` is at most
`Q * max ℓ_m 3 / |R| + (4 ℓ_m + 2 ℓ_n + 1) / |R|`: every node error is at most `max ℓ_m 3 / |R|`
(`spartanError_le`), and the errors along every path sum to at most `(4 ℓ_m + 2 ℓ_n + 1) / |R|`
(`sum_spartanError_le`). -/
theorem spartanSRError_le (Q : ℕ) :
    spartanSRError R pp Q ≤
      Q * ((((max pp.ℓ_m 3 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  add_le_add (mul_le_mul_right (iSup_le (spartanError_le R pp)) _)
    (iSup_le (sum_spartanError_le R pp))

/-- **The state-restoration error with no queries** is at most `(4 ℓ_m + 2 ℓ_n + 1) / |R|`. -/
theorem spartanSRError_zero_le :
    spartanSRError R pp 0 ≤
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  (spartanSRError_le R pp 0).trans_eq (by simp)

end Error

/-! ## The extractors of the plain verifier -/

section Corollaries

variable (R : Type) [CommRing R] (pp : PublicParams)

/-- The R1CS statement and the matrix oracles that the Spartan extractors read. -/
abbrev ExtractInput :=
  R1CS.Statement R pp.toSizeR1CS × (matrixOracle R pp pp.ℓ_m).Data

/-- The output of the Spartan verifier: the output statement `()` and no output oracles. -/
abbrev ExtractOutput := OracleVerifier.Output Unit OracleBundle.empty

/-- The plain Spartan verifier has no external oracles. -/
abbrev spartanAmbient := ([]ₒ : OracleSpec PEmpty.{1})

section StateRestoration

variable {WitOut : ExtractInput R pp → Path (spartanProtocolSpec R pp).toPlain → Type}

/-- **The state-restoration extractor of Spartan.** On the input `(x, M)` and the completed plain
view of a path, it makes no queries and returns `some` of `spartanExtract` on the oracle transcript
of the view: the witness table that the prover sends as an oracle in step 1. It ignores the input,
the output witness and both query logs. -/
def spartanSRExtractor : SRExtractor spartanAmbient (ExtractInput R pp)
    (spartanProtocolSpec R pp).toPlain (R1CS.Witness R pp.toSizeR1CS) WitOut where
  extract _ _ view _ _ _ :=
    OptionT.mk (pure (some (spartanExtract
      ((spartanProtocolSpec R pp).ofPlainTranscript view.val))))

/-- For any logs, the state-restoration extractor returns `some` of the `spartanExtract` result on
the oracle transcript of the completed view. -/
theorem run_spartanSRExtractor (x : ExtractInput R pp)
    (path : Path (spartanProtocolSpec R pp).toPlain)
    (view : TranscriptAt plainRoles (spartanProtocolSpec R pp).toPlain path) (out : WitOut x path)
    (proverLog : QueryLog (spartanAmbient +
      keyedChallengeSpec (ExtractInput R pp) (spartanProtocolSpec R pp).toPlain))
    (verifyLog : QueryLog spartanAmbient) :
    ((spartanSRExtractor R pp (WitOut := WitOut)).extract
      x path view out proverLog verifyLog).run =
      pure (some (spartanExtract ((spartanProtocolSpec R pp).ofPlainTranscript view.val))) :=
  rfl

/-- A knowledge state function that extracts `spartanExtract tr` along every full transcript `tr`
has `spartanSRExtractor` as its completed-view extractor for the decoder that returns `()`. -/
private theorem plainSRExtractor_eq_spartanSRExtractor
    {relIn : ExtractInput R pp → R1CS.Witness R pp.toSizeR1CS → Prop}
    {validOutput : ExtractInput R pp → OracleTranscript (spartanProtocolSpec R pp) → Unit → Prop}
    (F : KnowledgeStateFunction oracleRoles (spartanProtocolSpec R pp) (ExtractInput R pp)
      (fun _ _ => Unit) (fun _ => R1CS.Witness R pp.toSizeR1CS) relIn validOutput)
    (hext : ∀ stmt tr, F.extractAlong stmt tr () = some (spartanExtract tr)) :
    F.plainSRExtractor (ambient := spartanAmbient) (WitOut := WitOut)
      (fun _ _ _ => some ()) = spartanSRExtractor R pp := by
  unfold KnowledgeStateFunction.plainSRExtractor spartanSRExtractor
  congr
  funext stmt path view out proverLog verifierLog
  simp [hext]

end StateRestoration

section FiatShamir

variable {WitOut : Transcript (ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain)) → Type}
  [DecidableEq (ExtractInput R pp)]
  [DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)]

/-- **The Fiat–Shamir extractor of Spartan**: `spartanSRExtractor` on the view that it reconstructs
from the verifier log (`SRExtractor.toNARG`). It fails when a required entry is missing. -/
def spartanFiatShamirExtractor :
    Extractor.StraightLine (spartanAmbient +
      keyedChallengeSpec (ExtractInput R pp) (spartanProtocolSpec R pp).toPlain)
      (ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain)) (ExtractInput R pp)
      (R1CS.Witness R pp.toSizeR1CS) WitOut :=
  (spartanSRExtractor R pp (WitOut := fun _ path => WitOut ⟨path, ()⟩)).toNARG

/-- If the verifier log reconstructs the view, the Fiat–Shamir extractor returns `some` of the
`spartanExtract` result on the oracle transcript of that view. -/
theorem run_spartanFiatShamirExtractor (x : ExtractInput R pp)
    (path : Path (spartanProtocolSpec R pp).toPlain)
    (view : TranscriptAt plainRoles (spartanProtocolSpec R pp).toPlain path)
    (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (spartanAmbient +
      keyedChallengeSpec (ExtractInput R pp) (spartanProtocolSpec R pp).toPlain))
    (h : completeFromLog x path verifyLog = some view) :
    (spartanFiatShamirExtractor R pp (WitOut := WitOut)
      x ⟨path, ()⟩ out proverLog verifyLog).run =
      pure (some (spartanExtract ((spartanProtocolSpec R pp).ofPlainTranscript view.val))) := by
  simp only [spartanFiatShamirExtractor, SRExtractor.toNARG, h]
  exact run_spartanSRExtractor R pp (WitOut := fun _ path => WitOut ⟨path, ()⟩)
    x path view out proverLog verifyLog.fst

/-- If the verifier log lacks a required entry, the Fiat–Shamir extractor fails. -/
theorem spartanFiatShamirExtractor_missing (x : ExtractInput R pp)
    (path : Path (spartanProtocolSpec R pp).toPlain) (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (spartanAmbient +
      keyedChallengeSpec (ExtractInput R pp) (spartanProtocolSpec R pp).toPlain))
    (h : completeFromLog x path verifyLog = none) :
    spartanFiatShamirExtractor R pp (WitOut := WitOut)
      x ⟨path, ()⟩ out proverLog verifyLog = failure := by
  simp only [spartanFiatShamirExtractor, SRExtractor.toNARG, h]

end FiatShamir

end Corollaries

/-! ## State restoration and Fiat–Shamir -/

section Transfers

variable (R : Type) [Field R] [DecidableEq R] [Fintype R] [SampleableType R] (pp : PublicParams)

/-- **State-restoration knowledge soundness of Spartan with the named extractor.** When `R` is a
finite field and every challenge is uniform, the extractor `spartanSRExtractor` makes the plain
verifier of `spartan R pp` state-restoration knowledge sound from `r1csRelation` to every output
relation, at every query budget `Q`, with error `spartanSRError R pp Q`. All keyed challenge
queries must count toward the budget. This is `Choreo.toPlain_srKnowledgeSoundnessWith` for the
knowledge state function of `spartan_extractAlong`. -/
theorem spartan_srKnowledgeSoundnessWith
    [DecidableEq (ExtractInput R pp)]
    [DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput R pp ×
      ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)) → Prop} [DecidablePred counts]
    {Payload WitOut : ExtractInput R pp → Path (spartanProtocolSpec R pp).toPlain → Type}
    {statement : SROutcome spartanAmbient (ExtractInput R pp) (spartanProtocolSpec R pp).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (spartanProtocolSpec R pp).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, ExtractOutput → DecodedWit → WitOut stmt path}
    (world : StatefulOracle unifSpec spartanAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (Choreo.oracleVerifier (spartan R pp)).toPlain.srKnowledgeSoundnessWith (Out := Payload) world
      counts {q | r1csRelation R pp q.1 q.2} outputRelation statement witness readWitness
      (spartanSRExtractor R pp) Q (spartanSRError R pp Q) := by
  obtain ⟨F, hF, hext⟩ := spartan_extractAlong R pp
  have hs := Choreo.toPlain_srKnowledgeSoundnessWith (W := fun _ _ => Unit)
    (inputRelation := {q | r1csRelation R pp q.1 q.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ out _ => out ∈ Set.univ) (errorAt := spartanError R pp) (counts := counts)
    (Payload := Payload) (WitOut := WitOut) (statement := statement) (witness := witness)
    (readWitness := readWitness) (Choreo.oracleVerifier (spartan R pp)) world F hF
    (fun _ tr _ => spartanExtract tr) (fun stmt tr _ => hext stmt tr) (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) hcounts Q
  rw [plainSRExtractor_eq_spartanSRExtractor R pp F hext] at hs
  exact hs

/-- **State-restoration knowledge soundness of Spartan** at query budget `Q` with error
`spartanSRError R pp Q`, for the trivial read of output witnesses. -/
theorem spartan_srKnowledgeSoundness
    [DecidableEq (ExtractInput R pp)]
    [DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput R pp ×
      ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput R pp → Path (spartanProtocolSpec R pp).toPlain → Type}
    {statement : SROutcome spartanAmbient (ExtractInput R pp) (spartanProtocolSpec R pp).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (spartanProtocolSpec R pp).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec spartanAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (Choreo.oracleVerifier (spartan R pp)).toPlain.srKnowledgeSoundness (Out := Payload) world
      counts {q | r1csRelation R pp q.1 q.2} outputRelation statement witness
      (fun _ _ _ _ => ()) Q (spartanSRError R pp Q) :=
  ⟨_, spartan_srKnowledgeSoundnessWith R pp world Q hcounts⟩

/-- **State-restoration knowledge soundness of Spartan with a uniform node bound.** If every node
error is at most `e`, the statement of `spartan_srKnowledgeSoundness` holds with error
`(Q + spartanChallenges pp) * e` (`spartanSRError_le_uniform`). -/
theorem spartan_srKnowledgeSoundness_uniform
    [DecidableEq (ExtractInput R pp)]
    [DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput R pp ×
      ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput R pp → Path (spartanProtocolSpec R pp).toPlain → Type}
    {statement : SROutcome spartanAmbient (ExtractInput R pp) (spartanProtocolSpec R pp).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (spartanProtocolSpec R pp).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec spartanAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, spartanError R pp c ≤ e) :
    (Choreo.oracleVerifier (spartan R pp)).toPlain.srKnowledgeSoundness (Out := Payload) world
      counts {q | r1csRelation R pp q.1 q.2} outputRelation statement witness
      (fun _ _ _ _ => ()) Q ((Q + spartanChallenges pp : ℕ) * e) :=
  (Choreo.oracleVerifier (spartan R pp)).toPlain.srKnowledgeSoundness_mono world counts
    (spartan_srKnowledgeSoundness R pp world Q hcounts) le_rfl
    (spartanSRError_le_uniform R pp hε Q)

/-- **Fiat–Shamir knowledge soundness of Spartan with the named extractor.** When `R` is a finite
field and every challenge is uniform, the extractor `spartanFiatShamirExtractor` makes the
Fiat–Shamir transform of the plain verifier of `spartan R pp` knowledge sound from `r1csRelation`
to every output relation, for every output decoder `dec`, at every query budget `Q`, with error
`spartanSRError R pp Q`. All keyed challenge queries must count toward the budget. This is
`Choreo.toPlain_fiatShamir_knowledgeSoundnessWith` for the knowledge state function of
`spartan_extractAlong`. -/
theorem spartan_fiatShamir_knowledgeSoundnessWith
    [DecidableEq (ExtractInput R pp)]
    [DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput R pp ×
      ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain)) → Type}
    (world : StatefulOracle unifSpec spartanAmbient) [Nonempty world.State]
    (dec : ExtractInput R pp →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith (Choreo.oracleVerifier (spartan R pp)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | r1csRelation R pp q.1 q.2} outputRelation Q dec
      (spartanFiatShamirExtractor R pp) (spartanSRError R pp Q) := by
  obtain ⟨F, hF, hext⟩ := spartan_extractAlong R pp
  have hs := Choreo.toPlain_fiatShamir_knowledgeSoundnessWith (W := fun _ _ => Unit)
    (inputRelation := {q | r1csRelation R pp q.1 q.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ out _ => out ∈ Set.univ) (errorAt := spartanError R pp) (counts := counts)
    (ProverOut := ProverOut) (WitOut := WitOut) (Choreo.oracleVerifier (spartan R pp)) world dec F
    hF (fun _ tr _ => spartanExtract tr) (fun stmt tr _ => hext stmt tr) (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) hcounts Q
  rw [plainSRExtractor_eq_spartanSRExtractor R pp F hext] at hs
  exact hs

/-- **Fiat–Shamir knowledge soundness of Spartan**: one extractor has error
`spartanSRError R pp Q` at every query budget `Q`. -/
theorem spartan_fiatShamir_knowledgeSoundness
    [DecidableEq (ExtractInput R pp)]
    [DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput R pp ×
      ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain)) → Type}
    (world : StatefulOracle unifSpec spartanAmbient) [Nonempty world.State]
    (dec : ExtractInput R pp →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (spartan R pp)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | r1csRelation R pp q.1 q.2} outputRelation dec
      (spartanSRError R pp) :=
  ⟨_, spartan_fiatShamir_knowledgeSoundnessWith R pp world dec hcounts⟩

/-- **Fiat–Shamir knowledge soundness of Spartan with a uniform node bound.** If every node error
is at most `e`, the statement of `spartan_fiatShamir_knowledgeSoundness` holds with error
`(Q + spartanChallenges pp) * e` at every query budget `Q` (`spartanSRError_le_uniform`). -/
theorem spartan_fiatShamir_knowledgeSoundness_uniform
    [DecidableEq (ExtractInput R pp)]
    [DecidableEq (ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput R pp ×
      ChallengeNode plainRoles (spartanProtocolSpec R pp).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain)) → Type}
    (world : StatefulOracle unifSpec spartanAmbient) [Nonempty world.State]
    (dec : ExtractInput R pp →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (spartanProtocolSpec R pp).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, spartanError R pp c ≤ e) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (spartan R pp)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | r1csRelation R pp q.1 q.2} outputRelation dec
      (fun Q => (Q + spartanChallenges pp : ℕ) * e) :=
  ⟨_, fun Q adv =>
    have h := spartan_fiatShamir_knowledgeSoundnessWith R pp world dec hcounts Q adv
    ⟨h.1, h.2.1, h.2.2.trans (spartanSRError_le_uniform R pp hε Q)⟩⟩

end Transfers

end Spartan
