/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import ArkLib.Interactive.Choreo.MeasuredFiatShamir
public import ArkLib.ProofSystem.Plonk.Circuit

/-!
# State restoration and Fiat–Shamir for PLONK

This module proves that the plain verifier of the PLONK block `Plonk.plonk` is state-restoration
knowledge sound and that its Fiat–Shamir transform is knowledge sound, when `F` is a finite field
and every challenge is drawn uniformly. It does so for the wire relation `Plonk.wireRelation` and
for the circuit relation `Plonk.circuitRelation` of `Plonk.plonkCircuit`, whose verifier is the
verifier of `Plonk.plonk`. The extractors return the witnesses that the knowledge state functions
of `Plonk.plonk_extractAlong` and `Plonk.plonk_circuit_extractAlong` extract.

The theorems are instances of the transfer from oracle to plain verifiers
(`ArkLib.Interactive.Choreo.MeasuredFiatShamir`). The state-restoration extractor
`plonkSRExtractor` returns the wire table of round 1 from the oracle transcript of the completed
view, and `plonkCircuitSRExtractor` decodes the private assignment from that wire table with
`circuitWitness`. Neither makes a query. The Fiat–Shamir extractors obtain the view from the
verifier log and fail when a required entry is missing. At query budget `Q` the error of all four
extractors is `plonkSRError`: `Q` times the largest node error of `plonkError` plus the largest
sum of node errors along a path. It is at most `(Q + plonkChallenges) * e` when every node error
is at most `e` (`plonkSRError_le_uniform`). It is also at most
`Q * max (3N - 1) (4 (N - 1)) / |F| + (7N - 3) / |F|` (`plonkSRError_le`).

The uniform bound has the form `(t + k) · κ_rbr` of [ChiesaYogev2024, v1.2, Theorem 31.3.1], with
`t = Q`, `k = plonkChallenges` and `κ_rbr = e`, for the unsalted tree variant of the
state-restoration game (`srGame` in `ArkLib.Interactive.Security.StateRestoration.Game`). The
bounds correspond, but this file does not derive the cited theorem. The state-restoration
extractors have the shape of [ChiesaYogev2024, v1.2, Construction 31.3.2]: they return the output
of the round-by-round extractor on the transcript.

## Main definitions

* `Plonk.plonkSRError`: the state-restoration error at a query budget.
* `Plonk.plonkSRExtractor` and `Plonk.plonkFiatShamirExtractor`: extractors for the plain verifier
  and its Fiat–Shamir transform, for the wire relation.
* `Plonk.plonkCircuitSRExtractor` and `Plonk.plonkCircuitFiatShamirExtractor`: the same for the
  circuit relation.

## Main statements

* `Plonk.plonkSRError_le_uniform`, `Plonk.plonkSRError_le`, `Plonk.plonkSRError_zero_le`: bounds
  on the state-restoration error.
* `Plonk.run_plonkSRExtractor`, `Plonk.run_plonkFiatShamirExtractor`,
  `Plonk.plonkFiatShamirExtractor_missing`, `Plonk.run_plonkCircuitSRExtractor`,
  `Plonk.run_plonkCircuitFiatShamirExtractor`, `Plonk.plonkCircuitFiatShamirExtractor_missing`:
  the results of the extractors.
* `Plonk.plonk_srKnowledgeSoundnessWith`, `Plonk.plonk_fiatShamir_knowledgeSoundnessWith`:
  state-restoration and Fiat–Shamir knowledge soundness from `wireRelation` for the named
  extractors, with error `plonkSRError`.
* `Plonk.plonk_srKnowledgeSoundness`, `Plonk.plonk_fiatShamir_knowledgeSoundness`: the same with an
  extractor that exists.
* `Plonk.plonk_srKnowledgeSoundness_uniform`, `Plonk.plonk_fiatShamir_knowledgeSoundness_uniform`:
  the same with error `(Q + plonkChallenges) * e`.
* `Plonk.plonk_circuit_srKnowledgeSoundnessWith`,
  `Plonk.plonk_circuit_fiatShamir_knowledgeSoundnessWith`,
  `Plonk.plonk_circuit_srKnowledgeSoundness`, `Plonk.plonk_circuit_fiatShamir_knowledgeSoundness`,
  `Plonk.plonk_circuit_srKnowledgeSoundness_uniform`,
  `Plonk.plonk_circuit_fiatShamir_knowledgeSoundness_uniform`: the same six statements from
  `circuitRelation` for the verifier of `plonkCircuit`.

## Implementation notes

* **Scope.** The theorems concern the PLONK block `plonk` and its circuit form `plonkCircuit`: the
  unblinded point-evaluation polynomial IOP with its oracle messages. The Fiat–Shamir results use
  the keyed lazy random oracle (`keyedChallengeSpec`) with a cache, with no salt. The theorems say
  nothing about a polynomial commitment scheme, blinding, zero knowledge or the PLONK argument of
  [GWZC19].
* **Output witness.** The extractors read the witness from the transcript and ignore the output
  witness, so the state functions have the output witness `Unit`. Every output witness decodes to
  `()`. The terminal relation of the state functions is `Set.univ`, so the theorems hold for every
  output relation without a hypothesis.
* **Defined extractors.** `plonk_extractAlong` and `plonk_circuit_extractAlong` state only that
  the knowledge state functions exist. The state-restoration extractors are therefore defined
  directly, and a private lemma shows that each is the completed-view extractor
  (`KnowledgeStateFunction.plainSRExtractor`) of every state function with the same extraction.
* **Computability.** The state-restoration extractors are computable. `plonkSRError` is
  noncomputable only because the error is an extended real number. The Fiat–Shamir extractors
  compare input claims and plain challenge nodes. Instance search finds decidable equality on the
  input claims from that of `F`, but none on the plain challenge nodes of `plonkProtocolSpec ix`.
  The declarations that use the Fiat–Shamir extractors therefore take decidable equality on the
  plain challenge nodes as an instance argument, and the extractors run only with an instance that
  their caller supplies.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Plonk

open scoped ENNReal NNReal
open Interactive Interaction OracleComp OracleSpec PFunctor FreeM

variable {F : Type} [Field F] (ix : Index F)

/-! ## The state-restoration error -/

section Error

variable [Fintype F]

/-- **The state-restoration error of PLONK** at query budget `Q`: `Q` times the largest node
error `plonkError`, plus the largest sum of node errors along a path of `plonkProtocolSpec ix`. It
is the error of `Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness` for the node errors
`plonkError`, read on the oracle protocol (`Choreo.toPlain_srKnowledgeSoundnessWith`).
`plonkSRError_le_uniform` and `plonkSRError_le` bound it. -/
noncomputable def plonkSRError (Q : ℕ) : ℝ≥0∞ :=
  Q * (⨆ c, plonkError ix c) +
    ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles (plonkProtocolSpec ix) path, plonkError ix c

/-- **The uniform bound of the state-restoration error.** If every node error is at most `e`, the
error at query budget `Q` is at most `(Q + plonkChallenges) * e`. -/
theorem plonkSRError_le_uniform {e : ℝ≥0∞} (hε : ∀ c, plonkError ix c ≤ e) (Q : ℕ) :
    plonkSRError ix Q ≤ (Q + plonkChallenges : ℕ) * e :=
  OracleProtocolSpec.srError_le_uniform (plonkProtocolSpec ix) hε
    (card_challengeNodesOn_le_plonkChallenges ix) Q

/-- **The closed bound of the state-restoration error.** The error at query budget `Q` is at most
`Q * max (3N - 1) (4 (N - 1)) / |F| + (7N - 3) / |F|`: every node error is at most
`max (3N - 1) (4 (N - 1)) / |F|` (`plonkError_le`), and the errors along every path sum to at
most `(7N - 3) / |F|` (`sum_plonkError_le`). -/
theorem plonkSRError_le (Q : ℕ) :
    plonkSRError ix Q ≤
      Q * ((((max (3 * ix.N - 1) (4 * (ix.N - 1)) : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) +
        ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  add_le_add (mul_le_mul_right (iSup_le (plonkError_le ix)) _) (iSup_le (sum_plonkError_le ix))

/-- **The state-restoration error with no queries** is at most `(7N - 3) / |F|`. -/
theorem plonkSRError_zero_le :
    plonkSRError ix 0 ≤ ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  (plonkSRError_le ix 0).trans_eq (by simp)

end Error

/-! ## The extractors of the plain verifier -/

section Corollaries

/-- The public input and the empty input oracle that the PLONK extractors read. -/
abbrev ExtractInput :=
  (Fin ix.ℓ → F) × OracleBundle.empty.Data

/-- The output of the PLONK verifier: the output statement `()` and no output oracles. -/
abbrev ExtractOutput := OracleVerifier.Output Unit OracleBundle.empty

/-- The plain PLONK verifier has no external oracles. -/
abbrev plonkAmbient := ([]ₒ : OracleSpec PEmpty.{1})

section StateRestoration

variable {WitOut : ExtractInput ix → Path (plonkProtocolSpec ix).toPlain → Type}

/-- **The state-restoration extractor of PLONK.** On the completed plain view of a path, it makes
no queries and returns `some` of the wire table of round 1 of the oracle transcript of the view.
It ignores the input, the output witness and both query logs. -/
def plonkSRExtractor : SRExtractor plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
    (Wires ix) WitOut where
  extract _ _ view _ _ _ :=
    OptionT.mk (pure (some ((plonkProtocolSpec ix).ofPlainTranscript view.val).1))

/-- For any logs, the state-restoration extractor returns `some` of the wire table of round 1 of
the oracle transcript of the completed view. -/
theorem run_plonkSRExtractor (x : ExtractInput ix) (path : Path (plonkProtocolSpec ix).toPlain)
    (view : TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path) (out : WitOut x path)
    (proverLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (verifyLog : QueryLog plonkAmbient) :
    ((plonkSRExtractor ix (WitOut := WitOut)).extract x path view out proverLog verifyLog).run =
      pure (some ((plonkProtocolSpec ix).ofPlainTranscript view.val).1) :=
  rfl

/-- **The state-restoration extractor of PLONK for the circuit relation.** On the input `(x, ())`
and the completed plain view of a path, it makes no queries and returns `some` of the private
assignment `circuitWitness ix x a`, decoded from the wire table `a` of round 1 of the oracle
transcript of the view. It ignores the output witness and both query logs. -/
def plonkCircuitSRExtractor : SRExtractor plonkAmbient (ExtractInput ix)
    (plonkProtocolSpec ix).toPlain (Fin (ix.m - ix.ℓ) → F) WitOut where
  extract x _ view _ _ _ :=
    OptionT.mk (pure (some (circuitWitness ix x.1
      ((plonkProtocolSpec ix).ofPlainTranscript view.val).1)))

/-- For any logs, the state-restoration extractor for the circuit relation returns `some` of the
private assignment decoded from the wire table of round 1 of the oracle transcript of the completed
view. -/
theorem run_plonkCircuitSRExtractor (x : ExtractInput ix)
    (path : Path (plonkProtocolSpec ix).toPlain)
    (view : TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path) (out : WitOut x path)
    (proverLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (verifyLog : QueryLog plonkAmbient) :
    ((plonkCircuitSRExtractor ix (WitOut := WitOut)).extract
      x path view out proverLog verifyLog).run =
      pure (some (circuitWitness ix x.1 ((plonkProtocolSpec ix).ofPlainTranscript view.val).1)) :=
  rfl

/-- A knowledge state function that extracts `e stmt tr` along every full transcript `tr` has, for
the decoder that returns `()`, the completed-view extractor that returns `some` of `e stmt tr` on
the oracle transcript `tr` of the view. -/
private theorem plainSRExtractor_eq {WitIn : Type} {relIn : ExtractInput ix → WitIn → Prop}
    {validOutput : ExtractInput ix → OracleTranscript (plonkProtocolSpec ix) → Unit → Prop}
    (K : KnowledgeStateFunction oracleRoles (plonkProtocolSpec ix) (ExtractInput ix)
      (fun _ _ => Unit) (fun _ => WitIn) relIn validOutput)
    (e : ExtractInput ix → OracleTranscript (plonkProtocolSpec ix) → WitIn)
    (hext : ∀ stmt tr, K.extractAlong stmt tr () = some (e stmt tr)) :
    K.plainSRExtractor (ambient := plonkAmbient) (WitOut := WitOut) (fun _ _ _ => some ()) =
      ⟨fun stmt _ v _ _ _ =>
        OptionT.mk (pure (some (e stmt ((plonkProtocolSpec ix).ofPlainTranscript v.val))))⟩ := by
  unfold KnowledgeStateFunction.plainSRExtractor
  congr
  funext stmt path view out proverLog verifierLog
  simp [hext]

end StateRestoration

section FiatShamir

variable [DecidableEq F]
  {WitOut : Transcript (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) → Type}
  [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]

/-- **The Fiat–Shamir extractor of PLONK**: `plonkSRExtractor` on the view that it reconstructs
from the verifier log (`SRExtractor.toNARG`). It fails when a required entry is missing. -/
def plonkFiatShamirExtractor :
    Extractor.StraightLine (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain)
      (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) (ExtractInput ix) (Wires ix)
      WitOut :=
  (plonkSRExtractor ix (WitOut := fun _ path => WitOut ⟨path, ()⟩)).toNARG

/-- If the verifier log reconstructs the view, the Fiat–Shamir extractor returns `some` of the
wire table of round 1 of the oracle transcript of that view. -/
theorem run_plonkFiatShamirExtractor (x : ExtractInput ix)
    (path : Path (plonkProtocolSpec ix).toPlain)
    (view : TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path) (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (h : completeFromLog x path verifyLog = some view) :
    (plonkFiatShamirExtractor ix (WitOut := WitOut) x ⟨path, ()⟩ out proverLog verifyLog).run =
      pure (some ((plonkProtocolSpec ix).ofPlainTranscript view.val).1) := by
  simp only [plonkFiatShamirExtractor, SRExtractor.toNARG, h]
  exact run_plonkSRExtractor ix (WitOut := fun _ path => WitOut ⟨path, ()⟩)
    x path view out proverLog verifyLog.fst

/-- If the verifier log lacks a required entry, the Fiat–Shamir extractor fails. -/
theorem plonkFiatShamirExtractor_missing (x : ExtractInput ix)
    (path : Path (plonkProtocolSpec ix).toPlain) (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (h : completeFromLog x path verifyLog = none) :
    plonkFiatShamirExtractor ix (WitOut := WitOut) x ⟨path, ()⟩ out proverLog verifyLog =
      failure := by
  simp only [plonkFiatShamirExtractor, SRExtractor.toNARG, h]

/-- **The Fiat–Shamir extractor of PLONK for the circuit relation**: `plonkCircuitSRExtractor` on
the view that it reconstructs from the verifier log (`SRExtractor.toNARG`). It fails when a
required entry is missing. -/
def plonkCircuitFiatShamirExtractor :
    Extractor.StraightLine (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain)
      (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) (ExtractInput ix)
      (Fin (ix.m - ix.ℓ) → F) WitOut :=
  (plonkCircuitSRExtractor ix (WitOut := fun _ path => WitOut ⟨path, ()⟩)).toNARG

/-- If the verifier log reconstructs the view, the Fiat–Shamir extractor for the circuit relation
returns `some` of the private assignment decoded from the wire table of round 1 of the oracle
transcript of that view. -/
theorem run_plonkCircuitFiatShamirExtractor (x : ExtractInput ix)
    (path : Path (plonkProtocolSpec ix).toPlain)
    (view : TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path) (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (h : completeFromLog x path verifyLog = some view) :
    (plonkCircuitFiatShamirExtractor ix (WitOut := WitOut)
      x ⟨path, ()⟩ out proverLog verifyLog).run =
      pure (some
        (circuitWitness ix x.1 ((plonkProtocolSpec ix).ofPlainTranscript view.val).1)) := by
  simp only [plonkCircuitFiatShamirExtractor, SRExtractor.toNARG, h]
  exact run_plonkCircuitSRExtractor ix (WitOut := fun _ path => WitOut ⟨path, ()⟩)
    x path view out proverLog verifyLog.fst

/-- If the verifier log lacks a required entry, the Fiat–Shamir extractor for the circuit relation
fails. -/
theorem plonkCircuitFiatShamirExtractor_missing (x : ExtractInput ix)
    (path : Path (plonkProtocolSpec ix).toPlain) (out : WitOut ⟨path, ()⟩)
    (proverLog verifyLog : QueryLog (plonkAmbient +
      keyedChallengeSpec (ExtractInput ix) (plonkProtocolSpec ix).toPlain))
    (h : completeFromLog x path verifyLog = none) :
    plonkCircuitFiatShamirExtractor ix (WitOut := WitOut) x ⟨path, ()⟩ out proverLog verifyLog =
      failure := by
  simp only [plonkCircuitFiatShamirExtractor, SRExtractor.toNARG, h]

end FiatShamir

end Corollaries

/-! ## State restoration and Fiat–Shamir for the wire relation -/

section Transfers

variable [DecidableEq F] [Fintype F] [SampleableType F]

/-- **State-restoration knowledge soundness of PLONK with the named extractor.** When `F` is a
finite field and every challenge is uniform, the extractor `plonkSRExtractor` makes the plain
verifier of `plonk ix` state-restoration knowledge sound from `wireRelation` to every output
relation, at every query budget `Q`, with error `plonkSRError ix Q`. All keyed challenge queries
must count toward the budget. This is `Choreo.toPlain_srKnowledgeSoundnessWith` for the knowledge
state function of `plonk_extractAlong`. -/
theorem plonk_srKnowledgeSoundnessWith
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {Payload WitOut : ExtractInput ix → Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, ExtractOutput → DecodedWit → WitOut stmt path}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundnessWith (Out := Payload) world
      counts {q | wireRelation ix q.1 q.2} outputRelation statement witness readWitness
      (plonkSRExtractor ix) Q (plonkSRError ix Q) := by
  obtain ⟨K, hK, hext⟩ := plonk_extractAlong ix
  have hs := Choreo.toPlain_srKnowledgeSoundnessWith (W := fun _ _ => Unit)
    (inputRelation := {q | wireRelation ix q.1 q.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ out _ => out ∈ Set.univ) (errorAt := plonkError ix) (counts := counts)
    (Payload := Payload) (WitOut := WitOut) (statement := statement) (witness := witness)
    (readWitness := readWitness) (Choreo.oracleVerifier (plonk ix)) world K hK
    (fun _ tr _ => tr.1) (fun stmt tr _ => hext stmt tr) (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) hcounts Q
  rw [plainSRExtractor_eq ix K (fun _ tr => tr.1) hext] at hs
  exact hs

/-- **State-restoration knowledge soundness of PLONK** at query budget `Q` with error
`plonkSRError ix Q`, for the trivial read of output witnesses. -/
theorem plonk_srKnowledgeSoundness
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput ix → Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundness (Out := Payload) world
      counts {q | wireRelation ix q.1 q.2} outputRelation statement witness
      (fun _ _ _ _ => ()) Q (plonkSRError ix Q) :=
  ⟨_, plonk_srKnowledgeSoundnessWith ix world Q hcounts⟩

/-- **State-restoration knowledge soundness of PLONK with a uniform node bound.** If every node
error is at most `e`, the statement of `plonk_srKnowledgeSoundness` holds with error
`(Q + plonkChallenges) * e` (`plonkSRError_le_uniform`). -/
theorem plonk_srKnowledgeSoundness_uniform
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput ix → Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, plonkError ix c ≤ e) :
    (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundness (Out := Payload) world
      counts {q | wireRelation ix q.1 q.2} outputRelation statement witness
      (fun _ _ _ _ => ()) Q ((Q + plonkChallenges : ℕ) * e) :=
  (Choreo.oracleVerifier (plonk ix)).toPlain.srKnowledgeSoundness_mono world counts
    (plonk_srKnowledgeSoundness ix world Q hcounts) le_rfl (plonkSRError_le_uniform ix hε Q)

/-- **Fiat–Shamir knowledge soundness of PLONK with the named extractor.** When `F` is a finite
field and every challenge is uniform, the extractor `plonkFiatShamirExtractor` makes the
Fiat–Shamir transform of the plain verifier of `plonk ix` knowledge sound from `wireRelation` to
every output relation, for every output decoder `dec`, at every query budget `Q`, with error
`plonkSRError ix Q`. All keyed challenge queries must count toward the budget. This is
`Choreo.toPlain_fiatShamir_knowledgeSoundnessWith` for the knowledge state function of
`plonk_extractAlong`. -/
theorem plonk_fiatShamir_knowledgeSoundnessWith
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) → Type}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (dec : ExtractInput ix →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith (Choreo.oracleVerifier (plonk ix)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | wireRelation ix q.1 q.2} outputRelation Q dec
      (plonkFiatShamirExtractor ix) (plonkSRError ix Q) := by
  obtain ⟨K, hK, hext⟩ := plonk_extractAlong ix
  have hs := Choreo.toPlain_fiatShamir_knowledgeSoundnessWith (W := fun _ _ => Unit)
    (inputRelation := {q | wireRelation ix q.1 q.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ out _ => out ∈ Set.univ) (errorAt := plonkError ix) (counts := counts)
    (ProverOut := ProverOut) (WitOut := WitOut) (Choreo.oracleVerifier (plonk ix)) world dec K hK
    (fun _ tr _ => tr.1) (fun stmt tr _ => hext stmt tr) (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) hcounts Q
  rw [plainSRExtractor_eq ix K (fun _ tr => tr.1) hext] at hs
  exact hs

/-- **Fiat–Shamir knowledge soundness of PLONK**: one extractor has error `plonkSRError ix Q` at
every query budget `Q`. -/
theorem plonk_fiatShamir_knowledgeSoundness
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) → Type}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (dec : ExtractInput ix →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonk ix)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | wireRelation ix q.1 q.2} outputRelation dec
      (plonkSRError ix) :=
  ⟨_, plonk_fiatShamir_knowledgeSoundnessWith ix world dec hcounts⟩

/-- **Fiat–Shamir knowledge soundness of PLONK with a uniform node bound.** If every node error is
at most `e`, the statement of `plonk_fiatShamir_knowledgeSoundness` holds with error
`(Q + plonkChallenges) * e` at every query budget `Q` (`plonkSRError_le_uniform`). -/
theorem plonk_fiatShamir_knowledgeSoundness_uniform
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) → Type}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (dec : ExtractInput ix →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, plonkError ix c ≤ e) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonk ix)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | wireRelation ix q.1 q.2} outputRelation dec
      (fun Q => (Q + plonkChallenges : ℕ) * e) :=
  ⟨_, fun Q adv =>
    have h := plonk_fiatShamir_knowledgeSoundnessWith ix world dec hcounts Q adv
    ⟨h.1, h.2.1, h.2.2.trans (plonkSRError_le_uniform ix hε Q)⟩⟩

end Transfers

/-! ## State restoration and Fiat–Shamir for the circuit relation -/

section CircuitTransfers

variable [DecidableEq F] [Fintype F] [SampleableType F]

/-- **State-restoration knowledge soundness of PLONK for the circuit relation, with the named
extractor.** When `F` is a finite field and every challenge is uniform, the extractor
`plonkCircuitSRExtractor` makes the plain verifier of `plonkCircuit ix` state-restoration
knowledge sound from `circuitRelation` to every output relation, at every query budget `Q`, with
error `plonkSRError ix Q`. All keyed challenge queries must count toward the budget. This is
`Choreo.toPlain_srKnowledgeSoundnessWith` for the knowledge state function of
`plonk_circuit_extractAlong`. -/
theorem plonk_circuit_srKnowledgeSoundnessWith
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {Payload WitOut : ExtractInput ix → Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, ExtractOutput → DecodedWit → WitOut stmt path}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundnessWith (Out := Payload)
      world counts {q | circuitRelation ix q.1 q.2} outputRelation statement witness readWitness
      (plonkCircuitSRExtractor ix) Q (plonkSRError ix Q) := by
  obtain ⟨K, hK, hext⟩ := plonk_circuit_extractAlong ix
  have hs := Choreo.toPlain_srKnowledgeSoundnessWith (W := fun _ _ => Unit)
    (inputRelation := {q | circuitRelation ix q.1 q.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ out _ => out ∈ Set.univ) (errorAt := plonkError ix) (counts := counts)
    (Payload := Payload) (WitOut := WitOut) (statement := statement) (witness := witness)
    (readWitness := readWitness) (Choreo.oracleVerifier (plonkCircuit ix)) world K hK
    (fun stmt tr _ => circuitWitness ix stmt.1 tr.1) (fun stmt tr _ => hext stmt tr)
    (fun _ _ _ => some ()) (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) hcounts Q
  rw [plainSRExtractor_eq ix K (fun stmt tr => circuitWitness ix stmt.1 tr.1) hext] at hs
  exact hs

/-- **State-restoration knowledge soundness of PLONK for the circuit relation** at query budget
`Q` with error `plonkSRError ix Q`, for the trivial read of output witnesses. -/
theorem plonk_circuit_srKnowledgeSoundness
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput ix → Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) :
    (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundness (Out := Payload) world
      counts {q | circuitRelation ix q.1 q.2} outputRelation statement witness
      (fun _ _ _ _ => ()) Q (plonkSRError ix Q) :=
  ⟨_, plonk_circuit_srKnowledgeSoundnessWith ix world Q hcounts⟩

/-- **State-restoration knowledge soundness of PLONK for the circuit relation with a uniform node
bound.** If every node error is at most `e`, the statement of `plonk_circuit_srKnowledgeSoundness`
holds with error `(Q + plonkChallenges) * e` (`plonkSRError_le_uniform`). -/
theorem plonk_circuit_srKnowledgeSoundness_uniform
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {Payload : ExtractInput ix → Path (plonkProtocolSpec ix).toPlain → Type}
    {statement : SROutcome plonkAmbient (ExtractInput ix) (plonkProtocolSpec ix).toPlain
      Payload ExtractOutput → Option ExtractOutput}
    {witness : ∀ stmt path, TranscriptAt plainRoles (plonkProtocolSpec ix).toPlain path →
      ExtractOutput → Payload stmt path → Option DecodedWit}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (Q : ℕ) (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, plonkError ix c ≤ e) :
    (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundness (Out := Payload) world
      counts {q | circuitRelation ix q.1 q.2} outputRelation statement witness
      (fun _ _ _ _ => ()) Q ((Q + plonkChallenges : ℕ) * e) :=
  (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.srKnowledgeSoundness_mono world counts
    (plonk_circuit_srKnowledgeSoundness ix world Q hcounts) le_rfl
    (plonkSRError_le_uniform ix hε Q)

/-- **Fiat–Shamir knowledge soundness of PLONK for the circuit relation, with the named
extractor.** When `F` is a finite field and every challenge is uniform, the extractor
`plonkCircuitFiatShamirExtractor` makes the Fiat–Shamir transform of the plain verifier of
`plonkCircuit ix` knowledge sound from `circuitRelation` to every output relation, for every
output decoder `dec`, at every query budget `Q`, with error `plonkSRError ix Q`. All keyed
challenge queries must count toward the budget. This is
`Choreo.toPlain_fiatShamir_knowledgeSoundnessWith` for the knowledge state function of
`plonk_circuit_extractAlong`. -/
theorem plonk_circuit_fiatShamir_knowledgeSoundnessWith
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) → Type}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (dec : ExtractInput ix →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith
      (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.fiatShamir (world.prod (.cached _)) counts
      {q | circuitRelation ix q.1 q.2} outputRelation Q dec (plonkCircuitFiatShamirExtractor ix)
      (plonkSRError ix Q) := by
  obtain ⟨K, hK, hext⟩ := plonk_circuit_extractAlong ix
  have hs := Choreo.toPlain_fiatShamir_knowledgeSoundnessWith (W := fun _ _ => Unit)
    (inputRelation := {q | circuitRelation ix q.1 q.2}) (outputRelation := outputRelation)
    (relOut := fun _ _ out _ => out ∈ Set.univ) (errorAt := plonkError ix) (counts := counts)
    (ProverOut := ProverOut) (WitOut := WitOut) (Choreo.oracleVerifier (plonkCircuit ix)) world
    dec K hK (fun stmt tr _ => circuitWitness ix stmt.1 tr.1) (fun stmt tr _ => hext stmt tr)
    (fun _ _ _ => some ()) (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) hcounts Q
  rw [plainSRExtractor_eq ix K (fun stmt tr => circuitWitness ix stmt.1 tr.1) hext] at hs
  exact hs

/-- **Fiat–Shamir knowledge soundness of PLONK for the circuit relation**: one extractor has error
`plonkSRError ix Q` at every query budget `Q`. -/
theorem plonk_circuit_fiatShamir_knowledgeSoundness
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) → Type}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (dec : ExtractInput ix →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | circuitRelation ix q.1 q.2} outputRelation dec
      (plonkSRError ix) :=
  ⟨_, plonk_circuit_fiatShamir_knowledgeSoundnessWith ix world dec hcounts⟩

/-- **Fiat–Shamir knowledge soundness of PLONK for the circuit relation with a uniform node
bound.** If every node error is at most `e`, the statement of
`plonk_circuit_fiatShamir_knowledgeSoundness` holds with error `(Q + plonkChallenges) * e` at
every query budget `Q` (`plonkSRError_le_uniform`). -/
theorem plonk_circuit_fiatShamir_knowledgeSoundness_uniform
    [DecidableEq (ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)]
    {DecodedWit : Type} {outputRelation : Set (ExtractOutput × DecodedWit)}
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput ix ×
      ChallengeNode plainRoles (plonkProtocolSpec ix).toPlain)) → Prop} [DecidablePred counts]
    {ProverOut WitOut :
      Transcript (ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain)) → Type}
    (world : StatefulOracle unifSpec plonkAmbient) [Nonempty world.State]
    (dec : ExtractInput ix →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (Path (plonkProtocolSpec ix).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) ExtractOutput DecodedWit)
    (hcounts : ∀ key, counts (.inr (.inr key))) {e : ℝ≥0∞}
    (hε : ∀ c, plonkError ix c ≤ e) :
    NARG.Verifier.knowledgeSoundness (Choreo.oracleVerifier (plonkCircuit ix)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {q | circuitRelation ix q.1 q.2} outputRelation dec
      (fun Q => (Q + plonkChallenges : ℕ) * e) :=
  ⟨_, fun Q adv =>
    have h := plonk_circuit_fiatShamir_knowledgeSoundnessWith ix world dec hcounts Q adv
    ⟨h.1, h.2.1, h.2.2.trans (plonkSRError_le_uniform ix hε Q)⟩⟩

end CircuitTransfers

end Plonk
