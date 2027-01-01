/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Game
public import ArkLib.Interactive.Security.Implications.RoundByRound

/-!
# Adaptive soundness of interactive BCS

Adaptive soundness of the compiler generalizes Theorem 24.3.1 of [ChiesaYogev2024] to
functional commitments. The extraction games account for adaptive selection of oracle schemes.
Stability lets the reduction check the selected opening alone in the shared world.

## Main statements

* `bcs_boundedSoundness` bounds the error by the source error plus the sum of the
  extraction errors.
* `bcs_boundedSoundness_clear` preserves the source error without a read bound.
* `bcs_boundedSoundness_of_rbr` starts from round-by-round soundness.

## Implementation notes

The reduction first samples a statement and the private state for its source prover.
This first draw adds no error because the source theorem holds uniformly in the input.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Theorem 24.3.1 and Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

variable (world : StatefulOracle unifSpec ambient) (V : OracleVerifier p S T B .empty)
  (L : Set (S × B.Data)) (K : Set T) (ε : ℝ≥0∞) (t : ℕ)
  [∀ c, SampleableType (challengeSpec oracleRoles p c)]

/-- Test source failure from the transcript, without relying on a compiled verdict. -/
private def sourceFailure (x : S × B.Data) (tr : OracleTranscript p) : Prop :=
  x ∉ L ∧ ∃ y, V.verifyWith x.1 (toView p tr) (x.2, viewMessages p tr) = some y ∧ y ∈ K

/-- The online transcript has the same soundness guarantee as the source prover. -/
private theorem sourceFailure_le (s : Schemes ambient p) (d : Budgets s)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
    {O : Transcript (protocol s) → Type}
    (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)
    (source : V.nonAdaptiveSoundness L {y | y.1 ∈ K} ε) :
    Pr{let z ← traceRun s world V adv}[sourceFailure V L K z.input
      (extractTranscript s d.extractors z.obs.1 z.cut)] ≤ ε := by
  rw [coupling s d world V adv (fun x tr _ => sourceFailure V L K x tr)]
  have bound := V.soundness_of_randomInput (challengeQueryImpl oracleRoles p)
    (choose s world adv) (reductionProver s world d.extractors adv) source
  refine (prEvent_mono_of_support _ _ _ ?_).trans bound
  rintro z hz ⟨hx, y, hy, hk⟩
  refine ⟨hx, (y, ()), ?_, hk⟩
  rw [source_verdict_eq s d world V adv hz, hy]
  rfl

/-- A successful compiled attack yields a source attack unless the compiled verifier accepts
despite an extraction failure. -/
private theorem trace_failure_le (s : Schemes ambient p) (d : Budgets s)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)] (δ : ℝ≥0∞)
    {O : Transcript (protocol s) → Type}
    (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)
    (source : V.nonAdaptiveSoundness L {y | y.1 ∈ K} ε)
    (failures :
      Pr{let z ← traceRun s world V adv}[AcceptedExtractionFailure s d (fun _ => True) z] ≤ δ) :
    Pr{let z ← traceRun s world V adv}[z.input ∉ L ∧ ∃ y, z.obs.2.2 = some y ∧ y ∈ K] ≤ ε + δ := by
  let reduced := fun z : Trace ambient (protocol s) O (S × B.Data) T =>
    sourceFailure V L K z.input (extractTranscript s d.extractors z.obs.1 z.cut)
  refine (prEvent_mono_of_support _ _ (fun z =>
    reduced z ∨ AcceptedExtractionFailure s d (fun _ => True) z) ?_).trans
      ((prEvent_or_le _ _ _).trans (add_le_add (sourceFailure_le world V L K ε s d adv source)
        failures))
  rintro z hz ⟨hx, y, hy, hk⟩
  by_cases h : AcceptedExtractionFailure s d (fun _ => True) z
  · exact Or.inr h
  · exact Or.inl ⟨hx, y, (source_accepts_of_compiled_accepts s d world V adv z y hz hy h).2, hk⟩

/-- Transfer the fixed-input source guarantee to every bounded adaptive prover, given
a bound on the joint probability of acceptance and extraction failure. This also applies when
the compiled verifier checks for free. -/
private theorem boundedSoundness_of_failure_bound (s : Schemes ambient p) (d : Budgets s)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)] (δ : ℝ≥0∞)
    (source : V.nonAdaptiveSoundness L {y | y.1 ∈ K} ε)
    (failures : ∀ {O : Transcript (protocol s) → Type}
      (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O),
      IsQueryBoundP adv.program (AdaptiveProver.worldSelector (fun _ => True)) t →
      Pr{let z ← traceRun s world V adv}[AcceptedExtractionFailure s d (fun _ => True) z] ≤ δ) :
    (verifier s V).boundedSoundness world (fun _ => True) L K t (ε + δ) := by
  intro O (adv : BoundedAdaptiveProver ambient (S × B.Data) (protocol s) O (fun _ => True) t)
  let : MeasurableSpace ((S × B.Data) × Outcome plainRoles (protocol s) O T) := ⊤
  let fail := fun z : (S × B.Data) × Outcome plainRoles (protocol s) O T =>
    z.1 ∉ L ∧ ∃ y, z.2.2.2 = some y ∧ y ∈ K
  have h := trace_failure_le world V L K ε s d δ adv.val source (failures adv.val adv.property)
  have eq := prEvent_map (traceRun s world V adv.val) (fun z => (z.input, z.obs)) fail
  rw [traceRun_marginal, prEvent_eq_evalDist_of_discrete] at eq
  exact eq.le.trans h

/-- Clear commitments preserve the source error at every adaptive prover budget. -/
theorem bcs_boundedSoundness_clear (eqs : Comparisons p)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol (clearSchemes ambient eqs)) c)]
    (source : V.nonAdaptiveSoundness L {y | y.1 ∈ K} ε) :
    (verifier (clearSchemes ambient eqs) V).boundedSoundness world (fun _ => True) L K t ε := by
  rw [← add_zero ε]
  refine boundedSoundness_of_failure_bound world V L K ε t _
    (clearBudgets ambient eqs) 0 source ?_
  intro O adv _
  exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun _ hz =>
    clear_noExtractionFailure world V eqs adv hz)

variable (s : Schemes ambient p) (d : Budgets s) (C : ExtractionGames s d)
  [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]

/-- Suppose the source has soundness error at most `ε` and every supported decision log
respects the read bound at each oracle node. Each oracle scheme must satisfy stability,
its verification cost bound and online batch extractability. Then any adaptive prover making
at most `t` world queries chooses an input outside `L` and obtains an accepted output in `K`
with probability at most `ε + C.error t`. -/
theorem bcs_boundedSoundness (source : V.nonAdaptiveSoundness L {y | y.1 ∈ K} ε)
    (reads : ReadBound s d V) (extractable : OnlineExtractable s d world C) :
    (verifier s V).boundedSoundness world (fun _ => True) L K t (ε + C.error t) := by
  exact boundedSoundness_of_failure_bound world V L K ε t s d (C.error t) source
    fun adv h => extractionFailure_le_error s d world V adv C t h reads extractable

/-- With at most `k` challenges per source path and node errors at most `e`, the source
contribution to the compiled error is at most `k • e`. -/
theorem bcs_boundedSoundness_of_rbr (err : ChallengeNode oracleRoles p → ℝ≥0∞) (e : ℝ≥0∞) (k : ℕ)
    (source : V.rbrSoundnessUsing (challengeQueryImpl oracleRoles p) L {y | y.1 ∈ K} err)
    (node : ∀ c, err c ≤ e) (count : ∀ r, (challengeNodesOn oracleRoles p r).card ≤ k)
    (reads : ReadBound s d V) (extractable : OnlineExtractable s d world C) :
    (verifier s V).boundedSoundness world (fun _ => True) L K t
      (k • e + C.error t) := by
  exact bcs_boundedSoundness world V L K (k • e) t s d C
    (OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform source node count)
    reads extractable

end Interactive.BCS
