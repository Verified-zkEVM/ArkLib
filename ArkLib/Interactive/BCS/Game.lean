/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Execution
public import ArkLib.Interactive.BCS.Clear
public import ArkLib.Interactive.BCS.Coupling
public import ArkLib.Interactive.BCS.Bounds
public import ArkLib.Interactive.BCS.SchemeGame
public import VCVio.OracleComp.EvalDist.Sum
public import ArkLib.Interactive.Security.Implications.RandomInput

/-!
# Bounding the probability of extraction failure on accepting runs

## Main statements

* `source_accepts_of_compiled_accepts` shows that if the compiled verifier accepts and
  extraction succeeds at every oracle node, the source verifier accepts the online transcript.
  This transcript agrees with extraction from the final log.
* `extractionFailure_le_error` bounds the joint probability of acceptance and any extraction
  failure by the sum of the errors of the extraction games.

## Implementation notes

The sum ranges over all labels, even for protocols that branch on public values.
We exchange sums of nonnegative masses to allow arbitrary label types.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

open FunctionalCommitment

variable (s : Schemes ambient p) (d : Budgets s) (world : StatefulOracle unifSpec ambient)
  {O : Transcript (protocol s) → Type}

variable (V : OracleVerifier p S T B .empty)
  [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
  (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)

/-- Every defined answer in an honest table is correct, including repeated keys. -/
private theorem lookup_correct (eqQ : DecidableEq I.Query) (x : X) (q : I.Query)
    (qs : List I.Query) (y : I.spec q)
    (h : lookup (I := I) eqQ q qs (I.batch.answer x qs) = some y) : I.answer x q = y := by
  induction qs with
  | nil => cases h
  | cons a qs ih =>
    rw [lookup] at h
    split at h
    · subst a
      exact Option.some.inj h
    · exact ih h

/-- Full view together with the message data at its path. -/
private abbrev ViewData (p : OracleProtocolSpec) :=
  (v : ViewTranscript p) × (oracleMessageBundle p v.path).Data

/-- Package a transcript's view with its dependent message data. -/
private def unpack (p : OracleProtocolSpec) (tr : OracleTranscript p) :
    (v : ViewTranscript p) × (oracleMessageBundle p v.path).Data :=
  ⟨toView p tr, viewMessages p tr⟩

omit [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)] in
/-- If extraction succeeds, all defined answers agree with the extracted messages. Extraction
from the final log gives the same transcript even for oracle messages that the verifier never
queried. -/
private theorem rebuild_of_no_failure (v : ViewTranscript p) (cm : Commitments s v.path)
    (c : Claims s v.path) (logs : ℕ → QueryLog ambient) (last : QueryLog ambient)
    (good : ¬ ExtractionFailure s d (fun _ => True) v cm c logs last) :
    let tr := rebuild s d.extractors v cm logs
    tr = rebuild s d.extractors v cm (fun _ => last) ∧
      ∃ data : (oracleMessageBundle p v.path).Data, unpack p tr = ⟨v, data⟩ ∧
        ∀ q y, answers s v.path c q = some y →
          (oracleMessageBundle p v.path).answer data q = y := by
  induction p generalizing logs with
  | pure =>
    cases v
    exact ⟨rfl, (), rfl, fun q => nomatch q⟩
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, v⟩ := v
      obtain ⟨he, data, hv, ha⟩ := ih x (s x) (fun i => d ⟨x, i⟩) v cm c
        (fun n => logs (n + 1)) good
      exact ⟨congrArg (fun tr => (⟨x, tr⟩ : OracleTranscript (.message X next))) he,
        data, congrArg (fun z : ViewData (next x) =>
          (⟨⟨x, z.1⟩, z.2⟩ : ViewData (.message X next))) hv, ha⟩
    | challenge X =>
      obtain ⟨x, v⟩ := v
      obtain ⟨he, data, hv, ha⟩ := ih () s d v cm c logs good
      exact ⟨congrArg (fun tr => (⟨x, tr⟩ : OracleTranscript (.challenge X (next ())))) he, data,
        congrArg (fun z : ViewData (next ()) =>
          (⟨⟨x, z.1⟩, z.2⟩ : ViewData (.challenge X (next ())))) hv, ha⟩
    | oracle X I =>
      obtain ⟨⟨⟩, v⟩ := v
      rw [ExtractionFailure] at good
      obtain ⟨head, tail⟩ := not_or.mp good
      have hh := not_or.mp (fun h => head ⟨trivial, h⟩)
      have agree := not_not.mp hh.1
      have stable := not_not.mp hh.2
      obtain ⟨he, data, hv, ha⟩ := ih () s.2 (fun i => d (.inr i)) v cm.2 c.2
        (fun n => logs (n + 1)) tail
      let x := (d (.inl ())).ext.extract s.1.pp cm.1 (logs 0)
      refine ⟨congrArg₂ (fun y tr => (⟨y, tr⟩ : OracleTranscript (.oracle X I (next ()))))
        stable he, (x, data),
        congrArg (fun z : ViewData (next ()) =>
          (⟨⟨(), z.1⟩, (x, z.2)⟩ : ViewData (.oracle X I (next ())))) hv, ?_⟩
      rintro (q | q) y hy
      · change lookup (I := I) s.1.eqQ q c.1.1 c.1.2 = some y at hy
        rw [agree] at hy
        exact lookup_correct (I := I) s.1.eqQ x q c.1.1 y hy
      · exact ha q y hy

/-- Dropping the two logs recovers the adaptive experiment, including the chosen input. -/
theorem traceRun_marginal :
    (fun z => (z.input, z.obs)) <$> traceRun s world V adv =
      (world.prod (.fresh _)).experiment ((verifier s V).adaptiveRun adv) := by
  rw [traceRun, ← StatefulOracle.experiment_map, Verifier.adaptiveRun]
  congr 1
  conv_rhs =>
    arg 1
    apply (fst_map_withWorldQueryLog _).symm
  rw [bind_map_left, _root_.map_bind]
  refine bind_congr fun ⟨⟨input, state⟩, log⟩ => ?_
  simp only [← Verifier.runWithLog_fst, ← Verifier.runWithProverLogSegments_concat,
    _root_.map_bind, LawfulApplicative.map_pure, Functor.map_map]
  rw [map_eq_pure_bind]

/-- The verdict on every supported source run is determined by the transcript. -/
theorem source_verdict_eq [∀ c, SampleableType (challengeSpec oracleRoles p c)]
    {z} (hz : z ∈ support ((StatefulOracle.fresh _).experiment
      (OracleVerifier.withRandomInput (choose s world adv)
        (reductionProver s world d.extractors adv) (fun x => V.run x.1 x.2)))) :
    z.2.2.2 = (V.verifyWith z.1.1 (toView p z.2.1) (z.1.2, viewMessages p z.2.1)).map
      (fun y => (y, ())) := by
  have h := StatefulOracle.support_experiment_subset _ _ hz
  rw [OracleVerifier.withRandomInput, mem_support_bind_iff] at h
  obtain ⟨⟨x, _⟩, _, hx⟩ := h
  rw [_root_.support_map] at hx
  obtain ⟨_, ho, rfl⟩ := hx
  rw [OracleVerifier.run_eq, mem_support_bind_iff] at ho
  obtain ⟨⟨tr, out, _⟩, _, he⟩ := ho
  simp only [mem_support_pure_iff] at he
  obtain rfl := he
  rfl

/-- If the compiled verifier accepts and extraction succeeds, the source verifier accepts
with the same output. This implication is one-way. Online extraction and extraction from the
final log give the same source transcript, even at oracle nodes with no queries. -/
theorem source_accepts_of_compiled_accepts
    (z : Trace ambient (protocol s) O (S × B.Data) T) (out : T)
    (hz : z ∈ support (traceRun s world V adv)) (accept : z.obs.2.2 = some out)
    (good : ¬ AcceptedExtractionFailure s d (fun _ => True) z) :
    let tr := extractTranscript s d.extractors z.obs.1 z.cut
    tr = extractTranscript s d.extractors z.obs.1
      (fun _ => z.initial ++ z.segments.concat) ∧
      V.verifyWith z.input.1 (toView p tr) (z.input.2, viewMessages p tr) = some out := by
  have hv := trace_verdict_mem_support s world V adv hz
  rw [verify_eq, accept] at hv
  unfold AcceptedExtractionFailure at good
  dsimp only [extractTranscript]
  generalize parse s (openingPhase s) z.obs.1 = parsed at hv good ⊢
  obtain ⟨v, cm, c, tr⟩ := parsed
  have noFailure : ¬ ExtractionFailure s d (fun _ => True) v cm c z.cut
      (z.initial ++ z.segments.concat) := fun h => good ⟨by simp [accept], h⟩
  obtain ⟨he, data, hu, ha⟩ := rebuild_of_no_failure s d v cm c _ _ noFailure
  refine ⟨he, ?_⟩
  have h : replay s V z.input v c = some out := by
    cases hx : replay s V z.input v c with
    | none => simp [hx] at hv
    | some y =>
      simp only [hx, mem_support_bind_iff, mem_support_pure_iff] at hv
      obtain ⟨_ | ⟨⟩, _, h⟩ := hv
      · cases h
      · exact h.symm
  have hd := V.verifyWith_eq_of_checkedReplay_eq_some z.input.1 v z.input.2 _ _ data h ha
  exact (congrArg (fun z' => V.verifyWith z.input.1 z'.1 (z.input.2, z'.2)) hu).trans hd

omit [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)] in
/-- Every extraction failure occurs at some game label, even when several oracle nodes
share a label. -/
private theorem failure_has_label {J : Type} (label : OracleNode p → J)
    (v : ViewTranscript p) (cm : Commitments s v.path) (c : Claims s v.path)
    (logs : ℕ → QueryLog ambient) (last : QueryLog ambient)
    (failure : ExtractionFailure s d (fun _ => True) v cm c logs last) :
    ∃ j, ExtractionFailure s d (fun i => label i = j) v cm c logs last := by
  induction p generalizing logs with
  | pure => cases failure
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, v⟩ := v
      exact ih x (s x) (fun i => d ⟨x, i⟩) (fun i => label ⟨x, i⟩) v cm c
        (fun n => logs (n + 1)) failure
    | challenge X =>
      obtain ⟨x, v⟩ := v
      exact ih () s d label v cm c logs failure
    | oracle X I =>
      obtain ⟨⟨⟩, v⟩ := v
      rcases failure with ⟨_, h⟩ | h
      · exact ⟨label (.inl ()), Or.inl ⟨rfl, h⟩⟩
      · obtain ⟨j, hj⟩ := ih () s.2 (fun i => d (.inr i)) (fun i => label (.inr i))
          v cm.2 c.2 (fun n => logs (n + 1)) h
        exact ⟨j, Or.inr hj⟩

variable (C : ExtractionGames s d) (t : ℕ)

/-- Union over the game labels, counting a reused label only once. -/
theorem extractionFailure_le_error
    (bounded : IsQueryBoundP adv.program (AdaptiveProver.worldSelector (fun _ => True)) t)
    (reads : ReadBound s d V) (extractable : OnlineExtractable s d world C) :
    Pr{let z ← traceRun s world V adv}[AcceptedExtractionFailure s d (fun _ => True) z] ≤
      C.error t := by
  classical
  let failure := fun j => AcceptedExtractionFailure (O := O) (X := S × B.Data) (T := T) s d
    (fun i => C.label i = j)
  refine le_trans (b := ∑' j, Pr{let z ← traceRun s world V adv}[failure j z]) ?_ ?_
  · rw [prEvent_eq_tsum_ite]
    conv_rhs =>
      arg 1
      ext j
      rw [prEvent_eq_tsum_ite]
    rw [tsum_comm]
    refine tsum_le_tsum fun z => ?_
    split
    · rename_i hz
      have hex : ∃ j, failure j z := by
        unfold failure
        unfold AcceptedExtractionFailure at hz ⊢
        generalize parse s (openingPhase s) z.obs.1 = parsed at hz ⊢
        obtain ⟨v, cm, c, tr⟩ := parsed
        obtain ⟨ok, bad⟩ := hz
        obtain ⟨j, hj⟩ := failure_has_label s d C.label v cm c _ _ bad
        exact ⟨j, ok, hj⟩
      obtain ⟨j, hj⟩ := hex
      refine le_trans ?_ (le_tsum _ j)
      rw [ite_eq_left hj]
    · exact zero_le
  · refine tsum_le_tsum fun j => ?_
    obtain ⟨setup, stable, cost, inst, h⟩ := extractable j
    have replies (q : ι) : Nonempty (ambient q) :=
      ⟨((world.impl q).run' world.init.defaultResult).defaultResult⟩
    exact (extractionFailure_le_advantage s d world V adv C j setup stable).trans
      (h _ _ _ _ (adversary_bounded s d V adv C t j bounded reads cost _ replies))

end Interactive.BCS
