/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Reduction

/-!
# Clear commitments in interactive BCS

The prover publishes each oracle message in full. An accepted batch therefore determines
the answer to every claimed query, and the extractor returns the same data at every log prefix.

## Main definitions

* `Comparisons` supplies the executable equality tests for all branches of the source.
* `clearSchemes` places the clear commitment at every oracle node.
* `clearBudgets` and `clearExtractors` recover the published messages without oracle queries.

## Main statements

* `clear_batch_extractable` gives zero extraction error for sequential clear openings.
* `trace_verdict_mem_support` recovers a supported verifier decision for arbitrary
  oracle schemes.
* `clear_noExtractionFailure` rules out an accepted extraction failure in the compiled run.

## Implementation notes

The proof follows the supported checks directly. No restriction on the number of distinct
reads or the branching of the source is necessary.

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
  {X S T : Type} {B : OracleBundle}

/-- Equality tests needed by the executable clear scheme and its claims table. -/
@[implicit_reducible]
def Comparisons : OracleProtocolSpec → Type
  | .pure _ => Unit
  | .liftBind (.message X) next => (x : X) → Comparisons (next x)
  | .liftBind (.challenge _) next => Comparisons (next ())
  | .liftBind (.oracle _ I) next =>
    DecidableEq I.Query × (∀ q, DecidableEq (I.spec q)) × Comparisons (next ())

/-- At each oracle node, publish the message itself and check its answers by equality. -/
def clearSchemes (ambient : OracleSpec.{0, 0} ι) :
    {p : OracleProtocolSpec} → Comparisons p → Schemes ambient p
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, eqs => fun x => clearSchemes ambient (p := next x) (eqs x)
  | .liftBind (.challenge _) next, eqs => clearSchemes ambient (p := next ()) eqs
  | .liftBind (.oracle _ I) next, eqs =>
    letI := eqs.2.1
    (⟨FunctionalCommitment.clear I, (), eqs.1⟩, clearSchemes ambient (p := next ()) eqs.2.2)

/-- These budgets carry the clear extractor. The proof needs no read bound, since checking
an answer never queries the world. -/
def clearBudgets (ambient : OracleSpec.{0, 0} ι) :
    {p : OracleProtocolSpec} → (eqs : Comparisons p) → Budgets (clearSchemes ambient eqs)
  | .pure _, _, i => nomatch i
  | .liftBind (.message _) next, eqs, ⟨x, i⟩ => clearBudgets ambient (p := next x) (eqs x) i
  | .liftBind (.challenge _) next, eqs, i => clearBudgets ambient (p := next ()) eqs i
  | .liftBind (.oracle _ _) _, _, .inl _ => ⟨⟨fun _ cm _ => cm⟩, 0, 0⟩
  | .liftBind (.oracle _ _) next, eqs, .inr i => clearBudgets ambient (p := next ()) eqs.2.2 i

/-- Read each clear commitment directly, independently of the log. -/
def clearExtractors (ambient : OracleSpec.{0, 0} ι) (eqs : Comparisons p) :
    Extractors (clearSchemes ambient eqs) :=
  (clearBudgets ambient eqs).extractors

open FunctionalCommitment

/-- An accepted concatenation supplies an accepted transcript for each check. -/
private theorem accepted_append {q r : ProtocolSpec} (head : Verifier ambient q PUnit PUnit)
    (tail : Verifier ambient r PUnit PUnit) (tr : Transcript (q.append fun _ => r))
    (h : some ⟨⟩ ∈ support ((head.append (protocol₂ := fun _ => r) fun _ => tail).verify
      ⟨⟩ tr).run) :
    (∃ u, some ⟨⟩ ∈ support (head.verify ⟨⟩ u).run) ∧
    (∃ v, some ⟨⟩ ∈ support (tail.verify ⟨⟩ v).run) := by
  rw [Verifier.append_verify, OptionT.run_bind, Option.elimM, mem_support_bind_iff] at h
  obtain ⟨_ | ⟨⟩, h₁, h₂⟩ := h
  · simp at h₂
  · exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

/-- An accepted batch agrees at every position with the published clear data. -/
private theorem clear_batch_answers (I : OracleInterface X) [∀ q, DecidableEq (I.spec q)]
    (cm : X) (qs : List I.Query) (ans : I.batch.spec qs)
    (tr : Transcript (Batch.protocol (clear (ambient := ambient) I) qs))
    (h : some ⟨⟩ ∈ support ((Batch.verifier (clear I) () cm qs ans).verify ⟨⟩ tr).run) :
    ans = I.batch.answer cm qs := by
  induction qs with
  | nil => funext i; exact Fin.elim0 i
  | cons q qs ih =>
    rw [Batch.verifier] at h
    obtain ⟨⟨_, first⟩, ⟨rest, more⟩⟩ := accepted_append _ _ tr h
    let answer : I.spec q := ans 0
    change some PUnit.unit ∈ support
      (pure (if I.answer cm q = answer then some PUnit.unit else none) :
        OracleComp ambient (Option PUnit)) at first
    rw [mem_support_pure_iff] at first
    split at first
    · rename_i head
      have tail := ih (fun i => ans i.succ) rest more
      funext i
      refine Fin.cases head.symm (fun i => ?_) i
      exact congrFun tail i
    · contradiction

/-- Sequential clear checks have zero extraction error for any world and any sampler. -/
theorem clear_batch_extractable (world : StatefulOracle unifSpec ambient)
    (I : OracleInterface X) [∀ q, DecidableEq (I.spec q)]
    (chal : (FunctionalCommitment.clear (ambient := ambient) I).sequentialBatch.ChallengeSampler) :
    (FunctionalCommitment.clear I).sequentialBatch.OnlineExtractability world.init world.impl
      chal ⟨fun _ cm _ => cm⟩ (fun _ _ _ => 0) := by
  intro queries verification commitments adversary _
  unfold onlineExtractionAdvantage
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun outcome houtcome hwin => ?_)
  rcases hwin with hdisagree | ⟨_, _, hdrift⟩
  · have hgame := support_runGame_subset world.init world.impl
      ((clear I).sequentialBatch.onlineExtractionGame chal adversary) houtcome
    obtain ⟨cm, _, ⟨⟨qs, ans⟩, tr⟩, haccepted, hwrong⟩ :=
      exists_accepted_opening_of_mem_support hgame hdisagree
    rw [JointBinding.decision, Verifier.run_verify_liftAmbient, _root_.support_map] at haccepted
    obtain ⟨_ | ⟨⟩, hv, h⟩ := haccepted
    · contradiction
    · rw [mem_support_liftComp_iff] at hv
      exact hwrong (clear_batch_answers (ambient := ambient) I cm qs ans tr hv)
  · exact hdrift rfl

/-- The verifier's verdict on a supported trace comes from its decision on the recorded
transcript, independently of how the stateful world answered the queries. -/
theorem trace_verdict_mem_support (s : Schemes ambient p)
    (world : StatefulOracle unifSpec ambient) (V : OracleVerifier p S T B .empty)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
    {O : Transcript (protocol s) → Type}
    (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)
    {z : Trace ambient (protocol s) O (S × B.Data) T}
    (hz : z ∈ support (traceRun s world V adv)) :
    z.obs.2.2 ∈ support ((verifier s V).verify z.input z.obs.1).run := by
  unfold traceRun at hz
  have h := StatefulOracle.support_experiment_subset _ _ hz
  simp only [mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨⟨⟨input, state⟩, log⟩, _, ⟨obs, seg, vLog⟩, hrun, rfl⟩ := h
  have hlog := ((verifier s V).runWithProverLogSegments_prefix input
    (adv.prover input state) hrun).1
  have hobs : obs ∈ support ((verifier s V).runWithCoins input (adv.prover input state)) := by
    rw [← Verifier.runWithLog_fst, _root_.support_map]
    exact ⟨_, hlog, rfl⟩
  simp only [Verifier.runWithCoins, Verifier.liftWorld_self, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨⟨tr, out, _⟩, _, verdict, hv, rfl⟩ := hobs
  exact support_simulateQ_subset _ _ hv

/-- In the clear scheme, each accepted batch agrees with both extractions. -/
private theorem clear_openings_noExtractionFailure (ambient : OracleSpec.{0, 0} ι)
    (eqs : Comparisons p) (v : ViewTranscript p)
    (cm : Commitments (clearSchemes ambient eqs) v.path)
    (c : Claims (clearSchemes ambient eqs) v.path)
    (logs : ℕ → QueryLog ambient) (last : QueryLog ambient)
    (tr : Transcript (openings (clearSchemes ambient eqs) v.path c))
    (h : some ⟨⟩ ∈ support
      ((openVerifier (clearSchemes ambient eqs) v.path c cm).verify ⟨⟩ tr).run) :
    ¬ ExtractionFailure (clearSchemes ambient eqs) (clearBudgets ambient eqs)
      (fun _ => True) v cm c logs last := by
  induction p generalizing logs with
  | pure => exact id
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, v⟩ := v
      exact ih x (eqs x) v cm c (fun n => logs (n + 1)) tr h
    | challenge X =>
      obtain ⟨x, v⟩ := v
      exact ih () eqs v cm c logs tr h
    | oracle X I =>
      obtain ⟨⟨⟩, v⟩ := v
      let eqA := eqs.2.1
      simp only [Generic.Transcript.path] at h
      obtain ⟨⟨u, first⟩, ⟨w, rest⟩⟩ := accepted_append _ _ tr h
      rintro (⟨_, disagree | drift⟩ | failure)
      · exact disagree (clear_batch_answers (ambient := ambient) I cm.1 c.1.1 c.1.2 u first)
      · exact drift rfl
      · exact ih () eqs.2.2 v cm.2 c.2 (fun n => logs (n + 1)) w rest failure

/-- On every supported trace, accepting the clear openings rules out disagreement at any
oracle node and drift at any checkpoint. -/
theorem clear_noExtractionFailure (world : StatefulOracle unifSpec ambient)
    (V : OracleVerifier p S T B .empty)
    (eqs : Comparisons p)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol (clearSchemes ambient eqs)) c)]
    {O : Transcript (protocol (clearSchemes ambient eqs)) → Type}
    (adv : AdaptiveProver ambient (S × B.Data) (protocol (clearSchemes ambient eqs)) O)
    {z : Trace ambient (protocol (clearSchemes ambient eqs)) O (S × B.Data) T}
    (hz : z ∈ support (traceRun (clearSchemes ambient eqs) world V adv)) :
    ¬ AcceptedExtractionFailure (clearSchemes ambient eqs) (clearBudgets ambient eqs)
      (fun _ => True) z := by
  have hv := trace_verdict_mem_support (clearSchemes ambient eqs) world V adv hz
  intro failure
  unfold AcceptedExtractionFailure at failure
  simp only [verifier, OptionT.run_mk] at hv
  generalize parse (clearSchemes ambient eqs) (openingPhase (clearSchemes ambient eqs)) z.obs.1 =
    parsed at failure hv
  obtain ⟨v, cm, c, tr⟩ := parsed
  obtain ⟨accepted, failure⟩ := failure
  cases h : replay (clearSchemes ambient eqs) V z.input v c with
  | none =>
    simp only [h, mem_support_pure_iff] at hv
    simp [hv] at accepted
  | some out =>
    simp only [h, mem_support_bind_iff, mem_support_pure_iff] at hv
    obtain ⟨_ | ⟨⟩, hopen, verdict⟩ := hv
    · simp [verdict] at accepted
    · exact clear_openings_noExtractionFailure ambient eqs v cm c z.cut
        (z.initial ++ z.segments.concat) tr hopen failure

end Interactive.BCS
