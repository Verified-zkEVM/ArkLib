/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.BCS.Clear
import VCVio.OracleComp.SimSemantics.SimulateQ.FinMOfFn

/-!
# Adaptive selection of a commitment scheme

A public message selects a scheme keyed by a Boolean. Each verifier accepts every answer
when its key matches the world's hidden bit. Otherwise it requires the correct answer.
Two queries to a single bit can never disagree in the source IOP.

## Main definitions

* `scheme` accepts any claim on a matching key.
* `attempt` reads the hidden bit and uses it to choose the public message.
* `games` charges the two schemes separately.

## Main statements

* A fixed key lets the compiled prover claim inconsistent answers with probability one half.
* Reading the bit before sending the key raises this probability to one.
* Both distinct extraction games contribute to the error. Identical alternatives can share
  a label, but two publications on the same path require distinct labels.

## Implementation notes

Each verification query reads the original hidden bit. The extraction game allows any
number of publications and verification queries, even though the attack uses just one
publication and two verification queries.

Lean proves the per-key batch bound for all budgets, establishes `OnlineExtractable` and
proves that the compiled decision `result id` accepts with probability one. Two steps remain
informal. A one-query adaptive prover reads the bit and sends the resulting challenge-free wire.
Pointwise rejection of all source transcripts gives source soundness error zero.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Theorem 24.3.1 and Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.BCS.SelectionTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open FunctionalCommitment
open scoped ENNReal

private abbrev shared : OracleSpec Unit := Unit →ₒ Bool

private abbrev bit : OracleInterface Bool where
  Query := Bool
  spec := Bool →ₒ Bool
  answer b _ := b

local instance (q : bit.Query) : DecidableEq (bit.spec q) := inferInstanceAs (DecidableEq Bool)

private abbrev scheme (key : Bool) : FunctionalCommitment shared Bool bit :=
  { clear bit with
    verifier := fun _ => ⟨fun stmt _ => OptionT.mk do
      let b ← QueryImpl.id' shared ()
      return if stmt.2.1 = stmt.2.2 ∨ b = key then some PUnit.unit else none⟩ }

private abbrev p : OracleProtocolSpec := .message Bool fun _ => .oracle Bool bit .done

private def source : OracleVerifier p Unit Unit .empty .empty where
  verify _ v := match v with
    | ⟨key, ⟨(), ⟨⟩⟩⟩ =>
      let spec := (pathBundle .empty p ⟨key, ⟨(), ⟨⟩⟩⟩).spec
      OptionT.mk do
        let first ← (liftM (spec.query (.inr (.inl false))) : OracleComp spec Bool)
        let next ← (liftM (spec.query (.inr (.inl true))) : OracleComp spec Bool)
        return if first = next then none else some ()
  outputMap _ _ := OracleMap.toEmpty _

/-- Every full source transcript gives the same answer twice. -/
example (tr : OracleTranscript p) :
    source.verifyWith () (toView p tr) ((), viewMessages p tr) = none := by
  obtain ⟨_, b, ⟨⟩⟩ := tr
  cases b <;> rfl

private def schemes (key : Bool → Bool) : Schemes shared p :=
  fun m => (⟨scheme (key m), (), inferInstanceAs (DecidableEq Bool)⟩, ⟨⟩)

private def budget (key : Bool → Bool) : Budgets (schemes key)
  | ⟨_, .inl _⟩ => ⟨⟨fun _ cm _ => cm⟩, 2, 1⟩
  | ⟨_, .inr i⟩ => nomatch i

/-- The two oracle nodes correspond exactly to the two possible keys. -/
private def byKey : Bool ≃ OracleNode p where
  toFun b := ⟨b, .inl ()⟩
  invFun := Sigma.fst
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_, ⟨⟩ | i⟩
    · rfl
    · exact i.elim

private def games (e : ℝ≥0∞) : ExtractionGames (schemes id) (budget id) :=
  letI := byKey.symm.decidableEq
  ExtractionGames.ofNodes (schemes id) (budget id) fun _ _ _ _ => e

private def identical := fun _ : Bool => false

private def reused (e : ℝ≥0∞) : ExtractionGames (schemes identical) (budget identical) where
  J := Unit
  eqJ := inferInstance
  label _ := ()
  game _ := oracleScheme (schemes identical) ⟨false, .inl ()⟩
  budget _ := budget identical ⟨false, .inl ()⟩
  unique := by rintro ⟨_, ⟨⟨⟩, ⟨⟩⟩⟩; exact List.nodup_singleton _
  same := by
    rintro ⟨_, ⟨⟩ | i⟩
    · rfl
    · exact i.elim
  rate _ _ _ _ := e

/-- The two keyed games contribute a full unit of error. -/
example (t : ℕ) : (games (1 / 2)).error t = 1 := by
  unfold games
  rw [ExtractionGames.error_ofNodes, ← byKey.tsum_eq, tsum_fintype, Fintype.sum_bool,
    ENNReal.add_halves]

/-- Identical games on mutually exclusive branches can share one charge. -/
example (t : ℕ) : (reused (1 / 2)).error t = 1 / 2 := by
  change (∑' _ : Unit, (1 / 2 : ℝ≥0∞)) = 1 / 2
  rw [tsum_fintype, Fintype.sum_unique]

private abbrev two : OracleProtocolSpec := .oracle Bool bit (.oracle Bool bit .done)

/-- Two oracle nodes on one path need distinct games even if their schemes are identical. -/
example {s : Schemes shared two} {d : Budgets s} (C : ExtractionGames s d) :
    C.label (.inl ()) ≠ C.label (.inr (.inl ())) := by
  have h := C.unique ⟨(), ⟨(), ⟨⟩⟩⟩
  change [C.label (.inl ()), C.label (.inr (.inl ()))].Nodup at h
  simpa using h

private def table (b : Bool) : QueryImpl shared Id := ⟨fun _ => b⟩

private def forged (key : Bool) : Transcript (protocol (schemes id)) :=
  ⟨key, false, (⟨[false, true], fun i => decide (i.val = 1)⟩, ()), ⟨⟩⟩

private def attempt (pick : Bool → Bool) : OracleComp shared (Option Unit) := do
  let observed ← QueryImpl.id' shared ()
  ((verifier (schemes id) source).verify ((), ()) (forged (pick observed))).run

private def result (pick : Bool → Bool) (b : Bool) : Option Unit :=
  simulateQ (table b) (attempt pick)

/--
info: [[some PUnit.unit, none, some PUnit.unit], [none, some PUnit.unit, some PUnit.unit]]
-/
#guard_msgs (whitespace := lax) in
#eval [false, true].map fun b => [result (fun _ => false) b, result (fun _ => true) b, result id b]

/-- The verifier accepts the inconsistent pair exactly when the key matches. -/
private theorem accepts (key b : Bool) : result (fun _ => key) b = some () ↔ b = key := by
  cases key <;> cases b <;> decide

/-- Knowing the hidden bit does not help when the commitment scheme is fixed. -/
example (key : Bool) :
    Pr{let b ← $ᵗ Bool}[result (fun _ => key) b = some ()] = 1 / 2 := by
  rw [prEvent_congr _ _ (fun b => b = key) (accepts key),
    SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat, one_div]

/-- Using the observed bit as the key always succeeds. -/
example : Pr{let b ← $ᵗ Bool}[result id b = some ()] = 1 := by
  refine (prEvent_eq_one_iff _ _).mpr ?_
  intro b _
  cases b <;> rfl

/-- A nonmatching key forces every verified answer to agree with the commitment. -/
private theorem correctOnMismatch (key b : Bool) (hne : b ≠ key)
    (cm : Bool) (qs : List bit.Query) (ans : bit.batch.spec qs)
    (tr : Transcript (Batch.protocol (scheme key) qs))
    (ok : simulateQ (table b)
      ((Batch.verifier (scheme key) () cm qs ans).verify ⟨⟩ tr).run = some ⟨⟩) :
    ans = bit.batch.answer cm qs := by
  induction qs with
  | nil => funext i; exact Fin.elim0 i
  | cons q qs ih =>
    erw [Batch.verifier] at ok
    erw [Verifier.append_verify, OptionT.run_bind, Option.elimM, simulateQ_bind] at ok
    let tail : Transcript (Batch.protocol (scheme key) qs) := tr
    change simulateQ (table b) ((if cm = (ans 0 : Bool) ∨ b = key then
      some PUnit.unit else none).elim (pure none) (fun x =>
        ((Batch.verifier (scheme key) () cm qs (fun i => ans i.succ)).verify x tail).run)) =
          some PUnit.unit at ok
    simp only [or_iff_left hne] at ok
    split at ok
    · rename_i head
      have rest := ih (fun i => ans i.succ) tail ok
      funext i
      refine Fin.cases head.symm (fun i => ?_) i
      exact congrFun rest i
    · contradiction

open OnlineAdversary

private abbrev batch (key : Bool) := (scheme key).sequentialBatch

private def ext (key : Bool) : (batch key).OnlineExtractor := ⟨fun _ cm _ => cm⟩

/-- In the wrong world, no supported online extraction transcript can witness a win. -/
private theorem noWin (key b : Bool) (hne : b ≠ key) (chal : (batch key).ChallengeSampler)
    (A : (batch key).OnlineAdversary) (z : (batch key).OnlineExtractionTranscript)
    (hz : z ∈ support (simulateQ (unifFwdAnswerImpl (table b))
      ((batch key).onlineExtractionGame chal A))) : ¬ Wins (ext key) z := by
  simp only [onlineExtractionGame, afterSetup, simulateQ_bind, simulateQ_pure,
    mem_support_bind_iff, mem_support_pure_iff, simulateQ_fin_mOfFn] at hz
  obtain ⟨pp, _, ⟨claims, log⟩, _, verdicts, hv, rfl⟩ := hz
  rintro (⟨attempt, hmem, haccept, point, htarget, hwrong⟩ | ⟨_, _, hd⟩)
  · change attempt ∈ attempts _ claims verdicts at hmem
    rw [attempts, List.mem_ofFn] at hmem
    obtain ⟨i, rfl⟩ := hmem
    have hi := mem_support_mOfFn _ _ verdicts hv i
    change verdicts i = true at haccept
    change (checkpoints _ [] log)[claims.target i]? = some point at htarget
    dsimp only at hi
    rw [check, htarget, haccept] at hi
    simp only at hi
    have fixed {α : Type} (program : OracleComp shared α) :
        simulateQ (unifFwdAnswerImpl (table b)) (liftComp program (unifSpec + shared)) =
          pure (simulateQ (table b) program) :=
      (QueryImpl.simulateQ_add_liftComp_right (unifSpec.passthrough : QueryImpl unifSpec ProbComp)
        ((table b).liftTarget ProbComp) program).trans (simulateQ_liftTarget (table b) program)
    rw [JointBinding.decision, Verifier.run_verify_liftAmbient, simulateQ_map, fixed,
      LawfulApplicative.map_pure, mem_support_pure_iff] at hi
    apply hwrong
    apply correctOnMismatch key b hne point.cm _ _ (claims.opening i).2
    exact Option.isSome_iff_exists.mp hi.symm |>.choose_spec
  · exact hd rfl

private def readOnly : QueryImpl shared (StateT Bool ProbComp) :=
  ⟨fun _ b => pure (b, b)⟩

/-- The game can use a fixed table for all queries because the bit never changes. -/
private theorem fixedTable {α : Type} (program : OracleComp (unifSpec + shared) α)
    (b : Bool) : (simulateQ (ambientImpl readOnly) program).run b =
      (fun a => (a, b)) <$> simulateQ (unifFwdAnswerImpl (table b)) program := by
  induction program using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, _root_.map_bind,
      simulateQ_query, simulateQ_query]
    cases t <;>
      simp only [add_apply_inl, add_apply_inr, OracleQuery.input_query, OracleQuery.cont_query,
        QueryImpl.addLift_def, QueryImpl.liftTarget_self, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
        LawfulFunctor.id_map, StateT.run_monadLift, monadLift_self, LawfulMonad.bind_pure_comp,
        bind_map_left]
    · exact bind_congr fun i => ih i
    · exact ih b

/-- Every fixed game has extraction error at most one half, uniformly in all three budgets.
The adversary can query the world freely before and after publication. -/
private theorem extractable (key : Bool) (chal : (batch key).ChallengeSampler) :
    (batch key).OnlineExtractability ($ᵗ Bool) readOnly chal (ext key) (fun _ _ _ => 1 / 2) := by
  intro _ _ _ A _
  rw [onlineExtractionAdvantage, runGame_eq]
  refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _ (fun b => b = key) _ ?_).trans ?_
  · intro b hne
    change Pr{let x ← Prod.fst <$> (simulateQ (ambientImpl readOnly)
      ((batch key).onlineExtractionGame chal A)).run b}[Wins (ext key) x] = 0
    rw [fixedTable, prEvent_map, prEvent_map]
    exact prEvent_eq_zero_of_forall_mem_support _ _
      (fun z hz => noWin key b hne chal A z hz)
  · rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool,
      Nat.cast_ofNat, one_div]

/-- The two extraction games cannot share a label. When the table returns false, the
verifiers disagree on a false opening claim. -/
example (C : ExtractionGames (schemes id) (budget id)) :
    C.label ⟨false, .inl ()⟩ ≠ C.label ⟨true, .inl ()⟩ := by
  intro same
  have left := congrArg Sigma.fst (C.same ⟨false, .inl ()⟩)
  have right := congrArg Sigma.fst (C.same ⟨true, .inl ()⟩)
  have eq := left.trans ((congrArg C.game same).trans right.symm)
  change (⟨Bool, bit, ⟨scheme false, (), _⟩⟩ : OracleScheme shared) =
    ⟨Bool, bit, ⟨scheme true, (), _⟩⟩ at eq
  simp only [OracleScheme.mk.injEq, heq_eq_eq, Scheme.mk.injEq] at eq
  have h := eq.2.2.1
  unfold scheme at h
  simp only [FunctionalCommitment.mk.injEq, heq_eq_eq, true_and] at h
  have heq := congrArg (fun v => simulateQ (table false)
    (v.verify ((), false, true) ⟨⟩).run) (congrFun h false)
  change some PUnit.unit = (none : Option PUnit) at heq
  contradiction

private def world : StatefulOracle unifSpec shared := ⟨Bool, $ᵗ Bool, readOnly⟩

private theorem before_ignored (b : Bool) (before : OracleComp shared Unit)
    {α : Type} (check : OracleComp shared α) :
    simulateQ readOnly (before >>= fun _ => check) b =
      simulateQ readOnly check b := by
  change (simulateQ readOnly (before >>= fun _ => check)).run b =
    (simulateQ readOnly check).run b
  induction before using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih =>
    rw [bind_assoc, simulateQ_bind, StateT.run_bind]
    exact ih b

private theorem empty_protocol (key : Bool) (qs : List Bool) :
    (batch key).openProtocolSpec qs = ProtocolSpec.done := by
  induction qs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The per-game bounds, stability and setup hypotheses of `bcs_boundedSoundness` and
`bcs_boundedKnowledgeSoundness` all hold. The two different labels account for the extra loss. -/
example : OnlineExtractable (schemes id) (budget id) world (games (1 / 2)) := by
  intro i
  obtain ⟨key, rfl⟩ := byKey.surjective i
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro b before cm c tr
    simp only [world, StateT.run']
    erw [before_ignored b before]
    rfl
  · intro q pp cm ans tr
    exact ⟨Nat.le_refl 1, fun _ => Nat.le_refl 1⟩
  · have inst : ∀ qs c, SampleableType
        (challengeSpec plainRoles ((batch key).openProtocolSpec qs) c) := by
      intro qs
      erw [empty_protocol]
      exact fun c => c.val.elim
    exact ⟨inst, extractable key (ChallengeSampler.uniform _)⟩

end Interactive.BCS.SelectionTests
