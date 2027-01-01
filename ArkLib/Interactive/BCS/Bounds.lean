/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Reduction
public import ArkLib.Interactive.BCS.OpeningGame
public import ArkLib.Interactive.Security.ChallengeBudget

/-!
# Query and publication budgets for the BCS adversary

The extraction game counts publications, world queries by the adversary and world queries
by the verifier separately.

## Main statements

* `batch_bound` sums the per-claim verification costs of a sequential batch.
* `adversary_bounded` bounds the prover calls, verification calls and publications in
  each extraction game.

## Implementation notes

Checked replay bounds the list length before the adversary submits a batch. The proof
counts all supported executions of its checks, including early rejection. To account
for prover queries we use `collect_selectBatch` and replace the selected challenges
by private draws whose support lies inside that of the uniform draws.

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

omit [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)] in
/-- One component bound yields a batch bound even if some check rejects early. -/
theorem batch_bound (b : OracleScheme ambient) (cost : ℕ) (h : CheckBound b cost)
    (pp : b.scheme.fc.PP) (cm : b.scheme.fc.Cm) (c : Claim b.iface)
    (tr : Transcript (b.scheme.fc.sequentialBatch.openProtocolSpec c.1)) :
    IsQueryBoundP ((b.scheme.fc.sequentialBatch.verifier c.1).verify (pp, cm, c.2) tr).run
      (fun _ => True) (c.1.length * cost) := by
  obtain ⟨qs, ans⟩ := c
  change IsQueryBoundP ((Batch.verifier b.scheme.fc pp cm qs ans).verify ⟨⟩ tr).run _ _
  induction qs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons q qs ih =>
    erw [List.length_cons, Nat.succ_mul, Nat.add_comm, Batch.verifier,
      Verifier.append_verify, OptionT.run_bind, Option.elimM]
    refine isQueryBoundP_bind (h q pp cm (ans 0) _) ?_
    rintro (_ | ⟨⟩) _
    · exact isQueryBoundP_pure _ _ _
    · exact ih _ _

section Plans

variable {s : Schemes ambient p} {d : Budgets s} {b : OracleScheme ambient} {n : ℕ}

/-- The submitted chain contains either no opening or one bounded batch. -/
private inductive PlanWithin (b : OracleScheme ambient) (n : ℕ) :
    b.scheme.fc.sequentialBatch.OnlineOpenings → Prop
  | empty (P : OpeningStrategy ambient .done) : PlanWithin b n ⟨0, Fin.elim0, P⟩
  | batch (c : Claim b.iface) (h : c.1.length ≤ n)
      (P : OpeningStrategy ambient
        ((b.scheme.fc.sequentialBatch.openProtocolSpec c.1).append fun _ => ProtocolSpec.done)) :
      PlanWithin b n ⟨1, fun _ => 0, pure ⟨c, P⟩⟩

/-- Transport to a game with the same oracle scheme preserves the batch length. -/
private theorem submitBatch_within {a : OracleScheme ambient} (h : a = b)
    (c : Claim a.iface) (tail : ProtocolSpec)
    (draw : Draw ((a.scheme.fc.sequentialBatch.openProtocolSpec c.1).append fun _ => tail))
    (P : OpeningStrategy ambient
      ((a.scheme.fc.sequentialBatch.openProtocolSpec c.1).append fun _ => tail))
    (hc : c.1.length ≤ n) :
    PlanWithin b n (cast (congrArg
      (fun z : OracleScheme ambient => z.scheme.fc.sequentialBatch.OnlineOpenings) h)
      (submitBatch a c tail draw P)) := by
  subst b
  exact .batch _ hc _

/-- Exact replay bounds the length of whichever batch the game selects. -/
private theorem selectBatch_within (s : Schemes ambient p) (d : Budgets s)
    (m : NodeSelection s b) (limit : ∀ i, (m i).isSome → (d i).reads = n)
    (r : Path p) (c : Claims s r) (qs : List (oracleMessageBundle p r).Query)
    (bound : ReadsWithin s d r qs) (matches' : exactDomains s r c qs = true)
    (draw : Draw (openings s r c)) (P : OpeningStrategy ambient (openings s r c))
    (plan : b.scheme.fc.sequentialBatch.OnlineOpenings)
    (hp : plan ∈ support (selectBatch b s m r c draw P)) :
    PlanWithin b n plan := by
  induction p with
  | pure =>
    rw [selectBatch, mem_support_pure_iff] at hp
    subst plan
    exact .empty _
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, r⟩ := r
      exact ih x (s x) (fun i => d ⟨x, i⟩) (fun i => m ⟨x, i⟩)
        (fun i => limit ⟨x, i⟩) r c qs bound matches' draw P hp
    | challenge C =>
      obtain ⟨⟨⟩, r⟩ := r
      exact ih () s d m limit r c qs bound matches' draw P hp
    | oracle X I =>
      obtain ⟨⟨⟩, r⟩ := r
      rw [ReadsWithin] at bound
      simp only [exactDomains, Bool.and_eq_true, decide_eq_true_eq] at matches'
      rw [selectBatch] at hp
      split at hp
      · rename_i h hm
        rw [mem_support_pure_iff] at hp
        subst plan
        apply submitBatch_within (a := ⟨X, I, s.1⟩) h.down c.1
        rw [matches'.1, ← limit (.inl ()) (by rw [hm]; rfl)]
        exact bound.1
      · obtain ⟨⟨tr, more, u⟩, _, hmore⟩ := (mem_support_bind_iff _ _ _).mp hp
        exact ih () s.2 (fun i => d (.inr i)) (fun i => m (.inr i))
          (fun i => limit (.inr i)) r c.2 (qs.filterMap Sum.getRight?) bound.2
          matches'.2 _ more hmore

/-- A selected publication has no effect on which opening plans the suffix can produce. -/
private theorem publishSelected_within (s : Schemes ambient p) (m : NodeSelection s b)
    (k : Path p → ProtocolSpec) (draw : Draw (commitPhase s k))
    (P : OpeningStrategy ambient (commitPhase s k))
    (f : (v : ViewTranscript p) → Draw (k v.path) → OpeningStrategy ambient (k v.path) →
      OracleComp (unifSpec + ambient) b.scheme.fc.sequentialBatch.OnlineOpenings)
    (plan : b.scheme.fc.sequentialBatch.OnlineOpenings)
    (ok : ∀ v draw P, plan ∈ support (f v draw P) → PlanWithin b n plan)
    (hp : plan ∈ support (publishSelected b s m k draw P f)) : PlanWithin b n plan := by
  induction p with
  | pure =>
    rw [publishSelected, liftCompLeft, support_liftComp] at hp
    exact ok _ _ _ hp
  | liftBind a next ih =>
    cases a with
    | message X =>
      rw [publishSelected, mem_support_bind_iff] at hp
      obtain ⟨⟨x, tail⟩, _, htail⟩ := hp
      exact ih x (s x) (fun i => m ⟨x, i⟩) (fun r => k ⟨x, r⟩) _ tail
        (fun v => f ⟨x, v⟩) (fun v => ok ⟨x, v⟩) htail
    | challenge C =>
      rw [publishSelected, mem_support_bind_iff] at hp
      obtain ⟨more, _, hmore⟩ := hp
      obtain ⟨x, _, htail⟩ := (mem_support_bind_iff _ _ _).mp hmore
      exact ih () s m (fun r => k ⟨(), r⟩) _ (more x)
        (fun v => f ⟨x, v⟩) (fun v => ok ⟨x, v⟩) htail
    | oracle X I =>
      rw [publishSelected, mem_support_bind_iff] at hp
      obtain ⟨⟨cm, tail⟩, _, hmore⟩ := hp
      dsimp only at hmore
      split at hmore
      · obtain ⟨u, _, htail⟩ := (mem_support_bind_iff _ _ _).mp hmore
        exact ih () s.2 (fun i => m (.inr i)) (fun r => k ⟨(), r⟩) _ tail
          (fun v => f ⟨(), v⟩) (fun v => ok ⟨(), v⟩) htail
      exact ih () s.2 (fun i => m (.inr i)) (fun r => k ⟨(), r⟩) _ tail
        (fun v => f ⟨(), v⟩) (fun v => ok ⟨(), v⟩) hmore

end Plans

variable (C : ExtractionGames s d) (t : ℕ)

/-- Even on an inconsistent transcript the selected game receives at most its read budget. -/
private theorem adversary_within (j : C.J) (reads : ReadBound s d V)
    (pp : (C.game j).scheme.fc.PP) (plan : (C.game j).scheme.fc.sequentialBatch.OnlineOpenings)
    (hp : plan ∈ support (adversary s V adv (C.game j) (C.mark j) pp)) :
    PlanWithin (C.game j) (C.budget j).reads plan := by
  unfold adversary at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨⟨input, state⟩, _, htail⟩ := hp
  refine publishSelected_within _ _ _ _ _ _ _ ?_ htail
  intro v draw P h
  obtain ⟨⟨c, more⟩, _, hc⟩ := (mem_support_bind_iff _ _ _).mp h
  dsimp only at hc
  split at hc
  · rename_i out hrep
    obtain ⟨log, hl, he⟩ := (V.checkedReplay_eq_some_iff _ _ _ _ _ _).mp hrep
    refine selectBatch_within s d (C.mark j) ?_ v.path c _
      (reads _ _ _ _ (mem_support_of_simulateQ_eq_some _ _ hl)) he _ more plan hc
    intro i hi
    rw [ExtractionGames.mark] at hi
    split at hi
    · rename_i hlabel
      exact congrArg (fun z : (b : OracleScheme ambient) × Budget b => z.2.reads)
        ((C.same i).trans (congrArg (fun j => Sigma.mk (C.game j) (C.budget j)) hlabel))
    · contradiction
  · rw [mem_support_pure_iff] at hc
    subst plan
    exact .empty _

section Verification

variable {b : OracleScheme ambient} {n cost : ℕ}

/-- The single decision counts the lifted verifier calls, even on rejecting transcripts. -/
private theorem decision_bound (h : CheckBound b cost) (pp : b.scheme.fc.PP)
    (cm : b.scheme.fc.Cm) (o : JointBinding.Opening b.scheme.fc.sequentialBatch)
    (ho : o.1.1.length ≤ n) :
    IsQueryBoundP (JointBinding.decision b.scheme.fc.sequentialBatch pp cm o)
      (publicQuerySelector (fun _ => True)) (n * cost) := by
  erw [JointBinding.decision, isQueryBoundP_map_iff, Verifier.run_verify_liftAmbient,
    liftComp_def]
  apply ((batch_bound b cost h pp cm o.1 o.2).mono (Nat.mul_le_mul_right cost ho)).simulateQ_of_step
  · intro q _
    exact (isQueryBoundP_query_iff (spec := unifSpec + ambient) _ (.inr q) _).mpr
      fun _ => Nat.zero_lt_one
  · exact fun _ hn => (hn trivial).elim

/-- A bounded plan entails the verification budget for every supported chain transcript. -/
private theorem PlanWithin.checks
    (h : CheckBound b cost) (pp : b.scheme.fc.PP)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (points : List b.scheme.fc.sequentialBatch.OnlineCheckpoint)
    {plan : b.scheme.fc.sequentialBatch.OnlineOpenings} (ok : PlanWithin b n plan)
    (os : Fin plan.L → JointBinding.Opening b.scheme.fc.sequentialBatch)
    (hos : os ∈ support
      (JointBinding.collect b.scheme.fc.sequentialBatch chal plan.L plan.prover)) :
    IsQueryBoundP (Fin.mOfFn plan.L (OnlineAdversary.check b.scheme.fc.sequentialBatch pp points
      ⟨plan.L, plan.target, os⟩)) (publicQuerySelector (fun _ => True)) (n * cost) := by
  cases ok with
  | empty => rw [Fin.mOfFn_zero]; exact isQueryBoundP_pure _ _ _
  | batch c hl P =>
    have len : (os 0).1.1.length ≤ n := by
      erw [JointBinding.collect, ← LawfulMonad.bind_pure_comp] at hos
      erw [run_sampler_sender (roles := plainRoles) (a := .message (Claim b.iface))
        (next := fun qr => (b.scheme.fc.sequentialBatch.openProtocolSpec qr.1).append
          fun _ => b.scheme.fc.sequentialBatch.chainProtocolSpec 0) rfl,
        cast_eq, LawfulMonad.pure_bind, mem_support_bind_iff] at hos
      obtain ⟨r, _, hr⟩ := hos
      rw [mem_support_pure_iff] at hr
      subst os
      exact hl
    rw [Fin.mOfFn_succ]
    refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => ?_
    · erw [OnlineAdversary.check]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact decision_bound h pp _ _ len
    · rw [Fin.mOfFn_zero, LawfulMonad.pure_bind]
      exact isQueryBoundP_pure _ _ _

end Verification

/-- The verifier budget concerns the actual claims of this play, including failed checks. -/
private theorem adversary_checks (j : C.J)
    (reads : ReadBound s d V) (cost : CheckBound (C.game j) (C.budget j).cost)
    (chal : (C.game j).scheme.fc.sequentialBatch.ChallengeSampler)
    (pp : (C.game j).scheme.fc.sequentialBatch.PP) (claims log)
    (hrun : (claims, log) ∈ support (simulateQ
      (OnlineAdversary.publishImpl (C.game j).scheme.fc.sequentialBatch)
      (OnlineAdversary.play _ chal (adversary s V adv (C.game j) (C.mark j)) pp).withQueryLog)) :
    IsQueryBoundP (Fin.mOfFn claims.L (OnlineAdversary.check _ pp
      (OnlineAdversary.checkpoints _ [] log) claims))
      (publicQuerySelector (fun _ => True)) ((C.budget j).reads * (C.budget j).cost) := by
  have hlog := support_simulateQ_subset _ _ hrun
  unfold withQueryLog at hlog
  have hplay := mem_support_of_mem_support_simulateQ_writerT_run_append
    (z := (claims, log)) (QueryImpl.id' _).withLogging
    (OnlineAdversary.play _ chal (adversary s V adv (C.game j) (C.mark j)) pp) hlog
  rw [OnlineAdversary.play, mem_support_bind_iff] at hplay
  obtain ⟨plan, hp, hos⟩ := hplay
  rw [mem_support_bind_iff, liftCompLeft, support_liftComp] at hos
  obtain ⟨os, hopen, hr⟩ := hos
  rw [mem_support_pure_iff] at hr
  dsimp only at hr
  subst claims
  exact (adversary_within s d V adv C j reads pp plan hp).checks cost pp chal _ os hopen

section Publications

variable {b : OracleScheme ambient} {n : ℕ}

/-- Private coins and ambient calls cannot publish a commitment. -/
private theorem lift_no_publication {A : Type} (act : OracleComp (unifSpec + ambient) A) :
    IsQueryBoundP (liftCompLeft (extraSpec := b.scheme.fc.Cm →ₒ Unit) act)
      (publicQuerySelector (fun _ => True)) 0 := by
  unfold liftCompLeft
  rw [liftComp_def]
  apply isQueryBoundP_simulateQ_zero
  intro q
  exact (isQueryBoundP_query_iff (spec := unifSpec + ambient + (b.scheme.fc.Cm →ₒ Unit))
    _ (.inl q) _).mpr fun h => h.elim

/-- Every reachable prefix has some complete path. This matters when a path bound of
zero rules out a publication at the current node. -/
private theorem path_exists (s : Schemes ambient p) (k : Path p → ProtocolSpec)
    (draw : Draw (commitPhase s k))
    (P : OpeningStrategy ambient (commitPhase s k))
    (responses : ∀ q, Nonempty (ambient q)) : Nonempty (Path p) := by
  let : ∀ q, Nonempty ((unifSpec + ambient).Range q)
    | .inl _ => inferInstanceAs (Nonempty (Fin (_ + 1)))
    | .inr q => responses q
  obtain ⟨r, _⟩ := OracleComp.support_nonempty (Interaction.TwoParty.Lens.run (commitPhase s k) P
    (sampler plainRoles _ fun c => liftCompLeft (draw c)))
  exact ⟨(parse s k r.1).1.path⟩

/-- The adversary publishes exactly at the marked oracle nodes and makes no publications
in the continuation. -/
private theorem publications_le (s : Schemes ambient p) (m : NodeSelection s b)
    (k : Path p → ProtocolSpec) (draw : Draw (commitPhase s k))
    (P : OpeningStrategy ambient (commitPhase s k))
    (f : (v : ViewTranscript p) → Draw (k v.path) → OpeningStrategy ambient (k v.path) →
      OracleComp (unifSpec + ambient) b.scheme.fc.sequentialBatch.OnlineOpenings)
    (responses : ∀ q, Nonempty (ambient q))
    (bound : ∀ r : Path p, (oracleNodes (p := p) r).countP (fun i => (m i).isSome) ≤ n) :
    IsQueryBoundP (publishSelected b s m k draw P f)
      (publicQuerySelector (fun _ => True)) n := by
  induction p generalizing n with
  | pure =>
    rw [publishSelected]
    exact (lift_no_publication (b := b) _).mono (Nat.zero_le _)
  | liftBind a next ih =>
    cases a with
    | message X =>
      rw [publishSelected]
      refine isQueryBoundP_bind_le (lift_no_publication (b := b) _) ?_ (Nat.zero_add n).le
      rintro ⟨x, tail⟩ _
      refine ih x (s x) (fun i => m ⟨x, i⟩) (fun r => k ⟨x, r⟩) _ tail
        (fun v => f ⟨x, v⟩) ?_
      intro r
      simpa only [oracleNodes, List.countP_map, Function.comp_def] using! bound ⟨x, r⟩
    | challenge C =>
      rw [publishSelected]
      refine isQueryBoundP_bind_le (lift_no_publication (b := b) _) ?_ (Nat.zero_add n).le
      intro more _
      refine isQueryBoundP_bind_le (lift_no_publication (b := b) _) ?_ (Nat.zero_add n).le
      intro x _
      exact ih () s m (fun r => k ⟨(), r⟩) _ (more x)
        (fun v => f ⟨x, v⟩) (fun r => bound ⟨(), r⟩)
    | oracle X I =>
      obtain ⟨⟨⟨⟩, r⟩⟩ := path_exists s k draw P responses
      rw [publishSelected]
      refine isQueryBoundP_bind_le (lift_no_publication (b := b) _) ?_ (Nat.zero_add n).le
      rintro ⟨cm, tail⟩ _
      dsimp only
      split
      · rename_i h hm
        have hbudget := bound ⟨(), r⟩
        simp only [oracleNodes, List.countP_cons, hm, Option.isSome_some, ↓reduceIte] at hbudget
        refine isQueryBoundP_bind_le (n := 1) (m := n - 1) ?_ ?_ (by omega)
        · exact (isQueryBoundP_query_iff
            (spec := unifSpec + ambient + (b.scheme.fc.Cm →ₒ Unit)) _ (.inr _) _).mpr
            fun _ => Nat.zero_lt_one
        · intro _ _
          refine ih () s.2 (fun i => m (.inr i)) (fun r => k ⟨(), r⟩) _ tail
            (fun v => f ⟨(), v⟩) ?_
          intro r'
          have hr := bound ⟨(), r'⟩
          simp only [oracleNodes, List.countP_cons, List.countP_map, Function.comp_def, hm,
            Option.isSome_some, ↓reduceIte] at hr
          exact Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hr)
      · refine ih () s.2 (fun i => m (.inr i)) (fun r => k ⟨(), r⟩) _ tail
          (fun v => f ⟨(), v⟩) ?_
        intro r'
        have hr := bound ⟨(), r'⟩
        simp only [oracleNodes, List.countP_cons, List.countP_map, Function.comp_def] at hr
        exact le_trans (Nat.le_add_right _ _) hr

end Publications

/-- All publications on a completed path have distinct extraction game labels. -/
private theorem adversary_publications (j : C.J) (responses : ∀ q, Nonempty (ambient q))
    (pp : (C.game j).scheme.fc.sequentialBatch.PP) :
    IsQueryBoundP (adversary s V adv (C.game j) (C.mark j) pp)
      (publicQuerySelector (fun _ => True)) 1 := by
  unfold adversary
  refine isQueryBoundP_bind_le (lift_no_publication (b := C.game j) _) ?_ (Nat.zero_add 1).le
  rintro ⟨input, state⟩ _
  refine publications_le _ _ _ _ _ _ responses ?_
  intro r
  let : DecidableEq C.J := C.eqJ
  have count := List.nodup_iff_count_le_one.mp (C.unique r) j
  rw [List.count_eq_countP, List.countP_map] at count
  have eq : (fun i => (C.mark j i).isSome) = ((fun x => x == j) ∘ C.label) := by
    funext i
    simp only [ExtractionGames.mark, Function.comp_apply]
    split <;> rename_i h <;> simp [h]
  rw [eq]
  exact count

section Prover

variable {b : OracleScheme ambient} {n : ℕ}

/-- The publication handler forwards all prover actions, including private draws. -/
private theorem publish_lift (b : OracleScheme ambient) {A : Type}
    (act : OracleComp (unifSpec + ambient) A) :
    simulateQ (OnlineAdversary.publishImpl b.scheme.fc.sequentialBatch) (liftCompLeft act) =
      act := by
  conv_rhs => rw [← simulateQ_id' act]
  rw [liftCompLeft, liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  exact simulateQ_spec_query _ _

/-- Publishing a commitment adds no world queries. For an arbitrary continuation, its
budget relative to the original tail therefore suffices for the entire prefix. -/
private theorem publish_world_bound (s : Schemes ambient p) (m : NodeSelection s b)
    (k : Path p → ProtocolSpec) (draw : Draw (commitPhase s k))
    (P : OpeningStrategy ambient (commitPhase s k))
    (f : (v : ViewTranscript p) → Draw (k v.path) → OpeningStrategy ambient (k v.path) →
      OracleComp (unifSpec + ambient) b.scheme.fc.sequentialBatch.OnlineOpenings)
    (g : b.scheme.fc.sequentialBatch.OnlineOpenings → OracleComp (unifSpec + ambient) PUnit)
    (hf : ∀ v d Q i, (∀ c, support (d c) = Set.univ) →
      IsQueryBoundP (runRemainder (q := k v.path) d Q) (publicQuerySelector (fun _ => True)) i →
      IsQueryBoundP (f v d Q >>= g) (publicQuerySelector (fun _ => True)) i)
    (full : ∀ c, support (draw c) = Set.univ)
    (h : IsQueryBoundP (runRemainder draw P) (publicQuerySelector (fun _ => True)) n) :
    IsQueryBoundP (simulateQ (OnlineAdversary.publishImpl b.scheme.fc.sequentialBatch)
      (publishSelected b s m k draw P f) >>= g) (publicQuerySelector (fun _ => True)) n := by
  induction p generalizing n with
  | pure =>
    erw [publishSelected, publish_lift b]
    exact hf ⟨⟩ draw P n full h
  | liftBind a next ih =>
    cases a with
    | message X =>
      erw [runRemainder, run_sampler_sender (roles := plainRoles) (a := .message X)
        (next := fun x => commitPhase (p := next x) (s x) fun r => k ⟨x, r⟩) rfl, cast_eq] at h
      erw [publishSelected, simulateQ_bind, publish_lift b, bind_assoc]
      refine h.bind_mono_right fun ⟨x, tail⟩ _ i hi => ?_
      exact ih x (s x) (fun i => m ⟨x, i⟩) (fun r => k ⟨x, r⟩)
        ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩ tail
        (fun v => f ⟨x, v⟩) (fun v => hf ⟨x, v⟩)
        (fun c => full ⟨.inr ⟨x, c.val⟩, c.property⟩) hi
    | challenge C =>
      erw [runRemainder, run_sampler_receiver (roles := plainRoles) (a := .challenge C)
        (next := fun _ => commitPhase (p := next ()) s fun r => k ⟨(), r⟩) rfl, cast_eq] at h
      erw [publishSelected, simulateQ_bind, publish_lift b, bind_assoc]
      refine h.bind_mono_right fun more _ i hi => ?_
      erw [simulateQ_bind, publish_lift b, bind_assoc]
      refine hi.bind_mono_right fun x _ j hj => ?_
      exact ih () s m (fun r => k ⟨(), r⟩)
        ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩ (more x)
        (fun v => f ⟨x, v⟩) (fun v => hf ⟨x, v⟩)
        (fun c => full ⟨.inr ⟨(), c.val⟩, c.property⟩) hj
    | oracle X I =>
      erw [runRemainder, run_sampler_sender (roles := plainRoles) (a := .message s.1.fc.Cm)
        (next := fun _ => commitPhase (p := next ()) s.2 fun r => k ⟨(), r⟩) rfl, cast_eq] at h
      erw [publishSelected, simulateQ_bind, publish_lift b, bind_assoc]
      refine h.bind_mono_right fun ⟨cm, tail⟩ _ i hi => ?_
      have htail := ih () s.2 (fun i => m (.inr i)) (fun r => k ⟨(), r⟩)
        ⟨fun c => draw ⟨.inr ⟨cm, c.val⟩, c.property⟩⟩ tail
        (fun v => f ⟨(), v⟩) (fun v => hf ⟨(), v⟩)
        (fun c => full ⟨.inr ⟨cm, c.val⟩, c.property⟩) hi
      dsimp only
      split
      · erw [simulateQ_bind]
        erw [simulateQ_spec_query]
        exact htail
      · exact htail

end Prover

omit [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)] in
/-- The challenger supplies private draws for the selected batch. All its possible
challenge values were possible under the original full-support sampler. -/
private theorem batch_world_bound (b : OracleScheme ambient)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (m : NodeSelection s b) (r : Path p) (c : Claims s r)
    (draw : Draw (openings s r c)) (P : OpeningStrategy ambient (openings s r c))
    (full : ∀ i, support (draw i) = Set.univ) (n : ℕ)
    (h : IsQueryBoundP (runRemainder draw P) (publicQuerySelector (fun _ => True)) n) :
    IsQueryBoundP (selectBatch b s m r c draw P >>= fun plan =>
      (fun _ => PUnit.unit) <$> collectClaims b chal plan)
      (publicQuerySelector (fun _ => True)) n := by
  rw [← _root_.map_bind, isQueryBoundP_map_iff]
  unfold collectClaims
  rw [collect_selectBatch]
  refine run_private_bound_of_support P draw _ (fun i => by rw [full]; exact Set.subset_univ _) _ ?_
  rw [← map_eq_pure_bind, isQueryBoundP_map_iff]
  unfold runRemainder at h
  rwa [← map_eq_pure_bind, isQueryBoundP_map_iff] at h

/-- The adversary uses the same prover actions as the adaptive execution. It makes no
additional world queries to publish a commitment, test replay or choose its opening. -/
private theorem adversary_world_bound (b : OracleScheme ambient) (m : NodeSelection s b)
    (bounded : IsQueryBoundP adv.program (AdaptiveProver.worldSelector (fun _ => True)) t)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler) (pp : b.scheme.fc.sequentialBatch.PP) :
    IsQueryBoundP (simulateQ (OnlineAdversary.publishImpl b.scheme.fc.sequentialBatch)
      (OnlineAdversary.play _ chal (adversary s V adv b m) pp))
      (publicQuerySelector (fun _ => True)) t := by
  let draw := challengeQueryImpl plainRoles (protocol s)
  have hdraw : ∀ c : ChallengeNode plainRoles (protocol s), support (draw c) = Set.univ :=
    fun c => support_uniformSample (challengeSpec plainRoles (protocol s) c)
  have h := adv.program_private_bound draw bounded
  apply (isQueryBoundP_map_iff _ (fun _ => PUnit.unit) _).mp
  simp only [OnlineAdversary.play, adversary, simulateQ_bind, publish_lift b,
    simulateQ_pure]
  erw [simulateQ_bind, publish_lift b, bind_assoc, _root_.map_bind]
  refine h.bind_mono_right fun ⟨input, state⟩ _ n hn => ?_
  rw [_root_.map_bind]
  refine publish_world_bound s m (openingPhase s) draw _ _
    (fun plan => (fun _ => PUnit.unit) <$> collectClaims b chal plan) ?_
    hdraw hn
  intro v d Q i full hQ
  erw [runRemainder, run_sampler_sender (roles := plainRoles) (a := .message (Claims s v.path))
    (next := openings s v.path) rfl, cast_eq] at hQ
  erw [bind_assoc]
  refine hQ.bind_mono_right fun ⟨c, more⟩ _ j hj => ?_
  dsimp only
  split
  · exact batch_world_bound s b chal m v.path c _ more
      (fun k => full ⟨.inr ⟨c, k.val⟩, k.property⟩) j hj
  · erw [LawfulMonad.pure_bind, collectClaims_empty, isQueryBoundP_map_iff,
      ← map_eq_pure_bind, isQueryBoundP_map_iff]
    exact hj

/-- The reduction submits at most one claim. Replay bounds its length on every supported
run before the game checks it, for every public parameter. -/
theorem adversary_bounded (j : C.J)
    (bounded : IsQueryBoundP adv.program (AdaptiveProver.worldSelector (fun _ => True)) t)
    (reads : ReadBound s d V) (cost : CheckBound (C.game j) (C.budget j).cost)
    (chal : (C.game j).scheme.fc.sequentialBatch.ChallengeSampler)
    (responses : ∀ q, Nonempty (ambient q)) :
    OnlineAdversary.Bounded chal (adversary s V adv (C.game j) (C.mark j))
      t ((C.budget j).reads * (C.budget j).cost) 1 := by
  intro pp
  exact ⟨adversary_world_bound s V adv t _ _ bounded chal pp,
    adversary_checks s d V adv C j reads cost chal pp,
    adversary_publications s d V adv C j responses pp⟩

end Interactive.BCS
