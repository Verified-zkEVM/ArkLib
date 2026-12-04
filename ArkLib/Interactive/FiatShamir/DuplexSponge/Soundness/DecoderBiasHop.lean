/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifier
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.Defs
public import ArkLib.Interactive.FiatShamir.DuplexSponge.DecoderBias
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import VCVio.OracleComp.Constructions.UniformPreimage
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

/-!
# The decoder-bias hop

The word hybrid with the word sampler (a uniform word and its decoding) and the word hybrid with
the challenge sampler (a uniform challenge and a uniform preimage) differ by the decoder bias of
the fresh word keys the direct program samples.

At one key the two samplers differ in total variation by the decoder bias of the key's node: both
laws are a draw of a challenge followed by a uniform preimage of it, and only the law of the
challenge differs. Cached keys cost nothing. While the adversary runs, each counted sponge query
reaches the word oracle at most once, through the simulator's block oracle; the direct verifier
then queries one word per challenge node of the proof path, and the nodes of a path have distinct
positions. The total cost is therefore at most `Q * bias.max + bias.total`.

The accounting uses weighted query budgets (`PFunctor.FreeM.IsChargeBound`): a handler pair that
differs by at most the charge of each query keeps the two runs of a program within its budget.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped NNReal ENNReal

/-! ## Charged handlers -/

section Charged

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- Two stateful handlers that differ in total variation by at most the charge of each query
keep the runs of a program within its weighted budget, counting what was already spent. -/
private theorem discreteTVDist_simulateQ_run_add_le {σ α : Type}
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (charge : ι → ℝ≥0)
    (hstep : ∀ t s, discreteTVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ charge t)
    (oa : OracleComp spec α) {budget spent : ℝ≥0}
    (hoa : IsChargeBound oa charge budget spent) (s : σ) :
    discreteTVDist ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) + spent ≤
      budget := by
  induction oa using OracleComp.inductionOn generalizing spent s with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, discreteTVDist.self, zero_add]
      exact_mod_cast hoa
  | query_bind t k ih =>
      replace hoa : spent + charge t ≤ budget ∧
          ∀ u, IsChargeBound (k u) charge budget (spent + charge t) := hoa
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, LawfulFunctor.id_map, StateT.run_bind]
      have hcont : ∀ us : spec.Range t × σ,
          discreteTVDist ((simulateQ impl₁ (k us.1)).run us.2)
            ((simulateQ impl₂ (k us.1)).run us.2) ≤
            (budget : ℝ) - ((spent + charge t : ℝ≥0) : ℝ) := fun us =>
        le_sub_iff_add_le.2 (ih us.1 (hoa.2 us.1) us.2)
      have hnn : (0 : ℝ) ≤ (budget : ℝ) - ((spent + charge t : ℝ≥0) : ℝ) :=
        sub_nonneg.2 (by exact_mod_cast hoa.1)
      have h₁ := discreteTVDist.bind_le ((impl₁ t).run s) ((impl₂ t).run s)
        (fun us => (simulateQ impl₁ (k us.1)).run us.2)
      have h₂ := discreteTVDist.bind_bind_le_of_forall_le ((impl₂ t).run s)
        (fun us => (simulateQ impl₁ (k us.1)).run us.2)
        (fun us => (simulateQ impl₂ (k us.1)).run us.2) hnn hcont
      have h₃ := discreteTVDist.triangle
        ((impl₁ t).run s >>= fun us => (simulateQ impl₁ (k us.1)).run us.2)
        ((impl₂ t).run s >>= fun us => (simulateQ impl₁ (k us.1)).run us.2)
        ((impl₂ t).run s >>= fun us => (simulateQ impl₂ (k us.1)).run us.2)
      have h₄ := hstep t s
      push_cast at h₂ ⊢
      linarith

/-- Two stateful handlers whose one-query runs differ in total variation by at most the charge of
the query keep the runs of a program within its charge budget. -/
theorem discreteTVDist_simulateQ_run_le {σ α : Type}
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (charge : ι → ℝ≥0)
    (hstep : ∀ t s, discreteTVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ charge t)
    (oa : OracleComp spec α) {budget : ℝ≥0} (hoa : IsChargeBound oa charge budget) (s : σ) :
    discreteTVDist ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) ≤ budget := by
  simpa using discreteTVDist_simulateQ_run_add_le impl₁ impl₂ charge hstep oa hoa s

/-- One query costs its charge. -/
theorem isChargeBound_query (t : ι) {c : ι → ℝ≥0} {budget : ℝ≥0} (h : c t ≤ budget) :
    IsChargeBound (query t : OracleComp spec (spec.Range t)) c budget :=
  ⟨(zero_add _).trans_le h, fun _ => (zero_add _).trans_le h⟩

/-- Every program stays within any budget under the zero charge. -/
theorem isChargeBound_zero {α : Type} (oa : OracleComp spec α) {budget spent : ℝ≥0}
    (h : spent ≤ budget) : IsChargeBound oa (fun _ : ι => (0 : ℝ≥0)) budget spent := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact h
  | query_bind t k ih =>
      refine ⟨(add_zero spent).trans_le h, fun u => ?_⟩
      have := ih u
      rwa [← add_zero spent] at this

/-- Private coins lifted beside another oracle cost nothing when the coins are free. -/
private theorem isChargeBound_liftComp_right {α : Type} (oa : ProbComp α)
    {c : (spec + unifSpec).Domain → ℝ≥0} (hc : ∀ n, c (.inr n) = 0) {budget spent : ℝ≥0}
    (h : spent ≤ budget) : IsChargeBound (liftComp oa (spec + unifSpec)) c budget spent :=
  IsChargeBound.liftM _ (c := fun _ => 0)
    (fun n => isChargeBound_query (spec := spec + unifSpec) (.inr n) (by simp [hc]))
    (isChargeBound_zero oa h)

/-- A lifted coin draw followed by programs within a budget stays within it. -/
private theorem isChargeBound_liftComp_right_bind {α β : Type} (oa : ProbComp α)
    (f : α → OracleComp (spec + unifSpec) β) {c : (spec + unifSpec).Domain → ℝ≥0}
    (hc : ∀ n, c (.inr n) = 0) {budget spent : ℝ≥0} (hs : spent ≤ budget)
    (hf : ∀ a, IsChargeBound (f a) c budget spent) :
    IsChargeBound (liftComp oa (spec + unifSpec) >>= f) c budget spent :=
  IsChargeBound.bind_of_le (isChargeBound_liftComp_right oa hc le_rfl) hs
    fun a _ h => (hf a).mono_spent h

end Charged

/-! ## One word key -/

section Fibers

variable {A B : Type} [DecidableEq A] [Fintype B] (ψ : B → A) (hψ : Function.Surjective ψ)

/-- A uniform point paired with its image is the image followed by a uniform preimage of it. -/
private theorem uniform_pair_evalDistEq [SampleableType B] :
    (do let b ← $ᵗ B; pure (ψ b, b) : ProbComp (A × B)) =ᵈ
      ((ψ <$> ($ᵗ B)) >>= fun a => (fun b => (a, b)) <$>
        UniformPreimage.sampleUniformPreimage ψ a (UniformPreimage.preimage_nonempty ψ hψ a)) := by
  let : MeasurableSpace (A × B) := ⊤
  rw [evalDistEq_iff_evalDist_eq]
  have := UniformPreimage.bind_uniform_fiber_observe ψ (fun a b => (pure (a, b) : ProbComp _))
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, LawfulMonad.pure_bind]
  exact this.symm

/-- A uniform element of a fiber, for any enumeration of it, is the uniform preimage sampler. -/
private theorem uniformElement_fiber_evalDistEq (fin : ∀ a, Fintype {b // ψ b = a})
    (ne : ∀ a, Nonempty {b // ψ b = a}) (a : A) :
    (do let w ← @uniformElement {b // ψ b = a} (fin a) (ne a); pure (a, w.1) :
        ProbComp (A × B)) =ᵈ
      ((fun b => (a, b)) <$>
        UniformPreimage.sampleUniformPreimage ψ a (UniformPreimage.preimage_nonempty ψ hψ a)) := by
  let : MeasurableSpace (A × B) := ⊤
  let : MeasurableSpace {b // ψ b = a} := ⊤
  rw [evalDistEq_iff_evalDist_eq, LawfulMonad.bind_pure_comp]
  simp only [UniformPreimage.sampleUniformPreimage, uniformElement, Functor.map_map]
  rw [evalDist_map_of_discrete, evalDist_map_of_discrete,
    SampleableType.evalDist_uniformSample_inst_irrel]

end Fibers

/-- A cached handler step is within the distance of the two handlers at that query. -/
private theorem discreteTVDist_withCaching_run_le {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [DecidableEq ι] (so₁ so₂ : QueryImpl spec ProbComp) (t : spec.Domain)
    (cache : spec.QueryCache) {ε : ℝ} (h : discreteTVDist (so₁ t) (so₂ t) ≤ ε) :
    discreteTVDist ((so₁.withCaching t).run cache) ((so₂.withCaching t).run cache) ≤ ε := by
  cases hc : cache t with
  | some u =>
      rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ hc,
        discreteTVDist.self]
      exact (discreteTVDist.nonneg _ _).trans h
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, QueryImpl.withCaching_run_none _ hc]
      exact (discreteTVDist.map_le _ _ _).trans h

/-! ## Budgets of the direct program -/

section Budgets

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] {δ : Nat}
  {schedule : StaticProtocol} [SampleableType U]
  [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]

/-- The charge of a hybrid query: `bias.max` for a sponge query, the bias of the key's position
for a word query, and nothing for private coins and world queries. -/
def hybridCharge {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec) :
    (hybridSpec ambient StmtIn U δ codec).Domain → ℝ≥0 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => bias.max) fun key => bias.bound (schedule.challengePosition key.2.2)))


/-- Completing a path of a static schedule queries each challenge position at most once: draws
within the bound of their positions give a completion within the sum of the bounds. -/
private theorem isChargeBound_completeWith {ι' : Type} {spec : OracleSpec.{0, 0} ι'}
    (c : ι' → ℝ≥0) :
    (schedule : StaticProtocol) → (path : Path schedule.toProtocol) →
    (draw : (q : ChallengeNode plainRoles schedule.toProtocol) →
      OracleComp spec (challengeSpec plainRoles schedule.toProtocol q)) →
    (bound : Fin schedule.challengeCount → ℝ≥0) →
    (∀ q, IsChargeBound (draw q) c (bound (schedule.challengePosition q))) →
    IsChargeBound (completeWith schedule.toProtocol path draw) c (∑ i, bound i)
  | .done, _, _, _, _ => isChargeBound_pure _
  | .message _ tail, ⟨msg, path⟩, draw, bound, h =>
      (isChargeBound_map_iff' _ _).2 <| isChargeBound_completeWith c tail path
        (fun q => draw (ChallengeNode.child msg q)) bound fun q => h (ChallengeNode.child msg q)
  | .challenge _ tail, ⟨⟨⟩, path⟩, draw, bound, h =>
      (IsChargeBound.bind (h ⟨.inl ⟨⟩, rfl⟩) fun _ => (isChargeBound_map_iff' _ _).2 <|
        isChargeBound_completeWith c tail path (fun q => draw (ChallengeNode.child () q))
          (fun i => bound i.succ) fun q => h (ChallengeNode.child () q)).mono
        (Fin.sum_univ_succ (n := tail.challengeCount) bound).symm.le

/-- The cost of a salted challenge node: the bias of its position in the source schedule. -/
def saltedNodeCharge {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) :
    ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol) → ℝ≥0
  | ⟨.inl (), _⟩ => 0
  | ⟨.inr ⟨_, node⟩, h⟩ => bias.bound (schedule.challengePosition ⟨node, h⟩)

omit [SpongeSize U] in
/-- Completing a salted path queries each challenge position of the source schedule at most
once. -/
theorem isChargeBound_complete_salted {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) (stmt : StmtIn) :
    (path : Path (saltedProtocol U δ schedule.toProtocol)) →
    IsChargeBound (complete stmt path) (fun key => saltedNodeCharge bias key.2) bias.total
  | ⟨salt, path⟩ => by
      let saltedChild (salt : Vector U δ) (q : ChallengeNode plainRoles schedule.toProtocol) :
          ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol) :=
        ChallengeNode.child (roles := plainRoles) (a := .message (Vector U δ))
          (next := fun _ => schedule.toProtocol) salt q
      refine (isChargeBound_map_iff' _ _).2 ?_
      have := isChargeBound_completeWith
        (spec := keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
        (fun key : StmtIn × ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol) =>
          saltedNodeCharge bias key.2) schedule path
        (fun q => keyByStatement stmt (saltedChild salt q)) bias.bound
        fun q => isChargeBound_query (stmt, saltedChild salt q) le_rfl
      exact this

/-- The direct verifier reads each challenge position of the proof path at most once. -/
private theorem isChargeBound_directDecide {StmtOut : Type} {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol) :
    IsChargeBound (directDecide V codec stmt proof) (hybridCharge (ambient := ambient) bias)
      bias.total := by
  let keyedCharge : (unifSpec + (ambient + keyedChallengeSpec StmtIn
      (saltedProtocol U δ schedule.toProtocol))).Domain → ℝ≥0 :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun key => saltedNodeCharge bias key.2)
  unfold directDecide liftDirect
  dsimp only
  rw [liftComp_fiatShamir_decide]
  refine isChargeBound_simulateQ (c := keyedCharge) (fun t => ?_) ?_
  · rcases t with n | q | ⟨key, ⟨_ | ⟨salt, node⟩, h⟩⟩
    · exact isChargeBound_query _ le_rfl
    · exact isChargeBound_query _ le_rfl
    · cases h
    · refine isChargeBound_simulateQ
        (c := fun key : StmtIn × Vector U δ × ChallengeNode plainRoles schedule.toProtocol =>
          bias.bound (schedule.challengePosition key.2.2))
        (fun _ => isChargeBound_query _ le_rfl) ?_
      exact (isChargeBound_map_iff' _ _).2 (isChargeBound_query _ le_rfl)
  · rw [← add_zero bias.total]
    refine IsChargeBound.bind ?_ fun _ => ?_
    · refine isChargeBound_simulateQ (c := fun key => saltedNodeCharge bias key.2)
        (fun _ => isChargeBound_query _ le_rfl) ?_
      exact isChargeBound_complete_salted bias stmt _
    · exact isChargeBound_simulateQ (c := fun _ => 0)
        (fun _ => isChargeBound_query _ le_rfl) (isChargeBound_zero _ le_rfl)

/-- A program making at most `Q` counted public queries reaches the hybrid oracles within
`Q * bias.max`: only its sponge queries are charged. -/
theorem isChargeBound_liftPublic {α : Type} {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (Q : ℕ)
    (hQ : program.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    IsChargeBound (liftPublic (δ := δ) (codec := codec) program)
      (hybridCharge (ambient := ambient) bias) (Q * bias.max) := by
  let scale : ℕ →+o ℝ≥0 :=
    { toFun := fun n => n * bias.max
      map_zero' := by simp
      map_add' := fun a b => by push_cast; ring
      monotone' := fun a b h => mul_le_mul_left (Nat.cast_le.2 h) _ }
  have hscale : ∀ n, scale n = n * bias.max := fun _ => rfl
  have hcount : IsChargeBound program (fun t =>
      if publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U) t then bias.max else 0)
      (Q * bias.max) := by
    have h := (((isQueryBoundP_iff_isChargeBound _ _ _).1 hQ).map scale).mono_charge
      (c' := fun t => if publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U) t
        then bias.max else 0) fun t => by
          by_cases ht : publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U) t <;>
            simp [ht, hscale]
    rwa [map_zero] at h
  refine isChargeBound_simulateQ (fun t => ?_) hcount
  rcases t with n | q | q <;>
    exact isChargeBound_query _ (by simp [hybridCharge, publicQueryCounts])

end Budgets

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U] {δ : Nat}
  {schedule : StaticProtocol} [Fintype U] [SampleableType U]
  [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
  [∀ n, SampleableType (Vector U n)]
  [∀ node : ChallengeNode plainRoles schedule.toProtocol,
    SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]

omit [SpongeSize U] [SpongeUnit U] in
/-- At one key, the word sampler and the challenge sampler differ by the decoder bias of the key's
challenge position. -/
private theorem discreteTVDist_wordSampler_challengeSampler_le {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles schedule.toProtocol) :
    discreteTVDist (wordSampler (StmtIn := StmtIn) (δ := δ) codec key)
      (challengeSampler codec key) ≤ bias.bound (schedule.challengePosition key.2.2) := by
  classical
  let ψ := codec.decode key.2.2
  have hψ : Function.Surjective ψ := codec.decode_surjective key.2.2
  let K : Move plainRoles (key.2.2.val.position schedule.toProtocol) → ProbComp _ := fun a =>
    (fun b => (a, b)) <$> UniformPreimage.sampleUniformPreimage ψ a
      (UniformPreimage.preimage_nonempty ψ hψ a)
  have hword : wordSampler (StmtIn := StmtIn) (δ := δ) codec key =ᵈ
      ((ψ <$> ($ᵗ (Vector U (codec.challengeSize key.2.2)))) >>= K) :=
    uniform_pair_evalDistEq ψ hψ
  have hchal : challengeSampler (StmtIn := StmtIn) (δ := δ) codec key =ᵈ
      ($ᵗ (Move plainRoles (key.2.2.val.position schedule.toProtocol)) >>= K) :=
    EvalDistEq.bind_congr_of_support _ fun a _ => uniformElement_fiber_evalDistEq ψ hψ _ _ a
  rw [discreteTVDist.congr_evalDistEq hword hchal]
  refine (discreteTVDist.bind_le _ _ K).trans ?_
  rw [discreteTVDist.comm]
  refine (le_of_eq ?_).trans (bias.decode_isBiased key.2.2)
  let : MeasurableSpace (Move plainRoles (key.2.2.val.position schedule.toProtocol)) := ⊤
  let : MeasurableSpace (Vector U (codec.challengeSize key.2.2)) := ⊤
  refine discreteTVDist.congr_evalDistEq
    (EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _))
    (EvalDistEq.map_congr _ ?_)
  exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)

/-! ## The simulator's block oracle -/

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

/-- The charge of a block-oracle query: `m` for a block, nothing for private coins. -/
def blockCharge (m : ℝ≥0) :
    (squeezeBlockSpec StmtIn U δ schedule.toProtocol + unifSpec).Domain → ℝ≥0 :=
  Sum.elim (fun _ => m) (fun _ => 0)

/-- At one block query, the block sources of the two samplers differ by at most `bias.max`; at
a private-coin query they agree. -/
private theorem discreteTVDist_challengeWordSource_le {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (t : (squeezeBlockSpec StmtIn U δ schedule.toProtocol + unifSpec).Domain)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    discreteTVDist
      ((challengeWordSource codec (wordSampler codec).withCaching t).run cache)
      ((challengeWordSource codec (challengeSampler codec).withCaching t).run cache) ≤
      blockCharge (StmtIn := StmtIn) (δ := δ) bias.max t := by
  rcases t with key | n
  · let wordCharge : (challengeWordSpec StmtIn U δ codec + unifSpec).Domain → ℝ≥0 :=
      Sum.elim (fun _ => bias.max) (fun _ => 0)
    refine discreteTVDist_simulateQ_run_le _ _ wordCharge (fun t c => ?_) _ ?_ cache
    · rcases t with k | n
      · simp only [QueryImpl.add_apply_inl, wordCharge, Sum.elim_inl]
        exact discreteTVDist_withCaching_run_le _ _ _ _
          ((discreteTVDist_wordSampler_challengeSampler_le bias k).trans
            (by exact_mod_cast Finset.le_sup (f := bias.bound) (Finset.mem_univ _)))
      · simp [wordCharge, discreteTVDist.self]
    · refine IsChargeBound.bind_of_le (L := bias.max) (isChargeBound_query _ le_rfl) le_rfl
        fun _ _ hs => ?_
      exact IsChargeBound.bind_of_le (isChargeBound_liftComp_right _ (fun _ => rfl) hs)
        le_rfl fun _ _ h => h
  · simp [challengeWordSource, blockCharge, discreteTVDist.self]

omit [Fintype U] [SampleableType U] [∀ node : ChallengeNode plainRoles schedule.toProtocol,
    SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)] in
/-- One simulator step queries the block oracle at most once. -/
private theorem isChargeBound_simulatorImpl_run (codec : Codec schedule.toProtocol U) (m : ℝ≥0)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : SimulatorState StmtIn U δ schedule.toProtocol) :
    IsChargeBound ((simulatorImpl codec q).run state) (blockCharge (StmtIn := StmtIn) (δ := δ) m)
      m := by
  have hcoins : ∀ n, blockCharge (StmtIn := StmtIn) (U := U) (δ := δ) (schedule := schedule) m
      (.inr n) = 0 := fun _ => rfl
  rcases q with stmt | input | output
  · simp only [simulatorImpl, simulatorHash, StateT.run_bind, StateT.run_get,
      LawfulMonad.pure_bind]
    split
    · exact zero_le
    · simp only [simulatorUniform, StateT.run_bind, StateT.run_lift, StateT.run_set,
        StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
      exact isChargeBound_liftComp_right_bind _ _ hcoins (zero_le) fun _ => zero_le
  · simp only [simulatorImpl, simulatorForward, StateT.run_bind, StateT.run_get,
      LawfulMonad.pure_bind]
    split
    · exact zero_le
    · split
      · simp only [simulatorUniform, StateT.run_bind, StateT.run_lift, StateT.run_set,
          StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
        refine IsChargeBound.bind_of_le (L := m) (isChargeBound_query _ le_rfl) le_rfl
          fun _ _ hs => ?_
        exact isChargeBound_liftComp_right_bind _ _ hcoins hs fun _ => hs
      · simp only [simulatorUniform, StateT.run_bind, StateT.run_lift, StateT.run_set,
          StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
        exact isChargeBound_liftComp_right_bind _ _ hcoins (zero_le) fun _ => zero_le
  · simp only [simulatorImpl, simulatorInverse, StateT.run_bind, StateT.run_get,
      LawfulMonad.pure_bind]
    split
    · exact zero_le
    · simp only [simulatorUniform, StateT.run_bind, StateT.run_lift, StateT.run_set,
        StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
      exact isChargeBound_liftComp_right_bind _ _ hcoins (zero_le) fun _ => zero_le

/-! ## The word hybrid -/

/-- One step of the two word hybrids differs by at most the charge of the query. -/
theorem discreteTVDist_wordGameImpl_le {α : Type} {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (t : (hybridSpec ambient StmtIn U δ codec).Domain) (s : α × WordState StmtIn U δ codec) :
    discreteTVDist ((wordGameImpl codec ambientImpl (wordSampler codec) t).run s)
      ((wordGameImpl codec ambientImpl (challengeSampler codec) t).run s) ≤
      hybridCharge bias t := by
  rcases t with n | q | q | key
  · exact (discreteTVDist.self _).le.trans (by simp)
  · exact (discreteTVDist.self _).le.trans (by simp)
  · simp only [wordGameImpl, simulatorWith, StateT.run_mk, bind_assoc, LawfulMonad.pure_bind]
    refine (discreteTVDist.bind_le _ _ _).trans ?_
    exact discreteTVDist_simulateQ_run_le _ _ (blockCharge bias.max)
      (fun t c => discreteTVDist_challengeWordSource_le bias t c) _
      (isChargeBound_simulatorImpl_run codec bias.max q s.2.1) s.2.2
  · simp only [wordGameImpl, StateT.run_mk]
    refine (discreteTVDist.bind_le _ _ _).trans ?_
    exact discreteTVDist_withCaching_run_le _ _ _ _
      (discreteTVDist_wordSampler_challengeSampler_le bias key)

/-- **Decoder-bias hop.** Replacing the word sampler by the challenge sampler in the
direct-verifier word hybrid costs at most `Q * bias.max + bias.total`. -/
theorem prEvent_wordDirect_word_le_challenge {StmtOut : Type}
    {ProverOut : Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) → Type}
    {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← playWordGame codec world (wordSampler codec) (wordDirectProgram V codec adv)}[
        event z.1] ≤
      Pr{let z ← playWordGame codec world (challengeSampler codec)
          (wordDirectProgram V codec adv)}[event z.1] +
        Q * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  have hprog : IsChargeBound (wordDirectProgram V codec adv)
      (hybridCharge (ambient := ambient) bias) (Q * bias.max + bias.total) := by
    refine IsChargeBound.bind (isChargeBound_liftPublic bias _ Q hQ) fun x => ?_
    obtain ⟨stmt, proof, _⟩ := x
    exact (IsChargeBound.bind (B₂ := 0) (isChargeBound_directDecide bias V stmt proof) fun _ =>
      isChargeBound_pure _).mono (add_zero _).le
  have hTV : discreteTVDist
      (playWordGame codec world (wordSampler codec) (wordDirectProgram V codec adv))
      (playWordGame codec world (challengeSampler codec) (wordDirectProgram V codec adv)) ≤
      ((Q * bias.max + bias.total : ℝ≥0) : ℝ) := by
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ (by positivity) fun a => ?_
    refine (discreteTVDist.bind_le _ _ _).trans ?_
    exact discreteTVDist_simulateQ_run_le _ _ (hybridCharge bias)
      (discreteTVDist_wordGameImpl_le bias world.impl) _ hprog _
  refine (prEvent_le_prEvent_add_ofReal_discreteTVDist _
    (playWordGame codec world (challengeSampler codec) (wordDirectProgram V codec adv))
    (fun z => event z.1)).trans ?_
  rw [add_assoc]
  gcongr
  refine (ENNReal.ofReal_le_ofReal hTV).trans_eq ?_
  rw [ENNReal.ofReal_coe_nnreal]
  push_cast
  rfl

end Interactive.DuplexSponge
