/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifier
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.Defs
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TranslatedProver
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.PositionBias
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

The native `codecBridge` has the same joint answer-and-cache law as the cached
verifier-message-and-preimage sampler (`codecBridge_wordCache_evalDistEq`). Its decoded cache
agrees with the memo on every supported run (`codecBridge_cached_support`).
`codecBridge_run_wordCache_evalDistEq` extends the law to adaptive programs, including programs
that retain their ordered query logs. `d2sProgram_saltedSource_evalDistEq` connects the concrete
D2S prover program in the salted FS game to the cached challenge-word source. It preserves the
program output jointly with the final ambient state and keyed FS cache.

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

/-! ## The native codec bridge and its caches -/

section NativeBridge

private theorem nested_observe_evalDistEq
    {ι κ σ τ υ α β : Type} {spec : OracleSpec ι} {source : OracleSpec κ}
    (outer : QueryImpl source (StateT τ ProbComp))
    (inner : QueryImpl spec (StateT σ (OracleComp source)))
    (target : QueryImpl spec (StateT υ ProbComp))
    (inv : σ → τ → Prop) (project : σ → τ → υ)
    (hinv : ∀ q s t, inv s t → ∀ z ∈ support
      ((simulateQ outer ((inner q).run s)).run t), inv z.1.2 z.2)
    (hstep : ∀ q s t, inv s t →
      (fun z => (z.1.1, project z.1.2 z.2)) <$>
        (simulateQ outer ((inner q).run s)).run t =ᵈ (target q).run (project s t))
    (observe : α → σ → τ → β) (readout : α → υ → β)
    (hobs : ∀ x s t, inv s t → observe x s t = readout x (project s t))
    (program : OracleComp spec α) (s : σ) (t : τ) (hs : inv s t) :
    (fun z => observe z.1.1 z.1.2 z.2) <$>
      (simulateQ outer ((simulateQ inner program).run s)).run t =ᵈ
        (fun z => readout z.1 z.2) <$> (simulateQ target program).run (project s t) := by
  induction program using OracleComp.inductionOn generalizing s t with
  | pure a => simp [hobs a s t hs]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, _root_.map_bind]
    refine (EvalDistEq.bind_congr_of_support _ fun z hz =>
      ih z.1.1 z.1.2 z.2 (hinv q s t hs z hz)).trans ?_
    simpa only [bind_map_left] using (hstep q s t hs).bind_left
      (fun z => (fun y => readout y.1 y.2) <$> (simulateQ target (next z.1)).run z.2)

private theorem nested_project_evalDistEq
    {ι κ σ τ υ α : Type} {spec : OracleSpec ι} {source : OracleSpec κ}
    (outer : QueryImpl source (StateT τ ProbComp))
    (inner : QueryImpl spec (StateT σ (OracleComp source)))
    (target : QueryImpl spec (StateT υ ProbComp))
    (inv : σ → τ → Prop) (project : σ → τ → υ)
    (hinv : ∀ q s t, inv s t → ∀ z ∈ support
      ((simulateQ outer ((inner q).run s)).run t), inv z.1.2 z.2)
    (hstep : ∀ q s t, inv s t →
      (fun z => (z.1.1, project z.1.2 z.2)) <$>
        (simulateQ outer ((inner q).run s)).run t =ᵈ (target q).run (project s t))
    (program : OracleComp spec α) (s : σ) (t : τ) (hs : inv s t) :
    (fun z => (z.1.1, project z.1.2 z.2)) <$>
      (simulateQ outer ((simulateQ inner program).run s)).run t =ᵈ
        (simulateQ target program).run (project s t) := by
  have h := nested_observe_evalDistEq outer inner target inv project hinv hstep
    (fun x s t => (x, project s t)) (fun x u => (x, u))
    (fun _ _ _ _ => rfl) program s t hs
  change _ =ᵈ (id <$> _) at h
  simpa only [LawfulFunctor.id_map] using h


variable {StmtIn U : Type} {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  (codec : Codec protocol U)

/-- The FS cache determined by the words already sampled by the codec bridge. -/
def memoDecodedCache (memo : TraceTransform.Memo StmtIn U δ codec) :
    (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache :=
  QueryCache.ofFn fun key => (memo.dlookup key).map (codec.decode key.2.2)

private theorem memo_dlookup_append_fresh
    (memo : TraceTransform.Memo StmtIn U δ codec)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (word : Vector U (codec.challengeSize key.2.2)) (hfresh : memo.dlookup key = none) :
    ∀ q, (List.concat memo ⟨key, word⟩).dlookup q =
      Function.update (fun q => memo.dlookup q) key (some word) q := by
  intro q
  by_cases heq : q = key
  · subst q
    simp [List.concat_eq_append, List.dlookup_append, hfresh]
  · have hs : ([⟨key, word⟩] : TraceTransform.Memo StmtIn U δ codec).dlookup q = none :=
      List.dlookup_cons_ne ([] : TraceTransform.Memo StmtIn U δ codec) ⟨key, word⟩ heq
    simp [List.concat_eq_append, List.dlookup_append, hs, Function.update_of_ne heq]

/-- Appending a newly sampled word records exactly its decoded FS answer. -/
theorem memoDecodedCache_append
    (memo : TraceTransform.Memo StmtIn U δ codec)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (word : Vector U (codec.challengeSize key.2.2)) (hfresh : memo.dlookup key = none) :
    memoDecodedCache codec (List.concat memo ⟨key, word⟩) =
      (memoDecodedCache codec memo).cacheQuery key (codec.decode key.2.2 word) := by
  refine QueryCache.ext fun q => ?_
  simp only [memoDecodedCache, QueryCache.ofFn_apply,
    memo_dlookup_append_fresh codec memo key word hfresh]
  by_cases heq : q = key
  · subst q
    simp only [Function.update_self, QueryCache.cacheQuery,
      QueryCache.ofFn_apply]
    rfl
  · simp only [Function.update_of_ne heq, QueryCache.cacheQuery, QueryCache.ofFn_apply]

variable [Fintype U]
  [∀ node : ChallengeNode plainRoles protocol,
    DecidableEq (Move plainRoles (node.val.position protocol))]

omit [Fintype U] [∀ node : ChallengeNode plainRoles protocol,
  DecidableEq (Move plainRoles (node.val.position protocol))] in
/-- Private coins in the codec bridge leave the FS cache unchanged. -/
private theorem codecBridge_coins {α : Type}
    (sampler : QueryImpl (TraceTransform.targetSpec StmtIn U δ protocol) ProbComp)
    (p : ProbComp α) (cache : (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache) :
    (simulateQ (sampler.withCaching +
      (⟨fun n => StateT.lift (query (spec := unifSpec) n)⟩ : QueryImpl unifSpec
        (StateT (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache ProbComp)))
      (liftComp p (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec))).run cache =
        (fun x => (x, cache)) <$> p := by
  exact QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl) p cache

/-- Interpreting the concrete codec bridge against a consistent cached source queries that
source at every occurrence, and samples a fiber only for a new word. -/
theorem codecBridge_cached_run
    (sampler : QueryImpl (TraceTransform.targetSpec StmtIn U δ protocol) ProbComp)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (memo : TraceTransform.Memo StmtIn U δ codec) :
    (simulateQ (sampler.withCaching +
      (⟨fun n => StateT.lift (query (spec := unifSpec) n)⟩ : QueryImpl unifSpec
        (StateT (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache ProbComp)))
      ((codecBridge codec key).run memo)).run (memoDecodedCache codec memo) =
      (match memo.dlookup key with
      | some word => pure (((codec.decode key.2.2 word, word), memo), memoDecodedCache codec memo)
      | none => do
        let answer ← sampler key
        let word ← UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
          (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)
        pure (((answer, word), List.concat memo ⟨key, word⟩),
          (memoDecodedCache codec memo).cacheQuery key answer)) := by
  simp only [codecBridge, StateT.run_bind, StateT.run_lift, StateT.run_get,
    LawfulMonad.pure_bind, bind_assoc, simulateQ_bind, simulateQ_HasQuery_query,
    QueryImpl.add_apply_inl]
  cases hm : memo.dlookup key with
  | some word =>
    have hc : memoDecodedCache codec memo key = some (codec.decode key.2.2 word) := by
      simp only [memoDecodedCache, QueryCache.ofFn_apply, hm]
      rfl
    rw [QueryImpl.withCaching_run_some _ hc]
    simp only [LawfulMonad.pure_bind]
    rfl
  | none =>
    have hc : memoDecodedCache codec memo key = none := by
      simp only [memoDecodedCache, QueryCache.ofFn_apply, hm]
      rfl
    rw [QueryImpl.withCaching_run_none _ hc]
    simp only [bind_map_left, StateT.run_bind, StateT.run_lift, StateT.run_set,
      LawfulMonad.pure_bind, bind_assoc, simulateQ_bind, codecBridge_coins, List.concat_eq_append]
    rfl

/-- The native bridge keeps its word memo and the FS cache consistent on every branch.
Its returned word decodes to the actual FS answer, including memo hits. -/
theorem codecBridge_cached_support
    (sampler : QueryImpl (TraceTransform.targetSpec StmtIn U δ protocol) ProbComp)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (memo : TraceTransform.Memo StmtIn U δ codec)
    (result : ((challengeWordSpec StmtIn U δ codec).Range key ×
      TraceTransform.Memo StmtIn U δ codec) ×
        (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache)
    (h : result ∈ support
      ((simulateQ (sampler.withCaching +
        (⟨fun n => StateT.lift (query (spec := unifSpec) n)⟩ : QueryImpl unifSpec
          (StateT (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache ProbComp)))
        ((codecBridge codec key).run memo)).run (memoDecodedCache codec memo))) :
    codec.decode key.2.2 result.1.1.2 = result.1.1.1 ∧
      result.2 = memoDecodedCache codec result.1.2 := by
  rw [codecBridge_cached_run] at h
  cases hm : memo.dlookup key with
  | some word =>
    simp only [hm, mem_support_pure_iff] at h
    subst result
    exact ⟨rfl, rfl⟩
  | none =>
    simp only [hm, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨answer, _, word, hw, rfl⟩ := h
    have hd := UniformPreimage.mem_support_sampleUniformPreimage _ _ _ hw
    refine ⟨hd, ?_⟩
    rw [memoDecodedCache_append codec memo key word hm, hd]

/-- The encoded-word cache determined by the bridge memo. -/
def memoWordCache (memo : TraceTransform.Memo StmtIn U δ codec) :
    (challengeWordSpec StmtIn U δ codec).QueryCache :=
  QueryCache.ofFn fun key => (memo.dlookup key).map (fun word => (codec.decode key.2.2 word, word))

omit [Fintype U] [∀ node : ChallengeNode plainRoles protocol,
  DecidableEq (Move plainRoles (node.val.position protocol))] in
/-- Appending a new word records its encoded answer without changing any other key. -/
theorem memoWordCache_append
    (memo : TraceTransform.Memo StmtIn U δ codec)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (word : Vector U (codec.challengeSize key.2.2)) (hfresh : memo.dlookup key = none) :
    memoWordCache codec (List.concat memo ⟨key, word⟩) =
      (memoWordCache codec memo).cacheQuery key (codec.decode key.2.2 word, word) := by
  refine QueryCache.ext fun q => ?_
  simp only [memoWordCache, QueryCache.ofFn_apply,
    memo_dlookup_append_fresh codec memo key word hfresh]
  by_cases heq : q = key
  · subst q
    simp only [Function.update_self, QueryCache.cacheQuery, QueryCache.ofFn_apply]
    rfl
  · simp only [Function.update_of_ne heq, QueryCache.cacheQuery, QueryCache.ofFn_apply]

variable [∀ node : ChallengeNode plainRoles protocol,
  SampleableType (Move plainRoles (node.val.position protocol))]

omit [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem challengeSampler_native_evalDistEq
    (key : (challengeWordSpec StmtIn U δ codec).Domain) :
    challengeSampler codec key =ᵈ
      (do
        let answer ← $ᵗ (Move plainRoles (key.2.2.val.position protocol))
        (fun word => (answer, word)) <$>
          UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
            (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)) := by
  let ψ := codec.decode key.2.2
  have hψ : Function.Surjective ψ := codec.decode_surjective key.2.2
  let K : Move plainRoles (key.2.2.val.position protocol) → ProbComp _ := fun a =>
    (fun word => (a, word)) <$> UniformPreimage.sampleUniformPreimage ψ a
      (UniformPreimage.preimage_nonempty ψ hψ a)
  have h : challengeSampler codec key =ᵈ
      ($ᵗ (Move plainRoles (key.2.2.val.position protocol)) >>= K) :=
    EvalDistEq.bind_congr_of_support _ fun a _ =>
      uniformElement_fiber_evalDistEq ψ hψ
        (fun x => @Subtype.fintype _ (fun y => ψ y = x) (fun _ => Classical.propDecidable _) _)
        (fun x => (hψ x).elim fun y h => ⟨⟨y, h⟩⟩) a
  exact h

/-- One native codec-bridge step in the cached FS oracle has the joint law of the cached
verifier-message-and-preimage sampler, including the resulting word cache. -/
theorem codecBridge_wordCache_evalDistEq
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (memo : TraceTransform.Memo StmtIn U δ codec) :
    (fun z => (z.1.1, memoWordCache codec z.1.2)) <$>
      (simulateQ ((⟨fun q => $ᵗ (Move plainRoles (q.2.2.val.position protocol))⟩ : QueryImpl
          (TraceTransform.targetSpec StmtIn U δ protocol) ProbComp).withCaching +
        (⟨fun n => StateT.lift (query (spec := unifSpec) n)⟩ : QueryImpl unifSpec
          (StateT (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache ProbComp)))
        ((codecBridge codec key).run memo)).run (memoDecodedCache codec memo) =ᵈ
      ((challengeSampler codec).withCaching key).run (memoWordCache codec memo) := by
  rw [codecBridge_cached_run]
  cases hm : memo.dlookup key with
  | some word =>
    have hc : memoWordCache codec memo key = some (codec.decode key.2.2 word, word) := by
      simp only [memoWordCache, QueryCache.ofFn_apply, hm]
      rfl
    rw [QueryImpl.withCaching_run_some _ hc]
    exact EvalDistEq.rfl
  | none =>
    have hc : memoWordCache codec memo key = none := by
      simp only [memoWordCache, QueryCache.ofFn_apply, hm]
      rfl
    rw [QueryImpl.withCaching_run_none _ hc]
    have hs := (challengeSampler_native_evalDistEq codec key).map
      (fun pair => (pair, (memoWordCache codec memo).cacheQuery key pair))
    apply EvalDistEq.trans _ hs.symm
    change ((fun z => (z.1.1, memoWordCache codec z.1.2)) <$>
      (do
        let a ← $ᵗ (Move plainRoles (key.2.2.val.position protocol))
        let w ← UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) a
          (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) a)
        pure (((a, w), List.concat memo ⟨key, w⟩),
          (memoDecodedCache codec memo).cacheQuery key a))) =ᵈ _
    simp only [_root_.map_bind, LawfulApplicative.map_pure]
    refine EvalDistEq.bind_right _ fun answer => ?_
    change (do
      let word ← UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
        (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)
      pure ((answer, word), memoWordCache codec (List.concat memo ⟨key, word⟩))) =ᵈ
      ((fun pair : (challengeWordSpec StmtIn U δ codec).Range key =>
        (pair, (memoWordCache codec memo).cacheQuery key pair)) <$>
        ((fun word => (show (challengeWordSpec StmtIn U δ codec).Range key from
          (answer, word))) <$>
          UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
            (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)))
    rw [Functor.map_map, map_eq_pure_bind]
    refine EvalDistEq.bind_congr_of_support _ fun word hw => ?_
    have hd := UniformPreimage.mem_support_sampleUniformPreimage _ _ _ hw
    rw [memoWordCache_append codec memo key word hm, hd]

/-- Every adaptive program sees the cached verifier-message-and-preimage sampler through the
native codec bridge. The result is joint with the final word cache, so the program may retain
its entire ordered query log. -/
theorem codecBridge_run_wordCache_evalDistEq {α : Type}
    (program : OracleComp (challengeWordSpec StmtIn U δ codec + unifSpec) α)
    (memo : TraceTransform.Memo StmtIn U δ codec) :
    let inner : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
        (StateT (TraceTransform.Memo StmtIn U δ codec)
          (OracleComp (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec))) :=
      codecBridge (StmtIn := StmtIn) (δ := δ) codec + (⟨fun n => StateT.lift
        (query (spec := TraceTransform.targetSpec StmtIn U δ protocol + unifSpec) (.inr n))⟩ :
          QueryImpl unifSpec (StateT (TraceTransform.Memo StmtIn U δ codec)
            (OracleComp (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec))))
    let outer : QueryImpl (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec)
        (StateT (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache ProbComp) :=
      (⟨fun q => $ᵗ (Move plainRoles (q.2.2.val.position protocol))⟩ :
        QueryImpl (TraceTransform.targetSpec StmtIn U δ protocol) ProbComp).withCaching +
        (⟨fun n => StateT.lift (query (spec := unifSpec) n)⟩ : QueryImpl unifSpec
          (StateT (TraceTransform.targetSpec StmtIn U δ protocol).QueryCache ProbComp))
    let target : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
        (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp) :=
      (challengeSampler (StmtIn := StmtIn) (δ := δ) codec).withCaching +
        (⟨fun n => StateT.lift (query (spec := unifSpec) n)⟩ : QueryImpl unifSpec
          (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))
    (fun z => (z.1.1, memoWordCache codec z.1.2)) <$>
      (simulateQ outer ((simulateQ inner program).run memo)).run (memoDecodedCache codec memo) =ᵈ
        (simulateQ target program).run (memoWordCache codec memo) := by
  dsimp only
  apply nested_project_evalDistEq (inv := fun m cache => cache = memoDecodedCache codec m)
    (project := fun m _ => memoWordCache codec m) _ _ _ ?_ ?_ program memo _ rfl
  · intro q m cache heq z hz
    subst cache
    rcases q with key | coin
    · exact (codecBridge_cached_support codec _ key m z hz).2
    · simp only [QueryImpl.add_apply_inr, StateT.run_lift, simulateQ_bind,
        simulateQ_HasQuery_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨answer, ⟨value, _, rfl⟩, rfl⟩ := hz
      rfl
  · intro q m cache heq
    subst cache
    rcases q with key | coin
    · exact codecBridge_wordCache_evalDistEq codec key m
    · simp only [QueryImpl.add_apply_inr, StateT.run_lift, simulateQ_bind,
        simulateQ_HasQuery_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        _root_.map_bind, LawfulApplicative.map_pure]
      exact EvalDistEq.rfl

end NativeBridge

/-! ## The native bridge in the salted Fiat–Shamir game -/

section SaltedNativeBridge

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [Fintype U]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

local notation "Key" => StmtIn × Vector U δ × ChallengeNode plainRoles protocol
local notation "FS" =>
  unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
local notation "UnSalted" => unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)
local notation "Source" => TraceTransform.targetSpec StmtIn U δ protocol + unifSpec
local notation "WSpec" c => challengeWordSpec StmtIn U δ c
local notation "FullSpec" c => unifSpec + (ambient + WSpec c)
local notation "Memo" c => TraceTransform.Memo StmtIn U δ c
local notation "WC" c => OracleSpec.QueryCache (WSpec c)
local notation "KC" =>
  OracleSpec.QueryCache (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

/-- Route the codec bridge’s source queries to the coin and verifier-message slots. -/
def codecSource : QueryImpl Source (OracleComp UnSalted) :=
  ⟨fun
    | .inl key => query (spec := UnSalted) (.inr (.inr key))
    | .inr n => query (spec := UnSalted) (.inl n)⟩

/-- The stateful handler used by `codecTransform`. -/
noncomputable def nativeCodecImpl (codec : Codec protocol U) :
    QueryImpl (FullSpec codec) (StateT (Memo codec) (OracleComp UnSalted)) := by
  classical
  exact ⟨fun
    | .inl n => StateT.lift (query (spec := UnSalted) (.inl n))
    | .inr (.inl q) => StateT.lift (query (spec := UnSalted) (.inr (.inl q)))
    | .inr (.inr key) => StateT.mk fun memo =>
      simulateQ codecSource ((codecBridge codec key).run memo)⟩

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
/-- The codec transformation runs the handler from an empty memo and returns its output. -/
theorem codecTransform_eq_nativeCodecImpl (codec : Codec protocol U) {α : Type}
    (program : OracleComp (FullSpec codec) α) :
    (by classical exact codecTransform codec program) =
      Prod.fst <$> (simulateQ (nativeCodecImpl codec) program).run [] := rfl

/-- Private coins, the stateful ambient world, and a cached verifier-message-and-word oracle. -/
def cachedWordSourceImpl (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (WSpec codec) ProbComp) :
    QueryImpl (FullSpec codec) (StateT (world.State × WC codec) ProbComp) where
  toFun
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl q) => StateT.mk fun (a, c) =>
    Prod.map id (·, c) <$> (world.impl q).run a
  | .inr (.inr key) => StateT.mk fun (a, c) =>
    Prod.map id (a, ·) <$> (sampler.withCaching key).run c

omit [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)] [Fintype U]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
private theorem coinRoute_run (world : StatefulOracle unifSpec ambient)
    {α : Type} (program : ProbComp α) (s : world.State × KC) :
    (simulateQ ((fsGameImpl world ∘ₛ saltedSource) ∘ₛ (codecSource (ambient := ambient)))
      (liftComp program Source)).run s = (fun a => (a, s)) <$> program := by
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro n s'
  change (simulateQ (fsGameImpl world ∘ₛ saltedSource)
    (query (spec := UnSalted) (.inl n))).run s' = _
  rw [simulateQ_HasQuery_query, QueryImpl.apply_compose]
  change (simulateQ (fsGameImpl world)
    (query (spec := FS) (.inl n))).run s' = _
  rw [simulateQ_HasQuery_query, fsGameImpl_run_coin]

omit [∀ node : ChallengeNode plainRoles protocol,
  SampleableType (Move plainRoles (node.val.position protocol))] in
private theorem codecKey_run (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (key : Key) (memo : Memo codec) (a : world.State) :
    (simulateQ (fsGameImpl world ∘ₛ saltedSource)
      (((nativeCodecImpl codec) (.inr (.inr key))).run memo)).run
      (a, keyedCacheOf (memoWordCache codec memo)) =
    let act := match memo.dlookup key with
      | some word => pure (((codec.decode key.2.2 word, word), memo),
          (a, keyedCacheOf (memoWordCache codec memo)))
      | none => do
          let answer ← $ᵗ (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
            (key.1, saltedNode key.2.1 key.2.2))
          let word ← (by
            classical
            exact UniformPreimage.sampleUniformPreimage (codec.decode key.2.2)
              (challengeOfKeyed key answer)
              (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _)
                (challengeOfKeyed key answer)))
          pure (((challengeOfKeyed key answer, word), memo ++ [⟨key, word⟩]),
            (a, (keyedCacheOf (memoWordCache codec memo)).cacheQuery
              (key.1, saltedNode key.2.1 key.2.2) answer))
    act := by
  classical
  change (simulateQ (fsGameImpl world ∘ₛ saltedSource)
    (simulateQ codecSource ((codecBridge codec key).run memo))).run
      (a, keyedCacheOf (memoWordCache codec memo)) = _
  rw [← QueryImpl.simulateQ_compose]
  let impl : QueryImpl Source (StateT (world.State × KC) ProbComp) :=
    (fsGameImpl world ∘ₛ saltedSource) ∘ₛ codecSource
  have hreply : ∀ s : world.State × KC, (impl (.inl key)).run s =
      (fun z => (challengeOfKeyed key z.1, (s.1, z.2))) <$>
        ((keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).randomOracle
          (key.1, saltedNode key.2.1 key.2.2)).run s.2 := by
    rintro ⟨a', c⟩
    simp only [impl, QueryImpl.apply_compose]
    change (simulateQ (fsGameImpl world ∘ₛ saltedSource)
      (query (spec := UnSalted) (.inr (.inr key)))).run (a', c) = _
    rw [simulateQ_HasQuery_query, QueryImpl.apply_compose]
    change (simulateQ (fsGameImpl world)
      (challengeOfKeyed key <$>
        query (spec := FS) (.inr (.inr (key.1, saltedNode key.2.1 key.2.2))))).run (a', c) = _
    rw [simulateQ_map, StateT.run_map, simulateQ_HasQuery_query, fsGameImpl_run_keyed,
      Functor.map_map]
    rfl
  change (simulateQ impl ((codecBridge codec key).run memo)).run _ = _
  simp only [codecBridge, StateT.run_bind, StateT.run_lift, StateT.run_get,
    LawfulMonad.pure_bind, bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]
  cases hm : memo.dlookup key with
  | some word =>
    have hc : keyedCacheOf (memoWordCache codec memo) (key.1, saltedNode key.2.1 key.2.2) =
        some (keyedOfChallenge key (codec.decode key.2.2 word)) := by
      change ((memo.dlookup key).map (fun w => (codec.decode key.2.2 w, w))).map Prod.fst = _
      rw [hm]
      rfl
    rw [hreply, QueryImpl.withCaching_run_some _ hc]
    simp only [LawfulApplicative.map_pure]
    rfl
  | none =>
    have hc : keyedCacheOf (memoWordCache codec memo)
        (key.1, saltedNode key.2.1 key.2.2) = none := by
      change ((memo.dlookup key).map (fun w => (codec.decode key.2.2 w, w))).map Prod.fst = _
      rw [hm]
      rfl
    rw [hreply, QueryImpl.withCaching_run_none _ hc]
    simp only [uniformSampleImpl_apply, StateT.run_bind, StateT.run_lift, StateT.run_set,
      LawfulMonad.pure_bind, simulateQ_bind, bind_assoc, Functor.map_map]
    erw [bind_map_left]
    congr 1
    funext answer
    change (do
      let w ← (simulateQ impl (liftComp (UniformPreimage.sampleUniformPreimage
        (codec.decode key.2.2) (challengeOfKeyed key answer)
        (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) _)) Source)).run _
      let entry : (q : Key) × Vector U (codec.challengeSize q.2.2) := ⟨key, w.1⟩
      pure (((challengeOfKeyed key answer, w.1), memo ++ [entry]), w.2)) = _
    dsimp [impl]
    erw [coinRoute_run]
    rw [bind_map_left]
    rfl


omit [∀ node : ChallengeNode plainRoles protocol,
  SampleableType (Move plainRoles (node.val.position protocol))] in
private theorem codecKey_support (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (key : Key) (memo : Memo codec) (a : world.State)
    (z : ((WSpec codec).Range key × Memo codec) × (world.State × KC))
    (hz : z ∈ support ((simulateQ (fsGameImpl world ∘ₛ saltedSource)
      (((nativeCodecImpl codec) (.inr (.inr key))).run memo)).run
        (a, keyedCacheOf (memoWordCache codec memo)))) :
    z.2.2 = keyedCacheOf (memoWordCache codec z.1.2) := by
  classical
  rw [codecKey_run] at hz
  cases hm : memo.dlookup key with
  | some word =>
    simp only [hm, mem_support_pure_iff] at hz
    subst z
    rfl
  | none =>
    simp only [hm, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨answer, _, word, hw, rfl⟩ := hz
    have hd := UniformPreimage.mem_support_sampleUniformPreimage _ _ _ hw
    change _ = keyedCacheOf (memoWordCache codec (memo ++ [⟨key, word⟩]))
    rw [← List.concat_eq_append, memoWordCache_append codec memo key word hm]
    have hcache := keyedCacheOf_cacheQuery (memoWordCache codec memo) key
      (show (WSpec codec).Range key from (codec.decode key.2.2 word, word))
    rw [hcache]
    change _ = (keyedCacheOf (memoWordCache codec memo)).cacheQuery
      (key.1, saltedNode key.2.1 key.2.2) (keyedOfChallenge key (codec.decode key.2.2 word))
    rw [hd]
    rfl

private theorem codecKey_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (key : Key) (memo : Memo codec) (a : world.State) :
    (fun z => (z.1.1, (z.2.1, memoWordCache codec z.1.2))) <$>
      ((simulateQ (fsGameImpl world ∘ₛ saltedSource)
        (((nativeCodecImpl codec) (.inr (.inr key))).run memo)).run
          (a, keyedCacheOf (memoWordCache codec memo))) =ᵈ
      ((cachedWordSourceImpl codec world (challengeSampler codec)) (.inr (.inr key))).run
        (a, memoWordCache codec memo) := by
  classical
  rw [codecKey_run]
  change _ =ᵈ (Prod.map id (a, ·)) <$>
    ((challengeSampler codec).withCaching key).run (memoWordCache codec memo)
  cases hm : memo.dlookup key with
  | some word =>
    have hc : memoWordCache codec memo key = some (codec.decode key.2.2 word, word) := by
      change (memo.dlookup key).map _ = _
      rw [hm]
      rfl
    rw [QueryImpl.withCaching_run_some _ hc]
    simp only [LawfulApplicative.map_pure]
    exact EvalDistEq.rfl
  | none =>
    have hc : memoWordCache codec memo key = none := by
      change (memo.dlookup key).map _ = _
      rw [hm]
      rfl
    rw [QueryImpl.withCaching_run_none _ hc]
    have hs := (challengeSampler_native_evalDistEq codec key).map
      (fun pair => (pair, (a, (memoWordCache codec memo).cacheQuery key pair)))
    simp only [Functor.map_map, Prod.map_apply, id_eq] at hs ⊢
    apply EvalDistEq.trans _ hs.symm
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    have hsample :
        (challengeOfKeyed key <$> ($ᵗ (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
          (key.1, saltedNode key.2.1 key.2.2)))) =ᵈ
        ($ᵗ (Move plainRoles (key.2.2.val.position protocol))) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective
        (f := challengeOfKeyed key) Function.bijective_id
    let finish (answer : Move plainRoles (key.2.2.val.position protocol)) :
        ProbComp ((WSpec codec).Range key × world.State × WC codec) := do
      let word ← UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
        (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)
      pure ((answer, word), a, memoWordCache codec (memo ++ [⟨key, word⟩]))
    refine EvalDistEq.trans (my := ((challengeOfKeyed key <$>
      ($ᵗ (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
        (key.1, saltedNode key.2.1 key.2.2)))) >>= finish)) ?_ ?_
    · erw [bind_map_left]
    refine hsample.bind (f := finish) fun answer => ?_
    have hword (word : Vector U (codec.challengeSize key.2.2))
        (hw : word ∈ support (UniformPreimage.sampleUniformPreimage
          (codec.decode key.2.2) answer
          (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer))) :
        memoWordCache codec (memo ++ [⟨key, word⟩]) =
          (memoWordCache codec memo).cacheQuery key (answer, word) := by
      have hd := UniformPreimage.mem_support_sampleUniformPreimage _ _ _ hw
      rw [← List.concat_eq_append, memoWordCache_append codec memo key word hm, hd]
    let sample := UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
      (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)
    change (sample >>= fun word => pure ((answer, word), (a,
        memoWordCache codec (memo ++ [⟨key, word⟩])))) =ᵈ
      ((fun word => (show (WSpec codec).Range key from (answer, word))) <$> sample >>= fun pair =>
        pure (pair, (a, (memoWordCache codec memo).cacheQuery key pair)))
    rw [bind_map_left]
    refine EvalDistEq.bind_congr_of_support sample fun word hw => ?_
    rw [hword word hw]

omit
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
private theorem codecCoin_run (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (n : ℕ) (memo : Memo codec)
    (s : world.State × KC) :
    (simulateQ (fsGameImpl world ∘ₛ saltedSource)
      (((nativeCodecImpl codec) (.inl n)).run memo)).run s =
      (fun u => ((u, memo), s)) <$> (query (spec := unifSpec) n : ProbComp _) := by
  change (simulateQ (fsGameImpl world ∘ₛ saltedSource)
    ((StateT.lift (query (spec := UnSalted) (.inl n)) :
      StateT (Memo codec) (OracleComp UnSalted) _).run memo)).run s = _
  rw [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
    simulateQ_HasQuery_query, QueryImpl.apply_compose]
  change _ <$> (simulateQ (fsGameImpl world) (query (spec := FS) (.inl n))).run s = _
  rw [simulateQ_HasQuery_query, fsGameImpl_run_coin, Functor.map_map]
  rfl

omit
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
private theorem codecAmbient_run (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (q : ι) (memo : Memo codec)
    (a : world.State) (c : KC) :
    (simulateQ (fsGameImpl world ∘ₛ saltedSource)
      (((nativeCodecImpl codec) (.inr (.inl q))).run memo)).run (a, c) =
      (fun z => ((z.1, memo), (z.2, c))) <$> (world.impl q).run a := by
  change (simulateQ (fsGameImpl world ∘ₛ saltedSource)
    ((StateT.lift (query (spec := UnSalted) (.inr (.inl q))) :
      StateT (Memo codec) (OracleComp UnSalted) _).run memo)).run (a, c) = _
  rw [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
    simulateQ_HasQuery_query, QueryImpl.apply_compose]
  change _ <$> (simulateQ (fsGameImpl world) (query (spec := FS) (.inr (.inl q)))).run (a, c) = _
  rw [simulateQ_HasQuery_query, fsGameImpl_run_ambient, Functor.map_map]
  rfl

/-- Continue the codec bridge with its existing memo. The word-source run keeps both
states, including the keyed cache reconstructed from the final memo. -/
theorem nativeCodecImpl_saltedSource_run_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (FullSpec codec) α) (memo : Memo codec) (a : world.State) :
    (fun z => (z.1.1, (z.2.1, memoWordCache codec z.1.2, z.2.2))) <$>
      (simulateQ (fsGameImpl world ∘ₛ saltedSource)
        ((simulateQ (nativeCodecImpl codec) program).run memo)).run
        (a, keyedCacheOf (memoWordCache codec memo)) =ᵈ
      (fun z => (z.1, (z.2.1, z.2.2, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec)) program).run
          (a, memoWordCache codec memo) := by
  let inv (s : Memo codec) (t : world.State × KC) :=
    t.2 = keyedCacheOf (memoWordCache codec s)
  let project (s : Memo codec) (t : world.State × KC) := (t.1, memoWordCache codec s)
  refine nested_observe_evalDistEq (fsGameImpl world ∘ₛ saltedSource) (nativeCodecImpl codec)
    (cachedWordSourceImpl codec world (challengeSampler codec)) inv project
    ?_ ?_ (fun x s t => (x, (t.1, memoWordCache codec s, t.2)))
    (fun x t => (x, (t.1, t.2, keyedCacheOf t.2)))
    (fun _ _ _ h => by unfold inv at h; simp only [h, project])
    program memo (a, keyedCacheOf (memoWordCache codec memo)) rfl
  · rintro (n | q | k) s ⟨a', c⟩ hc z hz
    all_goals change c = _ at hc
    all_goals subst c
    · rw [codecCoin_run, _root_.support_map] at hz
      obtain ⟨u, _, rfl⟩ := hz
      rfl
    · rw [codecAmbient_run, _root_.support_map] at hz
      obtain ⟨u, _, rfl⟩ := hz
      rfl
    · exact codecKey_support codec world k s a' z hz
  · rintro (n | q | k) s ⟨a', c⟩ hc
    all_goals change c = _ at hc
    all_goals subst c
    · rw [codecCoin_run, Functor.map_map]
      exact EvalDistEq.rfl
    · rw [codecAmbient_run, Functor.map_map]
      exact EvalDistEq.rfl
    · exact codecKey_evalDistEq codec world k s a'

/-- The salted FS game of `codecTransform` agrees with the cached challenge-word game, jointly
with the final ambient state and keyed FS cache. The output can include an ordered query log. -/
theorem codecTransform_saltedSource_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (FullSpec codec) α) (a : world.State) :
    (simulateQ (fsGameImpl world)
      (simulateQ saltedSource (by classical exact codecTransform codec program))).run (a, ∅) =ᵈ
      (fun z => (z.1, (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec)) program).run
          (a, ∅) := by
  have hempty : memoWordCache codec ([] : Memo codec) = ∅ := by
    ext key
    rfl
  rw [codecTransform_eq_nativeCodecImpl, ← QueryImpl.simulateQ_compose, simulateQ_map,
    StateT.run_map]
  have h := (nativeCodecImpl_saltedSource_run_evalDistEq codec world program [] a).map
    (fun z => (z.1, (z.2.1, z.2.2.2)))
  simpa only [hempty, keyedCacheOf_empty, Functor.map_map] using h

variable [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]

/-- The actual native prover program, including after-abort behavior, has the cached challenge
sampler law. This retains the ambient and canonical FS states for verifier or extractor use. -/
theorem d2sProgram_saltedSource_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) :
    (simulateQ (fsGameImpl world) (d2sProgram (δ := δ) codec program)).run (a, ∅) =ᵈ
      (fun z => (z.1, (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (D2SQuery.transformTotal codec program)).run (a, ∅) := by
  exact codecTransform_saltedSource_evalDistEq codec world _ a

/-- The same source comparison for `d2sAlgo` retains its explicit abort result. -/
theorem d2sAlgo_saltedSource_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) :
    (simulateQ (fsGameImpl world) (simulateQ (saltedSource (δ := δ)) (by
      classical
      exact (d2sAlgo (δ := δ) codec program).run))).run (a, ∅) =ᵈ
      (fun z => (z.1, (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (D2SQuery.transform codec program).run).run (a, ∅) := by
  exact codecTransform_saltedSource_evalDistEq codec world _ a

end SaltedNativeBridge

/-- A cached handler step is within the distance of the two handlers at that query. -/
theorem discreteTVDist_withCaching_run_le {ι : Type} {spec : OracleSpec.{0, 0} ι}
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
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol) :
    IsChargeBound (directDecide V codec stmt proof) (hybridCharge (ambient := ambient) bias)
      bias.total := by
  let keyedCharge : (unifSpec + (ambient + keyedChallengeSpec StmtIn
      (saltedProtocol U δ schedule.toProtocol))).Domain → ℝ≥0 :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun key => saltedNodeCharge bias key.2)
  unfold directDecide saltedDirectDecide liftDirect
  dsimp only
  rw [liftComp_fiatShamir_verify]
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
theorem discreteTVDist_wordSampler_challengeSampler_le {codec : Codec schedule.toProtocol U}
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
private theorem isChargeBound_simulatorImpl_run (codec : Codec schedule.toProtocol U)
    (m : ℝ≥0)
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
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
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
