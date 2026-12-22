/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunWrapper
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeVerifierCoupling
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierQueryBound

/-!
# Core lemmas for coupling run-packed D2SQuery with the lazy original-oracle wrapper

Provides the reusable building blocks used by both `LazyRunPackEquiv` (soundness) and
`RunExtraction` (knowledge soundness):

* `withCaching_dummy_swap` / `withCaching_dummy_list_commute_gen`: dummy cached queries commute
  past any computation over `unifSpec + (ambient + spec)` and vanish when the final cache is
  dropped.
* `laterEntries`, `blockEntries_zero_append_later`, `blockEntries_succ_append_later`,
  `laterEntries_eq_nil_of_ge`, `succ_lt_numBlocks_iff`: exact partitioning of `packNodeEntries`.
* `dsfsSoundnessCore_eq_pack`: the soundness core of `(V, codec, adv)` equals that of
  `(packVerifier codec V, packCodec protocol codec, packAdversary codec adv)`.
* `queryCachedEntriesList_of_cached` / `queryCachedEntriesList_fresh_evalDistEq`: cached entries
  replay deterministically, and fresh contiguous distinct entries sample a uniform packed vector.
* `sampleRates`, `samplePending`, `samplePending_pop`: deferred rate-block padding matching
  `D2SQuery.rateBlocks` and `popRateOnlyTailByInput`.
* `PackCacheRel` and `PendingInv`: lockstep cache and pending-tail invariants.
-/

@[expose] public section

namespace Interactive.DuplexSponge.LazyRun

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage TraceTransform D2SQuery
open scoped NNReal ENNReal

/-! ## Commutativity of dummy cached queries -/

section DummyCaching

variable {κ ι : Type} [DecidableEq κ] {spec : OracleSpec κ} {ambient : OracleSpec ι}

/-- Pre-sampling a key `k` into `sampler.withCaching` and discarding its value commutes with
any subsequent query `q`. -/
theorem withCaching_dummy_swap (sampler : QueryImpl spec ProbComp)
    (k q : κ) (c : spec.QueryCache) :
    (do
      let (_, c₁) ← (sampler.withCaching k).run c
      (sampler.withCaching q).run c₁) =ᵈ
    (do
      let (v, c₁) ← (sampler.withCaching q).run c
      let (_, c₂) ← (sampler.withCaching k).run c₁
      pure (v, c₂)) := by
  by_cases hkq : k = q
  · subst hkq
    cases hc : c k with
    | some v =>
      simp only [QueryImpl.withCaching_run_some _ hc, LawfulMonad.pure_bind]
      exact EvalDistEq.rfl
    | none =>
      simp only [QueryImpl.withCaching_run_none _ hc, map_eq_pure_bind, bind_assoc,
        LawfulMonad.pure_bind]
      refine EvalDistEq.bind_right _ fun v => ?_
      simp only [QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self c k v),
        LawfulMonad.pure_bind]
      exact EvalDistEq.rfl
  · cases hk : c k <;> cases hq : c q
    · have hq' : ∀ u, (c.cacheQuery k u) q = none := fun u => by
        rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hkq), hq]
      have hk' : ∀ v, (c.cacheQuery q v) k = none := fun v => by
        rw [QueryCache.cacheQuery_of_ne _ _ hkq, hk]
      simp only [QueryImpl.withCaching_run_none _ hk, QueryImpl.withCaching_run_none _ hq,
        map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      have hl : (sampler k >>= fun u => (sampler.withCaching q).run (c.cacheQuery k u)) =
          (sampler k >>= fun u => sampler q >>= fun v =>
            pure (v, (c.cacheQuery k u).cacheQuery q v)) :=
        bind_congr fun u => by
          simp only [QueryImpl.withCaching_run_none _ (hq' u), map_eq_pure_bind]
      have hr : (sampler q >>= fun v =>
            (sampler.withCaching k).run (c.cacheQuery q v) >>= fun z => pure (v, z.2)) =
          (sampler q >>= fun v => sampler k >>= fun u =>
            pure (v, (c.cacheQuery q v).cacheQuery k u)) :=
        bind_congr fun v => by
          simp only [QueryImpl.withCaching_run_none _ (hk' v), map_eq_pure_bind, bind_assoc,
            LawfulMonad.pure_bind]
      rw [hl, hr]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      simp only [QueryCache.cacheQuery_comm c (Ne.symm hkq)]
      exact EvalDistEq.rfl
    · rename_i v
      have hq' : ∀ u, (c.cacheQuery k u) q = some v := fun u => by
        rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hkq), hq]
      simp only [QueryImpl.withCaching_run_none _ hk, QueryImpl.withCaching_run_some _ hq,
        map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      refine EvalDistEq.bind_right _ fun u => ?_
      simp only [QueryImpl.withCaching_run_some _ (hq' u)]
      exact EvalDistEq.rfl
    · rename_i u
      have hk' : ∀ v, (c.cacheQuery q v) k = some u := fun v => by
        rw [QueryCache.cacheQuery_of_ne _ _ hkq, hk]
      simp only [QueryImpl.withCaching_run_some _ hk, QueryImpl.withCaching_run_none _ hq,
        map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      refine EvalDistEq.bind_right _ fun v => ?_
      simp only [QueryImpl.withCaching_run_some _ (hk' v), LawfulMonad.pure_bind]
      exact EvalDistEq.rfl
    · rename_i u v
      simp only [QueryImpl.withCaching_run_some _ hk, QueryImpl.withCaching_run_some _ hq,
        LawfulMonad.pure_bind]
      exact EvalDistEq.rfl

/-- Run a list of dummy caching queries, keeping only the updated cache. -/
def dummyCacheList (sampler : QueryImpl spec ProbComp) :
    List κ → spec.QueryCache → ProbComp spec.QueryCache
  | [], c => pure c
  | k :: ks, c => do
      let (_, c₁) ← (sampler.withCaching k).run c
      dummyCacheList sampler ks c₁

/-- Dummy caching of a single key commutes past any `cachedWordSourceImpl`-like run. -/
theorem withCaching_dummy_commute_gen {α : Type}
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl spec ProbComp) (k : κ)
    (program : OracleComp (unifSpec + (ambient + spec)) α)
    (a : world.State) (c : spec.QueryCache)
    (impl : QueryImpl (unifSpec + (ambient + spec))
      (StateT (world.State × spec.QueryCache) ProbComp))
    (hinl : ∀ n s, (impl (.inl n)).run s = (fun v => (v, s)) <$> query (spec := unifSpec) n)
    (hamb : ∀ q s, (impl (.inr (.inl q))).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (world.impl q).run s.1)
    (hword : ∀ q s, (impl (.inr (.inr q))).run s =
      (fun z => (z.1, (s.1, z.2))) <$> (sampler.withCaching q).run s.2) :
    (do
      let (_, c₁) ← (sampler.withCaching k).run c
      (simulateQ impl program).run (a, c₁)) =ᵈ
    (do
      let (x, (a₁, c₁)) ← (simulateQ impl program).run (a, c)
      let (_, c₂) ← (sampler.withCaching k).run c₁
      pure (x, (a₁, c₂))) := by
  induction program using OracleComp.inductionOn generalizing a c with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    rw [← map_eq_pure_bind]
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with n | q | q
    · simp only [hinl, bind_map_left, bind_assoc]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun v => ih v a c
    · simp only [hamb, bind_map_left, bind_assoc]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun z => ih z.1 z.2 c
    · simp only [hword, bind_map_left, bind_assoc]
      have hsw := (withCaching_dummy_swap sampler k q c).bind_left
        (fun z => (simulateQ impl (next z.1)).run (a, z.2))
      simp only [bind_assoc, LawfulMonad.pure_bind] at hsw
      refine hsw.trans ?_
      exact EvalDistEq.bind_right _ fun z => ih z.1 a z.2

/-- Dummy caching of a list of keys commutes past any `cachedWordSourceImpl`-like run. -/
theorem withCaching_dummy_list_commute_gen {α : Type}
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl spec ProbComp) (ks : List κ)
    (program : OracleComp (unifSpec + (ambient + spec)) α)
    (a : world.State) (c : spec.QueryCache)
    (impl : QueryImpl (unifSpec + (ambient + spec))
      (StateT (world.State × spec.QueryCache) ProbComp))
    (hinl : ∀ n s, (impl (.inl n)).run s = (fun v => (v, s)) <$> query (spec := unifSpec) n)
    (hamb : ∀ q s, (impl (.inr (.inl q))).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (world.impl q).run s.1)
    (hword : ∀ q s, (impl (.inr (.inr q))).run s =
      (fun z => (z.1, (s.1, z.2))) <$> (sampler.withCaching q).run s.2) :
    (do
      let c₁ ← dummyCacheList sampler ks c
      (simulateQ impl program).run (a, c₁)) =ᵈ
    (do
      let (x, (a₁, c₁)) ← (simulateQ impl program).run (a, c)
      let c₂ ← dummyCacheList sampler ks c₁
      pure (x, (a₁, c₂))) := by
  induction ks generalizing c with
  | nil => simp [dummyCacheList]
  | cons k ks ih =>
    simp only [dummyCacheList, bind_assoc]
    have h1 := withCaching_dummy_commute_gen world sampler k program a c impl hinl hamb hword
    have h1' := h1.bind_left (fun r : α × (world.State × spec.QueryCache) =>
      (fun c₂ => (r.1, (r.2.1, c₂))) <$> dummyCacheList sampler ks r.2.2)
    have hih : (dummyCacheList sampler ks = fun c₁ => dummyCacheList sampler ks c₁) := rfl
    refine EvalDistEq.trans (EvalDistEq.bind_right
      ((sampler.withCaching k).run c) fun z => ih z.2) ?_
    simpa only [bind_assoc, LawfulMonad.pure_bind, map_eq_pure_bind] using h1'

/-- Trailing dummy cache fills vanish whenever only the value (and world state) is kept. -/
theorem dummyCacheList_discard {β : Type} (sampler : QueryImpl spec ProbComp)
    (ks : List κ) (c : spec.QueryCache) (val : β) :
    (do let _ ← dummyCacheList sampler ks c; pure val) =ᵈ (pure val : ProbComp β) :=
  EvalDistEq.bind_const _ _

end DummyCaching

/-! ## Partitioning packed entries into blocks and deferred tails -/

section EntryPartition

variable {U : Type} [SpongeSize U] [SpongeUnit U] {protocol : ProtocolSpec}

/-- Original entries of packed node `q` starting at or after block `block + 1`. -/
def laterEntries (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) (block : Nat) :
    List (RunEntry codec) :=
  (packNodeEntries protocol codec q).filter fun e =>
    decide ((block + 1) * SpongeSize.R U ≤ e.off)

omit [SpongeSize U] [SpongeUnit U] in
/-- A contiguous list has `start ≤ total`. -/
theorem contiguous_start_le_total {codec : Codec protocol U} :
    ∀ {s t : Nat} {es : List (RunEntry codec)}, RunEntry.Contiguous s es t → s ≤ t
  | s, t, [], h => by change s = t at h; omega
  | _, _, e :: _, h => by
    have := contiguous_start_le_total h.2; have := e.pos; have := h.1; omega

omit [SpongeSize U] [SpongeUnit U] in
/-- Every entry in a contiguous list covering `[s, t)` fits inside `[s, t)`. -/
theorem contiguous_end_le_total {codec : Codec protocol U} :
    ∀ {s t : Nat} {es : List (RunEntry codec)}, RunEntry.Contiguous s es t →
      ∀ e ∈ es, e.off + codec.challengeSize e.node ≤ t
  | _, _, [], _, _, he => nomatch he
  | _, _, e :: rest, hc, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · have := contiguous_start_le_total hc.2; have := hc.1; omega
    · exact contiguous_end_le_total hc.2 x hx'

omit [SpongeSize U] [SpongeUnit U] in
private theorem contiguous_split_filter {codec : Codec protocol U} :
    ∀ {s t : Nat} {es : List (RunEntry codec)} (cut : Nat),
      RunEntry.Contiguous s es t →
      (es.filter fun e => decide (e.off < cut)) ++
        (es.filter fun e => decide (cut ≤ e.off)) = es
  | _, _, [], _, _ => rfl
  | s, t, e :: rest, cut, hc => by
    obtain ⟨hoff, hrest⟩ := hc
    by_cases hlt : s < cut
    · rw [List.filter_cons, decide_eq_true (by omega), ite_eq_left rfl,
        List.filter_cons, decide_eq_false (by omega), ite_eq_right (by decide),
        List.cons_append, contiguous_split_filter cut hrest]
    · have hnil : rest.filter (fun x => decide (x.off < cut)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx => ?_
        have := hrest.off_ge x hx
        simp only [decide_eq_true_eq, not_lt]; omega
      have hall : rest.filter (fun x => decide (cut ≤ x.off)) = rest := by
        refine List.filter_eq_self.mpr fun x hx => ?_
        have := hrest.off_ge x hx
        simp only [decide_eq_true_eq]; omega
      rw [List.filter_cons, decide_eq_false (by omega), ite_eq_right (by decide),
        List.filter_cons, decide_eq_true (by omega), ite_eq_left rfl, hnil, hall, List.nil_append]

omit [SpongeUnit U] in
/-- Block 0 followed by `laterEntries codec q 0` recovers `packNodeEntries` in exact order. -/
theorem blockEntries_zero_append_later (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    blockEntries codec q 0 ++ laterEntries codec q 0 = packNodeEntries protocol codec q := by
  have hb0 : blockEntries codec q 0 =
      (packNodeEntries protocol codec q).filter fun e => decide (e.off < SpongeSize.R U) := by
    simp [blockEntries]
  have hl0 : laterEntries codec q 0 =
      (packNodeEntries protocol codec q).filter fun e => decide (SpongeSize.R U ≤ e.off) := by
    simp [laterEntries]
  rw [hb0, hl0]
  exact contiguous_split_filter (SpongeSize.R U) (packNodeEntries_contiguous protocol codec q)

omit [SpongeUnit U] in
/-- `blockEntries codec q (b + 1)` followed by `laterEntries codec q (b + 1)` equals
`laterEntries codec q b` in exact order. -/
theorem blockEntries_succ_append_later (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) (b : Nat) :
    blockEntries codec q (b + 1) ++ laterEntries codec q (b + 1) = laterEntries codec q b := by
  have hc := packNodeEntries_contiguous protocol codec q
  let R := SpongeSize.R U
  have hgen : ∀ {s t : Nat} {es : List (RunEntry codec)},
      RunEntry.Contiguous s es t →
      (es.filter fun e => decide ((b + 1) * R ≤ e.off ∧ e.off < (b + 2) * R)) ++
        (es.filter fun e => decide ((b + 2) * R ≤ e.off)) =
      es.filter fun e => decide ((b + 1) * R ≤ e.off) := by
    intro s t es hcont
    induction es generalizing s with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨hoff, hrest⟩ := hcont
      by_cases h1 : (b + 1) * R ≤ s
      · by_cases h2 : s < (b + 2) * R
        · have hc1 : decide ((b + 1) * R ≤ e.off ∧ e.off < (b + 2) * R) = true :=
            decide_eq_true ⟨by omega, by omega⟩
          have hc2 : decide ((b + 2) * R ≤ e.off) = false := decide_eq_false (by omega)
          have hc3 : decide ((b + 1) * R ≤ e.off) = true := decide_eq_true (by omega)
          simp only [List.filter_cons, hc1, hc2, hc3, ite_true, Bool.false_eq_true, ite_false,
            List.cons_append]
          exact congrArg (e :: ·) (ih hrest)
        · have hnil : rest.filter (fun x => decide ((b + 1) * R ≤ x.off ∧
              x.off < (b + 2) * R)) = [] := by
            refine List.filter_eq_nil_iff.mpr fun x hx => ?_
            have := hrest.off_ge x hx
            simp only [decide_eq_true_eq, not_and, not_lt]; intro _; omega
          have hrestEq : rest.filter (fun x => decide ((b + 2) * R ≤ x.off)) =
              rest.filter (fun x => decide ((b + 1) * R ≤ x.off)) := by
            refine List.filter_congr fun x hx => ?_
            have := hrest.off_ge x hx
            have hleR : (b + 1) * R ≤ (b + 2) * R := Nat.mul_le_mul_right R (Nat.le_succ (b + 1))
            simp only [decide_eq_decide]; omega
          have hc1 : decide ((b + 1) * R ≤ e.off ∧ e.off < (b + 2) * R) = false :=
            decide_eq_false (by omega)
          have hc2 : decide ((b + 2) * R ≤ e.off) = true := decide_eq_true (by omega)
          have hc3 : decide ((b + 1) * R ≤ e.off) = true := decide_eq_true (by omega)
          simp only [List.filter_cons, hc1, hc2, hc3, ite_true, Bool.false_eq_true, ite_false,
            hnil, List.nil_append, hrestEq]
      · have hleR : (b + 1) * R ≤ (b + 2) * R := Nat.mul_le_mul_right R (Nat.le_succ (b + 1))
        have hc1 : decide ((b + 1) * R ≤ e.off ∧ e.off < (b + 2) * R) = false :=
          decide_eq_false (by omega)
        have hc2 : decide ((b + 2) * R ≤ e.off) = false := decide_eq_false (by omega)
        have hc3 : decide ((b + 1) * R ≤ e.off) = false := decide_eq_false (by omega)
        simp only [List.filter_cons, hc1, hc2, hc3, Bool.false_eq_true, ite_false]
        exact ih hrest
  exact hgen hc

omit [SpongeUnit U] in
/-- If `(b + 1) * R ≥ totalLen`, then `laterEntries codec q b` is empty. -/
theorem laterEntries_eq_nil_of_ge (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) (b : Nat)
    (hge : (packCodec protocol codec).challengeSize q ≤ (b + 1) * SpongeSize.R U) :
    laterEntries codec q b = [] := by
  refine List.filter_eq_nil_iff.mpr fun e he => ?_
  have hlt := contiguous_end_le_total (packNodeEntries_contiguous protocol codec q) e he
  have := e.pos
  simp only [decide_eq_true_eq, not_le]
  omega

omit [SpongeUnit U] in
/-- The boundary `(b + 1) * R < totalLen` agrees with `b + 1 < Lookahead.numBlocks totalLen`. -/
theorem succ_lt_numBlocks_iff (totalLen b : Nat) :
    b + 1 < Lookahead.numBlocks (U := U) totalLen ↔
      (b + 1) * SpongeSize.R U < totalLen := by
  have hR := SpongeSize.R_pos U
  unfold Lookahead.numBlocks
  rw [Nat.lt_div_iff_mul_lt hR]
  omega

end EntryPartition

/-! ## Original soundness core equals packed soundness core -/

section PackCore

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-- The soundness core of `(V, codec, adv)` equals the soundness core on `packSpec`. -/
theorem dsfsSoundnessCore_eq_pack
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    dsfsSoundnessCore V codec adv =
      dsfsSoundnessCore (packVerifier codec V) (packCodec protocol codec)
        (packAdversary codec adv) := by
  unfold dsfsSoundnessCore
  rw [packAdversary_nargProgram, bind_map_left]
  refine bind_congr fun ⟨stmt, proof, out⟩ => ?_
  dsimp only
  rw [duplexSpongeFiatShamir_verify_run_eq_completeFromStart,
    duplexSpongeFiatShamir_verify_run_eq_completeFromStart,
    completeFromStart_eq_pack]
  simp only [packVerifier, simulateQ_bind, simulateQ_pure, liftComp_bind, liftComp_pure,
    map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨tr, htr⟩, s⟩
  have haux : ∀ (p₁ p₂ : Path protocol) (_ : p₁ = p₂)
      (t : Generic.Transcript plainRoles (packSpec protocol codec))
      (h₁ : t.path = packPathEquiv protocol codec p₁)
      (h₂ : t.path = packPathEquiv protocol codec p₂),
      (unpackView protocol codec p₁ ⟨t, h₁⟩).1 =
        (unpackView protocol codec p₂ ⟨t, h₂⟩).1 := by
    rintro _ _ rfl _ _ _; rfl
  rw [haux _ _ (by rw [htr]; exact Equiv.symm_apply_apply _ _) tr
    (Equiv.apply_symm_apply _ tr.path).symm htr]

end PackCore

/-! ## Concatenating cached original word entries -/

section WordConcat

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem vectorAppend_bijective_local (a b : Nat) :
    Function.Bijective (fun p : Vector U a × Vector U b => p.1 ++ p.2) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    exact Prod.ext (Vector.append_inj h).1 (Vector.append_inj h).2
  · intro v
    refine ⟨((v.extract 0 a).cast (by omega), (v.extract a (a + b)).cast (by omega)), ?_⟩
    apply Vector.toArray_inj.mp; simp

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem uniform_append_evalDistEq_local (a b : Nat) :
    (do let x ← $ᵗ (Vector U a); let y ← $ᵗ (Vector U b); pure (x ++ y)) =ᵈ
      ($ᵗ (Vector U (a + b)) : ProbComp _) :=
  SampleableType.evalDistEq_uniformSample_pair_of_bijective (vectorAppend_bijective_local a b)

/-- Read and concatenate a list of cached word entries (returns `none` if any entry is missing). -/
def readCachedEntriesList (codec : Codec protocol U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ) : List (RunEntry codec) → Option (List U)
  | [] => some []
  | e :: rest => do
      let (_, w) ← cache (stmt, salt, e.node)
      let tl ← readCachedEntriesList codec cache stmt salt rest
      pure (w.toList ++ tl)

/-- Query a list of original word entries through `sampler.withCaching`, returning the
concatenated units. -/
def queryCachedEntriesList (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (stmt : StmtIn) (salt : Vector U δ) :
    List (RunEntry codec) →
      StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp (List U)
  | [] => pure []
  | e :: rest => do
      let (_, w) ← sampler.withCaching (stmt, salt, e.node)
      let tl ← queryCachedEntriesList codec sampler stmt salt rest
      pure (w.toList ++ tl)

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
theorem queryCachedEntriesList_append (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (stmt : StmtIn) (salt : Vector U δ) (xs ys : List (RunEntry codec))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (queryCachedEntriesList codec sampler stmt salt (xs ++ ys)).run c = (do
      let (u, c₁) ← (queryCachedEntriesList codec sampler stmt salt xs).run c
      let (v, c₂) ← (queryCachedEntriesList codec sampler stmt salt ys).run c₁
      pure (u ++ v, c₂)) := by
  induction xs generalizing c with
  | nil => simp [queryCachedEntriesList]
  | cons x xs ih =>
    simp only [List.cons_append, queryCachedEntriesList, StateT.run_bind, bind_assoc]
    refine bind_congr fun p => ?_
    rcases p with ⟨⟨_, w⟩, c₁⟩
    simp only [StateT.run_bind, bind_assoc, LawfulMonad.pure_bind, StateT.run_pure]
    rw [ih c₁]
    simp only [bind_assoc, LawfulMonad.pure_bind, List.append_assoc]

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- Running `queryCachedEntriesList` and discarding the units equals `dummyCacheList`. -/
theorem queryCachedEntriesList_snd_eq_dummy (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (stmt : StmtIn) (salt : Vector U δ) (entries : List (RunEntry codec))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Prod.snd <$> (queryCachedEntriesList codec sampler stmt salt entries).run c =
      dummyCacheList sampler (entries.map fun e => (stmt, salt, e.node)) c := by
  induction entries generalizing c with
  | nil => simp [queryCachedEntriesList, dummyCacheList]
  | cons e rest ih =>
    simp only [queryCachedEntriesList, List.map_cons, dummyCacheList, StateT.run_bind,
      _root_.map_bind]
    refine bind_congr fun z => ?_
    rcases z with ⟨⟨_, w⟩, c₁⟩
    have hih := ih c₁
    simp only [map_eq_pure_bind] at hih
    simpa only [StateT.run_bind, _root_.map_bind, StateT.run_pure,
      LawfulApplicative.map_pure] using hih

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- If every entry in `entries` is already cached, `queryCachedEntriesList` returns the exact
concatenation deterministically without modifying `cache`. -/
theorem queryCachedEntriesList_of_cached (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (stmt : StmtIn) (salt : Vector U δ)
    (entries : List (RunEntry codec))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {units : List U}
    (hread : readCachedEntriesList codec cache stmt salt entries = some units) :
    (queryCachedEntriesList codec sampler stmt salt entries).run cache = pure (units, cache) := by
  induction entries generalizing units with
  | nil =>
    simp only [readCachedEntriesList, Option.some.injEq] at hread
    subst units; rfl
  | cons e rest ih =>
    dsimp only [readCachedEntriesList] at hread
    cases hcw : cache (stmt, salt, e.node) with
    | none => rw [hcw] at hread; cases hread
    | some pair =>
      rcases pair with ⟨fst, w⟩
      rw [hcw] at hread
      cases htl : readCachedEntriesList codec cache stmt salt rest with
      | none => rw [htl] at hread; cases hread
      | some tl =>
        rw [htl] at hread
        dsimp only [Option.bind, Option.pure_def] at hread
        cases hread
        simp only [queryCachedEntriesList, StateT.run_bind, QueryImpl.withCaching_run_some _ hcw,
          LawfulMonad.pure_bind, ih htl, StateT.run_pure]

/-- Extract the slice of `w` corresponding to an entry `e` with `e.off + sz ≤ totalLen`. -/
def entrySlice (codec : Codec protocol U) {totalLen : Nat} (w : Vector U totalLen)
    (e : RunEntry codec) (hle : e.off + codec.challengeSize e.node ≤ totalLen) :
    Vector U (codec.challengeSize e.node) :=
  (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by omega)

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [∀ n, SampleableType (Vector U n)]
  [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem readCachedEntriesList_of_slices (codec : Codec protocol U) {totalLen : Nat}
    (stmt : StmtIn) (salt : Vector U δ) (w : Vector U totalLen)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {start : Nat} {entries : List (RunEntry codec)}
    (hc : RunEntry.Contiguous start entries totalLen)
    (hslices : ∀ e ∈ entries, ∃ hle : e.off + codec.challengeSize e.node ≤ totalLen,
      cache (stmt, salt, e.node) =
        some (codec.decode e.node (entrySlice codec w e hle), entrySlice codec w e hle)) :
    readCachedEntriesList codec cache stmt salt entries = some (w.toList.drop start) := by
  induction entries generalizing start with
  | nil =>
    change start = totalLen at hc
    subst start
    simp [readCachedEntriesList, List.drop_of_length_le (by simp : w.toList.length ≤ totalLen)]
  | cons e rest ih =>
    obtain ⟨hoff, hrest⟩ := hc
    obtain ⟨hle, hce⟩ := hslices e (List.mem_cons_self ..)
    have htl := ih hrest (fun x hx => hslices x (List.mem_cons_of_mem _ hx))
    dsimp only [readCachedEntriesList]
    rw [hce, htl]
    dsimp only [Option.bind, Option.pure_def]
    have hlen : (entrySlice codec w e hle).toList =
        (w.toList.drop start).take (codec.challengeSize e.node) := by
      apply List.ext_getElem
      · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
      · intro i h₁ h₂
        have hi : i < codec.challengeSize e.node := by simpa using h₁
        simp only [Vector.getElem_toList, List.getElem_take, List.getElem_drop, entrySlice,
          Vector.getElem_cast, Vector.getElem_extract]
        have hidx : e.off + i = start + i := by omega
        exact congrArg w.get (Fin.ext hidx)
    have hdrop : (w.toList.drop start).drop (codec.challengeSize e.node) =
        w.toList.drop (start + codec.challengeSize e.node) := by
      simp [List.drop_drop]
    have hsplit : (entrySlice codec w e hle).toList ++
        w.toList.drop (start + codec.challengeSize e.node) = w.toList.drop start := by
      rw [hlen, ← hdrop, List.take_append_drop]
    exact congrArg some hsplit

omit [SpongeSize U] [SpongeUnit U] in
/-- On pairwise-distinct uncached contiguous entries covering `[start, totalLen)`,
`queryCachedEntriesList` samples a uniform `Vector U (totalLen - start)` and caches every slice
in `cache`. -/
theorem queryCachedEntriesList_fresh_evalDistEq (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) {start totalLen : Nat}
    (entries : List (RunEntry codec))
    (hc : RunEntry.Contiguous start entries totalLen)
    (hnodup : (entries.map RunEntry.node).Nodup)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hnone : ∀ e ∈ entries, cache (stmt, salt, e.node) = none) :
    (queryCachedEntriesList codec (wordSampler codec) stmt salt entries).run cache =ᵈ
      (fun (w : Vector U (totalLen - start)) =>
        (w.toList, entries.foldl (fun c e =>
          if hle : e.off - start + codec.challengeSize e.node ≤ totalLen - start then
            let sl := (w.extract (e.off - start)
              (e.off - start + codec.challengeSize e.node)).cast (by omega)
            c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
          else c) cache)) <$> ($ᵗ (Vector U (totalLen - start))) := by
  induction entries generalizing start cache with
  | nil =>
    change start = totalLen at hc
    subst start
    have hz : totalLen - totalLen = 0 := Nat.sub_self _
    have hnil : ∀ w : Vector U 0, w.toList = [] := fun w => by simp
    simp only [queryCachedEntriesList, StateT.run_pure, List.foldl_nil]
    have hgoal : (fun w : Vector U (totalLen - totalLen) => (w.toList, cache)) =
        fun _ => (([] : List U), cache) := by
      funext w
      have hw : w.toList = [] := by
        apply List.eq_nil_of_length_eq_zero; simp
      rw [hw]
    rw [hgoal]
    exact (EvalDistEq.map_const ($ᵗ (Vector U (totalLen - totalLen))) (([] : List U), cache)).symm
  | cons e rest ih =>
    obtain ⟨hoff, hrest⟩ := hc
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotin, hnodup'⟩ := hnodup
    have hce := hnone e (List.mem_cons_self ..)
    have hsum : totalLen - start =
        codec.challengeSize e.node + (totalLen - (start + codec.challengeSize e.node)) := by
      have := contiguous_start_le_total hrest; omega
    let c1 (w₀ : Vector U (codec.challengeSize e.node)) :
        (challengeWordSpec StmtIn U δ codec).QueryCache :=
      cache.cacheQuery (stmt, salt, e.node) (codec.decode e.node w₀, w₀)
    have hnone' : ∀ w₀, ∀ x ∈ rest, c1 w₀ (stmt, salt, x.node) = none := fun w₀ x hx => by
      have hne : (stmt, salt, x.node) ≠ (stmt, salt, e.node) := fun heq =>
        hnotin (List.mem_map.mpr ⟨x, hx, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩)
      change (QueryCache.cacheQuery cache (stmt, salt, e.node)
        (codec.decode e.node w₀, w₀)) (stmt, salt, x.node) = none
      erw [QueryCache.cacheQuery_of_ne cache _ hne]
      exact hnone x (List.mem_cons_of_mem _ hx)
    have hgoal :
        (queryCachedEntriesList codec (wordSampler codec) stmt salt (e :: rest)).run cache =
      (do
        let w₀ ← $ᵗ (Vector U (codec.challengeSize e.node))
        let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt rest).run (c1 w₀)
        pure (w₀.toList ++ z.1, z.2)) := by
      rw [queryCachedEntriesList, StateT.run_bind, QueryImpl.withCaching_run_none _ hce,
        bind_map_left]
      change (($ᵗ (Vector U (codec.challengeSize e.node)) >>= fun w₀ =>
          pure (codec.decode e.node w₀, w₀)) >>= fun a =>
        (match a with
         | (_, w) => do
             let tl ← queryCachedEntriesList codec (wordSampler codec) stmt salt rest
             pure (w.toList ++ tl)).run (cache.cacheQuery (stmt, salt, e.node) a)) = _
      rw [bind_assoc]
      refine bind_congr fun w₀ => ?_
      rw [LawfulMonad.pure_bind]
      simp only [StateT.run_bind, StateT.run_pure, c1]
    have hstep1 : (do
        let w₀ ← $ᵗ (Vector U (codec.challengeSize e.node))
        let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt rest).run (c1 w₀)
        pure (w₀.toList ++ z.1, z.2)) =ᵈ
      (do
        let w₀ ← $ᵗ (Vector U (codec.challengeSize e.node))
        let w₁ ← $ᵗ (Vector U (totalLen - (start + codec.challengeSize e.node)))
        pure ((w₀ ++ w₁).toList, rest.foldl
          (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (y : RunEntry codec) =>
          if hle : y.off - (start + codec.challengeSize e.node) + codec.challengeSize y.node ≤
              totalLen - (start + codec.challengeSize e.node) then
            let sl := (w₁.extract (y.off - (start + codec.challengeSize e.node))
              (y.off - (start + codec.challengeSize e.node) +
                codec.challengeSize y.node)).cast (by omega)
            c.cacheQuery (stmt, salt, y.node) (codec.decode y.node sl, sl)
          else c) (c1 w₀))) :=
      EvalDistEq.bind_right _ fun w₀ => by
        have hih := (ih hrest hnodup' (c1 w₀) (hnone' w₀)).map (fun z => (w₀.toList ++ z.1, z.2))
        simpa only [Functor.map_map, Vector.toList_append, map_eq_pure_bind, bind_assoc,
          LawfulMonad.pure_bind] using hih
    let F (w : Vector U (totalLen - start)) :
        List U × (challengeWordSpec StmtIn U δ codec).QueryCache :=
      (w.toList, (e :: rest).foldl (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
        (y : RunEntry codec) =>
        if hle : y.off - start + codec.challengeSize y.node ≤ totalLen - start then
          let sl := (w.extract (y.off - start)
            (y.off - start + codec.challengeSize y.node)).cast (by omega)
          c.cacheQuery (stmt, salt, y.node) (codec.decode y.node sl, sl)
        else c) cache)
    have hcastBij : Function.Bijective
        (fun w : Vector U (codec.challengeSize e.node +
          (totalLen - (start + codec.challengeSize e.node))) => w.cast hsum.symm) := by
      refine ⟨fun x y h => by
        apply Vector.ext; intro i hi
        have := congrArg (fun v : Vector U (totalLen - start) => v[i]'(by omega)) h
        simpa [Vector.getElem_cast] using this,
        fun v => ⟨v.cast hsum, by simp⟩⟩
    have hsp : (do
        let x ← $ᵗ (Vector U (codec.challengeSize e.node))
        let y ← $ᵗ (Vector U (totalLen - (start + codec.challengeSize e.node)))
        pure ((x ++ y).cast hsum.symm)) =ᵈ ($ᵗ (Vector U (totalLen - start)) : ProbComp _) := by
      have h1 := (uniform_append_evalDistEq_local (codec.challengeSize e.node)
        (totalLen - (start + codec.challengeSize e.node))).map
        (fun w : Vector U (codec.challengeSize e.node +
          (totalLen - (start + codec.challengeSize e.node))) => w.cast hsum.symm)
      have h2 : (fun w : Vector U (codec.challengeSize e.node +
          (totalLen - (start + codec.challengeSize e.node))) => w.cast hsum.symm) <$>
          ($ᵗ (Vector U (codec.challengeSize e.node +
            (totalLen - (start + codec.challengeSize e.node)))) : ProbComp _) =ᵈ
          ($ᵗ (Vector U (totalLen - start)) : ProbComp _) :=
        SampleableType.map_uniformSample_evalDistEq_of_bijective hcastBij
      simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using h1.trans h2
    have hstep2 : (do
        let w₀ ← $ᵗ (Vector U (codec.challengeSize e.node))
        let w₁ ← $ᵗ (Vector U (totalLen - (start + codec.challengeSize e.node)))
        pure ((w₀ ++ w₁).toList, rest.foldl
          (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (y : RunEntry codec) =>
          if hle : y.off - (start + codec.challengeSize e.node) + codec.challengeSize y.node ≤
              totalLen - (start + codec.challengeSize e.node) then
            let sl := (w₁.extract (y.off - (start + codec.challengeSize e.node))
              (y.off - (start + codec.challengeSize e.node) +
                codec.challengeSize y.node)).cast (by omega)
            c.cacheQuery (stmt, salt, y.node) (codec.decode y.node sl, sl)
          else c) (c1 w₀))) =ᵈ
      (F <$> ($ᵗ (Vector U (totalLen - start)))) := by
      refine EvalDistEq.trans ?_ (hsp.map F)
      simp only [F, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      refine EvalDistEq.bind_right _ fun w₀ => EvalDistEq.bind_right _ fun w₁ => ?_
      simp only [Vector.toList_cast, Vector.toList_append, List.foldl_cons]
      have hle0 : e.off - start + codec.challengeSize e.node ≤ totalLen - start := by omega
      have h0 : (((w₀ ++ w₁).cast hsum.symm).extract (e.off - start)
          (e.off - start + codec.challengeSize e.node)).cast (by omega) = w₀ := by
        apply Vector.ext; intro i hi
        simp only [Vector.getElem_cast, Vector.getElem_extract, hoff, Nat.sub_self, Nat.zero_add]
        exact Vector.getElem_append_left hi
      simp only [hle0, ↓reduceDIte, h0]
      have hfold : ∀ (ys : List (RunEntry codec))
          (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
          (∀ y ∈ ys, start + codec.challengeSize e.node ≤ y.off) →
          ys.foldl (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
            (y : RunEntry codec) =>
            if hle : y.off - (start + codec.challengeSize e.node) + codec.challengeSize y.node ≤
                totalLen - (start + codec.challengeSize e.node) then
              let sl := (w₁.extract (y.off - (start + codec.challengeSize e.node))
                (y.off - (start + codec.challengeSize e.node) +
                  codec.challengeSize y.node)).cast (by omega)
              c.cacheQuery (stmt, salt, y.node) (codec.decode y.node sl, sl)
            else c) acc =
          ys.foldl (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
            (y : RunEntry codec) =>
            if hle : y.off - start + codec.challengeSize y.node ≤ totalLen - start then
              let sl := (((w₀ ++ w₁).cast hsum.symm).extract (y.off - start)
                (y.off - start + codec.challengeSize y.node)).cast (by omega)
              c.cacheQuery (stmt, salt, y.node) (codec.decode y.node sl, sl)
            else c) acc := by
        intro ys acc hge
        induction ys generalizing acc with
        | nil => rfl
        | cons y ys ihy =>
          have hyge := hge y (List.mem_cons_self ..)
          simp only [List.foldl_cons]
          have hiff : (y.off - (start + codec.challengeSize e.node) + codec.challengeSize y.node ≤
              totalLen - (start + codec.challengeSize e.node)) ↔
              (y.off - start + codec.challengeSize y.node ≤ totalLen - start) := by omega
          by_cases hly : y.off - (start + codec.challengeSize e.node) + codec.challengeSize y.node ≤
              totalLen - (start + codec.challengeSize e.node)
          · have hly' := hiff.mp hly
            simp only [hly, hly', ↓reduceDIte]
            have hsl : (w₁.extract (y.off - (start + codec.challengeSize e.node))
                (y.off - (start + codec.challengeSize e.node) + codec.challengeSize y.node)).cast
                  (by rw [Nat.min_eq_left hly, Nat.add_sub_cancel_left]) =
                (((w₀ ++ w₁).cast hsum.symm).extract (y.off - start)
                  (y.off - start + codec.challengeSize y.node)).cast
                  (by rw [Nat.min_eq_left hly', Nat.add_sub_cancel_left]) := by
              apply Vector.ext; intro i hi
              simp only [Vector.getElem_cast, Vector.getElem_extract]
              have hge_c : codec.challengeSize e.node ≤ y.off - start + i := by omega
              have hlt_c : y.off - start + i < codec.challengeSize e.node +
                  (totalLen - (start + codec.challengeSize e.node)) := by omega
              rw [Vector.getElem_append_right hlt_c hge_c]
              have hidx : y.off - (start + codec.challengeSize e.node) + i =
                  y.off - start + i - codec.challengeSize e.node := by omega
              simp only [hidx]
            rw [hsl]
            exact ihy _ (fun z hz => hge z (List.mem_cons_of_mem _ hz))
          · have hly' : ¬(y.off - start + codec.challengeSize y.node ≤ totalLen - start) :=
              fun h => hly (hiff.mpr h)
            simp only [hly, hly', ↓reduceDIte]
            exact ihy _ (fun z hz => hge z (List.mem_cons_of_mem _ hz))
      rw [hfold rest (c1 w₀) (fun y hy => hrest.off_ge y hy)]
    rw [hgoal]
    exact hstep1.trans hstep2

end WordConcat

/-! ## Rate-block splitting and pending tail sampling -/

section PendingSampling

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)]

/-- Independent uniform rate-block carving (mirroring `D2SQuery.rateBlocks`). -/
def sampleRates : Nat → List U → ProbComp (List (Vector U (SpongeSize.R U)))
  | 0, _ => pure []
  | count + 1, units => do
      let head := units.take (SpongeSize.R U)
      let pad ← $ᵗ (Vector U (SpongeSize.R U - head.length))
      have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
        have hle := List.length_take_le (SpongeSize.R U) units
        simp only [List.length_append, Vector.length_toList]
        exact Nat.add_sub_of_le hle
      let block : Vector U (SpongeSize.R U) :=
        ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
      let rest ← sampleRates count (units.drop (SpongeSize.R U))
      pure (block :: rest)

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- `D2SQuery.rateBlocks` is just `sampleRates` lifted through private coins. -/
theorem simulateQ_rateBlocks_local {σ : Type}
    (codec : Codec protocol U)
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT σ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (count : Nat) (units : List U) (state : D2SQuery.State StmtIn U) (s : σ) :
    (simulateQ source (((D2SQuery.rateBlocks (δ := δ) codec count units).run state).run)).run s =
      (fun blocks => (some (blocks, state), s)) <$> sampleRates count units := by
  have hlift : (((D2SQuery.rateBlocks (δ := δ) codec count units).run state).run) =
      (fun blocks => some (blocks, state)) <$>
        liftComp (sampleRates count units) (challengeWordSpec StmtIn U δ codec + unifSpec) := by
    induction count generalizing units with
    | zero => simp [D2SQuery.rateBlocks, sampleRates]
    | succ count ih =>
      have hsample : ∀ n, ((D2SQuery.sample (δ := δ) codec n).run state).run =
        (fun v => some (v, state)) <$>
          liftComp ($ᵗ (Vector U n)) (challengeWordSpec StmtIn U δ codec + unifSpec) := by
        intro n
        change (StateT.run (StateT.lift (OptionT.lift (liftComp ($ᵗ (Vector U n))
          (challengeWordSpec StmtIn U δ codec + unifSpec))) :
          D2SQuery.Run StmtIn U δ codec (Vector U n)) state).run = _
        simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
          Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some, map_eq_pure_bind]
      simp only [D2SQuery.rateBlocks, StateT.run_bind, OptionT.run_bind, Option.elimM, hsample,
        bind_map_left, Option.elim_some, StateT.run_pure, OptionT.run_pure, ih,
        sampleRates, liftComp_bind, liftComp_pure, _root_.map_bind, LawfulApplicative.map_pure]
  rw [hlift, simulateQ_map, StateT.run_map,
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query source
      (fun n s => by
        change (simulateQ source (query
          (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run s = _
        rw [simulateQ_HasQuery_query, hcoins]
        rfl),
    Functor.map_map]

/-- Sample the remaining rate blocks for one deferred lazy tail from `pc`. -/
def sampleOnePending (codec : Codec protocol U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (l : LazyTailEntry StmtIn U δ codec) :
    ProbComp (RateOnlyCacheEntry (U := U)) := do
  let totalLen := (packCodec protocol codec).challengeSize l.packNode
  let blocks ← match pc (l.stmt, l.salt, l.packNode) with
    | some (_, w) =>
        sampleRates (Lookahead.numBlocks (U := U) totalLen - l.block)
          (w.toList.drop (l.block * SpongeSize.R U))
    | none => pure []
  let tail := match RateOnlyTail.ofBlocks? blocks with
    | some t => t
    | none => ⟨Vector.replicate (SpongeSize.R U) 0, []⟩
  pure ⟨l.output, tail⟩

omit [DecidableEq StmtIn] [DecidableEq U] in
theorem sampleOnePending_stateIn (codec : Codec protocol U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (l : LazyTailEntry StmtIn U δ codec)
    {ph : RateOnlyCacheEntry (U := U)}
    (hph : ph ∈ support (sampleOnePending codec pc l)) :
    ph.stateIn = l.output := by
  unfold sampleOnePending at hph
  dsimp only at hph
  split at hph
  · rcases (mem_support_bind_iff _ _ _).mp hph with ⟨blocks, _, heq⟩
    exact congrArg RateOnlyCacheEntry.stateIn ((mem_support_pure_iff _ _).mp heq)
  · rcases (mem_support_bind_iff _ _ _).mp hph with ⟨blocks, _, heq⟩
    exact congrArg RateOnlyCacheEntry.stateIn ((mem_support_pure_iff _ _).mp heq)

/-- Sample independent remaining rate blocks for every pending tail in order. -/
def samplePending (codec : Codec protocol U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    List (LazyTailEntry StmtIn U δ codec) →
      ProbComp (List (RateOnlyCacheEntry (U := U)))
  | [] => pure []
  | l :: ls => do
      let head ← sampleOnePending codec pc l
      let tail ← samplePending codec pc ls
      pure (head :: tail)

omit [DecidableEq StmtIn] [DecidableEq U] in
theorem samplePending_append (codec : Codec protocol U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (xs ys : List (LazyTailEntry StmtIn U δ codec)) :
    samplePending codec pc (xs ++ ys) = (do
      let px ← samplePending codec pc xs
      let py ← samplePending codec pc ys
      pure (px ++ py)) := by
  induction xs with
  | nil => simp [samplePending]
  | cons x xs ih => simp [samplePending, ih, bind_assoc]

omit [DecidableEq StmtIn] [DecidableEq U] in
theorem samplePending_congr_cache (codec : Codec protocol U)
    {pc pc' : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    (ls : List (LazyTailEntry StmtIn U δ codec))
    (hagree : ∀ l ∈ ls, pc' (l.stmt, l.salt, l.packNode) = pc (l.stmt, l.salt, l.packNode)) :
    samplePending codec pc' ls = samplePending codec pc ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [samplePending, sampleOnePending, hagree l (List.mem_cons_self ..),
      ih (fun x hx => hagree x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq StmtIn] in
/-- Popping from `samplePending` matches `popLazyTailByInput` in distribution. -/
theorem samplePending_pop (codec : Codec protocol U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (ls : List (LazyTailEntry StmtIn U δ codec))
    (input : CanonicalSpongeState U) :
    (do
      let ps ← samplePending codec pc ls
      pure (popRateOnlyTailByInput ps input)) =ᵈ
    (match popLazyTailByInput ls input with
    | none => pure none
    | some (hit, rest) => do
        let ph ← sampleOnePending codec pc hit
        let pr ← samplePending codec pc rest
        pure (some (ph.tail, pr))) := by
  induction ls with
  | nil => simp [samplePending, popLazyTailByInput, popRateOnlyTailByInput]
  | cons l ls ih =>
    simp only [samplePending, popLazyTailByInput, bind_assoc, LawfulMonad.pure_bind]
    by_cases heq : l.output = input
    · subst heq
      simp only [ite_true]
      refine EvalDistEq.bind_congr_of_support _ fun ph hph => ?_
      have hpin := sampleOnePending_stateIn codec pc l hph
      refine EvalDistEq.bind_congr_of_support _ fun pr _ => ?_
      simp [popRateOnlyTailByInput, hpin]
    · simp only [heq, ite_false]
      cases hpop : popLazyTailByInput ls input with
      | none =>
        rw [hpop] at ih
        refine (EvalDistEq.bind_congr_of_support _ fun ph hph => ?_).trans
          (EvalDistEq.bind_const _ _)
        have hpin : ph.stateIn ≠ input := by
          rw [sampleOnePending_stateIn codec pc l hph]; exact heq
        have hstep : (do
            let pr ← samplePending codec pc ls
            pure (popRateOnlyTailByInput (ph :: pr) input)) =
            (Option.map (fun p => (p.1, ph :: p.2)) <$> (do
              let pr ← samplePending codec pc ls
              pure (popRateOnlyTailByInput pr input))) := by
          simp only [_root_.map_bind, LawfulApplicative.map_pure]
          refine bind_congr fun pr => ?_
          simp only [popRateOnlyTailByInput, hpin, ite_false]
          cases popRateOnlyTailByInput pr input <;> rfl
        rw [hstep]
        have hmap := ih.map (Option.map fun
          (p : RateOnlyTail (U := U) × List (RateOnlyCacheEntry (U := U))) => (p.1, ph :: p.2))
        simpa only [Option.map_none, LawfulApplicative.map_pure] using hmap
      | some pair =>
        rcases pair with ⟨hit, rest⟩
        rw [hpop] at ih
        have hstep1 : (do
            let ph ← sampleOnePending codec pc l
            let pr ← samplePending codec pc ls
            pure (popRateOnlyTailByInput (ph :: pr) input)) =ᵈ
          (do
            let ph ← sampleOnePending codec pc l
            let pr ← samplePending codec pc ls
            pure (Option.map (fun (p : RateOnlyTail (U := U) ×
              List (RateOnlyCacheEntry (U := U))) => (p.1, ph :: p.2))
              (popRateOnlyTailByInput pr input))) :=
          EvalDistEq.bind_congr_of_support _ fun ph hph => by
            have hpin : ph.stateIn ≠ input := by
              rw [sampleOnePending_stateIn codec pc l hph]; exact heq
            refine EvalDistEq.bind_congr_of_support _ fun pr _ => ?_
            simp only [popRateOnlyTailByInput, hpin, ite_false]
            cases popRateOnlyTailByInput pr input <;> rfl
        have hstep2 : (do
            let ph ← sampleOnePending codec pc l
            let pr ← samplePending codec pc ls
            pure (Option.map (fun (p : RateOnlyTail (U := U) ×
              List (RateOnlyCacheEntry (U := U))) => (p.1, ph :: p.2))
              (popRateOnlyTailByInput pr input))) =ᵈ
          (do
            let ph ← sampleOnePending codec pc l
            let ph' ← sampleOnePending codec pc hit
            let pr' ← samplePending codec pc rest
            pure (some (ph'.tail, ph :: pr'))) :=
          EvalDistEq.bind_right _ fun ph => by
            have hmap := ih.map (Option.map fun
              (p : RateOnlyTail (U := U) × List (RateOnlyCacheEntry (U := U))) => (p.1, ph :: p.2))
            simpa only [_root_.map_bind, LawfulApplicative.map_pure, Option.map_some] using hmap
        exact (hstep1.trans hstep2).trans (by
          simp only [Option.map_some, samplePending, bind_assoc, LawfulMonad.pure_bind]
          exact EvalDistEq.bind_bind_swap _ _ _)

end PendingSampling

/-! ## Cache coupling and pending invariant -/

section CacheRel

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Cache coupling between `packCodec` and the original codec word cache. -/
def PackCacheRel (codec : Codec protocol U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) : Prop :=
  ∀ (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec)),
    (pc (stmt, salt, q) = none ∧
      ∀ e ∈ packNodeEntries protocol codec q, oc (stmt, salt, e.node) = none) ∨
    (∃ w : Vector U ((packCodec protocol codec).challengeSize q),
      pc (stmt, salt, q) = some ((packCodec protocol codec).decode q w, w) ∧
      ∀ e ∈ packNodeEntries protocol codec q,
        ∃ hle : e.off + codec.challengeSize e.node ≤ (packCodec protocol codec).challengeSize q,
          let sl := entrySlice codec w e hle
          oc (stmt, salt, e.node) = some (codec.decode e.node sl, sl))

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem PackCacheRel.empty (codec : Codec protocol U) :
    PackCacheRel (StmtIn := StmtIn) (δ := δ) codec ∅ ∅ :=
  fun _ _ _ => Or.inl ⟨rfl, fun _ _ => rfl⟩

omit [SpongeSize U] [SpongeUnit U] in
theorem fold_cacheQuery_ne (codec : Codec protocol U) {totalLen : Nat}
    (stmt : StmtIn) (salt : Vector U δ) (w : Vector U totalLen)
    (es : List (RunEntry codec)) (acc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (hne : ∀ e ∈ es, key ≠ (stmt, salt, e.node)) :
    es.foldl (fun c e =>
      if hle : e.off - 0 + codec.challengeSize e.node ≤ totalLen - 0 then
        let sl := (w.extract (e.off - 0) (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
        c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
      else c) acc key = acc key := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
    split
    · exact QueryCache.cacheQuery_of_ne _ _ (hne e (List.mem_cons_self ..))
    · rfl

omit [SpongeUnit U] in
theorem PackCacheRel.insert (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrel : PackCacheRel codec pc oc)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q)) :
    let pc' := pc.cacheQuery (stmt, salt, q) ((packCodec protocol codec).decode q w, w)
    let oc' := (packNodeEntries protocol codec q).foldl (fun c e =>
      if hle : e.off - 0 + codec.challengeSize e.node ≤
          (packCodec protocol codec).challengeSize q - 0 then
        let sl := (w.extract (e.off - 0) (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
        c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
      else c) oc
    PackCacheRel codec pc' oc' := by
  intro pc' oc' stmt' salt' q'
  have hfold_mem : ∀ (es : List (RunEntry codec))
      (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
      (es.map RunEntry.node).Nodup →
      ∀ e ∈ es, (hle : e.off + codec.challengeSize e.node ≤
          (packCodec protocol codec).challengeSize q) →
      es.foldl (fun c x =>
        if hle' : x.off - 0 + codec.challengeSize x.node ≤
            (packCodec protocol codec).challengeSize q - 0 then
          let sl := (w.extract (x.off - 0) (x.off - 0 + codec.challengeSize x.node)).cast (by omega)
          c.cacheQuery (stmt, salt, x.node) (codec.decode x.node sl, sl)
        else c) acc (stmt, salt, e.node) =
      some (codec.decode e.node (entrySlice codec w e hle), entrySlice codec w e hle) := by
    intro es acc hnd e he hle
    induction es generalizing acc with
    | nil => nomatch he
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp he with rfl | he'
      · rw [fold_cacheQuery_ne codec stmt salt w xs _ _ (fun y hy heq =>
          hnd.1 (List.mem_map.mpr ⟨y, hy, (Prod.mk.inj (Prod.mk.inj heq).2).2.symm⟩))]
        have hle' : e.off - 0 + codec.challengeSize e.node ≤
            (packCodec protocol codec).challengeSize q - 0 := by omega
        simp only [hle', ↓reduceDIte]
        erw [QueryCache.cacheQuery_self]
        rfl
      · exact ih _ hnd.2 he'
  by_cases hsame : (stmt', salt', q') = (stmt, salt, q)
  · cases hsame
    refine Or.inr ⟨w, QueryCache.cacheQuery_self _ _ _, fun e he => ?_⟩
    have hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec q) e he
    exact ⟨hle, hfold_mem _ _ (packNodeEntries_nodup protocol codec q) e he hle⟩
  · have hpc' : pc' (stmt', salt', q') = pc (stmt', salt', q') :=
      QueryCache.cacheQuery_of_ne _ _ hsame
    have hdisj : ∀ e ∈ packNodeEntries protocol codec q',
        ∀ x ∈ packNodeEntries protocol codec q, (stmt', salt', e.node) ≠ (stmt, salt, x.node) := by
      intro e he x hx heq
      obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, hn⟩ := Prod.mk.inj h2
      have hqeq : q' = q := packNodeEntries_disjoint he hx hn
      exact hsame (by subst hqeq; rfl)
    rcases hrel stmt' salt' q' with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
    · refine Or.inl ⟨hpc'.trans h1, fun e he => ?_⟩
      rw [fold_cacheQuery_ne codec stmt salt w _ _ _ (hdisj e he)]
      exact h2 e he
    · refine Or.inr ⟨w', hpc'.trans h1, fun e he => ?_⟩
      obtain ⟨hle, hoc⟩ := h2 e he
      refine ⟨hle, ?_⟩
      rw [fold_cacheQuery_ne codec stmt salt w _ _ _ (hdisj e he)]
      exact hoc

/-- Pending tail invariant linking deferred `LazyTailEntry`s to `pc` and `oc`. -/
def PendingInv (codec : Codec protocol U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (ls : List (LazyTailEntry StmtIn U δ codec)) : Prop :=
  ∀ l ∈ ls,
    1 ≤ l.block ∧
    l.block * SpongeSize.R U < (packCodec protocol codec).challengeSize l.packNode ∧
    ∃ w : Vector U ((packCodec protocol codec).challengeSize l.packNode),
      pc (l.stmt, l.salt, l.packNode) = some ((packCodec protocol codec).decode l.packNode w, w) ∧
      ∃ tailUnits : List U,
        readCachedEntriesList codec oc l.stmt l.salt (laterEntries codec l.packNode (l.block - 1)) =
          some tailUnits ∧
        l.carry ++ tailUnits = w.toList.drop (l.block * SpongeSize.R U)

/-- Inserting a fresh packed node `q` preserves `PendingInv`. -/
theorem PendingInv.insert_fresh (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {ls : List (LazyTailEntry StmtIn U δ codec)}
    (hinv : PendingInv codec pc oc ls)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q))
    (hpcNone : pc (stmt, salt, q) = none) :
    let pc' := pc.cacheQuery (stmt, salt, q) ((packCodec protocol codec).decode q w, w)
    let oc' := (packNodeEntries protocol codec q).foldl (fun c e =>
      if hle : e.off - 0 + codec.challengeSize e.node ≤
          (packCodec protocol codec).challengeSize q - 0 then
        let sl := (w.extract (e.off - 0) (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
        c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
      else c) oc
    PendingInv codec pc' oc' ls := by
  classical
  intro pc' oc' l hl
  obtain ⟨hb1, hlt, wl, hpcL, tailUnits, hread, happ⟩ := hinv l hl
  have hne : (l.stmt, l.salt, l.packNode) ≠ (stmt, salt, q) := fun heq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    rcases l with ⟨output, ls', lsa, lq, lb, lc⟩
    dsimp only at h1 h3 h4 hpcL
    subst h1; subst h3; subst h4
    rw [hpcNone] at hpcL; cases hpcL
  have hpc' : pc' (l.stmt, l.salt, l.packNode) =
      some ((packCodec protocol codec).decode _ wl, wl) :=
    (QueryCache.cacheQuery_of_ne _ _ hne).trans hpcL
  have hreadEq : ∀ (es : List (RunEntry codec)) {u},
      (∀ e ∈ es, ∀ x ∈ packNodeEntries protocol codec q,
        (l.stmt, l.salt, e.node) ≠ (stmt, salt, x.node)) →
      readCachedEntriesList codec oc l.stmt l.salt es = some u →
      readCachedEntriesList codec oc' l.stmt l.salt es = some u := by
    intro es u hdisj hr
    induction es generalizing u with
    | nil => exact hr
    | cons e es ih =>
      dsimp only [readCachedEntriesList] at hr ⊢
      cases hce : oc (l.stmt, l.salt, e.node) with
      | none => rw [hce] at hr; cases hr
      | some val =>
        rw [hce] at hr
        cases htl : readCachedEntriesList codec oc l.stmt l.salt es with
        | none => rw [htl] at hr; cases hr
        | some tl =>
          have hsame := fold_cacheQuery_ne codec stmt salt w (packNodeEntries protocol codec q) oc
            (l.stmt, l.salt, e.node) (hdisj e (List.mem_cons_self ..))
          rw [hsame, hce, ih (fun z hz => hdisj z (List.mem_cons_of_mem _ hz)) htl]
          rw [htl] at hr
          exact hr
  have hdisj : ∀ e ∈ laterEntries codec l.packNode (l.block - 1),
      ∀ x ∈ packNodeEntries protocol codec q,
        (l.stmt, l.salt, e.node) ≠ (stmt, salt, x.node) := by
    intro e he x hx heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have hm : e ∈ packNodeEntries protocol codec l.packNode := (List.mem_filter.mp he).1
    have hqeq : l.packNode = q := packNodeEntries_disjoint hm hx h4
    exact hne (by rw [h1, h3, hqeq])
  exact ⟨hb1, hlt, wl, hpc', tailUnits, hreadEq _ hdisj hread, happ⟩

end CacheRel

end Interactive.DuplexSponge.LazyRun
