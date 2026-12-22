/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunPackSoundness
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeVerifierLog

/-!
# Verifier view equivalence between packed and original word caches

Proves `wordViewProgram_pack_evalDistEq_og`: under `PackCacheRel codec pc oc` and
`CacheDecodes codec oc`, running `wordViewProgram` on `packCodec protocol codec` at
`⟨salt, packPathEquiv protocol codec path⟩` and mapping the resulting transcript through
`unpackView` has the same output distribution as running `wordViewProgram` on the original
`codec` at `⟨salt, path⟩`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.LazyRun

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage TraceTransform D2SQuery

section ViewEquiv

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Query a list of original challenge nodes through `(wordSampler codec).withCaching`,
returning only the updated word cache. -/
def queryNodeList (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) :
    List (ChallengeNode plainRoles protocol) →
      (challengeWordSpec StmtIn U δ codec).QueryCache →
      ProbComp (challengeWordSpec StmtIn U δ codec).QueryCache
  | [], cache => pure cache
  | q :: rest, cache => do
      let (_, cache₁) ← ((wordSampler codec).withCaching (stmt, salt, q)).run cache
      queryNodeList codec stmt salt rest cache₁

omit [SpongeSize U] [SpongeUnit U] in
private theorem withCaching_mem_support (codec : Codec protocol U)
    (k : (challengeWordSpec StmtIn U δ codec).Domain)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {r : (challengeWordSpec StmtIn U δ codec).Range k ×
      (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hr : r ∈ support (((wordSampler codec).withCaching k).run c)) :
    (∃ val, c k = some val ∧ r = (val, c)) ∨
    (c k = none ∧ ∃ w : Vector U (codec.challengeSize k.2.2),
      r = ((codec.decode k.2.2 w, w), c.cacheQuery k (codec.decode k.2.2 w, w))) := by
  cases hc : c k with
  | some val =>
    rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hr
    exact Or.inl ⟨val, rfl, hr⟩
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc, _root_.support_map] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    simp only [wordSampler, QueryImpl.mk_apply, mem_support_bind_iff] at hu
    obtain ⟨w, _, hw⟩ := hu
    have hw' : u = (codec.decode k.2.2 w, w) := by
      have hset : support (pure (codec.decode k.2.2 w, w) :
          ProbComp ((challengeWordSpec StmtIn U δ codec).Range k)) =
          {(codec.decode k.2.2 w, w)} := support_pure _
      rw [hset] at hw
      exact Set.mem_singleton_iff.mp hw
    exact Or.inr ⟨rfl, w, by subst hw'; rfl⟩

omit [SpongeSize U] [SpongeUnit U] in
private theorem withCaching_self_eq_some (codec : Codec protocol U)
    (k : (challengeWordSpec StmtIn U δ codec).Domain)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {r : (challengeWordSpec StmtIn U δ codec).Range k ×
      (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hr : r ∈ support (((wordSampler codec).withCaching k).run c)) :
    r.2 k = some r.1 := by
  rcases withCaching_mem_support codec k c hr with ⟨val, hc, rfl⟩ | ⟨_, w, rfl⟩
  · exact hc
  · exact QueryCache.cacheQuery_self _ _ _

omit [SpongeSize U] [SpongeUnit U] in
private theorem queryNodeList_append (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (xs ys : List (ChallengeNode plainRoles protocol))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    queryNodeList codec stmt salt (xs ++ ys) c =
      (queryNodeList codec stmt salt xs c >>= queryNodeList codec stmt salt ys) := by
  induction xs generalizing c with
  | nil => simp [queryNodeList]
  | cons x xs ih => simp [queryNodeList, ih, bind_assoc]

omit [SpongeSize U] [SpongeUnit U] in
private theorem queryNodeList_eq_dummy (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (ns : List (ChallengeNode plainRoles protocol))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    queryNodeList codec stmt salt ns c =
      dummyCacheList (wordSampler codec) (ns.map fun q => (stmt, salt, q)) c := by
  induction ns generalizing c with
  | nil => rfl
  | cons q rest ih => simp [queryNodeList, dummyCacheList, ih]

omit [SpongeSize U] [SpongeUnit U] in
private theorem queryNodeList_entries_eq (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (es : List (RunEntry codec))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    queryNodeList codec stmt salt (es.map RunEntry.node) c =
      Prod.snd <$> (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c := by
  rw [queryCachedEntriesList_snd_eq_dummy, queryNodeList_eq_dummy, List.map_map]
  rfl

omit [SpongeSize U] [SpongeUnit U] in
private theorem queryNodeList_preserves_some (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (ns : List (ChallengeNode plainRoles protocol))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (k : (challengeWordSpec StmtIn U δ codec).Domain)
    (v : (challengeWordSpec StmtIn U δ codec).Range k)
    (hsome : c k = some v)
    {c' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hc' : c' ∈ support (queryNodeList codec stmt salt ns c)) :
    c' k = some v := by
  induction ns generalizing c with
  | nil =>
    simp only [queryNodeList, support_pure, Set.mem_singleton_iff] at hc'
    rw [hc']; exact hsome
  | cons q rest ih =>
    simp only [queryNodeList, mem_support_bind_iff] at hc'
    obtain ⟨r, hr, hrest⟩ := hc'
    have hstep : r.2 k = some v := by
      rcases withCaching_mem_support codec (stmt, salt, q) c hr with ⟨_, _, rfl⟩ | ⟨hc, _, rfl⟩
      · exact hsome
      · by_cases hk : k = (stmt, salt, q)
        · subst hk; rw [hc] at hsome; cases hsome
        · exact (QueryCache.cacheQuery_of_ne _ _ hk).trans hsome
    exact ih r.2 hstep hrest

omit [SpongeSize U] [SpongeUnit U] in
private theorem queryNodeList_preserves_decodes (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (ns : List (ChallengeNode plainRoles protocol))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hdec : CacheDecodes codec c)
    {c' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hc' : c' ∈ support (queryNodeList codec stmt salt ns c)) :
    CacheDecodes codec c' := by
  induction ns generalizing c with
  | nil =>
    simp only [queryNodeList, support_pure, Set.mem_singleton_iff] at hc'
    exact hc' ▸ hdec
  | cons q rest ih =>
    simp only [queryNodeList, mem_support_bind_iff] at hc'
    obtain ⟨r, hr, hrest⟩ := hc'
    have hstep : CacheDecodes codec r.2 := by
      rcases withCaching_mem_support codec (stmt, salt, q) c hr with ⟨_, _, rfl⟩ | ⟨_, w, rfl⟩
      · exact hdec
      · intro k v hk
        dsimp only at hk
        by_cases heqK : k = (stmt, salt, q)
        · subst heqK; erw [QueryCache.cacheQuery_self] at hk
          cases Option.some.inj hk; rfl
        · erw [QueryCache.cacheQuery_of_ne _ _ heqK] at hk
          exact hdec k v hk
    exact ih r.2 hstep hrest

omit [SpongeSize U] [SpongeUnit U] in
private theorem queryNodeList_of_disjoint (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (ns : List (ChallengeNode plainRoles protocol))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (q : ChallengeNode plainRoles protocol)
    (hnotin : q ∉ ns)
    {c' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hc' : c' ∈ support (queryNodeList codec stmt salt ns c)) :
    c' (stmt, salt, q) = c (stmt, salt, q) := by
  induction ns generalizing c with
  | nil =>
    simp only [queryNodeList, support_pure, Set.mem_singleton_iff] at hc'
    rw [hc']
  | cons head rest ih =>
    simp only [queryNodeList, mem_support_bind_iff] at hc'
    obtain ⟨r, hr, hrest⟩ := hc'
    have hne : (stmt, salt, q) ≠ (stmt, salt, head) := fun h =>
      hnotin (by
        have := (Prod.mk.inj (Prod.mk.inj h).2).2
        subst this; exact List.mem_cons_self ..)
    have hstep : r.2 (stmt, salt, q) = c (stmt, salt, q) := by
      rcases withCaching_mem_support codec (stmt, salt, head) c hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · rfl
      · exact QueryCache.cacheQuery_of_ne _ _ hne
    rw [ih r.2 (fun h => hnotin (List.mem_cons_of_mem _ h)) hrest, hstep]

omit [SpongeSize U] [SpongeUnit U] in
private theorem queryNodeList_zero_self (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (ns : List (ChallengeNode plainRoles protocol))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hdec : CacheDecodes codec c)
    {c' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hc' : c' ∈ support (queryNodeList codec stmt salt ns c))
    {q : ChallengeNode plainRoles protocol} (hq : q ∈ ns)
    (hsz : codec.challengeSize q = 0) :
    (c' (stmt, salt, q)).map Prod.fst = some (codec.decode q (#v[].cast hsz.symm)) := by
  induction ns generalizing c with
  | nil => nomatch hq
  | cons head rest ih =>
    simp only [queryNodeList, mem_support_bind_iff] at hc'
    obtain ⟨r, hr, hrest⟩ := hc'
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hvecEq : ∀ w : Vector U (codec.challengeSize q), w = #v[].cast hsz.symm := fun w => by
        apply Vector.ext; intro i hi; omega
      rcases withCaching_mem_support codec (stmt, salt, q) c hr with ⟨val, hc, rfl⟩ | ⟨_, w, rfl⟩
      · have hfst : val.1 = codec.decode q val.2 := (hdec (stmt, salt, q) val hc).symm
        rw [queryNodeList_preserves_some codec stmt salt rest c (stmt, salt, q) val hc hrest]
        dsimp only [Option.map]
        exact congrArg some (hfst.trans (congrArg (codec.decode q) (hvecEq val.2)))
      · rw [queryNodeList_preserves_some codec stmt salt rest _ (stmt, salt, q)
          (codec.decode q w, w) (QueryCache.cacheQuery_self _ _ _) hrest]
        dsimp only [Option.map]
        exact congrArg some (congrArg (codec.decode q) (hvecEq w))
    · exact ih r.2 (cacheDecodes_withCaching (wordSampler_decodes codec) hdec hr).1 hrest hq'

omit [SpongeSize U] [SpongeUnit U] in
/-- Commute all zero-length challenge nodes to the end of `queryNodeList`. -/
private theorem queryNodeList_evalDistEq_partition_pos (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ)
    (ns : List (ChallengeNode plainRoles protocol))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    queryNodeList codec stmt salt ns c =ᵈ
      queryNodeList codec stmt salt
        (ns.filter (fun q => decide (0 < codec.challengeSize q)) ++
         ns.filter (fun q => decide (codec.challengeSize q = 0))) c := by
  rw [queryNodeList_eq_dummy, queryNodeList_eq_dummy]
  have hsplit : ∀ (xs ys : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
      (cache : (challengeWordSpec StmtIn U δ codec).QueryCache),
      dummyCacheList (wordSampler codec) (xs ++ ys) cache =
        (dummyCacheList (wordSampler codec) xs cache >>=
          dummyCacheList (wordSampler codec) ys) := by
    intro xs ys
    induction xs with
    | nil => intro cache; simp [dummyCacheList]
    | cons x xs ihx => intro cache; simp [dummyCacheList, ihx, bind_assoc]
  induction ns generalizing c with
  | nil => exact EvalDistEq.rfl
  | cons q rest ih =>
    by_cases hpos : 0 < codec.challengeSize q
    · have ht : decide (0 < codec.challengeSize q) = true := decide_eq_true hpos
      have hf : decide (codec.challengeSize q = 0) = false := decide_eq_false (by omega)
      simp only [List.filter_cons, ht, hf, ite_true, Bool.false_eq_true, ite_false,
        List.cons_append, List.map_cons, dummyCacheList]
      exact EvalDistEq.bind_right _ fun r => ih r.2
    · have hz : codec.challengeSize q = 0 := by omega
      have hf : decide (0 < codec.challengeSize q) = false := decide_eq_false hpos
      have hz' : decide (codec.challengeSize q = 0) = true := decide_eq_true hz
      simp only [List.filter_cons, hf, hz', ite_true, Bool.false_eq_true, ite_false,
        List.map_cons, dummyCacheList]
      have hcomm : ∀ (ks : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
          (cache : (challengeWordSpec StmtIn U δ codec).QueryCache),
          (((wordSampler codec).withCaching (stmt, salt, q)).run cache >>= fun r =>
            dummyCacheList (wordSampler codec) ks r.2) =ᵈ
          (dummyCacheList (wordSampler codec) ks cache >>= fun c₁ =>
            ((wordSampler codec).withCaching (stmt, salt, q)).run c₁ >>= fun r =>
              pure r.2) := by
        intro ks
        induction ks with
        | nil =>
          intro cache
          simp only [dummyCacheList, LawfulMonad.pure_bind]
          exact EvalDistEq.rfl
        | cons k ks ihk =>
          intro cache
          simp only [dummyCacheList, bind_assoc]
          have hsw := (withCaching_dummy_swap (wordSampler codec) (stmt, salt, q) k cache
            ).bind_left fun z => dummyCacheList (wordSampler codec) ks z.2
          simp only [bind_assoc, LawfulMonad.pure_bind] at hsw
          exact hsw.trans (EvalDistEq.bind_right _ fun z => ihk z.2)
      refine (EvalDistEq.bind_right _ fun r :
          (challengeWordSpec StmtIn U δ codec).Range (stmt, salt, q) ×
          (challengeWordSpec StmtIn U δ codec).QueryCache => ih r.2).trans ?_
      conv_lhs => arg 2; ext r; rw [List.map_append, hsplit]
      conv_rhs => rw [List.map_append, hsplit, List.map_cons]
      have hmid := (hcomm ((rest.filter fun x => decide (0 < codec.challengeSize x)).map
          fun x => (stmt, salt, x)) c).bind_left
        (dummyCacheList (wordSampler codec)
          ((rest.filter fun x => decide (codec.challengeSize x = 0)).map
            fun x => (stmt, salt, x)))
      simp only [bind_assoc, LawfulMonad.pure_bind] at hmid
      exact hmid

omit [SpongeSize U] [SpongeUnit U] in
private theorem pathNodes_nodup : ∀ (p : ProtocolSpec) (pth : Path p),
    (pathNodes p pth).Nodup
  | .pure _, _ => List.nodup_nil
  | .liftBind (.message _) rest, ⟨m, pth⟩ =>
    (pathNodes_nodup (rest m) pth).map
      (ChallengeNode.child (roles := plainRoles) (next := rest) m).injective
  | .liftBind (.challenge _) rest, ⟨⟨⟩, pth⟩ => by
    refine List.nodup_cons.mpr ⟨fun h => ?_,
      (pathNodes_nodup (rest ()) pth).map
        (ChallengeNode.child (roles := plainRoles) (next := rest) ()).injective⟩
    obtain ⟨n, _, heq⟩ := List.mem_map.mp h
    have := congrArg Subtype.val heq
    simp [ChallengeNode.child] at this

omit [SpongeSize U] [SpongeUnit U] in
private theorem run_completeWith_word_eq_aux (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) :
    ∀ (p : ProtocolSpec) (pth : Path p)
      (lift : ChallengeNode plainRoles p → ChallengeNode plainRoles protocol)
      (hspec : ∀ q, Move plainRoles (Node.position protocol (lift q).val) =
        Move plainRoles (Node.position p q.val))
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache),
      (fun r => (some r.1, r.2)) <$>
        (simulateQ (wordSampler codec).withCaching
          (completeWith p pth (fun q =>
            (fun v => cast (hspec q) v.1) <$>
              query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, lift q)))).run c =ᵈ
      (fun c' => (completeWith p pth (fun q =>
        (c' (stmt, salt, lift q)).map fun v => cast (hspec q) v.1), c')) <$>
        queryNodeList codec stmt salt ((pathNodes p pth).map lift) c
  | .pure _, ⟨⟩, _, _, c => by
    simp only [completeWith, pathNodes, List.map_nil, queryNodeList, simulateQ_pure,
      StateT.run_pure, LawfulApplicative.map_pure]
    exact EvalDistEq.rfl
  | .liftBind (.message X) rest, ⟨m, pth⟩, lift, hspec, c => by
    have ih := run_completeWith_word_eq_aux codec stmt salt (rest m) pth
      (fun q => lift (ChallengeNode.child (a := .message X) (roles := plainRoles)
        (next := rest) m q))
      (fun q => hspec _) c
    have hmap : (pathNodes (.liftBind (.message X) rest) ⟨m, pth⟩).map lift =
        (pathNodes (rest m) pth).map
          (fun q => lift (ChallengeNode.child (a := .message X) (roles := plainRoles)
            (next := rest) m q)) := by
      simp only [pathNodes, List.map_map]; rfl
    rw [hmap]
    simp only [completeWith, simulateQ_map, StateT.run_map, Functor.map_map]
    have hih := ih.map (Prod.map (Option.map (TranscriptAt.prepend (a := .message X) m)) id)
    simp only [Functor.map_map, Option.map_some, Prod.map_apply, id_eq] at hih
    exact hih
  | .liftBind (.challenge C) rest, ⟨⟨⟩, pth⟩, lift, hspec, c => by
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let nextLift := fun q =>
      lift (ChallengeNode.child (a := .challenge C) (roles := plainRoles) (next := rest) () q)
    let prepChal : ∀ (v : C), TranscriptAt plainRoles (rest ()) pth →
        TranscriptAt plainRoles (.liftBind (.challenge C) rest) ⟨(), pth⟩ :=
      fun v t => ⟨⟨v, t.1⟩, congrArg (Sigma.mk ()) t.2⟩
    have hmap : (pathNodes (.liftBind (.challenge C) rest) ⟨⟨⟩, pth⟩).map lift =
        lift root :: (pathNodes (rest ()) pth).map nextLift := by
      simp only [pathNodes, List.map_cons, List.map_map]; rfl
    rw [hmap, queryNodeList]
    have hcomp : completeWith (.liftBind (.challenge C) rest) ⟨⟨⟩, pth⟩
        (fun q => (fun v => cast (hspec q) v.1) <$>
          (query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, lift q) :
            OracleComp (challengeWordSpec StmtIn U δ codec) _)) =
        (((fun v => cast (hspec root) v.1) <$>
          (query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, lift root) :
            OracleComp (challengeWordSpec StmtIn U δ codec) _)) >>= fun value =>
          prepChal value <$>
            completeWith (rest ()) pth (fun q =>
              (fun v => cast (hspec _) v.1) <$>
                (query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, nextLift q) :
                  OracleComp (challengeWordSpec StmtIn U δ codec) _))) := rfl
    rw [hcomp]
    simp only [simulateQ_bind, simulateQ_map, simulateQ_HasQuery_query, StateT.run_bind,
      StateT.run_map, _root_.map_bind, bind_map_left, Functor.map_map]
    refine EvalDistEq.bind_congr_of_support
      (((wordSampler codec).withCaching (stmt, salt, lift root)).run c) fun r hr => ?_
    have hself := withCaching_self_eq_some codec (stmt, salt, lift root) c hr
    have ih := (run_completeWith_word_eq_aux codec stmt salt (rest ()) pth nextLift
      (fun q => hspec _) r.2).map
      (Prod.map (Option.map (prepChal (cast (hspec root) r.1.1))) id)
    simp only [Functor.map_map, Option.map_some, Prod.map_apply, id_eq] at ih
    refine ih.trans ?_
    rw [map_eq_pure_bind, map_eq_pure_bind]
    refine EvalDistEq.bind_congr_of_support _ fun c' hc' => ?_
    have hkept := queryNodeList_preserves_some codec stmt salt
      ((pathNodes (rest ()) pth).map nextLift) r.2 (stmt, salt, lift root) r.1 hself hc'
    dsimp only [completeWith, rootDraw, childDraw]
    rw [show c'.toFn (stmt, salt, lift ⟨.inl (), rfl⟩) = some r.1 from hkept]
    exact EvalDistEq.rfl

omit [SpongeSize U] [SpongeUnit U] in
private theorem run_completeWith_word_eq (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun r => (some r.1, r.2)) <$>
      (simulateQ (wordSampler codec).withCaching
        (completeWith protocol path (fun q =>
          Prod.fst <$> query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, q)))).run
        c =ᵈ
    (fun c' => (completeWith protocol path (fun q => (c' (stmt, salt, q)).map Prod.fst), c')) <$>
      queryNodeList codec stmt salt (pathNodes protocol path) c := by
  have h := run_completeWith_word_eq_aux codec stmt salt protocol path id (fun _ => rfl) c
  rw [List.map_id] at h
  exact h

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem wordViewProgram_eq_completeWith (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol) :
    wordViewProgram codec stmt ⟨salt, path⟩ =
      completeWith protocol path (fun q =>
        Prod.fst <$> query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, q)) := by
  unfold wordViewProgram saltedPath unsaltedView complete saltedProtocol
  simp only [ProtocolSpec.message]
  have hgen : ∀ (p : ProtocolSpec) (pth : Path p)
      (lift : ChallengeNode plainRoles p → ChallengeNode plainRoles protocol)
      (hspec : ∀ q, Move plainRoles (Node.position protocol (lift q).val) =
        Move plainRoles (Node.position p q.val)),
      simulateQ (saltedKeyRoute codec)
        (completeWith p pth (fun q =>
          (fun v => cast (hspec q) v) <$>
            query (spec := keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
              (stmt, saltedNode salt (lift q)))) =
      completeWith p pth (fun q =>
        (fun v => cast (hspec q) v.1) <$>
          (query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, lift q) :
            OracleComp (challengeWordSpec StmtIn U δ codec) _)) := by
    intro p
    induction p using FreeM.rec with
    | pure _ => intro _ _ _; rfl
    | liftBind a rest ih =>
      intro ⟨b, pth⟩ lift hspec
      cases a with
      | message X =>
        dsimp only [completeWith]
        rw [simulateQ_map]
        exact congrArg (TranscriptAt.prepend (a := .message X) b <$> ·)
          (ih b pth _ fun q => hspec _)
      | challenge C =>
        cases b
        have hstep : completeWith (.liftBind (.challenge C) rest) ⟨⟨⟩, pth⟩
            (fun q => (fun v => cast (hspec q) v) <$>
              (query (spec := keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
                (stmt, saltedNode salt (lift q)) :
                OracleComp (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) _)) =
          ((fun v => cast (hspec ⟨.inl (), rfl⟩) v) <$>
            (query (spec := keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
              (stmt, saltedNode salt (lift ⟨.inl (), rfl⟩)) :
              OracleComp (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) _) >>=
            fun value =>
            TranscriptAt.prepend (a := .challenge C) value <$>
              completeWith (rest ()) pth (childDraw plainRoles (.challenge C) rest
                (fun q => (fun v => cast (hspec q) v) <$>
                  (query (spec := keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
                    (stmt, saltedNode salt (lift q)) :
                    OracleComp (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) _))
                ())) := rfl
        rw [hstep, simulateQ_bind]
        simp only [simulateQ_map, saltedKeyRoute, saltedNode]
        refine bind_congr fun v => ?_
        exact congrArg (TranscriptAt.prepend (a := .challenge C) _ <$> ·)
          (ih () pth _ fun q => hspec _)
  have h := hgen protocol path id fun _ => rfl
  simp only [id_eq] at h
  let body : OracleComp (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (TranscriptAt plainRoles protocol path) :=
    completeWith protocol path (fun q =>
      query (spec := keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
        (stmt, saltedNode salt q))
  have hpre : simulateQ (saltedKeyRoute codec)
      ((fun t : TranscriptAt plainRoles protocol path =>
        (⟨⟨salt, t.1⟩, congrArg (Sigma.mk salt) t.2⟩ :
          TranscriptAt plainRoles (saltedProtocol U δ protocol) ⟨salt, path⟩)) <$> body) =
      (fun t : TranscriptAt plainRoles protocol path =>
        (⟨⟨salt, t.1⟩, congrArg (Sigma.mk salt) t.2⟩ :
          TranscriptAt plainRoles (saltedProtocol U δ protocol) ⟨salt, path⟩)) <$>
        simulateQ (saltedKeyRoute codec) body := by
    rw [map_eq_pure_bind, simulateQ_bind]
    simp only [simulateQ_pure, map_eq_pure_bind]
  change (fun view : TranscriptAt plainRoles (saltedProtocol U δ protocol) ⟨salt, path⟩ =>
      (⟨view.1.2, congrArg Sigma.snd view.2⟩ : TranscriptAt plainRoles protocol path)) <$>
    simulateQ (saltedKeyRoute codec)
      ((fun t : TranscriptAt plainRoles protocol path =>
        (⟨⟨salt, t.1⟩, congrArg (Sigma.mk salt) t.2⟩ :
          TranscriptAt plainRoles (saltedProtocol U δ protocol) ⟨salt, path⟩)) <$> body) = _
  rw [hpre, Functor.map_map]
  change id <$> simulateQ (saltedKeyRoute codec) body = _
  rw [LawfulFunctor.id_map]
  exact h

omit [SpongeUnit U] in
/-- Lockstep query of packed nodes and their original entry slices that samples one `w` per fresh
packed node, keeping exact `PackCacheRel` on every support element. -/
private def coupledPackQueryNodeListSync (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (stmt : StmtIn) (salt : Vector U δ) :
    List (ChallengeNode plainRoles (packSpec protocol codec)) →
      (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
      (challengeWordSpec StmtIn U δ codec).QueryCache →
      ProbComp ((challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
        (challengeWordSpec StmtIn U δ codec).QueryCache)
  | [], caches => pure caches
  | q :: rest, (pc, oc) =>
      match pc (stmt, salt, q) with
      | some _ => coupledPackQueryNodeListSync codec stmt salt rest (pc, oc)
      | none => do
          let w ← $ᵗ (Vector U ((packCodec protocol codec).challengeSize q))
          let pc' := pc.cacheQuery (stmt, salt, q) ((packCodec protocol codec).decode q w, w)
          let oc' := (packNodeEntries protocol codec q).foldl (fun c e =>
            if hle : e.off - 0 + codec.challengeSize e.node ≤
                (packCodec protocol codec).challengeSize q - 0 then
              let sl := (w.extract (e.off - 0)
                (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
              c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
            else c) oc
          coupledPackQueryNodeListSync codec stmt salt rest (pc', oc')

omit [SpongeUnit U] in
private theorem coupledSync_preserves_rel (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (stmt : StmtIn) (salt : Vector U δ)
    (qs : List (ChallengeNode plainRoles (packSpec protocol codec)))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : PackCacheRel codec pc oc)
    {res : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
      (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hres : res ∈ support (coupledPackQueryNodeListSync codec stmt salt qs (pc, oc))) :
    PackCacheRel codec res.1 res.2 ∧
      (∀ q ∈ qs, ∃ w : Vector U ((packCodec protocol codec).challengeSize q),
        res.1 (stmt, salt, q) = some ((packCodec protocol codec).decode q w, w)) ∧
      (∀ q v, pc (stmt, salt, q) = some v → res.1 (stmt, salt, q) = some v) := by
  induction qs generalizing pc oc with
  | nil =>
    simp only [coupledPackQueryNodeListSync, support_pure, Set.mem_singleton_iff] at hres
    rw [hres]
    exact ⟨hrel, by simp, fun _ _ h => h⟩
  | cons q rest ih =>
    unfold coupledPackQueryNodeListSync at hres
    cases hpc : pc (stmt, salt, q) with
    | some val =>
      rw [hpc] at hres
      obtain ⟨hrel', hmem', hgrow'⟩ := ih pc oc hrel hres
      refine ⟨hrel', fun q' hq' => ?_, hgrow'⟩
      rcases List.mem_cons.mp hq' with hqEq | hq''
      · subst q'
        rcases hrel stmt salt q with ⟨hn, _⟩ | ⟨w, hw, _⟩
        · rw [hpc] at hn; cases hn
        · exact ⟨w, hgrow' q _ hw⟩
      · exact hmem' q' hq''
    | none =>
      rw [hpc] at hres
      simp only [mem_support_bind_iff] at hres
      obtain ⟨w, _, hrest⟩ := hres
      have hrel1 := PackCacheRel.insert codec hrel stmt salt q w
      obtain ⟨hrel', hmem', hgrow'⟩ := ih _ _ hrel1 hrest
      refine ⟨hrel', fun q' hq' => ?_, fun q' v hsome => ?_⟩
      · rcases List.mem_cons.mp hq' with hqEq | hq''
        · subst q'
          exact ⟨w, hgrow' q _ (QueryCache.cacheQuery_self _ _ _)⟩
        · exact hmem' q' hq''
      · have hne : (stmt, salt, q') ≠ (stmt, salt, q) := fun heq => by
          have := (Prod.mk.inj (Prod.mk.inj heq).2).2; subst this; rw [hpc] at hsome; cases hsome
        exact hgrow' q' v ((QueryCache.cacheQuery_of_ne _ _ hne).trans hsome)

omit [SpongeUnit U] in
private theorem coupledSync_fst_eq (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (stmt : StmtIn) (salt : Vector U δ)
    (qs : List (ChallengeNode plainRoles (packSpec protocol codec)))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : PackCacheRel codec pc oc) :
    Prod.fst <$> coupledPackQueryNodeListSync codec stmt salt qs (pc, oc) =ᵈ
      queryNodeList (packCodec protocol codec) stmt salt qs pc := by
  induction qs generalizing pc oc with
  | nil => exact EvalDistEq.rfl
  | cons q rest ih =>
    unfold coupledPackQueryNodeListSync queryNodeList
    cases hpc : pc (stmt, salt, q) with
    | some val =>
      rw [QueryImpl.withCaching_run_some _ hpc, LawfulMonad.pure_bind]
      exact ih pc oc hrel
    | none =>
      rw [QueryImpl.withCaching_run_none _ hpc]
      simp only [wordSampler, QueryImpl.mk_apply, bind_map_left, _root_.map_bind, bind_assoc]
      exact EvalDistEq.bind_right _ fun w => ih _ _ (PackCacheRel.insert codec hrel stmt salt q w)

omit [SpongeUnit U] in
private theorem coupledSync_snd_eq (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (stmt : StmtIn) (salt : Vector U δ)
    (qs : List (ChallengeNode plainRoles (packSpec protocol codec)))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : PackCacheRel codec pc oc) :
    Prod.snd <$> coupledPackQueryNodeListSync codec stmt salt qs (pc, oc) =ᵈ
      queryNodeList codec stmt salt
        (qs.flatMap fun q => (packNodeEntries protocol codec q).map RunEntry.node) oc := by
  induction qs generalizing pc oc with
  | nil => exact EvalDistEq.rfl
  | cons q rest ih =>
    simp only [coupledPackQueryNodeListSync, List.flatMap_cons, queryNodeList_append,
      queryNodeList_entries_eq]
    rcases hrel stmt salt q with ⟨hnone, hnoneO⟩ | ⟨w, hpcW, hslices⟩
    · simp only [hnone, _root_.map_bind]
      have hfresh := queryCachedEntriesList_fresh_evalDistEq codec stmt salt
        (packNodeEntries protocol codec q)
        (packNodeEntries_contiguous protocol codec q)
        (packNodeEntries_nodup protocol codec q) oc hnoneO
      have hlen0 : (packCodec protocol codec).challengeSize q - 0 =
          (packCodec protocol codec).challengeSize q := Nat.sub_zero _
      have hbij : Function.Bijective
          (fun w : Vector U ((packCodec protocol codec).challengeSize q - 0) => w.cast hlen0) :=
        ⟨fun x y h => by
          apply Vector.ext; intro i hi
          have := congrArg (fun v : Vector U ((packCodec protocol codec).challengeSize q) =>
            v[i]'(by omega)) h
          simpa [Vector.getElem_cast] using this,
         fun v => ⟨v.cast hlen0.symm, by simp⟩⟩
      have hmap : Prod.snd <$> (queryCachedEntriesList codec (wordSampler codec) stmt salt
          (packNodeEntries protocol codec q)).run oc =ᵈ
          (fun w : Vector U ((packCodec protocol codec).challengeSize q) =>
            (packNodeEntries protocol codec q).foldl (fun c e =>
              if hle : e.off - 0 + codec.challengeSize e.node ≤
                  (packCodec protocol codec).challengeSize q - 0 then
                let sl := (w.extract (e.off - 0)
                  (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
                c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
              else c) oc) <$> ($ᵗ (Vector U ((packCodec protocol codec).challengeSize q))) := by
        have h1 := hfresh.map Prod.snd
        have h2 := (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij).map
          (fun w : Vector U ((packCodec protocol codec).challengeSize q) =>
            (packNodeEntries protocol codec q).foldl (fun c e =>
              if hle : e.off - 0 + codec.challengeSize e.node ≤
                  (packCodec protocol codec).challengeSize q - 0 then
                let sl := (w.extract (e.off - 0)
                  (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
                c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
              else c) oc)
        refine h1.trans (EvalDistEq.trans ?_ h2)
        simp only [Functor.map_map]
        exact EvalDistEq.rfl
      refine EvalDistEq.trans ?_ (hmap.bind_left _).symm
      simp only [bind_map_left]
      exact EvalDistEq.bind_right _ fun w => ih _ _ (PackCacheRel.insert codec hrel stmt salt q w)
    · have hread := readCachedEntriesList_of_slices codec stmt salt w oc
        (packNodeEntries_contiguous protocol codec q) hslices
      simp only [hpcW, queryCachedEntriesList_of_cached codec _ _ _ _ _ hread,
        LawfulApplicative.map_pure, LawfulMonad.pure_bind]
      exact ih pc oc hrel

def DecodeIsId {p' : ProtocolSpec} {c' : Codec p' U}
    (d : PackedData U p' c') : Prop :=
  ∀ (q' : ChallengeNode plainRoles d.spec) (w' : Vector U (d.codec.challengeSize q')),
    HEq (d.codec.decode q' w') w'

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
mutual
theorem packData_decodeIsId : ∀ (p' : ProtocolSpec) (c' : Codec p' U),
    DecodeIsId (packData p' c')
  | .pure _, _ => fun q' _ => q'.val.elim
  | .liftBind (.message X) rest, c' => by
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    by_cases hsz : c'.messageSize root = 0
    · have hsz' : c'.messageSize ⟨.inl (), rfl⟩ = 0 := hsz
      rw [packData.eq_def]
      simp only [hsz', ↓reduceDIte]
      split
      · exact packData_decodeIsId (rest _) (c'.child _)
      · rintro ⟨qv, hn⟩ w'
        cases qv with
        | inl _ => nomatch hn
        | inr p => exact packData_decodeIsId (rest p.1) (c'.child p.1) ⟨p.2, hn⟩ w'
    · have h : DecodeIsId (PackedData.mkMessage c' fun m => packData (rest m) (c'.child m)) := by
        rintro ⟨qv, hn⟩ w'
        cases qv with
        | inl _ => nomatch hn
        | inr p => exact packData_decodeIsId (rest p.1) (c'.child p.1) ⟨p.2, hn⟩ w'
      rw [packData.eq_def]
      have hsz' : ¬c'.messageSize ⟨.inl (), rfl⟩ = 0 := hsz
      simp only [hsz', ↓reduceDIte]
      exact h
  | .liftBind (.challenge C) rest, c' => by
    let r := (collectRun (c'.challengeSize ⟨.inl (), rfl⟩) (rest ()) (c'.child ())).consChallenge c'
    have hr : DecodeIsId r.tail := by
      dsimp only [r, RunData.consChallenge]
      split <;> exact collectRun_decodeIsId _ (rest ()) (c'.child ())
    by_cases hpos : 0 < r.totalLen
    · have h : DecodeIsId r.toPacked := by
        rintro ⟨qv, hn⟩ w'
        cases qv with
        | inl _ => exact HEq.rfl
        | inr p => exact hr ⟨p.2, hn⟩ w'
      rw [packData.eq_def]
      dsimp only
      rw [ite_eq_left hpos]
      exact h
    · rw [packData.eq_def]
      dsimp only
      rw [ite_eq_right hpos]
      exact hr

theorem collectRun_decodeIsId : ∀ (off : Nat) (p' : ProtocolSpec) (c' : Codec p' U),
    DecodeIsId (collectRun off p' c').tail
  | _, .pure _, _ => fun q' _ => q'.val.elim
  | off, .liftBind (.message X) rest, c' => by
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    by_cases hsz : c'.messageSize root = 0
    · have hsz' : c'.messageSize ⟨.inl (), rfl⟩ = 0 := hsz
      rw [collectRun.eq_def]
      simp only [hsz', ↓reduceDIte]
      split
      · exact collectRun_decodeIsId off (rest _) (c'.child _)
      · rintro ⟨qv, hn⟩ w'
        cases qv with
        | inl _ => nomatch hn
        | inr p => exact packData_decodeIsId (rest p.1) (c'.child p.1) ⟨p.2, hn⟩ w'
    · have h : DecodeIsId (PackedData.mkMessage c' fun m => packData (rest m) (c'.child m)) := by
        rintro ⟨qv, hn⟩ w'
        cases qv with
        | inl _ => nomatch hn
        | inr p => exact packData_decodeIsId (rest p.1) (c'.child p.1) ⟨p.2, hn⟩ w'
      rw [collectRun.eq_def]
      have hsz' : ¬c'.messageSize ⟨.inl (), rfl⟩ = 0 := hsz
      simp only [hsz', ↓reduceDIte]
      exact h
  | off, .liftBind (.challenge C) rest, c' => by
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    have h := collectRun_decodeIsId (off + c'.challengeSize root) (rest ()) (c'.child ())
    by_cases hpos : 0 < c'.challengeSize root
    · rw [collectRun.eq_def]
      have hpos' : 0 < c'.challengeSize ⟨.inl (), rfl⟩ := hpos
      simp only [hpos', ↓reduceDIte]
      exact h
    · rw [collectRun.eq_def]
      have hpos' : ¬0 < c'.challengeSize ⟨.inl (), rfl⟩ := hpos
      simp only [hpos', ↓reduceDIte]
      exact h
end

/-- Under `PackCacheRel codec pc oc` and `CacheDecodes codec oc`, the unpacked output of
`wordViewProgram` on `packCodec` equals in distribution `wordViewProgram` on the original
codec. -/
theorem wordViewProgram_pack_evalDistEq_og (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : PackCacheRel codec pc oc)
    (hdec : CacheDecodes codec oc) :
    Prod.fst <$> (simulateQ (wordSampler codec).withCaching
      (wordViewProgram codec stmt ⟨salt, path⟩)).run oc =ᵈ
    (fun r => unpackView protocol codec path r.1) <$>
      (simulateQ (wordSampler (packCodec protocol codec)).withCaching
        (wordViewProgram (packCodec protocol codec) stmt
          ⟨salt, packPathEquiv protocol codec path⟩)).run pc := by
  let pNodes := pathNodes (packSpec protocol codec) (packPathEquiv protocol codec path)
  let posNodes := (pathNodes protocol path).filter fun q => decide (0 < codec.challengeSize q)
  let zeroNodes := (pathNodes protocol path).filter fun q => decide (codec.challengeSize q = 0)
  have hposEq : posNodes = pNodes.flatMap fun q =>
      (packNodeEntries protocol codec q).map RunEntry.node :=
    packPath_posChallengeNodes protocol codec path
  have hdisj : ∀ q ∈ zeroNodes, q ∉ posNodes := fun q h1 h2 => by
    have hz : codec.challengeSize q = 0 := of_decide_eq_true (List.mem_filter.mp h1).2
    have hp : 0 < codec.challengeSize q := of_decide_eq_true (List.mem_filter.mp h2).2
    omega
  have hreadEq : ∀ (pc' : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
      (ocPos oc' : (challengeWordSpec StmtIn U δ codec).QueryCache),
      PackCacheRel codec pc' ocPos →
      (∀ q ∈ pNodes, ∃ w : Vector U ((packCodec protocol codec).challengeSize q),
        pc' (stmt, salt, q) = some ((packCodec protocol codec).decode q w, w)) →
      oc' ∈ support (queryNodeList codec stmt salt zeroNodes ocPos) →
      CacheDecodes codec ocPos →
      Option.map (unpackView protocol codec path)
        (completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
          (fun q => (pc' (stmt, salt, q)).map Prod.fst)) =
      completeWith protocol path (fun q => (oc' (stmt, salt, q)).map Prod.fst) := by
    intro pc' ocPos oc' hrel' hcov hoc' hdecPos
    have hpackSome : ∃ pv : TranscriptAt plainRoles (packSpec protocol codec)
        (packPathEquiv protocol codec path),
        completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
          (fun q => (pc' (stmt, salt, q)).map Prod.fst) = some pv := by
      have htot : ∀ q ∈ pNodes, (pc' (stmt, salt, q)).isSome := fun q hq => by
        obtain ⟨w, hw⟩ := hcov q hq; rw [hw]; rfl
      -- build `pv` directly via `completeWith_eq_some_iff`
      have hbuild : ∀ (sp : ProtocolSpec) (pth : Path sp)
          (draw : (q : ChallengeNode plainRoles sp) → Option (challengeSpec plainRoles sp q)),
          (∀ q ∈ pathNodes sp pth, (draw q).isSome) →
          (completeWith sp pth draw).isSome := by
        intro sp
        induction sp using FreeM.rec with
        | pure _ => intro _ _ _; rfl
        | liftBind a rest ih =>
          intro ⟨b, pth⟩ draw h
          cases a with
          | message X =>
            change (Option.map (TranscriptAt.prepend (a := .message X) b)
              (completeWith (rest b) pth (childDraw plainRoles (.message X) rest draw b))).isSome =
              true
            rw [Option.isSome_map]
            exact ih b pth _ fun q hq => h _ (List.mem_map_of_mem hq)
          | challenge C =>
            cases b
            have hroot : (draw (⟨.inl (), rfl⟩ :
                ChallengeNode plainRoles (.liftBind (.challenge C) rest))).isSome = true :=
              h ⟨.inl (), rfl⟩ (List.mem_cons_self ..)
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hroot
            let prepChal : ∀ (v : C), TranscriptAt plainRoles (rest ()) pth →
                TranscriptAt plainRoles (.liftBind (.challenge C) rest) ⟨(), pth⟩ :=
              fun v t => ⟨⟨v, t.1⟩, congrArg (Sigma.mk ()) t.2⟩
            change (draw (⟨.inl (), rfl⟩ :
                ChallengeNode plainRoles (.liftBind (.challenge C) rest)) >>= fun value =>
              Option.map (prepChal value)
                (completeWith (rest ()) pth (childDraw plainRoles (.challenge C) rest draw ()))
              ).isSome = true
            rw [hc]
            change (Option.map (prepChal c)
              (completeWith (rest ()) pth (childDraw plainRoles (.challenge C) rest draw ()))
              ).isSome = true
            rw [Option.isSome_map]
            exact ih () pth _ fun q hq => h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))
      have hs := hbuild (packSpec protocol codec) (packPathEquiv protocol codec path)
        (fun q => (pc' (stmt, salt, q)).map Prod.fst)
        (fun q hq => by obtain ⟨w, hw⟩ := hcov q hq; rw [hw]; rfl)
      exact Option.isSome_iff_exists.mp hs
    obtain ⟨pv, hpv⟩ := hpackSome
    rw [hpv, Option.map_some]
    symm
    refine (completeWith_eq_some_iff protocol path _ (unpackView protocol codec path pv)).mpr ?_
    rintro ⟨node, val⟩ hmem
    by_cases hz : codec.challengeSize node = 0
    · have hval := unpackView_zero_entry_eq protocol codec path pv node val hmem hz
      have hnodeMem : node ∈ zeroNodes := by
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hz⟩
        rw [← (unpackView protocol codec path pv).2, ← challengeEntries_keys]
        exact List.mem_map_of_mem hmem
      rw [hval]
      exact queryNodeList_zero_self codec stmt salt zeroNodes ocPos hdecPos hoc' hnodeMem hz
    · have hpos : 0 < codec.challengeSize node := Nat.pos_of_ne_zero hz
      have hnodeMem : node ∈ posNodes := by
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hpos⟩
        rw [← (unpackView protocol codec path pv).2, ← challengeEntries_keys]
        exact List.mem_map_of_mem hmem
      rw [hposEq] at hnodeMem
      obtain ⟨q, hq, heMem⟩ := List.mem_flatMap.mp hnodeMem
      obtain ⟨e, he, hnodeEq⟩ := List.mem_map.mp heMem
      subst hnodeEq
      obtain ⟨w, hw⟩ := hcov q hq
      have hpvMem : (⟨q, cast (packCodec_challenge_type protocol codec q).symm w⟩ :
          Sigma (challengeSpec plainRoles (packSpec protocol codec))) ∈
          pv.1.challengeEntries := by
        have hqMem : q ∈ pv.1.challengeEntries.map Sigma.fst := by
          rw [challengeEntries_keys, pv.2]; exact hq
        obtain ⟨⟨q', c'⟩, hc'mem, hc'eq⟩ := List.mem_map.mp hqMem
        dsimp only at hc'eq; subst q'
        have hdraw := (completeWith_eq_some_iff _ _ _ pv).mp hpv ⟨q, c'⟩ hc'mem
        rw [hw] at hdraw
        dsimp only [Option.map] at hdraw
        have hc'eq' : c' = cast (packCodec_challenge_type protocol codec q).symm w :=
          eq_of_heq ((heq_of_eq (Option.some.inj hdraw).symm).trans
            ((packData_decodeIsId protocol codec q w).trans (cast_heq _ _).symm))
        rwa [← hc'eq']
      obtain ⟨hle, heInView⟩ := unpackView_entry_mem protocol codec path pv q w hpvMem e he
      have hnodup := pathNodes_nodup protocol path
      have hkeysEq := challengeEntries_keys protocol (unpackView protocol codec path pv).1
      rw [(unpackView protocol codec path pv).2] at hkeysEq
      have hvalEq : val = codec.decode e.node
          ((w.extract e.off (e.off + codec.challengeSize e.node)).cast (by omega)) := by
        have hnd : ((unpackView protocol codec path pv).1.challengeEntries.map Sigma.fst).Nodup :=
          hkeysEq ▸ hnodup
        have : ∀ {xs : List (Sigma (challengeSpec plainRoles protocol))}
            {x y : challengeSpec plainRoles protocol e.node},
            (xs.map Sigma.fst).Nodup → ⟨e.node, x⟩ ∈ xs → ⟨e.node, y⟩ ∈ xs → x = y := by
          intro xs
          induction xs with
          | nil => intro _ _ _ h; nomatch h
          | cons hd tl ih =>
            intro x y hnd' hx hy
            rw [List.map_cons, List.nodup_cons] at hnd'
            rcases List.mem_cons.mp hx with h1 | hx' <;>
              rcases List.mem_cons.mp hy with h2 | hy'
            · have := h1.trans h2.symm; exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
            · have : e.node = hd.1 := congrArg Sigma.fst h1
              exact absurd (this ▸ List.mem_map_of_mem hy') hnd'.1
            · have : e.node = hd.1 := congrArg Sigma.fst h2
              exact absurd (this ▸ List.mem_map_of_mem hx') hnd'.1
            · exact ih hnd'.2 hx' hy'
        exact this hnd hmem heInView
      have hnotinZero : e.node ∉ zeroNodes := fun hz' => hdisj e.node hz'
        (by rw [hposEq]; exact List.mem_flatMap.mpr ⟨q, hq, List.mem_map_of_mem he⟩)
      rw [queryNodeList_of_disjoint codec stmt salt zeroNodes ocPos e.node hnotinZero hoc']
      rcases hrel' stmt salt q with ⟨hn, _⟩ | ⟨w', hw', hslices'⟩
      · rw [hw] at hn; cases hn
      · rw [hw] at hw'
        have hww : w' = w := (Prod.mk.inj (Option.some.inj hw')).2.symm
        subst w'
        obtain ⟨hle', hoc'⟩ := hslices' e he
        rw [hoc', hvalEq]
        rfl
  -- Combine via `coupledPackQueryNodeListSync`
  have hL : (some <$> (Prod.fst <$> (simulateQ (wordSampler codec).withCaching
      (wordViewProgram codec stmt ⟨salt, path⟩)).run oc)) =ᵈ
    (do
      let (pc', ocPos) ← coupledPackQueryNodeListSync codec stmt salt pNodes (pc, oc)
      let oc' ← queryNodeList codec stmt salt zeroNodes ocPos
      pure (completeWith protocol path (fun q => (oc' (stmt, salt, q)).map Prod.fst))) := by
    rw [wordViewProgram_eq_completeWith]
    have hc1 := (run_completeWith_word_eq codec stmt salt path oc).map Prod.fst
    simp only [Functor.map_map] at hc1 ⊢
    refine hc1.trans ?_
    have hc2 := (queryNodeList_evalDistEq_partition_pos codec stmt salt
      (pathNodes protocol path) oc).map
      (fun c' => completeWith protocol path (fun q => (c' (stmt, salt, q)).map Prod.fst))
    refine hc2.trans ?_
    rw [queryNodeList_append,
      show (pathNodes protocol path).filter (fun q => decide (0 < codec.challengeSize q)) =
        pNodes.flatMap fun q => (packNodeEntries protocol codec q).map RunEntry.node from hposEq,
      _root_.map_bind]
    have hsync := (coupledSync_snd_eq codec stmt salt pNodes pc oc hrel).symm.bind_left
      (fun ocPos => (fun oc' => completeWith protocol path
        (fun q => (oc' (stmt, salt, q)).map Prod.fst)) <$>
        queryNodeList codec stmt salt zeroNodes ocPos)
    simpa only [bind_map_left, _root_.map_bind, map_eq_pure_bind, bind_assoc,
      LawfulMonad.pure_bind] using hsync
  have hR : (some <$> ((fun r => unpackView protocol codec path r.1) <$>
      (simulateQ (wordSampler (packCodec protocol codec)).withCaching
        (wordViewProgram (packCodec protocol codec) stmt
          ⟨salt, packPathEquiv protocol codec path⟩)).run pc)) =ᵈ
    (do
      let (pc', ocPos) ← coupledPackQueryNodeListSync codec stmt salt pNodes (pc, oc)
      pure (Option.map (unpackView protocol codec path)
        (completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
          (fun q => (pc' (stmt, salt, q)).map Prod.fst)))) := by
    rw [wordViewProgram_eq_completeWith]
    have hc1 := (run_completeWith_word_eq (packCodec protocol codec) stmt salt
      (packPathEquiv protocol codec path) pc).map
      (fun r => Option.map (unpackView protocol codec path) r.1)
    simp only [Functor.map_map, Option.map_some] at hc1 ⊢
    refine hc1.trans ?_
    have hsync := (coupledSync_fst_eq codec stmt salt pNodes pc oc hrel).symm.map
      (fun pc' => Option.map (unpackView protocol codec path)
        (completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
          (fun q => (pc' (stmt, salt, q)).map Prod.fst)))
    have hsync' : (fun pc' => Option.map (unpackView protocol codec path)
        (completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
          (fun q => (pc' (stmt, salt, q)).map Prod.fst))) <$>
        queryNodeList (packCodec protocol codec) stmt salt pNodes pc =ᵈ
      (fun r => Option.map (unpackView protocol codec path)
        (completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
          (fun q => (r.1 (stmt, salt, q)).map Prod.fst))) <$>
        coupledPackQueryNodeListSync codec stmt salt pNodes (pc, oc) := by
      simpa only [Functor.map_map] using hsync
    simpa only [map_eq_pure_bind] using hsync'
  have hmid : (do
      let (pc', ocPos) ← coupledPackQueryNodeListSync codec stmt salt pNodes (pc, oc)
      let oc' ← queryNodeList codec stmt salt zeroNodes ocPos
      pure (completeWith protocol path (fun q => (oc' (stmt, salt, q)).map Prod.fst))) =ᵈ
    (do
      let (pc', ocPos) ← coupledPackQueryNodeListSync codec stmt salt pNodes (pc, oc)
      pure (Option.map (unpackView protocol codec path)
        (completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
          (fun q => (pc' (stmt, salt, q)).map Prod.fst)))) := by
    refine EvalDistEq.bind_congr_of_support _ fun ⟨pc', ocPos⟩ hmem => ?_
    obtain ⟨hrel', hcov, _⟩ := coupledSync_preserves_rel codec stmt salt pNodes pc oc hrel hmem
    have hdecPos : CacheDecodes codec ocPos := by
      -- Every entry updated in `coupledSync` decodes correctly by construction.
      have hsyncDec : ∀ (qs : List (ChallengeNode plainRoles (packSpec protocol codec)))
          (p0 : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
          (o0 : (challengeWordSpec StmtIn U δ codec).QueryCache) {res},
          CacheDecodes codec o0 →
          res ∈ support (coupledPackQueryNodeListSync codec stmt salt qs (p0, o0)) →
          CacheDecodes codec res.2 := by
        intro qs
        induction qs with
        | nil =>
          intro p0 o0 res hd hr
          simp only [coupledPackQueryNodeListSync, support_pure, Set.mem_singleton_iff] at hr
          exact hr ▸ hd
        | cons q rest ih =>
          intro p0 o0 res hd hr
          unfold coupledPackQueryNodeListSync at hr
          cases hp : p0 (stmt, salt, q) with
          | some _ => rw [hp] at hr; exact ih _ _ hd hr
          | none =>
            rw [hp] at hr
            simp only [mem_support_bind_iff] at hr
            obtain ⟨w, _, hrest⟩ := hr
            refine ih _ _ ?_ hrest
            have hfoldDec : ∀ (es : List (RunEntry codec))
                (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
                CacheDecodes codec acc →
                CacheDecodes codec (es.foldl (fun c e =>
                  if hle : e.off - 0 + codec.challengeSize e.node ≤
                      (packCodec protocol codec).challengeSize q - 0 then
                    let sl := (w.extract (e.off - 0)
                      (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
                    c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
                  else c) acc) := by
              intro es
              induction es with
              | nil => intro acc ha; exact ha
              | cons e es ihE =>
                intro acc ha
                simp only [List.foldl_cons]
                refine ihE _ ?_
                split
                · intro k v hk
                  by_cases heq : k = (stmt, salt, e.node)
                  · subst heq
                    erw [QueryCache.cacheQuery_self] at hk
                    cases Option.some.inj hk; rfl
                  · erw [QueryCache.cacheQuery_of_ne _ _ heq] at hk
                    exact ha k v hk
                · exact ha
            exact hfoldDec _ _ hd
      exact hsyncDec pNodes pc oc hdec hmem
    refine (EvalDistEq.bind_congr_of_support _ fun oc' hoc' => by
      dsimp only
      rw [hreadEq pc' ocPos oc' hrel' hcov hoc' hdecPos]).trans (EvalDistEq.bind_const _ _)
  have hsome := (hL.trans hmid).trans hR.symm
  -- Cancel `some <$> ·`
  have hcancel : ∀ {α : Type} {p q : ProbComp α},
      (some <$> p) =ᵈ (some <$> q) → p =ᵈ q := fun h =>
    EvalDistEq.of_forall_prEvent_eq fun e => by
      have he := h.prEvent_eq (fun o => ∃ x, o = some x ∧ e x)
      simpa only [prEvent_map, Option.some.injEq, exists_eq_left'] using he
  exact hcancel hsome

end ViewEquiv

end Interactive.DuplexSponge.LazyRun
