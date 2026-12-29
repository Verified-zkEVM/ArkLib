/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeAdaptiveCoupling
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.SaltedVerifier

/-!
# From the sponge verifier to the direct verifier

In the word game the DSFS verifier evaluates the sponge through the simulator. The *direct
verifier* reads its challenges from the cached word oracle instead: it is the salted Fiat–Shamir
verifier whose keyed queries are routed to the challenge component of the word oracle
(`saltedKeyRoute`, `liftDirect`, `directDecide`). `wordDirectProgram` runs the adversary followed
by the direct verifier.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec

/-! ## Presampling a lazily cached oracle -/

section LazyCache

variable {κ : Type} [DecidableEq κ] {spec : OracleSpec κ} (sampler : QueryImpl spec ProbComp)
  {σ : Type} (get : σ → spec.QueryCache) (put : σ → spec.QueryCache → σ)

/-- Fill a missing cache entry with a fresh sample; keep a present one. -/
def cacheFill (key : κ) (s : σ) : ProbComp σ :=
  match get s key with
  | some _ => pure s
  | none => (fun v => put s ((get s).cacheQuery key v)) <$> sampler key

/-- Presampling a missing key before a step has the law of filling it after the step. -/
def PresampleCommutes {β : Type} (step : σ → ProbComp (β × σ)) : Prop :=
  ∀ key s, get s key = none →
    (sampler key >>= fun v => step (put s ((get s).cacheQuery key v))) =ᵈ
      (step s >>= fun z => (z.1, ·) <$> cacheFill sampler get put key z.2)

/-- A step never removes or changes a cache entry. -/
def CacheGrows {β : Type} (step : σ → ProbComp (β × σ)) : Prop :=
  ∀ s, ∀ z ∈ support (step s), get s ≤ get z.2

variable {sampler get put}

private theorem cacheFill_of_some {key : κ} {s : σ} {value : spec.Range key}
    (h : get s key = some value) : cacheFill sampler get put key s = pure s := by
  unfold cacheFill
  rw [h]

private theorem cacheFill_of_none {key : κ} {s : σ} (h : get s key = none) :
    cacheFill sampler get put key s =
      (fun v => put s ((get s).cacheQuery key v)) <$> sampler key := by
  unfold cacheFill
  rw [h]

/-- A step that leaves the state alone commutes with presampling. -/
private theorem presampleCommutes_lift {β : Type} (p : ProbComp β) :
    PresampleCommutes sampler get put (fun s => (·, s) <$> p) := by
  intro key s hs
  simp only [cacheFill_of_none hs, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

private theorem presampleCommutes_bind {β γ : Type} {first : σ → ProbComp (β × σ)}
    {next : β → σ → ProbComp (γ × σ)} (hfirst : PresampleCommutes sampler get put first)
    (hnext : ∀ b, PresampleCommutes sampler get put (next b))
    (hgrow : ∀ b, CacheGrows get (next b)) :
    PresampleCommutes sampler get put (fun s => first s >>= fun z => next z.1 z.2) := by
  intro key s hs
  have hfill : ∀ b t, (cacheFill sampler get put key t >>= fun t' => next b t') =ᵈ
      (next b t >>= fun y => (y.1, ·) <$> cacheFill sampler get put key y.2) := by
    intro b t
    cases ht : get t key with
    | some value =>
      rw [cacheFill_of_some ht, pure_bind]
      conv_lhs => rw [← bind_pure (next b t)]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun y hy => ?_
      rw [cacheFill_of_some (hgrow b t y hy ht), map_pure]
    | none =>
      rw [cacheFill_of_none ht, bind_map_left]
      exact hnext b key t ht
  have h1 := (hfirst key s hs).bind_left (fun z => next z.1 z.2)
  simp only [bind_assoc, map_eq_bind_pure_comp, pure_bind, Function.comp_def] at h1 hfill ⊢
  exact h1.trans (EvalDistEq.bind_right _ fun z => hfill z.1 z.2)

omit [DecidableEq κ] in
/-- Growth of the cache through a whole simulation. -/
theorem cacheGrows_simulateQ {ι' : Type} {spec' : OracleSpec ι'} {α : Type}
    (impl : QueryImpl spec' (StateT σ ProbComp)) (himpl : ∀ q, CacheGrows get (impl q).run)
    (program : OracleComp spec' α) :
    CacheGrows get (fun s => (simulateQ impl program).run s) := by
  intro s z hz
  exact simulateQ_run_preservesInv impl (fun t => get s ≤ get t)
    (fun q t ht y hy => le_trans ht (himpl q t y hy)) program s le_rfl z hz

/-- Presampling commutes with a whole simulation whose steps commute with it. -/
private theorem presampleCommutes_simulateQ {ι' : Type} {spec' : OracleSpec ι'} {α : Type}
    (impl : QueryImpl spec' (StateT σ ProbComp))
    (himpl : ∀ q, PresampleCommutes sampler get put (impl q).run)
    (hgrow : ∀ q, CacheGrows get (impl q).run) (program : OracleComp spec' α) :
    PresampleCommutes sampler get put (fun s => (simulateQ impl program).run s) := by
  induction program using OracleComp.inductionOn with
  | pure a =>
    intro key s hs
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, cacheFill_of_none hs,
      Functor.map_map]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl
  | query_bind q next ih =>
    have h := presampleCommutes_bind (himpl q) ih
      (fun b => cacheGrows_simulateQ impl hgrow (next b))
    simpa only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run_bind] using h

/-- A cached sampler step commutes with presampling. -/
private theorem presampleCommutes_withCaching (query : κ) :
    PresampleCommutes sampler id (fun _ c => c) (fun c => (sampler.withCaching query).run c) := by
  intro key cache hs
  change cache key = none at hs
  have hfill : ∀ c : spec.QueryCache, c key = none →
      cacheFill sampler id (fun _ c => c) key c = (fun v => c.cacheQuery key v) <$> sampler key :=
    fun c hc => cacheFill_of_none (get := id) hc
  change (sampler key >>= fun v => (sampler.withCaching query).run (cache.cacheQuery key v)) =ᵈ
    ((sampler.withCaching query).run cache >>= fun z =>
      (z.1, ·) <$> cacheFill sampler id (fun _ c => c) key z.2)
  by_cases hkey : query = key
  · subst hkey
    rw [QueryImpl.withCaching_run_none _ hs]
    have hself : ∀ a, cacheFill sampler id (fun _ c => c) query (cache.cacheQuery query a) =
        pure (cache.cacheQuery query a) :=
      fun a => cacheFill_of_some (get := id) (QueryCache.cacheQuery_self cache query a)
    simp only [QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self cache query _),
      bind_map_left, hself, map_pure]
    exact EvalDistEq.rfl
  · cases hq : cache query with
    | some value =>
      have hq' : ∀ v, (cache.cacheQuery key v) query = some value := fun v => by
        rw [QueryCache.cacheQuery_of_ne _ _ hkey, hq]
      simp only [QueryImpl.withCaching_run_some _ (hq' _), QueryImpl.withCaching_run_some _ hq,
        pure_bind, hfill cache hs, Functor.map_map]
      rw [map_eq_bind_pure_comp]
      exact EvalDistEq.rfl
    | none =>
      have hq' : ∀ v, (cache.cacheQuery key v) query = none := fun v => by
        rw [QueryCache.cacheQuery_of_ne _ _ hkey, hq]
      have hs' : ∀ u, (cache.cacheQuery query u) key = none := fun u => by
        rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hkey), hs]
      have hfill' : ∀ u, cacheFill sampler id (fun _ c => c) key (cache.cacheQuery query u) =
          (fun v => (cache.cacheQuery query u).cacheQuery key v) <$> sampler key :=
        fun u => hfill _ (hs' u)
      simp only [QueryImpl.withCaching_run_none _ (hq' _), QueryImpl.withCaching_run_none _ hq,
        hfill', map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      simp only [QueryCache.cacheQuery_comm cache hkey]
      exact EvalDistEq.rfl

omit [DecidableEq κ] in
private theorem cacheGrows_lift {β : Type} (p : ProbComp β) :
    CacheGrows get (fun s => (·, s) <$> p) := by
  intro s z hz
  rw [support_map] at hz
  obtain ⟨b, -, rfl⟩ := hz
  exact le_rfl

/-- A lifted step of the state monad leaves the state alone. -/
private theorem run_stateLift {β : Type} (p : ProbComp β) :
    (fun s => (StateT.lift p : StateT σ ProbComp β).run s) = fun s => (·, s) <$> p := by
  funext s
  simp only [StateT.run_lift, bind_pure_comp]

/-- Transport presampling from the cache to a state that pairs the cache with other data
untouched by presampling. -/
private theorem presampleCommutes_prodSnd {S β : Type}
    (step : S → spec.QueryCache → ProbComp ((β × S) × spec.QueryCache))
    (hstep : ∀ a, PresampleCommutes sampler id (fun _ c => c) (step a)) :
    PresampleCommutes sampler (Prod.snd : S × spec.QueryCache → _) (fun w c => (w.1, c))
      (fun w => (fun r => (r.1.1, (r.1.2, r.2))) <$> step w.1 w.2) := by
  intro key w hs
  have hfill : ∀ (a : S) (c : spec.QueryCache),
      cacheFill sampler Prod.snd (fun w c => (w.1, c)) key (a, c) =
        (fun c' => (a, c')) <$> cacheFill sampler id (fun _ c => c) key c := by
    intro a c
    cases hc : c key with
    | some value =>
      rw [cacheFill_of_some (get := Prod.snd) (s := (a, c)) hc,
        cacheFill_of_some (get := id) (s := c) hc, map_pure]
    | none =>
      rw [cacheFill_of_none (get := Prod.snd) (s := (a, c)) hc,
        cacheFill_of_none (get := id) (s := c) hc, Functor.map_map]
      rfl
  have h := (hstep w.1 key w.2 hs).map (fun r => (r.1.1, (r.1.2, r.2)))
  simp only [map_bind, bind_map_left, hfill, Functor.map_map] at h ⊢
  exact h

omit [DecidableEq κ] in
private theorem cacheGrows_prodSnd {S β : Type}
    (step : S → spec.QueryCache → ProbComp ((β × S) × spec.QueryCache))
    (hstep : ∀ a, CacheGrows id (step a)) :
    CacheGrows (Prod.snd : S × spec.QueryCache → _)
      (fun w => (fun r => (r.1.1, (r.1.2, r.2))) <$> step w.1 w.2) := by
  intro w z hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact hstep w.1 w.2 r hr

/-- A lazily cached oracle only grows its cache. -/
theorem cacheGrows_withCaching (query : κ) :
    CacheGrows id (fun c => (sampler.withCaching query).run c) :=
  fun c z hz => QueryImpl.withCaching_cache_le sampler query c z hz

/-- Discarding a prefix that only fills the cache lazily does not change the law of a later
client of the cached oracle. -/
theorem evalDistEq_prefix_withCaching {β γ δ : Type} (step : σ → ProbComp (β × σ))
    (hstep : PresampleCommutes sampler get put step) (hgrow : CacheGrows get step)
    (hget : ∀ s c, get (put s c) = c) (client : OracleComp spec γ) (cont : γ → ProbComp δ)
    (s : σ) :
    (step s >>= fun z => (simulateQ sampler.withCaching client).run (get z.2) >>=
        fun y => cont y.1) =ᵈ
      ((simulateQ sampler.withCaching client).run (get s) >>= fun y => cont y.1) := by
  induction client using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind key next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run_bind, bind_assoc]
    set rest : (v : spec.Range key) → spec.QueryCache → ProbComp δ := fun v c =>
      (simulateQ sampler.withCaching (next v)).run c >>= fun y => cont y.1 with hrest
    set whole : spec.QueryCache → ProbComp δ := fun c =>
      (sampler.withCaching key).run c >>= fun y => rest y.1 y.2 with hwhole
    have hhit : ∀ c (v : spec.Range key), c key = some v → whole c = rest v c := by
      intro c v hc
      simp only [hwhole, QueryImpl.withCaching_run_some _ hc, pure_bind]
    change (step s >>= fun z => whole (get z.2)) =ᵈ whole (get s)
    cases hs : get s key with
    | some value =>
      rw [hhit _ _ hs]
      refine (OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_).trans (ih value s)
      rw [hhit _ _ (hgrow s z hz hs)]
    | none =>
      have hfill : ∀ z : β × σ, (whole (get z.2)) =ᵈ
          (cacheFill sampler get put key z.2 >>= fun t => whole (get t)) := by
        intro z
        cases hz : get z.2 key with
        | some value =>
          rw [cacheFill_of_some hz, pure_bind]
        | none =>
          have hmiss : whole (get z.2) =
              (sampler key >>= fun v => rest v ((get z.2).cacheQuery key v)) := by
            simp only [hwhole, QueryImpl.withCaching_run_none _ hz, bind_map_left]
          rw [cacheFill_of_none hz, bind_map_left, hmiss]
          refine EvalDistEq.bind_right _ fun v => ?_
          rw [hget, hhit _ v (QueryCache.cacheQuery_self _ key v)]
      have hcont : ∀ v,
          (step (put s ((get s).cacheQuery key v)) >>= fun z => whole (get z.2)) =ᵈ
          rest v ((get s).cacheQuery key v) := by
        intro v
        refine (OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_).trans
          ((ih v (put s ((get s).cacheQuery key v))).trans ?_)
        · have hv : get (put s ((get s).cacheQuery key v)) key = some v := by
            rw [hget]; exact QueryCache.cacheQuery_self _ key v
          rw [hhit _ _ (hgrow _ z hz hv)]
        · rw [hget]
      have hright : whole (get s) =
          (sampler key >>= fun v => rest v ((get s).cacheQuery key v)) := by
        simp only [hwhole, QueryImpl.withCaching_run_none _ hs, bind_map_left]
      rw [hright]
      refine ((EvalDistEq.bind_right _ hfill).trans ?_).trans
        (EvalDistEq.bind_right _ hcont)
      have h := ((hstep key s hs).bind_left (fun z => whole (get z.2))).symm
      simp only [bind_assoc, bind_map_left] at h
      exact h

end LazyCache

/-! ## The direct verifier -/

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-- Route a salted keyed challenge query to the challenge component of the word oracle. The
salt of the key is the first prover message on the node's prefix. -/
def saltedKeyRoute (codec : Codec protocol U) :
    QueryImpl (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (OracleComp (challengeWordSpec StmtIn U δ codec)) where
  toFun
  | (_, ⟨.inl (), h⟩) => nomatch h
  | (stmt, ⟨.inr ⟨salt, node⟩, h⟩) =>
      Prod.fst <$> query (spec := challengeWordSpec StmtIn U δ codec) (stmt, salt, ⟨node, h⟩)

/-- Embed a program over the salted Fiat–Shamir interface into the hybrid interface, reading
challenges from the word oracle. -/
def liftDirect (codec : Codec protocol U) {α : Type}
    (program : OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn
      (saltedProtocol U δ protocol))) α) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) α :=
  simulateQ (⟨fun
    | .inl n => query (spec := hybridSpec ambient StmtIn U δ codec) (.inl n)
    | .inr (.inl q) => query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inl q))
    | .inr (.inr q) => simulateQ (⟨fun key =>
        query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inr (.inr key)))⟩ :
          QueryImpl _ _) (saltedKeyRoute codec q)⟩ :
      QueryImpl _ _) program

/-- The salted canonical Fiat–Shamir verifier on a DSFS proof's salt and message path. -/
def saltedDirectDecide {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn
      (saltedProtocol U δ protocol))) (Option StmtOut) :=
  let tr : Transcript (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) :=
    ⟨⟨proof.1, proof.2⟩, ()⟩
  liftComp (((prependSaltVerifier (U := U) V δ).fiatShamir.verify stmt tr).run) _

/-- The salted Fiat–Shamir verifier's decision on a duplex-sponge proof, with challenges read
from the word oracle. -/
def directDecide {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) (Option StmtOut) :=
  liftDirect codec (saltedDirectDecide V stmt proof)

/-- The adversary's program followed by the direct verifier: the soundness program of the
hybrids whose verifier reads its challenges from the word oracle instead of the sponge. -/
def wordDirectProgram {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) (Option (StmtIn × StmtOut)) := do
  let (stmt, ⟨proof, _⟩) ← liftPublic adv.nargProgram
  let verdict ← directDecide V codec stmt proof
  pure (verdict.map (stmt, ·))

/-! ## The two view computations -/

section Views

/-- Embed an ambient program into the hybrid interface. -/
def liftAmbientHybrid (codec : Codec protocol U) {α : Type} (program : OracleComp ambient α) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) α :=
  simulateQ (⟨fun q => query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inl q))⟩ :
    QueryImpl _ _) program

/-- Embed a sponge program into the hybrid interface. -/
def liftSponge (codec : Codec protocol U) {α : Type}
    (program : OracleComp (duplexSpongeOracle StmtIn U) α) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) α :=
  simulateQ (⟨fun q =>
    query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inr (.inl q)))⟩ :
      QueryImpl _ _) program

/-- Embed a challenge-word program into the hybrid interface. -/
def liftWord (codec : Codec protocol U) {α : Type}
    (program : OracleComp (challengeWordSpec StmtIn U δ codec) α) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) α :=
  simulateQ (⟨fun key =>
    query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inr (.inr key)))⟩ :
      QueryImpl _ _) program

/-- Route hash and forward queries to the full duplex-sponge oracle. -/
def forwardSpongeToFull :
    QueryImpl (duplexSpongeForwardOracle StmtIn U) (OracleComp (duplexSpongeOracle StmtIn U)) where
  toFun
  | .inl stmt => query (spec := duplexSpongeOracle StmtIn U) (.inl stmt)
  | .inr input => query (spec := duplexSpongeOracle StmtIn U) (.inr (.inl input))

/-- The DSFS decision completes the proof path through the sponge and then runs the source
decision. -/
theorem duplexSpongeFiatShamir_verify_run_eq_completeFromStart {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨proof, ()⟩
    ((Verifier.duplexSpongeFiatShamir V codec δ).verify stmt tr).run =
      (liftComp (simulateQ forwardSpongeToFull
          (completeFromStart protocol codec stmt proof.1 proof.2))
          (ambient + duplexSpongeOracle StmtIn U) >>= fun x =>
        liftComp (V.verify stmt x.1.val).run (ambient + duplexSpongeOracle StmtIn U)) := by
  intro tr
  simp only [Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir,
    Interactive.Verifier.liftWorld,
    Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward, OptionT.run_mk,
    liftComp_bind]
  congr 1
  · simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    rintro (q | q)
    · rfl
    · rfl
  · funext x
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1

/-- The view computed by the DSFS verifier: complete the proof path through the sponge. -/
def spongeView (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) (TranscriptAt plainRoles protocol proof.2) :=
  liftSponge codec (Prod.fst <$> simulateQ forwardSpongeToFull
    (completeFromStart protocol codec stmt proof.1 proof.2))

/-- The salted proof path. -/
abbrev saltedPath (proof : Proof U δ protocol) : Path (saltedProtocol U δ protocol) :=
  ⟨proof.1, proof.2⟩

/-- Forget the salt of a salted view. -/
def unsaltedView (proof : Proof U δ protocol)
    (view : TranscriptAt plainRoles (saltedProtocol U δ protocol) (saltedPath proof)) :
    TranscriptAt plainRoles protocol proof.2 :=
  ⟨view.val.2, congrArg (fun p => p.2) view.property⟩

/-- The challenge word program of the direct verifier: complete the salted path with the
challenges of the word oracle. -/
def wordViewProgram (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (challengeWordSpec StmtIn U δ codec) (TranscriptAt plainRoles protocol proof.2) :=
  unsaltedView proof <$> simulateQ (saltedKeyRoute codec) (complete stmt (saltedPath proof))

/-- The view computed by the direct verifier, read from the word oracle. -/
def wordView (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) (TranscriptAt plainRoles protocol proof.2) :=
  liftWord codec (wordViewProgram codec stmt proof)

/-- The DSFS decision in the hybrid interface is the sponge view followed by the source
decision. -/
private theorem liftPublic_duplexSpongeFiatShamir_verify {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨proof, ()⟩
    liftPublic (δ := δ) (codec := codec) (liftComp
      ((Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir V codec δ).verify stmt tr).run
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) =
      (spongeView codec stmt proof >>= fun view =>
        liftAmbientHybrid codec (V.verify stmt view.val).run) := by
  intro tr
  simp only [Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir,
    Interactive.Verifier.liftWorld, Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward,
    OptionT.run_mk, liftComp_bind, liftPublic, simulateQ_bind, spongeView, liftSponge,
    simulateQ_map, bind_map_left]
  congr 1
  · simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    rintro (q | q)
    · rfl
    · rfl
  · funext x
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose, liftAmbientHybrid]
    congr 1

omit [SpongeUnit U] in
/-- The direct decision is the word view followed by the source decision. -/
private theorem directDecide_eq {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    directDecide V codec stmt proof =
      (wordView codec stmt proof >>= fun view =>
        liftAmbientHybrid codec (V.verify stmt view.val).run) := by
  simp only [directDecide, saltedDirectDecide, Interactive.Verifier.fiatShamir, OptionT.run_mk,
    liftComp_bind,
    liftDirect, simulateQ_bind, wordView, wordViewProgram, liftWord, simulateQ_map,
    bind_map_left]
  congr 1
  · simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    intro q
    simp only [QueryImpl.apply_compose, QueryImpl.restrictRight_apply, QueryImpl.id'_apply,
      simulateQ_spec_query]
    exact simulateQ_spec_query _ (Sum.inr (Sum.inr q))
  · funext x
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose, liftAmbientHybrid,
      prependSaltVerifier]
    congr 1

/-- The source decision in the hybrid interface, paired with the statement. -/
def decideHybrid {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol)
    (view : TranscriptAt plainRoles protocol proof.2) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) (Option (StmtIn × StmtOut)) :=
  liftAmbientHybrid codec
    ((fun verdict => verdict.map (stmt, ·)) <$> (V.verify stmt view.val).run)

/-- The DSFS soundness program in the hybrid interface: the adversary, the sponge view, and the
source decision. -/
theorem liftPublic_dsfsSoundnessCore {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    liftPublic (δ := δ) (codec := codec) (dsfsSoundnessCore V codec adv) =
      (liftPublic adv.nargProgram >>= fun x =>
        spongeView codec x.1 x.2.1 >>= decideHybrid V codec x.1 x.2.1) := by
  unfold dsfsSoundnessCore
  rw [liftPublic, simulateQ_bind]
  refine bind_congr fun x => ?_
  rcases x with ⟨stmt, proof, out⟩
  have h := liftPublic_duplexSpongeFiatShamir_verify (δ := δ) V codec stmt proof
  simp only [liftPublic] at h
  simp only [simulateQ_bind, simulateQ_pure, h, bind_assoc]
  refine bind_congr fun view => ?_
  simp only [decideHybrid, liftAmbientHybrid, map_eq_bind_pure_comp, Function.comp_def,
    simulateQ_bind, simulateQ_pure]

omit [SpongeUnit U] in
/-- The direct soundness program: the adversary, the word view, and the source decision. -/
private theorem wordDirectProgram_eq {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    wordDirectProgram V codec adv =
      (liftPublic adv.nargProgram >>= fun x =>
        wordView codec x.1 x.2.1 >>= decideHybrid V codec x.1 x.2.1) := by
  unfold wordDirectProgram
  refine bind_congr fun x => ?_
  rcases x with ⟨stmt, proof, out⟩
  simp only [directDecide_eq, bind_assoc]
  refine bind_congr fun view => ?_
  simp only [decideHybrid, liftAmbientHybrid, map_eq_bind_pure_comp, Function.comp_def,
    simulateQ_bind, simulateQ_pure]

end Views

/-! ## The views in the word game -/

section Game

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- An ambient program runs on the ambient state alone. -/
theorem run_liftAmbientHybrid {α β : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (program : OracleComp ambient β) (s : α × WordState StmtIn U δ codec) :
    (simulateQ (wordGameImpl codec ambientImpl sampler) (liftAmbientHybrid codec program)).run s =
      (fun y => (y.1, (y.2, s.2))) <$> (simulateQ ambientImpl program).run s.1 := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp [liftAmbientHybrid]
  | query_bind q next ih =>
    have hstep : liftAmbientHybrid (StmtIn := StmtIn) (δ := δ) codec
        (liftM (ambient.query q) >>= next) =
        (liftM ((hybridSpec ambient StmtIn U δ codec).query (.inr (.inl q))) >>= fun u =>
          liftAmbientHybrid codec (next u)) := by
      simp only [liftAmbientHybrid, simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [hstep, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    simp only [ih]
    simp [wordGameImpl]

/-- A sponge program runs on the simulator state alone. -/
theorem run_liftSponge {α β : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (program : OracleComp (duplexSpongeOracle StmtIn U) β)
    (s : α × WordState StmtIn U δ codec) :
    (simulateQ (wordGameImpl codec ambientImpl sampler) (liftSponge codec program)).run s =
      (fun y => (y.1, (s.1, y.2))) <$>
        (simulateQ (simulatorWith codec (challengeWordSource codec sampler.withCaching))
          program).run s.2 := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp [liftSponge]
  | query_bind q next ih =>
    have hstep : liftSponge (ambient := ambient) (δ := δ) codec
        (liftM ((duplexSpongeOracle StmtIn U).query q) >>= next) =
        (liftM ((hybridSpec ambient StmtIn U δ codec).query (.inr (.inr (.inl q)))) >>=
          fun u => liftSponge codec (next u)) := by
      simp only [liftSponge, simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [hstep, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    simp only [ih]
    simp [wordGameImpl]

/-- A challenge-word program runs on the word cache alone. -/
theorem run_liftWord {α β : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (program : OracleComp (challengeWordSpec StmtIn U δ codec) β)
    (s : α × WordState StmtIn U δ codec) :
    (simulateQ (wordGameImpl codec ambientImpl sampler) (liftWord codec program)).run s =
      (fun y => (y.1, (s.1, (s.2.1, y.2)))) <$>
        (simulateQ sampler.withCaching program).run s.2.2 := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp [liftWord]
  | query_bind q next ih =>
    have hstep : liftWord (ambient := ambient) codec
        (liftM ((challengeWordSpec StmtIn U δ codec).query q) >>= next) =
        (liftM ((hybridSpec ambient StmtIn U δ codec).query (.inr (.inr (.inr q)))) >>=
          fun u => liftWord codec (next u)) := by
      simp only [liftWord, simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [hstep, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    simp only [ih]
    simp [wordGameImpl]

/-- Every step of the challenge-word block source commutes with presampling and grows the
cache. -/
private theorem challengeWordSource_presample (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (q : (squeezeBlockSpec StmtIn U δ protocol + unifSpec).Domain) :
    PresampleCommutes sampler id (fun _ c => c)
        (fun c => ((challengeWordSource codec sampler.withCaching) q).run c) ∧
      CacheGrows id (fun c => ((challengeWordSource codec sampler.withCaching) q).run c) := by
  have hcoin : ∀ n : ℕ, PresampleCommutes sampler id (fun _ c => c)
      (fun c => (StateT.lift (query (spec := unifSpec) n) :
        StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp _).run c) ∧
      CacheGrows id (fun c => (StateT.lift (query (spec := unifSpec) n) :
        StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp _).run c) := by
    intro n
    rw [run_stateLift]
    exact ⟨presampleCommutes_lift _, cacheGrows_lift _⟩
  rcases q with key | n
  · simp only [challengeWordSource]
    refine ⟨presampleCommutes_simulateQ _ ?_ ?_ _, cacheGrows_simulateQ _ ?_ _⟩
    · rintro (word | n)
      · exact presampleCommutes_withCaching word
      · exact (hcoin n).1
    · rintro (word | n)
      · exact cacheGrows_withCaching word
      · exact (hcoin n).2
    · rintro (word | n)
      · exact cacheGrows_withCaching word
      · exact (hcoin n).2
  · exact hcoin n

/-- A sponge program run by the simulator commutes with presampling the word cache and grows
it. -/
theorem spongeRun_presample (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp) {β : Type}
    (program : OracleComp (duplexSpongeOracle StmtIn U) β) :
    PresampleCommutes sampler (Prod.snd : WordState StmtIn U δ codec → _) (fun w c => (w.1, c))
        (fun w => (simulateQ (simulatorWith codec (challengeWordSource codec sampler.withCaching))
          program).run w) ∧
      CacheGrows (Prod.snd : WordState StmtIn U δ codec → _)
        (fun w => (simulateQ (simulatorWith codec (challengeWordSource codec sampler.withCaching))
          program).run w) := by
  have hstep : ∀ q, StateT.run (σ := WordState StmtIn U δ codec)
      ((simulatorWith codec (challengeWordSource codec sampler.withCaching)) q) =
        fun w => (fun r => (r.1.1, (r.1.2, r.2))) <$>
          (simulateQ (challengeWordSource codec sampler.withCaching)
            ((simulatorImpl codec q).run w.1)).run w.2 := by
    intro q
    funext w
    simp [simulatorWith, map_eq_bind_pure_comp]
  have hsource := challengeWordSource_presample codec sampler
  refine ⟨presampleCommutes_simulateQ _ (fun q => ?_) (fun q => ?_) _,
    cacheGrows_simulateQ _ (fun q => ?_) _⟩
  · rw [hstep q]
    exact presampleCommutes_prodSnd _ fun a =>
      presampleCommutes_simulateQ _ (fun q => (hsource q).1) (fun q => (hsource q).2) _
  all_goals
    rw [hstep q]
    exact cacheGrows_prodSnd _ fun a => cacheGrows_simulateQ _ (fun q => (hsource q).2) _

/-- A native sponge program commutes with presampling and preserves every previously cached
word. The source answers word queries by lazy caching and private-coin queries by lifting. -/
theorem cachedTotalRun_presample (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))
    (hword : ∀ key, source (.inl key) = sampler.withCaching key)
    (hcoin : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    {β : Type} (program : OracleComp (duplexSpongeOracle StmtIn U) β) :
    let run := fun s => (simulateQ (D2SQuery.cachedTotalImpl codec source) program).run s
    PresampleCommutes sampler Prod.snd (fun s c => (s.1, c)) run ∧
      CacheGrows Prod.snd run := by
  have hsource (q : (challengeWordSpec StmtIn U δ codec + unifSpec).Domain) :
      PresampleCommutes sampler id (fun _ c => c) (source q).run ∧
        CacheGrows id (source q).run := by
    rcases q with key | n
    · rw [hword]
      exact ⟨presampleCommutes_withCaching key, cacheGrows_withCaching key⟩
    · rw [show (source (.inr n)).run = fun c => (·, c) <$> (query (spec := unifSpec) n) from
        (congrArg StateT.run (hcoin n)).trans (run_stateLift _)]
      exact ⟨presampleCommutes_lift _, cacheGrows_lift _⟩
  have hstep (q : (duplexSpongeOracle StmtIn U).Domain) :
      PresampleCommutes sampler Prod.snd (fun s c => (s.1, c))
          ((D2SQuery.cachedTotalImpl codec source) q).run ∧
        CacheGrows Prod.snd ((D2SQuery.cachedTotalImpl codec source) q).run := by
    unfold D2SQuery.cachedTotalImpl
    exact ⟨presampleCommutes_prodSnd _ fun state =>
      presampleCommutes_simulateQ _ (fun t => (hsource t).1) (fun t => (hsource t).2)
        ((D2SQuery.totalImpl codec q).run state),
      cacheGrows_prodSnd _ fun state =>
        cacheGrows_simulateQ _ (fun t => (hsource t).2) ((D2SQuery.totalImpl codec q).run state)⟩
  exact ⟨presampleCommutes_simulateQ _ (fun q => (hstep q).1) (fun q => (hstep q).2) program,
    cacheGrows_simulateQ _ (fun q => (hstep q).2) program⟩

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Lifting a sponge-only program into a game preserves the ambient state. -/
theorem run_liftComp_sponge {α σ β : Type}
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ ProbComp))
    (program : OracleComp (duplexSpongeOracle StmtIn U) β) (s : α × σ) :
    (simulateQ (gameImpl ambientImpl spongeImpl)
      (liftComp program (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s =
    (fun z => (z.1, (s.1, z.2))) <$> (simulateQ spongeImpl program).run s.2 := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q next ih =>
    rw [liftComp_bind]
    change (simulateQ (gameImpl ambientImpl spongeImpl)
      ((query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (.inr (.inr q))) >>=
        fun a => liftComp (next a) (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, ih, _root_.map_bind]
    simp only [simulateQ_HasQuery_query, gameImpl, StateT.run_mk, bind_assoc, LawfulMonad.pure_bind]

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Lifting an ambient-only program into a game preserves the sponge state. -/
theorem run_liftComp_ambient {α σ β : Type}
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ ProbComp))
    (program : OracleComp ambient β) (s : α × σ) :
    (simulateQ (gameImpl ambientImpl spongeImpl)
      (liftComp program (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (simulateQ ambientImpl program).run s.1 := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q next ih =>
    rw [liftComp_bind]
    change (simulateQ (gameImpl ambientImpl spongeImpl)
      (query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (.inr (.inl q)) >>=
        fun a => liftComp (next a) (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s = _
    have hstep : (gameImpl ambientImpl spongeImpl (.inr (.inl q))).run s =
        (fun z => (z.1, (z.2, s.2))) <$> (ambientImpl q).run s.1 := by
      simp only [gameImpl, StateT.run_mk, map_eq_pure_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_HasQuery_query, StateT.run_bind,
      hstep, _root_.map_bind, bind_map_left]
    exact bind_congr fun z => ih z.1 (z.2, s.2)

/-- The word game preserves an invariant of its simulator state and word cache when the sponge
and word steps preserve it. -/
private theorem wordGameImpl_preservesInv {α : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (inv : WordState StmtIn U δ codec → Prop)
    (hSponge : ∀ q w, inv w → ∀ z ∈ support ((simulatorWith codec
      (challengeWordSource codec sampler.withCaching) q).run w), inv z.2)
    (hWord : ∀ key (w : WordState StmtIn U δ codec), inv w →
      ∀ z ∈ support ((sampler.withCaching key).run w.2), inv (w.1, z.2)) :
    QueryImpl.PreservesInv (wordGameImpl codec ambientImpl sampler) (fun s => inv s.2) := by
  rintro (n | q | q | key) s hs z hz
  · simp only [wordGameImpl, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · simp only [wordGameImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · simp only [wordGameImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hSponge q s.2 hs y hy
  · simp only [wordGameImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hWord key s.2 hs y hy

end Game

/-! ## Replacing the sponge verifier by the direct verifier -/

section Main

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- A word game of a sequenced program runs the prefix, then the continuation. -/
private theorem playWordGame_bind {α β : Type} (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (first : OracleComp (hybridSpec ambient StmtIn U δ codec) α)
    (next : α → OracleComp (hybridSpec ambient StmtIn U δ codec) β) :
    playWordGame codec world sampler (first >>= next) =
      (world.init >>= fun a =>
        (simulateQ (wordGameImpl codec world.impl sampler) first).run (a, ({}, ∅)) >>= fun y =>
          (fun r => (r.1, r.2.2)) <$>
            (simulateQ (wordGameImpl codec world.impl sampler) (next y.1)).run y.2) := by
  simp [playWordGame, simulateQ_bind, StateT.run_bind, bind_assoc, map_eq_bind_pure_comp]

/-- From any state, the event of the DSFS decision on a collision-free table is bounded by the
event of the direct decision, when the two views agree on collision-free tables. -/
private theorem prEvent_spongeView_le_wordView {StmtOut : Type} (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (event : Option (StmtIn × StmtOut) → Prop) (stmt : StmtIn) (proof : Proof U δ protocol)
    (s : world.State × WordState StmtIn U δ codec)
    (hCouple : ∀ z ∈ support ((simulateQ (wordGameImpl codec world.impl sampler) (do
          let vD ← spongeView codec stmt proof
          let vW ← wordView codec stmt proof
          pure (vD, vW))).run s),
        z.2.2.1.table.CollisionFree → z.1.1 = z.1.2) :
    Pr{let z ← (simulateQ (wordGameImpl codec world.impl sampler)
        (spongeView codec stmt proof >>= decideHybrid V codec stmt proof)).run s}[
          event z.1 ∧ z.2.2.1.table.CollisionFree] ≤
      Pr{let z ← (simulateQ (wordGameImpl codec world.impl sampler)
        (wordView codec stmt proof >>= decideHybrid V codec stmt proof)).run s}[event z.1] := by
  set impl := wordGameImpl codec world.impl sampler with himpl
  set runAmb : TranscriptAt plainRoles protocol proof.2 → world.State →
      ProbComp (Option (StmtIn × StmtOut) × world.State) := fun v a =>
    (simulateQ world.impl
      ((fun verdict => verdict.map (stmt, ·)) <$> (V.verify stmt v.val).run)).run a
  have hdec : ∀ v t, (simulateQ impl (decideHybrid V codec stmt proof v)).run t =
      (fun y => (y.1, (y.2, t.2))) <$> runAmb v t.1 := fun v t =>
    run_liftAmbientHybrid codec world.impl sampler _ t
  -- Insert the word view after the sponge view.
  refine le_trans (b := prEvent ((simulateQ impl (spongeView codec stmt proof)).run s >>= fun y =>
      (simulateQ impl (wordView codec stmt proof)).run y.2 >>= fun y' =>
        (fun x => event x.1) <$> runAmb y'.1 y'.2.1)) ?_ (le_of_eq ?_)
  · rw [simulateQ_bind, StateT.run_bind, _root_.map_bind]
    refine prEvent_bind_mono_of_support _ _ _ fun y hy => ?_
    rw [hdec, Functor.map_map]
    by_cases hcf : y.2.2.1.table.CollisionFree
    · have hword : ∀ y' ∈ support ((simulateQ impl (wordView codec stmt proof)).run y.2),
          y'.1 = y.1 ∧ y'.2.1 = y.2.1 := by
        intro y' hy'
        have hy'' := hy'
        rw [wordView, run_liftWord, _root_.support_map] at hy''
        obtain ⟨r, hr, rfl⟩ := hy''
        refine ⟨(hCouple ((y.1, r.1), (y.2.1, (y.2.2.1, r.2))) ?_ hcf).symm, rfl⟩
        simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
        refine ⟨y, hy, (r.1, (y.2.1, (y.2.2.1, r.2))), ?_, rfl⟩
        rw [wordView, run_liftWord, _root_.support_map]
        exact ⟨r, hr, rfl⟩
      rw [prEvent_bind_congr_of_support _ _ (fun _ => (fun x => event x.1) <$> runAmb y.1 y.2.1)
        fun y' hy' => by rw [(hword y' hy').1, (hword y' hy').2], OracleComp.prEvent_bind_const]
      exact prEvent_mono _ _ _ fun x h => h.1
    · rw [(prEvent_eq_zero_iff _ _).2 fun x _ h => hcf h.2]
      exact zero_le
  -- Remove the sponge view: the word cache is lazily sampled.
  · rw [simulateQ_bind, StateT.run_bind, _root_.map_bind]
    simp only [hdec, Functor.map_map]
    simp only [himpl, spongeView, wordView, run_liftSponge, run_liftWord, bind_map_left]
    have hsponge := spongeRun_presample codec sampler (Prod.fst <$> simulateQ forwardSpongeToFull
      (completeFromStart protocol codec stmt proof.1 proof.2))
    have h := evalDistEq_prefix_withCaching (put := fun (w : WordState StmtIn U δ codec) c =>
        (w.1, c)) _ hsponge.1 hsponge.2
      (fun _ _ => rfl) (wordViewProgram codec stmt proof)
      (fun v => (fun x => event x.1) <$> runAmb v s.1) s.2
    have h' := h.prEvent_eq id
    simpa only [← _root_.map_bind, prEvent_map, Function.comp_def, id, bind_assoc] using h'

/-- **Direct-verifier hop.** In the word game, the DSFS verifier may be replaced by the direct
verifier at the cost of a sponge-table collision, given the deterministic coupling `hCouple`: from
every state satisfying an invariant of the word game, the sponge view and the word view agree
whenever the final table is collision-free. -/
theorem prEvent_wordGame_le_direct {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop)
    (inv : WordState StmtIn U δ codec → Prop) (hInit : inv ({}, ∅))
    (hSponge : ∀ q w, inv w → ∀ z ∈ support ((simulatorWith codec
      (challengeWordSource codec sampler.withCaching) q).run w), inv z.2)
    (hWord : ∀ key (w : WordState StmtIn U δ codec), inv w →
      ∀ z ∈ support ((sampler.withCaching key).run w.2), inv (w.1, z.2))
    (hCouple : ∀ (s : world.State × WordState StmtIn U δ codec) (stmt : StmtIn)
      (proof : Proof U δ protocol), inv s.2 →
      ∀ z ∈ support ((simulateQ (wordGameImpl codec world.impl sampler) (do
          let vD ← spongeView codec stmt proof
          let vW ← wordView codec stmt proof
          pure (vD, vW))).run s),
        z.2.2.1.table.CollisionFree → z.1.1 = z.1.2) :
    Pr{let z ← playWordGame codec world sampler (liftPublic (dsfsSoundnessCore V codec adv))}[
        event z.1 ∨ ¬ z.2.1.table.CollisionFree] ≤
      Pr{let z ← playWordGame codec world sampler (liftPublic (dsfsSoundnessCore V codec adv))}[
        ¬ z.2.1.table.CollisionFree] +
      Pr{let z ← playWordGame codec world sampler (wordDirectProgram V codec adv)}[
        event z.1] := by
  refine (prEvent_mono _ _ (fun z => ¬ z.2.1.table.CollisionFree ∨
    (event z.1 ∧ z.2.1.table.CollisionFree)) fun z h => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add_right ?_ _))
  · by_cases hc : z.2.1.table.CollisionFree
    · exact Or.inr ⟨h.resolve_right (not_not.2 hc), hc⟩
    · exact Or.inl hc
  rw [liftPublic_dsfsSoundnessCore, wordDirectProgram_eq, playWordGame_bind, playWordGame_bind]
  simp only [_root_.map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun y hy => ?_
  have hinv : inv y.2.2 := simulateQ_run_preservesInv _ _
    (wordGameImpl_preservesInv codec world.impl sampler inv hSponge hWord) _ _ hInit y hy
  simp only [Functor.map_map]
  exact prEvent_spongeView_le_wordView codec world sampler V event _ _ y.2
    (hCouple y.2 _ _ hinv)

end Main

end Interactive.DuplexSponge
