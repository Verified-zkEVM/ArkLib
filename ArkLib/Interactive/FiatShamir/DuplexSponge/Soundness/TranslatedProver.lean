/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifier
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.Defs

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SAlgo

/-!
# The translated Fiat–Shamir prover

The last soundness hybrid runs the DSFS adversary against the simulator, whose challenge words
come from `challengeSampler`, and then decides with the direct verifier. This game is the salted
Fiat–Shamir soundness game of the translated prover `d2sProver`.

The translated prover runs the DSFS adversary with its own copy of the simulator. It answers a
challenge-word query on a cache miss by querying the keyed Fiat–Shamir oracle at the salted
challenge node and sampling a uniform preimage of the answer. Each sponge query of the adversary
causes at most one keyed query.

The simulator recovers verifier-message keys by a finite BackTrack scan and cursor replay,
using `Codec.parse` to decode prover messages. `fsKeyedCountsWith` allows ambient oracle queries
to be included alongside keyed Fiat–Shamir queries in the prover budget. The remaining
`noncomputable` operations are classical equality of interaction-tree keys and finite decoder-fiber
enumeration. They do not select a transcript or witness by an existence test.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}

local notation "FSSpec" =>
  unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

/-- Count the keyed Fiat–Shamir queries, together with ambient queries satisfying `ambientCounts`,
but not private uniform draws. -/
def fsKeyedCountsWith (ambientCounts : ι → Prop)
    (q : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol)))) : Prop :=
  match q with
  | .inl _ => False
  | .inr (.inl a) => ambientCounts a
  | .inr (.inr _) => True

instance (ambientCounts : ι → Prop) [DecidablePred ambientCounts] :
    DecidablePred (fsKeyedCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
      (protocol := protocol) ambientCounts) :=
  fun q => match q with
  | .inl _ => isFalse id
  | .inr (.inl a) => inferInstanceAs (Decidable (ambientCounts a))
  | .inr (.inr _) => isTrue True.intro

@[simp]
theorem fsKeyedCountsWith_inl (ambientCounts : ι → Prop) (n : ℕ) :
    fsKeyedCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol)
      ambientCounts (.inl n) ↔ False := Iff.rfl

@[simp]
theorem fsKeyedCountsWith_inr_inl (ambientCounts : ι → Prop) (a : ι) :
    fsKeyedCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol)
      ambientCounts (.inr (.inl a)) ↔ ambientCounts a := Iff.rfl

@[simp]
theorem fsKeyedCountsWith_inr_inr (ambientCounts : ι → Prop)
    (k : StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol)) :
    fsKeyedCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol)
      ambientCounts (.inr (.inr k)) ↔ True := Iff.rfl

/-- Count the keyed Fiat–Shamir queries, but not private uniform draws or ambient queries. -/
abbrev fsKeyedCounts (q : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles
    (saltedProtocol U δ protocol)))) : Prop :=
  fsKeyedCountsWith (fun _ => False) q

/-- The challenge node of the salted protocol that follows the salt `salt`. -/
def saltedNode (salt : Vector U δ) (node : ChallengeNode plainRoles protocol) :
    ChallengeNode plainRoles (saltedProtocol U δ protocol) :=
  ⟨.inr ⟨salt, node.1⟩, node.2⟩

private theorem saltedNode_injective {salt salt' : Vector U δ}
    {node node' : ChallengeNode plainRoles protocol}
    (h : saltedNode salt node = saltedNode salt' node') : salt = salt' ∧ node = node' := by
  have h' := Sum.inr.inj (congrArg Subtype.val h)
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp h'
  exact ⟨rfl, Subtype.ext (eq_of_heq h'')⟩

/-- A keyed Fiat–Shamir answer at a salted challenge node, read as a challenge of the source
protocol. -/
def challengeOfKeyed (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (challenge : keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
      (key.1, saltedNode key.2.1 key.2.2)) :
    Move plainRoles (key.2.2.val.position protocol) :=
  challenge

/-- A challenge of the source protocol, read as a keyed Fiat–Shamir answer at the salted
challenge node. -/
def keyedOfChallenge (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (challenge : Move plainRoles (key.2.2.val.position protocol)) :
    keyedChallengeSpec StmtIn (saltedProtocol U δ protocol) (key.1, saltedNode key.2.1 key.2.2) :=
  challenge

/-- A challenge and an encoded word, as an answer of the challenge-word oracle. -/
def challengeWordAnswer (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (challenge : Move plainRoles (key.2.2.val.position protocol))
    (word : Vector U (codec.challengeSize key.2.2)) :
    (challengeWordSpec StmtIn U δ codec).Range key :=
  (challenge, word)

@[simp]
private theorem challengeWordAnswer_fst (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (challenge : Move plainRoles (key.2.2.val.position protocol))
    (word : Vector U (codec.challengeSize key.2.2)) :
    (challengeWordAnswer codec key challenge word).1 = challenge := rfl

/-- The challenge component of a word-oracle answer. -/
def wordChallenge (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (answer : (challengeWordSpec StmtIn U δ codec).Range key) :
    Move plainRoles (key.2.2.val.position protocol) := answer.1

@[simp] private theorem wordChallenge_challengeWordAnswer (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (c : Move plainRoles (key.2.2.val.position protocol))
    (word : Vector U (codec.challengeSize key.2.2)) :
    wordChallenge codec key (challengeWordAnswer codec key c word) = c := rfl

/-! ## Proofs and salted paths -/

/-- The DSFS transcript sending the proof of a salted path. -/
def proofTranscript
    (tr : Transcript (ProtocolSpec.narg (Path (saltedProtocol U δ protocol)))) :
    Transcript (ProtocolSpec.narg (Proof U δ protocol)) :=
  ⟨(tr.1.1, tr.1.2), ()⟩

/-- The salted Fiat–Shamir transcript sending the salted path of a DSFS proof. -/
def saltedTranscript (tr : Transcript (ProtocolSpec.narg (Proof U δ protocol))) :
    Transcript (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) :=
  ⟨saltedPath tr.1, ()⟩

/-- A family over DSFS transcripts, read on salted Fiat–Shamir transcripts. -/
abbrev saltedFamily (F : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type) :
    Transcript (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) → Type :=
  fun tr => F (proofTranscript tr)

/-! ## The concrete D2S adversary -/

section D2SAdversary

/-- Route recovered statement, salt and node keys to the salted canonical FS oracle. -/
def saltedSource : QueryImpl
    (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol))
    (OracleComp FSSpec) where
  toFun
  | .inl coin => query (spec := FSSpec) (.inl coin)
  | .inr (.inl q) => query (spec := FSSpec) (.inr (.inl q))
  | .inr (.inr key) => do
    let answer ← query (spec := FSSpec) (.inr (.inr (key.1, saltedNode key.2.1 key.2.2)))
    pure (challengeOfKeyed key answer)

variable [SpongeSize U] [SpongeUnit U] [Fintype U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)]

/-- Run the original adversary through the concrete D2S query wrapper and finite-fiber codec
bridge, then route recovered keys to salted canonical FS. -/
noncomputable def d2sProgram (codec : Codec protocol U)
    {α : Type} (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OracleComp FSSpec α := by
  classical
  exact simulateQ saltedSource (d2sAlgoTotal (δ := δ) codec program)

/-- The concrete D2S adaptive prover, including the original adversary output. Its chooser
runs `D2SAlgo`; after an abort, private random replies let that same adversary finish. -/
noncomputable def d2sProver
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    AdaptiveProver (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) StmtIn
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) (saltedFamily ProverOut) where
  State := (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩
  choose := d2sProgram codec adv.nargProgram
  prover _ state := pure ⟨saltedPath state.1, pure state.2⟩

/-- The concrete D2S program makes at most `Q` canonical FS queries when the original
program makes at most `Q` sponge queries, including branches after an abort. -/
theorem d2sProgram_isQueryBound (codec : Codec protocol U)
    {α : Type} (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {Q : Nat} (h : IsQueryBoundP program publicQueryCounts Q) :
    IsQueryBoundP (d2sProgram (δ := δ) codec program) fsKeyedCounts Q := by
  classical
  unfold d2sProgram
  have h' : IsQueryBoundP program D2SQuery.queryCounts Q := by
    exact (isQueryBoundP_congr_pred (by rintro (coin | ambientQuery | spongeQuery) <;> rfl)).mp h
  simpa only [Nat.mul_one] using (d2sAlgoTotal_isQueryBound program h').simulateQ_of_step_le
    (cost := 1)
    (fun q hq => by
      rcases q with coin | ambientQuery | key
      · simp [D2SQuery.queryCounts] at hq
      · simp [D2SQuery.queryCounts] at hq
      · change IsQueryBoundP (query (spec := FSSpec)
          (.inr (.inr (key.1, saltedNode key.2.1 key.2.2))) >>= _) fsKeyedCounts 1
        refine isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ =>
          isQueryBoundP_pure _ _ _
        simp [fsKeyedCounts])
    (fun q hq => by
      rcases q with coin | ambientQuery | key
      · simp [saltedSource, fsKeyedCounts]
      · simp [saltedSource, fsKeyedCounts]
      · simp [D2SQuery.queryCounts] at hq)

/-- Packaging the D2S program as an adaptive prover preserves its query budget. -/
theorem d2sProver_isQueryBound
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : Nat}
    (hQ : IsQueryBoundP adv.nargProgram publicQueryCounts Q) :
    IsQueryBoundP (d2sProver codec adv).nargProgram fsKeyedCounts Q := by
  unfold AdaptiveProver.nargProgram d2sProver
  refine isQueryBoundP_bind (m := 0) (d2sProgram_isQueryBound codec _ hQ) fun _ _ => ?_
  simp only [owner_plain_message, LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind,
    isQueryBoundP_map_iff]
  exact isQueryBoundP_pure _ _ _

/-- The concrete D2S program preserves the budget counting source and selected ambient queries,
including branches after an abort. -/
theorem d2sProgram_isQueryBound_withAmbient
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts] (codec : Codec protocol U)
    {α : Type} (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {Q : Nat} (h : IsQueryBoundP program (publicQueryCountsWith ambientCounts) Q) :
    IsQueryBoundP (d2sProgram (δ := δ) codec program) (fsKeyedCountsWith ambientCounts) Q := by
  classical
  unfold d2sProgram
  have h' : IsQueryBoundP program (D2SQuery.queryCountsWith ambientCounts) Q :=
    (isQueryBoundP_congr_pred (by rintro (coin | ambientQuery | spongeQuery) <;> rfl)).mp h
  simpa only [Nat.mul_one] using
    (d2sAlgoTotal_isQueryBound_withAmbient ambientCounts program h').simulateQ_of_step_le
    (cost := 1)
    (fun q hq => by
      rcases q with coin | ambientQuery | key
      · simp [D2SQuery.queryCountsWith] at hq
      · simp [saltedSource, fsKeyedCountsWith]
      · change IsQueryBoundP (query (spec := FSSpec)
          (.inr (.inr (key.1, saltedNode key.2.1 key.2.2))) >>= _)
          (fsKeyedCountsWith ambientCounts) 1
        refine isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ =>
          isQueryBoundP_pure _ _ _
        simp)
    (fun q hq => by
      rcases q with coin | ambientQuery | key
      · simp [saltedSource]
      · simp [D2SQuery.queryCountsWith] at hq
        simp [saltedSource, hq]
      · simp [D2SQuery.queryCountsWith] at hq)

/-- Packaging the D2S program as an adaptive prover preserves the budget counting source and
selected ambient queries. -/
theorem d2sProver_isQueryBound_withAmbient
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : Nat}
    (hQ : IsQueryBoundP adv.nargProgram (publicQueryCountsWith ambientCounts) Q) :
    IsQueryBoundP (d2sProver codec adv).nargProgram (fsKeyedCountsWith ambientCounts) Q := by
  unfold AdaptiveProver.nargProgram d2sProver
  refine isQueryBoundP_bind (m := 0)
    (d2sProgram_isQueryBound_withAmbient ambientCounts codec _ hQ) fun _ _ => ?_
  simp only [owner_plain_message, LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind,
    isQueryBoundP_map_iff]
  exact isQueryBoundP_pure _ _ _

end D2SAdversary

/-! ## Lifted private coins -/

/-! ## Block-oracle budgets of the simulator -/

/-! ## The translated prover -/

section Translated

variable [Fintype U]

open scoped Classical in
/-- A uniform encoded preimage of a challenge. -/
noncomputable def preimageSample (codec : Codec protocol U)
    (node : ChallengeNode plainRoles protocol)
    (challenge : Move plainRoles (node.val.position protocol)) :
    ProbComp {word // codec.decode node word = challenge} :=
  @uniformElement {word // codec.decode node word = challenge} _
    ((codec.decode_surjective node challenge).elim fun word h => ⟨⟨word, h⟩⟩)

/-- The challenge sampler draws a uniform challenge and then a uniform preimage. -/
private theorem challengeSampler_apply [∀ n, SampleableType (Vector U n)] (codec : Codec protocol U)
    [∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol))]
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :
    challengeSampler codec key = (do
      let challenge ← $ᵗ (Move plainRoles (key.2.2.val.position protocol))
      let word ← preimageSample codec key.2.2 challenge
      pure (challengeWordAnswer codec key challenge word.1)) := rfl

variable [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]

variable [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]

end Translated

/-! ## Transporting a nested simulation -/

/-- A run through `inner` and then `outer` is equal in distribution to a run through `left` when
this holds query by query, with the inner and outer states read off the state of `left`. -/
theorem run_simulateQ_run_evalDistEq_of_step {ι₀ ι₁ σL σB τ α : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    (outer : QueryImpl spec₁ (StateT τ ProbComp))
    (inner : QueryImpl spec₀ (StateT σB (OracleComp spec₁)))
    (left : QueryImpl spec₀ (StateT σL ProbComp))
    (innerState : σL → σB) (outerState : σL → τ)
    (h : ∀ t s, (simulateQ outer ((inner t).run (innerState s))).run (outerState s) =ᵈ
      (fun z => ((z.1, innerState z.2), outerState z.2)) <$> (left t).run s)
    (oa : OracleComp spec₀ α) (s : σL) :
    (simulateQ outer ((simulateQ inner oa).run (innerState s))).run (outerState s) =ᵈ
      (fun z => ((z.1, innerState z.2), outerState z.2)) <$> (simulateQ left oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, _root_.map_bind]
    refine ((h t s).bind_left _).trans ?_
    simp only [bind_map_left]
    exact EvalDistEq.bind_right _ fun (z : spec₀.Range t × σL) => ih z.1 z.2

/-! ## The keyed cache read off the word cache -/

section KeyedCache

variable {codec : Codec protocol U}

/-- The keyed Fiat–Shamir cache holding the challenges of a word cache. -/
def keyedCacheOf (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache :=
  QueryCache.ofFn fun
  | (_, ⟨.inl (), _⟩) => none
  | (stmt, ⟨.inr ⟨salt, node⟩, h⟩) => (cache (stmt, salt, ⟨node, h⟩)).map Prod.fst

private theorem keyedCacheOf_saltedNode (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :
    keyedCacheOf cache (key.1, saltedNode key.2.1 key.2.2) = (cache key).map Prod.fst := rfl

/-- The keyed cache of the empty word cache is empty. -/
theorem keyedCacheOf_empty :
    keyedCacheOf (∅ : (challengeWordSpec StmtIn U δ codec).QueryCache) = ∅ := by
  refine QueryCache.ext fun t => ?_
  rcases t with ⟨stmt, ⟨⟨⟩ | ⟨salt, node⟩, h⟩⟩ <;> rfl

/-- Caching a word answer caches its challenge in the keyed cache. -/
theorem keyedCacheOf_cacheQuery [DecidableEq StmtIn] [DecidableEq U]
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (answer : (challengeWordSpec StmtIn U δ codec).Range key) :
    keyedCacheOf (cache.cacheQuery key answer) =
      (keyedCacheOf cache).cacheQuery (key.1, saltedNode key.2.1 key.2.2)
        (keyedOfChallenge key answer.1) := by
  refine QueryCache.ext fun t => ?_
  rcases t with ⟨stmt, ⟨⟨⟩ | ⟨salt, node⟩, h⟩⟩
  · have hne : ((stmt, ⟨.inl (), h⟩) : StmtIn × ChallengeNode plainRoles
        (saltedProtocol U δ protocol)) ≠ (key.1, saltedNode key.2.1 key.2.2) := fun heq =>
      nomatch congrArg (fun k => k.2.1) heq
    simp only [QueryCache.cacheQuery, QueryCache.ofFn_apply, Function.update_of_ne hne]
    rfl
  · by_cases heq : ((stmt, salt, ⟨node, h⟩) :
        StmtIn × Vector U δ × ChallengeNode plainRoles protocol) = key
    · subst heq
      simp only [QueryCache.cacheQuery, QueryCache.ofFn_apply]
      refine (keyedCacheOf_saltedNode _ (stmt, salt, ⟨node, h⟩)).trans ?_
      simp only [QueryCache.ofFn_apply, Function.update_self]
      exact (Function.update_self (stmt, saltedNode salt ⟨node, h⟩) (some answer.1)
        (keyedCacheOf cache).toFn).symm
    · have hne : ((stmt, saltedNode salt ⟨node, h⟩) : StmtIn × ChallengeNode plainRoles
          (saltedProtocol U δ protocol)) ≠ (key.1, saltedNode key.2.1 key.2.2) := by
        intro hk
        obtain ⟨hs, hk'⟩ := Prod.mk.inj hk
        obtain ⟨h1, h2⟩ := saltedNode_injective hk'
        exact heq (by rw [hs, h1, h2])
      have hne' := Function.update_of_ne hne (some answer.1) (keyedCacheOf cache).toFn
      simp only [QueryCache.cacheQuery, QueryCache.ofFn_apply]
      refine (keyedCacheOf_saltedNode _ (stmt, salt, ⟨node, h⟩)).trans (Eq.trans ?_ hne'.symm)
      simp only [QueryCache.ofFn_apply, Function.update_of_ne heq]
      rfl

end KeyedCache

/-- Two uniform samplers of one type are equal in distribution. -/
private theorem uniformSample_evalDistEq {T : Type} (first second : SampleableType T) :
    @uniformSample T first =ᵈ @uniformSample T second := by
  simpa using @SampleableType.map_uniformSample_evalDistEq_of_bijective T T first second id
    Function.bijective_id

/-- Binds after two uniform samplers of one type are equal in distribution when the
continuations are. -/
private theorem bind_uniformSample_evalDistEq {T β : Type} (first second : SampleableType T)
    {F G : T → ProbComp β} (hFG : ∀ c, F c =ᵈ G c) :
    (@uniformSample T first >>= F) =ᵈ (@uniformSample T second >>= G) :=
  (uniformSample_evalDistEq first second).bind hFG

/-! ## The salted Fiat–Shamir game handler -/

section FSGame

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- The handler of the salted Fiat–Shamir soundness game: private coins, the ambient world and
the lazily cached keyed oracle. -/
def fsGameImpl (world : StatefulOracle unifSpec ambient) :
    QueryImpl FSSpec (StateT (world.State ×
      (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) ProbComp) :=
  (world.prod (.cached (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))).withImports.impl

variable (world : StatefulOracle unifSpec ambient)

/-- The Fiat–Shamir game answers a coin query with a private coin. -/
theorem fsGameImpl_run_coin (n : ℕ) (s : world.State ×
    (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    ((fsGameImpl world) (.inl n)).run s =
      (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _) := rfl

/-- The Fiat–Shamir game answers an ambient query from the world, keeping the keyed cache. -/
theorem fsGameImpl_run_ambient (q : ι) (a : world.State)
    (cache : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    ((fsGameImpl world) (.inr (.inl q))).run (a, cache) =
      Prod.map id (·, cache) <$> (world.impl q).run a := rfl

/-- The Fiat–Shamir game answers a keyed query from the lazily cached keyed random oracle,
keeping the world state. -/
theorem fsGameImpl_run_keyed (key : StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol))
    (a : world.State)
    (cache : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    ((fsGameImpl world) (.inr (.inr key))).run (a, cache) =
      Prod.map id (a, ·) <$>
        ((keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).randomOracle key).run cache :=
  rfl

end FSGame

/-! ## Routes into the hybrid interface -/

section Routes

variable [SpongeSize U]

/-- The route of the salted Fiat–Shamir verifier's queries into the hybrid interface, reading
keyed challenges from the word oracle. -/
def directRoute (codec : Codec protocol U) :
    QueryImpl FSSpec (OracleComp (hybridSpec ambient StmtIn U δ codec)) :=
  ⟨fun
    | .inl n => query (spec := hybridSpec ambient StmtIn U δ codec) (.inl n)
    | .inr (.inl q) => query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inl q))
    | .inr (.inr q) => simulateQ (⟨fun key =>
        query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inr (.inr key)))⟩ :
          QueryImpl _ _) (saltedKeyRoute codec q)⟩

end Routes

/-! ## The word oracle of the translated prover -/

section Equivalence

variable [Fintype U] [∀ n, SampleableType (Vector U n)] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))] [SpongeSize U]
  [SpongeUnit U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  (world : StatefulOracle unifSpec ambient)

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)] in
/-- A salted keyed query of the direct verifier reads the challenge of the word cache. -/
private theorem directRoute_keyed_run (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (s : world.State × WordState StmtIn U δ codec) :
    ((wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ directRoute codec)
          (.inr (.inr (key.1, saltedNode key.2.1 key.2.2)))).run s =
      ((((challengeSampler codec).withCaching key).run s.2.2 >>= fun a =>
          pure (a.1, (s.1, (s.2.1, a.2)))) >>= fun p =>
        pure (keyedOfChallenge key (wordChallenge codec key p.1), p.2)) := rfl

/-- A salted keyed query of the direct verifier projects to the same query of the
Fiat–Shamir game on the keyed cache of the word cache. -/
private theorem directRoute_keyed_evalDistEq (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (s : world.State × WordState StmtIn U δ codec) :
    Prod.map id (fun s => (s.1, keyedCacheOf s.2.2)) <$>
        ((wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ directRoute codec)
          (.inr (.inr (key.1, saltedNode key.2.1 key.2.2)))).run s =ᵈ
      ((fsGameImpl world) (.inr (.inr (key.1, saltedNode key.2.1 key.2.2)))).run
        (s.1, keyedCacheOf s.2.2) := by
  rw [directRoute_keyed_run, fsGameImpl_run_keyed]
  cases hW : s.2.2 key with
  | some u =>
    have hk : keyedCacheOf s.2.2 (key.1, saltedNode key.2.1 key.2.2) =
        some (keyedOfChallenge key u.1) := by
      rw [keyedCacheOf_saltedNode, hW]; rfl
    rw [QueryImpl.withCaching_run_some _ hk, QueryImpl.withCaching_run_some _ hW]
    simp only [LawfulMonad.pure_bind, LawfulApplicative.map_pure, Prod.map_apply, id_eq]
    rfl
  | none =>
    have hk : keyedCacheOf s.2.2 (key.1, saltedNode key.2.1 key.2.2) = none := by
      rw [keyedCacheOf_saltedNode, hW]; rfl
    rw [QueryImpl.withCaching_run_none _ hk, QueryImpl.withCaching_run_none _ hW,
      challengeSampler_apply, uniformSampleImpl_apply]
    simp only [bind_assoc, _root_.map_bind, LawfulMonad.pure_bind, LawfulApplicative.map_pure,
      Prod.map_apply, id_eq, keyedCacheOf_cacheQuery, challengeWordAnswer_fst,
      wordChallenge_challengeWordAnswer, Functor.map_map]
    rw [map_eq_bind_pure_comp]
    exact bind_uniformSample_evalDistEq _ _ fun c => EvalDistEq.bind_const _ _

/-- One query of the salted Fiat–Shamir verifier, routed to the word hybrid, projects to the
same query of the Fiat–Shamir game on the keyed cache of the word cache. -/
theorem directRoute_evalDistEq (codec : Codec protocol U)
    (t : (FSSpec).Domain)
    (s : world.State × WordState StmtIn U δ codec) :
    Prod.map id (fun s => (s.1, keyedCacheOf s.2.2)) <$>
        ((wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ directRoute codec) t).run s =ᵈ
      ((fsGameImpl world) t).run (s.1, keyedCacheOf s.2.2) := by
  rcases t with n | q | ⟨stmt, ⟨⟨⟩ | ⟨salt, node⟩, h⟩⟩
  · rw [fsGameImpl_run_coin]
    simp [directRoute, wordGameImpl]
  · rw [fsGameImpl_run_ambient]
    simp only [add_apply_inr, add_apply_inl, wordGameImpl, HasQuery.instOfMonadLift_query,
      directRoute, QueryImpl.compose_apply, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, LawfulFunctor.id_map, StateT.run_mk, Functor.map_map,
      Prod.map_apply, id_eq, LawfulMonad.bind_pure_comp]
    exact EvalDistEq.rfl
  · exact nomatch h
  · exact directRoute_keyed_evalDistEq world codec (stmt, salt, ⟨node, h⟩) s

end Equivalence

end Interactive.DuplexSponge
