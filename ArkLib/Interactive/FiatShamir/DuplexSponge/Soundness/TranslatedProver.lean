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
Fiat–Shamir soundness game of a translated prover.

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

/-- Lifted private coins make no query outside the coins summand on the right. -/
private theorem isQueryBoundP_liftComp_right {κ α : Type} {spec : OracleSpec κ}
    (count : κ ⊕ ℕ → Prop) [DecidablePred count] (hcount : ∀ n, ¬ count (.inr n))
    (p : ProbComp α) : IsQueryBoundP (liftComp p (spec + unifSpec)) count 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    rw [liftComp_bind]
    refine isQueryBoundP_bind_zero _ _ ?_ ih
    rw [show liftComp (liftM (unifSpec.query n) : ProbComp _) (spec + unifSpec) =
      liftM ((spec + unifSpec).query (.inr n)) from rfl]
    simp [hcount n]

/-- Lifted private coins make no keyed Fiat–Shamir query. -/
private theorem isQueryBoundP_liftComp_fsKeyedCounts {α : Type} (p : ProbComp α) :
    IsQueryBoundP (liftComp p FSSpec) fsKeyedCounts 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    rw [liftComp_bind]
    refine isQueryBoundP_bind_zero _ _ ?_ ih
    rw [show liftComp (liftM (unifSpec.query n) : ProbComp _) FSSpec =
      liftM ((FSSpec).query (.inl n)) from rfl]
    simp [fsKeyedCounts]

/-! ## Block-oracle budgets of the simulator -/

section SimulatorBudget

variable [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]

/-- A challenge-word block makes one word query. -/
private theorem isQueryBoundP_challengeWordBlock (codec : Codec protocol U)
    (key : SqueezeKey StmtIn U δ protocol) :
    IsQueryBoundP (challengeWordBlock codec key) (fun t => t.isLeft = true) 1 := by
  unfold challengeWordBlock
  refine isQueryBoundP_bind (n := 1) (m := 0)
    ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) fun _ _ => ?_
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftComp_right _ (by simp) _)
    fun _ => isQueryBoundP_pure _ _ _

variable [DecidableEq StmtIn] [DecidableEq U]

/-- One simulator step queries the block oracle at most once. -/
private theorem isQueryBoundP_simulatorImpl (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain) (sim : SimulatorState StmtIn U δ protocol) :
    IsQueryBoundP ((simulatorImpl codec q).run sim) (fun t => t.isLeft = true) 1 := by
  have hu : ∀ n, IsQueryBoundP (simulatorUniform (StmtIn := StmtIn) (δ := δ)
      (protocol := protocol) (U := U) n) (fun t => t.isLeft = true) 0 :=
    fun n => isQueryBoundP_liftComp_right _ (by simp) _
  have hfresh : ∀ n (k : Vector U n → SimulatorSource StmtIn U δ protocol
      (CanonicalSpongeState U × SimulatorState StmtIn U δ protocol)),
      (∀ x, IsQueryBoundP (k x) (fun t => t.isLeft = true) 0) →
      IsQueryBoundP (simulatorUniform n >>= k) (fun t => t.isLeft = true) 1 :=
    fun n k hk => (isQueryBoundP_bind_zero _ _ (hu n) hk).mono (Nat.zero_le _)
  rcases q with stmt | input | output
  · simp only [simulatorImpl, simulatorHash, StateT.run_bind, StateT.run_get,
      LawfulMonad.pure_bind]
    split
    · simp
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc,
        LawfulMonad.pure_bind]
      exact (isQueryBoundP_bind_zero _ _ (hu _) fun _ => isQueryBoundP_pure _ _ _).mono
        (Nat.zero_le _)
  · simp only [simulatorImpl, simulatorForward, StateT.run_bind, StateT.run_get,
      LawfulMonad.pure_bind]
    split
    · simp
    · split
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc,
          LawfulMonad.pure_bind]
        refine isQueryBoundP_bind (n := 1) (m := 0)
          ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) fun _ _ => ?_
        exact isQueryBoundP_bind_zero _ _ (hu _) fun _ => isQueryBoundP_pure _ _ _
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc,
          LawfulMonad.pure_bind]
        exact hfresh _ _ fun _ => isQueryBoundP_pure _ _ _
  · simp only [simulatorImpl, simulatorInverse, StateT.run_bind, StateT.run_get,
      LawfulMonad.pure_bind]
    split
    · simp
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc,
        LawfulMonad.pure_bind]
      exact (isQueryBoundP_bind_zero _ _ (hu _) fun _ => isQueryBoundP_pure _ _ _).mono
        (Nat.zero_le _)

end SimulatorBudget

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

/-- The translated prover's challenge-word oracle: the challenge is the keyed Fiat–Shamir answer
at the salted challenge node, and the word is a uniform preimage of it. -/
noncomputable def translatedWord (codec : Codec protocol U) :
    QueryImpl (challengeWordSpec StmtIn U δ codec) (OracleComp FSSpec) where
  toFun key := do
    let challenge ← query (spec := FSSpec) (.inr (.inr (key.1, saltedNode key.2.1 key.2.2)))
    let word ← liftComp (preimageSample codec key.2.2 (challengeOfKeyed key challenge)) FSSpec
    pure (challengeWordAnswer codec key (challengeOfKeyed key challenge) word.1)

variable [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]

/-- One step of the translated word cache makes at most one keyed query. -/
private theorem isQueryBoundP_translatedWord_withCaching (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    IsQueryBoundP (((translatedWord (ambient := ambient) codec).withCaching key).run cache)
      fsKeyedCounts 1 := by
  cases h : cache key with
  | some u => rw [QueryImpl.withCaching_run_some _ h]; simp
  | none =>
    rw [QueryImpl.withCaching_run_none _ h, isQueryBoundP_map_iff]
    refine isQueryBoundP_bind (n := 1) (m := 0)
      ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) fun _ _ => ?_
    exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftComp_fsKeyedCounts _)
      fun _ => isQueryBoundP_pure _ _ _

variable [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]

/-- The translated prover's simulator source: blocks read from its cached word oracle. -/
noncomputable def translatedSource (codec : Codec protocol U) :
    QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec)
      (StateT (challengeWordSpec StmtIn U δ codec).QueryCache (OracleComp FSSpec)) where
  toFun
  | .inl key =>
      let coins : QueryImpl unifSpec
          (StateT (challengeWordSpec StmtIn U δ codec).QueryCache (OracleComp FSSpec)) :=
        { toFun := fun n => StateT.lift (query (spec := FSSpec) (.inl n)) }
      simulateQ ((translatedWord (StmtIn := StmtIn) (δ := δ) (ambient := ambient)
        codec).withCaching + coins) (challengeWordBlock codec key)
  | .inr n => StateT.lift (query (spec := FSSpec) (.inl n))

/-- The translated prover's handler of the DSFS adversary's queries: private coins and ambient
queries are forwarded, sponge queries go to its own simulator. -/
noncomputable def translatedImpl (codec : Codec protocol U) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (WordState StmtIn U δ codec) (OracleComp FSSpec)) where
  toFun
  | .inl n => StateT.lift (query (spec := FSSpec) (.inl n))
  | .inr (.inl q) => StateT.lift (query (spec := FSSpec) (.inr (.inl q)))
  | .inr (.inr q) => StateT.mk fun s => do
      let ((answer, sim), cache) ←
        (simulateQ (translatedSource codec) ((simulatorImpl codec q).run s.1)).run s.2
      pure (answer, (sim, cache))

/-- The translated salted Fiat–Shamir prover. Its chooser runs the whole DSFS adversary program
against its own simulator and sends the DSFS proof `(salt, path)` as a salted path. It is
noncomputable because of classical key equality and finite decoder-fiber enumeration. Key recovery
runs BackTrack and the supplied message parser. -/
noncomputable def translatedProver {ProverOut : Transcript
      (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    AdaptiveProver (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) StmtIn
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) (fun _ => Unit) where
  State := Path (saltedProtocol U δ protocol)
  choose := do
    let (z, _) ← (simulateQ (translatedImpl codec) adv.nargProgram).run ({}, ∅)
    pure (z.1, ⟨z.2.1.1, z.2.1.2⟩)
  prover _ path := pure ⟨path, pure ()⟩

/-! ## The keyed-query budget -/

/-- A block of the translated source makes at most one keyed query. -/
private theorem isQueryBoundP_translatedSource_block (codec : Codec protocol U)
    (key : SqueezeKey StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    IsQueryBoundP ((translatedSource (ambient := ambient) codec (.inl key)).run cache)
      fsKeyedCounts 1 := by
  refine IsQueryBoundP.simulateQ_run_of_step (isQueryBoundP_challengeWordBlock codec key)
    ?_ ?_ cache
  · rintro (k | n) hk s
    · exact isQueryBoundP_translatedWord_withCaching codec k s
    · simp at hk
  · rintro (k | n) hk s
    · simp at hk
    · change IsQueryBoundP ((fun u => (u, s)) <$> liftM ((FSSpec).query (.inl n))) _ _
      simp [fsKeyedCounts]

/-- One step of the translated prover's handler makes at most one keyed query, and none unless
it answers a sponge query. -/
theorem isQueryBoundP_translatedImpl (codec : Codec protocol U)
    (t : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
    (s : WordState StmtIn U δ codec) :
    IsQueryBoundP (((translatedImpl codec) t).run s) fsKeyedCounts
      (if publicQueryCounts t then 1 else 0) := by
  rcases t with n | q | q
  · change IsQueryBoundP ((fun u => (u, s)) <$> liftM ((FSSpec).query (.inl n))) _ _
    simp [fsKeyedCounts, publicQueryCounts]
  · change IsQueryBoundP ((fun u => (u, s)) <$> liftM ((FSSpec).query (.inr (.inl q)))) _ _
    simp [fsKeyedCounts, publicQueryCounts]
  · simp only [publicQueryCounts]
    change IsQueryBoundP ((simulateQ (translatedSource codec) ((simulatorImpl codec q).run s.1)).run
      s.2 >>= _) _ _
    refine isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    refine IsQueryBoundP.simulateQ_run_of_step (isQueryBoundP_simulatorImpl codec q s.1)
      ?_ ?_ s.2
    · rintro (k | n) hk c
      · exact isQueryBoundP_translatedSource_block codec k c
      · simp at hk
    · rintro (k | n) hk c
      · simp at hk
      · change IsQueryBoundP ((fun u => (u, c)) <$> liftM ((FSSpec).query (.inl n))) _ _
        simp [fsKeyedCounts]

/-- The translated prover makes at most as many keyed queries as the DSFS adversary makes sponge
queries. -/
theorem translatedProver_isQueryBound
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (translatedProver codec adv).nargProgram.IsQueryBoundP fsKeyedCounts Q := by
  have hrun := hQ.simulateQ_run_StateT_of_step (impl := translatedImpl (δ := δ) codec)
    (fun t s => isQueryBoundP_translatedImpl codec t s) ({}, ∅)
  unfold AdaptiveProver.nargProgram translatedProver
  simp only [bind_assoc, LawfulMonad.pure_bind]
  exact (isQueryBoundP_bind (m := 0) hrun fun _ _ => by simp)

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

/-- Lifted private coins leave the game state unchanged. -/
private theorem run_simulateQ_fsGameImpl_liftComp {α : Type} (p : ProbComp α)
    (s : world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    (simulateQ (fsGameImpl world) (liftComp p FSSpec)).run s = (fun x => (x, s)) <$> p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind n k ih =>
    rw [liftComp_bind, show liftComp (liftM (unifSpec.query n) : ProbComp _) FSSpec =
      liftM ((FSSpec).query (.inl n)) from rfl]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, ih]
    rw [fsGameImpl_run_coin, bind_map_left, _root_.map_bind]

/-- Private coins forwarded by the translated prover, run in the Fiat–Shamir game. -/
private theorem run_simulateQ_fsGameImpl_coin {τ : Type} (n : ℕ) (t : τ)
    (s : world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    (simulateQ (fsGameImpl world)
        ((StateT.lift (liftM ((FSSpec).query (.inl n))) :
          StateT τ (OracleComp FSSpec) _).run t)).run s =
      (fun u => ((u, t), s)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind]
  rw [fsGameImpl_run_coin]
  simp

end FSGame

/-! ## Routes into the hybrid interface -/

section Routes

variable [SpongeSize U]

/-- The route of the DSFS adversary's public queries into the hybrid interface. -/
def publicRoute (codec : Codec protocol U) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (OracleComp (hybridSpec ambient StmtIn U δ codec)) :=
  ⟨fun
    | .inl n => query (spec := hybridSpec ambient StmtIn U δ codec) (.inl n)
    | .inr (.inl q) => query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inl q))
    | .inr (.inr q) =>
        query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inr (.inl q)))⟩

/-- `liftPublic` is the simulation by `publicRoute`. -/
theorem liftPublic_eq (codec : Codec protocol U) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    liftPublic (codec := codec) (δ := δ) program = simulateQ (publicRoute codec) program := rfl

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

private theorem liftDirect_eq (codec : Codec protocol U) {α : Type}
    (program : OracleComp FSSpec α) :
    liftDirect codec program = simulateQ (directRoute codec) program := rfl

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

omit [∀ n, SampleableType (Vector U n)] [SpongeSize U] [SpongeUnit U] in
/-- One query to the translated word cache, run in the Fiat–Shamir game from the keyed cache
of its word cache, is a query to the cached challenge sampler. -/
private theorem translatedWord_withCaching_evalDistEq (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) (a : world.State) :
    (simulateQ (fsGameImpl world)
        (((translatedWord (ambient := ambient) codec).withCaching key).run cache)).run
        (a, keyedCacheOf cache) =ᵈ
      (fun z => ((z.1, z.2), (a, keyedCacheOf z.2))) <$>
        ((challengeSampler codec).withCaching key).run cache := by
  cases h : cache key with
  | some u =>
    rw [QueryImpl.withCaching_run_some _ h, QueryImpl.withCaching_run_some _ h]
    simp
  | none =>
    have hk : keyedCacheOf cache (key.1, saltedNode key.2.1 key.2.2) = none := by
      rw [keyedCacheOf_saltedNode, h]; rfl
    rw [QueryImpl.withCaching_run_none _ h, QueryImpl.withCaching_run_none _ h]
    simp only [translatedWord, challengeSampler_apply, simulateQ_map, simulateQ_bind,
      simulateQ_HasQuery_query, StateT.run_map, StateT.run_bind]
    rw [fsGameImpl_run_keyed, QueryImpl.withCaching_run_none _ hk]
    simp only [uniformSampleImpl_apply, Prod.map_apply, id_eq, run_simulateQ_fsGameImpl_liftComp,
      simulateQ_pure, StateT.run_pure, _root_.map_bind, bind_map_left,
      LawfulApplicative.map_pure, keyedCacheOf_cacheQuery, challengeWordAnswer_fst]
    exact bind_uniformSample_evalDistEq _ _ fun c => EvalDistEq.bind_right _ fun w =>
      EvalDistEq.rfl

/-- A block of the translated source, run in the Fiat–Shamir game, is a block of the cached
challenge sampler. -/
private theorem translatedSource_block_evalDistEq (codec : Codec protocol U)
    (key : SqueezeKey StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) (a : world.State) :
    (simulateQ (fsGameImpl world)
        ((translatedSource (ambient := ambient) codec (.inl key)).run cache)).run
        (a, keyedCacheOf cache) =ᵈ
      (fun z => ((z.1, z.2), (a, keyedCacheOf z.2))) <$>
        ((challengeWordSource codec (challengeSampler codec).withCaching (.inl key)).run
          cache) := by
  refine run_simulateQ_run_evalDistEq_of_step (fsGameImpl world)
    ((translatedWord (ambient := ambient) codec).withCaching +
      ({ toFun := fun n => StateT.lift (liftM ((FSSpec).query (.inl n))) } : QueryImpl unifSpec
        (StateT (challengeWordSpec StmtIn U δ codec).QueryCache (OracleComp FSSpec))))
    ((challengeSampler codec).withCaching +
      ({ toFun := fun n => StateT.lift (liftM (unifSpec.query n)) } : QueryImpl unifSpec
        (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp)))
    id (fun c => (a, keyedCacheOf c)) ?_ (challengeWordBlock codec key) cache
  rintro (k | n) c
  · exact translatedWord_withCaching_evalDistEq world codec k c a
  · change (simulateQ (fsGameImpl world)
        ((StateT.lift (liftM ((FSSpec).query (.inl n))) :
          StateT _ (OracleComp FSSpec) _).run c)).run (a, keyedCacheOf c) =ᵈ _
    rw [run_simulateQ_fsGameImpl_coin]
    simp

/-- A run of the translated source, in the Fiat–Shamir game, is a run of the cached challenge
sampler's source. -/
private theorem translatedSource_evalDistEq (codec : Codec protocol U) {β : Type}
    (program : OracleComp (squeezeBlockSpec StmtIn U δ protocol + unifSpec) β)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) (a : world.State) :
    (simulateQ (fsGameImpl world)
        ((simulateQ (translatedSource (ambient := ambient) codec) program).run cache)).run
        (a, keyedCacheOf cache) =ᵈ
      (fun z => ((z.1, z.2), (a, keyedCacheOf z.2))) <$>
        (simulateQ (challengeWordSource codec (challengeSampler codec).withCaching) program).run
          cache := by
  refine run_simulateQ_run_evalDistEq_of_step (fsGameImpl world) _ _ id
    (fun c => (a, keyedCacheOf c)) ?_ program cache
  rintro (k | n) c
  · exact translatedSource_block_evalDistEq world codec k c a
  · change (simulateQ (fsGameImpl world)
        ((StateT.lift (liftM ((FSSpec).query (.inl n))) :
          StateT _ (OracleComp FSSpec) _).run c)).run (a, keyedCacheOf c) =ᵈ _
    rw [run_simulateQ_fsGameImpl_coin]
    simp [challengeWordSource]

/-- One query of the translated prover's handler, in the Fiat–Shamir game, is the same query of
the word hybrid. -/
theorem translatedImpl_evalDistEq (codec : Codec protocol U)
    (t : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
    (s : world.State × WordState StmtIn U δ codec) :
    (simulateQ (fsGameImpl world) (((translatedImpl codec) t).run s.2)).run
        (s.1, keyedCacheOf s.2.2) =ᵈ
      (fun z => ((z.1, z.2.2), (z.2.1, keyedCacheOf z.2.2.2))) <$>
        ((wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ publicRoute codec) t).run
          s := by
  rcases t with n | q | q
  · change (simulateQ (fsGameImpl world)
        ((StateT.lift (liftM ((FSSpec).query (.inl n))) :
          StateT _ (OracleComp FSSpec) _).run s.2)).run (s.1, keyedCacheOf s.2.2) =ᵈ _
    rw [run_simulateQ_fsGameImpl_coin]
    simp [publicRoute, wordGameImpl]
  · change (simulateQ (fsGameImpl world)
        ((StateT.lift (liftM ((FSSpec).query (.inr (.inl q)))) :
          StateT _ (OracleComp FSSpec) _).run s.2)).run (s.1, keyedCacheOf s.2.2) =ᵈ _
    simp only [StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind]
    rw [fsGameImpl_run_ambient]
    simp [publicRoute, wordGameImpl]
  · change (simulateQ (fsGameImpl world)
        ((simulateQ (translatedSource codec) ((simulatorImpl codec q).run s.2.1)).run s.2.2 >>=
          fun x => pure (x.1.1, (x.1.2, x.2)))).run (s.1, keyedCacheOf s.2.2) =ᵈ _
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure]
    refine ((translatedSource_evalDistEq world codec _ s.2.2 s.1).bind_left _).trans ?_
    simp [publicRoute, wordGameImpl, simulatorWith]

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

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
/-- The translated prover's program: the adversary run through the translated handler, sending
the salted path of its proof. -/
private theorem translatedProver_nargProgram
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    (translatedProver codec adv).nargProgram =
      (simulateQ (translatedImpl codec) adv.nargProgram).run ({}, ∅) >>= fun z =>
        pure (z.1.1, ⟨⟨z.1.2.1.1, z.1.2.1.2⟩, ()⟩) := by
  simp [AdaptiveProver.nargProgram, translatedProver]

/-- The word hybrid with the challenge sampler, running the adversary and the direct
verifier, has the soundness outcome of the salted Fiat–Shamir game against the translated
prover. -/
theorem playWordGame_challenge_eq_fiatShamir {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    Prod.fst <$> playWordGame codec world (challengeSampler codec)
        (wordDirectProgram V codec adv) =ᵈ
      NARG.Verifier.soundnessProgram (prependSaltVerifier (U := U) V δ).fiatShamir
        (world.prod (.cached _)) (translatedProver codec adv) := by
  unfold NARG.Verifier.soundnessProgram
  rw [NARG.adaptiveRun_eq,
    ProtocolSpec.narg.experiment_prod (world.prod (.cached _)) (.fresh _) PUnit.unit rfl,
    ← StatefulOracle.experiment_map]
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, playWordGame, StatefulOracle.prod,
    _root_.map_bind, bind_assoc, LawfulMonad.pure_bind, LawfulApplicative.map_pure,
    StateT.run'_eq]
  refine EvalDistEq.bind_right _ fun a => ?_
  change _ =ᵈ Prod.fst <$> (simulateQ (fsGameImpl world) _).run
    (a, (∅ : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache))
  rw [← keyedCacheOf_empty (codec := codec) (StmtIn := StmtIn) (δ := δ)]
  simp only [wordDirectProgram, translatedProver_nargProgram, liftPublic_eq,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
    LawfulMonad.pure_bind, _root_.map_bind, ← QueryImpl.simulateQ_compose]
  refine EvalDistEq.trans ?_ ((run_simulateQ_run_evalDistEq_of_step (fsGameImpl world)
    (translatedImpl codec) (wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ
      publicRoute codec) (fun s => s.2) (fun s => (s.1, keyedCacheOf s.2.2))
    (translatedImpl_evalDistEq world codec) adv.nargProgram (a, ({}, ∅))).bind_left _).symm
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun z => ?_
  dsimp only
  unfold directDecide saltedDirectDecide
  rw [liftDirect_eq, ← QueryImpl.simulateQ_compose]
  have hdir := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq (α := Option StmtOut)
    (wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ directRoute codec)
    (fsGameImpl world) (fun s => (s.1, keyedCacheOf s.2.2))
    (directRoute_evalDistEq (δ := δ) (StmtIn := StmtIn) world codec)
  refine EvalDistEq.trans ?_ ((hdir _ z.2).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun w => ?_
  rw [LawfulApplicative.map_pure]
  exact EvalDistEq.rfl

end Equivalence

end Interactive.DuplexSponge
