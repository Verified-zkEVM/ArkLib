/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Alexander Hicks, Aleksei Voskresenskii
-/
module

public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
public import ArkLib.Interactive.FiatShamir.Soundness
public import ArkLib.Interactive.Security.RoundByRound.PrependMessage
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound

/-!
# Public salt in the canonical Fiat–Shamir target

The initial prover message places the salt in every subsequent challenge key. The source
verifier decides using the remaining protocol transcript.

Round-by-round soundness and round-by-round knowledge soundness of the source verifier `V`
give the corresponding state-restoration guarantees for `prependSaltVerifier V δ`. Both bounds
use the errors and paths of `V`,

`Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c`,

and reduce to `(Q + k) * e` when every node error is at most `e` and every path has at most
`k` challenges. Every keyed prover query counts toward the budget `Q`, including a query whose
key is already in the cache. The prover can choose a new salt at any query. Distinct salts
select disjoint sets of challenge keys. The game keeps the same world, cache and query budget
across salts.

For knowledge soundness, the answer table restricted to a fixed salt supplies the histories of
the source knowledge state function. Resampling a salted key restricts to resampling its source
key. An unsuccessful extraction on a valid acceptance therefore identifies a bad salted key
on the completed path.

`prependSaltSRExtractor F` drops the initial salt and runs `F.extractAlong` on the completed
suffix. It charges zero oracle queries under every decidable counting predicate. This includes
ambient queries, keyed challenges and private coins. The query model leaves the time and memory
of evaluating the knowledge state function, transcript processing, codec operations and
downstream duplex-sponge trace reconstruction outside this bound.

## Main statements

* `rbrSoundness_prependSaltVerifier` transfers round-by-round soundness.
* `srSoundness_prependSaltVerifier` and `srSoundness_prependSaltVerifier_uniform` give the
  state-restoration soundness bounds.
* `prependSaltSRExtractor_extract_run` identifies the result of the explicit extractor.
* `prependSaltSRExtractor_extract_eq_srExtractor` proves agreement with the source extractor.
* `isQueryBoundP_prependSaltSRExtractor` gives its zero-query budget.
* `srKnowledgeSoundnessWithExtractor_prependSaltVerifier` gives the state-restoration
  knowledge guarantee for this extractor.
* `srKnowledgeSoundnessWithExtractor_prependSaltVerifier_uniform` gives its uniform bound.
* `srKnowledgeSoundness_prependSaltVerifier` and
  `srKnowledgeSoundness_prependSaltVerifier_uniform` give the corresponding existential
  guarantees.

Parts of this file were produced with Codex (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp MeasureTheory
open scoped ENNReal

/-- Add a public salt as the first prover message. -/
def saltedProtocol (U : Type) (δ : Nat) (protocol : ProtocolSpec) : ProtocolSpec :=
  ProtocolSpec.message (Vector U δ) fun _ => protocol

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {StmtOut : Type}

/-- The challenge node of the salted protocol that follows the salt `salt`. -/
def saltedNode {δ : Nat} {protocol : ProtocolSpec} (salt : Vector U δ)
    (node : ChallengeNode plainRoles protocol) :
    ChallengeNode plainRoles (saltedProtocol U δ protocol) :=
  ChallengeNode.child (roles := plainRoles) (a := .message (Vector U δ))
    (next := fun _ => protocol)
    salt node

@[simp]
theorem firstMessage_saltedNode {δ : Nat} (salt : Vector U δ)
    (node : ChallengeNode plainRoles protocol) : (saltedNode salt node).firstMessage = salt :=
  rfl

@[simp]
theorem dropMessage_saltedNode {δ : Nat} (salt : Vector U δ)
    (node : ChallengeNode plainRoles protocol) : (saltedNode salt node).dropMessage = node :=
  rfl

/-- Equal salted nodes have the same salt and the same source node. -/
theorem saltedNode_inj {δ : Nat} {protocol : ProtocolSpec} {salt salt' : Vector U δ}
    {node node' : ChallengeNode plainRoles protocol} :
    saltedNode salt node = saltedNode salt' node' ↔ salt = salt' ∧ node = node' := by
  constructor
  · exact fun h => ⟨congrArg ChallengeNode.firstMessage h, congrArg ChallengeNode.dropMessage h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Run the source verifier on the suffix following the public salt. -/
def prependSaltVerifier (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (δ : Nat) :
    Interactive.Verifier ambient (saltedProtocol U δ protocol) StmtIn StmtOut where
  verify stmt tr := V.verify stmt tr.2

/-- Samplers for the challenges of the salted protocol, read off those of the protocol. -/
@[instance_reducible]
def sampleableSaltedProtocol [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {δ : Nat} (c : ChallengeNode plainRoles (saltedProtocol U δ protocol)) :
    SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c) :=
  sampleablePrependMessage (X := Vector U δ) c

section Soundness

variable {V : Interactive.Verifier ambient protocol StmtIn StmtOut} {δ : Nat}
  {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
  [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
  [∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c)]

/-- **Round-by-round soundness of the salted verifier.** Each challenge node keeps the error of
its node below the salt. The samplers of the salted protocol may be any instances. -/
theorem rbrSoundness_prependSaltVerifier
    {world : StatefulOracle unifSpec ambient} [Nonempty world.State]
    (h : V.rbrSoundness world inputLanguage outputLanguage ε) :
    (prependSaltVerifier (U := U) V δ).rbrSoundness world inputLanguage outputLanguage
      fun c => ε c.dropMessage := by
  have hv : (fun stmt tr => (prependSaltVerifier (U := U) V δ).validAcceptance world stmt tr
      outputLanguage) = fun stmt (tr : Transcript (saltedProtocol U δ protocol)) =>
        V.validAcceptance world stmt tr.2 outputLanguage := rfl
  unfold Verifier.rbrSoundness Verifier.rbrSoundnessUsing
  rw [hv]
  exact @rbrSoundness_prependMessage (Vector U δ) protocol StmtIn inputLanguage _ _
    ‹∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c)› ε h

variable [DecidableEq StmtIn]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  {world : StatefulOracle unifSpec ambient}
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol))) → Prop}
  [DecidablePred counts] {Q : ℕ}

/-- **State-restoration soundness of the salted verifier from round-by-round soundness.** The
error is that of `V` on the protocol without the salt. Every keyed prover query counts toward the
budget `Q` (`hcounts`). -/
theorem srSoundness_prependSaltVerifier [Nonempty world.State]
    (h : V.rbrSoundness world inputLanguage outputLanguage ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (prependSaltVerifier (U := U) V δ).srSoundness world counts inputLanguage outputLanguage Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) :=
  (prependSaltVerifier (U := U) V δ).srSoundness_mono world counts
    (Verifier.srSoundness_of_rbrSoundness (rbrSoundness_prependSaltVerifier h) hcounts) le_rfl
    (srError_dropMessage_le Q ε)

/-- With node errors at most `e` and at most `k` challenges on each path, the error of
`srSoundness_prependSaltVerifier` is at most `(Q + k) * e`. -/
theorem srSoundness_prependSaltVerifier_uniform [Nonempty world.State] {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world inputLanguage outputLanguage ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    (prependSaltVerifier (U := U) V δ).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * e) :=
  (prependSaltVerifier (U := U) V δ).srSoundness_mono world counts
    (srSoundness_prependSaltVerifier h hcounts) le_rfl (srError_le_uniform hε hcount)

end Soundness

section Extractor

variable {δ : Nat} {WitIn DecodedWit : Type}
  {relIn : StmtIn → WitIn → Prop}
  {validOutput : StmtIn → Transcript protocol → DecodedWit → Prop}

/-- Remove the initial salt from a completed view, retaining the path of the suffix. -/
def dropSaltView {path : Path (saltedProtocol U δ protocol)}
    (view : TranscriptAt plainRoles (saltedProtocol U δ protocol) path) :
    TranscriptAt plainRoles protocol path.2 :=
  ⟨view.val.2, by
    obtain ⟨⟨salt, tr⟩, rfl⟩ := view
    rfl⟩

/-- The state-restoration extractor for a single initial salt. It discards the salt and runs
backward extraction on the completed source transcript, starting from the decoded output
witness. Both query logs are ignored.

The extractor charges zero oracle operations. Its query bound excludes the running time and
memory of `F.extractAlong`, transcript processing, and the subsequent trace reconstruction and
private-coin word completion performed by `d2sExtractor`. -/
def prependSaltSRExtractor
    (F : KnowledgeStateFunction plainRoles protocol StmtIn (fun _ _ => DecodedWit)
      (fun _ => WitIn) relIn validOutput) :
    SRExtractor ambient StmtIn (saltedProtocol U δ protocol) WitIn DecodedWit where
  extract stmt _ view out _ _ :=
    OptionT.mk (pure (F.extractAlong stmt view.val.2 out))

variable {Out : StmtIn → Path (saltedProtocol U δ protocol) → Type}

/-- The result of the salted extractor is exactly backward extraction on the suffix. -/
@[simp]
theorem prependSaltSRExtractor_extract_run
    (F : KnowledgeStateFunction plainRoles protocol StmtIn (fun _ _ => DecodedWit)
      (fun _ => WitIn) relIn validOutput)
    (obs : SROutcome ambient StmtIn (saltedProtocol U δ protocol) Out StmtOut)
    (out : DecodedWit) :
    ((prependSaltSRExtractor (ambient := ambient) (U := U) (δ := δ) F).extract
      obs.stmt obs.path obs.view out obs.adversaryLog obs.verifierLog).run =
      pure (F.extractAlong obs.stmt obs.view.val.2 out) :=
  rfl

/-- The salted extractor and the source state-restoration extractor return the same optional
witness in their respective oracle specifications, independently of the source logs. -/
theorem prependSaltSRExtractor_extract_eq_srExtractor
    (F : KnowledgeStateFunction plainRoles protocol StmtIn (fun _ _ => DecodedWit)
      (fun _ => WitIn) relIn validOutput)
    (obs : SROutcome ambient StmtIn (saltedProtocol U δ protocol) Out StmtOut)
    (out : DecodedWit) (advLog verLog) :
    ((prependSaltSRExtractor (ambient := ambient) (U := U) (δ := δ) F).extract
      obs.stmt obs.path obs.view out obs.adversaryLog obs.verifierLog).run =
      pure (F.extractAlong obs.stmt obs.view.val.2 out) ∧
    ((F.srExtractor (ambient := ambient)).extract
      obs.stmt obs.path.2 (dropSaltView obs.view) out advLog verLog).run =
      pure (F.extractAlong obs.stmt obs.view.val.2 out) :=
  ⟨rfl, rfl⟩

/-- The salted state-restoration extractor charges zero queries under every decidable
query-counting predicate, including the predicate that counts every operation. -/
theorem isQueryBoundP_prependSaltSRExtractor
    (F : KnowledgeStateFunction plainRoles protocol StmtIn (fun _ _ => DecodedWit)
      (fun _ => WitIn) relIn validOutput)
    (obs : SROutcome ambient StmtIn (saltedProtocol U δ protocol) Out StmtOut)
    (out : DecodedWit)
    (p : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol))) → Prop)
    [DecidablePred p] :
    ((prependSaltSRExtractor (ambient := ambient) (U := U) (δ := δ) F).extract
      obs.stmt obs.path obs.view out obs.adversaryLog obs.verifierLog).run.IsQueryBoundP p 0 := by
  rw [prependSaltSRExtractor_extract_run]
  simp

end Extractor

section AnswerTables

variable {δ : Nat}

/-- A total assignment of answers to statement-indexed challenge keys. -/
private abbrev SaltAnswerTable (A : Type) (p : ProtocolSpec) :=
  (key : A × ChallengeNode plainRoles p) → challengeSpec plainRoles p key.2

/-- Restrict a salted answer table to the keys belonging to one fixed salt. -/
private def restrictSaltTable (salt : Vector U δ)
    (table : SaltAnswerTable StmtIn (saltedProtocol U δ protocol)) :
    SaltAnswerTable StmtIn protocol :=
  fun key => table (key.1, saltedNode salt key.2)

/-- Restriction along an injection commutes with an update at an embedded key. -/
private theorem update_comp_injective {A B : Type} {β : B → Type}
    [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f)
    (table : (b : B) → β b) (a : A) (x : β (f a)) :
    (fun k => Function.update table (f a) x (f k)) =
      Function.update (fun k => table (f k)) a x := by
  funext k
  by_cases hk : k = a
  · subst k
    simp
  · rw [Function.update_of_ne (hf.ne hk), Function.update_of_ne hk]

/-- Restricting after an update at the chosen salt amounts to updating the source table. -/
private theorem restrictSaltTable_update
    [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    (salt : Vector U δ)
    (table : SaltAnswerTable StmtIn (saltedProtocol U δ protocol))
    (stmt : StmtIn) (c : ChallengeNode plainRoles protocol)
    (x : challengeSpec plainRoles protocol c) :
    restrictSaltTable salt (Function.update table (stmt, saltedNode salt c) x) =
      Function.update (restrictSaltTable salt table) (stmt, c) x := by
  let f : StmtIn × ChallengeNode plainRoles protocol →
      StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol) :=
    fun key => (key.1, saltedNode salt key.2)
  have hf : Function.Injective f := by
    intro k k' h
    exact congrArg
      (fun z : StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol) =>
        (z.1, z.2.dropMessage)) h
  exact update_comp_injective f hf table (stmt, c) x

/-- Evaluate a source bad-key predicate in the part of the answer table selected by the
salt of the key. -/
private def badBelowSalt
    (bad : SaltAnswerTable StmtIn protocol → StmtIn × ChallengeNode plainRoles protocol → Prop)
    (table : SaltAnswerTable StmtIn (saltedProtocol U δ protocol))
    (key : StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol)) : Prop :=
  bad (restrictSaltTable key.2.firstMessage table) (key.1, key.2.dropMessage)

/-- Resampling a salted key has the source bad-event probability at its underlying challenge.
The two uniform samplers may use different implementations. -/
private theorem badBelowSalt_resample_bound
    [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [src : ∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    [dst : ∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c)]
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (bad : SaltAnswerTable StmtIn protocol → StmtIn × ChallengeNode plainRoles protocol → Prop)
    (h : ∀ (table : SaltAnswerTable StmtIn protocol)
      (key : StmtIn × ChallengeNode plainRoles protocol),
      Pr{let x ← $ᵗ (challengeSpec plainRoles protocol key.2)}[bad (Function.update table key x)
        key] ≤ ε key.2)
    (table : SaltAnswerTable StmtIn (saltedProtocol U δ protocol))
    (key : StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol)) :
    Pr{let x ← $ᵗ (challengeSpec plainRoles (saltedProtocol U δ protocol)
      key.2)}[badBelowSalt bad (Function.update table key x) key] ≤ ε key.2.dropMessage := by
  obtain ⟨stmt, node⟩ := key
  obtain ⟨salt, c, rfl⟩ :
      ∃ (salt : Vector U δ) (c : ChallengeNode plainRoles protocol),
        saltedNode salt c = node :=
    ⟨node.firstMessage, node.dropMessage, ChallengeNode.child_firstMessage_dropMessage node⟩
  let P (x : challengeSpec plainRoles protocol c) :=
    bad (Function.update (restrictSaltTable salt table) (stmt, c) x) (stmt, c)
  let R (x : challengeSpec plainRoles (saltedProtocol U δ protocol) (saltedNode salt c)) :=
    bad (restrictSaltTable salt (Function.update table (stmt, saltedNode salt c) x))
      (stmt, c)
  have heq : R = fun x => P x := by
    funext x
    exact congrArg (fun t => bad t (stmt, c))
      (restrictSaltTable_update salt table stmt c x)
  refine le_of_eq_of_le ?_ (h (restrictSaltTable salt table) (stmt, c))
  refine Eq.trans ?_ (@prEvent_uniformSample_cast _ _ (dst (saltedNode salt c)) (src c) rfl P)
  exact congrArg
    (fun E : challengeSpec plainRoles (saltedProtocol U δ protocol) (saltedNode salt c) → Prop =>
      Pr{let x ← $ᵗ (challengeSpec plainRoles (saltedProtocol U δ protocol)
        (saltedNode salt c))}[E x]) heq

end AnswerTables

section KnowledgeSoundness

variable {V : Interactive.Verifier ambient protocol StmtIn StmtOut} {δ : Nat}
  {world : StatefulOracle unifSpec ambient}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
  [DecidableEq StmtIn]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
  [∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol))) → Prop}
  [DecidablePred counts]
  {Out : StmtIn → Path (saltedProtocol U δ protocol) → Type}
  {WitIn DecodedWit : Type}
  {inputRelation : Set (StmtIn × WitIn)}
  {outputRelation : Set (StmtOut × DecodedWit)}
  {statement :
    (obs : SROutcome ambient StmtIn (saltedProtocol U δ protocol) Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles (saltedProtocol U δ protocol) path →
    StmtOut → Out stmt path → Option DecodedWit}

local notation "SaltOutcome" =>
  SROutcome ambient StmtIn (saltedProtocol U δ protocol) Out StmtOut

/-- **State-restoration knowledge soundness with the explicit single-salt extractor.**
Every keyed prover query counts toward `Q`, including a cache hit. The local knowledge errors
and completion-path sums are those of the source verifier. The extractor is independent of
the error function and the prover budget. -/
theorem srKnowledgeSoundnessWithExtractor_prependSaltVerifier
    (F : KnowledgeStateFunction plainRoles protocol StmtIn (fun _ _ => DecodedWit)
      (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world stmt tr {t | (t, w) ∈ outputRelation})
    (bounded : F.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWithExtractor
      (Out := Out) world counts inputRelation outputRelation statement witness
      (prependSaltSRExtractor F) Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  classical
  let W := prependSaltVerifier (U := U) V δ
  let E := prependSaltSRExtractor (ambient := ambient) (U := U) (δ := δ) F
  intro adv
  let : MeasurableSpace (StmtIn × SaltOutcome × Option WitIn) := ⊤
  refine ⟨W.srExtractionInterface_marginal world counts Q witness E adv, le_rfl, ?_⟩
  let J := SROutcome.outputJudgement statement witness
  let event (z : StmtIn × SaltOutcome × Option WitIn) :=
    J.valid outputRelation z.2.1 ∧ ∀ wit ∈ z.2.2, (z.1, wit) ∉ inputRelation
  let answer (obs : SaltOutcome) (w : DecodedWit) :=
    F.extractAlong obs.stmt obs.view.val.2 w
  let result (obs : SaltOutcome) : StmtIn × SaltOutcome × Option WitIn :=
    (obs.stmt, obs, obs.verdict.bind fun t =>
      (witness obs.stmt obs.path obs.view t obs.proverOut).bind fun w =>
        answer obs w)
  have hrun : ∀ (obs : SaltOutcome) (out : DecodedWit),
      (E.extract obs.stmt obs.path obs.view out obs.adversaryLog obs.verifierLog).run =
        pure (answer obs out) :=
    fun obs out => prependSaltSRExtractor_extract_run F obs out
  have runEq : srExtractionGame W witness E adv.val = result <$> srGame W adv.val := by
    rw [map_eq_bind_pure_comp]
    unfold srExtractionGame
    congr 1
    funext obs
    unfold SROutcome.extractWith
    cases hv : obs.verdict with
    | none => simp [result, hv]
    | some t =>
      cases hw : witness obs.stmt obs.path obs.view t obs.proverOut with
      | none => simp [result, hv, hw]
      | some w => simp [result, hv, hw, hrun]
  change 𝒟[(world.prod (.cached _)).experiment
    (srExtractionGame W witness E adv.val)] {z | event z} ≤
      Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c
  rw [← prEvent_eq_evalDist_of_discrete _ event, runEq, StatefulOracle.experiment_map,
    prEvent_map]
  refine le_trans ?_ (srError_dropMessage_le (X := Vector U δ) Q ε)
  let bad (table : SaltAnswerTable StmtIn protocol)
      (key : StmtIn × ChallengeNode plainRoles protocol) : Prop := by
    apply F.badKey
    all_goals solve_by_elim only [table, key, key.1, key.2]
  have hbad : ∀ (table : SaltAnswerTable StmtIn protocol)
      (key : StmtIn × ChallengeNode plainRoles protocol),
      Pr{let x ← $ᵗ (challengeSpec plainRoles protocol key.2)}[bad (Function.update table key x)
        key] ≤ ε key.2 := by
    intro table key
    apply KnowledgeStateFunction.badKey_resample_bound bounded
  refine srGame_prEvent_le_of_bad_entries (V := W) (world := world)
    adv.val hcounts adv.property _
    (by
      intros
      apply badBelowSalt (U := U) (δ := δ) bad
      all_goals solve_by_elim [Prod.mk])
    (by
      intros
      apply badBelowSalt_resample_bound (U := U) (δ := δ) bad hbad) ?_
  rintro ⟨stmt, path, view, out, verdict, queries, checked⟩ table hit accepts failure
  obtain ⟨⟨t, ht, w, hw, related⟩, hf⟩ := failure
  cases verdict with
  | none => cases ht
  | some verdict =>
    have he : verdict = t := Option.some.inj ht
    subst t
    change witness stmt path view verdict out = some w at hw
    have hleaf : V.validAcceptance world stmt view.val.2 {t | (t, w) ∈ outputRelation} := by
      have hv : V.validAcceptance world stmt view.val.2 {t | t = verdict} :=
        accepts verdict rfl
      obtain ⟨st, t', final, hv', he'⟩ := (V.validAcceptance_iff_support ..).mp hv
      change t' = verdict at he'
      subst t'
      exact (V.validAcceptance_iff_support ..).mpr ⟨st, _, final, hv', related⟩
    have hfail : ∀ extracted ∈ F.extractAlong stmt view.val.2 w,
        (stmt, extracted) ∉ inputRelation := by
      intro extracted hextracted hin
      refine hf extracted ?_ hin
      change ((witness stmt path view verdict out).bind fun u =>
        F.extractAlong stmt view.val.2 u) = some extracted
      rw [hw]
      exact hextracted
    obtain ⟨⟨salt, tr⟩, rfl⟩ := view
    obtain ⟨⟨c, x⟩, hc, hb⟩ := F.exists_badKey (stmt := stmt) (tr := tr)
      (table := restrictSaltTable salt table)
      (hit := by
        rintro ⟨q, y⟩ hq
        refine @hit ⟨saltedNode salt q, y⟩ ?_
        solve_by_elim only [hq, List.mem_map.mpr, Finset.mem_map.mpr,
          Finset.mem_image.mpr, Exists.intro, And.intro, Eq.refl])
      (w := w) (hv := hleaf) (hf := hfail)
    refine ⟨⟨saltedNode salt c, x⟩, ?_, hb⟩
    solve_by_elim only [hc, List.mem_map.mpr, Finset.mem_map.mpr,
      Finset.mem_image.mpr, Exists.intro, And.intro, Eq.refl]

/-- The explicit extractor achieves error `(Q + k) * e` when the source node errors are at
most `e` and the source paths contain at most `k` challenges. -/
theorem srKnowledgeSoundnessWithExtractor_prependSaltVerifier_uniform
    {k : ℕ} {e : ℝ≥0∞}
    (F : KnowledgeStateFunction plainRoles protocol StmtIn (fun _ _ => DecodedWit)
      (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world stmt tr {t | (t, w) ∈ outputRelation})
    (bounded : F.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k)
    (Q : ℕ) :
    (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWithExtractor
      (Out := Out) world counts inputRelation outputRelation statement witness
      (prependSaltSRExtractor F) Q ((Q + k : ℕ) * e) := by
  intro adv
  obtain ⟨hm, hc, hb⟩ :=
    srKnowledgeSoundnessWithExtractor_prependSaltVerifier
      (U := U) (δ := δ) (Out := Out) (statement := statement) (witness := witness)
      F bounded hcounts Q adv
  exact ⟨hm, hc, hb.trans (srError_le_uniform hε hcount)⟩

variable {Q : ℕ}

/-- **State-restoration knowledge soundness of the single-salt verifier.**
The source verifier supplies the knowledge state function. Each salted challenge retains its
source node error, and the completion-path term is bounded over source paths. -/
theorem srKnowledgeSoundness_prependSaltVerifier [Nonempty world.State]
    (h : V.rbrKnowledgeSoundness world inputRelation outputRelation ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (prependSaltVerifier (U := U) V δ).srKnowledgeSoundness
      (Out := Out) world counts inputRelation outputRelation statement witness Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨prependSaltSRExtractor F,
    srKnowledgeSoundnessWithExtractor_prependSaltVerifier F bounded hcounts Q⟩

/-- With node error at most `e` and at most `k` source challenges per path, the single-salt
state-restoration knowledge error is at most `(Q + k) * e`. -/
theorem srKnowledgeSoundness_prependSaltVerifier_uniform [Nonempty world.State]
    {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundness world inputRelation outputRelation ε)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    (prependSaltVerifier (U := U) V δ).srKnowledgeSoundness
      (Out := Out) world counts inputRelation outputRelation statement witness Q
      ((Q + k : ℕ) * e) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨prependSaltSRExtractor F,
    srKnowledgeSoundnessWithExtractor_prependSaltVerifier_uniform
      F bounded hcounts hε hcount Q⟩

end KnowledgeSoundness

end Interactive.DuplexSponge
