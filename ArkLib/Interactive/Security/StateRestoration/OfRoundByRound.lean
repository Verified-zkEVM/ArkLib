/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.StateRestoration.PlainTable
public import ArkLib.Interactive.Security.StateRestoration.PlainCost
public import ArkLib.Interactive.Security.StateRestoration.PlainTrace
public import ArkLib.Interactive.Security.StateRestoration.CachedBound

/-!
# Round-by-round soundness implies state-restoration soundness

For the IP state-restoration games of [ChiesaYogev2024, v1.2, Definitions 13.2.1–13.2.3] and
[CO25, Definitions 3.12–3.14], the prover chooses its input after querying the oracle.
A challenge key identifies the input and the preceding prover messages. The answer table
supplies the preceding challenges. Resampling the key leaves that history unchanged.

The error bound adds the supremum of the completion path sums to `Q` times the supremum of
the node errors. With at most `k` challenges per path and node errors at most `e`, the error
is at most `(Q + k) * e`. The fixed-round case gives the bounds of
[ChiesaYogev2024, v1.2, Theorems 31.2.1 and 31.3.1] with `t = Q`. The round-by-round
argument used here is from [CCHLRRW19]. When backward extraction depends only on the statement
and prover messages, the deterministic extractor has the prover-message form of
[ChiesaYogev2024, v1.2, Construction 31.3.2].
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Path protocol
    → Type}
  {V : Verifier ambient protocol StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {inputRelation : PromiseRelation StmtIn} {outputRelation : PromiseRelation.Family (Path protocol)
    StmtOut}
  {Out WitOut : StmtIn → Path protocol → Type}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {Q k : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop} [DecidablePred counts]

local notation "RunOutcome" => SROutcome ambient StmtIn protocol Out StmtOut
local notation "bound" => Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path,
    ε c

/-- An event in the state-restoration game has probability at most `Q` times the supremum
of the node errors plus the supremum of their sums along completion paths. In each supported
fixed-table run satisfying the event, the completed transcript must contain a bad challenge.
The corresponding node error bounds its bad-answer probability under uniform resampling. -/
theorem srGame_prEvent_le_of_bad_entries (adv : SRProver ambient StmtIn protocol Out)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hq : IsQueryBoundP adv counts Q)
    (event : RunOutcome → Prop) (bad : StmtIn × ChallengeNode plainRoles protocol → PlainTable
      StmtIn protocol → Prop)
    (hbad : ∀ key table,
      Pr{let u ← $ᵗ keyedChallengeSpec StmtIn protocol key}[bad key (Function.update table key u)]
        ≤ ε key.2)
    (htrace : ∀ (obs : RunOutcome) (table : PlainTable StmtIn protocol),
      (∀ entry ∈ obs.view.1.challengeEntries, table (obs.stmt, entry.1) = entry.2) →
      (∀ t, obs.verdict = some t → V.validAcceptance world.impl obs.stmt obs.view.1
        (· = cast (congrArg StmtOut obs.view.2.symm) t)) →
      event obs → ∃ entry ∈ obs.view.1.challengeEntries, bad (obs.stmt, entry.1) table) :
    Pr{let obs ← (world.prod (.cached _)).experiment (srGame V adv)}[event obs] ≤ bound := by
  let p : OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) RunOutcome :=
    srGame V adv
  let error : StmtIn × ChallengeNode plainRoles protocol → ℝ≥0∞ := fun key => ε key.2
  let costModel : CostModel (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) ℝ≥0∞ :=
    ⟨srQueryWeight ε⟩
  have hcost : WorstCaseCostBound p costModel bound := srGame_worstCaseCostBound V adv hcounts hq ε
  refine StatefulOracle.prEvent_cached_le_of_bad_queries
    (keyed := keyedChallengeSpec StmtIn protocol) world p error bound hcost event bad hbad ?_
  intro st table z hz he
  have agrees := StatefulOracle.fixedTable_agrees (keyed := keyedChallengeSpec StmtIn protocol)
    world table p st z hz
  let so : QueryImpl (keyedChallengeSpec StmtIn protocol) ProbComp := (QueryImpl.ofFn
    table).liftTarget ProbComp
  obtain ⟨hits, accepts⟩ := srGame_cache_hits_and_verdict V world so adv (st, ∅) z hz
  obtain ⟨entry, hm, hb⟩ := htrace z.1 table (fun a ha => agrees (hits a ha)) accepts he
  exact ⟨_, by rw [hits entry hm]; exact Option.some_ne_none _, hb⟩

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)] in
private theorem validAcceptance_of_verdict {stmt : StmtIn} {path : Path protocol} (view : PlainView
    protocol path)
    {t : StmtOut path} {P : (path' : Path protocol) → StmtOut path' → Prop}
    (h : V.validAcceptance world.impl stmt view.1 (· = cast (congrArg StmtOut view.2.symm) t))
    (ht : P path t) : V.validAcceptance world.impl stmt view.1 (P view.1.path) := by
  obtain ⟨tr, rfl⟩ := view
  obtain ⟨st, t', final, hv, rfl⟩ := (V.validAcceptance_iff_support ..).mp h
  exact (V.validAcceptance_iff_support ..).mpr ⟨st, _, final, hv, ht⟩

/-- A round-by-round sound verifier has state-restoration soundness error at most `Q` times
the supremum of the node errors plus the supremum of their sums along completion paths.
The budget `Q` counts every keyed query. The prover may choose its input after querying
the cache. -/
theorem Verifier.srSoundness_of_rbrSoundness
    (h : V.rbrSoundness world.impl inputRelation outputRelation (challengeQueryImpl plainRoles
      protocol) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srSoundness world counts inputRelation outputRelation Q bound := by
  obtain ⟨F, bounded⟩ := h
  intro Out adv
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace (SROutcome ambient StmtIn protocol Out StmtOut) := ⊤
  let accepts (obs : SROutcome ambient StmtIn protocol Out StmtOut) :=
    ∃ t, obs.verdict = some t ∧ (outputRelation obs.path).language t
  let event (z : StmtIn × SROutcome ambient StmtIn protocol Out StmtOut) :=
    inputRelation.admissible z.1 ∧ ¬ inputRelation.language z.1 ∧ accepts z.2
  have hm : MeasurableSet {z | event z} :=
    (measurable_fst (MeasurableSet.of_discrete (s := {x | inputRelation.admissible x}))).inter
      ((measurable_fst (MeasurableSet.of_discrete (s := {x | ¬ inputRelation.language x}))).inter
        (measurable_snd (MeasurableSet.of_discrete (s := {x | accepts x}))))
  let game := (world.prod (.cached _)).experiment (srGame V adv.val)
  let tag (obs : SROutcome ambient StmtIn protocol Out StmtOut) := (obs.stmt, obs)
  have hb : Pr{let obs ← game}[event (tag obs)] ≤ bound := by
    apply srGame_prEvent_le_of_bad_entries (V := V) (world := world) adv.val hcounts adv.property
      _ F.badPlainKey (StateFunction.badPlainKey_resample_bound bounded)
    rintro obs table hit hv ⟨ha, hf, t, ht, hlang⟩
    exact F.exists_badPlainKey table hit ha hf
      (validAcceptance_of_verdict (P := fun path' => (outputRelation path').language) obs.view
        (hv t ht) hlang)
  have hprob := (prEvent_map game tag event).le.trans hb
  rw [prEvent_eq_evalDist (tag <$> game) event (measurableSet_setOfPred.mp hm)] at hprob
  dsimp only [game] at hprob
  rw [← StatefulOracle.experiment_map] at hprob
  exact hprob

omit [DecidableEq (ChallengeNode plainRoles protocol)] [∀ q, SampleableType (challengeSpec
    plainRoles protocol
    q)] in
/-- If each node error is at most `e` and at most `k` challenge nodes lie on each path,
the state-restoration tree bound is at most `(Q + k) * e`. -/
theorem srError_le_uniform (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    bound ≤ (Q + k : ℕ) * e := by
  rw [Nat.cast_add, add_mul]
  exact add_le_add (mul_le_mul_right (iSup_le hε) _) (by
    simpa only [nsmul_eq_mul] using iSup_sum_challengeNodesOn_le_nsmul hε hcount)

/-- With node error at most `e` and at most `k` challenges per path, the SR soundness error
is at most `(Q + k) * e`. -/
theorem Verifier.srSoundness_of_rbrSoundness_uniform
    (h : V.rbrSoundness world.impl inputRelation outputRelation (challengeQueryImpl plainRoles
      protocol) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.srSoundness world counts inputRelation outputRelation Q ((Q + k : ℕ) * e) :=
  V.srSoundness_mono world counts (srSoundness_of_rbrSoundness h hcounts) le_rfl
    (srError_le_uniform hε hcount)

variable {W : StmtIn → Transcript plainRoles protocol → Type}
  {readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path}
  {relOut : (stmt : StmtIn) → (tr : Transcript plainRoles protocol) → StmtOut tr.path → W stmt tr →
    Prop}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option (StmtOut obs.path)}
  {witness : ∀ stmt path, PlainView protocol path → ∀ t, Out stmt path → Option ((outputRelation
    path).Witness t)}

local notation "KState" => KnowledgeStateFunction plainRoles protocol StmtIn W
    inputRelation.Witness inputRelation.admissible
  inputRelation.rel (fun stmt tr wit =>
    V.validAcceptance world.impl stmt tr (fun t => relOut stmt tr t wit))

/-- Decode the output witness at the completed transcript and extract the input witness
backwards along that transcript. The extractor uses the completed view and the decoded witness
without querying either oracle or reading either log. -/
def KnowledgeStateFunction.srExtractor {WitIn : StmtIn → Type} {admissible : StmtIn → Prop}
    {relIn : ∀ stmt, WitIn stmt → Prop} {validOutput : ∀ stmt tr, W stmt tr → Prop}
    (F : KnowledgeStateFunction plainRoles protocol StmtIn W WitIn admissible relIn validOutput)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr)) :
    SRExtractor ambient StmtIn protocol WitIn WitOut where
  extract stmt _ view out _ _ := OptionT.mk (pure ((decode stmt view.1
    (cast (congrArg (WitOut stmt) view.2.symm) out)).map (F.extractAlong stmt view.1)))

private theorem srKnowledgeSoundnessWith_of_agreement (F : KState)
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (E : SRExtractor ambient StmtIn protocol inputRelation.Witness WitOut)
    (answer : (obs : RunOutcome) → WitOut obs.stmt obs.path → Option (inputRelation.Witness
      obs.stmt))
    (hrun : ∀ obs out, (E.extract obs.stmt obs.path obs.view out obs.adversaryLog
      obs.verifierLog).run = pure (answer obs out))
    (agree : ∀ (obs : RunOutcome) out (w : W obs.stmt obs.view.1), inputRelation.admissible
      obs.stmt →
      let tr := obs.view.1
      decode obs.stmt tr (cast (congrArg (WitOut obs.stmt) obs.view.2.symm) out) = some w →
      V.validAcceptance world.impl obs.stmt tr (fun t => relOut obs.stmt tr t w) →
      answer obs out = some (F.extractAlong obs.stmt tr w))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundnessWith (Out := Out) world counts inputRelation outputRelation statement
      witness readWitness
      E Q bound := by
  intro adv
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
  refine ⟨V.srExtractionInterface_marginal world counts Q witness readWitness E adv, le_rfl, ?_⟩
  let J := SROutcome.outputJudgement outputRelation statement witness
  let event (z : Σ stmt, RunOutcome × Option (inputRelation.Witness stmt)) :=
    inputRelation.admissible z.1 ∧ J.valid z.2.1 ∧ ∀ wit ∈ z.2.2, ¬ inputRelation.rel z.1 wit
  have hm : MeasurableSet {z | event z} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro stmt
    change MeasurableSet {z : RunOutcome × Option (inputRelation.Witness stmt) |
      inputRelation.admissible stmt ∧ J.valid z.1 ∧ ∀ wit ∈ z.2, ¬ inputRelation.rel stmt wit}
    by_cases ha : inputRelation.admissible stmt
    · simp only [ha, true_and]
      exact (measurable_fst (MeasurableSet.of_discrete (s := {x | J.valid x}))).inter
        (measurable_snd (MeasurableSet.of_discrete
          (s := {x | ∀ wit ∈ x, ¬ inputRelation.rel stmt wit})))
    · simp [ha]
  let result (obs : RunOutcome) : Σ stmt, RunOutcome × Option (inputRelation.Witness stmt) :=
    ⟨obs.stmt, obs, obs.verdict.bind fun t =>
      (witness obs.stmt obs.path obs.view t obs.proverOut).bind fun w =>
        answer obs (readWitness obs.stmt obs.path t w)⟩
  have runEq : srExtractionGame V witness readWitness E adv.val = result <$> srGame V adv.val := by
    rw [map_eq_bind_pure_comp]
    unfold srExtractionGame
    apply bind_congr
    intro obs
    unfold SROutcome.extractWith
    cases hv : obs.verdict with
    | none => simp [result, hv]
    | some t =>
      cases hw : witness obs.stmt obs.path obs.view t obs.proverOut <;> simp [result, hv, hw, hrun]
  change 𝒟[(world.prod (.cached _)).experiment
    (srExtractionGame V witness readWitness E adv.val)] {z | event z} ≤ bound
  rw [← prEvent_eq_evalDist _ event (measurableSet_setOfPred.mp hm), runEq,
    StatefulOracle.experiment_map, prEvent_map]
  apply srGame_prEvent_le_of_bad_entries adv.val hcounts adv.property _ F.badPlainKey
    (KnowledgeStateFunction.badPlainKey_resample_bound bounded)
  rintro ⟨stmt, path, ⟨tr, rfl⟩, out, verdict, queries, checked⟩ table hit accepts failure
  obtain ⟨ha, ⟨t, ht, w, hw, related⟩, hf⟩ := failure
  cases verdict with
  | none => cases ht
  | some verdict =>
    obtain rfl := Option.some.inj ht
    change witness stmt tr.path (toPlainView protocol tr) verdict out = some w at hw
    let obs : RunOutcome := ⟨stmt, tr.path, toPlainView protocol tr, out, some verdict, queries,
      checked⟩
    let payload := readWitness stmt tr.path verdict w
    have hvalid : V.validAcceptance world.impl stmt tr (· = verdict) := accepts verdict rfl
    obtain ⟨decoded, hd, hout⟩ := hrel stmt tr verdict w ha hvalid related
    have hleaf : V.validAcceptance world.impl stmt tr (fun t => relOut stmt tr t decoded) := by
      obtain ⟨state, accepted, final, hv, heq⟩ := (V.validAcceptance_iff_support ..).mp hvalid
      exact (V.validAcceptance_iff_support ..).mpr ⟨state, accepted, final, hv,
        (congrArg (fun t => relOut stmt tr t decoded) heq).mpr hout⟩
    apply F.exists_badPlainKey table hit decoded ha hleaf
    apply hf
    change ((some verdict).bind fun t =>
      (witness stmt tr.path (toPlainView protocol tr) t out).bind fun v =>
        answer obs (readWitness stmt tr.path t v)) = some _
    simp only [Option.bind_some, hw]
    exact agree obs payload decoded ha hd hleaf

/-- The completed-view extractor for a locally bounded knowledge state function certifies
state-restoration knowledge soundness at every budget `Q`. The error bound is `Q` times the
supremum of the node errors plus the supremum of their sums along completion paths. The decoder
must preserve the output relation on supported valid acceptances of admissible inputs. -/
theorem Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness (F : KState)
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    V.srKnowledgeSoundnessWith (Out := Out) world counts inputRelation outputRelation statement
      witness readWitness
      (F.srExtractor decode) Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  refine srKnowledgeSoundnessWith_of_agreement F bounded decode hrel (F.srExtractor decode)
    (fun obs out => (decode obs.stmt obs.view.1
      (cast (congrArg (WitOut obs.stmt) obs.view.2.symm) out)).map
        (F.extractAlong obs.stmt obs.view.1)) (fun _ _ => rfl) ?_ hcounts
  intro obs out w _
  dsimp only
  intro hd _
  simp only [hd, Option.map_some]

/-- If backward extraction on supported valid acceptances of admissible inputs agrees
with `f` on the statement and prover messages, the deterministic extractor using `f`
certifies state-restoration knowledge soundness. At each budget `Q`, the error bound is
`Q` times the supremum of the node errors plus the supremum of their sums along completion paths. -/
theorem Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness_of_factors
    (F : KState) (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (f : (stmt : StmtIn) → Path protocol → Option (inputRelation.Witness stmt))
    (factors : ∀ stmt tr out w, inputRelation.admissible stmt → decode stmt tr out = some w →
      V.validAcceptance world.impl stmt tr (fun t => relOut stmt tr t w) →
      f stmt tr.path = some (F.extractAlong stmt tr w))
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    V.srKnowledgeSoundnessWith (Out := Out) world counts inputRelation outputRelation statement
      witness readWitness
      (.ofDeterministic fun stmt path _ => f stmt path) Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  refine srKnowledgeSoundnessWith_of_agreement F bounded decode hrel
    (.ofDeterministic fun stmt path _ => f stmt path)
    (fun obs _ => f obs.stmt obs.path) (fun _ _ => rfl) ?_ hcounts
  rintro ⟨stmt, _, ⟨tr, rfl⟩, _, _, _, _⟩ out w ha
  dsimp only
  intro hd hv
  exact factors stmt tr out w ha hd hv

/-- A round-by-round knowledge-sound verifier has a completed-view extractor for
state-restoration knowledge soundness when the decoder preserves the output relation on
supported valid acceptances. At budget `Q`, its error bound is `Q` times the supremum of
the node errors plus the supremum of their sums along completion paths. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation.admissible inputRelation.rel relOut
      (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness
      Q bound := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨F.srExtractor decode,
    srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness F bounded decode hrel hcounts Q⟩

/-- With at most `k` challenges on any path and error at most `e` per node, the SR knowledge
error is at most `(Q + k) * e`. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation.admissible inputRelation.rel relOut
      (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness
      Q ((Q + k : ℕ) * e) :=
  V.srKnowledgeSoundness_mono world counts
    (srKnowledgeSoundness_of_rbrKnowledgeSoundness h decode hrel hcounts) le_rfl
    (srError_le_uniform hε hcount)

end Interactive
