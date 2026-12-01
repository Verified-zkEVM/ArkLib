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

The resulting bound extends the round-by-round argument of [CCHLRRW19] to restoration.
Each of the prover's queries costs at most the largest node error. Completion adds at most
the sum of the errors on its path. With uniform error `e`, the bound counts both the prover's
`Q` queries and the at most `k` challenges that completion reads.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  {V : Verifier ambient s S T} {world : StatefulOracle ambient}
  {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
  {Out WitOut : S → Path s → Type}
  {ε : ChallengeNode plainSig s → ℝ≥0∞} {Q k : ℕ} {e : ℝ≥0∞}
  [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
  [∀ q, SampleableType (challengeSpec plainSig s q)]
  {counts : ℕ ⊕ (ι ⊕ (S × ChallengeNode plainSig s)) → Prop} [DecidablePred counts]

local notation "Obs" => SROutcome ambient S s Out T
local notation "bound" => Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainSig s path, ε c

/-- Suppose each occurrence of a game event identifies a bad challenge in the completed
transcript. The node resampling bounds then bound the probability of the event. -/
theorem srGame_prEvent_le_of_bad_entries (adv : SRProver ambient S s Out)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hq : IsQueryBoundP adv counts Q)
    (event : Obs → Prop) (bad : S × ChallengeNode plainSig s → PlainTable S s → Prop)
    (hbad : ∀ key table,
      Pr{let u ← $ᵗ keyedChallengeSpec S s key}[bad key (Function.update table key u)] ≤ ε key.2)
    (htrace : ∀ (obs : Obs) (table : PlainTable S s),
      (∀ entry ∈ obs.view.1.challengeEntries, table (obs.stmt, entry.1) = entry.2) →
      (∀ t, obs.verdict = some t → V.validAcceptance world.impl obs.stmt obs.view.1
        (· = cast (congrArg T obs.view.2.symm) t)) →
      event obs → ∃ entry ∈ obs.view.1.challengeEntries, bad (obs.stmt, entry.1) table) :
    Pr{let obs ← experiment (world.prod (.cached _)) (srGame V adv)}[event obs] ≤ bound := by
  let p : OracleComp (unifSpec + (ambient + keyedChallengeSpec S s)) Obs := srGame V adv
  let error : S × ChallengeNode plainSig s → ℝ≥0∞ := fun key => ε key.2
  let costModel : CostModel (unifSpec + (ambient + keyedChallengeSpec S s)) ℝ≥0∞ :=
    ⟨srQueryWeight ε⟩
  have hcost : WorstCaseCostBound p costModel bound := srGame_worstCaseCostBound V adv hcounts hq ε
  refine world.prEvent_cached_le_of_bad_queries
    (keyed := keyedChallengeSpec S s) p error bound hcost event bad hbad ?_
  intro st table z hz he
  have agrees := world.fixedTable_agrees (keyed := keyedChallengeSpec S s) table p st z hz
  let so : QueryImpl (keyedChallengeSpec S s) ProbComp := (QueryImpl.ofFn table).liftTarget ProbComp
  obtain ⟨hits, accepts⟩ := srGame_cache_hits_and_verdict V world so adv (st, ∅) z hz
  obtain ⟨entry, hm, hb⟩ := htrace z.1 table (fun a ha => agrees (hits a ha)) accepts he
  exact ⟨_, by rw [hits entry hm]; exact Option.some_ne_none _, hb⟩

omit [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
    [∀ q, SampleableType (challengeSpec plainSig s q)] in
private theorem validAcceptance_of_verdict {stmt : S} {path : Path s} (view : PlainView s path)
    {t : T path} {P : (p : Path s) → T p → Prop}
    (h : V.validAcceptance world.impl stmt view.1 (· = cast (congrArg T view.2.symm) t))
    (ht : P path t) : V.validAcceptance world.impl stmt view.1 (P view.1.path) := by
  obtain ⟨tr, rfl⟩ := view
  obtain ⟨st, t', final, hv, rfl⟩ := (V.validAcceptance_iff_support ..).mp h
  exact (V.validAcceptance_iff_support ..).mpr ⟨st, _, final, hv, ht⟩

/-- Round-by-round soundness implies IP state-restoration soundness
([ChiesaYogev2024, Chapter 13], [CCHLRRW19]). The node errors hold uniformly over admissible
false statements, including the statement the prover chooses after querying the cache. -/
theorem Verifier.srSoundness_of_rbrSoundness
    (h : V.rbrSoundness world.impl input output (challengeQueryImpl plainSig s) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srSoundness world counts input output Q bound := by
  obtain ⟨F, bounded⟩ := h
  intro Out adv
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace (SROutcome ambient S s Out T) := ⊤
  let accepts (obs : SROutcome ambient S s Out T) :=
    ∃ t, obs.verdict = some t ∧ (output obs.path).language t
  let event (z : S × SROutcome ambient S s Out T) :=
    input.admissible z.1 ∧ ¬ input.language z.1 ∧ accepts z.2
  have hm : MeasurableSet {z | event z} :=
    (measurable_fst (MeasurableSet.of_discrete (s := {x | input.admissible x}))).inter
      ((measurable_fst (MeasurableSet.of_discrete (s := {x | ¬ input.language x}))).inter
        (measurable_snd (MeasurableSet.of_discrete (s := {x | accepts x}))))
  let game := experiment (world.prod (.cached _)) (srGame V adv.val)
  let tag (obs : SROutcome ambient S s Out T) := (obs.stmt, obs)
  have hb : Pr{let obs ← game}[event (tag obs)] ≤ bound := by
    apply srGame_prEvent_le_of_bad_entries (V := V) (world := world) adv.val hcounts adv.property
      _ F.badPlainKey (StateFunction.badPlainKey_resample_bound bounded)
    rintro obs table hit hv ⟨ha, hf, t, ht, hlang⟩
    exact F.exists_badPlainKey table hit ha hf
      (validAcceptance_of_verdict (P := fun p => (output p).language) obs.view (hv t ht) hlang)
  have hprob := (prEvent_map game tag event).le.trans hb
  rw [prEvent_eq_evalDist (tag <$> game) event (measurableSet_setOfPred.mp hm)] at hprob
  dsimp only [game] at hprob
  rw [← experiment_map] at hprob
  exact hprob

omit [DecidableEq (ChallengeNode plainSig s)] [∀ q, SampleableType (challengeSpec plainSig s q)] in
/-- Uniform bounds on node error and path length give the uniform SR error. -/
theorem srError_le_uniform (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainSig s path).card ≤ k) :
    bound ≤ (Q + k : ℕ) * e := by
  rw [Nat.cast_add, add_mul]
  exact add_le_add (mul_le_mul_right (iSup_le hε) _) (by
    simpa only [nsmul_eq_mul] using iSup_sum_challengeNodesOn_le_nsmul hε hcount)

/-- With node error at most `e` and at most `k` challenges per path, the SR soundness error
is at most `(Q + k) * e`. -/
theorem Verifier.srSoundness_of_rbrSoundness_uniform
    (h : V.rbrSoundness world.impl input output (challengeQueryImpl plainSig s) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainSig s path).card ≤ k) :
    V.srSoundness world counts input output Q ((Q + k : ℕ) * e) :=
  V.srSoundness_mono world counts (srSoundness_of_rbrSoundness h hcounts) le_rfl
    (srError_le_uniform hε hcount)

variable {readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path}
  {relOut : (stmt : S) → (tr : Transcript plainSig s) → T tr.path → WitOut stmt tr.path → Prop}

/-- Node-indexed round-by-round knowledge soundness implies state-restoration knowledge
soundness in the IP game of [ChiesaYogev2024, v1.2, Definition 13.2.3]. The proof constructs
a general `SRExtractor`. It runs `extractAlong` on the completed transcript and decoded output
witness and makes no queries. Completion may supply challenges absent from the prover’s query log.
The same extractor serves every prover and every admissible statement the prover can choose. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness
    {statement : (obs : Obs) → T obs.path}
    {witness : ∀ stmt path t, Out stmt path → Option ((output path).Witness t)}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl input.admissible input.rel relOut
      (challengeQueryImpl plainSig s) ε)
    (hrel : ∀ stmt tr t w, (output tr.path).rel t w → relOut stmt tr t (readOut stmt tr.path t w))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundness (Out := Out) world counts input output statement witness readOut
      Q bound := by
  obtain ⟨F, bounded⟩ := h
  let E : SRExtractor ambient S s input.Witness WitOut := {
    extract := fun stmt _ view out _ _ =>
      OptionT.mk (pure (some (F.extractAlong stmt view.1 (cast (congrArg (WitOut stmt)
        view.2.symm) out)))) }
  refine ⟨E, ?_⟩
  intro adv
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace Obs := ⊤
  let : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  refine ⟨V.srExtractionInterface_marginal world counts Q witness readOut E adv, le_rfl, ?_⟩
  let J := SROutcome.outputJudgement output statement witness
  let event (z : Σ stmt, Obs × Option (input.Witness stmt)) :=
    input.admissible z.1 ∧ J.valid z.2.1 ∧ ∀ wit ∈ z.2.2, ¬ input.rel z.1 wit
  have hm : MeasurableSet {z | event z} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro stmt
    change MeasurableSet {z : Obs × Option (input.Witness stmt) |
      input.admissible stmt ∧ J.valid z.1 ∧ ∀ wit ∈ z.2, ¬ input.rel stmt wit}
    by_cases ha : input.admissible stmt
    · simp only [ha, true_and]
      exact (measurable_fst (MeasurableSet.of_discrete (s := {x | J.valid x}))).inter
        (measurable_snd (MeasurableSet.of_discrete
          (s := {x | ∀ wit ∈ x, ¬ input.rel stmt wit})))
    · simp [ha]
  let result (obs : Obs) : Σ stmt, Obs × Option (input.Witness stmt) :=
    ⟨obs.stmt, obs, obs.verdict.bind fun t =>
      (witness obs.stmt obs.path t obs.proverOut).map fun w =>
        F.extractAlong obs.stmt obs.view.1 (cast (congrArg (WitOut obs.stmt) obs.view.2.symm)
          (readOut obs.stmt obs.path t w))⟩
  have runEq : srExtractionGame V witness readOut E adv.val = result <$> srGame V adv.val := by
    rw [map_eq_bind_pure_comp]
    unfold srExtractionGame
    apply bind_congr
    rintro ⟨stmt, path, view, out, verdict, queries, checked⟩
    cases verdict with
    | none => simp [result, SROutcome.extractWith]
    | some t =>
      cases hw : witness stmt path t out <;> simp [result, SROutcome.extractWith, hw, E]
  change 𝒟[experiment _ (srExtractionGame V witness readOut E adv.val)] {z | event z} ≤ bound
  rw [← prEvent_eq_evalDist _ event (measurableSet_setOfPred.mp hm), runEq, experiment_map,
    prEvent_map]
  apply srGame_prEvent_le_of_bad_entries adv.val hcounts adv.property _ F.badPlainKey
    (KnowledgeStateFunction.badPlainKey_resample_bound bounded)
  rintro ⟨stmt, path, ⟨tr, rfl⟩, out, verdict, queries, checked⟩ table hit accepts failure
  obtain ⟨ha, ⟨t, ht, w, hw, related⟩, hf⟩ := failure
  cases verdict with
  | none => cases ht
  | some verdict =>
    obtain rfl := Option.some.inj ht
    change witness stmt tr.path verdict out = some w at hw
    let decoded := readOut stmt tr.path verdict w
    have hvalid : V.validAcceptance world.impl stmt tr (· = verdict) := accepts verdict rfl
    have hout : relOut stmt tr verdict decoded := hrel stmt tr verdict _ related
    apply F.exists_badPlainKey table hit decoded ha
    · obtain ⟨state, accepted, final, hv, heq⟩ := (V.validAcceptance_iff_support ..).mp hvalid
      exact (V.validAcceptance_iff_support ..).mpr ⟨state, accepted, final, hv,
        (congrArg (fun t => relOut stmt tr t decoded) heq).mpr hout⟩
    · apply hf
      simp [result, hw, decoded]
      rfl

/-- With at most `k` challenges on any path and error at most `e` per node, the extractor's
failure probability is at most `(Q + k) * e`. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform
    {statement : (obs : Obs) → T obs.path}
    {witness : ∀ stmt path t, Out stmt path → Option ((output path).Witness t)}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl input.admissible input.rel relOut
      (challengeQueryImpl plainSig s) ε)
    (hrel : ∀ stmt tr t w, (output tr.path).rel t w → relOut stmt tr t (readOut stmt tr.path t w))
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainSig s path).card ≤ k) :
    V.srKnowledgeSoundness (Out := Out) world counts input output statement witness readOut
      Q ((Q + k : ℕ) * e) :=
  V.srKnowledgeSoundness_mono world counts
    (srKnowledgeSoundness_of_rbrKnowledgeSoundness h hrel hcounts) le_rfl
    (srError_le_uniform hε hcount)

end Interactive
