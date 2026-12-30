/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Notions
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound.Charge

/-!
# Round-by-round soundness implies state-restoration soundness

This is the third file in the reading order of the `StateRestoration` folder, after `Game` and
`Notions`. It proves the main theorems for the unsalted tree variant of the state-restoration
games of [ChiesaYogev2024, v1.2, Definitions 13.2.1–13.2.3] and [CO25, Definitions 3.12–3.14],
where the prover chooses its input after querying the oracle. The cited games key challenges by
prefixes that include a separate prover-chosen salt field per round. This game adds no salt, and
two moves that differ only in salt share one cache entry unless the protocol carries the salt in
its prover messages. The overview in `Game` compares the two games and their extractors.

Both implications hold for the same world implementation and uniform challenge sampler. The
round-by-round premises use `world.impl` and `challengeQueryImpl`, which samples each challenge
uniformly. The conclusions use `Verifier.srModel`, which runs the game with the same world and a
challenge oracle that starts from an empty cache and samples uniformly on a cache miss. None of
the theorems here starts from a round-by-round bound under another challenge distribution.

The theorems here bound probabilities only. `MeasuredOfRoundByRound` proves the cost-indexed
form `Verifier.srKnowledgeSoundnessWithResources` from a measured knowledge state function, with
the same error.

The error bound adds the supremum of the completion path sums to `Q` times the supremum of the
node errors. With at most `k` challenges per path and node errors at most `e`, the error is at
most `(Q + k) * e`. For a fixed number of rounds these bounds have the form of those of
[ChiesaYogev2024, v1.2, Theorems 31.2.1 and 31.3.1] with `t = Q`. The bounds correspond, but
this file does not derive the cited theorems from them. The round-by-round argument used here is
from [CCHLRRW19].

The knowledge theorems take a terminal decoder `decode` and a compatibility premise `hrel`: for
every statement, transcript, output `t` that the verifier accepts from some world state, and
external witness `w` related to `t`, `decode` succeeds on `readWitness` of `w` and gives a witness
that satisfies `relOut` with `t`. When backward extraction on successful decodes with valid
acceptance depends only on the statement and prover messages (the premise `factors`), the
deterministic extractor has the prover-message form of
[ChiesaYogev2024, v1.2, Construction 31.3.2].

Each proof combines three steps, one file each under `OfRoundByRound/`:

1. `Trace`: a supported run's final cache holds the completed path's answers, and each accepted
   output lies in the support of the verifier's decision from some world state.
2. `BadKey`: a challenge key identifies the input and the preceding prover messages, and the
   answer table supplies the preceding challenges. Acceptance with an output in the output
   language on a false input lands on a bad key, and resampling the key leaves its history
   unchanged.
3. `Charge`: the union bound over the charged keys gives the error.

`Trace` and `BadKey` are independent. `Charge` uses `Trace` to reduce an event to a bad challenge
entry in every agreeing answer table. This file supplies that implication from `BadKey`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Chiesa, A., and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
* [Canetti, R., Chen, Y., Holmgren, J., Lombardi, A., Rothblum, G. N., Rothblum, R. D., and
    Wichs, D., *Fiat–Shamir: from Practice to Theory*][CCHLRRW19]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {V : Verifier ambient protocol StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {inputLanguage : Set StmtIn}
  {outputLanguage : Set StmtOut}
  {Out WitOut : StmtIn → Path protocol → Type}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {Q k : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop} [DecidablePred counts]

local notation "RunOutcome" => SROutcome ambient StmtIn protocol Out StmtOut
local notation "bound" => Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path,
    ε c

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)] in
private theorem validAcceptance_of_verdict {stmt : StmtIn} {path : Path protocol}
    (view : TranscriptAt plainRoles protocol path)
    {t : StmtOut} {outputLanguage : Set StmtOut}
    (h : V.validAcceptance world.impl stmt view.val
      {out | out = t})
    (ht : t ∈ outputLanguage) : V.validAcceptance world.impl stmt view.val outputLanguage := by
  obtain ⟨tr, rfl⟩ := view
  obtain ⟨st, t', final, hv, rfl⟩ := (V.validAcceptance_iff_support ..).mp h
  exact (V.validAcceptance_iff_support ..).mpr ⟨st, _, final, hv, ht⟩

/-- A round-by-round sound verifier has state-restoration soundness error at most `Q` times
the supremum of the node errors plus the supremum of their sums along completion paths.
The budget `Q` counts every keyed query. The prover may choose its input after querying
the cache. -/
theorem Verifier.srSoundness_of_rbrSoundness [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srSoundness world counts inputLanguage outputLanguage Q bound := by
  obtain ⟨F, bounded⟩ := h
  intro Out adv
  let : MeasurableSpace (StmtIn × SROutcome ambient StmtIn protocol Out StmtOut) := ⊤
  let accepts (obs : SROutcome ambient StmtIn protocol Out StmtOut) :=
    ∃ t, obs.verdict = some t ∧ t ∈ outputLanguage
  let event (z : StmtIn × SROutcome ambient StmtIn protocol Out StmtOut) :=
    z.1 ∉ inputLanguage ∧ accepts z.2
  have hm : MeasurableSet {z | event z} := MeasurableSpace.measurableSet_top
  let game := (world.prod (.cached _)).experiment (srGame V adv.val)
  let tag (obs : SROutcome ambient StmtIn protocol Out StmtOut) := (obs.stmt, obs)
  have hb : Pr{let obs ← game}[event (tag obs)] ≤ bound := by
    apply srGame_prEvent_le_of_bad_entries (V := V) (world := world) adv.val hcounts adv.property
      _ F.badKey (StateFunction.badKey_resample_bound bounded)
    rintro obs table hit hv ⟨hf, t, ht, hlang⟩
    exact F.exists_badKey table hit hf
      (validAcceptance_of_verdict (outputLanguage := outputLanguage) obs.view
        (hv t ht) hlang)
  have hprob := (prEvent_map game tag event).le.trans hb
  rw [prEvent_eq_evalDist (tag <$> game) event (measurableSet_setOfPred.mp hm)] at hprob
  dsimp only [game] at hprob
  rw [← StatefulOracle.experiment_map] at hprob
  exact hprob

/-- For any assignment of roles, if each node error is at most `e` and at most `k` challenge
nodes lie on each path, the state-restoration tree bound is at most `(Q + k) * e`. -/
theorem srError_le_uniform.{uA} {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {protocol : FreeM P Unit} {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn roles protocol path).card ≤ k) :
    Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn roles protocol path, ε c ≤
      (Q + k : ℕ) * e := by
  rw [Nat.cast_add, add_mul]
  exact add_le_add (mul_le_mul_right (iSup_le hε) _) (by
    simpa only [nsmul_eq_mul] using iSup_sum_challengeNodesOn_le_nsmul hε hcount)

/-- With node error at most `e` and at most `k` challenges per path, the SR soundness error
is at most `(Q + k) * e`. -/
theorem Verifier.srSoundness_of_rbrSoundness_uniform [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.srSoundness world counts inputLanguage outputLanguage Q ((Q + k : ℕ) * e) :=
  V.srSoundness_mono world counts (srSoundness_of_rbrSoundness h hcounts) le_rfl
    (srError_le_uniform hε hcount)

variable {W : StmtIn → Transcript protocol → Type} {WitIn DecodedWit : Type}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}
  {relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr →
    Prop}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut → Out stmt path →
    Option DecodedWit}

local notation "KState" => KnowledgeStateFunction plainRoles protocol StmtIn W (fun _ => WitIn)
  (fun stmt wit => (stmt, wit) ∈ inputRelation) (fun stmt tr wit =>
    V.validAcceptance world.impl stmt tr (Set.ofPred fun t => relOut stmt tr t wit))

/-- Decode the output witness and extract backwards along the completed transcript. If decoding
or extraction fails, return `none`. The extractor uses neither oracle nor either query log. -/
def KnowledgeStateFunction.srExtractor
    {relIn : StmtIn → WitIn → Prop} {validOutput : ∀ stmt tr, W stmt tr → Prop}
    (F : KnowledgeStateFunction plainRoles protocol StmtIn W (fun _ => WitIn) relIn validOutput)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr)) :
    SRExtractor ambient StmtIn protocol WitIn WitOut where
  extract stmt _ view out _ _ := OptionT.mk (pure ((decode stmt view.val
    (cast (congrArg (WitOut stmt) view.property.symm) out)).bind (F.extractAlong stmt view.val)))

/-- An extractor that agrees with the optional backwards extraction on valid acceptances
achieves the state-restoration bound. -/
private theorem srKnowledgeSoundnessWithExtractor_of_agreement (F : KState)
    (bounded : F.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (E : SRExtractor ambient StmtIn protocol WitIn WitOut)
    (answer : (obs : RunOutcome) → WitOut obs.stmt obs.path → Option WitIn)
    (hrun : ∀ obs out, (E.extract obs.stmt obs.path obs.view out obs.adversaryLog
      obs.verifierLog).run = pure (answer obs out))
    (agree : ∀ (obs : RunOutcome) out (w : W obs.stmt obs.view.val), let tr := obs.view.val
      decode obs.stmt tr (cast (congrArg (WitOut obs.stmt) obs.view.property.symm) out) = some w →
      V.validAcceptance world.impl obs.stmt tr {t | relOut obs.stmt tr t w} →
      answer obs out = F.extractAlong obs.stmt tr w)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundnessWithExtractor (Out := Out) world counts inputRelation outputRelation
      statement witness readWitness E Q bound := by
  intro adv
  let : MeasurableSpace (StmtIn × RunOutcome × Option WitIn) := ⊤
  refine ⟨V.srExtractionInterface_marginal world counts Q witness readWitness E adv, le_rfl, ?_⟩
  let J := SROutcome.outputJudgement statement witness
  let event (z : StmtIn × RunOutcome × Option WitIn) :=
    J.valid outputRelation z.2.1 ∧ ∀ wit ∈ z.2.2, (z.1, wit) ∉ inputRelation
  let result (obs : RunOutcome) : StmtIn × RunOutcome × Option WitIn :=
    (obs.stmt, obs, obs.verdict.bind fun t =>
      (witness obs.stmt obs.path obs.view t obs.proverOut).bind fun w =>
        answer obs (readWitness obs.stmt obs.path t w))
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
  rw [← prEvent_eq_evalDist_of_discrete _ event, runEq, StatefulOracle.experiment_map,
    prEvent_map]
  apply srGame_prEvent_le_of_bad_entries adv.val hcounts adv.property _ F.badKey
    (KnowledgeStateFunction.badKey_resample_bound bounded)
  rintro ⟨stmt, path, ⟨tr, rfl⟩, out, verdict, queries, checked⟩ table hit accepts failure
  obtain ⟨⟨t, ht, w, hw, related⟩, hf⟩ := failure
  cases verdict with
  | none => cases ht
  | some verdict =>
    obtain rfl := Option.some.inj ht
    change witness stmt tr.path ⟨tr, rfl⟩ verdict out = some w at hw
    let obs : RunOutcome := ⟨stmt, tr.path, ⟨tr, rfl⟩, out, some verdict, queries,
      checked⟩
    let payload := readWitness stmt tr.path verdict w
    have hvalid : V.validAcceptance world.impl stmt tr {out | out = verdict} := accepts verdict rfl
    obtain ⟨decoded, hd, hout⟩ := hrel stmt tr verdict w hvalid related
    have hleaf : V.validAcceptance world.impl stmt tr {t | relOut stmt tr t decoded} := by
      obtain ⟨state, accepted, final, hv, heq⟩ := (V.validAcceptance_iff_support ..).mp hvalid
      exact (V.validAcceptance_iff_support ..).mpr ⟨state, accepted, final, hv,
        heq.symm ▸ hout⟩
    apply F.exists_badKey table hit decoded hleaf
    intro extracted hextracted hrel
    apply hf extracted _ hrel
    change ((some verdict).bind fun t =>
      (witness stmt tr.path ⟨tr, rfl⟩ t out).bind fun v =>
        answer obs (readWitness stmt tr.path t v)) = some extracted
    simp only [Option.bind_some, hw]
    exact (agree obs payload decoded hd hleaf).trans hextracted

/-- The completed-view extractor for a locally bounded knowledge state function certifies
state-restoration knowledge soundness at every budget `Q`. The error bound is `Q` times the
supremum of the node errors plus the supremum of their sums along completion paths. The decoder
must preserve the output relation on supported valid acceptances. -/
theorem Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness (F : KState)
    (bounded : F.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    V.srKnowledgeSoundnessWithExtractor (Out := Out) world counts inputRelation outputRelation
      statement witness readWitness (F.srExtractor decode) Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  refine srKnowledgeSoundnessWithExtractor_of_agreement F bounded decode hrel (F.srExtractor decode)
    (fun obs out => (decode obs.stmt obs.view.val
      (cast (congrArg (WitOut obs.stmt) obs.view.property.symm) out)).bind
        (F.extractAlong obs.stmt obs.view.val)) (fun _ _ => rfl) ?_ hcounts
  intro obs out w
  dsimp only
  intro hd _
  simp only [hd, Option.bind_some]

/-- If the optional result of backward extraction on supported valid acceptances agrees
with `f` on the statement and prover messages, the deterministic extractor using `f`
certifies state-restoration knowledge soundness. At each budget `Q`, the error bound is
`Q` times the supremum of the node errors plus the supremum of their sums along completion paths. -/
theorem Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_of_factors
    (F : KState) (bounded : F.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (f : (stmt : StmtIn) → Path protocol → Option WitIn)
    (factors : ∀ stmt tr out w, decode stmt tr out = some w →
      V.validAcceptance world.impl stmt tr {t | relOut stmt tr t w} →
      f stmt tr.path = F.extractAlong stmt tr w)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    V.srKnowledgeSoundnessWithExtractor (Out := Out) world counts inputRelation outputRelation
      statement witness readWitness (.ofDeterministic fun stmt path _ => f stmt path) Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  refine srKnowledgeSoundnessWithExtractor_of_agreement F bounded decode hrel
    (.ofDeterministic fun stmt path _ => f stmt path)
    (fun obs _ => f obs.stmt obs.path) (fun _ _ => rfl) ?_ hcounts
  rintro ⟨stmt, _, ⟨tr, rfl⟩, _, _, _, _⟩ out w
  dsimp only
  intro hd hv
  exact factors stmt tr out w hd hv

/-- A round-by-round knowledge-sound verifier has a completed-view extractor for
state-restoration knowledge soundness when the decoder preserves the output relation on
supported valid acceptances. At budget `Q`, its error bound is `Q` times the supremum of
the node errors plus the supremum of their sums along completion paths. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness [Nonempty world.State]
    (h : V.rbrKnowledgeSoundness world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness Q bound := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨F.srExtractor decode,
    srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness F bounded decode hrel hcounts Q⟩

/-- With at most `k` challenges on any path and error at most `e` per node, the SR knowledge
error is at most `(Q + k) * e`. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform [Nonempty world.State]
    (h : V.rbrKnowledgeSoundness world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut ε)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness Q ((Q + k : ℕ) * e) :=
  V.srKnowledgeSoundness_mono world counts
    (srKnowledgeSoundness_of_rbrKnowledgeSoundness h decode hrel hcounts) le_rfl
    (srError_le_uniform hε hcount)

end Interactive
