/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.StateRestoration.KnowledgeSoundness
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation
public import ArkLib.Interactive.Security.RoundByRound.MeasuredExtraction

/-!
# Per-round errors in the state-restoration experiment

`StateRestoration/KnowledgeSoundness.lean` uses one error for every round and proves the bound
`(Q + rounds.length) * error`. This file allows a different error per round and proves the bound
`Q * max + sum`, where `max` is the largest round error and `sum` the sum of the round errors. An
adversary's `Q` queries each hit some round, which costs at most `max`, and completion queries
each round once, which costs `sum`.

## The results

* A challenge node's error is the error of its round (`roundEps`, through `nodeRound`), and a key
  is charged the error of its round (`keyError`, equal to its node's error by
  `keyError_eq_roundEps`).
* `restoredExecution_round_cost` bounds the restored execution's total charge by `Q * max + sum`
  on every branch.
* `stateRestoration_knowledge_soundness_nonuniform` and
  `stateRestoration_oracle_knowledge_soundness_nonuniform` state the knowledge bound for the
  verification games. The `_privateCoins` forms average it over private coins whose sampler may
  fail, with the same query bound `Q` for every fixed coin.

## Measured extraction

`MeasuredKnowledgeStateFunction.stateRestoration_oracle_knowledge_soundness_nonuniform` bounds the
stage programs (`RoundByRound/MeasuredExtraction.lean`) along the completed transcript, on the
witness that `readWitness` has already converted, and does not charge `readWitness`.
`MeasuredKnowledgeStateFunction.extractionProgram` runs a program for `readWitness` before the
stage programs, and `stateRestoration_oracle_knowledge_soundness_nonuniform_withReadOut` charges
both. Budgets are per statement and count declared stage instructions only.

## References

[ChiesaYogev2024] Theorem 31.3.1 and WARP's Theorem B.4 give the uniform error bound, which this
module refines by round. The port record
(`docs/design/interaction-layer/state-restoration-disposition.md`) gives the detailed
correspondence.

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Bünz, B., Chiesa, A., Fenzi, G., and Wang, W., *Linear time accumulation
    schemes*][BCFW25]
-/
@[expose] public section

open OracleComp OracleSpec

/-- A program that makes at most `Q` counted queries has worst-case cost at most `Q * cap`
when each counted query costs at most `cap` and every other query is free. -/
theorem OracleComp.IsQueryBoundP.worstCaseCostBound {ι α : Type} {spec : OracleSpec ι}
    {program : OracleComp spec α} {counts : ι → Prop} [DecidablePred counts]
    {Q : ℕ} (bounded : IsQueryBoundP program counts Q) {weight : ι → ENNReal} {cap : ENNReal}
    (hweight : ∀ q, weight q ≤ if counts q then cap else 0) :
    WorstCaseCostBound program ⟨weight⟩ (Q * cap) := by
  let scale : ℕ →+o ENNReal :=
    { toFun := fun n => n * cap
      map_zero' := by simp
      map_add' := by
        intro a b
        simp [Nat.cast_add, add_mul]
      monotone' := by
        intro a b hab
        exact mul_le_mul_left (Nat.cast_le.mpr hab) cap }
  have scaled := ((isQueryBoundP_iff_isChargeBound counts program Q).mp bounded).map scale
  have weighted := scaled.mono_charge (c' := weight) fun q => by
    change weight q ≤ ((if counts q then 1 else 0 : ℕ) : ENNReal) * cap
    by_cases h : counts q <;> simpa [h] using hweight q
  intro path
  have h := PFunctor.FreeM.Path.charge_le_of_isChargeBound weighted path
  rw [map_zero, zero_add] at h
  exact h

namespace Interactive.StateRestoration
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle

/-- Local errors indexed by round, in protocol order. -/
abbrev RoundErrors (rounds : List Round) := Fin rounds.length → ENNReal

/-- The round of a challenge node. -/
def nodeRound : (rounds : List Round) → ChallengeNode oracleRoles (protocol rounds) →
    Fin rounds.length
  | [], ⟨n, _⟩ => n.elim
  | _ :: _, ⟨.inl _, h⟩ => nomatch h
  | _ :: _, ⟨.inr ⟨_, .inl _⟩, _⟩ => 0
  | _ :: rounds, ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩ => (nodeRound rounds ⟨n, h⟩).succ

/-- The error of a challenge node is the error of its round. -/
def roundEps {rounds : List Round} (errors : RoundErrors rounds) :
    ChallengeNode oracleRoles (protocol rounds) → ENNReal :=
  errors ∘ nodeRound rounds

/-- A key is charged the error of its round. -/
def keyError {Input Salt : Type} : {rounds : List Round} → RoundErrors rounds →
    Key Input Salt rounds → ENNReal
  | [], _, key => nomatch key
  | _ :: _, errors, .inl _ => errors 0
  | _ :: _, errors, .inr (_, _, key) => keyError (fun j => errors j.succ) key

/-- A key's charge is the error of its challenge node. -/
theorem keyError_eq_roundEps {Input Salt : Type} : {rounds : List Round} →
    (errors : RoundErrors rounds) → (key : Key Input Salt rounds) →
    keyError errors key = roundEps errors (keyNode key)
  | [], _, key => key.elim
  | _ :: _, _, .inl _ => rfl
  | _ :: _, errors, .inr (_, _, key) => keyError_eq_roundEps (fun j => errors j.succ) key

/-- Every key's charge is at most the largest round error. -/
theorem keyError_le_max {Input Salt : Type} {rounds : List Round}
    (errors : RoundErrors rounds) (key : Key Input Salt rounds) :
    keyError errors key ≤ Finset.univ.sup errors := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl _ => exact Finset.le_sup (Finset.mem_univ (0 : Fin (rounds.length + 1)))
      | inr data =>
          apply (ih (fun j => errors j.succ) data.2.2).trans
          apply Finset.sup_le
          intro j _
          exact Finset.le_sup (Finset.mem_univ j.succ)

/-- A `Q`-query program pays at most `Q` times the largest round error on every branch. -/
theorem queryBound_round_cost {Input Salt A : Type} {rounds : List Round}
    (errors : RoundErrors rounds) (program : OracleComp (oracleSpec Input Salt rounds) A)
    (Q : Nat) (bounded : IsTotalQueryBound program Q) :
    WorstCaseCostBound program (⟨keyError errors⟩ :
      CostModel (oracleSpec Input Salt rounds) ENNReal) (Q * Finset.univ.sup errors) :=
  ((isQueryBoundP_true_iff program Q).mpr bounded).worstCaseCostBound
    (fun key => keyError_le_max errors key)

/-- Routing keys of the remaining rounds preserves a worst-case charge bound. The handler issues
one query at the charge of the routed key, so VCVio's `WorstCaseCostBound.simulateQ` transfers the
bound. -/
theorem roundCost_prependQuery {Input Salt A : Type} {round : Round} {rounds : List Round}
    (errors : RoundErrors (round :: rounds)) (message : round.Message) (salt : Salt)
    (program : OracleComp (oracleSpec Input Salt rounds) A) (budget : ENNReal)
    (bounded : WorstCaseCostBound program (⟨keyError (fun j => errors j.succ)⟩ :
      CostModel (oracleSpec Input Salt rounds) ENNReal) budget) :
    WorstCaseCostBound (simulateQ (prependQuery message salt) program)
      (⟨keyError errors⟩ : CostModel (oracleSpec Input Salt (round :: rounds)) ENNReal) budget :=
  bounded.simulateQ (prependQuery message salt) fun key =>
    worstCaseCostBound_query (spec := oracleSpec Input Salt (round :: rounds))
      (Key.later message salt key) _

/-- Completion pays one round error per round, hence the sum of the round errors. -/
theorem complete_round_cost {Input Salt : Type} (rounds : List Round) (errors : RoundErrors rounds)
    (z : Input) (messages : Messages Salt rounds) :
    WorstCaseCostBound (complete rounds z messages)
      (⟨keyError errors⟩ : CostModel (oracleSpec Input Salt rounds) ENNReal) (∑ j, errors j) := by
  induction rounds with
  | nil => exact (worstCaseCostBound_pure _ _ _).mpr zero_le
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete, List.length_cons]
      rw [Fin.sum_univ_succ]
      apply (worstCaseCostBound_query_bind_iff _ _ _ _).mpr
      intro challenge result supported
      have tail := roundCost_prependQuery errors message salt (complete rounds z messages) _
        (ih (fun j => errors j.succ) messages)
      have combined := tail.bind (fun tr => show WorstCaseCostBound
        (pure (⟨message, ⟨challenge, tr⟩⟩ : Transcript oracleRoles (protocol (round :: rounds))))
          (⟨keyError errors⟩ : CostModel (oracleSpec Input Salt (round :: rounds)) ENNReal) 0 from
            by simp)
      have hcost := (worstCaseCostBound_iff_support_bound _ _ _).mp combined result supported
      simpa only [keyError, add_zero, zero_add, add_comm] using add_le_add_left hcost (errors 0)

/-- The adversary's and completion's charges add in the restored execution. -/
theorem restoredExecution_round_cost {Input Salt W : Type} (rounds : List Round)
    (errors : RoundErrors rounds)
    (adversary : OracleComp (oracleSpec Input Salt rounds) (Input × Messages Salt rounds × W))
    (Q : Nat) (bounded : IsTotalQueryBound adversary Q) :
    WorstCaseCostBound (restoredExecution rounds adversary)
      (⟨keyError errors⟩ : CostModel (oracleSpec Input Salt rounds) ENNReal)
      (Q * Finset.univ.sup errors + ∑ j, errors j) := by
  apply (queryBound_round_cost errors adversary Q bounded).bind
  rintro ⟨z, messages, witness⟩
  have completed := (complete_round_cost rounds errors z messages).bind
    (fun tr => show WorstCaseCostBound (pure (z, tr, witness))
      (⟨keyError errors⟩ : CostModel (oracleSpec Input Salt rounds) ENNReal) 0 from by simp)
  simpa only [add_zero] using completed

/-! ### Knowledge soundness with per-round errors -/

section Knowledge

variable {StmtIn W Salt : Type} {WitIn : StmtIn → Type} {rounds : List Round} {admissible : StmtIn
    → Prop}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type}
  {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) → WitOut stmt tr
    → Prop}

/-- Knowledge soundness of the restored execution with per-round errors: for every adversary with
at most `Q` queries, the probability that the selected input is admissible, the output read at the
completed transcript is valid and extraction fails is at most `Q * max_j errors j + ∑ j, errors j`.
-/
theorem restoredExecution_knowledge_soundness_nonuniform [DecidableEq (Key StmtIn Salt rounds)]
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput)
    (errors : RoundErrors rounds)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (roundEps errors))
    (readWitness : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds))
      → W → WitOut stmt tr)
    (adversary : OracleComp (oracleSpec StmtIn Salt rounds) (StmtIn × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (restoredExecution rounds adversary).liftCompRight)}[
      admissible result.1 ∧
        validOutput result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2) ∧
        ¬ relIn result.1
          (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2))] ≤
      Q * Finset.univ.sup errors + ∑ j, errors j := by
  rw [liftCompRight, StatefulOracle.experiment_liftComp]
  exact prEvent_randomOracle_le_of_bad_queries_weighted _ (keyError errors) _
    (restoredExecution_round_cost rounds errors adversary Q queryBound) _ (badKey F)
    (fun key table => (keyError_eq_roundEps errors key).symm ▸
      badKey_resample_bound bounded key table)
    (restored_bad_trace F readWitness adversary)

end Knowledge

section Games

variable {rounds : List Round} {I StmtIn Salt W : Type} {A : I → Type}
  {StmtOut : Path (protocol rounds) → Type} {WitIn : StmtIn × (∀ i, A i) → Type}
  {Oᵢ : ∀ i, OracleInterface (A i)}
  {outputOracles : Path (protocol rounds) → OracleBundle}
  {admissible : StmtIn × (∀ i, A i) → Prop} {relIn : (stmt : StmtIn × (∀ i, A i)) → WitIn stmt →
    Prop}
  {WitOut : (StmtIn × (∀ i, A i)) → Transcript oracleRoles (protocol rounds) → Type}
  {validOutput : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds)) →
    WitOut stmt tr → Prop}

/-- State-restoration knowledge soundness of `V` with per-round errors: for every adversary with
at most `Q` queries, the probability that the selected input is admissible, `V` accepts with an
output that `relOut` relates to the adversary's witness, and extraction fails is at most
`Q * max_j errors j + ∑ j, errors j`. -/
theorem stateRestoration_knowledge_soundness_nonuniform
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      StmtOut tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
    (StmtIn × (∀ i, A i)) WitOut WitIn admissible
      relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr t w, verdict V stmt tr = some t → relOut stmt tr t w →
      validOutput stmt tr (readWitness stmt tr w))
    (errors : RoundErrors rounds)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (roundEps errors))
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (verificationGame V adversary).liftCompRight)}[
      admissible result.1 ∧
      (∃ t, result.2.2.1 = some t ∧ relOut result.1 result.2.1 t result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      Q * Finset.univ.sup errors + ∑ j, errors j := by
  rw [verificationGame_eq, liftCompRight, liftComp_map, StatefulOracle.experiment_map, prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_)
    (restoredExecution_knowledge_soundness_nonuniform F errors bounded readWitness adversary Q
      queryBound)
  rintro ⟨stmt, tr, w⟩ ⟨hadm, ⟨t, ht, hrel⟩, hfail⟩
  exact ⟨hadm, fullTranscript stmt tr t w ht hrel, hfail⟩

/-- State-restoration knowledge soundness of `V` with output oracle data and per-round errors,
in the closed verification game. Take any adversary with at most `Q` queries. The probability that
the selected input is admissible, `V` accepts with an output claim that `relOut` relates to the
adversary's witness, and extraction fails is at most `Q * max_j errors j + ∑ j, errors j`. -/
theorem stateRestoration_oracle_knowledge_soundness_nonuniform
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
    (StmtIn × (∀ i, A i)) WitOut WitIn admissible
      relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr claim w, closedVerdict V stmt tr = some claim →
      relOut stmt tr claim w → validOutput stmt tr (readWitness stmt tr w))
    (errors : RoundErrors rounds)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (roundEps errors))
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (closedVerificationGame V adversary).liftCompRight)}[
      admissible result.1 ∧
      (∃ claim, result.2.2.1 = some claim ∧ relOut result.1 result.2.1 claim result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      Q * Finset.univ.sup errors + ∑ j, errors j := by
  rw [closedVerificationGame_eq, liftCompRight, liftComp_map,
    StatefulOracle.experiment_map, prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_)
    (restoredExecution_knowledge_soundness_nonuniform F errors bounded readWitness adversary Q
      queryBound)
  rintro ⟨stmt, tr, w⟩ ⟨hadm, ⟨claim, hc, hrel⟩, hfail⟩
  exact ⟨hadm, fullTranscript stmt tr claim w hc hrel, hfail⟩

/-- State-restoration knowledge soundness with per-round errors, averaged over the adversary's
private coins. The coin sampler may fail; failed coins contribute missing mass. Every fixed-coin
adversary has the same query bound `Q`, so averaging the fixed-coin bound gives
`Q * max_j errors j + ∑ j, errors j`. -/
theorem stateRestoration_knowledge_soundness_nonuniform_privateCoins
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      StmtOut tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      (StmtIn × (∀ i, A i)) WitOut WitIn admissible relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr t w, verdict V stmt tr = some t → relOut stmt tr t w →
      validOutput stmt tr (readWitness stmt tr w))
    (errors : RoundErrors rounds)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (roundEps errors))
    {Coins : Type} (coins : OptionT ProbComp Coins)
    (adversary : Coins → OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : ∀ c, IsTotalQueryBound (adversary c) Q) :
    Pr{let result ← (coins >>= fun c => OptionT.lift
        ((StatefulOracle.cached _).experiment (verificationGame V (adversary c)).liftCompRight))}[
      admissible result.1 ∧
      (∃ t, result.2.2.1 = some t ∧ relOut result.1 result.2.1 t result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      Q * Finset.univ.sup errors + ∑ j, errors j := by
  apply prEvent_bind_le_of_forall_le
  intro c
  rw [OptionT.prEvent_lift]
  exact stateRestoration_knowledge_soundness_nonuniform V relOut F readWitness fullTranscript errors
    bounded (adversary c) Q (queryBound c)

/-- The private-coins form of `stateRestoration_oracle_knowledge_soundness_nonuniform`. The coin
sampler may fail, and every fixed-coin adversary has the same query bound `Q`. -/
theorem stateRestoration_oracle_knowledge_soundness_nonuniform_privateCoins
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      (StmtIn × (∀ i, A i)) WitOut WitIn admissible relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr claim w, closedVerdict V stmt tr = some claim →
      relOut stmt tr claim w → validOutput stmt tr (readWitness stmt tr w))
    (errors : RoundErrors rounds)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (roundEps errors))
    {Coins : Type} (coins : OptionT ProbComp Coins)
    (adversary : Coins → OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : ∀ c, IsTotalQueryBound (adversary c) Q) :
    Pr{let result ← (coins >>= fun c => OptionT.lift
        ((StatefulOracle.cached _).experiment
          (closedVerificationGame V (adversary c)).liftCompRight))}[
      admissible result.1 ∧
      (∃ claim, result.2.2.1 = some claim ∧ relOut result.1 result.2.1 claim result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      Q * Finset.univ.sup errors + ∑ j, errors j := by
  apply prEvent_bind_le_of_forall_le
  intro c
  rw [OptionT.prEvent_lift]
  exact stateRestoration_oracle_knowledge_soundness_nonuniform V relOut F readWitness fullTranscript
    errors
    bounded (adversary c) Q (queryBound c)

end Games

end Interactive.StateRestoration

/-! ### Measured extraction along the rounds -/

namespace Interactive.KnowledgeStateFunction.MeasuredStages
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open Interactive.StateRestoration

variable {protocol' : OracleProtocol} {StmtIn : Type} {WitIn : StmtIn → Type}
  {W : StmtIn → Transcript oracleRoles protocol' → Type}
  {admissible : StmtIn → Prop} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles protocol') → W stmt tr → Prop}
  {F : KnowledgeStateFunction oracleRoles protocol' StmtIn W WitIn admissible relIn validOutput}
  {ω : Type}

variable [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]

/-- Under a per-node-kind bound, the budget from a cursor whose remaining protocol is `rounds` is
at most the leaf bound plus, for each remaining round, the message and challenge bounds. -/
theorem programFrom_budget_le_rounds (stages : MeasuredStages F ω) {stmt : StmtIn}
    {rootBound messageBound challengeBound leafBound : ω}
    (h : stages.ProtocolBudgetAtMost stmt rootBound messageBound challengeBound leafBound) :
    (rounds : List Round) → (pathPrefix : Cursor.Spine protocol' (protocol rounds)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (tr : Transcript oracleRoles
      (protocol rounds)) →
    (stages.programFrom stmt pathPrefix history tr).budget ≤
      leafBound + rounds.length • (messageBound + challengeBound)
  | [], pathPrefix, history, _ => le_of_le_of_eq (h.leaf pathPrefix history) (by simp)
  | round :: rounds, pathPrefix, history, ⟨message, ⟨challenge, tr⟩⟩ => by
    change (stages.programFrom stmt _ (PartialTranscriptAt.snoc oracleRoles _
        (PartialTranscriptAt.snoc oracleRoles pathPrefix history message) challenge) tr).budget +
      (stages.step stmt _ (PartialTranscriptAt.snoc oracleRoles pathPrefix history message)).budget
        +
      (stages.step stmt pathPrefix history).budget ≤ _
    calc
      _ ≤ leafBound + rounds.length • (messageBound + challengeBound) + challengeBound +
          messageBound :=
        add_le_add (add_le_add (programFrom_budget_le_rounds stages h rounds _ _ tr)
          (h.step _ _)) (h.step pathPrefix history)
      _ = leafBound + (round :: rounds).length • (messageBound + challengeBound) := by
        rw [List.length_cons, succ_nsmul]
        ac_rfl

/-- Under a per-node-kind bound, the budget along a transcript of `protocol rounds` is at most the
leaf bound, plus `rounds.length` times the sum of the message and challenge bounds, plus the root
bound. -/
theorem programAlong_budget_le_protocol {rounds : List Round}
    {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type}
    {valid : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) → WitOut stmt tr →
      Prop}
    {G : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn valid}
    (stages : MeasuredStages G ω) {stmt : StmtIn}
    {rootBound messageBound challengeBound leafBound : ω}
    (h : stages.ProtocolBudgetAtMost stmt rootBound messageBound challengeBound leafBound)
    (tr : Transcript oracleRoles (protocol rounds)) :
    (stages.programAlong stmt tr).budget ≤
      leafBound + rounds.length • (messageBound + challengeBound) + rootBound :=
  add_le_add (programFrom_budget_le_rounds stages h rounds (.root _) ⟨⟩ tr) h.root

/-- With zero root and leaf bounds, the budget along a transcript of `protocol rounds` is at most
`rounds.length` times the sum of the message and challenge bounds. -/
theorem programAlong_budget_le_protocol_zero {rounds : List Round}
    {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type}
    {valid : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) → WitOut stmt tr →
      Prop}
    {G : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn valid}
    (stages : MeasuredStages G ω) {stmt : StmtIn} {messageBound challengeBound : ω}
    (h : stages.ProtocolBudgetAtMost stmt 0 messageBound challengeBound 0)
    (tr : Transcript oracleRoles (protocol rounds)) :
    (stages.programAlong stmt tr).budget ≤ rounds.length • (messageBound + challengeBound) := by
  simpa only [zero_add, add_zero] using programAlong_budget_le_protocol stages h tr

/-- Every execution path of the composed program along a transcript of `protocol rounds` costs at
most the protocol' budget. -/
theorem programAlong_costAtMost_protocol {rounds : List Round}
    {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type}
    {valid : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) → WitOut stmt tr →
      Prop}
    {G : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn valid}
    (stages : MeasuredStages G ω) {stmt : StmtIn}
    {rootBound messageBound challengeBound leafBound : ω}
    (h : stages.ProtocolBudgetAtMost stmt rootBound messageBound challengeBound leafBound)
    (tr : Transcript oracleRoles (protocol rounds)) :
    (stages.programAlong stmt tr).program.CostAtMost
      (leafBound + rounds.length • (messageBound + challengeBound) + rootBound) :=
  (stages.programAlong stmt tr).costAtMost.mono (programAlong_budget_le_protocol stages h tr)

end Interactive.KnowledgeStateFunction.MeasuredStages

namespace Interactive.MeasuredKnowledgeStateFunction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open Interactive.StateRestoration

section ReadOut

variable {Kind : Type} [Finite Kind] {protocol : OracleProtocol} {StmtIn : Type} {W : Type}
  {WitIn : StmtIn → Type} {WitOut : StmtIn → Transcript oracleRoles protocol → Type} {admissible :
    StmtIn → Prop}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles protocol) → WitOut stmt tr → Prop}

/-- The full extraction program at a statement and completed transcript: a program realizing the
conversion `readWitness` of the adversary's witness, then the stage programs along the transcript.
Its budget is the conversion budget plus the stage budgets (`extractionProgram_budget`). -/
def extractionProgram
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles protocol StmtIn WitOut WitIn admissible
      relIn validOutput)
    {readWitness : (stmt : StmtIn) → (tr : Transcript oracleRoles protocol) → W → WitOut stmt tr}
    (readOutProgram : ∀ stmt tr, BudgetedProgram (readWitness stmt tr) (Kind → ℕ))
    (stmt : StmtIn) (tr : Transcript oracleRoles protocol) :
    BudgetedProgram (M.extractAlong stmt tr ∘ readWitness stmt tr) (Kind → ℕ) :=
  (M.stages.programAlong stmt tr).comp (readOutProgram stmt tr)

/-- The full extraction program returns the extracted input witness at the converted witness. -/
theorem run_extractionProgram
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles protocol StmtIn WitOut WitIn admissible
      relIn validOutput)
    {readWitness : (stmt : StmtIn) → (tr : Transcript oracleRoles protocol) → W → WitOut stmt tr}
    (readOutProgram : ∀ stmt tr, BudgetedProgram (readWitness stmt tr) (Kind → ℕ))
    (stmt : StmtIn) (tr : Transcript oracleRoles protocol) (w : W) :
    (M.extractionProgram readOutProgram stmt tr).program.run w =
      M.extractAlong stmt tr (readWitness stmt tr w) :=
  ((M.extractionProgram readOutProgram stmt tr).realizes w).symm

/-- The full extraction budget is the conversion budget plus the stage budgets. -/
theorem extractionProgram_budget
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles protocol StmtIn WitOut WitIn admissible
      relIn validOutput)
    {readWitness : (stmt : StmtIn) → (tr : Transcript oracleRoles protocol) → W → WitOut stmt tr}
    (readOutProgram : ∀ stmt tr, BudgetedProgram (readWitness stmt tr) (Kind → ℕ))
    (stmt : StmtIn) (tr : Transcript oracleRoles protocol) :
    (M.extractionProgram readOutProgram stmt tr).budget =
      (readOutProgram stmt tr).budget + (M.stages.programAlong stmt tr).budget := rfl

end ReadOut

variable {rounds : List Round} {I StmtIn Salt W Kind : Type} [Finite Kind]
  {A : I → Type} {StmtOut : Path (protocol rounds) → Type}
  {WitIn : StmtIn × (∀ i, A i) → Type}
  {Oᵢ : ∀ i, OracleInterface (A i)}
  {outputOracles : Path (protocol rounds) → OracleBundle}
  {admissible : StmtIn × (∀ i, A i) → Prop} {relIn : (stmt : StmtIn × (∀ i, A i)) → WitIn stmt →
    Prop}
  {WitOut : (StmtIn × (∀ i, A i)) → Transcript oracleRoles (protocol rounds) → Type}
  {validOutput : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds)) →
    WitOut stmt tr → Prop}

/-- A measured knowledge state function with per-round errors and per-node-kind stage bounds. The
closed verification game has knowledge error at most `Q * max_j errors j + ∑ j, errors j`, and
for every admissible input and transcript the composed stage program returns the extracted input
witness and costs at most the protocol budget on every execution path.

The measured budget begins after `readWitness`. The failure event applies `M.extractAlong` to
`readWitness stmt tr w`, and the realization equality lets the event use the stage program
`M.stages.programAlong stmt tr` on that converted witness. `readWitness` is an arbitrary function
of the input, the completed transcript and the adversary's witness, and this theorem does not
charge it. The budget also assumes that the statement, the transcript and the stage programs are
supplied. The bounds `rootBound`, `messageBound`, `challengeBound` and `leafBound` are per
statement, so the theorem gives a uniform size-based budget only if the caller bounds them
separately. `stateRestoration_oracle_knowledge_soundness_nonuniform_withReadOut` also charges a
program realizing `readWitness`. -/
theorem stateRestoration_oracle_knowledge_soundness_nonuniform
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W → Prop)
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles (protocol rounds) (StmtIn × (∀ i, A i))
      WitOut
      WitIn admissible relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr claim w, closedVerdict V stmt tr = some claim →
      relOut stmt tr claim w → validOutput stmt tr (readWitness stmt tr w))
    (errors : RoundErrors rounds)
    (bounded : M.LocallyBoundedOfNodes (uniformDraw rounds) (roundEps errors))
    (rootBound messageBound challengeBound leafBound : StmtIn × (∀ i, A i) → Kind → ℕ)
    (budget : ∀ z, admissible z → M.stages.ProtocolBudgetAtMost z (rootBound z)
      (messageBound z) (challengeBound z) (leafBound z))
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (closedVerificationGame V adversary).liftCompRight)}[
      admissible result.1 ∧
      (∃ claim, result.2.2.1 = some claim ∧ relOut result.1 result.2.1 claim result.2.2.2) ∧
      ¬ relIn result.1
        (M.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      Q * Finset.univ.sup errors + ∑ j, errors j ∧
    ∀ z, admissible z → ∀ tr,
      (∀ w, (M.stages.programAlong z tr).program.run w = M.extractAlong z tr w) ∧
      (M.stages.programAlong z tr).program.CostAtMost
        (leafBound z + rounds.length • (messageBound z + challengeBound z) + rootBound z) :=
  ⟨StateRestoration.stateRestoration_oracle_knowledge_soundness_nonuniform V relOut
      M.toKnowledgeStateFunction readWitness fullTranscript errors bounded adversary Q queryBound,
    fun z hz tr => ⟨M.stages.run_programAlong z tr,
      KnowledgeStateFunction.MeasuredStages.programAlong_costAtMost_protocol M.stages
        (budget z hz) tr⟩⟩

/-- Per-round state-restoration knowledge soundness that also charges `readWitness`. A budgeted
program realizes `readWitness` at every statement and transcript, and `extractionProgram` runs it
before the stage programs. The failure event runs this composite program on the adversary's
witness. The knowledge error `Q * max_j errors j + ∑ j, errors j` therefore bounds failure of the
program whose cost is bounded. For every admissible input and transcript the composite program
returns the extracted input witness at the converted witness, and every execution path costs at
most the conversion bound plus the protocol budget. All bounds are per statement; the statement,
the transcript and the programs are supplied. -/
theorem stateRestoration_oracle_knowledge_soundness_nonuniform_withReadOut
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W → Prop)
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles (protocol rounds) (StmtIn × (∀ i, A i))
      WitOut
      WitIn admissible relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (readOutProgram : ∀ stmt tr, BudgetedProgram (readWitness stmt tr) (Kind → ℕ))
    (fullTranscript : ∀ stmt tr claim w, closedVerdict V stmt tr = some claim →
      relOut stmt tr claim w → validOutput stmt tr (readWitness stmt tr w))
    (errors : RoundErrors rounds)
    (bounded : M.LocallyBoundedOfNodes (uniformDraw rounds) (roundEps errors))
    (readOutBound rootBound messageBound challengeBound leafBound : StmtIn × (∀ i, A i) → Kind → ℕ)
    (readOutBudget : ∀ z, admissible z → ∀ tr, (readOutProgram z tr).budget ≤ readOutBound z)
    (budget : ∀ z, admissible z → M.stages.ProtocolBudgetAtMost z (rootBound z)
      (messageBound z) (challengeBound z) (leafBound z))
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (closedVerificationGame V adversary).liftCompRight)}[
      admissible result.1 ∧
      (∃ claim, result.2.2.1 = some claim ∧ relOut result.1 result.2.1 claim result.2.2.2) ∧
      ¬ relIn result.1
        ((M.extractionProgram readOutProgram result.1 result.2.1).program.run result.2.2.2)] ≤
      Q * Finset.univ.sup errors + ∑ j, errors j ∧
    ∀ z, admissible z → ∀ tr,
      (∀ w, (M.extractionProgram readOutProgram z tr).program.run w =
        M.extractAlong z tr (readWitness z tr w)) ∧
      (M.extractionProgram readOutProgram z tr).program.CostAtMost
        (readOutBound z +
          (leafBound z + rounds.length • (messageBound z + challengeBound z) + rootBound z)) := by
  obtain ⟨bound, extractionBounds⟩ := stateRestoration_oracle_knowledge_soundness_nonuniform V
    relOut M
    readWitness fullTranscript errors bounded rootBound messageBound challengeBound leafBound budget
    adversary Q queryBound
  refine ⟨?_, fun z hz tr => ⟨run_extractionProgram M readOutProgram z tr, ?_⟩⟩
  · simpa only [run_extractionProgram] using bound
  · exact MeasuredProgram.CostAtMost.comp (extractionBounds z hz tr).2
      ((readOutProgram z tr).costAtMost.mono (readOutBudget z hz tr))

end Interactive.MeasuredKnowledgeStateFunction
