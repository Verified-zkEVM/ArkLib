/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ChallengeSampler
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TraceTransform

/-!
# The concrete duplex-to-standard prover transformation

`d2sAlgo` runs an oracle program through `D2SQuery`, then interprets each
recovered verifier-message key by querying the canonical FS oracle and invoking the caller's
`ChallengeSampler` on a memo miss. The source word memo retains that preimage on repeated keys.
The FS query is still issued on a memo hit, preserving the query occurrences used by the trace
theorem.

All six definitions (`codecBridge`, `codecTransform`, `d2sAlgo`, `d2sAlgoTotal`, and downstream
`d2sProgram` / `d2sProver`) are computable: they accept an executable `ChallengeSampler` and
require neither `[Fintype U]` nor decidable equality on challenge values. No transcript, extractor
or witness is selected by an unbounded existence test.

## Main definitions

* `codecBridge` implements `ψ⁻¹ ∘ f` on the keys already recovered and parsed by BackTrack.
* `d2sAlgo` composes that bridge with the concrete `D2SQuery.transform`.
* `d2sAlgoTotal` completes aborting executions with private replies so an adaptive prover can
  finish without selecting a fallback proof.

## Main statements

* `d2sAlgo_isQueryBound` bounds FS queries by the original public sponge-query budget.
* `d2sAlgoTotal_domination` preserves successful partial-run events, including continuations
  that use the final source-oracle state.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.4, Eq. (17).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

section Construction

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Query the FS oracle at every occurrence, sampling an encoded preimage with `sampler` only on
a memo miss. The ideal FS oracle must answer repeated keys consistently; the memo never resamples
its word. -/
def codecBridge (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec) :
    QueryImpl (challengeWordSpec StmtIn U δ codec)
      (StateT (TraceTransform.Memo StmtIn U δ codec)
        (OracleComp (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec))) :=
  ⟨fun key => do
    let answer ← StateT.lift
      (query (spec := TraceTransform.targetSpec StmtIn U δ protocol + unifSpec) (.inl key))
    let memo ← get
    match memo.dlookup key with
    | some word => pure (answer, word)
    | none =>
      let word ← StateT.lift <| liftComp (sampler.sample key.2.2 answer) _
      set (memo ++ [⟨key, word.val⟩])
      pure (answer, word.val)⟩

/-- Interpret encoded verifier-message queries through the memoized FS codec bridge. Coins and
ambient queries pass through unchanged. -/
def codecTransform (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    {α : Type}
    (program : OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) α) :
    OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) α := do
  let source : QueryImpl (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec)
      (OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol))) :=
    ⟨fun
      | .inl key => query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inr (.inr key))
      | .inr n => query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inl n)⟩
  let handler : QueryImpl (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
      (StateT (TraceTransform.Memo StmtIn U δ codec)
        (OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)))) :=
    ⟨fun
      | .inl n => StateT.lift (query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inl n))
      | .inr (.inl q) => StateT.lift (query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inr (.inl q)))
      | .inr (.inr key) => StateT.mk fun memo =>
        simulateQ source ((codecBridge codec sampler key).run memo)⟩
  Prod.fst <$> (simulateQ handler program).run []

/-- Run an adversarial oracle program through the concrete query wrapper and
memoized codec bridge. The result and ambient queries are preserved; wrapper aborts propagate. -/
def d2sAlgo [∀ n, SampleableType (Vector U n)]
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OptionT (OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)))
      α :=
  OptionT.mk (codecTransform codec sampler (D2SQuery.transform codec program).run)

/-- The concrete total version of `d2sAlgo` for an `AdaptiveProver`. After a wrapper abort,
private random replies allow the original adversary to finish; no fallback proof is chosen. -/
def d2sAlgoTotal [∀ n, SampleableType (Vector U n)]
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) α :=
  codecTransform codec sampler (D2SQuery.transformTotal codec program)

end Construction

/-! ## Query budget -/

section QueryBudget

private theorem rightCoinsBound {κ α : Type} {spec : OracleSpec κ} (program : ProbComp α) :
    IsQueryBoundP (liftComp program (spec + unifSpec)) (fun q => q.isLeft = true) 0 := by
  induction program using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin next ih =>
    rw [liftComp_bind]
    refine isQueryBoundP_bind_zero _ _ ?_ ih
    change IsQueryBoundP (query (spec := spec + unifSpec) (.inr coin))
      (fun q : (spec + unifSpec).Domain => q.isLeft = true) 0
    simp

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
  {codec : Codec protocol U} [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- The codec bridge makes one FS query per call, including memo hits; decoder-fiber sampling
uses only private coins. -/
theorem codecBridge_isQueryBound (sampler : ChallengeSampler protocol codec)
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (memo : TraceTransform.Memo StmtIn U δ codec) :
    IsQueryBoundP ((codecBridge codec sampler key).run memo) (fun q => q.isLeft = true) 1 := by
  simp only [codecBridge, StateT.run_bind, StateT.run_lift, StateT.run_get,
    LawfulMonad.pure_bind, bind_assoc]
  refine isQueryBoundP_bind (n := 1) (m := 0)
    ((isQueryBoundP_query_iff _ _ _).mpr (by simp)) fun answer _ => ?_
  split
  · exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set,
      LawfulMonad.pure_bind, bind_assoc]
    exact isQueryBoundP_bind_zero _ _ (rightCoinsBound _) fun _ => isQueryBoundP_pure _ _ _

/-- The memoized codec bridge preserves the budget counting source and selected ambient queries. -/
theorem codecTransform_isQueryBound_withAmbient (sampler : ChallengeSampler protocol codec)
    {α : Type}
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (program : OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) α)
    {n : Nat} (h : IsQueryBoundP program (D2SQuery.queryCountsWith ambientCounts) n) :
    IsQueryBoundP (codecTransform codec sampler program)
      (D2SQuery.queryCountsWith ambientCounts) n := by
  unfold codecTransform
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  refine h.simulateQ_run_StateT_of_step
    (fun t memo => ?_) []
  rcases t with coin | ambientQuery | key
  · simp [D2SQuery.queryCountsWith, StateT.run_lift]
  · by_cases hc : ambientCounts ambientQuery <;>
      simp [D2SQuery.queryCountsWith, hc, StateT.run_lift]
  · change IsQueryBoundP (simulateQ _ ((codecBridge codec sampler key).run memo)) _ 1
    simpa only [Nat.mul_one] using (codecBridge_isQueryBound sampler key memo).simulateQ_of_step_le
      (cost := 1)
      (fun t ht => by
        cases t with
        | inl key => simp [D2SQuery.queryCountsWith]
        | inr coin => simp at ht)
      (fun t ht => by
        cases t with
        | inl key => simp at ht
        | inr coin => simp [D2SQuery.queryCountsWith])

/-- The memoized codec bridge preserves the source-query budget. -/
theorem codecTransform_isQueryBound (sampler : ChallengeSampler protocol codec) {α : Type}
    (program : OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) α)
    {n : Nat} (h : IsQueryBoundP program D2SQuery.queryCounts n) :
    IsQueryBoundP (codecTransform codec sampler program) D2SQuery.queryCounts n := by
  unfold codecTransform
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  refine h.simulateQ_run_StateT_of_step
    (fun t memo => ?_) []
  rcases t with coin | ambientQuery | key
  · simp [D2SQuery.queryCounts, StateT.run_lift]
  · simp [D2SQuery.queryCounts, StateT.run_lift]
  · change IsQueryBoundP (simulateQ _ ((codecBridge codec sampler key).run memo)) _ 1
    simpa only [Nat.mul_one] using (codecBridge_isQueryBound sampler key memo).simulateQ_of_step_le
      (cost := 1)
      (fun t ht => by
        cases t with
        | inl key => simp [D2SQuery.queryCounts]
        | inr coin => simp at ht)
      (fun t ht => by
        cases t with
        | inl key => simp at ht
        | inr coin => simp [D2SQuery.queryCounts])

variable [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]

/-- `D2SAlgo` makes at most as many FS queries as the source program makes
sponge queries. This bound holds on every branch, including branches that abort. -/
theorem d2sAlgo_isQueryBound (sampler : ChallengeSampler protocol codec) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {n : Nat} (h : IsQueryBoundP program D2SQuery.queryCounts n) :
    IsQueryBoundP (d2sAlgo (δ := δ) codec sampler program).run D2SQuery.queryCounts n :=
  codecTransform_isQueryBound sampler _ (D2SQuery.transform_isQueryBound program h)

/-- The total adversary adapter has the same FS query budget, also after a wrapper abort. -/
theorem d2sAlgoTotal_isQueryBound (sampler : ChallengeSampler protocol codec) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {n : Nat} (h : IsQueryBoundP program D2SQuery.queryCounts n) :
    IsQueryBoundP (d2sAlgoTotal (δ := δ) codec sampler program) D2SQuery.queryCounts n :=
  codecTransform_isQueryBound sampler _ (D2SQuery.transformTotal_isQueryBound codec program h)

/-- The total adversary adapter preserves the budget counting source and selected ambient
queries, also after a wrapper abort. -/
theorem d2sAlgoTotal_isQueryBound_withAmbient (sampler : ChallengeSampler protocol codec)
    {α : Type}
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {n : Nat} (h : IsQueryBoundP program (D2SQuery.queryCountsWith ambientCounts) n) :
    IsQueryBoundP (d2sAlgoTotal (δ := δ) codec sampler program)
      (D2SQuery.queryCountsWith ambientCounts) n :=
  codecTransform_isQueryBound_withAmbient sampler ambientCounts _
    (D2SQuery.transformTotal_isQueryBound_withAmbient ambientCounts codec program h)

end QueryBudget

namespace D2SQuery

/-! ## Successful runs of the total adapter -/

private theorem simulateQ_optionState_domination
    {ι κ σ τ υ α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (partialImpl : QueryImpl spec (StateT σ (OptionT (OracleComp target))))
    (totalImpl : QueryImpl spec (StateT τ (OracleComp target)))
    (embed : σ → τ) (source : QueryImpl target (StateT υ ProbComp))
    (hstep : ∀ q state external
      (left : spec.Range q → σ → υ → ProbComp Prop)
      (right : spec.Range q → τ → υ → ProbComp Prop),
      (∀ answer next ext, prEvent (left answer next ext) ≤
        prEvent (right answer (embed next) ext)) →
      prEvent (do
        let (answer, ext) ← (simulateQ source ((partialImpl q).run state).run).run external
        match answer with
        | none => pure False
        | some (a, next) => left a next ext) ≤
      prEvent (do
        let ((a, next), ext) ←
          (simulateQ source ((totalImpl q).run (embed state))).run external
        right a next ext))
    (program : OracleComp spec α) (state : σ) (external : υ)
    (left : α → σ → υ → ProbComp Prop) (right : α → τ → υ → ProbComp Prop)
    (hcont : ∀ answer next ext, prEvent (left answer next ext) ≤
      prEvent (right answer (embed next) ext)) :
    prEvent (do
      let (answer, ext) ←
        (simulateQ source ((simulateQ partialImpl program).run state).run).run external
      match answer with
      | none => pure False
      | some (a, next) => left a next ext) ≤
    prEvent (do
      let ((a, next), ext) ←
        (simulateQ source ((simulateQ totalImpl program).run (embed state))).run external
      right a next ext) := by
  induction program using OracleComp.inductionOn generalizing state external with
  | pure a => simpa using hcont a state external
  | query_bind q next ih =>
    have h := hstep q state external
      (fun answer state external => do
        let (result, ext) ←
          (simulateQ source ((simulateQ partialImpl (next answer)).run state).run).run external
        match result with
        | none => pure False
        | some (a, next) => left a next ext)
      (fun answer state external => do
        let ((a, next), ext) ←
          (simulateQ source ((simulateQ totalImpl (next answer)).run state)).run external
        right a next ext)
      (fun a state external => ih a state external)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind,
      Option.elimM, bind_assoc] at ⊢
    convert h using 1
    · congr 1
      apply congrArg₂ Bind.bind rfl
      funext result
      rcases result with ⟨result, external⟩
      cases result <;> simp [simulateQ_pure, StateT.run_pure]

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  {δ : Nat} {protocol : ProtocolSpec}

private theorem totalImpl_domination {τ : Type}
    (codec : Codec protocol U)
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT τ ProbComp))
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U) (external : τ)
    (left : (duplexSpongeOracle StmtIn U).Range q → State StmtIn U → τ → ProbComp Prop)
    (right : (duplexSpongeOracle StmtIn U).Range q → TotalState StmtIn U → τ → ProbComp Prop)
    (hcont : ∀ answer next external,
      prEvent (left answer next external) ≤
        prEvent (right answer ⟨next, false⟩ external)) :
    prEvent (do
      let result ← (simulateQ source ((impl codec q).run state).run).run external
      match result.1 with
      | none => pure False
      | some (answer, next) => left answer next result.2) ≤
    prEvent (do
      let result ← (simulateQ source ((totalImpl codec q).run ⟨state, false⟩)).run external
      right result.1.1 result.1.2 result.2) := by
  simp only [totalImpl, StateT.run_mk, Bool.false_eq_true, ite_false,
    simulateQ_bind, StateT.run_bind, bind_assoc]
  refine prEvent_bind_mono_of_support _ _ _ fun result _ => ?_
  rcases result with ⟨result, external⟩
  cases result with
  | none => simp
  | some pair =>
    rcases pair with ⟨answer, next⟩
    simpa only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind,
      bind_pure_comp] using
      hcont answer next external


/-- Completing a wrapper abort cannot reduce any event of a successful partial run. The
continuation may read the final external oracle state and perform further random computations;
this includes verifier and extractor continuations. -/
theorem transformTotal_domination {ι υ α : Type} {ambient : OracleSpec ι}
    (codec : Codec protocol U)
    (source : QueryImpl (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
      (StateT υ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (external : υ) (event : α → υ → ProbComp Prop) :
    prEvent (do
      let (answer, ext) ← (simulateQ source (transform codec program).run).run external
      match answer with
      | none => pure False
      | some a => event a ext) ≤
    prEvent (do
      let (a, ext) ← (simulateQ source (transformTotal codec program)).run external
      event a ext) := by
  unfold transform transformTotal
  dsimp only
  simp only [OptionT.run_map, simulateQ_map, StateT.run_map, bind_map_left]
  let partialImpl := (show QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
    (StateT (State StmtIn U) (OptionT
      (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))))) from
    ⟨fun
      | .inl n => StateT.lift (OptionT.lift (query
          (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inl n)))
      | .inr (.inl q) => StateT.lift (OptionT.lift (query
          (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inr (.inl q))))
      | .inr (.inr q) => StateT.mk fun state => OptionT.mk (simulateQ
          (⟨fun
            | .inl key => query
                (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
                (.inr (.inr key))
            | .inr n => query
                (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inl n)⟩ :
              QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
            (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))))
          (((impl codec q).run state).run))⟩)
  let totalHandler := (show QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
    (StateT (TotalState StmtIn U)
      (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))) from
    ⟨fun
      | .inl n => StateT.lift (query
          (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inl n))
      | .inr (.inl q) => StateT.lift (query
          (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inr (.inl q)))
      | .inr (.inr q) => StateT.mk fun state => simulateQ
          (⟨fun
            | .inl key => query
                (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
                (.inr (.inr key))
            | .inr n => query
                (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inl n)⟩ :
              QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
            (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))))
          ((totalImpl codec q).run state)⟩)
  have h := simulateQ_optionState_domination partialImpl totalHandler
    (fun state => ⟨state, false⟩) source ?_ program {} external
    (fun a _ ext => event a ext) (fun a _ ext => event a ext) (fun _ _ _ => le_rfl)
  · convert h using 1
    · congr 1
      apply congrArg₂ Bind.bind rfl
      funext result
      rcases result with ⟨result, external⟩
      cases result <;> rfl
    · rfl
  · intro q state external left right hcont
    rcases q with coin | ambientQuery | spongeQuery
    · simp only [partialImpl, totalHandler, StateT.run_lift,
        OptionT.run_lift, OptionT.run_bind, OptionT.run_pure, Option.elimM,
        bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure,
        StateT.run_bind, StateT.run_pure]
      exact prEvent_bind_mono_of_support _ _ _ fun result _ =>
        hcont result.1 state result.2
    · simp only [partialImpl, totalHandler, StateT.run_lift,
        OptionT.run_lift, OptionT.run_bind, OptionT.run_pure, Option.elimM,
        bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure,
        StateT.run_bind, StateT.run_pure]
      exact prEvent_bind_mono_of_support _ _ _ fun result _ =>
        hcont result.1 state result.2
    · simp only [partialImpl, totalHandler, StateT.run_mk,
        OptionT.run_mk]
      rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
      let route : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
          (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
        ⟨fun
          | .inl key => query
              (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
              (.inr (.inr key))
          | .inr n => query
              (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inl n)⟩
      convert totalImpl_domination (StmtIn := StmtIn) (U := U) (δ := δ) (τ := υ)
        codec (source ∘ₛ route) spongeQuery state external left right hcont using 1
      · congr 1
        apply congrArg₂ Bind.bind rfl
        funext result
        rcases result with ⟨result, external⟩
        cases result <;> rfl
      · rfl


end D2SQuery

section TotalAdversary

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

/-- Successful partial `D2SAlgo` executions are dominated by its total adapter, after the
actual memoized codec bridge and any stateful source handler. The event may include an arbitrary
random continuation from the final source state. -/
theorem d2sAlgoTotal_domination {υ α : Type}
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (source : QueryImpl (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol))
      (StateT υ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (external : υ) (event : α → υ → ProbComp Prop) :
    prEvent (do
      let (answer, ext) ← (simulateQ source (d2sAlgo codec sampler program).run).run external
      match answer with
      | none => pure False
      | some a => event a ext) ≤
    prEvent (do
      let (a, ext) ← (simulateQ source (d2sAlgoTotal codec sampler program)).run external
      event a ext) := by
  unfold d2sAlgo d2sAlgoTotal codecTransform
  simp only [OptionT.run_mk, simulateQ_map, StateT.run_map,
    simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left]
  exact D2SQuery.transformTotal_domination codec _ program ([], external)
    (fun a state => event a state.2)

end TotalAdversary

end Interactive.DuplexSponge
