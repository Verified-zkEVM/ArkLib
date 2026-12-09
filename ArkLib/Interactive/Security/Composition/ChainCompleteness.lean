/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.StageChain.Composed
public import ArkLib.Interactive.Security.Composition.Completeness

/-!
# Completeness of stage chains

This file proves a stage chain complete from the completeness of each stage, by induction on the
chain with `OracleReduction.append_completeness` at every boundary.

The experiment has a coin slot and a challenge slot. Each stage draws its challenges at its own
nodes of the composed protocol.

A chain's reduction is the nested append of its stages, so the induction step is one application
of `OracleReduction.append_completeness`: the first stage is the prefix and the rest of the chain
at each prefix path is the suffix. At every boundary the step needs that theorem's hypotheses:
completeness of the first stage and completeness of the rest of the chain. Each stage's prover
hands its output claim and witness to the next stage unchanged, so the induction supplies both.

## Main definitions

* `StageChain.Provers final c Win rel`: an honest prover and an error for each stage of the chain
  `c`, starting from the relation `rel` with witnesses of type `Win` and ending at the final
  relation `final`.
* `StageChain.Provers.reduction`: the chain as one oracle reduction.
* `StageChain.Provers.error`: the error of the chain, the first stage's error plus the largest
  error of the rest of the chain over the first stage's paths.
* `StageChain.Provers.Complete`: every stage is complete for every challenge sampler.
* `StageChain.Provers.iterate`: provers for `StageChain.Composed.iterate` and
  `StageChain.Composed.ofFinThen`, from one prover builder per segment.
* `StageChain.Provers.iterateDown`: provers for a count-down family of chains, such as
  `StageChain.Composed.iterateDownFree`, from provers of the chain with no segments left and one
  prover builder per segment.
* `StageChain.Provers.append`: provers for `StageChain.Composed.append` and
  `StageChain.Composed.appendFree`, from provers of the two parts.

## Main statements

* `StageChain.Provers.completeness`: a chain is complete with error `Ps.error` if it satisfies
  `Complete`.
* `StageChain.Provers.reduction_cons`: the chain's reduction is the nested
  `OracleReduction.append` of its stages.
* `StageChain.Provers.complete_cons`, `StageChain.Provers.error_cons`: unfolding `Complete` and
  `error` at a chain that is not syntactically a `cons`.
* `StageChain.Provers.iterate_induction`: induction over `iterate` at symbolic length.
* `StageChain.Provers.iterateDown_complete`: the count-down provers are complete if every
  segment keeps completeness and the provers with no segments left are complete.
* `StageChain.Provers.iterateDown_error_le`: the count-down provers' error is at most `k • e`
  plus the error with no segments left, if every segment adds at most `e`.
* `StageChain.Provers.complete_append`, `StageChain.Provers.error_append_le`: the provers of an
  appended chain are complete if those of both parts are, with at most the sum of their errors.
* `StageChain.Provers.completeness_append`: an appended chain is complete with the sum of the
  errors of its two parts.

## Implementation notes

An appended chain `c₁.append c₂` has the whole chain `c₁` as its first stage, so
`StageChain.Provers.append` is `cons` with the chain prover of `c₁` and its error. A protocol
built from several stages and chains gets its provers by `cons` and `append` part by part, and
`StageChain.Provers.completeness` once for the whole.

The error takes a supremum because the stages after the first may differ from one prefix path to
another, and the composed bound must hold on every path.

Each stage must be complete for every challenge sampler, since the induction applies it to the
composed sampler restricted to the stage's nodes.

The relations and witness types at each boundary are fixed. `OracleReduction.append_completeness`
takes one intermediate relation on the plain intermediate statement type. So the provers of the
rest of a chain start from the same relation at every path of the first stage, and every leaf of
the chain ends at the final relation `final`. The type `Provers` records both as indices. A
stage's prover takes a witness of type `Win` and hands over one of type `Wmid`, the same type at
every path.
-/

@[expose] public section

open scoped ENNReal

namespace Interactive
open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory

/-! ### Provers for the stages of a chain -/

/-- **Provers for a stage chain**, parallel to its stages, for the final relation `final` with
witnesses of type `Wfin`. The indices are the chain, the witness type `Win` it starts from and the
relation `rel` it starts from. A stage carries an honest prover that hands over its output claim
with a witness of type `Wmid`, and its completeness error. The provers of the rest of the chain
start from the same relation `relMid` at every path. The empty chain starts from `final`. -/
inductive StageChain.Provers {StmtOut : Type} {outputOracles : OracleBundle} {Wfin : Type}
    (final : Set ((StmtOut × outputOracles.Data) × Wfin)) :
    {StmtIn : Type} → {B : OracleBundle} → StageChain StmtIn B StmtOut outputOracles →
      (Win : Type) → (Set ((StmtIn × B.Data) × Win)) → Type 1
  | nil : Provers final (StageChain.nil (StmtIn := StmtOut) outputOracles) Wfin final
  | cons {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocol} {StmtMid : Type}
      {middle : OracleBundle} {V : OracleVerifier protocol StmtIn StmtMid B middle}
      {draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
        oracleRoles protocol c)}
      {rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
      {Win Wmid : Type} {relMid : Set ((StmtMid × middle.Data) × Wmid)}
      (rel : Set ((StmtIn × B.Data) × Win))
      (prover : OracleProver protocol StmtIn B Win StmtMid middle Wmid)
      (ε : ℝ≥0∞) (next : (path : Path protocol) → Provers final (rest path) Wmid relMid) :
      Provers final (.cons protocol V draw rest) Win rel

namespace StageChain.Provers

variable {StmtOut : Type} {outputOracles : OracleBundle} {Wfin : Type}
  {final : Set ((StmtOut × outputOracles.Data) × Wfin)}

/-- The relation the chain starts from: the first stage's, or the final relation for no
stages. -/
abbrev relIn {StmtIn : Type} {B : OracleBundle}
    {c : StageChain StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : Set ((StmtIn × B.Data) × Win)} (_ : Provers final c Win rel) :
    Set ((StmtIn × B.Data) × Win) :=
  rel

/-- The final relation of the chain, on the final claims. -/
abbrev output {StmtIn : Type} {B : OracleBundle}
    {c : StageChain StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : Set ((StmtIn × B.Data) × Win)} (_ : Provers final c Win rel) :
    Set (OracleVerifier.Output StmtOut outputOracles × Wfin) :=
  final

/-- The chain prover: each stage's prover, then the provers of the rest from the claim and the
witness that the stage hands over. This is the prover of `OracleReduction.append`. -/
def prover : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : Set ((StmtIn × B.Data) × Win)} → (Ps : Provers final c Win rel) →
    OracleProver c.protocol StmtIn B Win StmtOut outputOracles Wfin
  | _, _, _, _, _, .nil, stmt, data, w =>
    show OracleComp unifSpec _ from pure ((stmt, data), w)
  | _, _, .cons _ _ _ rest, _, _, .cons _ P _ next, stmt, data, w =>
    Generic.ProverStrategy.append (s₂ := fun path => (rest path).protocol)
      (P stmt data w) fun tr mid =>
      pure ((next (Generic.Transcript.path tr)).prover mid.1.1 mid.1.2 mid.2)

/-- The chain as one oracle reduction: the chain prover and the composed verifier. -/
def reduction {StmtIn : Type} {B : OracleBundle}
    {c : StageChain StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : Set ((StmtIn × B.Data) × Win)} (Ps : Provers final c Win rel) (e : c.Compatibility) :
    OracleReduction c.protocol StmtIn B Win StmtOut outputOracles Wfin :=
  ⟨Ps.prover, c.verifier e⟩

/-- The completeness error of the chain: the first stage's error plus the largest error of the
rest over the first stage's paths. -/
noncomputable def error : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : Set ((StmtIn × B.Data) × Win)} → Provers final c Win rel → ℝ≥0∞
  | _, _, _, _, _, .nil => 0
  | _, _, _, _, _, .cons _ _ ε next => ε + ⨆ path, (next path).error

section cons

variable {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocol} {StmtMid : Type}
  {middle : OracleBundle} {V : OracleVerifier protocol StmtIn StmtMid B middle}
  {draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec oracleRoles
    protocol c)}
  {rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
  {Win Wmid : Type} {relMid : Set ((StmtMid × middle.Data) × Wmid)}

/-- The first stage of a chain as an oracle reduction: its prover and its verifier. -/
abbrev stage (V : OracleVerifier protocol StmtIn StmtMid B middle)
    (P : OracleProver protocol StmtIn B Win StmtMid middle Wmid) :
    OracleReduction protocol StmtIn B Win StmtMid middle Wmid :=
  ⟨P, V⟩

/-- The chain reduction of a chain with a first stage is the append of that stage and the chain
reductions of the rest. -/
theorem reduction_cons (rel : Set ((StmtIn × B.Data) × Win))
    (P : OracleProver protocol StmtIn B Win StmtMid middle Wmid)
    (ε : ℝ≥0∞) (next : (path' : Path protocol) → Provers final (rest path') Wmid relMid)
    (e : ∀ path', (rest path').Compatibility)
    (compatible : OracleVerifier.OutputCompatibility V fun path' => (rest path').verifier
      (e path')) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).reduction ⟨e, compatible⟩ =
      (stage V P).append (fun path' => (next path').reduction (e path')) compatible :=
  rfl

end cons

/-! ### Chain completeness -/

/-- **Every stage is complete** for every challenge sampler. A stage is complete from its relation
to the relation that the rest of the chain starts from. -/
def Complete :
    {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : Set ((StmtIn × B.Data) × Win)} → Provers final c Win rel → Prop
  | _, _, _, _, _, .nil => True
  | _, _, .cons protocol V _ _, _, _, .cons (relMid := relMid) rel P ε next =>
    (∀ challenges : QueryImpl (challengeSpec oracleRoles protocol) ProbComp,
      (stage V P).completeness (.ofStateless challenges) rel relMid ε) ∧
    ∀ path, (next path).Complete

/-- The error of a chain with a first stage: the stage's error plus the largest error of the
rest. -/
theorem error_cons {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocol}
    {StmtMid : Type} {middle : OracleBundle}
    {V : OracleVerifier protocol StmtIn StmtMid B middle}
    {draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c)}
    {rest : (path' : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
    {Win Wmid : Type} {relMid : Set ((StmtMid × middle.Data) × Wmid)}
    (rel : Set ((StmtIn × B.Data) × Win))
    (P : OracleProver protocol StmtIn B Win StmtMid middle Wmid)
    (ε : ℝ≥0∞) (next : (path' : Path protocol) → Provers final (rest path') Wmid relMid) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).error =
      ε + ⨆ path', (next path').error := by
  rw [error]

/-- A chain with a first stage is complete when the stage is complete for every challenge
sampler and the rest is complete at every path. -/
theorem complete_cons {StmtIn : Type}
    {B : OracleBundle} {protocol : OracleProtocol} {StmtMid : Type} {middle : OracleBundle}
    {V : OracleVerifier protocol StmtIn StmtMid B middle}
    {draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c)}
    {rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
    {Win Wmid : Type} {relMid : Set ((StmtMid × middle.Data) × Wmid)}
    (rel : Set ((StmtIn × B.Data) × Win))
    (P : OracleProver protocol StmtIn B Win StmtMid middle Wmid)
    (ε : ℝ≥0∞) (next : (path : Path protocol) → Provers final (rest path) Wmid relMid)
    (hstage : ∀ challenges : QueryImpl (challengeSpec oracleRoles protocol) ProbComp,
      (stage V P).completeness (.ofStateless challenges) rel relMid ε)
    (hnext : ∀ path, (next path).Complete) :
    (Provers.cons (V := V) (draw := draw) rel P ε next).Complete := by
  rw [Complete]
  exact ⟨hstage, hnext⟩

/-- The chain of no stages runs to one outcome: the verifier accepts the input claim and the
prover hands over the input claim with the input witness. -/
theorem nil_runOutcome (final : Set ((StmtOut × outputOracles.Data) × Wfin))
    (stmt : StmtOut) (data : outputOracles.Data) (w : Wfin) :
    ((Provers.nil (final := final)).reduction ⟨⟩).runOutcome stmt data w =
      pure ⟨⟨⟩, ((stmt, data), w), some (stmt, data)⟩ := by
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq_verifyOn]
  simp only [TwoParty.Lens.run, Generic.ProverStrategy.simulate, reduction, prover,
    StageChain.protocol]
  erw [Interaction.TwoParty.Lens.runWith_pure (m := OracleComp
    (unifSpec + challengeSpec oracleRoles
      (StageChain.nil (StmtIn := StmtOut) outputOracles).protocol))]
  rfl

/-- The chain of no stages is complete with error `0`: it accepts its input claim, and the prover
hands over the input witness. -/
theorem nil_completeness (final : Set ((StmtOut × outputOracles.Data) × Wfin))
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles
      (StageChain.nil (StmtIn := StmtOut) outputOracles).protocol)) :
    ((Provers.nil (final := final)).reduction ⟨⟩).completeness oracle
      final final 0 := by
  let : MeasurableSpace (Outcome oracleRoles
    (StageChain.nil (StmtIn := StmtOut) outputOracles).protocol
    (fun _ => OracleVerifier.Output StmtOut outputOracles × Wfin)
    (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  refine fun stmt w hrel => ?_
  change 1 - 0 ≤ 𝒟[oracle.experiment
    (((Provers.nil (final := final)).reduction ⟨⟩).runOutcome stmt.1 stmt.2
      w)] _
  rw [nil_runOutcome final stmt.1 stmt.2 w]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨(stmt.1, stmt.2), rfl, rfl, hrel⟩

/-- **Chain completeness.** If every stage is complete, the chain reduction is complete from the
chain's first relation to its final relation, with error `Ps.error`. -/
theorem completeness {StmtIn : Type} {B : OracleBundle}
    {c : StageChain StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : Set ((StmtIn × B.Data) × Win)} (Ps : Provers final c Win rel) :
    ∀ e : c.Compatibility, Ps.Complete →
      ∀ (challenges : QueryImpl (challengeSpec oracleRoles c.protocol) ProbComp),
        (Ps.reduction e).completeness (.ofStateless challenges)
          Ps.relIn Ps.output Ps.error := by
  induction Ps with
  | nil =>
    intro _ _ challenges
    exact nil_completeness final (.ofStateless challenges)
  | @cons StmtIn B protocol StmtMid middle V draw rest Win Wmid relMid rel P ε next ih =>
    intro e hc challenges
    rw [Complete] at hc
    exact OracleReduction.append_completeness (stage V P)
      (fun path => (next path).reduction (e.1 path))
      e.2 challenges rel relMid final
      (ε₁ := ε) (ε₂ := ⨆ path, (next path).error) (hc.1 _)
      (fun path => OracleReduction.completeness_mono
        (ih path (e.1 path) (hc.2 path) _) (le_iSup (fun path => (next path).error) path))

/-! ### Provers for appended chains -/

section append

variable {StmtIn StmtMid : Type} {B middle : OracleBundle}
  {c₁ : StageChain.Composed StmtIn B StmtMid middle}
  {c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles}
  {Win Wmid : Type} {rel : Set ((StmtIn × B.Data) × Win)}
  {relMid : Set ((StmtMid × middle.Data) × Wmid)}

/-- **Provers for an appended chain.** The provers `Ps₁` of `c₁`, which end at the relation
`relMid`, then the provers `Ps₂` of `c₂`, which start from it. The first stage of
`c₁.append c₂` is the whole chain `c₁`. Its prover is the chain prover `Ps₁.prover` and its
error is `Ps₁.error`. These are also provers of `StageChain.Composed.appendFree`, which has the same
chain. The definition is noncomputable only because it stores the error, a supremum.
`prover_append` gives its prover as a computable term, which runs under `#eval`. -/
noncomputable def append (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) :
    Provers final (c₁.append c₂).chain Win rel :=
  .cons rel Ps₁.prover Ps₁.error fun _ => Ps₂

/-- The chain prover of an appended chain runs the chain prover of `c₁` and then, from the claim
and the witness it hands over, the chain prover of `c₂`. -/
theorem prover_append (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) (stmt : StmtIn) (data : B.Data) (w : Win) :
    (Ps₁.append Ps₂).prover stmt data w =
      Generic.ProverStrategy.append (s₂ := fun _ => c₂.chain.protocol)
        (Ps₁.prover stmt data w) fun _ mid => pure (Ps₂.prover mid.1.1 mid.1.2 mid.2) :=
  rfl

/-- The provers of an appended chain are complete when the provers of both parts are. -/
theorem complete_append (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) (h₁ : Ps₁.Complete) (h₂ : Ps₂.Complete) :
    (Ps₁.append Ps₂).Complete :=
  complete_cons _ _ _ _ (fun challenges => Ps₁.completeness c₁.compatibility h₁ challenges)
    fun _ => h₂

/-- The error of an appended chain is the error of `c₁` plus the error of `c₂`, the latter as a
supremum over the paths of `c₁`, which is `0` if `c₁` has no path. -/
theorem error_append (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) :
    (Ps₁.append Ps₂).error = Ps₁.error + ⨆ _ : Path c₁.chain.protocol, Ps₂.error :=
  error_cons _ _ _ _

/-- The error of an appended chain is at most the sum of the errors of the two parts. -/
theorem error_append_le (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) :
    (Ps₁.append Ps₂).error ≤ Ps₁.error + Ps₂.error := by
  rw [error_append]
  exact add_le_add le_rfl (iSup_le fun _ => le_rfl)

/-- **Completeness of an appended chain.** If the provers of `c₁` are complete from `rel` to
`relMid` and those of `c₂` from `relMid` to `final`, the appended reduction is complete from `rel`
to `final` with the sum of the two errors, for every stateless challenge implementation. The
compatibility evidence `e` is arbitrary. The theorem therefore covers both
`StageChain.Composed.append` and `StageChain.Composed.appendFree`. -/
theorem completeness_append (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) (h₁ : Ps₁.Complete) (h₂ : Ps₂.Complete)
    (e : (c₁.append c₂).chain.Compatibility)
    (challenges : QueryImpl (challengeSpec oracleRoles (c₁.append c₂).chain.protocol) ProbComp) :
    ((Ps₁.append Ps₂).reduction e).completeness (.ofStateless challenges) rel final
      (Ps₁.error + Ps₂.error) :=
  OracleReduction.completeness_mono
    ((Ps₁.append Ps₂).completeness e (complete_append Ps₁ Ps₂ h₁ h₂) challenges)
    (error_append_le Ps₁ Ps₂)

end append

/-! ### Provers for iterated chains -/

/-- Provers for `StageChain.Composed.iterate n seg tail`. The segment provers `segP i` extend
provers of a chain `t` to provers of `seg i t`, with witnesses of type `W i.castSucc` and the
relation `R i.castSucc` before segment `i`, and `W i.succ` and `R i.succ` after it. -/
def iterate : (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} → {R : (i : Fin (n + 1)) → Set ((S i × (B i).Data) × W i)} →
    (seg : (i : Fin n) →
      StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (segP : (i : Fin n) →
      (t : StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles) →
      Provers final t.chain (W i.succ) (R i.succ) →
        Provers final (seg i t).chain (W i.castSucc) (R i.castSucc)) →
    (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles) →
    Provers final tail.chain (W (Fin.last n)) (R (Fin.last n)) →
    Provers final (StageChain.Composed.iterate n seg tail).chain (W 0) (R 0)
  | 0, _, _, _, _, _, _, _, tailP => tailP
  | n + 1, S, B, W, R, seg, segP, tail, tailP =>
    segP 0 _ (iterate n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ) (W := W ∘ Fin.succ)
      (R := fun i => R i.succ) (fun i => seg i.succ) (fun i => segP i.succ) tail tailP)

/-- **Induction over iterated provers.** A property `P i t Pt` of provers `Pt` for a chain `t`
at boundary `i` holds of the iterated provers if it holds of the tail provers and every segment
prover keeps it. -/
theorem iterate_induction :
    (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} → {R : (i : Fin (n + 1)) → Set ((S i × (B i).Data) × W i)} →
    (seg : (i : Fin n) →
      StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles →
      StageChain.Composed (S i.castSucc) (B i.castSucc) StmtOut outputOracles) →
    (segP : (i : Fin n) →
      (t : StageChain.Composed (S i.succ) (B i.succ) StmtOut outputOracles) →
      Provers final t.chain (W i.succ) (R i.succ) →
        Provers final (seg i t).chain (W i.castSucc) (R i.castSucc)) →
    (P : (i : Fin (n + 1)) →
      (t : StageChain.Composed (S i) (B i) StmtOut outputOracles) →
      Provers final t.chain (W i) (R i) → Prop) →
    (∀ i t (Pt : Provers final t.chain (W i.succ) (R i.succ)), P i.succ t Pt →
      P i.castSucc (seg i t) (segP i t Pt)) →
    (tail : StageChain.Composed (S (Fin.last n)) (B (Fin.last n)) StmtOut outputOracles) →
    (tailP : Provers final tail.chain (W (Fin.last n)) (R (Fin.last n))) →
    P (Fin.last n) tail tailP →
    P 0 (StageChain.Composed.iterate n seg tail) (iterate n seg segP tail tailP)
  | 0, _, _, _, _, _, _, _, _, _, _, htail => htail
  | n + 1, S, B, W, R, seg, segP, P, hseg, tail, tailP, htail =>
    hseg 0 _ _ (iterate_induction n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ)
      (W := W ∘ Fin.succ) (R := fun i => R i.succ) (fun i => seg i.succ) (fun i => segP i.succ)
      (fun i => P i.succ) (fun i t Pt => hseg i.succ t Pt) tail tailP htail)

/-! ### Provers for count-down chains -/

section iterateDown

variable {S : ℕ → Type} {B : ℕ → OracleBundle}
  {c : (k : ℕ) → StageChain (S k) (B k) StmtOut outputOracles} {W : ℕ → Type}
  {R : (k : ℕ) → Set ((S k × (B k).Data) × W k)}

/-- **Provers for a count-down family of chains.** `c k` is the chain with `k` segments left, as
in `StageChain.Composed.iterateDownFree`, and `R k` and `W k` are the relation and witness type it
starts from. From provers `base` for `c 0` and a builder `step k` that extends provers of `c k` to
provers of `c (k + 1)`, this gives provers of every `c k`. The family `c` is arbitrary: it need not
come from `StageChain.Composed.iterateDownFree`, only be indexed by the number of segments left. -/
def iterateDown
    (step : (k : ℕ) → Provers final (c k) (W k) (R k) → Provers final (c (k + 1)) (W (k + 1))
      (R (k + 1)))
    (base : Provers final (c 0) (W 0) (R 0)) : (k : ℕ) → Provers final (c k) (W k) (R k)
  | 0 => base
  | k + 1 => step k (iterateDown step base k)

/-- Count-down provers are complete if the provers with no segments left are complete and every
segment builder keeps completeness. -/
theorem iterateDown_complete
    (step : (k : ℕ) → Provers final (c k) (W k) (R k) → Provers final (c (k + 1)) (W (k + 1))
      (R (k + 1)))
    (base : Provers final (c 0) (W 0) (R 0))
    (hstep : ∀ k (Ps : Provers final (c k) (W k) (R k)), Ps.Complete → (step k Ps).Complete)
    (hbase : base.Complete) : ∀ k, (iterateDown step base k).Complete
  | 0 => hbase
  | k + 1 => hstep k _ (iterateDown_complete step base hstep hbase k)

/-- The error of count-down provers with `k` segments left is at most `k • e` plus the error of
`base`, if every segment builder adds at most `e` to the error of the provers it extends. -/
theorem iterateDown_error_le
    (step : (k : ℕ) → Provers final (c k) (W k) (R k) → Provers final (c (k + 1)) (W (k + 1))
      (R (k + 1)))
    (base : Provers final (c 0) (W 0) (R 0)) {e : ℝ≥0∞}
    (hstep : ∀ k (Ps : Provers final (c k) (W k) (R k)), (step k Ps).error ≤ e + Ps.error) :
    ∀ k, (iterateDown step base k).error ≤ k • e + base.error
  | 0 => by simp [iterateDown]
  | k + 1 => (hstep k _).trans <| by
    rw [succ_nsmul', add_assoc]
    exact add_le_add_right (iterateDown_error_le step base hstep k) e

end iterateDown

end StageChain.Provers

end Interactive
