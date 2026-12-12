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

* `StageChain.Provers final c Win rel`: an honest prover for each stage of the chain `c`, starting
  from the relation `rel` with witnesses of type `Win` and ending at the final relation `final`.
  It holds only the provers, so it runs when they do.
* `StageChain.Provers.reduction`: the chain as one oracle reduction.
* `StageChain.Provers.Complete`: the provers are complete with error `ε`: every stage is complete
  for every challenge sampler with an error `ε₀`, and the rest of the chain with an error `ε'`, at
  every path of the stage, where `ε₀ + ε' ≤ ε`.
* `StageChain.Provers.iterate`: provers for `StageChain.Composed.iterate` and
  `StageChain.Composed.ofFinThen`, from one prover builder per segment.
* `StageChain.Provers.iterateDown`: provers for a count-down family of chains, such as
  `StageChain.Composed.iterateDownFree`, from provers of the chain with no segments left and one
  prover builder per segment.
* `StageChain.Provers.append`: provers for `StageChain.Composed.append` and
  `StageChain.Composed.appendFree`, from provers of the two parts.

## Main statements

* `StageChain.Provers.completeness`: a chain is complete with error `ε` if its provers satisfy
  `Complete ε`.
* `StageChain.Provers.reduction_cons`: the chain's reduction is the nested
  `OracleReduction.append` of its stages.
* `StageChain.Provers.complete_cons`: unfolding `Complete` at a chain that is not syntactically a
  `cons`.
* `StageChain.Provers.Complete.mono`: completeness with an error gives completeness with any
  larger error.
* `StageChain.Provers.iterate_induction`: induction over `iterate` at symbolic length.
* `StageChain.Provers.iterateDown_complete`: the count-down provers with `k` segments left are
  complete with error `k • e` plus the error of the provers with no segments left, if every
  segment builder adds at most `e`.
* `StageChain.Provers.complete_append`: the provers of an appended chain are complete with the sum
  of the errors of its two parts.
* `StageChain.Provers.completeness_append`: an appended chain is complete with the sum of the
  errors of its two parts.

## Implementation notes

An appended chain `c₁.append c₂` has the whole chain `c₁` as its first stage, so
`StageChain.Provers.append` is `cons` with the chain prover of `c₁`. A protocol built from several
stages and chains gets its provers by `cons` and `append` part by part, its completeness by
`complete_cons` and `complete_append`, and `StageChain.Provers.completeness` once for the whole.

`Provers` holds no errors. The errors are a parameter of `Complete`, which is a proposition, so the
provers of a chain, an appended chain or an iterated chain are executable data whenever the stage
provers are. The error of the rest of a chain is one bound for every path of the first stage,
since `OracleReduction.append_completeness` takes one suffix error. A chain whose rest has
different errors on different paths is complete with their supremum as that bound.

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
with a witness of type `Wmid`. The provers of the rest of the chain start from the same relation
`relMid` at every path. The empty chain starts from `final`. The completeness errors are not part
of the provers: `Complete` takes them. -/
inductive StageChain.Provers {StmtOut : Type} {outputOracles : OracleBundle} {Wfin : Type}
    (final : Set ((StmtOut × outputOracles.Data) × Wfin)) :
    {StmtIn : Type} → {B : OracleBundle} → StageChain StmtIn B StmtOut outputOracles →
      (Win : Type) → (Set ((StmtIn × B.Data) × Win)) → Type 1
  | nil : Provers final (StageChain.nil (StmtIn := StmtOut) outputOracles) Wfin final
  | cons {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocolSpec} {StmtMid : Type}
      {middle : OracleBundle} {V : OracleVerifier protocol StmtIn StmtMid B middle}
      {draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
        oracleRoles protocol c)}
      {rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
      {Win Wmid : Type} {relMid : Set ((StmtMid × middle.Data) × Wmid)}
      (rel : Set ((StmtIn × B.Data) × Win))
      (prover : OracleProver protocol StmtIn B Win StmtMid middle Wmid)
      (next : (path : Path protocol) → Provers final (rest path) Wmid relMid) :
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
    OracleProver c.protocolSpec StmtIn B Win StmtOut outputOracles Wfin
  | _, _, _, _, _, .nil, stmt, data, w =>
    show OracleComp unifSpec _ from pure ((stmt, data), w)
  | _, _, .cons _ _ _ rest, _, _, .cons _ P next, stmt, data, w =>
    Generic.ProverStrategy.append (s₂ := fun path => (rest path).protocolSpec)
      (P stmt data w) fun tr mid =>
      pure ((next (Generic.Transcript.path tr)).prover mid.1.1 mid.1.2 mid.2)

/-- The chain as one oracle reduction: the chain prover and the composed verifier. -/
def reduction {StmtIn : Type} {B : OracleBundle}
    {c : StageChain StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : Set ((StmtIn × B.Data) × Win)} (Ps : Provers final c Win rel) (e : c.Compatibility) :
    OracleReduction c.protocolSpec StmtIn B Win StmtOut outputOracles Wfin :=
  ⟨Ps.prover, c.verifier e⟩

section cons

variable {StmtIn : Type} {B : OracleBundle} {protocol : OracleProtocolSpec} {StmtMid : Type}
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
    (next : (path' : Path protocol) → Provers final (rest path') Wmid relMid)
    (e : ∀ path', (rest path').Compatibility)
    (compatible : OracleVerifier.OutputCompatibility V fun path' => (rest path').verifier
      (e path')) :
    (Provers.cons (V := V) (draw := draw) rel P next).reduction ⟨e, compatible⟩ =
      (stage V P).append (fun path' => (next path').reduction (e path')) compatible :=
  rfl

end cons

/-! ### Chain completeness -/

/-- **The provers are complete with error `ε`.** The chain of no stages is complete with every
error. A chain with a first stage is complete with `ε` if, for some `ε₀` and `ε'` with
`ε₀ + ε' ≤ ε`, the first stage is complete from its relation to the relation that the rest starts
from with error `ε₀` for every challenge sampler, and the rest is complete with `ε'` at every path
of the first stage. -/
def Complete :
    {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : Set ((StmtIn × B.Data) × Win)} → Provers final c Win rel → ℝ≥0∞ → Prop
  | _, _, _, _, _, .nil, _ => True
  | _, _, .cons protocol V _ _, _, _, .cons (relMid := relMid) rel P next, ε =>
    ∃ ε₀ ε', ε₀ + ε' ≤ ε ∧
      (∀ challenges : QueryImpl (challengeSpec oracleRoles protocol) ProbComp,
        (stage V P).completeness (.ofStateless challenges) rel relMid ε₀) ∧
      ∀ path, (next path).Complete ε'

/-- A chain with a first stage is complete with `ε₀ + ε'` when the stage is complete with `ε₀` for
every challenge sampler and the rest is complete with `ε'` at every path. -/
theorem complete_cons {StmtIn : Type}
    {B : OracleBundle} {protocol : OracleProtocolSpec} {StmtMid : Type} {middle : OracleBundle}
    {V : OracleVerifier protocol StmtIn StmtMid B middle}
    {draw : (c : ChallengeNode oracleRoles protocol) → ProbComp (challengeSpec
      oracleRoles protocol c)}
    {rest : (path : Path protocol) → StageChain StmtMid middle StmtOut outputOracles}
    {Win Wmid : Type} {relMid : Set ((StmtMid × middle.Data) × Wmid)}
    (rel : Set ((StmtIn × B.Data) × Win))
    (P : OracleProver protocol StmtIn B Win StmtMid middle Wmid)
    (next : (path : Path protocol) → Provers final (rest path) Wmid relMid) {ε₀ ε' : ℝ≥0∞}
    (hstage : ∀ challenges : QueryImpl (challengeSpec oracleRoles protocol) ProbComp,
      (stage V P).completeness (.ofStateless challenges) rel relMid ε₀)
    (hnext : ∀ path, (next path).Complete ε') :
    (Provers.cons (V := V) (draw := draw) rel P next).Complete (ε₀ + ε') := by
  rw [Complete]
  exact ⟨ε₀, ε', le_rfl, hstage, hnext⟩

/-- Provers complete with an error are complete with every larger error. -/
theorem Complete.mono : {StmtIn : Type} → {B : OracleBundle} →
    {c : StageChain StmtIn B StmtOut outputOracles} → {Win : Type} →
    {rel : Set ((StmtIn × B.Data) × Win)} → {Ps : Provers final c Win rel} → {ε ε' : ℝ≥0∞} →
    Ps.Complete ε → ε ≤ ε' → Ps.Complete ε'
  | _, _, _, _, _, .nil, _, _, _, _ => trivial
  | _, _, .cons _ _ _ _, _, _, .cons _ _ _, _, _, h, hle => by
    rw [Complete] at h ⊢
    obtain ⟨ε₀, ε₁, hsum, hstage, hnext⟩ := h
    exact ⟨ε₀, ε₁, hsum.trans hle, hstage, hnext⟩

/-- The chain of no stages runs to one outcome: the verifier accepts the input claim and the
prover hands over the input claim with the input witness. -/
theorem nil_runOutcome (final : Set ((StmtOut × outputOracles.Data) × Wfin))
    (stmt : StmtOut) (data : outputOracles.Data) (w : Wfin) :
    ((Provers.nil (final := final)).reduction ⟨⟩).runOutcome stmt data w =
      pure ⟨⟨⟩, ((stmt, data), w), some (stmt, data)⟩ := by
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq_verifyOn]
  simp only [TwoParty.Lens.run, Generic.ProverStrategy.simulate, reduction, prover,
    StageChain.protocolSpec]
  erw [Interaction.TwoParty.Lens.runWith_pure (m := OracleComp
    (unifSpec + challengeSpec oracleRoles
      (StageChain.nil (StmtIn := StmtOut) outputOracles).protocolSpec))]
  rfl

/-- The chain of no stages is complete with error `0`: it accepts its input claim, and the prover
hands over the input witness. -/
theorem nil_completeness (final : Set ((StmtOut × outputOracles.Data) × Wfin))
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles
      (StageChain.nil (StmtIn := StmtOut) outputOracles).protocolSpec)) :
    ((Provers.nil (final := final)).reduction ⟨⟩).completeness oracle
      final final 0 := by
  let : MeasurableSpace (Outcome oracleRoles
    (StageChain.nil (StmtIn := StmtOut) outputOracles).protocolSpec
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

/-- **Chain completeness.** If the provers are complete with error `ε`, the chain reduction is
complete from the chain's first relation to its final relation with error `ε`. -/
theorem completeness {StmtIn : Type} {B : OracleBundle}
    {c : StageChain StmtIn B StmtOut outputOracles} {Win : Type}
    {rel : Set ((StmtIn × B.Data) × Win)} (Ps : Provers final c Win rel) :
    ∀ (e : c.Compatibility) {ε : ℝ≥0∞}, Ps.Complete ε →
      ∀ (challenges : QueryImpl (challengeSpec oracleRoles c.protocolSpec) ProbComp),
        (Ps.reduction e).completeness (.ofStateless challenges) Ps.relIn Ps.output ε := by
  induction Ps with
  | nil =>
    intro _ ε _ challenges
    exact OracleReduction.completeness_mono (nil_completeness final (.ofStateless challenges))
      zero_le
  | @cons StmtIn B protocol StmtMid middle V draw rest Win Wmid relMid rel P next ih =>
    intro e ε hc challenges
    rw [Complete] at hc
    obtain ⟨ε₀, ε', hle, hstage, hnext⟩ := hc
    exact OracleReduction.completeness_mono
      (OracleReduction.append_completeness (stage V P)
        (fun path => (next path).reduction (e.1 path))
        e.2 challenges rel relMid final (ε₁ := ε₀) (ε₂ := ε') (hstage _)
        (fun path => ih path (e.1 path) (hnext path) _))
      hle

/-! ### Provers for appended chains -/

section append

variable {StmtIn StmtMid : Type} {B middle : OracleBundle}
  {c₁ : StageChain.Composed StmtIn B StmtMid middle}
  {c₂ : StageChain.Composed StmtMid middle StmtOut outputOracles}
  {Win Wmid : Type} {rel : Set ((StmtIn × B.Data) × Win)}
  {relMid : Set ((StmtMid × middle.Data) × Wmid)}

/-- **Provers for an appended chain.** The provers `Ps₁` of `c₁`, which end at the relation
`relMid`, then the provers `Ps₂` of `c₂`, which start from it. The first stage of
`c₁.append c₂` is the whole chain `c₁`, and its prover is the chain prover `Ps₁.prover`. These are
also provers of `StageChain.Composed.appendFree`, which has the same chain. The definition holds
only provers, so the appended prover runs, under `#eval` for example, when `Ps₁` and `Ps₂` do. -/
def append (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) :
    Provers final (c₁.append c₂).chain Win rel :=
  .cons rel Ps₁.prover fun _ => Ps₂

/-- The chain prover of an appended chain runs the chain prover of `c₁` and then, from the claim
and the witness it hands over, the chain prover of `c₂`. -/
theorem prover_append (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) (stmt : StmtIn) (data : B.Data) (w : Win) :
    (Ps₁.append Ps₂).prover stmt data w =
      Generic.ProverStrategy.append (s₂ := fun _ => c₂.chain.protocolSpec)
        (Ps₁.prover stmt data w) fun _ mid => pure (Ps₂.prover mid.1.1 mid.1.2 mid.2) :=
  rfl

/-- The provers of an appended chain are complete with error `ε₁ + ε₂` when the provers of `c₁`
are complete with `ε₁` and those of `c₂` with `ε₂`. -/
theorem complete_append {ε₁ ε₂ : ℝ≥0∞} (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) (h₁ : Ps₁.Complete ε₁) (h₂ : Ps₂.Complete ε₂) :
    (Ps₁.append Ps₂).Complete (ε₁ + ε₂) :=
  complete_cons _ _ _ (fun challenges => Ps₁.completeness c₁.compatibility h₁ challenges)
    fun _ => h₂

/-- **Completeness of an appended chain.** If the provers of `c₁` are complete from `rel` to
`relMid` with error `ε₁` and those of `c₂` from `relMid` to `final` with error `ε₂`, the appended
reduction is complete from `rel` to `final` with error `ε₁ + ε₂`, for every stateless challenge
implementation. The compatibility evidence `e` is arbitrary. The theorem therefore covers both
`StageChain.Composed.append` and `StageChain.Composed.appendFree`. -/
theorem completeness_append {ε₁ ε₂ : ℝ≥0∞} (Ps₁ : Provers relMid c₁.chain Win rel)
    (Ps₂ : Provers final c₂.chain Wmid relMid) (h₁ : Ps₁.Complete ε₁) (h₂ : Ps₂.Complete ε₂)
    (e : (c₁.append c₂).chain.Compatibility)
    (challenges : QueryImpl (challengeSpec oracleRoles (c₁.append c₂).chain.protocolSpec)
      ProbComp) :
    ((Ps₁.append Ps₂).reduction e).completeness (.ofStateless challenges) rel final
      (ε₁ + ε₂) :=
  (Ps₁.append Ps₂).completeness e (complete_append Ps₁ Ps₂ h₁ h₂) challenges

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

/-- **Completeness of count-down provers.** If the provers with no segments left are complete
with error `ε`, and every segment builder turns provers complete with an error `ε'` into provers
complete with `e + ε'`, then the provers with `k` segments left are complete with `k • e + ε`. -/
theorem iterateDown_complete
    (step : (k : ℕ) → Provers final (c k) (W k) (R k) → Provers final (c (k + 1)) (W (k + 1))
      (R (k + 1)))
    (base : Provers final (c 0) (W 0) (R 0)) {e ε : ℝ≥0∞}
    (hstep : ∀ k (Ps : Provers final (c k) (W k) (R k)) ε', Ps.Complete ε' →
      (step k Ps).Complete (e + ε'))
    (hbase : base.Complete ε) : ∀ k, (iterateDown step base k).Complete (k • e + ε)
  | 0 => by simpa [iterateDown] using hbase
  | k + 1 => by
    rw [succ_nsmul', add_assoc]
    exact hstep k _ _ (iterateDown_complete step base hstep hbase k)

end iterateDown

end StageChain.Provers

end Interactive
