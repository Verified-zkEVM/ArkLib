/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Routing
public import ArkLib.Interactive.Security.Composition.Experiment
public import ArkLib.Interactive.Security.Soundness
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.EvalDist.Monad.Disagreement.Measure
public import VCVio.OracleComp.StatefulOracle.Basic

/-!
# Composition soundness

The composed verifier runs `V₁` from `L_in` to `L_mid` and feeds its accepted output to `V₂`,
which runs from `L_mid` to `L_out`. On a false input, `ε₁` bounds the chance that `V₁` accepts
a true intermediate statement. From an admissible false intermediate statement, `ε₂` bounds
the chance that `V₂` accepts a true output, uniformly in the state left by the prefix.

The classical experiment orders coins, world, then challenges. The verifier queries the world.

## The main result

`Verifier.append_soundness_of_soundness` bounds `V₁.append V₂` by `ε₁ + δ + ε₂` with two
additional conditions.

* **`δ`** bounds the probability that `V₁` accepts an intermediate statement outside the
  promise of `middle`, where `V₂`'s soundness says nothing. `δ = 0` when every statement `V₁`
  can accept is admissible (`Verifier.append_soundness_of_soundness_of_admissible`).
* **`hreorder`.** The composed verifier takes `V₁`'s decision at the end of the whole run, after
  the suffix interaction, which may change the shared ambient state. The premise says that
  deciding at the boundary instead gives the same verdict distribution. It holds when `V₁`'s
  decision makes no ambient queries (`_of_pure`) and when the ambient oracles keep no state
  (`_of_stateless`).

`V₂`'s soundness is required from every ambient state, since the prefix run may leave any.

## More general forms

* `Verifier.append_soundness` and `OracleVerifier.append_soundness_ae` take a bound `ε₂` on the
  resumed run from almost every boundary instead of standalone soundness of `V₂`. The boundary
  is the prefix transcript, the prover's suffix strategy and the ambient state.
* The `_weighted_ae` forms let the suffix error depend on the boundary and integrate it over the
  boundary distribution.
* The `_runtime` forms state the bound for a persistent `StatefulOracle`, through VCVio's
  `StatefulOracle.run_bind_success_le` (`_ae`: `run_bind_success_le_ae`).

## The seam theorems

The first section works for any counterpart, not only a verifier. A prover on the composed
protocol splits at the seam into a prover on `protocol₁` that returns its suffix strategy, private
memory included (`run_appendFlat_splitPrefix`). The `run_appendFlat_soundness*` theorems bound
the composed success by an exceptional event at the boundary plus the suffix error averaged
over the boundary distribution. `Verifier.run_eq_bind` and `OracleVerifier.run_eq_bind` write a
verifier's composed run in this form.
-/

@[expose] public section

universe uA

namespace Interactive
open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

/-! ## Seam theorems for arbitrary counterparts -/

/-- The actual append boundary: the prefix transcript, the prover's returned suffix strategy and
the counterpart's midpoint output. The continuation carries the prover's private memory and
effects. -/
abbrev AppendBoundary {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (m : Type → Type) (protocol₁ : FreeM P Unit) (protocol₂ : Path protocol₁ → FreeM P Unit)
    (OutP : Transcript roles (protocol₁.append protocol₂) → Type) (MidC : Transcript roles
      protocol₁ → Type) :=
  (tr : Transcript roles protocol₁) ×
    Focal roles m (protocol₂ tr.path)
      (fun tail => OutP (Transcript.append protocol₁ protocol₂ tr tail)) × MidC tr

section seam
variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {m : Type → Type} [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
  {protocol₁ : FreeM P PUnit} {protocol₂ : Path protocol₁ → FreeM P PUnit}
  {MidC : Transcript roles protocol₁ → Type} {OutP OutC : Transcript roles (protocol₁.append
    protocol₂) → Type}

variable (prover : Focal roles m (protocol₁.append protocol₂) OutP)
  (counterpart₁ : PureEnd roles m .counterpart protocol₁ MidC)
  (counterpart₂ : (tr : Transcript roles protocol₁) → MidC tr →
    Counterpart roles m (protocol₂ tr.path)
      (fun tail => OutC (Transcript.append protocol₁ protocol₂ tr tail)))
  (Exceptional : AppendBoundary roles m protocol₁ protocol₂ OutP MidC → Prop)
  (Success : (tr : Transcript roles (protocol₁.append protocol₂)) → OutC tr → Prop)

/-- Run `finish` after the whole interaction and bound the success of its returned value.

For this fixed whole prover, the suffix error is averaged over the actual prefix boundaries
outside `Exceptional`, and the probability of `Exceptional` is charged separately. The suffix
premise includes `finish`, which receives the full transcript and both outputs, so it covers a
final verifier action that may query oracles or reject. The premise only holds almost
everywhere. Neither phase nor `finish` must be lossless, and no commutativity of effects is
required. -/
theorem run_appendFlat_soundness_weighted_ae_finish {α : Type}
    (finish : (tr : Transcript roles (protocol₁.append protocol₂)) → OutP tr → OutC tr → m α)
    (FinalSuccess : α → Prop) (error : AppendBoundary roles m protocol₁ protocol₂ OutP MidC → ℝ≥0∞)
    (hsuffix : letI : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
      ∀ᵐ b ∂𝒟[Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
        counterpart₁.toStrategy], ¬ Exceptional b →
          Pr{let value ← (do
            let result ← Interaction.TwoParty.Lens.run _ b.2.1 (counterpart₂ b.1 b.2.2)
            finish (Transcript.append protocol₁ protocol₂ b.1 result.1) result.2.1
              result.2.2)}[FinalSuccess value] ≤ error b) :
    let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
    Pr{let value ← (do
      let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)
      finish result.1 result.2.1 result.2.2)}[FinalSuccess value] ≤
      Pr{let b ← (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
          counterpart₁.toStrategy)}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b
          ∂𝒟[TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover) counterpart₁.toStrategy] := by
  let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
  have execution : (do
      let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)
      finish result.1 result.2.1 result.2.2) = (do
      let b ← Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
        counterpart₁.toStrategy
      let result ← Interaction.TwoParty.Lens.run _ b.2.1 (counterpart₂ b.1 b.2.2)
      finish (Transcript.append protocol₁ protocol₂ b.1 result.1) result.2.1 result.2.2) := by
    rw [run_appendFlat_splitPrefix]
    simp only [bind_assoc, LawfulMonad.pure_bind]
  rw [execution]
  exact prEvent_bind_le_prEvent_add_lintegral_ae _ _ Exceptional FinalSuccess error hsuffix

/-- For one whole prover, the branch-dependent suffix errors are averaged over its actual prefix
boundaries outside `Exceptional`, and `Exceptional` is charged. The suffix premise only holds
almost everywhere, so it may fail at a structurally supported boundary of zero mass. -/
theorem run_appendFlat_soundness_weighted_ae
    (error : AppendBoundary roles m protocol₁ protocol₂ OutP MidC → ℝ≥0∞)
    (hsuffix : letI : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
      ∀ᵐ b ∂𝒟[Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
        counterpart₁.toStrategy], ¬ Exceptional b →
          Pr{let result ← (Interaction.TwoParty.Lens.run _ b.2.1 (counterpart₂ b.1 b.2.2))}[Success
              (Transcript.append protocol₁ protocol₂ b.1 result.1) result.2.2] ≤ error b) :
    let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
    Pr{let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)}[Success result.1 result.2.2] ≤
      Pr{let b ← (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
          counterpart₁.toStrategy)}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b
          ∂𝒟[TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover) counterpart₁.toStrategy] := by
  let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
  have h := run_appendFlat_soundness_weighted_ae_finish prover counterpart₁ counterpart₂
    Exceptional (fun tr _ out => pure (⟨tr, out⟩ : (tr : Transcript roles (protocol₁.append
      protocol₂)) × OutC tr))
    (fun result => Success result.1 result.2) error
    (by simpa only [bind_assoc, LawfulMonad.pure_bind, prEvent_norm] using hsuffix)
  simpa only [bind_assoc, LawfulMonad.pure_bind, prEvent_norm] using h

/-- The weighted bound of `run_appendFlat_soundness_weighted_ae`, with the suffix premise
required at every boundary in the support of this whole prover's prefix run, including the
actual returned continuation. Unlike the premise of `run_appendFlat_soundness_weighted_ae`, this
premise also covers supported boundaries of zero mass. -/
theorem run_appendFlat_soundness_weighted_of_support [MonadAttach m] [WeaklyLawfulMonadAttach m]
    (error : AppendBoundary roles m protocol₁ protocol₂ OutP MidC → ℝ≥0∞) (hsuffix : ∀ b ∈ support
        (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
          counterpart₁.toStrategy), ¬ Exceptional b →
        Pr{let result ← (Interaction.TwoParty.Lens.run _ b.2.1 (counterpart₂ b.1 b.2.2))}[Success
            (Transcript.append protocol₁ protocol₂ b.1 result.1) result.2.2] ≤ error b) :
    let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
    Pr{let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)}[Success result.1 result.2.2] ≤
      Pr{let b ← (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
          counterpart₁.toStrategy)}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b
          ∂𝒟[TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover) counterpart₁.toStrategy] := by
  let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
  apply run_appendFlat_soundness_weighted_ae prover counterpart₁ counterpart₂ Exceptional Success
  exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hsuffix

/-- For a fixed whole prover, the composed counterpart succeeds with probability at most
`ε₁ + ε₂`. The premises: this prover's prefix run reaches `Exceptional` with probability at most
`ε₁`, and from almost every boundary outside `Exceptional` under that run's distribution, the
suffix succeeds with probability at most `ε₂`. -/
theorem run_appendFlat_soundness_ae (ε₁ ε₂ : ℝ≥0∞)
    (hprefix : Pr{let b ← (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
      counterpart₁.toStrategy)}[Exceptional b] ≤ ε₁)
    (hsuffix : letI : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
      ∀ᵐ b ∂𝒟[Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
        counterpart₁.toStrategy], ¬ Exceptional b →
          Pr{let result ← (Interaction.TwoParty.Lens.run _ b.2.1 (counterpart₂ b.1 b.2.2))}[Success
              (Transcript.append protocol₁ protocol₂ b.1 result.1) result.2.2] ≤ ε₂) :
    Pr{let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)}[Success result.1 result.2.2] ≤
      ε₁ + ε₂ := by
  let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
  refine (run_appendFlat_soundness_weighted_ae prover counterpart₁ counterpart₂ Exceptional
    Success (fun _ => ε₂) hsuffix).trans (add_le_add hprefix ?_)
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' ((measure_mono (Set.subset_univ _)).trans
    (evalDist_apply_univ_le_one _))

/-- For a fixed whole prover, the composed counterpart succeeds with probability at most
`ε₁ + ε₂`. The premises: this prover's prefix run reaches `Exceptional` with probability at most
`ε₁`, and from every boundary outside `Exceptional` in the support of that run, the suffix
succeeds with probability at most `ε₂`. -/
theorem run_appendFlat_soundness_of_support
    [MonadAttach m] [WeaklyLawfulMonadAttach m] (ε₁ ε₂ : ℝ≥0∞)
    (hprefix : Pr{let b ← (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
      counterpart₁.toStrategy)}[Exceptional b] ≤ ε₁) (hsuffix : ∀ b ∈ support
        (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
          counterpart₁.toStrategy), ¬ Exceptional b →
        Pr{let result ← (Interaction.TwoParty.Lens.run _ b.2.1 (counterpart₂ b.1 b.2.2))}[Success
            (Transcript.append protocol₁ protocol₂ b.1 result.1) result.2.2] ≤ ε₂) :
    Pr{let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)}[Success result.1 result.2.2] ≤
      ε₁ + ε₂ := by
  let : MeasurableSpace (AppendBoundary roles m protocol₁ protocol₂ OutP MidC) := ⊤
  apply run_appendFlat_soundness_ae prover counterpart₁ counterpart₂ Exceptional Success
    ε₁ ε₂ hprefix
  exact evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hsuffix

/-- For a fixed whole prover, the composed counterpart succeeds with probability at most
`ε₁ + ε₂`. The premises: this prover's prefix run reaches `Exceptional` with probability at most
`ε₁`, and from every boundary outside `Exceptional`, the suffix succeeds with probability at most
`ε₂`. -/
theorem run_appendFlat_soundness_fixed (ε₁ ε₂ : ℝ≥0∞)
    (hprefix : Pr{let b ← (Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix prover)
      counterpart₁.toStrategy)}[Exceptional b] ≤ ε₁) (hsuffix : ∀ b, ¬ Exceptional b →
      Pr{let result ← (Interaction.TwoParty.Lens.run _ b.2.1 (counterpart₂ b.1 b.2.2))}[Success
          (Transcript.append protocol₁ protocol₂ b.1 result.1) result.2.2] ≤ ε₂) :
    Pr{let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)}[Success result.1 result.2.2] ≤
      ε₁ + ε₂ :=
  run_appendFlat_soundness_ae prover counterpart₁ counterpart₂ Exceptional Success ε₁ ε₂ hprefix
    (Filter.Eventually.of_forall hsuffix)

omit prover Exceptional in
/-- Prefix truth transitions and suffix soundness bound the success of the composed counterpart
against every whole prover. Prefix outputs retain arbitrary suffix strategies, so suffix
soundness covers every private continuation the prefix can return. The suffix hypothesis covers
every false prefix transcript and midpoint, reachable or not. -/
theorem run_appendFlat_soundness (prover : Focal roles m (protocol₁.append protocol₂) OutP)
    (Good : (tr : Transcript roles protocol₁) → MidC tr → Prop) (ε₁ ε₂ : ℝ≥0∞)
    (hprefix : ∀ strategy : Focal roles m protocol₁ (fun tr => Focal roles m (protocol₂
      (Transcript.path tr)) (fun tail => OutP (Transcript.append protocol₁ protocol₂ tr tail))),
      Pr{let result ← (Interaction.TwoParty.Lens.run protocol₁ strategy
        counterpart₁.toStrategy)}[Good result.1 result.2.2] ≤ ε₁)
    (hsuffix : ∀ (tr : Transcript roles protocol₁) (mid : MidC tr), ¬ Good tr mid →
      ∀ strategy : Focal roles m (protocol₂ tr.path)
          (fun tail => OutP (Transcript.append protocol₁ protocol₂ tr tail)),
        Pr{let result ← (Interaction.TwoParty.Lens.run _ strategy
          (counterpart₂ tr mid))}[Success (Transcript.append protocol₁ protocol₂ tr result.1)
            result.2.2] ≤ ε₂) :
    Pr{let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)}[Success result.1 result.2.2] ≤
      ε₁ + ε₂ :=
  run_appendFlat_soundness_fixed prover counterpart₁ counterpart₂ (fun b => Good b.1 b.2.2)
    Success ε₁ ε₂ (hprefix (Focal.splitPrefix prover))
    (fun b hfalse => hsuffix b.1 b.2.2 hfalse b.2.1)

omit prover Exceptional in
/-- If suffix soundness applies only to admissible false midpoints, additionally charge the
probability `δ` of leaving that domain, for `ε₁ + δ + ε₂`. The suffix hypothesis covers every
admissible false prefix transcript and midpoint, reachable or not. -/
theorem run_appendFlat_soundness_of_admissible (prover : Focal roles m (protocol₁.append protocol₂)
    OutP) (Good Admissible : (tr : Transcript roles protocol₁) → MidC tr → Prop) (ε₁ δ ε₂ : ℝ≥0∞)
    (hprefix : ∀ strategy : Focal roles m protocol₁ (fun tr => Focal roles m (protocol₂
      (Transcript.path tr)) (fun tail => OutP (Transcript.append protocol₁ protocol₂ tr tail))),
      Pr{let result ← (Interaction.TwoParty.Lens.run protocol₁ strategy
        counterpart₁.toStrategy)}[Good result.1 result.2.2] ≤ ε₁)
    (hadmissible : ∀ strategy : Focal roles m protocol₁ (fun tr =>
        Focal roles m (protocol₂ (Transcript.path tr))
          (fun tail => OutP (Transcript.append protocol₁ protocol₂ tr tail))),
      Pr{let result ← (Interaction.TwoParty.Lens.run protocol₁ strategy
        counterpart₁.toStrategy)}[¬ Admissible result.1 result.2.2] ≤ δ)
    (hsuffix : ∀ (tr : Transcript roles protocol₁) (mid : MidC tr), ¬ Good tr mid → Admissible tr
      mid → ∀ strategy : Focal roles m (protocol₂ tr.path)
          (fun tail => OutP (Transcript.append protocol₁ protocol₂ tr tail)),
        Pr{let result ← (Interaction.TwoParty.Lens.run _ strategy
          (counterpart₂ tr mid))}[Success (Transcript.append protocol₁ protocol₂ tr result.1)
            result.2.2] ≤ ε₂) :
    Pr{let result ← Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) prover
        (Counterpart.appendFlat counterpart₁ counterpart₂)}[Success result.1 result.2.2] ≤
      ε₁ + δ + ε₂ := by
  classical
  apply run_appendFlat_soundness counterpart₁ counterpart₂ Success prover
    (fun tr mid => Good tr mid ∨ ¬ Admissible tr mid) (ε₁ + δ) ε₂
  · intro strategy
    exact (prEvent_or_le (TwoParty.Lens.run protocol₁ strategy counterpart₁.toStrategy) _ _).trans
      (add_le_add (hprefix strategy) (hadmissible strategy))
  · intro tr mid hfalse strategy
    exact hsuffix tr mid (fun hgood => hfalse (Or.inl hgood))
      (not_not.mp (fun hbad => hfalse (Or.inr hbad))) strategy
end seam

/-! ## End-decided runs split at the append boundary -/

section runs
variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- The append boundary of a run: the prefix transcript and the continuation the whole prover
returns, over the full run interface of the appended protocol. -/
abbrev RunBoundary {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (protocol₁ : FreeM P Unit) (protocol₂ : Path protocol₁ → FreeM P Unit)
    (ProverOut : Transcript roles (protocol₁.append protocol₂) → Type) :=
  AppendBoundary roles (OracleComp (ambient + challengeSpec roles (protocol₁.append protocol₂)))
    protocol₁ protocol₂ ProverOut
    (fun _ => PUnit)

/-- The prefix interaction of a run on an appended protocol. It returns the actual append
boundary: the prefix transcript and the continuation the whole prover returns, which keeps the
prover's private memory. Ambient and challenge queries go to the full run interface. -/
def appendPrefixRun {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
    {ProverOut : Transcript roles (protocol₁.append protocol₂) → Type}
    (prover : Prover roles ambient (protocol₁.append protocol₂) ProverOut) :
    OracleComp (ambient + challengeSpec roles (protocol₁.append protocol₂)) (RunBoundary roles
      ambient protocol₁ protocol₂ ProverOut) :=
  Interaction.TwoParty.Lens.run protocol₁ (Focal.splitPrefix (prover.simulate
      (QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec roles (protocol₁.append
        protocol₂))))))
    (sampler roles protocol₁ (prefixDraw roles protocol₁ protocol₂
      (QueryImpl.ofLift (challengeSpec roles (protocol₁.append protocol₂))
        (OracleComp (ambient + challengeSpec roles (protocol₁.append protocol₂))))))

/-- The rest of a plain run after the append boundary: the suffix interaction against the
returned continuation, then the end decision on the whole transcript. -/
def Verifier.suffixRun {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn :
    Type} {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V : Verifier ambient (protocol₁.append protocol₂) StmtIn StmtOut) (stmt : StmtIn)
    (b : RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut) :
    OracleComp (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))
      (Outcome plainRoles (protocol₁.append protocol₂) ProverOut StmtOut) := do
  let ⟨tail, out, _⟩ ← Interaction.TwoParty.Lens.run _ b.2.1
    (sampler plainRoles _ (suffixDraw plainRoles protocol₁ protocol₂
      (QueryImpl.ofLift (challengeSpec plainRoles (protocol₁.append protocol₂))
        (OracleComp (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))))
      (Transcript.path b.1)))
  let tr := Transcript.append protocol₁ protocol₂ b.1 tail
  let verdict ← OracleComp.liftComp (V.decide stmt tr.path (toPlainView _ tr)).run
    (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))
  pure ⟨tr, out, verdict⟩

/-- A run on an appended plain protocol is its prefix interaction followed by the rest of the
run at the actual boundary. The verifier is arbitrary, so this covers `Verifier.append`. -/
theorem Verifier.run_eq_bind {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtIn : Type} {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V : Verifier ambient (protocol₁.append protocol₂) StmtIn StmtOut) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) :
    V.run stmt prover = appendPrefixRun prover >>= V.suffixRun stmt := by
  simp only [Verifier.run, appendPrefixRun]
  rw [plainSampler_append_eq, run_splitSampler]
  simp only [bind_assoc]
  exact bind_congr fun _ => bind_congr fun _ => LawfulMonad.pure_bind _ _

/-- The rest of an oracle run after the append boundary: the suffix interaction against the
returned continuation, then the final decision with bundle queries answered from the input data and
the oracle messages of the whole transcript. -/
def OracleVerifier.suffixRun {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ →
    OracleProtocol} {inputOracles : OracleBundle}
    {outputOracles : Path (protocol₁.append protocol₂) → OracleBundle} {StmtIn : Type}
    {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript oracleRoles (protocol₁.append protocol₂) → Type}
    (V : OracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles) (stmt : StmtIn) (data : inputOracles.Data)
    (b : RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut) :
    OracleComp (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂))
      (Outcome oracleRoles (protocol₁.append protocol₂) ProverOut (OracleVerifier.Output StmtOut
        outputOracles)) := do
  let ⟨tail, out, _⟩ ← Interaction.TwoParty.Lens.run _ b.2.1
    (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂
      (QueryImpl.ofLift (challengeSpec oracleRoles (protocol₁.append protocol₂))
        (OracleComp (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂))))
      (Transcript.path b.1)))
  let tr := Transcript.append protocol₁ protocol₂ b.1 tail
  let path := tr.path
  let view := toView _ tr
  let resources := (data, oracleMessages _ tr)
  let verdict ← simulateQ (QueryImpl.addLift
      ((QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec oracleRoles (protocol₁.append
        protocol₂)))) :
        QueryImpl ambient (OracleComp (ambient + challengeSpec oracleRoles (protocol₁.append
          protocol₂))))
      ((pathBundle inputOracles _ path).answer resources))
    (V.decide stmt path view).run
  pure ⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt path view).f resources)⟩

/-- An oracle run on an appended protocol is its prefix interaction followed by the rest of the
run at the actual boundary. The verifier is arbitrary, so this covers `OracleVerifier.append`;
`OracleVerifier.run_append` describes the rest of that run. -/
theorem OracleVerifier.run_eq_bind {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {inputOracles : OracleBundle}
    {outputOracles : Path (protocol₁.append protocol₂) → OracleBundle} {StmtIn : Type}
    {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript oracleRoles (protocol₁.append protocol₂) → Type}
    (V : OracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles ambient (protocol₁.append protocol₂)
      ProverOut) :
    V.run stmt data prover = appendPrefixRun prover >>= V.suffixRun stmt data := by
  simp only [OracleVerifier.run_eq, appendPrefixRun]
  rw [sampler_append_eq, run_splitSampler]
  simp only [bind_assoc]
  exact bind_congr fun _ => bind_congr fun _ => LawfulMonad.pure_bind _ _
end runs

/-! ## Bounds at a bind -/

section bounds
variable {m : Type → Type} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] {α β : Type}

/-- Bound the success of `mx >>= my` by a true-midpoint error, a false inadmissible-midpoint
error, and the suffix error averaged over false admissible midpoints. The suffix premise only
holds almost everywhere under the actual boundary distribution. -/
theorem prEvent_bind_le_truth_invalid_ae (mx : m α) (my : α → m β)
    (TruthMid Admissible : α → Prop) (Success : β → Prop) (error : α → ℝ≥0∞)
    (εtruth εinvalid : ℝ≥0∞) (htruth : Pr{let b ← mx}[TruthMid b] ≤ εtruth)
    (hinvalid : Pr{let b ← mx}[¬ TruthMid b ∧ ¬ Admissible b] ≤ εinvalid)
    (hsuffix : letI : MeasurableSpace α := ⊤
      ∀ᵐ b ∂𝒟[mx], ¬ TruthMid b → Admissible b → Pr{let r ← my b}[Success r] ≤ error b) :
    letI : MeasurableSpace α := ⊤
    Pr{let r ← mx >>= my}[Success r] ≤
      εtruth + εinvalid + ∫⁻ b in {b | ¬ TruthMid b ∧ Admissible b}, error b ∂𝒟[mx] := by
  classical
  let : MeasurableSpace α := ⊤
  have h := prEvent_bind_le_prEvent_add_lintegral_ae mx my
    (fun b => TruthMid b ∨ ¬ Admissible b) Success error
    (hsuffix.mono fun _ h hout => h (fun ht => hout (Or.inl ht))
      (not_not.mp fun ha => hout (Or.inr ha)))
  have hset : {b | ¬ (TruthMid b ∨ ¬ Admissible b)} = {b | ¬ TruthMid b ∧ Admissible b} := by
    ext b
    simp only [Set.mem_ofPred_eq, not_or, not_not]
  rw [hset] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [prEvent_congr mx _ (fun b => TruthMid b ∨ (¬ TruthMid b ∧ ¬ Admissible b))
    (fun b => by tauto)]
  exact (prEvent_or_le mx _ _).trans (add_le_add htruth hinvalid)

/-- With a uniform suffix error, the bound is `εtruth + εinvalid + ε`. -/
theorem prEvent_bind_le_truth_invalid_uniform_ae (mx : m α) (my : α → m β)
    (TruthMid Admissible : α → Prop) (Success : β → Prop) (εtruth εinvalid ε : ℝ≥0∞)
    (htruth : Pr{let b ← mx}[TruthMid b] ≤ εtruth)
    (hinvalid : Pr{let b ← mx}[¬ TruthMid b ∧ ¬ Admissible b] ≤ εinvalid)
    (hsuffix : letI : MeasurableSpace α := ⊤
      ∀ᵐ b ∂𝒟[mx], ¬ TruthMid b → Admissible b → Pr{let r ← my b}[Success r] ≤ ε) :
    Pr{let r ← mx >>= my}[Success r] ≤ εtruth + εinvalid + ε := by
  let : MeasurableSpace α := ⊤
  refine (prEvent_bind_le_truth_invalid_ae mx my TruthMid Admissible Success (fun _ => ε)
    εtruth εinvalid htruth hinvalid hsuffix).trans (add_le_add le_rfl ?_)
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' ((measure_mono (Set.subset_univ _)).trans
    (evalDist_apply_univ_le_one _))
end bounds

/-! ## Soundness of end-decided runs on appended protocols -/

section soundness
variable {ι : Type} {ambient : OracleSpec ι}

/-- The sum of the exceptional boundary probability and the integrated suffix error bounds
success in a plain run on an appended protocol. The integral ranges over the remaining
boundaries, each of which records the prefix result and the oracle state. The suffix premise
holds almost everywhere and includes the verifier's end decision. The verifier is arbitrary,
so this covers `Verifier.append`. -/
theorem Verifier.append_soundness_weighted_ae {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol}
    {StmtIn : Type} {StmtOut : Path (protocol₁.append protocol₂) → Type} {ProverOut : Transcript
      plainRoles (protocol₁.append protocol₂) → Type}
    (V : Verifier ambient (protocol₁.append protocol₂) StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles (protocol₁.append
      protocol₂))) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut)
    (Exceptional : RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut × oracle.State →
      Prop) (Success : Outcome plainRoles (protocol₁.append protocol₂) ProverOut StmtOut → Prop)
    (error : RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut × oracle.State → ℝ≥0∞)
    (hsuffix : letI : MeasurableSpace (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut
      × oracle.State) := ⊤
      ∀ᵐ b ∂𝒟[oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run],
        ¬ Exceptional b →
          Pr{let obs ← (simulateQ oracle.impl (V.suffixRun stmt b.1)).run' b.2}[Success obs] ≤
            error b) :
    letI : MeasurableSpace (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut ×
      oracle.State) := ⊤
    Pr{let obs ← oracle.experiment (liftComp (V.run stmt prover) _)}[Success obs] ≤
      Pr{let b ← (oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run)}[
        Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b
          ∂𝒟[oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run] := by
  let : MeasurableSpace (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut ×
    oracle.State) := ⊤
  rw [StatefulOracle.experiment_liftComp, V.run_eq_bind, simulateQ_bind, runGame_bind]
  exact prEvent_bind_le_prEvent_add_lintegral_ae _ _ Exceptional Success error hsuffix

/-- The probability that a plain run on an appended protocol succeeds is at most
`ε₁ + δ + ε₂`. The first two terms bound the probabilities of reaching a good boundary and
leaving the admissible boundaries. The third bounds success from almost every bad admissible
boundary. Each boundary records the prefix result and the oracle state. The suffix runs the
returned prover continuation and makes the end decision.
`Verifier.append_soundness_of_standalone` starts from standalone suffix soundness. -/
theorem Verifier.append_soundness {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtIn : Type} {StmtOut : Path (protocol₁.append protocol₂) → Type} {ProverOut : Transcript
      plainRoles (protocol₁.append protocol₂) → Type}
    (V : Verifier ambient (protocol₁.append protocol₂) StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles (protocol₁.append
      protocol₂))) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut)
    (Good Admissible : RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut × oracle.State
      → Prop) (Success : Outcome plainRoles (protocol₁.append protocol₂) ProverOut StmtOut → Prop)
      (ε₁ δ ε₂ : ℝ≥0∞) (hprefix : Pr{let b ←
        (oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run)}[Good b] ≤ ε₁)
    (hadmissible : Pr{let b ←
        (oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run)}[¬ Admissible b] ≤ δ)
    (hsuffix : letI : MeasurableSpace (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut
      × oracle.State) := ⊤
      ∀ᵐ b ∂𝒟[oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run],
        ¬ Good b → Admissible b →
          Pr{let obs ← (simulateQ oracle.impl (V.suffixRun stmt b.1)).run' b.2}[Success obs] ≤ ε₂) :
    Pr{let obs ← oracle.experiment (liftComp (V.run stmt prover) _)}[Success obs] ≤
      ε₁ + δ + ε₂ := by
  rw [StatefulOracle.experiment_liftComp, V.run_eq_bind, simulateQ_bind, runGame_bind]
  exact prEvent_bind_le_truth_invalid_uniform_ae _ _ Good Admissible Success ε₁ δ ε₂ hprefix
    ((prEvent_mono _ _ _ fun _ h => h.2).trans hadmissible) hsuffix

/-- Bound success in an oracle run on an appended protocol by the probability of true and
false inadmissible midpoints, plus the suffix error integrated over the false admissible
midpoints. The truth and admissibility predicates can use both the boundary, including the
prover's oracle messages, and the oracle state. The suffix premise holds almost everywhere
and includes the end decision. The verifier is arbitrary, so this covers
`OracleVerifier.append`. -/
theorem OracleVerifier.append_soundness_weighted_ae {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {inputOracles : OracleBundle}
    {outputOracles : Path (protocol₁.append protocol₂) → OracleBundle} {StmtIn : Type}
    {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript oracleRoles (protocol₁.append protocol₂) → Type}
    (V : OracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles (protocol₁.append
      protocol₂))) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles ambient (protocol₁.append protocol₂)
      ProverOut)
    (TruthMid Admissible : RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut ×
      oracle.State → Prop)
    (Success : Outcome oracleRoles (protocol₁.append protocol₂) ProverOut (OracleVerifier.Output
      StmtOut outputOracles) → Prop)
    (error : RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut × oracle.State → ℝ≥0∞)
      (εtruth εinvalid : ℝ≥0∞) (htruth : Pr{let b ←
        (oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run)}[TruthMid b] ≤
          εtruth) (hinvalid : Pr{let b ← (oracle.init >>=
        (simulateQ oracle.impl (appendPrefixRun prover)).run)}[¬ TruthMid b ∧ ¬ Admissible b] ≤
          εinvalid)
    (hsuffix : letI : MeasurableSpace (RunBoundary oracleRoles ambient protocol₁ protocol₂
      ProverOut × oracle.State) := ⊤
      ∀ᵐ b ∂𝒟[oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run],
        ¬ TruthMid b → Admissible b →
          Pr{let obs ← (simulateQ oracle.impl (V.suffixRun stmt data b.1)).run' b.2}[Success obs] ≤
            error b) :
    letI : MeasurableSpace (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut ×
      oracle.State) := ⊤
    Pr{let obs ← oracle.experiment (liftComp (V.run stmt data prover) _)}[Success obs] ≤
      εtruth + εinvalid + ∫⁻ b in {b | ¬ TruthMid b ∧ Admissible b}, error b
        ∂𝒟[oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run] := by
  rw [StatefulOracle.experiment_liftComp, V.run_eq_bind, simulateQ_bind, runGame_bind]
  exact prEvent_bind_le_truth_invalid_ae _ _ TruthMid Admissible Success error εtruth εinvalid
    htruth hinvalid hsuffix

/-- With a uniform suffix error, an oracle run on an appended protocol succeeds with probability
at most `εtruth + εinvalid + ε`. This is the bound `ε₁ + δ + ε₂` of `Verifier.append_soundness`
for oracle verifiers, with `εinvalid` for inadmissible midpoints. The suffix premise bounds the
actual run resumed from almost every false admissible boundary, including the end decision. -/
theorem OracleVerifier.append_soundness_ae {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {inputOracles : OracleBundle}
    {outputOracles : Path (protocol₁.append protocol₂) → OracleBundle} {StmtIn : Type}
    {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript oracleRoles (protocol₁.append protocol₂) → Type}
    (V : OracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles (protocol₁.append
      protocol₂))) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles ambient (protocol₁.append protocol₂)
      ProverOut)
    (TruthMid Admissible : RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut ×
      oracle.State → Prop)
    (Success : Outcome oracleRoles (protocol₁.append protocol₂) ProverOut (OracleVerifier.Output
      StmtOut outputOracles) → Prop) (εtruth εinvalid ε : ℝ≥0∞) (htruth : Pr{let b ←
        (oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run)}[TruthMid b] ≤
          εtruth) (hinvalid : Pr{let b ← (oracle.init >>=
        (simulateQ oracle.impl (appendPrefixRun prover)).run)}[¬ TruthMid b ∧ ¬ Admissible b] ≤
          εinvalid)
    (hsuffix : letI : MeasurableSpace (RunBoundary oracleRoles ambient protocol₁ protocol₂
      ProverOut × oracle.State) := ⊤
      ∀ᵐ b ∂𝒟[oracle.init >>= (simulateQ oracle.impl (appendPrefixRun prover)).run],
        ¬ TruthMid b → Admissible b →
          Pr{let obs ← (simulateQ oracle.impl (V.suffixRun stmt data b.1)).run' b.2}[Success obs] ≤
            ε) :
    Pr{let obs ← oracle.experiment (liftComp (V.run stmt data prover) _)}[Success obs] ≤
      εtruth + εinvalid + ε := by
  rw [StatefulOracle.experiment_liftComp, V.run_eq_bind, simulateQ_bind, runGame_bind]
  exact prEvent_bind_le_truth_invalid_uniform_ae _ _ TruthMid Admissible Success εtruth
    εinvalid ε htruth hinvalid hsuffix

/-- The weighted bound for the oracle run program itself, under any lawful distribution
semantics of the full run interface. Midpoint predicates are on the boundary alone, and the
suffix premise bounds the actual rest of the run from almost every false admissible boundary. -/
theorem OracleVerifier.run_append_soundness_weighted_ae {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {inputOracles : OracleBundle}
    {outputOracles : Path (protocol₁.append protocol₂) → OracleBundle} {StmtIn : Type}
    {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript oracleRoles (protocol₁.append protocol₂) → Type}
    [EvalDistSemantics (OracleComp (ambient + challengeSpec oracleRoles (protocol₁.append
      protocol₂)))]
    [LawfulEvalDistSemantics (OracleComp (ambient + challengeSpec oracleRoles (protocol₁.append
      protocol₂)))]
    (V : OracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles ambient (protocol₁.append protocol₂)
      ProverOut)
    (TruthMid Admissible : RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut → Prop)
    (Success : Outcome oracleRoles (protocol₁.append protocol₂) ProverOut (OracleVerifier.Output
      StmtOut outputOracles) → Prop)
    (error : RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut → ℝ≥0∞)
      (εtruth εinvalid : ℝ≥0∞) (htruth : Pr{let b ← appendPrefixRun prover}[TruthMid b] ≤ εtruth)
    (hinvalid : Pr{let b ← appendPrefixRun prover}[¬ TruthMid b ∧ ¬ Admissible b] ≤ εinvalid)
    (hsuffix : letI : MeasurableSpace (RunBoundary oracleRoles ambient protocol₁ protocol₂
      ProverOut) := ⊤
      ∀ᵐ b ∂𝒟[appendPrefixRun prover], ¬ TruthMid b → Admissible b →
        Pr{let obs ← V.suffixRun stmt data b}[Success obs] ≤ error b) :
    letI : MeasurableSpace (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut) := ⊤
    Pr{let obs ← V.run stmt data prover}[Success obs] ≤
      εtruth + εinvalid + ∫⁻ b in {b | ¬ TruthMid b ∧ Admissible b}, error b
        ∂𝒟[appendPrefixRun prover] := by
  rw [V.run_eq_bind]
  exact prEvent_bind_le_truth_invalid_ae _ _ TruthMid Admissible Success error εtruth εinvalid
    htruth hinvalid hsuffix

/-- Runtime transport for an oracle run on an appended protocol, in a runtime that keeps hidden
state and an ordered trace. The boundary is the runtime's joint prefix result: the prefix
interaction result, the state and the trace. The premise bounds the resumed success averaged
over the non-exceptional boundaries. The resumed program is the rest of the run: the suffix
interaction against the returned continuation and the final decision. The theorem transports
that bound to the whole run and adds the probability of the exceptional set. The whole prover is
fixed before setup. `OracleVerifier.append_soundness_runtime_ae` takes a pointwise premise
instead. -/
theorem OracleVerifier.append_soundness_runtime {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {inputOracles : OracleBundle}
    {outputOracles : Path (protocol₁.append protocol₂) → OracleBundle} {StmtIn : Type}
    {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript oracleRoles (protocol₁.append protocol₂) → Type} {κ : Type} {imports :
      OracleSpec κ}
    [EvalDistSemantics (OracleComp imports)] [LawfulEvalDistSemantics (OracleComp imports)]
    (runtime : StatefulOracle imports (ambient + challengeSpec oracleRoles (protocol₁.append
      protocol₂)))
    (V : OracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles ambient (protocol₁.append protocol₂)
      ProverOut) (Exceptional : StatefulOracle.RunResult runtime
        (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut) → Prop)
    (Success : Outcome oracleRoles (protocol₁.append protocol₂) ProverOut (OracleVerifier.Output
      StmtOut outputOracles) → Prop) (error : StatefulOracle.RunResult runtime
        (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut) → ℝ≥0∞)
    (hsuffix : letI : MeasurableSpace (StatefulOracle.RunResult runtime
        (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
      (∫⁻ b in {b | ¬ Exceptional b},
        Pr{let result ← runtime.resume b (V.suffixRun stmt data)}[Success result.output]
          ∂𝒟[runtime.run (appendPrefixRun prover)]) ≤
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[runtime.run (appendPrefixRun prover)]) :
    letI : MeasurableSpace (StatefulOracle.RunResult runtime
      (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
    Pr{let result ← runtime.run (V.run stmt data prover)}[Success result.output] ≤
      Pr{let b ← runtime.run (appendPrefixRun prover)}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[runtime.run (appendPrefixRun prover)] := by
  rw [V.run_eq_bind]
  exact runtime.run_bind_success_le _ _ Exceptional Success error hsuffix

/-- Runtime transport for a plain run on an appended protocol. The premise bounds the resumed
success averaged over the non-exceptional joint boundaries. The resumed program is the suffix
interaction against the returned continuation and the final decision. The theorem transports
that bound to the whole run and adds the probability of the exceptional set.
`Verifier.append_soundness_runtime_ae` takes a pointwise premise instead. -/
theorem Verifier.append_soundness_runtime {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol} {StmtIn : Type} {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type} {κ : Type}
    {imports : OracleSpec κ}
    [EvalDistSemantics (OracleComp imports)] [LawfulEvalDistSemantics (OracleComp imports)]
    (runtime : StatefulOracle imports (ambient + challengeSpec plainRoles (protocol₁.append
      protocol₂)))
    (V : Verifier ambient (protocol₁.append protocol₂) StmtIn StmtOut) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut)
    (Exceptional : StatefulOracle.RunResult runtime
        (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut) → Prop)
    (Success : Outcome plainRoles (protocol₁.append protocol₂) ProverOut StmtOut → Prop)
    (error : StatefulOracle.RunResult runtime
        (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut) → ℝ≥0∞)
    (hsuffix : letI : MeasurableSpace (StatefulOracle.RunResult runtime
        (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
      (∫⁻ b in {b | ¬ Exceptional b},
        Pr{let result ← runtime.resume b (V.suffixRun stmt)}[Success result.output]
          ∂𝒟[runtime.run (appendPrefixRun prover)]) ≤
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[runtime.run (appendPrefixRun prover)]) :
    letI : MeasurableSpace (StatefulOracle.RunResult runtime
      (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
    Pr{let result ← runtime.run (V.run stmt prover)}[Success result.output] ≤
      Pr{let b ← runtime.run (appendPrefixRun prover)}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[runtime.run (appendPrefixRun prover)] := by
  rw [V.run_eq_bind]
  exact runtime.run_bind_success_le _ _ Exceptional Success error hsuffix

/-- Runtime form of `OracleVerifier.append_soundness_runtime` with a pointwise premise: from
almost every non-exceptional joint boundary, the resumed run succeeds with probability at most
`error` at that boundary. -/
theorem OracleVerifier.append_soundness_runtime_ae {protocol₁ : OracleProtocol}
    {protocol₂ : Path protocol₁ → OracleProtocol} {inputOracles : OracleBundle}
    {outputOracles : Path (protocol₁.append protocol₂) → OracleBundle} {StmtIn : Type}
    {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript oracleRoles (protocol₁.append protocol₂) → Type} {κ : Type} {imports :
      OracleSpec κ}
    [EvalDistSemantics (OracleComp imports)] [LawfulEvalDistSemantics (OracleComp imports)]
    (runtime : StatefulOracle imports (ambient + challengeSpec oracleRoles (protocol₁.append
      protocol₂)))
    (V : OracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles ambient (protocol₁.append protocol₂)
      ProverOut) (Exceptional : StatefulOracle.RunResult runtime
        (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut) → Prop)
    (Success : Outcome oracleRoles (protocol₁.append protocol₂) ProverOut (OracleVerifier.Output
      StmtOut outputOracles) → Prop) (error : StatefulOracle.RunResult runtime
        (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut) → ℝ≥0∞)
    (hsuffix : letI : MeasurableSpace (StatefulOracle.RunResult runtime
        (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
      ∀ᵐ b ∂𝒟[runtime.run (appendPrefixRun prover)], ¬ Exceptional b →
        Pr{let result ← runtime.resume b (V.suffixRun stmt data)}[Success result.output] ≤
          error b) :
    letI : MeasurableSpace (StatefulOracle.RunResult runtime
      (RunBoundary oracleRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
    Pr{let result ← runtime.run (V.run stmt data prover)}[Success result.output] ≤
      Pr{let b ← runtime.run (appendPrefixRun prover)}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[runtime.run (appendPrefixRun prover)] := by
  rw [V.run_eq_bind]
  exact runtime.run_bind_success_le_ae _ _ Exceptional Success error hsuffix

/-- Runtime form of `Verifier.append_soundness_runtime` with a pointwise premise: from almost
every non-exceptional joint boundary, the resumed run succeeds with probability at most `error`
at that boundary. -/
theorem Verifier.append_soundness_runtime_ae {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol} {StmtIn : Type} {StmtOut : Path (protocol₁.append protocol₂) → Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type} {κ : Type}
    {imports : OracleSpec κ}
    [EvalDistSemantics (OracleComp imports)] [LawfulEvalDistSemantics (OracleComp imports)]
    (runtime : StatefulOracle imports (ambient + challengeSpec plainRoles (protocol₁.append
      protocol₂)))
    (V : Verifier ambient (protocol₁.append protocol₂) StmtIn StmtOut) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut)
    (Exceptional : StatefulOracle.RunResult runtime
        (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut) → Prop)
    (Success : Outcome plainRoles (protocol₁.append protocol₂) ProverOut StmtOut → Prop)
    (error : StatefulOracle.RunResult runtime
        (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut) → ℝ≥0∞)
    (hsuffix : letI : MeasurableSpace (StatefulOracle.RunResult runtime
        (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
      ∀ᵐ b ∂𝒟[runtime.run (appendPrefixRun prover)], ¬ Exceptional b →
        Pr{let result ← runtime.resume b (V.suffixRun stmt)}[Success result.output] ≤ error b) :
    letI : MeasurableSpace (StatefulOracle.RunResult runtime
      (RunBoundary plainRoles ambient protocol₁ protocol₂ ProverOut)) := ⊤
    Pr{let result ← runtime.run (V.run stmt prover)}[Success result.output] ≤
      Pr{let b ← runtime.run (appendPrefixRun prover)}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[runtime.run (appendPrefixRun prover)] := by
  rw [V.run_eq_bind]
  exact runtime.run_bind_success_le_ae _ _ Exceptional Success error hsuffix

end soundness

/-! ## Standalone suffix soundness

The corollaries below start from a plain suffix verifier's standalone soundness, and give
`ε₁ + δ + ε₂` with `δ` for inadmissible intermediate statements. Their one extra hypothesis
compares the verdict of the end-decided run with that of `Verifier.boundaryDecidedRun`, which
takes the prefix decision at the boundary. The hypothesis holds when the prefix decision makes no
ambient query and when the ambient implementation is stateless.
-/


section standalone
variable {ι σ : Type} {ambient : OracleSpec ι}

/-- The run of `V₁.append V₂` with the prefix decision taken at the boundary: the standalone
run of `V₁` against the split prover, then the standalone run of `V₂.onAccept` on the prefix
verdict against the returned continuation. After a rejected prefix the suffix still interacts
and then rejects (`Verifier.onAccept_run_none`). Queries go to the run interface of the appended
protocol. -/
def Verifier.boundaryDecidedRun {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtIn : Type} {StmtOut U : Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (stmt : StmtIn) (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) :
    OracleComp (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))
      (Outcome plainRoles (protocol₁.append protocol₂) ProverOut (fun _ => U)) := do
  let o ← simulateQ (prefixQueries plainRoles protocol₁ protocol₂) (V₁.run stmt (Focal.splitPrefix
    prover))
  let r ← simulateQ (suffixQueries plainRoles protocol₁ protocol₂ (Transcript.path o.1))
    ((V₂ _).onAccept.run o.2.2 o.2.1)
  pure ⟨Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, r.2.2⟩

/-- A run of `V₁.append V₂` is the prefix interaction, the suffix interaction against the
returned continuation, the prefix decision, and the suffix decision on its result. -/
theorem Verifier.append_run_eq {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtIn : Type} {StmtOut U : Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (stmt : StmtIn) (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) :
    let full := ambient + challengeSpec plainRoles (protocol₁.append protocol₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode plainRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec plainRoles (protocol₁.append protocol₂) c) :=
      fun c => liftM (full.query (.inr c))
    (V₁.append V₂).run stmt prover = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁ (Prover.simulate toFull (Focal.splitPrefix
        prover))
        (sampler plainRoles protocol₁ (prefixDraw plainRoles protocol₁ protocol₂ draw))
      let r ← Interaction.TwoParty.Lens.run _ (Prover.simulate toFull o.2.1)
        (sampler plainRoles _ (suffixDraw plainRoles protocol₁ protocol₂ draw (Transcript.path
          o.1)))
      let mid ← liftComp (V₁.decide stmt (Transcript.path o.1) (toPlainView protocol₁ o.1)).run full
      let v ← liftComp ((V₂ _).onAccept.decide mid (Transcript.path r.1)
        (toPlainView _ r.1)).run full
      pure ⟨Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, v⟩) := by
  intro full toFull draw
  rw [Verifier.run_eq_bind, appendPrefixRun, splitPrefix_simulate]
  conv_lhs => rw [← Strategy.mapOutput_id (sampler plainRoles protocol₁ _), run_mapOutput_mapOutput]
  rw [bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with ⟨tr₁, k, ⟨⟩⟩
  erw [LawfulMonad.pure_bind]
  simp only [Verifier.suffixRun]
  refine bind_congr fun r => ?_
  rcases r with ⟨tail, out, ⟨⟩⟩
  have hd : ((V₁.append V₂).decide stmt
      (Transcript.path (Transcript.append protocol₁ protocol₂ tr₁ tail))
      (toPlainView _ (Transcript.append protocol₁ protocol₂ tr₁ tail))).run =
      (V₁.decide stmt (Transcript.path tr₁) (toPlainView protocol₁ tr₁) >>= fun mid =>
        (V₂ _).decide mid (Transcript.path tail) (toPlainView _ tail)).run := by
    rw [Verifier.append_decide]
    exact TranscriptAt.split_append plainRoles protocol₁ protocol₂
      (fun path q v₁ v₂ => (V₁.decide stmt path v₁ >>= fun mid => (V₂ path).decide mid q v₂).run)
        tr₁ tail
  dsimp only
  rw [hd]
  simp only [OptionT.run_bind, Verifier.onAccept, Option.elimM, liftComp_bind, bind_assoc]
  refine bind_congr fun mid => ?_
  cases mid <;> rfl

/-- The boundary-decided run is the prefix interaction, the prefix decision, the suffix
interaction against the returned continuation, and the suffix decision on its result. -/
theorem Verifier.boundaryDecidedRun_eq {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol} {StmtIn : Type} {StmtOut U : Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (stmt : StmtIn) (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) :
    let full := ambient + challengeSpec plainRoles (protocol₁.append protocol₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode plainRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec plainRoles (protocol₁.append protocol₂) c) :=
      fun c => liftM (full.query (.inr c))
    Verifier.boundaryDecidedRun V₁ V₂ stmt prover = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁ (Prover.simulate toFull (Focal.splitPrefix
        prover))
        (sampler plainRoles protocol₁ (prefixDraw plainRoles protocol₁ protocol₂ draw))
      let mid ← liftComp (V₁.decide stmt (Transcript.path o.1) (toPlainView protocol₁ o.1)).run full
      let r ← Interaction.TwoParty.Lens.run _ (Prover.simulate toFull o.2.1)
        (sampler plainRoles _ (suffixDraw plainRoles protocol₁ protocol₂ draw (Transcript.path
          o.1)))
      let v ← liftComp ((V₂ _).onAccept.decide mid (Transcript.path r.1)
        (toPlainView _ r.1)).run full
      pure ⟨Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, v⟩) := by
  intro full toFull draw
  have routeAmbient (t : Protocol) :
      QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec plainRoles t)) =
        ⟨fun q => liftM ((ambient + challengeSpec plainRoles t).query (.inl q))⟩ := rfl
  have routeChallenge (t : Protocol) :
      QueryImpl.ofLift (challengeSpec plainRoles t)
          (OracleComp (ambient + challengeSpec plainRoles t)) =
        ⟨fun c => liftM ((ambient + challengeSpec plainRoles t).query (.inr c))⟩ := rfl
  simp only [Verifier.boundaryDecidedRun, Verifier.run, routeAmbient, routeChallenge,
    simulateQ_bind, simulateQ_pure, bind_assoc]
  unfold prefixQueries suffixQueries QueryImpl.restrictLeft QueryImpl.restrictRight
  simp only [QueryImpl.id'_apply]
  rw [simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
    QueryImpl.simulateQ_add_liftComp_left]
  refine bind_congr fun o => ?_
  refine bind_congr fun mid => ?_
  erw [LawfulMonad.pure_bind]
  rw [simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  refine bind_congr fun r => ?_
  refine bind_congr fun v => ?_
  erw [LawfulMonad.pure_bind]

/-- A prefix decision without ambient queries may be taken at the boundary: the two runs are
equal. -/
theorem Verifier.boundaryDecidedRun_eq_of_pure {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol}
    {StmtIn : Type} {StmtOut U : Type} {ProverOut : Transcript plainRoles (protocol₁.append
      protocol₂) → Type} (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (stmt : StmtIn) (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut)
    (hpure : ∀ path v, ∃ r, (V₁.decide stmt path v).run = pure r) :
    (V₁.append V₂).run stmt prover = Verifier.boundaryDecidedRun V₁ V₂ stmt prover := by
  rw [Verifier.append_run_eq, Verifier.boundaryDecidedRun_eq]
  refine bind_congr fun o => ?_
  obtain ⟨r, hr⟩ := hpure (Transcript.path o.1) (toPlainView protocol₁ o.1)
  rw [hr, liftComp_pure]
  erw [LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  erw [LawfulMonad.pure_bind]

/-- With a stateless ambient implementation the prefix decision may be taken at the boundary:
the two experiments are equal in distribution. -/
theorem Verifier.boundaryDecidedRun_evalDistEq_of_stateless
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtIn : Type} {StmtOut U : Type} {ProverOut : Transcript plainRoles (protocol₁.append
      protocol₂) → Type} (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (stmt : StmtIn) (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp) :
    ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)).experiment
        (liftComp ((V₁.append V₂).run stmt prover) _) =ᵈ
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)).experiment
        (liftComp (Verifier.boundaryDecidedRun V₁ V₂ stmt prover) _) := by
  rw [Verifier.append_run_eq, Verifier.boundaryDecidedRun_eq]
  rw [StatefulOracle.experiment_prod_ofStateless, StatefulOracle.experiment_prod_ofStateless]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun _ => ?_
  conv_lhs => rw [OracleComp.run'_simulateQ_bind]
  conv_rhs => rw [OracleComp.run'_simulateQ_bind]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun b => ?_
  simp only [simulateQ_bind, QueryImpl.addLift_def,
    QueryImpl.simulateQ_add_liftComp_left, QueryImpl.liftTarget_self, simulateQ_liftTarget]
  have hswap : ∀ {α β γ : Type} (Y : StateT σ ProbComp β) (A : ProbComp α)
      (Z : β → α → StateT σ ProbComp γ) (state : σ),
      (Y >>= fun r => (liftM A : StateT σ ProbComp α) >>= fun a => Z r a).run' state =ᵈ
        ((liftM A : StateT σ ProbComp α) >>= fun a => Y >>= fun r => Z r a).run' state := by
    intro α β γ Y A Z state
    simp only [StateT.run'_eq, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      StateT.run_lift, bind_assoc]
    exact (EvalDistEq.bind_bind_swap (Y.run state) A (fun p a => (Z p.1 a).run p.2)).map Prod.fst
  exact hswap _ _ _ _

private theorem append_soundness_of_standalone_run {protocol₁ : Protocol} {protocol₂ : Path
    protocol₁ → Protocol}
    {StmtIn : Type} {StmtOut U : Type} {ProverOut : Transcript plainRoles (protocol₁.append
      protocol₂) → Type} (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (middle : PromiseRelation StmtOut) (outputRelation : PromiseRelation U) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) (ε₁ δ ε₂ : ℝ≥0∞)
    (hreorder : (fun obs => obs.2.2) <$> (world.prod (.ofStateless challenges)).experiment
          (liftComp ((V₁.append V₂).run stmt prover) _) =ᵈ (fun obs => obs.2.2) <$>
        (world.prod (.ofStateless challenges)).experiment
          (liftComp (Verifier.boundaryDecidedRun V₁ V₂ stmt prover) _)) (hprefix : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t,
            o.2.2 = some t ∧ middle.language t] ≤ ε₁) (hadmissible : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment
          (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t, o.2.2 = some t ∧
        ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state (ProverOut : Transcript plainRoles (protocol₂ path) → Type) stmt,
      middle.admissible stmt → ¬ middle.language stmt →
      ∀ prover : Prover plainRoles ambient (protocol₂ path) ProverOut,
        Pr{let obs ← (({ world with init := pure state }).prod
            (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩)).experiment
            (liftComp ((V₂ path).run stmt prover) _)}[
          ∃ u, obs.2.2 = some u ∧ outputRelation.language u] ≤ ε₂) :
    Pr{let obs ← ((world.prod (.ofStateless challenges)).experiment
          (liftComp ((V₁.append V₂).run stmt prover) _))}[
      ∃ u, obs.2.2 = some u ∧ outputRelation.language u] ≤ ε₁ + δ + ε₂ := by
  have hverdict := hreorder.prEvent_eq (fun v => ∃ u, v = some u ∧ outputRelation.language u)
  rw [prEvent_map, prEvent_map] at hverdict
  rw [hverdict, Verifier.boundaryDecidedRun, liftComp_bind, StatefulOracle.experiment,
    simulateQ_bind,
    runGame_bind, ← QueryImpl.simulateQ_routeWithCoins_liftComp,
    simulateQ_simulateQ_prefixQueries]
  refine prEvent_bind_le_truth_invalid_uniform_ae _ _
    (fun b => ∃ t, b.1.2.2 = some t ∧ middle.language t)
    (fun b => ∀ t, b.1.2.2 = some t → middle.admissible t) _ ε₁ δ ε₂ ?_ ?_ ?_
  · rw [StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at hprefix
    exact hprefix
  · rw [StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at hadmissible
    refine (prEvent_mono _ _ _ fun b h => ?_).trans hadmissible
    simpa only [not_forall, exists_prop] using h.2
  · refine ae_of_all _ fun b hnot hadm => ?_
    rcases b with ⟨⟨tr₁, next, mid⟩, state⟩
    dsimp only at hnot hadm ⊢
    simp only [liftComp_bind, liftComp_pure]
    rw [LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run'_map', prEvent_map,
      ← QueryImpl.simulateQ_routeWithCoins_liftComp, simulateQ_simulateQ_suffixQueries]
    erw [run'_simulateQ_prod_ofStateless]
    cases mid with
    | none =>
      rw [Verifier.onAccept_run_none, liftComp_map, StatefulOracle.experiment_map, prEvent_map]
      simp
    | some t =>
      rw [Verifier.onAccept_run_some]
      exact hsuffix tr₁.path state.1 _ t (hadm t rfl) (fun hl => hnot ⟨t, rfl, hl⟩) next

/-- The appended run accepts a true output with probability at most `ε₁ + δ + ε₂`. The hypothesis
`hreorder` states that taking the prefix decision at the boundary leaves the distribution of the
final verdict unchanged. The transcript and prover output may have a different distribution. A
full-observation equality implies `hreorder`
(`Verifier.append_soundness_of_standalone_of_evalDistEq`), and so do a prefix decision without
ambient queries (`Verifier.append_soundness_of_standalone_of_pure`) and a stateless ambient
implementation (`Verifier.append_soundness_of_standalone_of_stateless`). `ε₁` bounds the standalone
prefix run accepting a true intermediate statement, `δ` bounds it accepting an inadmissible one,
and every suffix verifier is sound with error `ε₂` from every ambient state, even against a prover
with private coins. The suffix models use the discrete measurable space on intermediate statements.
-/
theorem Verifier.append_soundness_of_standalone {protocol₁ : Protocol} {protocol₂ : Path protocol₁
    → Protocol}
    {StmtIn : Type} {StmtOut U : Type} {ProverOut : Transcript plainRoles (protocol₁.append
      protocol₂) → Type} (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (middle : PromiseRelation StmtOut) (outputRelation : PromiseRelation U) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) (ε₁ δ ε₂ : ℝ≥0∞)
    (hreorder : (fun obs => obs.2.2) <$> (world.prod (.ofStateless challenges)).experiment
          (liftComp ((V₁.append V₂).run stmt prover) _) =ᵈ (fun obs => obs.2.2) <$>
        (world.prod (.ofStateless challenges)).experiment
          (liftComp (Verifier.boundaryDecidedRun V₁ V₂ stmt prover) _)) (hprefix : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t,
            o.2.2 = some t ∧ middle.language t] ≤ ε₁) (hadmissible : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment
          (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t, o.2.2 = some t ∧
        ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state (ProverOut : Transcript plainRoles (protocol₂ path) → Type),
      letI : MeasurableSpace StmtOut := ⊤
      letI : MeasurableSpace (Outcome plainRoles (protocol₂ path) ProverOut (fun _ => U)) := ⊤
      ((V₂ path).classicalModel (ProverOut := ProverOut) (({ world with init := pure state }).prod
            (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))).soundness
        middle (outputRelation.const Unit) (fun _ => ()) (fun obs => obs.2.2) ε₂) :
    Pr{let obs ← ((world.prod (.ofStateless challenges)).experiment
          (liftComp ((V₁.append V₂).run stmt prover) _))}[
      ∃ u, obs.2.2 = some u ∧ outputRelation.language u] ≤ ε₁ + δ + ε₂ := by
  refine append_soundness_of_standalone_run V₁ V₂ world challenges middle outputRelation stmt prover
    ε₁ δ ε₂ hreorder hprefix hadmissible ?_
  intro path state ProverOut' t hadm hfalse next
  let : MeasurableSpace StmtOut := ⊤
  let : MeasurableSpace (Outcome plainRoles (protocol₂ path) ProverOut' (fun _ => U)) := ⊤
  have h := hsuffix path state ProverOut'
  rw [Verifier.classicalModel, AdversaryModel.soundness_ofFamily_iff] at h
  rw [prEvent_eq_evalDist _ _ measurable_from_top]
  have hnext := h t hadm hfalse
    (next.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))
  simpa only [Verifier.runWithCoins_liftProver] using hnext

/-- Composition soundness from standalone suffix soundness, when taking the prefix decision at
the boundary leaves the distribution of the whole observation unchanged. -/
theorem Verifier.append_soundness_of_standalone_of_evalDistEq {protocol₁ : Protocol}
    {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut U : Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (middle : PromiseRelation StmtOut) (outputRelation : PromiseRelation U) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) (ε₁ δ ε₂ : ℝ≥0∞)
    (hreorder : (world.prod (.ofStateless challenges)).experiment
      (liftComp ((V₁.append V₂).run stmt prover) _) =ᵈ
      (world.prod (.ofStateless challenges)).experiment
        (liftComp (Verifier.boundaryDecidedRun V₁ V₂ stmt prover) _)) (hprefix : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t,
            o.2.2 = some t ∧ middle.language t] ≤ ε₁) (hadmissible : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment
          (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t, o.2.2 = some t ∧
        ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state (ProverOut : Transcript plainRoles (protocol₂ path) → Type),
      letI : MeasurableSpace StmtOut := ⊤
      letI : MeasurableSpace (Outcome plainRoles (protocol₂ path) ProverOut (fun _ => U)) := ⊤
      ((V₂ path).classicalModel (ProverOut := ProverOut) (({ world with init := pure state }).prod
            (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))).soundness
        middle (outputRelation.const Unit) (fun _ => ()) (fun obs => obs.2.2) ε₂) :
    Pr{let obs ← ((world.prod (.ofStateless challenges)).experiment
          (liftComp ((V₁.append V₂).run stmt prover) _))}[
      ∃ u, obs.2.2 = some u ∧ outputRelation.language u] ≤ ε₁ + δ + ε₂ :=
  Verifier.append_soundness_of_standalone V₁ V₂ world challenges middle outputRelation stmt prover
    ε₁ δ ε₂ (hreorder.map _) hprefix hadmissible hsuffix

/-- A prefix decision without ambient queries composes with a standalone-sound suffix at
`ε₁ + δ + ε₂`. -/
theorem Verifier.append_soundness_of_standalone_of_pure {protocol₁ : Protocol}
    {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut U : Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (middle : PromiseRelation StmtOut) (outputRelation : PromiseRelation U) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) (ε₁ δ ε₂ : ℝ≥0∞)
    (hpure : ∀ path v, ∃ r, (V₁.decide stmt path v).run = pure r) (hprefix : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t,
            o.2.2 = some t ∧ middle.language t] ≤ ε₁) (hadmissible : Pr{let o ←
        ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩)).experiment
          (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t, o.2.2 = some t ∧
        ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state (ProverOut : Transcript plainRoles (protocol₂ path) → Type),
      letI : MeasurableSpace StmtOut := ⊤
      letI : MeasurableSpace (Outcome plainRoles (protocol₂ path) ProverOut (fun _ => U)) := ⊤
      ((V₂ path).classicalModel (ProverOut := ProverOut) (({ world with init := pure state }).prod
            (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))).soundness
        middle (outputRelation.const Unit) (fun _ => ()) (fun obs => obs.2.2) ε₂) :
    Pr{let obs ← ((world.prod (.ofStateless challenges)).experiment
          (liftComp ((V₁.append V₂).run stmt prover) _))}[
      ∃ u, obs.2.2 = some u ∧ outputRelation.language u] ≤ ε₁ + δ + ε₂ :=
  Verifier.append_soundness_of_standalone V₁ V₂ world challenges middle outputRelation stmt prover
    ε₁ δ ε₂ (Verifier.boundaryDecidedRun_eq_of_pure V₁ V₂ stmt prover hpure ▸ .refl _) hprefix
    hadmissible hsuffix

/-- Under a stateless ambient implementation any prefix verifier composes with a standalone-sound
suffix at `ε₁ + δ + ε₂`. -/
theorem Verifier.append_soundness_of_standalone_of_stateless {protocol₁ : Protocol}
    {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut U : Type}
    {ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (middle : PromiseRelation StmtOut) (outputRelation : PromiseRelation U) (stmt : StmtIn)
    (prover : Prover plainRoles ambient (protocol₁.append protocol₂) ProverOut) (ε₁ δ ε₂ : ℝ≥0∞)
    (hprefix : Pr{let o ← (((StatefulOracle.mk σ init (g.liftTarget _)).prod
          (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)).experiment
            (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t,
        o.2.2 = some t ∧ middle.language t] ≤ ε₁) (hadmissible : Pr{let o ←
        (((StatefulOracle.mk σ init (g.liftTarget _)).prod
          (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)).experiment
            (liftComp (V₁.run stmt (Focal.splitPrefix prover)) _))}[∃ t,
        o.2.2 = some t ∧ ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state (ProverOut : Transcript plainRoles (protocol₂ path) → Type),
      letI : MeasurableSpace StmtOut := ⊤
      letI : MeasurableSpace (Outcome plainRoles (protocol₂ path) ProverOut (fun _ => U)) := ⊤
      ((V₂ path).classicalModel (ProverOut := ProverOut)
        ((StatefulOracle.mk σ (pure state) (g.liftTarget _)).prod
          (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))).soundness
        middle (outputRelation.const Unit) (fun _ => ()) (fun obs => obs.2.2) ε₂) :
    Pr{let obs ←
        (((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)).experiment
          (liftComp ((V₁.append V₂).run stmt prover) _))}[∃ u,
            obs.2.2 = some u ∧ outputRelation.language u] ≤
        ε₁ + δ + ε₂ :=
  Verifier.append_soundness_of_standalone_of_evalDistEq V₁ V₂ ⟨σ, init, g.liftTarget _⟩
    challenges middle outputRelation
    stmt prover ε₁ δ ε₂ (Verifier.boundaryDecidedRun_evalDistEq_of_stateless V₁ V₂ stmt prover
      init g challenges) hprefix hadmissible hsuffix

private theorem liftWorld_append {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol}
    {StmtIn StmtOut U : Type} (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U)) :
    (V₁.append V₂).liftWorld (ambient := unifSpec + ambient) inferInstance =
      (V₁.liftWorld (ambient := unifSpec + ambient) inferInstance).append
        (fun path => (V₂ path).liftWorld (ambient := unifSpec + ambient) inferInstance) := by
  unfold Verifier.liftWorld Verifier.append
  congr
  funext stmt path view
  apply OptionT.ext
  simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, liftComp_bind]
  refine bind_congr fun v => ?_
  cases v <;> simp

private theorem reassocRight_prefixQueries {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol}
    {α : Type} (program : OracleComp ((unifSpec + ambient) + challengeSpec plainRoles protocol₁)
      α) :
    simulateQ QueryImpl.reassocRight (simulateQ (prefixQueries plainRoles protocol₁ protocol₂)
      program) =
      simulateQ (prefixQueries plainRoles protocol₁ protocol₂).routeWithCoins
        (simulateQ QueryImpl.reassocRight program) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  apply congrArg (simulateQ · program)
  ext q
  rcases q with (q | q) | c
  · exact simulateQ_spec_query _ _
  · simp only [QueryImpl.apply_compose, prefixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft_apply, QueryImpl.id'_apply, simulateQ_spec_query,
      QueryImpl.reassocRight_apply_inl_inr]
    rfl
  · simp only [QueryImpl.apply_compose, QueryImpl.reassocRight_apply_inr,
      simulateQ_HasQuery_query, QueryImpl.routeWithCoins, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply, prefixQueries]
    let chal := challengeSpec plainRoles (protocol₁.append protocol₂)
    let whole := (unifSpec + ambient) + chal
    let publicWorld := ambient + chal
    let draw := (QueryImpl.id' whole).restrictRight
    let publicDraw := (QueryImpl.id' publicWorld).restrictRight
    change simulateQ QueryImpl.reassocRight (prefixDraw plainRoles protocol₁ protocol₂ draw c) =
      (liftM (prefixDraw plainRoles protocol₁ protocol₂ publicDraw c) : OracleComp
        (unifSpec + publicWorld) _)
    rw [← prefixDraw_comp plainRoles (m := OracleComp whole)
      (m' := OracleComp (unifSpec + publicWorld)) (fun x => simulateQ QueryImpl.reassocRight x)
      protocol₁ protocol₂ draw c,
      ← prefixDraw_comp plainRoles (m := OracleComp publicWorld)
        (m' := OracleComp (unifSpec + publicWorld)) (fun x => liftM x) protocol₁ protocol₂
          publicDraw c]
    congr 1

private theorem reassocRight_suffixQueries {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol} {α : Type} (path' : Path protocol₁)
    (program : OracleComp ((unifSpec + ambient) + challengeSpec plainRoles (protocol₂ path')) α) :
    simulateQ QueryImpl.reassocRight (simulateQ (suffixQueries plainRoles protocol₁ protocol₂
      path') program) =
      simulateQ (suffixQueries plainRoles protocol₁ protocol₂ path').routeWithCoins
        (simulateQ QueryImpl.reassocRight program) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  apply congrArg (simulateQ · program)
  ext q
  rcases q with (q | q) | c
  · exact simulateQ_spec_query _ _
  · simp only [QueryImpl.apply_compose, suffixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft_apply, QueryImpl.id'_apply, simulateQ_spec_query,
      QueryImpl.reassocRight_apply_inl_inr]
    rfl
  · simp only [QueryImpl.apply_compose, QueryImpl.reassocRight_apply_inr,
      simulateQ_HasQuery_query, QueryImpl.routeWithCoins, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply, suffixQueries]
    let chal := challengeSpec plainRoles (protocol₁.append protocol₂)
    let whole := (unifSpec + ambient) + chal
    let publicWorld := ambient + chal
    let draw := (QueryImpl.id' whole).restrictRight
    let publicDraw := (QueryImpl.id' publicWorld).restrictRight
    change simulateQ QueryImpl.reassocRight (suffixDraw plainRoles protocol₁ protocol₂ draw path'
      c) =
      (liftM (suffixDraw plainRoles protocol₁ protocol₂ publicDraw path' c) : OracleComp
        (unifSpec + publicWorld) _)
    rw [← suffixDraw_comp plainRoles (m := OracleComp whole)
      (m' := OracleComp (unifSpec + publicWorld)) (fun x => simulateQ QueryImpl.reassocRight x)
      protocol₁ protocol₂ draw path' c,
      ← suffixDraw_comp plainRoles (m := OracleComp publicWorld)
        (m' := OracleComp (unifSpec + publicWorld)) (fun x => liftM x) protocol₁ protocol₂
          publicDraw path' c]
    congr 1

/-! ### Composition in the public soundness predicate

The corollaries below state composition soundness with `Verifier.soundness`. The prefix premise
is the prefix verifier's soundness for the intermediate relation, under the prefix restriction of
the challenge draws. The suffix premise is each suffix verifier's soundness from every ambient
state. The reordering and inadmissibility premises range over admissible false input statements
and all provers. The constant family `PromiseRelation.const` judges every path the same way.
-/

/-- Composition soundness for `Verifier.soundness`: if `V₁` is sound with error `ε₁` for the
intermediate relation, accepts an inadmissible intermediate statement with probability at most `δ`,
and every `V₂ path` is sound with error `ε₂` from every ambient state, then `V₁.append V₂` is sound
with error `ε₁ + δ + ε₂`. The reordering premise `hreorder` states that taking the prefix decision
at the boundary leaves the distribution of the final verdict unchanged, for every admissible false
input and every prover. It can fail: the run of `V₁.append V₂` takes the prefix decision after the
suffix interaction, which can change shared ambient state.
`Verifier.append_soundness_of_soundness_of_pure` and
`Verifier.append_soundness_of_soundness_of_stateless` discharge it when the prefix decision makes
no ambient query or the ambient implementation keeps no state. -/
theorem Verifier.append_soundness_of_soundness {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol} {StmtIn : Type} {StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : PromiseRelation StmtIn) (middle : PromiseRelation StmtOut) (outputRelation :
      PromiseRelation U) (ε₁ δ ε₂ : ℝ≥0∞)
    (hreorder : ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
      ∀ (ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type)
        (prover : Prover plainRoles (unifSpec + ambient) (protocol₁.append protocol₂) ProverOut),
        (fun obs => obs.2.2) <$> (world.prod (.ofStateless challenges)).experiment
              ((V₁.append V₂).runWithCoins stmt prover) =ᵈ (fun obs => obs.2.2) <$>
            (world.prod (.ofStateless challenges)).experiment
              (simulateQ QueryImpl.reassocRight (Verifier.boundaryDecidedRun
                (V₁.liftWorld (ambient := unifSpec + ambient) inferInstance)
                (fun path => (V₂ path).liftWorld inferInstance) stmt prover)))
    (hprefix : V₁.soundness (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
      challenges⟩)) inputRelation (middle.const (Path protocol₁)) ε₁)
    (hadmissible : ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
      ∀ (ProverOut : Transcript plainRoles protocol₁ → Type)
        (prover : Prover plainRoles (unifSpec + ambient) protocol₁ ProverOut), Pr{let o ←
      ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)).experiment
          (V₁.runWithCoins stmt prover))}[∃ t, o.2.2 = some t ∧ ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state, (V₂ path).soundness (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩)) middle
          (outputRelation.const (Path (protocol₂ path))) ε₂) :
    (V₁.append V₂).soundness (world.prod (.ofStateless challenges)) inputRelation
      (outputRelation.const (Path (protocol₁.append protocol₂))) (ε₁ + δ + ε₂) := by
  rw [Verifier.soundness_iff_soundnessUsing] at hprefix ⊢
  intro ProverOut stmt hadm hfalse prover
  have horder := (hreorder stmt hadm hfalse ProverOut prover).prEvent_eq
    (fun v => ∃ u, v = some u ∧ outputRelation.language u)
  rw [prEvent_map, prEvent_map] at horder
  dsimp only
  simp only [(V₁.append V₂).runWithCoins_eq_reassocRight, Verifier.liftWorld_self] at horder
  change Pr{let obs ← ((world.prod (.ofStateless challenges)).experiment
    (simulateQ QueryImpl.reassocRight (((V₁.append V₂).liftWorld
      (ambient := unifSpec + ambient) inferInstance).run stmt prover)))}[
        ∃ u, obs.2.2 = some u ∧ outputRelation.language u] ≤ _
  rw [horder, Verifier.boundaryDecidedRun, simulateQ_bind, reassocRight_prefixQueries,
    StatefulOracle.experiment, simulateQ_bind, runGame_bind, simulateQ_simulateQ_prefixQueries]
  refine prEvent_bind_le_truth_invalid_uniform_ae _ _
    (fun b => ∃ t, b.1.2.2 = some t ∧ middle.language t)
    (fun b => ∀ t, b.1.2.2 = some t → middle.admissible t) _ ε₁ δ ε₂ ?_ ?_ ?_
  · have h := hprefix _ stmt hadm hfalse (Focal.splitPrefix prover)
    dsimp only at h
    rw [StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at h
    exact h
  · have h := hadmissible stmt hadm hfalse _ (Focal.splitPrefix prover)
    rw [V₁.runWithCoins_eq_reassocRight stmt (Focal.splitPrefix prover)
      (OracleSpec.SubSpec.identity _), Verifier.liftWorld_self,
      StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at h
    refine (prEvent_mono _ _ _ fun b hb => ?_).trans h
    simpa only [not_forall, exists_prop] using hb.2
  · refine ae_of_all _ fun b hnot hadm' => ?_
    rcases b with ⟨⟨tr₁, next, mid⟩, state⟩
    dsimp only at hnot hadm' ⊢
    simp only [simulateQ_bind, simulateQ_pure]
    rw [LawfulMonad.bind_pure_comp, StateT.run'_map', prEvent_map, reassocRight_suffixQueries,
      simulateQ_simulateQ_suffixQueries]
    erw [run'_simulateQ_prod_ofStateless]
    cases mid with
    | none =>
      rw [Verifier.onAccept_run_none, simulateQ_map, StatefulOracle.experiment_map, prEvent_map]
      simp
    | some t =>
      rw [Verifier.onAccept_run_some]
      have h := hsuffix tr₁.path state.1
      rw [Verifier.soundness_iff_soundnessUsing] at h
      exact h _ t (hadm' t rfl) (fun hl => hnot ⟨t, rfl, hl⟩) next

/-- An admissible input never leads the prefix verifier to accept an inadmissible intermediate
statement when every intermediate statement its decision can accept is admissible. -/
theorem Verifier.prEvent_inadmissible_eq_zero {protocol : Protocol} {StmtIn : Type} {StmtOut : Type}
    {ProverOut : Transcript plainRoles protocol → Type} (V : Verifier ambient protocol StmtIn
      (fun _ => StmtOut))
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (middle : PromiseRelation StmtOut) (stmt : StmtIn) (prover : Prover plainRoles ambient protocol
      ProverOut)
    (haccept : ∀ path v t, some t ∈ support (V.decide stmt path v).run → middle.admissible t) :
    Pr{let o ← oracle.experiment (liftComp (V.run stmt prover) _)}[
      ∃ t, o.2.2 = some t ∧ ¬ middle.admissible t] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun o ho => ?_
  rintro ⟨t, ht, hnot⟩
  simp only [StatefulOracle.experiment_liftComp, StatefulOracle.runGame, mem_support_bind_iff] at ho
  obtain ⟨state, -, ho⟩ := ho
  have hrun := OracleComp.support_simulateQ_run'_subset _ _ state ho
  have hverdict := V.verdict_mem_support_run stmt prover hrun
  rw [ht] at hverdict
  exact hnot (haccept _ _ t hverdict)

/-- Composition soundness with the usual two errors: when every intermediate statement that the
prefix decision can accept on an admissible input is admissible for the suffix, `δ` is zero and
`V₁.append V₂` is sound with error `ε₁ + ε₂`. -/
theorem Verifier.append_soundness_of_soundness_of_admissible {protocol₁ : Protocol}
    {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : PromiseRelation StmtIn) (middle : PromiseRelation StmtOut) (outputRelation :
      PromiseRelation U) (ε₁ ε₂ : ℝ≥0∞)
    (hreorder : ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
      ∀ (ProverOut : Transcript plainRoles (protocol₁.append protocol₂) → Type)
        (prover : Prover plainRoles (unifSpec + ambient) (protocol₁.append protocol₂) ProverOut),
        (fun obs => obs.2.2) <$> (world.prod (.ofStateless challenges)).experiment
              ((V₁.append V₂).runWithCoins stmt prover) =ᵈ (fun obs => obs.2.2) <$>
            (world.prod (.ofStateless challenges)).experiment
              (simulateQ QueryImpl.reassocRight (Verifier.boundaryDecidedRun
                (V₁.liftWorld (ambient := unifSpec + ambient) inferInstance)
                (fun path => (V₂ path).liftWorld inferInstance) stmt prover)))
    (hprefix : V₁.soundness (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
      challenges⟩)) inputRelation (middle.const (Path protocol₁)) ε₁)
    (haccept : ∀ stmt, inputRelation.admissible stmt → ∀ path v t,
      some t ∈ support (V₁.decide stmt path v).run → middle.admissible t)
    (hsuffix : ∀ path state, (V₂ path).soundness (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩)) middle
          (outputRelation.const (Path (protocol₂ path))) ε₂) :
    (V₁.append V₂).soundness (world.prod (.ofStateless challenges)) inputRelation
      (outputRelation.const (Path (protocol₁.append protocol₂))) (ε₁ + ε₂) := by
  have h := Verifier.append_soundness_of_soundness V₁ V₂ world challenges inputRelation middle
    outputRelation
    ε₁ 0 ε₂ hreorder hprefix
    (fun stmt hadm _ _ prover => by
      rw [V₁.runWithCoins_eq_reassocRight stmt prover (OracleSpec.SubSpec.identity _),
        Verifier.liftWorld_self,
        ← OracleComp.reassocRight, StatefulOracle.experiment_reassocRight]
      let V := V₁.liftWorld (ambient := unifSpec + ambient) inferInstance
      exact (V.prEvent_inadmissible_eq_zero
        (world.withImports.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
          challenges⟩))
        middle stmt prover
        (fun path v t ht => haccept stmt hadm path v t (by
          change _ ∈ support (liftComp (V₁.decide stmt path v).run (unifSpec + ambient)) at ht
          exact (mem_support_liftComp_iff _ _).mp ht))).le) hsuffix
  rwa [add_zero] at h

/-- With a prefix decision that makes no ambient query, composition soundness for
`Verifier.soundness` holds at `ε₁ + δ + ε₂` without a reordering premise. -/
theorem Verifier.append_soundness_of_soundness_of_pure {protocol₁ : Protocol}
    {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : PromiseRelation StmtIn) (middle : PromiseRelation StmtOut) (outputRelation :
      PromiseRelation U) (ε₁ δ ε₂ : ℝ≥0∞)
    (hpure : ∀ stmt path v, ∃ r, (V₁.decide stmt path v).run = pure r)
    (hprefix : V₁.soundness (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
      challenges⟩)) inputRelation (middle.const (Path protocol₁)) ε₁)
    (hadmissible : ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
      ∀ (ProverOut : Transcript plainRoles protocol₁ → Type)
        (prover : Prover plainRoles (unifSpec + ambient) protocol₁ ProverOut), Pr{let o ←
      ((world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)).experiment
          (V₁.runWithCoins stmt prover))}[∃ t, o.2.2 = some t ∧ ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state, (V₂ path).soundness (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩)) middle
          (outputRelation.const (Path (protocol₂ path))) ε₂) :
    (V₁.append V₂).soundness (world.prod (.ofStateless challenges)) inputRelation
      (outputRelation.const (Path (protocol₁.append protocol₂))) (ε₁ + δ + ε₂) :=
  Verifier.append_soundness_of_soundness V₁ V₂ world challenges inputRelation middle outputRelation
    ε₁ δ ε₂ (fun stmt _ _ _ prover => by
        rw [(V₁.append V₂).runWithCoins_eq_reassocRight stmt prover (OracleSpec.SubSpec.identity _),
          Verifier.liftWorld_self,
          liftWorld_append]
        have hpure' : ∀ path v, ∃ r,
            ((V₁.liftWorld (ambient := unifSpec + ambient) inferInstance).decide stmt path v).run =
              pure r := by
          intro path v
          obtain ⟨r, hr⟩ := hpure stmt path v
          exact ⟨r, by simp [Verifier.liftWorld, hr]⟩
        rw [Verifier.boundaryDecidedRun_eq_of_pure _ _ stmt prover hpure'])
    hprefix hadmissible hsuffix

/-- Under a stateless ambient implementation, composition soundness for `Verifier.soundness`
holds at `ε₁ + δ + ε₂` for any prefix verifier, without a reordering premise. -/
theorem Verifier.append_soundness_of_soundness_of_stateless {protocol₁ : Protocol}
    {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn (fun _ => StmtOut))
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut (fun _ => U))
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : PromiseRelation StmtIn) (middle : PromiseRelation StmtOut) (outputRelation :
      PromiseRelation U) (ε₁ δ ε₂ : ℝ≥0∞)
    (hprefix : V₁.soundness ((StatefulOracle.mk σ init (g.liftTarget _)).prod
      (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)) inputRelation
        (middle.const (Path protocol₁)) ε₁)
    (hadmissible : ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
      ∀ (ProverOut : Transcript plainRoles protocol₁ → Type)
        (prover : Prover plainRoles (unifSpec + ambient) protocol₁ ProverOut),
        Pr{let o ← (((StatefulOracle.mk σ init (g.liftTarget _)).prod
          (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)).experiment
          (V₁.runWithCoins stmt prover))}[∃ t, o.2.2 = some t ∧ ¬ middle.admissible t] ≤ δ)
    (hsuffix : ∀ path state, (V₂ path).soundness ((StatefulOracle.mk σ (pure state) (g.liftTarget
      _)).prod (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩)) middle
        (outputRelation.const (Path (protocol₂ path))) ε₂) : (V₁.append V₂).soundness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)) inputRelation
      (outputRelation.const (Path (protocol₁.append protocol₂))) (ε₁ + δ + ε₂) :=
  Verifier.append_soundness_of_soundness V₁ V₂ ⟨σ, init, g.liftTarget (StateT σ ProbComp)⟩
    challenges inputRelation middle outputRelation
    ε₁ δ ε₂ (fun stmt _ _ _ prover => by
      rw [(V₁.append V₂).runWithCoins_eq_reassocRight stmt prover (OracleSpec.SubSpec.identity _),
        Verifier.liftWorld_self,
        liftWorld_append]
      rw [← OracleComp.reassocRight, ← OracleComp.reassocRight,
        StatefulOracle.experiment_reassocRight, StatefulOracle.experiment_reassocRight]
      have horacle : (StatefulOracle.mk σ init (g.liftTarget (StateT σ ProbComp))).withImports =
            StatefulOracle.mk σ init
              ((QueryImpl.id' unifSpec + g).liftTarget (StateT σ ProbComp)) := by
        unfold StatefulOracle.withImports
        congr 1
        ext q : 1
        cases q <;> rfl
      rw [horacle]
      exact (Verifier.boundaryDecidedRun_evalDistEq_of_stateless
        (V₁.liftWorld (ambient := unifSpec + ambient) inferInstance)
        (fun path => (V₂ path).liftWorld inferInstance) stmt prover init
        (QueryImpl.id' unifSpec + g) challenges).map _)
    hprefix hadmissible hsuffix
end standalone
end Interactive
