/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Basic
import ArkLib.Interactive.Choreo.Projection
import ArkLib.Interactive.Security.RoundByRound.Extraction
import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
import Mathlib.Algebra.Field.ZMod

/-!
# Acceptance tests for `RBRKnowledgeTree` and `RBRKnowledgeCert`

1. Plain 1-round algebraic witness extraction test (`Verifier.rbrKnowledgeSoundnessOfNodes` via
   `RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessOfNodes` and `Choreo.verifier`): extracts a
   degree-`≤ d` witness polynomial `p₁` from the folded output witness `q` via
   `r⁻¹ • (q - p₀)` with per-node error `1 / |F|`.
2. FRI-style 1-round `Choreo` (`Mode.oracle`) fold extraction test
   (`OracleVerifier.rbrKnowledgeSoundnessOfNodes` via
   `RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes` and
   `Choreo.oracleVerifier_validAcceptance_iff`), with concrete `ZMod 5` instantiation (`1 / 5 < 1`
   and `4 / 5 < 1`) and concrete accept/reject `#guard_msgs` / `#eval` checks.
3. Axiom-cleanliness checks (`Lean.collectAxioms`) on every public theorem in `KnowledgeTree.lean`
   and the test theorems.
-/

open scoped ENNReal NNReal
open PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec MeasureTheory

namespace Security.RoundByRoundKnowledgeTreeTests

private theorem evalDist_selectElem_singleton_le {R : Type} [Fintype R]
    [SampleableType R] (x : R) :
    letI : MeasurableSpace R := ⊤
    𝒟[(SampleableType.selectElem : ProbComp R)] {r : R | r = x} ≤
      ((((1 : ℝ≥0) / Fintype.card R) : ℝ≥0) : ℝ≥0∞) := by
  classical
  let _ : MeasurableSpace R := ⊤
  rw [SampleableType.evalDist_selectElem_eq_uniform, ProbabilityTheory.uniformOn_univ_apply_setOf]
  have hset : Finset.univ.filter (fun r : R => r = x) = {x} := by
    ext r
    simp
  rw [hset, Finset.card_singleton]
  simp

private theorem evalDist_selectElem_ne_le {R : Type} [Fintype R]
    [SampleableType R] (z₀ : R) :
    letI : MeasurableSpace R := ⊤
    𝒟[(SampleableType.selectElem : ProbComp R)] {z : R | z ≠ z₀} ≤
      ((((Fintype.card R - 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  classical
  let _ : MeasurableSpace R := ⊤
  rw [SampleableType.evalDist_selectElem_eq_uniform, ProbabilityTheory.uniformOn_univ_apply_setOf]
  have hset : Finset.univ.filter (fun z : R => z ≠ z₀) = Finset.univ.erase z₀ := by
    ext z
    simp [Finset.mem_erase, ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ,
    ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_natCast, ENNReal.coe_natCast]

/-! ### 1. Plain 1-round algebraic witness extraction test -/

section PlainKnowledge

/-- Evaluate a coefficient vector `c : Fin (d + 1) → F` at `x : F`. -/
def evalCoeffs {F : Type} [Semiring F] {d : ℕ} (c : Fin (d + 1) → F) (x : F) : F :=
  ∑ j : Fin (d + 1), c j * x ^ (j : ℕ)

private theorem evalCoeffs_smul_sub {F : Type} [Field F] {d : ℕ} (r : F)
    (q p₀ : Fin (d + 1) → F) (x : F) :
    evalCoeffs (r⁻¹ • (q - p₀)) x = r⁻¹ * (evalCoeffs q x - evalCoeffs p₀ x) := by
  simp [evalCoeffs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- Plain 1-round folding protocol: verifier sends challenge `r : F`, prover sends a degree-`≤ d`
polynomial represented by its coefficient vector `Fin (d + 1) → F`. -/
abbrev plainFoldProto (F : Type) (d : ℕ) : Protocol :=
  Protocol.challenge F (Protocol.message (Fin (d + 1) → F) fun _ => Protocol.done)

/-- Plain 1-round folding choreography: given private prover witness `p₁ : Fin (d + 1) → F`, the
prover sends `p₀ + r • p₁`, and the verifier checks `g(dom i) = p₀(dom i) + r * v₁(i)` and
outputs `r`. -/
def plainFoldChoreo (F : Type) [Field F] [DecidableEq F] {n d : ℕ} (dom : Fin n → F)
    (stmt : (Fin (d + 1) → F) × (Fin n → F)) :
    PlainChoreo (Fin (d + 1) → F) Unit F (plainFoldProto F d) :=
  .challenge F fun r =>
  .plainSendDet (Fin (d + 1) → F) (fun p₁ => ⟨stmt.1 + r • p₁, ()⟩) fun g =>
  .guard "fold_eval"
    (decide (∀ i : Fin n, evalCoeffs g (dom i) = evalCoeffs stmt.1 (dom i) + r * stmt.2 i))
    (.plainDone r)

/-- Input relation: `p₁ : Fin (d + 1) → F` interpolates `v₁ : Fin n → F` on `dom`. -/
def plainFoldRelIn (F : Type) [Field F] {n d : ℕ} (dom : Fin n → F)
    (stmt : (Fin (d + 1) → F) × (Fin n → F)) (p₁ : Fin (d + 1) → F) : Prop :=
  ∀ i : Fin n, evalCoeffs p₁ (dom i) = stmt.2 i

/-- Output relation: the output witness `q` equals the prover's sent polynomial `tr.2.1`
(leaving folding consistency to the `"fold_eval"` guard). -/
def plainFoldRelOut (F : Type) {n d : ℕ} (_dom : Fin n → F)
    (_stmt : (Fin (d + 1) → F) × (Fin n → F)) (tr : Transcript (plainFoldProto F d))
    (_rOut : F) (q : Fin (d + 1) → F) : Prop :=
  q = tr.2.1

/-- Uniform challenge draw for `plainFoldProto`. -/
def plainFoldDraw (F : Type) [Semiring F] [SampleableType F] (d : ℕ) :
    QueryImpl (challengeSpec plainRoles (plainFoldProto F d)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => (SampleableType.selectElem : ProbComp F)
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim⟩

/-- Plain-mode RBR knowledge soundness via `RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessOfNodes`,
extracting `p₁ := r⁻¹ • (q - p₀)` from the output witness `q` with error `1 / |F|`. -/
theorem plainFold_rbrKnowledgeSoundness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] {n d : ℕ} (dom : Fin n → F) :
    (Choreo.verifier (plainFoldChoreo F dom (n := n) (d := d))).rbrKnowledgeSoundnessOfNodes
      (σ := Unit) QueryImpl.empty (plainFoldRelIn F dom) (plainFoldRelOut F dom)
      (plainFoldDraw F d)
      (fun _ => (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessOfNodes
    (Choreo.verifier (plainFoldChoreo F dom)) QueryImpl.empty _ _ _ _ ?_
  rintro ⟨p₀, v₁⟩
  refine
    { WitRoot := Fin (d + 1) → F
      goodRoot := plainFoldRelIn F dom (p₀, v₁)
      extractRoot := some
      hroot := fun p₁ hp₁ => ⟨p₁, rfl, hp₁⟩
      tree := ?_ }
  refine RBRKnowledgeTree.plainChallengeOfNodes (fun _ => Fin (d + 1) → F)
    (fun r q => ∀ i : Fin n, evalCoeffs q (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i)
    (fun r q => r⁻¹ • (q - p₀)) ?_ fun r => ?_
  · let _ : MeasurableSpace F := ⊤
    have hsub :
        {r : F | ∃ q : Fin (d + 1) → F,
          ¬ plainFoldRelIn F dom (p₀, v₁) (r⁻¹ • (q - p₀)) ∧
          ∀ i : Fin n, evalCoeffs q (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i} ⊆
        {r : F | r = (0 : F)} := by
      rintro r ⟨q, hnot, hq⟩
      by_contra hne
      rw [Set.mem_ofPred_eq] at hne
      apply hnot
      intro i
      rw [evalCoeffs_smul_sub, hq i]
      ring_nf
      simp [hne]
    dsimp only [rootDraw, plainFoldDraw, id]
    exact (measure_mono hsub).trans (evalDist_selectElem_singleton_le (0 : F))
  · refine RBRKnowledgeTree.plainMessageKeepOfNodes fun g => .done id fun q hacc => ?_
    rw [Choreo.verifier_validAcceptance_iff] at hacc
    rcases hacc with ⟨hchks, hrel⟩
    have hmatch :
        decide (∀ i : Fin n,
          evalCoeffs g (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i) = true :=
      hchks ⟨"fold_eval", _⟩ (by simp [plainFoldChoreo, Choreo.eval])
    have hq : q = g := by
      simpa [plainFoldRelOut, plainFoldChoreo, Choreo.eval] using hrel
    subst hq
    exact decide_eq_true_eq.mp hmatch

end PlainKnowledge

/-! ### 2. FRI-style 1-round `Choreo` (`Mode.oracle`) fold extraction test -/

section FriFoldKnowledge

/-- Input oracle slot for the 1-round fold: `(f₀, f₁) : (F → F) × (F → F)` queried
pointwise via `OracleInterface.instProd`. -/
abbrev friInSlot (F : Type) : Slot :=
  ⟨(F → F) × (F → F), OracleInterface.instProd⟩

/-- Input oracle bundle for the 1-round fold. -/
abbrev friInBundle (F : Type) : OracleBundle :=
  (friInSlot F).bundle

/-- Input oracle handle for `friFoldChoreo`. -/
def friInHandle (F : Type) : Handle (.base (friInBundle F)) (friInSlot F) :=
  OracleMap.id (friInBundle F)

/-- Output oracle bundle forwarding the folded oracle `g : F → F`. -/
abbrev friOutBundle (F : Type) : OracleBundle :=
  OracleBundle.of (F → F) inferInstance

/-- 1-round FRI-style folding protocol: challenge `α : F`, prover oracle `g : F → F`,
query challenge `z : F`. -/
abbrev friFoldProto (F : Type) : OracleProtocol :=
  OracleProtocol.challenge F (OracleProtocol.oracle (F → F) OracleInterface.instFunction
    (OracleProtocol.challenge F OracleProtocol.done))

/-- 1-round FRI-style folding choreography in `Choreo .oracle`: draws `α : F`, receives oracle `g`,
samples query `z : F`, uses `VProg.ask` on the input and folded oracles, and checks consistency with
`.guard`. -/
def friFoldChoreo (F : Type) [Field F] [DecidableEq F]
    (honestFold : F → (F → F) × (F → F) → F → F) :
    Unit → Choreo .oracle (.base (friInBundle F)) (friOutBundle F) Unit Unit (F × F)
      (friFoldProto F)
  | () =>
    .challenge F fun α =>
    .sendOracle (F → F) (fun _ inData => pure (honestFold α inData, ())) fun hG =>
    .challenge F fun z =>
    .vprog (do
      let f₀z : F ← VProg.ask (friInHandle F) (Sum.inl z)
      let f₁z : F ← VProg.ask (friInHandle F) (Sum.inr z)
      let gz : F ← VProg.ask hG z
      pure (f₀z, f₁z, gz)) fun ⟨f₀z, f₁z, gz⟩ =>
    .guard "fold_consistent" (gz == f₀z + α * f₁z)
      (.done (α, z) (fwd hG))

@[simp]
theorem eval_friFoldChoreo (F : Type) [Field F] [DecidableEq F]
    (honestFold : F → (F → F) × (F → F) → F → F)
    (f₀ f₁ : F → F) (α : F) (g : F → F) (z : F) :
    (friFoldChoreo F honestFold ()).eval (f₀, f₁) ⟨α, ⟨g, ⟨z, ()⟩⟩⟩ =
      ([⟨"fold_consistent", g z == f₀ z + α * f₁ z⟩], (α, z), g) := by
  dsimp only [friFoldChoreo, Choreo.eval, Choreo.sendOracle, Choreo.done, fwd, liftHandle]
  simp only [VProg.eval_monadBind, VProg.eval_pure]
  rfl

/-- Computable enumeration of all vectors `Fin m → α` with entries in `xs`. -/
def allVecs {α : Type} (xs : List α) : (m : ℕ) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m + 1 => xs.flatMap fun a => (allVecs xs m).map fun tail => Fin.cons a tail

private theorem mem_allVecs {α : Type} {xs : List α} (hxs : ∀ a : α, a ∈ xs) :
    ∀ {m : ℕ} (v : Fin m → α), v ∈ allVecs xs m
  | 0, v => by
      simp [allVecs, Subsingleton.elim v Fin.elim0]
  | m + 1, v => by
      simp only [allVecs, List.mem_flatMap, List.mem_map]
      refine ⟨v 0, hxs (v 0), Fin.tail v, mem_allVecs hxs (Fin.tail v), ?_⟩
      ext i
      exact Fin.cases rfl (fun _ => rfl) i

/-- Computable finite-search recovery of a coefficient vector `p : Fin (d + 1) → F` matching `f`
on every element of `enumF`. -/
def findPolyVec {F : Type} [Semiring F] [DecidableEq F] (enumF : List F) (d : ℕ)
    (f : F → F) : Option (Fin (d + 1) → F) :=
  (allVecs enumF (d + 1)).find? fun p => enumF.all fun x => f x == evalCoeffs p x

private theorem findPolyVec_some {F : Type} [Semiring F] [DecidableEq F] {enumF : List F}
    (hEnum : ∀ x : F, x ∈ enumF) {d : ℕ} {f : F → F} {p : Fin (d + 1) → F}
    (hfind : findPolyVec enumF d f = some p) :
    ∀ x, f x = evalCoeffs p x := by
  have hmem := List.find?_some hfind
  intro x
  exact beq_iff_eq.mp (List.all_eq_true.mp hmem x (hEnum x))

private theorem exists_of_findPolyVec_none {F : Type} [Semiring F] [DecidableEq F] {enumF : List F}
    (hEnum : ∀ x : F, x ∈ enumF) {d : ℕ} {f : F → F}
    (hnone : findPolyVec enumF d f = none) :
    ¬ ∃ p : Fin (d + 1) → F, ∀ x, f x = evalCoeffs p x := by
  rintro ⟨p, hp⟩
  have hmem := List.find?_eq_none.mp hnone p (mem_allVecs hEnum p)
  simp [hp] at hmem

/-- Input relation: both input oracles `f₀, f₁` are evaluations of degree-`≤ d` polynomials
represented by coefficient vectors `(p₀, p₁) : (Fin (d + 1) → F) × (Fin (d + 1) → F)`. -/
def friRelIn (F : Type) [Semiring F] (d : ℕ)
    (stmt : Unit × ((F → F) × (F → F)))
    (wit : (Fin (d + 1) → F) × (Fin (d + 1) → F)) : Prop :=
  (∀ x, stmt.2.1 x = evalCoeffs wit.1 x) ∧ (∀ x, stmt.2.2 x = evalCoeffs wit.2 x)

/-- Output relation: forwarded output oracle `g` is the evaluation of `q : Fin (d + 1) → F`. -/
def friRelOut (F : Type) [Semiring F] (d : ℕ)
    (_stmt : Unit × ((F → F) × (F → F))) (_tr : OracleTranscript (friFoldProto F))
    (out : OracleVerifier.Output (F × F) (friOutBundle F)) (q : Fin (d + 1) → F) : Prop :=
  ∀ x, out.2 x = evalCoeffs q x

/-- Uniform draws at both challenge nodes of `friFoldProto`. -/
def friUniformDraw (F : Type) [Semiring F] [SampleableType F] :
    QueryImpl (challengeSpec oracleRoles (friFoldProto F)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => (SampleableType.selectElem : ProbComp F)
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, _⟩ =>
        (SampleableType.selectElem : ProbComp F)
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim⟩

/-- Per-node error bound: `1 / |F|` at the folding challenge `α`, and `(|F| - 1) / |F|` at the
consistency query `z`. -/
noncomputable def friFoldErr (F : Type) [Fintype F] :
    ChallengeNode oracleRoles (friFoldProto F) → ℝ≥0∞
  | ⟨.inl ⟨⟩, _⟩ => (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, _⟩ =>
      ((((Fintype.card F - 1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- Computable FRI fold extractor: recovers `p₀` by finite search (`findPolyVec`) and
sets `p₁ := α⁻¹ • (q - p₀)`. -/
def friFoldExtract {F : Type} [Field F] [DecidableEq F] (enumF : List F) (d : ℕ)
    (f₀ : F → F) (α : F) (q : Fin (d + 1) → F) :
    (Fin (d + 1) → F) × (Fin (d + 1) → F) :=
  match findPolyVec enumF d f₀ with
  | some p₀ => (p₀, α⁻¹ • (q - p₀))
  | none => (0, 0)

/-- Computable `RBRKnowledgeCert` for `friFoldChoreo`, parameterized by an error bound `ε`
exceeding `1 / |F|` at `α` and `(|F| - 1) / |F|` at `z`, and using `friFoldExtract`
(`findPolyVec`). Keeping `ε` abstract lets callers both instantiate `friFoldErr F` for the
soundness theorem and evaluate `toKnowledgeStateFunction` / `extractAlong` computably. -/
def friFoldCert {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    (d : ℕ) (honestFold : F → (F → F) × (F → F) → F → F)
    (enumF : List F) (hEnum : ∀ x : F, x ∈ enumF)
    (ε : ChallengeNode oracleRoles (friFoldProto F) → ℝ≥0∞)
    (hε₁ :
      (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) ≤ ε ⟨.inl ⟨⟩, rfl⟩)
    (hε₂ : ∀ α g,
      ((((Fintype.card F - 1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) ≤
        (errChild oracleRoles (errChild oracleRoles ε α) g) ⟨.inl ⟨⟩, rfl⟩)
    (stmt : Unit × ((F → F) × (F → F))) :
    RBRKnowledgeCert oracleRoles (friFoldProto F)
      ((Fin (d + 1) → F) × (Fin (d + 1) → F)) (friRelIn F d stmt)
      (fun _ => Fin (d + 1) → F)
      (fun tr q => (Choreo.oracleVerifier (friFoldChoreo F honestFold)).validAcceptance stmt tr
        {stmtOut | friRelOut F d stmt tr stmtOut q})
      (PrefixDraw.ofNodes oracleRoles (friUniformDraw F))
      (PrefixError.ofNodes oracleRoles ε) :=
  let ⟨⟨⟩, ⟨f₀, f₁⟩⟩ := stmt
  { WitRoot := (Fin (d + 1) → F) × (Fin (d + 1) → F)
    goodRoot := friRelIn F d ((), (f₀, f₁))
    extractRoot := some
    hroot := fun w hw => ⟨w, rfl, hw⟩
    tree := RBRKnowledgeTree.oracleChallengeOfNodes (fun _ => Fin (d + 1) → F)
      (fun α q => ∀ x, f₀ x + α * f₁ x = evalCoeffs q x) (friFoldExtract enumF d f₀) (by
        classical
        let _ : MeasurableSpace F := ⊤
        let badAlpha : Set F :=
          {α : F | ∃ q : Fin (d + 1) → F,
            ¬ friRelIn F d ((), (f₀, f₁)) (friFoldExtract enumF d f₀ α q) ∧
            ∀ x, f₀ x + α * f₁ x = evalCoeffs q x}
        have hsubsing : badAlpha.Subsingleton := by
          cases hfind : findPolyVec enumF d f₀ with
          | some p₀ =>
              have hp₀ : ∀ x, f₀ x = evalCoeffs p₀ x := findPolyVec_some hEnum hfind
              have hsub0 : badAlpha ⊆ {(0 : F)} := by
                rintro α ⟨q, hnot, hq⟩
                by_contra hne
                rw [Set.mem_singleton_iff] at hne
                apply hnot
                dsimp only [friFoldExtract]
                rw [hfind]
                refine ⟨hp₀, fun x => ?_⟩
                rw [evalCoeffs_smul_sub, ← hq x, ← hp₀ x]
                ring_nf
                simp [hne]
              exact Set.Subsingleton.anti Set.subsingleton_singleton hsub0
          | none =>
              have hno : ¬ ∃ p₀ : Fin (d + 1) → F, ∀ x, f₀ x = evalCoeffs p₀ x :=
                exists_of_findPolyVec_none hEnum hfind
              intro α₁ h₁ α₂ h₂
              by_contra hne
              rcases h₁ with ⟨q₁, _, hq₁⟩
              rcases h₂ with ⟨q₂, _, hq₂⟩
              apply hno
              let p₁ : Fin (d + 1) → F := (α₁ - α₂)⁻¹ • (q₁ - q₂)
              let p₀ : Fin (d + 1) → F := q₁ - α₁ • p₁
              refine ⟨p₀, fun x => ?_⟩
              have hp₁ : evalCoeffs p₁ x = f₁ x := by
                dsimp only [p₁]
                rw [evalCoeffs_smul_sub, ← hq₁ x, ← hq₂ x]
                have hnz : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
                calc (α₁ - α₂)⁻¹ * (f₀ x + α₁ * f₁ x - (f₀ x + α₂ * f₁ x))
                    = (α₁ - α₂)⁻¹ * ((α₁ - α₂) * f₁ x) := by ring
                  _ = f₁ x := inv_mul_cancel_left₀ hnz (f₁ x)
              dsimp only [p₀]
              simp only [evalCoeffs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
                Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
              change f₀ x = evalCoeffs q₁ x - α₁ * evalCoeffs p₁ x
              rw [hp₁, ← hq₁ x]
              ring
        change 𝒟[(SampleableType.selectElem : ProbComp F)] badAlpha ≤ ε ⟨.inl ⟨⟩, rfl⟩
        refine le_trans ?_ hε₁
        rcases hsubsing.eq_empty_or_singleton with hempty | ⟨α₀, hsing⟩
        · rw [hempty, measure_empty]
          exact zero_le
        · have hsub' : badAlpha ⊆ {α : F | α = α₀} := by
            intro α hα
            rw [hsing, Set.mem_singleton_iff] at hα
            exact hα
          exact (measure_mono hsub').trans (evalDist_selectElem_singleton_le α₀))
      fun α => RBRKnowledgeTree.oracleKeepOfNodes fun g =>
        RBRKnowledgeTree.oracleChallengeOfNodes (fun _ => Fin (d + 1) → F)
          (fun z q => g z = f₀ z + α * f₁ z ∧ ∀ x, g x = evalCoeffs q x)
          (fun _ q => q) (by
            classical
            let _ : MeasurableSpace F := ⊤
            let badZ : Set F :=
              {z : F | ∃ q : Fin (d + 1) → F,
                ¬ (∀ x, f₀ x + α * f₁ x = evalCoeffs q x) ∧
                (g z = f₀ z + α * f₁ z ∧ ∀ x, g x = evalCoeffs q x)}
            change 𝒟[(SampleableType.selectElem : ProbComp F)] badZ ≤
              (errChild oracleRoles (errChild oracleRoles ε α) g) ⟨.inl ⟨⟩, rfl⟩
            refine le_trans ?_ (hε₂ α g)
            by_cases hall : ∀ z : F, g z = f₀ z + α * f₁ z
            · have hempty : badZ = ∅ :=
                Set.eq_empty_iff_forall_notMem.mpr fun z ⟨q, hnot, _, hq⟩ =>
                  hnot (fun x => (hall x).symm.trans (hq x))
              rw [hempty, measure_empty]
              exact zero_le
            · push Not at hall
              rcases hall with ⟨z₀, hz₀⟩
              have hsub : badZ ⊆ {z : F | z ≠ z₀} := by
                rintro z ⟨q, _, hgz, _⟩ hzeq
                subst hzeq
                exact hz₀ hgz
              exact (measure_mono hsub).trans (evalDist_selectElem_ne_le z₀))
          fun z => .done id fun q hacc => by
            rw [Choreo.oracleVerifier_validAcceptance_iff] at hacc
            rcases hacc with ⟨hchks, hrel⟩
            rw [eval_friFoldChoreo] at hchks hrel
            have hfold : (g z == f₀ z + α * f₁ z) = true :=
              hchks ⟨"fold_consistent", _⟩ (by simp)
            have hrel' : ∀ x, g x = evalCoeffs q x := by
              simpa [friRelOut] using hrel
            exact ⟨beq_iff_eq.mp hfold, hrel'⟩ }

/-- Oracle-mode RBR knowledge soundness of `friFoldChoreo` proved via
`RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes` and
`Choreo.oracleVerifier_validAcceptance_iff`. -/
theorem friFold_rbrKnowledgeSoundness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (d : ℕ)
    (honestFold : F → (F → F) × (F → F) → F → F)
    (enumF : List F) (hEnum : ∀ x : F, x ∈ enumF) :
    (Choreo.oracleVerifier (friFoldChoreo F honestFold)).rbrKnowledgeSoundnessOfNodes
      (friRelIn F d) (friRelOut F d) (friUniformDraw F) (friFoldErr F) :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes
    (Choreo.oracleVerifier (friFoldChoreo F honestFold)) _ _ _ _
    (friFoldCert d honestFold enumF hEnum (friFoldErr F) le_rfl (fun _ _ => le_rfl))

/-! ### 3. Concrete `ZMod 5` instantiation and execution checks -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Honest linear fold `(f₀, f₁) ↦ f₀ + α • f₁`. -/
def honestLinearFold (α : ZMod 5) (inData : (ZMod 5 → ZMod 5) × (ZMod 5 → ZMod 5)) :
    ZMod 5 → ZMod 5 :=
  fun x => inData.1 x + α * inData.2 x

private def testDom : Fin 3 → ZMod 5 := ![0, 1, 2]

/-- Concrete `ZMod 5` plain-mode extraction theorem with bound `1 / 5 < 1`. -/
theorem plainFold_rbrKnowledgeSoundness_zmod5 :
    (Choreo.verifier
      (plainFoldChoreo (ZMod 5) testDom (n := 3) (d := 1))).rbrKnowledgeSoundnessOfNodes
      (σ := Unit) QueryImpl.empty (plainFoldRelIn (ZMod 5) testDom)
      (plainFoldRelOut (ZMod 5) testDom) (plainFoldDraw (ZMod 5) 1)
      (fun _ => (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞)) := by
  simpa using plainFold_rbrKnowledgeSoundness (F := ZMod 5) testDom (n := 3) (d := 1)

/-- Concrete `ZMod 5` oracle-mode FRI fold extraction theorem with bounds `1 / 5 < 1` and
`4 / 5 < 1`. -/
theorem friFold_rbrKnowledgeSoundness_zmod5 :
    (Choreo.oracleVerifier (friFoldChoreo (ZMod 5) honestLinearFold)).rbrKnowledgeSoundnessOfNodes
      (friRelIn (ZMod 5) 1) (friRelOut (ZMod 5) 1) (friUniformDraw (ZMod 5))
      (friFoldErr (ZMod 5)) :=
  friFold_rbrKnowledgeSoundness 1 honestLinearFold [0, 1, 2, 3, 4] (by decide)

example : friFoldErr (ZMod 5) ⟨.inl ⟨⟩, rfl⟩ =
    (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) := by
  simp [friFoldErr]

example : friFoldErr (ZMod 5) ⟨.inr ⟨(), .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, rfl⟩ =
    (((4 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) := by
  simp [friFoldErr]

example : (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
  norm_num

example : (((4 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
  norm_num

-- Concrete `#eval` / `#guard_msgs` check of `Choreo.oracleVerifier` accept/reject AND computable
-- FRI fold extraction through `friFoldCert.toKnowledgeStateFunction` and `extractAlong`:
-- recovers `p₀ = ![1, 2]` and `p₁ = ![3, 1]` from `q = ![2, 4]` at `α = 2`, checking both the
-- recovered coefficients `(1, 2)` and `(3, 1)` and evaluations at `f₀`, `f₁` on `ZMod 5`.
/-- info: true -/
#guard_msgs in
#eval
  let V := Choreo.oracleVerifier (friFoldChoreo (ZMod 5) honestLinearFold)
  let f₀ : ZMod 5 → ZMod 5 := fun x => 1 + 2 * x
  let f₁ : ZMod 5 → ZMod 5 := fun x => 3 + x
  let α : ZMod 5 := 2
  let z : ZMod 5 := 4
  let gHonest : ZMod 5 → ZMod 5 := honestLinearFold α (f₀, f₁)
  let gBad : ZMod 5 → ZMod 5 := fun x => if x == 4 then 0 else gHonest x
  let accOk := match V.decisionOn ((), (f₀, f₁)) ⟨α, ⟨gHonest, ⟨z, ⟨⟩⟩⟩⟩ with
    | some ((α', z'), outG) => (α' == α) && (z' == z) && (outG 4 == gHonest 4)
    | none => false
  let rejOk := (V.decisionOn ((), (f₀, f₁)) ⟨α, ⟨gBad, ⟨z, ⟨⟩⟩⟩⟩).isNone
  let qOut : Fin 2 → ZMod 5 := ![2, 4]
  let h1 : (((1 : ℝ≥0) / Fintype.card (ZMod 5) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ZMod.card, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    norm_num
  let h2 : ∀ (_ _ : _),
      ((((Fintype.card (ZMod 5) - 1 : ℕ) : ℝ≥0) /
        Fintype.card (ZMod 5) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    intro _ _
    rw [ZMod.card, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    norm_num
  let ksf := RBRKnowledgeCert.toKnowledgeStateFunction oracleRoles
    (fun stmt => friRelIn (ZMod 5) 1 stmt)
    (fun stmt tr q => V.validAcceptance stmt tr {stmtOut | friRelOut (ZMod 5) 1 stmt tr stmtOut q})
    (friFoldCert 1 honestLinearFold [0, 1, 2, 3, 4] (by decide) (fun _ => 1) h1 h2)
  let extRes := ksf.extractAlong ((), (f₀, f₁)) ⟨α, ⟨gHonest, ⟨z, ⟨⟩⟩⟩⟩ qOut
  let extOk := match extRes with
    | some (p₀', p₁') =>
        (p₀' 0 == 1) && (p₀' 1 == 2) && (p₁' 0 == 3) && (p₁' 1 == 1) &&
          ([0, 1, 2, 3, 4].all fun x =>
            (evalCoeffs p₀' x == f₀ x) && (evalCoeffs p₁' x == f₁ x))
    | none => false
  accOk && rejOk && extOk

-- Concrete `#eval` / `#guard_msgs` check of `Choreo.verifier` and honest `toProverStrategy` on
-- `plainFoldChoreo` over `ZMod 5` at nonzero challenge `r = 2`: `p₀ = ![1, 2]` (`1 + 2x`),
-- `p₁ = ![3, 1]` (`3 + x`), `v₁ = ![3, 4, 0]` (`p₁` on `[0, 1, 2]`), the prover sends
-- `gHonest = ![2, 4]`, `V` accepts with `2`, and tampered `gBad = ![2, 3]` rejects.
/-- info: true -/
#guard_msgs in
#eval
  let s := plainFoldChoreo (ZMod 5) testDom (n := 3) (d := 1)
  let V := Choreo.verifier s
  let p₀ : Fin 2 → ZMod 5 := ![1, 2]
  let p₁ : Fin 2 → ZMod 5 := ![3, 1]
  let v₁ : Fin 3 → ZMod 5 := ![3, 4, 0]
  let r : ZMod 5 := 2
  let strat := (s (p₀, v₁)).toProverStrategy p₁ ()
  let step1 := evalWithAnswerFn ⟨fun _ => default⟩ strat
  let step2 := evalWithAnswerFn ⟨fun _ => default⟩ (step1 r)
  let gHonest : Fin 2 → ZMod 5 := step2.1
  let gBad : Fin 2 → ZMod 5 := ![2, 3]
  let proverOk := (gHonest 0 == (2 : ZMod 5)) && (gHonest 1 == (4 : ZMod 5))
  let evalEmpty := evalWithAnswerFn ⟨fun q : PEmpty.{1} => q.elim⟩
  let accOk := match evalEmpty (V.verify (p₀, v₁) ⟨r, ⟨gHonest, ⟨⟩⟩⟩).run with
    | some rOut => rOut == r
    | none => false
  let rejOk := (evalEmpty (V.verify (p₀, v₁) ⟨r, ⟨gBad, ⟨⟩⟩⟩).run).isNone
  proverOk && accOk && rejOk

-- Concrete `#eval` / `#guard_msgs` check of computable certificate extraction (`extractLeafAt`,
-- `extractStepAt`, `RBRKnowledgeCert.toKnowledgeStateFunction`, and `weaken`).
/-- info: (42, 42, 42, 42, 42, 42) -/
#guard_msgs in
#eval
  let draw0 : PrefixDraw plainRoles ProbComp Protocol.done := fun _ h => nomatch h
  let err0 : PrefixError plainRoles Protocol.done := fun _ h => nomatch h
  let cert0 : RBRKnowledgeCert plainRoles Protocol.done Nat (fun n => n = 42)
      (fun _ => Nat) (fun _ w => w = 41) draw0 err0 :=
    { WitRoot := Nat
      goodRoot := fun n => n = 42
      extractRoot := some
      hroot := fun n hn => ⟨n, rfl, hn⟩
      tree := .done (fun w => w + 1) (fun w hw => by simp [hw]) }
  let cert0W := cert0.weaken (fun _ h => h) (fun _ _ h => h)
  let ksf0 := RBRKnowledgeCert.toKnowledgeStateFunction plainRoles
    (fun (_ : Unit) (n : Nat) => n = 42)
    (fun (_ : Unit) (_ : Transcript Protocol.done) w => w = 41) (fun _ => cert0)
  let p1 : Protocol := Protocol.message Nat fun _ => Protocol.done
  let draw1 : PrefixDraw plainRoles ProbComp p1 :=
    PrefixDraw.ofNodes plainRoles
      (QueryImpl.mk fun
        | ⟨.inl ⟨⟩, h⟩ => nomatch h
        | ⟨.inr ⟨_, n⟩, _⟩ => n.elim)
  let err1 : PrefixError plainRoles p1 :=
    PrefixError.ofNodes plainRoles (fun _ => 0)
  let cert1 : RBRKnowledgeCert plainRoles p1 Nat (fun n => n = 42)
      (fun _ => Nat) (fun _ w => w = 20) draw1 err1 :=
    { WitRoot := Nat
      goodRoot := fun n => n = 42
      extractRoot := some
      hroot := fun n hn => ⟨n, rfl, hn⟩
      tree := RBRKnowledgeTree.plainMessage (fun _ => Nat) (fun _ w => w = 21)
        (fun _ w => w * 2) (fun _ w hw => by simp [hw])
        fun _ => .done (fun w => w + 1) (fun w hw => by simp [hw]) }
  let cert1W := cert1.weaken (fun _ h => h) (fun _ _ h => h)
  let ksf1 := RBRKnowledgeCert.toKnowledgeStateFunction plainRoles
    (fun (_ : Unit) (n : Nat) => n = 42)
    (fun (_ : Unit) (_ : Transcript p1) w => w = 20) (fun _ => cert1)
  let x0 : Move plainRoles (PlainPos.message Nat) := (0 : Nat)
  let spLeaf : Cursor.Spine p1 (.pure ()) := .down (plainRoles.toFunB (.message Nat) x0) (.root _)
  let histLeaf : PartialTranscriptAt plainRoles spLeaf := ⟨⟨x0, rfl⟩, ⟨⟩⟩
  let wLeaf := cert1.tree.extractLeafAt spLeaf histLeaf 20
  let wRoot := cert1.tree.extractStepAt (.root p1) ⟨⟩ x0 wLeaf
  let wLeafW := cert1W.tree.extractLeafAt spLeaf histLeaf 20
  let wRootW := cert1W.tree.extractStepAt (.root p1) ⟨⟩ x0 wLeafW
  let wKsfLeaf := ksf1.extractLeaf () spLeaf histLeaf 20
  let wKsfRoot := ksf1.extractStep () (.root p1) ⟨⟩ x0 wKsfLeaf
  (cert0.tree.extractLeafAt (.root _) ⟨⟩ 41, cert0W.tree.extractLeafAt (.root _) ⟨⟩ 41,
    ksf0.extractLeaf () (.root _) ⟨⟩ 41, wRoot, wRootW, wKsfRoot)

end FriFoldKnowledge

end Security.RoundByRoundKnowledgeTreeTests

/-! ### 4. Axiom checks -/

run_cmd do
  for decl in [``Interactive.prefixDrawChild_ofNodes,
      ``Interactive.prefixErrorChild_ofNodes,
      ``Interactive.RBRKnowledgeTree.WitnessAt_root,
      ``Interactive.RBRKnowledgeTree.stateAt_root,
      ``Interactive.RBRKnowledgeTree.stateAt_proverMove,
      ``Interactive.RBRKnowledgeTree.stateAt_fullTranscript,
      ``Interactive.RBRKnowledgeTree.stateAt_challengeBound,
      ``Interactive.RBRKnowledgeCert.toKnowledgeStateFunction,
      ``Interactive.RBRKnowledgeCert.toRbrKnowledgeSoundness,
      ``Interactive.RBRKnowledgeCert.toRbrKnowledgeSoundnessOfNodes,
      ``Interactive.RBRKnowledgeCert.verifier_rbrKnowledgeSoundness,
      ``Interactive.RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessOfNodes,
      ``Interactive.RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundness,
      ``Interactive.RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes,
      ``Security.RoundByRoundKnowledgeTreeTests.plainFold_rbrKnowledgeSoundness,
      ``Security.RoundByRoundKnowledgeTreeTests.plainFold_rbrKnowledgeSoundness_zmod5,
      ``Security.RoundByRoundKnowledgeTreeTests.eval_friFoldChoreo,
      ``Security.RoundByRoundKnowledgeTreeTests.friFold_rbrKnowledgeSoundness,
      ``Security.RoundByRoundKnowledgeTreeTests.friFold_rbrKnowledgeSoundness_zmod5] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
