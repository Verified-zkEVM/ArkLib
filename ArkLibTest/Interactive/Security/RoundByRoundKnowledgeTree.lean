/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Basic
import ArkLib.Interactive.Security.RoundByRound.Extraction
import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
import Mathlib.Algebra.Field.ZMod

/-!
# Acceptance tests for `RBRKnowledgeTree` and `RBRKnowledgeCert`

1. A plain one-round fold: the verifier draws `r`, the prover sends `q = p₀ + r • p₁`, and the
   extractor recovers `p₁ = r⁻¹ • (q - p₀)` with error `1 / |F|`. The proof goes through
   `RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessUsing` and `Choreo.verifier`.
2. An oracle FRI-style fold: the verifier draws `α`, the prover sends the folded oracle
   `g = f₀ + α • f₁`, and the verifier checks `g` at one random point `z`. The extractor finds `p₀`
   by finite search and sets `p₁ = α⁻¹ • (q - p₀)`. The proof goes through
   `RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing` and `Choreo.oracleVerifier`.
3. A one-move oracle protocol whose payload selects the child witness type (`ℕ` or `Bool`) and
   the extraction maps, with an `#eval` that extracts along both payloads.
4. Over `ZMod 5`, an `#eval` runs the FRI fold verifier on an honest and a tampered transcript and
   runs backward extraction through `RBRKnowledgeCert.toKnowledgeStateFunction` and
   `KnowledgeStateFunction.extractAlong`.
5. The theorems of `KnowledgeTree.lean` and of this file use only the standard axioms.
-/

open scoped ENNReal
open PFunctor FreeM Interactive Interactive.Choreo Interaction Interaction.TwoParty.Lens OracleComp
  OracleSpec

namespace Security.RoundByRoundKnowledgeTreeTests

/-- An event that at most one value satisfies has probability at most `1 / |F|` under a uniform
draw. -/
private theorem prEvent_le_inv_card {F : Type} [Fintype F] [SampleableType F] (p : F → Prop)
    (hp : ∀ a b, p a → p b → a = b) :
    Pr{let x ← $ᵗ F}[p x] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  by_cases hex : ∃ a, p a
  · obtain ⟨a, ha⟩ := hex
    exact le_of_le_of_eq (prEvent_mono _ _ (· = a) fun b hb => hp b a hb ha)
      (SampleableType.prEvent_uniformSample_eq_singleton a)
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun a ha => hex ⟨a, ha⟩) zero_le

/-- Evaluate a coefficient vector `c : Fin (d + 1) → F` at `x : F`. -/
def evalCoeffs {F : Type} [Semiring F] {d : ℕ} (c : Fin (d + 1) → F) (x : F) : F :=
  ∑ j : Fin (d + 1), c j * x ^ (j : ℕ)

private theorem evalCoeffs_smul_sub {F : Type} [Field F] {d : ℕ} (r : F)
    (q p₀ : Fin (d + 1) → F) (x : F) :
    evalCoeffs (r⁻¹ • (q - p₀)) x = r⁻¹ * (evalCoeffs q x - evalCoeffs p₀ x) := by
  simp [evalCoeffs, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_assoc]

/-- If `q = p₀ + r • p₁` holds pointwise with `r ≠ 0`, then `r⁻¹ • (q - p₀)` evaluates to `p₁`. -/
private theorem evalCoeffs_extract {F : Type} [Field F] {d : ℕ} {r : F} (hr : r ≠ 0)
    {q p₀ : Fin (d + 1) → F} {x v : F} (hq : evalCoeffs q x = evalCoeffs p₀ x + r * v) :
    evalCoeffs (r⁻¹ • (q - p₀)) x = v := by
  rw [evalCoeffs_smul_sub, hq, add_sub_cancel_left, inv_mul_cancel_left₀ hr]

/-! ### Plain one-round fold -/

section PlainFold

variable (F : Type) [Field F] [DecidableEq F] {n d : ℕ} (dom : Fin n → F)

/-- The plain fold protocol: a challenge `r : F`, then a prover message
`q : Fin (d + 1) → F`. -/
abbrev plainFoldProtocolSpec (d : ℕ) : ProtocolSpec :=
  ProtocolSpec.challenge F (ProtocolSpec.message (Fin (d + 1) → F) fun _ => ProtocolSpec.done)

/-- The plain fold on the statement `(p₀, v₁)`: the prover holds `p₁` and sends `p₀ + r • p₁`,
and the verifier checks `q(dom i) = p₀(dom i) + r * v₁ i` for every `i` and outputs `r`. -/
def plainFoldChoreo (stmt : (Fin (d + 1) → F) × (Fin n → F)) :
    PlainChoreo (Fin (d + 1) → F) Unit F (plainFoldProtocolSpec F d) :=
  .challenge F fun r =>
  .plainSendDet (Fin (d + 1) → F) (fun p₁ => ⟨stmt.1 + r • p₁, ()⟩) fun q =>
  .check "fold_eval"
    (decide (∀ i, evalCoeffs q (dom i) = evalCoeffs stmt.1 (dom i) + r * stmt.2 i))
    (.plainDone r)

/-- The input relation: `p₁` takes the values `v₁` on `dom`. -/
def plainFoldRelIn (stmt : (Fin (d + 1) → F) × (Fin n → F)) (p₁ : Fin (d + 1) → F) : Prop :=
  ∀ i, evalCoeffs p₁ (dom i) = stmt.2 i

/-- The output relation: the output witness is the polynomial the prover sent. -/
def plainFoldRelOut (_stmt : (Fin (d + 1) → F) × (Fin n → F))
    (tr : Transcript (plainFoldProtocolSpec F d)) (_r : F) (q : Fin (d + 1) → F) : Prop :=
  q = tr.2.1

/-- The uniform draw at the single challenge node of `plainFoldProtocolSpec`. -/
def plainFoldDraw [SampleableType F] (d : ℕ) :
    QueryImpl (challengeSpec plainRoles (plainFoldProtocolSpec F d)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => (SampleableType.selectElem : ProbComp F)
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim⟩

/-- The plain fold is round-by-round knowledge sound with error `1 / |F|`. A bad challenge must be
`r = 0`, since for `r ≠ 0` the extracted `r⁻¹ • (q - p₀)` takes the values `v₁`. -/
theorem plainFold_rbrKnowledgeSoundnessUsing [Fintype F] [SampleableType F] :
    (Choreo.verifier (plainFoldChoreo F dom (d := d))).rbrKnowledgeSoundnessUsing
      (σ := Unit) QueryImpl.empty (plainFoldRelIn F dom) (plainFoldRelOut F)
      (plainFoldDraw F d) (fun _ => (Fintype.card F : ℝ≥0∞)⁻¹) := by
  refine RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ _ ?_
  rintro ⟨p₀, v₁⟩
  refine .ofTree <| .plainChallenge (fun _ => Fin (d + 1) → F)
    (fun r q => ∀ i, evalCoeffs q (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i)
    (fun r q => r⁻¹ • (q - p₀)) ?_ fun r => .plainMessageKeep fun q => .done id fun w hacc => ?_
  · refine prEvent_le_inv_card _ fun a b ha hb => ?_
    suffices h : ∀ c, (∃ w, ¬ plainFoldRelIn F dom (p₀, v₁) (c⁻¹ • (w - p₀)) ∧
        ∀ i, evalCoeffs w (dom i) = evalCoeffs p₀ (dom i) + c * v₁ i) → c = 0 by
      rw [h a ha, h b hb]
    rintro c ⟨w, hnot, hw⟩
    by_contra hc
    exact hnot fun i => evalCoeffs_extract hc (hw i)
  · obtain ⟨hchecks, rfl⟩ := (Choreo.verifier_validAcceptance_iff _ _ _ _ _).mp hacc
    exact of_decide_eq_true (hchecks _ (List.mem_cons_self ..))

end PlainFold

/-! ### Oracle FRI-style fold -/

section FriFold

variable (F : Type) [Field F] [DecidableEq F]

/-- The input oracles `(f₀, f₁)`, each queried pointwise. -/
abbrev friInSlot : OracleSlot := ⟨(F → F) × (F → F), OracleInterface.instProd⟩

/-- The folded oracle `g`, queried pointwise. -/
abbrev friOutSlot : OracleSlot := ⟨F → F, OracleInterface.instFunction⟩

/-- The handle to the input oracles. -/
abbrev friInHandle : OracleHandle (.base (friInSlot F).bundle) (friInSlot F) :=
  OracleMap.id _

/-- The FRI fold protocol: a challenge `α`, an oracle message `g : F → F`, then a query point
`z`. -/
abbrev friFoldProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge F (OracleProtocolSpec.oracle (F → F) OracleInterface.instFunction
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done))

/-- The FRI fold: the honest prover sends `g = f₀ + α • f₁`, and the verifier queries `f₀`, `f₁`
and `g` at `z`, checks `g z = f₀ z + α * f₁ z`, outputs `(α, z)` and forwards `g`. -/
def friFoldChoreo (_ : Unit) :
    Choreo .oracle (.base (friInSlot F).bundle) (friOutSlot F).bundle Unit Unit (F × F)
      (friFoldProtocolSpec F) :=
  .challenge F fun α =>
  .sendOracle (F → F) OracleInterface.instFunction
    (fun () f => pure (fun x => f.1 x + α * f.2 x, ())) fun hG =>
  .challenge F fun z =>
  .finish hG do
    let f₀z : F ← VerifierComp.query (friInHandle F) (Sum.inl z)
    let f₁z : F ← VerifierComp.query (friInHandle F) (Sum.inr z)
    let gz : F ← VerifierComp.query hG z
    VerifierComp.check "fold_consistent" (decide (gz = f₀z + α * f₁z))
    pure (α, z)

private theorem eval_friFoldChoreo (f₀ f₁ g : F → F) (α z : F) :
    (friFoldChoreo F ()).eval (f₀, f₁) ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ =
      ([⟨"fold_consistent", decide (g z = f₀ z + α * f₁ z)⟩], (α, z), g) :=
  rfl

/-- All coefficient vectors `Fin (d + 1) → F` with entries in `enumF`, built with `List.pi`. -/
def allPolyVecs {F : Type} (enumF : List F) (d : ℕ) : List (Fin (d + 1) → F) :=
  ((List.finRange (d + 1)).pi fun _ => enumF).map fun g i => g i (List.mem_finRange i)

private theorem mem_allPolyVecs {F : Type} {enumF : List F} (hEnum : ∀ x, x ∈ enumF) {d : ℕ}
    (v : Fin (d + 1) → F) : v ∈ allPolyVecs enumF d :=
  List.mem_map.mpr ⟨fun i _ => v i, (List.mem_pi _ _).mpr fun i _ => hEnum (v i), rfl⟩

/-- A coefficient vector of degree at most `d` that agrees with `f` on every point of `enumF`,
found by search through `allPolyVecs enumF d`. -/
def findPolyVec {F : Type} [Semiring F] [DecidableEq F] (enumF : List F) (d : ℕ) (f : F → F) :
    Option (Fin (d + 1) → F) :=
  (allPolyVecs enumF d).find? fun p => enumF.all fun x => f x == evalCoeffs p x

/-- The input relation: `f₀` and `f₁` are the evaluations of `p₀` and `p₁`. -/
def friRelIn (d : ℕ) (stmt : Unit × ((F → F) × (F → F)))
    (wit : (Fin (d + 1) → F) × (Fin (d + 1) → F)) : Prop :=
  (∀ x, stmt.2.1 x = evalCoeffs wit.1 x) ∧ ∀ x, stmt.2.2 x = evalCoeffs wit.2 x

/-- The output relation: the forwarded oracle is the evaluation of `q`. -/
def friRelOut (d : ℕ) (_stmt : Unit × ((F → F) × (F → F)))
    (_tr : OracleTranscript (friFoldProtocolSpec F))
    (out : OracleVerifier.Output (F × F) (friOutSlot F).bundle) (q : Fin (d + 1) → F) : Prop :=
  ∀ x, out.2 x = evalCoeffs q x

/-- Uniform draws at both challenge nodes of `friFoldProtocolSpec`. -/
def friFoldDraw [SampleableType F] :
    QueryImpl (challengeSpec oracleRoles (friFoldProtocolSpec F)) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => (SampleableType.selectElem : ProbComp F)
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, _⟩ => (SampleableType.selectElem : ProbComp F)
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim⟩

/-- The error at each challenge node: `1 / |F|` at the fold challenge `α`, and `(|F| - 1) / |F|`
at the query point `z`. -/
noncomputable def friFoldErr [Fintype F] : ChallengeNode oracleRoles (friFoldProtocolSpec F) → ℝ≥0∞
  | ⟨.inl ⟨⟩, _⟩ => (Fintype.card F : ℝ≥0∞)⁻¹
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, _⟩ => ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) / Fintype.card F
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- The extractor at the fold challenge: find `p₀` by search and set `p₁ = α⁻¹ • (q - p₀)`.

If the search finds nothing, the extractor returns the zero pair, which need not explain
`(f₀, f₁)`. When `enumF` lists every element of `F`, the search is complete: it finds `p₀` exactly
when `f₀` is the evaluation of a polynomial of degree at most `d`. A failed search then means
that no input witness exists. With an incomplete `enumF`, for example `[]`, the search can fail even
though a witness exists. `friFoldCert` assumes a complete `enumF`. -/
def friFoldExtract (enumF : List F) (d : ℕ) (f₀ : F → F) (α : F) (q : Fin (d + 1) → F) :
    (Fin (d + 1) → F) × (Fin (d + 1) → F) :=
  match findPolyVec enumF d f₀ with
  | some p₀ => (p₀, α⁻¹ • (q - p₀))
  | none => (0, 0)

variable {F}

/-- At most one fold challenge `α` is bad: a folded polynomial `q` exists, but the extracted pair
does not explain `(f₀, f₁)`. If `p₀` exists, only `α = 0` is bad. If not, two bad challenges
`α₁ ≠ α₂` would give `p₁ = (α₁ - α₂)⁻¹ • (q₁ - q₂)` and `p₀ = q₁ - α₁ • p₁`. -/
private theorem friFold_bad_unique {enumF : List F} (hEnum : ∀ x, x ∈ enumF) (d : ℕ)
    (f₀ f₁ : F → F) (α₁ α₂ : F)
    (h₁ : ∃ q, ¬ friRelIn F d ((), (f₀, f₁)) (friFoldExtract F enumF d f₀ α₁ q) ∧
      ∀ x, f₀ x + α₁ * f₁ x = evalCoeffs q x)
    (h₂ : ∃ q, ¬ friRelIn F d ((), (f₀, f₁)) (friFoldExtract F enumF d f₀ α₂ q) ∧
      ∀ x, f₀ x + α₂ * f₁ x = evalCoeffs q x) :
    α₁ = α₂ := by
  obtain ⟨q₁, hnot₁, hq₁⟩ := h₁
  obtain ⟨q₂, hnot₂, hq₂⟩ := h₂
  cases hfind : findPolyVec enumF d f₀ with
  | some p₀ =>
      have hp₀ : ∀ x, f₀ x = evalCoeffs p₀ x := by
        unfold findPolyVec at hfind
        have hall := List.find?_some hfind
        simp only [List.all_eq_true, beq_iff_eq] at hall
        exact fun x => hall x (hEnum x)
      have hzero : ∀ α q, ¬ friRelIn F d ((), (f₀, f₁)) (friFoldExtract F enumF d f₀ α q) →
          (∀ x, f₀ x + α * f₁ x = evalCoeffs q x) → α = 0 := by
        intro α q hnot hq
        by_contra hα
        simp only [friFoldExtract, hfind] at hnot
        exact hnot ⟨hp₀, fun x => (evalCoeffs_extract hα (by rw [← hq x, hp₀ x])).symm⟩
      rw [hzero _ _ hnot₁ hq₁, hzero _ _ hnot₂ hq₂]
  | none =>
      by_contra hne
      have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
      let p₁ : Fin (d + 1) → F := (α₁ - α₂)⁻¹ • (q₁ - q₂)
      have hp₁ : ∀ x, evalCoeffs p₁ x = f₁ x := fun x =>
        evalCoeffs_extract hsub (by rw [← hq₁ x, ← hq₂ x]; ring)
      unfold findPolyVec at hfind
      have hmem := List.find?_eq_none.mp hfind (q₁ - α₁ • p₁) (mem_allPolyVecs hEnum _)
      refine absurd (List.all_eq_true.mpr fun x _ => beq_iff_eq.mpr ?_) hmem
      simp only [evalCoeffs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change f₀ x = evalCoeffs q₁ x - α₁ * evalCoeffs p₁ x
      rw [hp₁, ← hq₁ x]
      ring

/-- The certificate for the FRI fold at the statement `stmt`, for any error `ε` above `1 / |F|` at
`α` and above `(|F| - 1) / |F|` at `z`. The error is a parameter so that `#eval` can run the
extractor with a computable error. -/
def friFoldCert [Fintype F] [SampleableType F] (d : ℕ) (enumF : List F)
    (hEnum : ∀ x, x ∈ enumF) (ε : ChallengeNode oracleRoles (friFoldProtocolSpec F) → ℝ≥0∞)
    (hεα : (Fintype.card F : ℝ≥0∞)⁻¹ ≤ ε ⟨.inl ⟨⟩, rfl⟩)
    (hεz : ∀ α g, ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      errChild oracleRoles (errChild oracleRoles ε α) g ⟨.inl ⟨⟩, rfl⟩)
    (stmt : Unit × ((F → F) × (F → F))) :
    RBRKnowledgeCert oracleRoles (friFoldProtocolSpec F) ((Fin (d + 1) → F) × (Fin (d + 1) → F))
      (friRelIn F d stmt) (fun _ => Fin (d + 1) → F)
      (fun tr q => (Choreo.oracleVerifier (friFoldChoreo F)).validAcceptance stmt tr
        {out | friRelOut F d stmt tr out q})
      (friFoldDraw F) ε :=
  let ⟨⟨⟩, f₀, f₁⟩ := stmt
  .ofTree <| .oracleChallenge (fun _ => Fin (d + 1) → F)
    (fun α q => ∀ x, f₀ x + α * f₁ x = evalCoeffs q x) (friFoldExtract F enumF d f₀)
    ((prEvent_le_inv_card _ (friFold_bad_unique hEnum d f₀ f₁)).trans hεα)
    fun α => .oracleKeep fun g => .oracleChallenge (fun _ => Fin (d + 1) → F)
      (fun z q => g z = f₀ z + α * f₁ z ∧ ∀ x, g x = evalCoeffs q x) (fun _ q => q)
      (by
        refine le_trans ?_ (hεz α g)
        by_cases hall : ∀ z, g z = f₀ z + α * f₁ z
        · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, hnot, _, hq⟩ =>
            hnot fun x => (hall x).symm.trans (hq x)) zero_le
        · obtain ⟨z₀, hz₀⟩ := not_forall.mp hall
          refine le_of_le_of_eq (prEvent_mono _ _ (· ≠ z₀) fun z ⟨_, _, hgz, _⟩ hz => ?_) ?_
          · exact hz₀ (hz ▸ hgz)
          · change Pr{let x ← $ᵗ F}[x ≠ z₀] = _
            rw [SampleableType.prEvent_uniformSample, Finset.filter_ne' Finset.univ z₀,
                Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ])
      fun z => .done id fun q hacc => by
        obtain ⟨hchecks, hrel⟩ :=
          (Choreo.oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hacc
        rw [eval_friFoldChoreo] at hchecks hrel
        exact ⟨of_decide_eq_true (hchecks _ (List.mem_cons_self ..)), hrel⟩

/-- The FRI fold is round-by-round knowledge sound with error `friFoldErr`. -/
theorem friFold_rbrKnowledgeSoundnessUsing [Fintype F] [SampleableType F] (d : ℕ) (enumF : List F)
    (hEnum : ∀ x, x ∈ enumF) :
    (Choreo.oracleVerifier (friFoldChoreo F)).rbrKnowledgeSoundnessUsing
      (friRelIn F d) (friRelOut F d) (friFoldDraw F) (friFoldErr F) :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _
    (friFoldCert d enumF hEnum (friFoldErr F) le_rfl fun _ _ => le_rfl)

end FriFold

/-! ### Payload-dependent witness types at an oracle move -/

section PayloadWitness

/-- A one-move oracle protocol: the prover sends an oracle `b : Unit → Bool`. -/
abbrev payloadProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (Unit → Bool) OracleInterface.instFunction OracleProtocolSpec.done

/-- The witness type after the oracle move, chosen by its payload: `ℕ` for `false` and `Bool` for
`true`. -/
abbrev PayloadWit : Bool → Type
  | false => ℕ
  | true => Bool

/-- The map back to the root witness in `ℕ`, chosen by the payload. -/
def payloadExtract : (c : Bool) → PayloadWit c → ℕ
  | false, n => n + 1
  | true, t => if t then 10 else 20

/-- The leaf map from an output witness in `ℕ`, chosen by the payload. -/
def payloadLeaf : (c : Bool) → ℕ → PayloadWit c
  | false, n => n
  | true, n => n == 0

/-- The draw of `payloadProtocolSpec`, which has no challenge node. -/
def payloadDraw : QueryImpl (challengeSpec oracleRoles payloadProtocolSpec) ProbComp :=
  ⟨fun
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, n⟩, _⟩ => n.elim⟩

/-- A tree whose oracle move selects the child witness type and maps by the payload `b ()`. -/
def payloadTree : RBRKnowledgeTree oracleRoles payloadProtocolSpec ℕ (fun _ => True) (fun _ => ℕ)
    (fun _ _ => True) payloadDraw (fun _ => 0) :=
  .oracle (fun b => PayloadWit (b ())) (fun _ _ => True) (fun b => payloadExtract (b ()))
    (fun _ _ _ => trivial) fun b => .done (payloadLeaf (b ())) fun _ _ => trivial

-- At the same oracle cursor, the payload `false` extracts `7 + 1` through `ℕ`, and the payload
-- `true` extracts `10` through `Bool`.
/-- info: (some 8, some 10) -/
#guard_msgs in
#eval
  let ksf := RBRKnowledgeCert.toKnowledgeStateFunction (fun (_ : Unit) (_ : ℕ) => True)
    (fun _ _ (_ : ℕ) => True) fun _ => .ofTree payloadTree
  (ksf.extractAlong () ⟨fun _ => false, ⟨⟩⟩ 7, ksf.extractAlong () ⟨fun _ => true, ⟨⟩⟩ 0)

end PayloadWitness

/-! ### Execution over `ZMod 5` -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- With `f₀ = 1 + 2x`, `f₁ = 3 + x` and `α = 2`, the verifier accepts the honest fold, rejects a
-- fold tampered at the query point `z = 4`, and extraction from `q = (2, 4)` recovers
-- `p₀ = (1, 2)` and `p₁ = (3, 1)`.
/-- info: true -/
#guard_msgs in
#eval
  let V := Choreo.oracleVerifier (friFoldChoreo (ZMod 5))
  let f₀ : ZMod 5 → ZMod 5 := fun x => 1 + 2 * x
  let f₁ : ZMod 5 → ZMod 5 := fun x => 3 + x
  let α : ZMod 5 := 2
  let z : ZMod 5 := 4
  let g : ZMod 5 → ZMod 5 := fun x => f₀ x + α * f₁ x
  let gBad : ZMod 5 → ZMod 5 := fun x => if x = 4 then 0 else g x
  let accepts := match V.decisionOn ((), (f₀, f₁)) ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ with
    | some ((α', z'), g') => α' == α && z' == z && g' z == g z
    | none => false
  let rejects := (V.decisionOn ((), (f₀, f₁)) ⟨α, ⟨gBad, ⟨z, ⟨⟩⟩⟩⟩).isNone
  let cert := friFoldCert 1 [0, 1, 2, 3, 4] (by decide) (fun _ => 1)
    (ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr Fintype.card_pos))
    (fun _ _ => (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Nat.sub_le _ _) :
      _ ≤ (1 : ℝ≥0∞)))
  let ksf := RBRKnowledgeCert.toKnowledgeStateFunction (friRelIn (ZMod 5) 1)
    (fun stmt tr q => V.validAcceptance stmt tr {out | friRelOut (ZMod 5) 1 stmt tr out q}) cert
  let extracts := match ksf.extractAlong ((), (f₀, f₁)) ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ ![2, 4] with
    | some (p₀, p₁) => p₀ 0 == 1 && p₀ 1 == 2 && p₁ 0 == 3 && p₁ 1 == 1
    | none => false
  accepts && rejects && extracts

end Security.RoundByRoundKnowledgeTreeTests

/-! ### Axiom checks -/

run_cmd do
  for decl in [``Interactive.RBRKnowledgeTree.stateAt_proverMove,
      ``Interactive.RBRKnowledgeTree.stateAt_fullTranscript,
      ``Interactive.RBRKnowledgeTree.stateAt_challengeBound,
      ``Interactive.RBRKnowledgeCert.toKnowledgeStateFunction,
      ``Interactive.RBRKnowledgeCert.toRbrKnowledgeSoundnessUsing,
      ``Interactive.RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessUsing,
      ``Interactive.RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing,
      ``Security.RoundByRoundKnowledgeTreeTests.plainFold_rbrKnowledgeSoundnessUsing,
      ``Security.RoundByRoundKnowledgeTreeTests.friFold_rbrKnowledgeSoundnessUsing] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
