/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.ProofSystem.RingSwitching.Lift.Batching
public import ArkLib.ProofSystem.VanishingCheck.DigitRangeFusion

/-!
# Quotient lifts in the fused digit check

Figure 6 joins two branches. The digit tree supplies a paired claim and the quotient
lift supplies the row and target of (123). Equation (125) checks both on the same table.

## Challenge order and soundness

1. Fix the table and layout. The verifier in `lifted` sends the pair (α, τ₁).
   Uniform sampling of the pair gives exactly the independent draws in `challenges`.
2. The verifier computes the row and target of (123) and runs `combined`.
   The range tree produces a paired evaluation claim. The fused Sum-check checks
   that claim and the batched row against the same table.
3. The verifier accepts with a true final evaluation only if the batch holds or
   the suffix accepts with a true output on a table outside `combinedInput`.

Figure 6 (p. 59) and Figure 4, step 4 draw α, τ₀, τ₁. Here the range tree draws
τ₀ inside `combined`, after α and τ₁. The order gives the same fixed-table bound
because the draws are independent and uniform and no prover message intervenes.
The test file proves equality in distribution for any fixed computation after the
three draws. A full protocol must retain the paper's order or justify its transcript
permutation separately.

`lifted_nonAdaptiveSoundness` bounds all provers for the whole script. The prover's
first private coins select a continuation for each challenge pair. For each such
choice, a failed batch lets us apply `combined_nonAdaptiveSoundness` to its continuation.
`ring_nonAdaptiveSoundness` supplies the batch bound for a fixed ring slot and layout.
Neither result authenticates the table or extracts a witness.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], Figure 6 and §7.4.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace VanishingCheck.DigitRange.Fusion

open RingSwitching.Lift RingSwitching.Lift.Batching Interactive Interaction OracleComp
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {R F : Type} [CommRing R] [Field F] [DecidableEq F] {k s : ℕ}

/-- A true range output, binary digits on the selected support and satisfied rows give
the input to the fused Sum-check at any batching point. -/
theorem input_of_rows (rows : Cube s → Row F (Cube k)) (τ : Fin s → F)
    {v : Cube k → F} {I : Finset (Cube k)} {c : Claim F k}
    (h : ∀ i, (rows i).residual v = 0) (hb : ∀ x ∈ I, v x = -1 ∨ v x = 0)
    (hs : (c, v) ∈ Reduction.output F k) :
    (c, v) ∈ input (batch rows τ).weight I (batch rows τ).target :=
  input_of_range (row_batch rows τ h) hb hs

/-- The verifier sends the evaluation point α and the row point τ₁ together. -/
abbrev liftedProtocolSpec (F : Type) [Field F] [DecidableEq F] (s : ℕ)
    (I : Finset (Cube k)) (b : Base) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (F × (Fin s → F)) (combinedProtocolSpec F I b)

/-- Construct the row of (123) from the verifier's challenge, then check (125) on the same table. -/
def lifted (rows : F → Cube s → Row F (Cube k)) (I : Finset (Cube k)) (b : Base) :
    Choreo.OracleScript Unit (Reduction.table F k) (Claim F k) (Reduction.table F k)
      (liftedProtocolSpec F s I b) :=
  protocol
    input x
    verifier sends challenge c : F × (Fin s → F)
    run combined (batch (rows c.1) c.2).weight I (batch (rows c.1) c.2).target b

section Challenge

variable {B : OracleBundle} {Y : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

private def verdict (V : OracleVerifier p Unit Y B B) (v : B.Data)
    {P : OracleTranscript p → Type} (prover : OracleProverStrategy unifSpec p P) :
    ProbComp (Option (OracleVerifier.Output Y B)) := do
  let r ← TwoParty.Lens.run p prover (sampler oracleRoles p (Choreo.uniformDraw p))
  return V.decisionOn ((), v) r.1

private theorem verdict_eq (V : OracleVerifier p Unit Y B B) (v : B.Data)
    {P : OracleTranscript p → Type} (prover : OracleProverStrategy unifSpec p P) :
    verdict V v prover = (fun r ↦ r.2.2) <$>
      (StatefulOracle.ofStateless (challengeQueryImpl oracleRoles p)).experiment
        (V.run () v prover) := by
  rw [experiment_ofStateless, OracleVerifier.run_eq, simulateQ_bind,
    simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, simulateQ_pure, _root_.map_bind, map_pure]
  erw [Generic.ProverStrategy.simulate_id' p prover]
  rfl

private theorem soundness_iff (V : OracleVerifier p Unit Y B B) (L : Set (Unit × B.Data))
    (T : Set (OracleVerifier.Output Y B)) (ε : ℝ≥0∞) :
    V.nonAdaptiveSoundness L T ε ↔
      ∀ (P : OracleTranscript p → Type) (v : B.Data), ((), v) ∉ L →
        ∀ prover : OracleProverStrategy unifSpec p P,
          Pr{let d ← verdict V v prover}[∃ y, d = some y ∧ y ∈ T] ≤ ε := by
  unfold OracleVerifier.nonAdaptiveSoundness OracleVerifier.nonAdaptiveSoundnessUsing
  rw [OracleVerifier.nonAdaptiveSoundness_iff]
  simp only [verdict_eq, prEvent_map]
  constructor
  · intro h P v hv prover
    let : MeasurableSpace (Outcome oracleRoles p P (OracleVerifier.Output Y B)) := ⊤
    rw [prEvent_eq_evalDist_of_discrete]
    exact h P ((), v) hv prover
  · rintro h P ⟨⟨⟩, v⟩ hv prover
    have hp := h P v hv prover
    let : MeasurableSpace (Outcome oracleRoles p P (OracleVerifier.Output Y B)) := ⊤
    rw [prEvent_eq_evalDist_of_discrete] at hp
    exact hp

private theorem verdict_challenge {C : Type} [SampleableType C]
    (next : C → Choreo.OracleScript Unit B Y B p) (v : B.Data)
    {P : OracleTranscript (OracleProtocolSpec.challenge C p) → Type}
    (prover : OracleProverStrategy unifSpec (OracleProtocolSpec.challenge C p) P) :
    verdict (Choreo.oracleVerifier (fun x ↦ Choreo.challenge C fun c ↦ next c x)) v prover =
      (do
        let f ← (prover : ProbComp ((c : C) → OracleProverStrategy unifSpec p
          (fun tr ↦ P ⟨c, tr⟩)))
        let c ← $ᵗ C
        verdict (Choreo.oracleVerifier (next c)) v (f c)) := by
  unfold verdict
  rw [run_sampler_receiver (roles := oracleRoles) (h := rfl)]
  rfl

end Challenge

/-- Every witness decoded from the coefficient table by `L` satisfies the fixed matrix row.
This imposes no constraint on tables outside the image of `φ` or with no such decoding. -/
def ringInput (r : RingRow R) (L : Layout R (Cube k) r.width r.degree) (φ : R →+* F) :
    Set (Unit × (Reduction.table F k).Data) :=
  {p | ∀ w, φ ∘ w = p.2 → ∀ z, Encodes {r with z} L w → ({r with z} : RingRow R).Holds}

omit [DecidableEq F] in
/-- On a table encoding the witness, the input condition is exactly the original row. -/
theorem mem_ringInput_iff (r : RingRow R) (L : Layout R (Cube k) r.width r.degree) (φ : R →+* F)
    (hφ : Function.Injective φ) (w : Cube k → R) (h : Encodes r L w) :
    ((), φ ∘ w) ∈ ringInput r L φ ↔ r.Holds := by
  refine ⟨fun hmem ↦ hmem w rfl r.z h, fun hr v hv z hz ↦ ?_⟩
  have hvw : v = w := funext fun i ↦ hφ (congrFun hv i)
  subst v
  have he : z = r.z := by
    funext j
    exact IsPresentation.rep_injective (P := r.P) ((hz j).symm.trans (h j))
  subst z
  exact hr

variable [Fintype F] [SampleableType F]

/-- For every table outside `L`, assume the batch passes with probability at most
`m / |F|`. The verifier adds the range and fusion errors. The prover may use private
coins before the challenge and choose its remaining strategy from both components. -/
theorem lifted_nonAdaptiveSoundness (rows : F → Cube s → Row F (Cube k))
    (I : Finset (Cube k)) (b : Base) (L : Set (Unit × (Reduction.table F k).Data))
    {m : ℕ} (h : ∀ v, ((), v) ∉ L →
      Pr{let (a, τ) ← challenges F s}[(batch (rows a) τ).residual v = 0] ≤
        (m : ℝ≥0∞) / Fintype.card F) :
    (Choreo.oracleVerifier (lifted rows I b)).nonAdaptiveSoundness L (output F k)
      (((m + (Reduction.numerator k b + numerator I) : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  apply (soundness_iff _ _ _ _).mpr
  intro P v hv prover
  let next := fun c : F × (Fin s → F) ↦
    combined (batch (rows c.1) c.2).weight I (batch (rows c.1) c.2).target b
  rw [show lifted rows I b = fun x ↦ Choreo.challenge _ fun c ↦ next c x from rfl,
    verdict_challenge, Nat.cast_add, ENNReal.add_div]
  refine prEvent_bind_le_of_forall_le _ _ _ fun f ↦ ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  refine (prEvent_bind_le_prEvent_add (challenges F s) _
    (fun (a, τ) ↦ (batch (rows a) τ).residual v = 0) _
    (ε := ((Reduction.numerator k b + numerator I : ℕ) : ℝ≥0∞) / Fintype.card F) ?_).trans
      (add_le_add (h v hv) le_rfl)
  rintro ⟨a, τ⟩ hne
  let z := batch (rows a) τ
  exact (soundness_iff _ _ _ _).mp (combined_nonAdaptiveSoundness z.weight I z.target b)
    _ v (fun hm ↦ hne (sub_eq_zero.mpr hm.2.1)) (f (a, τ))

/-- With the same ring equation in slot `i` at every point, a false decoded row
costs at most `(2d − 1 + s) / |F|` in addition to the range and fusion errors. -/
theorem ring_nonAdaptiveSoundness (r : RingRow R) (L : Layout R (Cube k) r.width r.degree)
    {φ : R →+* F} (hφ : Function.Injective φ) (rows : F → Cube s → Row F (Cube k))
    (i : Cube s) (hi : ∀ a, rows a i = project r L φ a) (I : Finset (Cube k)) (b : Base) :
    (Choreo.oracleVerifier (lifted rows I b)).nonAdaptiveSoundness (ringInput r L φ)
      (output F k) (((2 * r.degree - 1 + s + (Reduction.numerator k b + numerator I) : ℕ) :
        ℝ≥0∞) / Fintype.card F) := by
  apply lifted_nonAdaptiveSoundness
  intro v hv
  simp only [ringInput, Set.mem_ofPred_eq] at hv
  push Not at hv
  obtain ⟨w, rfl, z, h, hr⟩ := hv
  exact prEvent_batch_le_of_not_holds hφ h hr rows i hi

end VanishingCheck.DigitRange.Fusion
