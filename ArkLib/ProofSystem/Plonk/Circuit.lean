/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Plonk.Completeness

/-!
# PLONK for the circuit relation

This file restates the security of the PLONK block for the circuit relation
`Plonk.relation ix.cs ix.ℓ ix.hℓ`, whose witness is an assignment `z : Fin (m - ℓ) → F` of the
private wires (D20, section 6.5). The block `Plonk.plonk` takes the wire table as its witness. Two
executable adapters connect the two witnesses:

* `Plonk.honestWireTable ix x z` interpolates the wire columns of the full assignment `(x, z)`
  (`Plonk.Assembly.honestWires`);
* `Plonk.circuitWitness ix x a` decodes the private assignment from the values of the wire table
  `a` on `H` (`Plonk.Assembly.circuitExtractor`).

The reduction `Plonk.plonkCircuit ix` runs `honestWireTable` as a prover update and then the
block. Its verifier is the verifier of the block (`Plonk.oracleVerifier_plonkCircuit`), since the
verifier projection drops prover updates.

## Proof map

* **Seams.** `Plonk.wireRelation_honestWireTable`: a satisfying assignment interpolates to a
  wire table in `wireRelation ix` (`Plonk.Assembly.inputRelation_honestWires`).
  `Plonk.circuitRelation_circuitWitness`: a wire table in `wireRelation ix` decodes to a
  satisfying assignment (`Plonk.Assembly.relation_circuitExtractor`).
* **Completeness.** `Choreo.CompleteOutside.precompose` maps the circuit relation into
  `wireRelation ix` with `honestWireTable`, and the bad events and errors of
  `Plonk.plonk_completeness` apply unchanged.
* **Soundness.** `Plonk.exists_wireRelation_iff` equates the two input languages. The soundness
  theorems of the block then apply to the same verifier.
* **Knowledge.** `Plonk.plonk_circuit_extractAlong` maps the knowledge state function of
  `Plonk.plonk_extractAlong`. `KnowledgeStateFunction.comap` decodes the extracted wire table with
  `circuitWitness`, and `KnowledgeStateFunction.weakenInput` replaces the image relation with the
  circuit relation. Both keep the local bounds (`BoundedAt.comap`,
  `BoundedAt.weakenInput`), and the extraction equation follows from
  `KnowledgeStateFunction.extractAlong_comap` and `KnowledgeStateFunction.extractAlong_weakenInput`.
  The straight-line theorems follow from
  `Plonk.nonAdaptiveKnowledgeSoundnessWithExtractor_of_extractAlong`.

## Main definitions

* `Plonk.circuitRelation ix`: the circuit relation on the input claim of the block.
* `Plonk.honestWireTable ix x z`, `Plonk.circuitWitness ix x a`: the two adapters.
* `Plonk.plonkCircuit ix`: PLONK for the circuit relation.
* `Plonk.plonkCircuitExtractor ix`: the straight-line extractor, which decodes the circuit witness
  from the wire table of round 1.

## Main statements

* `Plonk.oracleVerifier_plonkCircuit`: the verifier of `plonkCircuit ix` is that of `plonk ix`.
* `Plonk.plonk_completeness_circuit`: completeness with error `3N / |F|`.
* `Plonk.exists_wireRelation_iff`: a public input has a satisfying wire table exactly when it has
  a satisfying circuit witness.
* `Plonk.plonk_circuit_rbrSoundness`, `Plonk.plonk_circuit_nonAdaptiveSoundness`: round-by-round
  soundness with the error `plonkError ix`, and soundness with error `(7N - 3) / |F|`.
* `Plonk.plonk_circuit_extractAlong`: a locally bounded knowledge state function from the circuit
  relation whose extractor returns `circuitWitness ix x tr.1`.
* `Plonk.plonk_circuit_rbrKnowledgeSoundness`: round-by-round knowledge soundness.
* `Plonk.plonk_circuit_nonAdaptiveKnowledgeSoundnessWithExtractor`,
  `Plonk.plonk_circuit_nonAdaptiveKnowledgeSoundness`: knowledge soundness with error
  `(7N - 3) / |F|`, with the extractor `plonkCircuitExtractor ix`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Sections 6 and 7.
* Design record D20, `docs/design/interaction-rebuild/D20-plonk.md`, sections 6.1 and 6.5.
-/

@[expose] public section

namespace Plonk

open scoped ENNReal NNReal ProbabilityTheory
open CompPoly Interactive Interactive.Choreo Interaction OracleComp PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F] (ix : Index F)

/-! ### The circuit relation and the adapters -/

section Adapters

/-- **The circuit relation** is the set of pairs `((x, ()), z)` where the public input `x`
and the private assignment `z` satisfy the circuit `ix.cs`. -/
def circuitRelation :
    Set (((Fin ix.ℓ → F) × OracleBundle.empty.Data) × (Fin (ix.m - ix.ℓ) → F)) :=
  {q | Plonk.relation ix.cs ix.ℓ ix.hℓ q.1.1 q.2}

omit [DecidableEq F] in
/-- Membership in the circuit relation tests the assignment against the original circuit. -/
@[simp] theorem mem_circuitRelation_iff (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data)
    (z : Fin (ix.m - ix.ℓ) → F) :
    (q, z) ∈ circuitRelation ix ↔ Plonk.relation ix.cs ix.ℓ ix.hℓ q.1 z :=
  Iff.rfl

/-- **The honest prover's wire table**: the interpolated wire columns of the full assignment
`(x, z)` of the circuit prepared with public input `x`. -/
def honestWireTable (x : Fin ix.ℓ → F) (z : Fin (ix.m - ix.ℓ) → F) : Wires ix :=
  Plonk.Assembly.honestWires ix.domain ix.cs ix.hℓ x z

/-- **The circuit witness of a wire table**: the private assignment decoded from the values of the
wire polynomials `a` on `H`, with public input `x`. -/
def circuitWitness (x : Fin ix.ℓ → F) (a : Wires ix) : Fin (ix.m - ix.ℓ) → F :=
  Plonk.Assembly.circuitExtractor ix.domain ix.cs ix.hℓ x a

variable {ix}

/-- **The input relation as the legacy input relation.** The wire table `a` satisfies
`wireRelation ix` on `q` exactly when it satisfies `Plonk.GrandProduct.InputRelation` for the
prepared circuit `ix.prepared` and the public-input polynomial of `q.1`. -/
theorem wireRelation_iff_inputRelation (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data)
    (a : Wires ix) :
    (q, a) ∈ wireRelation ix ↔ Plonk.GrandProduct.InputRelation ix.ω ix.hω ix.prepared
      (Plonk.Assembly.publicInputPolynomial ix.domain q.1) a := by
  rw [Plonk.Assembly.inputRelation_iff_polynomialRelation, GrandProduct.wires_eq_toPoly]
  rfl

/-- **The seam of the honest prover.** If `z` satisfies the circuit relation with public input
`q.1`, the interpolated wire table `honestWireTable ix q.1 z` satisfies `wireRelation ix`
(`Plonk.Assembly.inputRelation_honestWires`). -/
theorem wireRelation_honestWireTable {q : (Fin ix.ℓ → F) × OracleBundle.empty.Data}
    {z : Fin (ix.m - ix.ℓ) → F} (h : (q, z) ∈ circuitRelation ix) :
    (q, honestWireTable ix q.1 z) ∈ wireRelation ix :=
  (wireRelation_iff_inputRelation q _).2
    (Plonk.Assembly.inputRelation_honestWires ix.ω ix.hω ix.cs ix.hℓ q.1 z h)

/-- **The seam of the extractor.** If the wire table `a` satisfies `wireRelation ix` on `q`, the
decoded assignment `circuitWitness ix q.1 a` satisfies the circuit relation
(`Plonk.Assembly.relation_circuitExtractor`). -/
theorem circuitRelation_circuitWitness {q : (Fin ix.ℓ → F) × OracleBundle.empty.Data}
    {a : Wires ix} (h : (q, a) ∈ wireRelation ix) :
    (q, circuitWitness ix q.1 a) ∈ circuitRelation ix :=
  Plonk.Assembly.relation_circuitExtractor ix.ω ix.hω ix.cs ix.hℓ q.1 a
    ((wireRelation_iff_inputRelation q a).1 h)

variable (ix)

/-- **The two input languages agree.** A public input has a wire table that satisfies
`wireRelation ix` exactly when it has a private assignment that satisfies the circuit
(`circuitRelation_circuitWitness`, `wireRelation_honestWireTable`). -/
theorem exists_wireRelation_iff (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data) :
    (∃ a, (q, a) ∈ wireRelation ix) ↔ ∃ z, (q, z) ∈ circuitRelation ix :=
  ⟨fun ⟨_, h⟩ => ⟨_, circuitRelation_circuitWitness h⟩,
    fun ⟨_, h⟩ => ⟨_, wireRelation_honestWireTable h⟩⟩

end Adapters

/-! ### The circuit reduction -/

section Reduction

/-- **PLONK for the circuit relation.** The prover's witness is the private assignment `z`. A
prover update interpolates the wire table `honestWireTable ix x z`, and the block `plonk ix` runs
on it. -/
def plonkCircuit :
    OracleScript (Fin ix.ℓ → F) OracleBundle.empty Unit OracleBundle.empty
      (plonkProtocolSpec ix) (Fin (ix.m - ix.ℓ) → F) Unit :=
  fun x => .proverUpdate (fun z _ => pure (honestWireTable ix x z)) (plonk ix x)

/-- **The circuit extractor.** On a full transcript `tr` with public input `x`, it decodes the
circuit witness `circuitWitness ix x tr.1` from the wire table of round 1. It ignores the
prover's output and draws no coins. -/
def plonkCircuitExtractor :
    Extractor.OracleStraightLine (plonkProtocolSpec ix) ((Fin ix.ℓ → F) × OracleBundle.empty.Data)
      (Fin (ix.m - ix.ℓ) → F) Unit :=
  fun stmt tr _ => OptionT.mk (pure (some (circuitWitness ix stmt.1 tr.1)))

/-- **The verifier of the circuit reduction is the verifier of PLONK.** The verifier projection
drops the prover update. -/
theorem oracleVerifier_plonkCircuit :
    oracleVerifier (plonkCircuit ix) = oracleVerifier (plonk ix) :=
  rfl

end Reduction

/-! ### Security -/

section Security

variable [Fintype F] [SampleableType F]

/-- **Completeness of PLONK for the circuit relation**, with error `3N / |F|`, when `F` is finite
and the challenges are uniform (D20, section 6.5). For every public input `x` and satisfying
private assignment `z`, the honest run is accepted with probability at least `1 - 3N / |F|`.

The proof maps the circuit relation into `wireRelation ix` with `honestWireTable`
(`Choreo.CompleteOutside.precompose`, `wireRelation_honestWireTable`). The bad events and the
errors are those of `plonk_completeness`. -/
theorem plonk_completeness_circuit :
    (oracleReduction (plonkCircuit ix)).completeness
      (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      (circuitRelation ix) Set.univ
      ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  OracleReduction.completeness_mono
    ((((plonk_completeOutside ix).precompose (fun stmt z => honestWireTable ix stmt.1 z))
      fun _ _ h => wireRelation_honestWireTable h).completeness
        fun stmt _ _ => plonkBadEvents_bounded ix stmt)
    (iSup_le (sum_plonkCompletenessError_le ix))

omit [Fintype F] [SampleableType F] in
/-- The input language of the circuit relation is the input language of `wireRelation ix`
(`exists_wireRelation_iff`). -/
private theorem circuitLanguage_eq :
    (circuitRelation ix).language = (wireRelation ix).language :=
  Set.ext fun q => by
    rw [Set.mem_language_iff, Set.mem_language_iff, exists_wireRelation_iff]

/-- **Round-by-round soundness of PLONK for the circuit relation**, with the error
`plonkError ix`, when `F` is finite and the challenges are uniform. From a public input with no
satisfying private assignment, the verifier accepts only after a bad challenge. The theorem is
`plonk_rbrSoundness` for the same verifier and the same input language. -/
theorem plonk_circuit_rbrSoundness :
    (oracleVerifier (plonkCircuit ix)).rbrSoundness (circuitRelation ix).language Set.univ
      (plonkError ix) := by
  rw [oracleVerifier_plonkCircuit, circuitLanguage_eq]
  exact plonk_rbrSoundness ix

/-- **Soundness of PLONK for the circuit relation**, with error `(7N - 3) / |F|`, when `F` is
finite and the challenges are uniform. On a public input with no satisfying private assignment,
every prover makes the verifier accept with probability at most `(7N - 3) / |F|`. The theorem is
`plonk_nonAdaptiveSoundness` for the same verifier and the same input language. -/
theorem plonk_circuit_nonAdaptiveSoundness :
    (oracleVerifier (plonkCircuit ix)).nonAdaptiveSoundness
      (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      (circuitRelation ix).language Set.univ
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  rw [oracleVerifier_plonkCircuit, circuitLanguage_eq]
  exact plonk_nonAdaptiveSoundness ix

/-- **The certified extractor of PLONK for the circuit relation.** Let `F` be finite and the
challenges uniform. The verifier of `plonkCircuit ix` has a knowledge state function `K` from the
circuit relation that is locally bounded with the error `plonkError ix`. Along every full
transcript `tr`, `K.extractAlong stmt tr ()` decodes the circuit witness
`circuitWitness ix stmt.1 tr.1` from the wire table of round 1.

The proof maps the knowledge state function of `plonk_extractAlong`. `comap` decodes its
extracted wire table with `circuitWitness`, and `weakenInput` replaces the image of
`wireRelation ix` under the decoding with the circuit relation (`circuitRelation_circuitWitness`).
Both keep the states, the step maps and the local bounds. -/
theorem plonk_circuit_extractAlong :
    ∃ K : (oracleVerifier (plonkCircuit ix)).KnowledgeStateFunction
        (WitOut := Unit) (circuitRelation ix) Set.univ,
      K.LocallyBounded ⟨uniformDraw (plonkProtocolSpec ix)⟩ (plonkError ix) ∧
      ∀ stmt tr, K.extractAlong stmt tr () = some (circuitWitness ix stmt.1 tr.1) := by
  obtain ⟨K, hK, hext⟩ := plonk_extractAlong ix
  have hin : ∀ stmt z, (∃ a, (id stmt, a) ∈ wireRelation ix ∧ circuitWitness ix stmt.1 a = z) →
      (stmt, z) ∈ circuitRelation ix := by
    rintro stmt _ ⟨a, ha, rfl⟩
    exact circuitRelation_circuitWitness ha
  refine ⟨(K.comap id (fun stmt a => circuitWitness ix stmt.1 a) (fun _ _ w => w)
    (validOutput' := fun stmt tr _ => (oracleVerifier (plonkCircuit ix)).validAcceptance stmt tr
      Set.univ) (fun _ _ _ h => h)).weakenInput hin,
    fun stmt => (hK stmt).comap.weakenInput, fun stmt tr => ?_⟩
  erw [KnowledgeStateFunction.extractAlong_weakenInput]
  refine (KnowledgeStateFunction.extractAlong_comap K _ stmt tr _).trans ?_
  exact congrArg (Option.map _) (hext stmt tr)

/-- **Round-by-round knowledge soundness of PLONK for the circuit relation**, with the error
`plonkError ix`, when `F` is finite and the challenges are uniform. The theorem forgets the
extractor equation of `plonk_circuit_extractAlong`. -/
theorem plonk_circuit_rbrKnowledgeSoundness :
    (oracleVerifier (plonkCircuit ix)).rbrKnowledgeSoundness (circuitRelation ix)
      Set.univ.unitRelation (plonkError ix) := by
  obtain ⟨K, hK, -⟩ := plonk_circuit_extractAlong ix
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff _ _ _ _ _).mpr ⟨K, hK⟩

/-- **Knowledge soundness of PLONK for the circuit relation, with its extractor**, with error
`(7N - 3) / |F|`, when `F` is finite and the challenges are uniform (D20, section 6.5). For every
prover and every public input, the probability that the verifier accepts but
`plonkCircuitExtractor ix` does not return a satisfying private assignment is at most
`(7N - 3) / |F|`. The proof applies `nonAdaptiveKnowledgeSoundnessWithExtractor_of_extractAlong` to
the knowledge state function of `plonk_circuit_extractAlong`. -/
theorem plonk_circuit_nonAdaptiveKnowledgeSoundnessWithExtractor :
    (oracleVerifier (plonkCircuit ix)).nonAdaptiveKnowledgeSoundnessWithExtractor
      (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      (circuitRelation ix) plonkOutputRelation
      (Extractor.OutputDecoder.unit (ProverOut := fun _ => Unit))
      (plonkCircuitExtractor ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨K, hK, hext⟩ := plonk_circuit_extractAlong ix
  exact nonAdaptiveKnowledgeSoundnessWithExtractor_of_extractAlong ix K hK
    (fun stmt tr => circuitWitness ix stmt.1 tr.1) hext

/-- **Knowledge soundness of PLONK for the circuit relation**, with error `(7N - 3) / |F|`, when
`F` is finite and the challenges are uniform (D20, section 6.5). It forgets the extractor of
`plonk_circuit_nonAdaptiveKnowledgeSoundnessWithExtractor`. -/
theorem plonk_circuit_nonAdaptiveKnowledgeSoundness :
    (oracleVerifier (plonkCircuit ix)).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨uniformDraw (plonkProtocolSpec ix)⟩)
      (circuitRelation ix) plonkOutputRelation
      (Extractor.OutputDecoder.unit (ProverOut := fun _ => Unit))
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) :=
  (OracleVerifier.nonAdaptiveKnowledgeSoundness_iff _ _ _ _ _ _).mpr
    ⟨_, (OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff _ _ _ _ _ _ _).mp
      (plonk_circuit_nonAdaptiveKnowledgeSoundnessWithExtractor ix)⟩

end Security

end Plonk
