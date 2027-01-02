/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.ProofSystem.ToyProblem.SoundnessBounds

/-!
# Relations of the toy problem (ABF26 §6)

This module holds the statements, relations and per-round probability bounds of the ABF26 §6 toy
problem. They do not depend on any protocol layer. The two oracle reductions that use them,
Construction 6.2 (`Spec.combineAndSpotCheck`) and Construction 6.9
(`SimplifiedIOR.combinationRound`), are written with the `protocol` notation in
`ToyProblem/Protocol.lean`.

The input is an explicit statement `(v, μ₁, μ₂)` and two oracle words `f₁, f₂ : ι → A`. The honest
witness is a pair of messages `M₁, M₂ : Fin k → F` with `fᵢ = encode Mᵢ` and `⟨Mᵢ, v⟩ = μᵢ`.

## Codeword alphabet `A`

The layer is generic over the codeword alphabet `A`, an `F`-module: words are `ι → A`. The
scalar case is `A = F`, and `A = Fin s → F` is the interleaved alphabet of `Impl/IRS.lean`. The
relative Hamming metric counts one symbol of `A` per coordinate, which is the column metric of an
interleaved code. The challenge `γ`, the constraint vector `v` and the constraint values stay in
`F`. Words combine by the module action `f₁ + γ • f₂`.

## Main definitions

* `Spec.Statement`, `Spec.OracleStatement`, `Spec.Witness`, `Spec.OutputStatement`,
  `Spec.OutputWitness`: the input and output types of Construction 6.2.
* `Spec.Accepts`: the decision of Construction 6.2.
* `Spec.inputRelationFor`, `Spec.outputRelationFor`: the exact two-word relation (Definition 6.1)
  and the relaxed two-word relation `R̃²_{C,δ}` (Definition 6.3), with the verifier's encoder fixed.
* `Spec.GammaState`: the state after the combination challenge in the round-by-round argument.
* `Spec.chooseRelaxedWitness`, `Spec.choiceTransition`: the proof-side extractor that chooses a
  relaxed witness when one exists.
* `SimplifiedIOR.OutputStatement`, `SimplifiedIOR.OutputOracleStatement`,
  `SimplifiedIOR.OutputWitness`, `SimplifiedIOR.outputRelationFor`: the output types of
  Construction 6.9 and the relaxed one-word relation `R̃¹_{C,δ}`.

## Main statements

* `Spec.gamma_round_game_bound`, `Spec.choiceTransition_failure_sample_le`: the combination
  challenge makes the choice extractor fail with probability at most `certifiedGammaError C δ`,
  and at most `winningSetDensity encode δ`.
* `Spec.spotcheck_round_game_bound`: if the state after `γ` is false, `t` uniform spot checks
  pass with probability at most `(1 - δ)^t`.

## References

* [Arnon, G., Boneh, D., Fenzi, G., *Open Problems in List Decoding and
  Correlated Agreement*][ABF26] (§6).
-/

@[expose] public section

namespace ToyProblem

namespace Spec

open Code InterleavedCode ProximityGap
open scoped NNReal ENNReal ProbabilityTheory
open Probability

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A]
variable (k t : ℕ)

/-- Input (explicit) statement of the toy protocol: the linear-constraint
vector `v ∈ F^k` and the two constraint values `(μ₁, μ₂) ∈ F²`. -/
@[reducible]
def Statement : Type := (Fin k → F) × F × F

/-- Oracle statements of the toy protocol: the two purported codewords
`f₁, f₂ : ι → A`. The verifier only queries them at the spot-check
positions. -/
@[reducible]
def OracleStatement (ι A : Type) : Fin 2 → Type := fun _ ↦ ι → A

/-- Honest witness: the underlying messages `M₁, M₂ : Fin k → F` whose
encodings are the oracle codewords `f₁, f₂`. -/
@[reducible]
def Witness : Type := Fin 2 → Fin k → F

/-- Output statement: the IOR is a yes/no test — accept (return `()`) or
short-circuit to `none` via `OptionT`. -/
@[reducible]
def OutputStatement : Type := Unit

/-- Output witness: empty. -/
@[reducible]
def OutputWitness : Type := Unit


/-- The decision predicate, factored out so completeness proofs and
the verifier object share the same statement.

Given the explicit input `(v, μ₁, μ₂)`, the oracle codewords
`(f 0, f 1)`, the challenge `γ`, the prover's claim `g`, the spot-check
positions `xs`, and an encoding function `encode`, the verifier accepts
iff:

  * `⟨g, v⟩ = μ₁ + γ · μ₂` (linear constraint), and
  * `∀ j, encode(g)(xs j) = f 0 (xs j) + γ · f 1 (xs j)` (per-spot-check).
-/
def Accepts (encode : (Fin k → F) → (ι → A))
    (stmt : Statement (F := F) k) (f : ∀ i, OracleStatement ι A i)
    (γ : F) (g : Fin k → F) (xs : Fin t → ι) : Prop :=
  (∑ j, g j * stmt.1 j = stmt.2.1 + γ * stmt.2.2) ∧
  ∀ j : Fin t, encode g (xs j) = f 0 (xs j) + γ • f 1 (xs j)

/-- The IOR-shaped **fixed-encoding** input relation.

`((v, μ₁, μ₂), (f₀, f₁)) ∈ inputRelationFor encode` with witness `M`
iff the oracle codewords are the `encode`-images of the witness messages
(`fᵢ = encode (M i)`) and the witness satisfies the linear constraint
(`⟨M i, v⟩ = μᵢ`). The encoding is the verifier's **fixed** `encode` (a plain
function, matching `oracleVerifier`), and the witness `M` is tied to the
statement — this is what the honest prover sends `g = M₀ + γ·M₁` against and
what `accepts_of_mem_inputRelationFor` consumes.

The fixed encoder is load-bearing: with an existentially quantified encoder
(`∃ encode', fᵢ = encode' (Mᵢ)`) honest completeness is false — the honest
prover's `encode g` need not match `encode' (Mᵢ)` when `encode' ≠ encode` — and
the attack lower bound breaks the same way. See `ToyProblem.RelationFor` for
the shared fixed-encoder relation family. -/
def inputRelationFor (encode : (Fin k → F) → (ι → A)) :
    Set ((Statement (F := F) k × (∀ i, OracleStatement ι A i)) ×
      Witness (F := F) k) :=
  {input |
    (∀ i : Fin 2, input.1.2 i = encode (input.2 i)) ∧
    (∀ i : Fin 2, ∑ j, input.2 i j * input.1.1.1 j = ![input.1.1.2.1, input.1.1.2.2] i)}

/-- The IOR-shaped **fixed-encoding** *relaxed* output relation.
The knowledge-soundness statements of Construction 6.2 are with respect to this: the verifier's
"accept" guarantee is that the input `(f₀, f₁)` is `δ`-close (on a common
agreement column set) to a valid instance `encode (M i)` for some constraint-
satisfying messages `M`. Uses the verifier's fixed plain `encode` (cf.
`ToyProblem.RelaxedRelationFor`), and checks the witness component supplied by
the ArkLib knowledge extractor; this is a witness-bearing relation, not merely
language membership. -/
def outputRelationFor (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0) :
    Set ((Statement (F := F) k × (∀ i, OracleStatement ι A i)) ×
      Witness (F := F) k) :=
  {input |
    (∀ i : Fin 2, ∑ j, input.2 i j * input.1.1.1 j =
      ![input.1.1.2.1, input.1.1.2.2] i) ∧
    ∃ S : Finset ι, (1 - (δ : ℝ)) * Fintype.card ι ≤ S.card ∧
      ∀ i : Fin 2, ∀ j ∈ S, input.1.2 i j = encode (input.2 i) j}

omit [Fintype ι] in
/-- The language-level exact relation `RelationFor` is precisely the
existential closure of the witness-bearing C6.2 input relation.  This bridge
keeps paper-facing statements and OracleReduction security statements on one
public contract. -/
theorem relationFor_iff_exists_inputRelationFor
    (encode : (Fin k → F) →ₗ[F] (ι → A))
    (stmt : Statement (F := F) k)
    (oStmt : ∀ i, OracleStatement ι A i) :
    RelationFor encode stmt.1 ![stmt.2.1, stmt.2.2] oStmt ↔
      ∃ M, ((stmt, oStmt), M) ∈
        inputRelationFor k (encode : (Fin k → F) → (ι → A)) := by
  rfl

/-- The language-level relaxed relation `RelaxedRelationFor` is precisely the
existential closure of the witness-bearing C6.2 output relation.  Both sides
use one common agreement set for the two interleaved words. -/
theorem relaxedRelationFor_iff_exists_outputRelationFor
    (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    (stmt : Statement (F := F) k)
    (oStmt : ∀ i, OracleStatement ι A i) :
    RelaxedRelationFor encode δ stmt.1 ![stmt.2.1, stmt.2.2] oStmt ↔
      ∃ M, ((stmt, oStmt), M) ∈
        outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ := by
  constructor
  · rintro ⟨Wstar, ⟨M, hW, hlin⟩, S, hcard, hagree⟩
    refine ⟨M, hlin, S, hcard, ?_⟩
    intro i j hj
    change oStmt i j = encode (M i) j
    rw [hagree i j hj, hW i]
  · rintro ⟨M, hlin, S, hcard, hagree⟩
    refine ⟨fun i ↦ encode (M i), ⟨M, ?_, hlin⟩, S, hcard, hagree⟩
    intro i
    rfl

section Protocol
variable [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]

/-- The decision predicate is decidable: it is a finite conjunction
of equalities in `F` (decidable via `DecidableEq F`) and a `Fin t`
universally-quantified equality (decidable via the `Fintype` `Decidable`
instance). The instance is stated explicitly so that the executable verifier of
Construction 6.2 (`Spec.oracleVerifier` in `ToyProblem/Protocol.lean`) stays computable. -/
instance Accepts.instDecidable
    (encode : (Fin k → F) → (ι → A))
    (stmt : Statement (F := F) k) (f : ∀ i, OracleStatement ι A i)
    (γ : F) (g : Fin k → F) (xs : Fin t → ι) :
    Decidable (Accepts (k := k) (t := t) encode stmt f γ g xs) := by
  unfold Accepts; infer_instance

omit [DecidableEq ι] [Fintype F] [DecidableEq F] in
/-- The post-`γ` knowledge state of the round-by-round argument: `m`
satisfies the folded linear constraint at `γ`, and `f₁ + γ·f₂` agrees with
`encode m` on a `≥ (1-δ)`-fraction column set. Shaped to match the event of
`ToyProblem.gamma_transition_prob_le` exactly.

Public (not `private`) because the round-by-round argument
(`ToyProblem/RoundByRound.lean`) reuses it as its γ-round prefix event. -/
def GammaState (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (v : Fin k → F) (μ₁ μ₂ : F) (f₁ f₂ : ι → A) (γ : F) (m : Fin k → F) : Prop :=
  (∑ j, m j * v j = μ₁ + γ * μ₂) ∧
  ∃ S : Finset ι, (1 - (δ : ℝ)) * Fintype.card ι ≤ S.card ∧
    ∀ j ∈ S, f₁ j + γ • f₂ j = encode m j

omit [DecidableEq ι] [Fintype F] [DecidableEq F] in
open Classical in
/-- Round-0 extraction for Construction 6.2: if *any* witness completes `stmtIn` in the
relaxed output relation, return one by choice; otherwise a dummy.

Public (not `private`) because the alphabet-generic knowledge-soundness theorems reuse
it. The executable path for Construction 6.9 does not: it is instantiated in
`Impl/IRS.lean` with `simplifiedStraightlineExtractor` and
`simplifiedRbrExtractor`.

**Generic extractor status.** This is a *nonconstructive existence* selector: it is
`noncomputable`, returning a witness via `Classical.choice`. It serves as the abstract
knowledge-extractor *interface* the alphabet-generic knowledge-soundness
proofs are stated against — the only property they consume is `chooseRelaxedWitness_mem`. It is
**not** a deterministic erasure decoder.
`ToyProblem/ErasureDecoder.lean` supplies the reusable erasure-decoding kernel;
`Impl/IRS.lean` applies it to the module alphabet `Fin s → F`, computes the
maximal agreement set, and proves the exact extractor-specific game theorems. -/
noncomputable def chooseRelaxedWitness (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    Witness (F := F) k :=
  if h : ∃ M, (stmtIn, M) ∈ outputRelationFor k encode δ then h.choose
  else fun _ _ ↦ 0

omit [DecidableEq ι] [DecidableEq F] [AddCommGroup A] [Module F A] [Fintype A] [DecidableEq A] in
/-- If a relaxed-relation witness exists at all, `chooseRelaxedWitness` returns one.
(Shared by the round-by-round bound for `γ` and the knowledge-soundness bound.) -/
lemma chooseRelaxedWitness_mem {encode : (Fin k → F) → (ι → A)} {δ : ℝ≥0}
    {stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)}
    (hw : ∃ M, (stmtIn, M) ∈ outputRelationFor k encode δ) :
    (stmtIn, chooseRelaxedWitness k encode δ stmtIn) ∈ outputRelationFor k encode δ := by
  unfold chooseRelaxedWitness; rw [dite_eq_left hw]; exact hw.choose_spec

/-- **Decoder-parametrized extractor wrapper** (conditional). Given a
per-oracle decoder `dec : (ι → A) → (Fin k → F)`, decode each oracle codeword
`stmtIn.2 i` independently. This is a *thin wrapper*: it delegates all work to `dec`
and proves nothing about `dec`'s correctness on its own.

`#print axioms erasureExtractor` is axiom-free — but only because it is trivial (it
does nothing without a decoder). It is not, by itself, the computable extractor, and the
alphabet-generic proofs still use `chooseRelaxedWitness` (`Classical.choice`). The scalar-RS path
in `ToyProblem/ErasureDecoder.lean` does not use this fixed-input wrapper: after `γ` and `g` are
known, it computes the actual agreement set and invokes its concrete erasure decoder on
both rows. This avoids the raw-error-decoding problem entirely and retains the full
`δ < δ_min` range.

**Cost.** The wrapper makes one call to `dec` per oracle. This protocol has no measured
extraction bound: no theorem here states the running time of `dec` or of the wrapper. -/
def erasureExtractor (dec : (ι → A) → (Fin k → F))
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    Witness (F := F) k :=
  fun i ↦ dec (stmtIn.2 i)

omit [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] in
omit [AddCommGroup A] [Module F A] in
/-- **Conditional membership for the wrapper.** If some valid witness `M` exists *and* the
decoder already recovers it (`erasureExtractor dec stmtIn = M`), then the decoded witness
lies in the relaxed output relation. Note this hypothesis is strictly stronger than
`chooseRelaxedWitness_mem`'s (which needs only existence): here the decoder's correctness is
*assumed*, not established — this lemma does not by itself produce a valid witness, it
merely propagates one the decoder is assumed to already find. Proven constructively (no
`choose_spec`). -/
lemma erasureExtractor_mem {encode : (Fin k → F) → (ι → A)} {δ : ℝ≥0}
    {dec : (ι → A) → (Fin k → F)}
    {stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)}
    (hrec : ∃ M, (stmtIn, M) ∈ outputRelationFor k encode δ ∧
      erasureExtractor k dec stmtIn = M) :
    (stmtIn, erasureExtractor k dec stmtIn) ∈ outputRelationFor k encode δ := by
  obtain ⟨M, hM, hEq⟩ := hrec
  rw [hEq]; exact hM

omit [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] in
omit [AddCommGroup A] [Module F A] in
/-- **Conditional reduction via an assumed left-inverse decoder.** If `dec` left-inverts
`encode` on the oracle codewords of *every* valid witness (`dec (stmtIn.2 i) = M i`), the
wrapper satisfies the output relation. The left-inverse hypothesis `hli` is the crux and
is **assumed, not proven here**: for a Reed–Solomon / interpolation code an interpolating
decoder reproduces `M i` only when it interpolates through `k` genuinely *uncorrupted*
coordinates, and `outputRelationFor` guarantees only that *some* size-`≥ (1−δ)|ι|`
agreement set exists — not which coordinates it contains. The scalar-RS transition
extractor in `ToyProblem/ErasureDecoder.lean` obtains those coordinates from the post-`γ`
equality with the supplied `g`; this generic fixed-input lemma deliberately does not model
that extra transition data. Cf.
`Data/CodingTheory/Erasure.lean` (uniqueness below `minDist` erasures,
`eq_of_consistent_with_erased`). The paper's generic polynomial-time implementation claim remains
outside ArkLib's current cost model. -/
lemma erasureExtractor_mem_of_leftInverse {encode : (Fin k → F) → (ι → A)} {δ : ℝ≥0}
    {dec : (ι → A) → (Fin k → F)}
    {stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)}
    (hex : ∃ M, (stmtIn, M) ∈ outputRelationFor k encode δ)
    (hli : ∀ M, (stmtIn, M) ∈ outputRelationFor k encode δ →
      ∀ i, dec (stmtIn.2 i) = M i) :
    (stmtIn, erasureExtractor k dec stmtIn) ∈ outputRelationFor k encode δ := by
  obtain ⟨M, hM⟩ := hex
  exact erasureExtractor_mem (k := k) ⟨M, hM, funext (hli M hM)⟩

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- Per-transcript combination-round bound for the generic classical
toy-protocol extractor.  The error is the certified affine-line
MCA-plus-two-row-list upper bound. -/
lemma gamma_round_game_bound [SampleableType F] [Finite A]
    (C : ModuleCode ι F A) (δ : ℝ≥0)
    (encode : (Fin k → F) →ₗ[F] (ι → A))
    (hinj : Function.Injective encode)
    (hC : Set.range encode = (C : Set (ι → A)))
    (hδ_lt : δ < (minRelHammingDistCode (C : Set (ι → A)) : ℝ≥0))
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    Pr{let γ ← $ᵗ F}[∃ w : Fin k → F,
        (stmtIn, chooseRelaxedWitness k (encode : (Fin k → F) → (ι → A)) δ stmtIn) ∉
            outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ ∧
          GammaState k (encode : (Fin k → F) → (ι → A)) δ
            stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
            (stmtIn.2 0) (stmtIn.2 1) γ w
      ] ≤ (certifiedGammaError C δ : ENNReal) := by
  classical
  let _ := Fintype.ofFinite A
  by_cases hw : ∃ M,
      (stmtIn, M) ∈ outputRelationFor k
        (encode : (Fin k → F) → (ι → A)) δ
  · refine le_trans (le_of_eq ?_) zero_le
    have hnot : ∀ γ : F, ¬ (∃ w : Fin k → F,
        (stmtIn, chooseRelaxedWitness k (encode : (Fin k → F) → (ι → A)) δ stmtIn) ∉
            outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ ∧
          GammaState k (encode : (Fin k → F) → (ι → A)) δ
            stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
            (stmtIn.2 0) (stmtIn.2 1) γ w) :=
      fun _ h ↦ h.choose_spec.1 (chooseRelaxedWitness_mem k hw)
    exact prEvent_eq_zero_of_forall_not _ _ hnot
  · refine le_trans (prEvent_mono _ _
      (fun γ ↦ ∃ m : Fin k → F,
        (∑ j, m j * stmtIn.1.1 j = stmtIn.1.2.1 + γ * stmtIn.1.2.2) ∧
        ∃ S : Finset ι, (1 - (δ : ℝ)) * Fintype.card ι ≤ S.card ∧
          ∀ j ∈ S, stmtIn.2 0 j + γ • stmtIn.2 1 j = encode m j) ?_) ?_
    · rintro γ ⟨m, -, hm⟩
      exact ⟨m, hm⟩
    · have hNoWit : ¬ ∃ M : Fin 2 → (Fin k → F),
          (∀ i : Fin 2, ∑ j, M i j * stmtIn.1.1 j =
            ![stmtIn.1.2.1, stmtIn.1.2.2] i) ∧
          ∃ S : Finset ι, (1 - (δ : ℝ)) * Fintype.card ι ≤ S.card ∧
            ∀ i : Fin 2, ∀ j ∈ S,
              ![stmtIn.2 0, stmtIn.2 1] i j = encode (M i) j := by
        rintro ⟨M, h1, S, h2, h3⟩
        refine hw ⟨M, h1, S, h2, fun i j hj ↦ ?_⟩
        fin_cases i
        · simpa using h3 0 j hj
        · simpa using h3 1 j hj
      refine le_trans (gamma_transition_prob_le C δ encode hinj hC hδ_lt
        stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
        (stmtIn.2 0) (stmtIn.2 1) hNoWit) (le_of_eq ?_)
      rw [coe_certifiedGammaError]

omit [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] in
/-- Per-transcript spot-check-round bound for the toy protocol: if the
post-combination knowledge state is false, uniform spot checks accept with
probability at most `(1 - δ)^t`. -/
lemma spotcheck_round_game_bound
    (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i))
    (γ : F) (g : Fin k → F) [SampleableType ι] :
    Pr{let xs ← $ᵗ (Fin t → ι)}[∃ _w : PUnit,
        ¬ GammaState k encode δ stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
            (stmtIn.2 0) (stmtIn.2 1) γ g ∧
          Accepts (k := k) (t := t) encode stmtIn.1 stmtIn.2 γ g xs
      ] ≤ (((1 - δ) ^ t : ℝ≥0) : ENNReal) := by
  classical
  let _ : DecidableEq F := Classical.decEq F
  by_cases hbad : GammaState k encode δ stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
      (stmtIn.2 0) (stmtIn.2 1) γ g
  · refine (prEvent_eq_zero_of_forall_not _ _ ?_).trans_le zero_le
    rintro xs ⟨-, hne, -⟩
    exact hne hbad
  by_cases hlin : ∑ j, g j * stmtIn.1.1 j = stmtIn.1.2.1 + γ * stmtIn.1.2.2
  swap
  · refine (prEvent_eq_zero_of_forall_not _ _ ?_).trans_le zero_le
    rintro xs ⟨-, -, hacc⟩
    exact hlin hacc.1
  let S₀ : Finset ι :=
    Finset.univ.filter (fun j ↦ stmtIn.2 0 j + γ • stmtIn.2 1 j = encode g j)
  have hAcard : (S₀.card : ℝ) < (1 - (δ : ℝ)) * Fintype.card ι :=
    not_le.mp fun hge ↦ hbad ⟨hlin, S₀, hge,
      fun j hj ↦ (Finset.mem_filter.mp hj).2⟩
  have hι : (0 : ℝ) < Fintype.card ι := by
    by_contra hzero
    have hcard : (Fintype.card ι : ℝ) = 0 :=
      le_antisymm (not_lt.mp hzero) (Nat.cast_nonneg _)
    rw [hcard, mul_zero] at hAcard
    exact (not_lt_of_ge (Nat.cast_nonneg S₀.card)) hAcard
  have hδ1 : δ ≤ 1 := by
    by_contra hgt
    have h1δ : (1 : ℝ) - (δ : ℝ) < 0 :=
      sub_neg.mpr (by exact_mod_cast not_le.mp hgt)
    linarith [mul_neg_of_neg_of_pos h1δ hι,
      (Nat.cast_nonneg S₀.card : (0 : ℝ) ≤ S₀.card)]
  have hbase : ((S₀.card : ℝ≥0) / (Fintype.card ι : ℝ≥0)) ≤ 1 - δ := by
    rw [div_le_iff₀ (by exact_mod_cast hι :
      (0 : ℝ≥0) < Fintype.card ι), ← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub hδ1]
    linarith
  refine le_trans (prEvent_mono _ _ (fun xs ↦ ∀ j, xs j ∈ S₀) ?_) ?_
  · rintro xs ⟨-, -, hacc⟩ j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hacc.2 j).symm⟩
  · refine le_trans (prob_uniform_pi_mem_finset_le S₀ t) ?_
    rw [ENNReal.coe_pow]
    refine pow_le_pow_left ?_ t
    rw [show ((S₀.card : ENNReal)) = ((S₀.card : ℝ≥0) : ENNReal) from
        (ENNReal.coe_natCast _).symm,
      show ((Fintype.card ι : ENNReal)) =
        ((Fintype.card ι : ℝ≥0) : ENNReal) from (ENNReal.coe_natCast _).symm,
      ← ENNReal.coe_div (by exact_mod_cast ne_of_gt hι)]
    exact ENNReal.coe_le_coe.mpr hbase

omit [DecidableEq ι] in
/-- Proof-side transition which ignores the transcript and chooses a relaxed
input witness when one exists.  This is noncomputable and is not an executable
extractor claim. -/
noncomputable def choiceTransition {k : ℕ}
    (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0) :
    (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k :=
  fun stmtIn _ _ ↦ chooseRelaxedWitness k encode δ stmtIn

omit [DecidableEq ι] [DecidableEq F] [Fintype A] [DecidableEq A] in
/-- The choice transition's bad combination-round event is bounded by the
actual Definition-6.11 winning-set soundness. -/
theorem choiceTransition_failure_sample_le {k : ℕ}
    [SampleableType F]
    (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i)) :
    Pr{let γ ← $ᵗ F}[∃ g : Fin k → F,
        (stmtIn, choiceTransition
          (encode : (Fin k → F) → (ι → A)) δ stmtIn γ g) ∉
            outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ ∧
          GammaState k (encode : (Fin k → F) → (ι → A)) δ
            stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
            (stmtIn.2 0) (stmtIn.2 1) γ g
      ] ≤ (winningSetDensity encode δ : ENNReal) := by
  classical
  by_cases hw : ∃ M,
      (stmtIn, M) ∈ outputRelationFor k
        (encode : (Fin k → F) → (ι → A)) δ
  · refine (prEvent_eq_zero_of_forall_not _ _ ?_).trans_le zero_le
    intro γ hbad
    obtain ⟨g, hnot, _⟩ := hbad
    exact hnot (chooseRelaxedWitness_mem k hw)
  · have hviol : ¬ RelaxedRelationFor (ℓ := 2) encode δ
        stmtIn.1.1 ![stmtIn.1.2.1, stmtIn.1.2.2]
        ![stmtIn.2 0, stmtIn.2 1] := by
      rintro ⟨Wstar, ⟨M, hWeq, hlin⟩, S, hScard, hagree⟩
      apply hw
      refine ⟨M, hlin, S, hScard, fun i j hj ↦ ?_⟩
      fin_cases i
      · simpa [hWeq 0] using hagree 0 j hj
      · simpa [hWeq 1] using hagree 1 j hj
    let x : ViolatingInstance encode δ :=
      ⟨stmtIn.1.1, stmtIn.1.2.1, stmtIn.1.2.2,
        stmtIn.2 0, stmtIn.2 1, hviol⟩
    have hbad : (fun γ : F ↦ ∃ g : Fin k → F,
        (stmtIn, choiceTransition
          (encode : (Fin k → F) → (ι → A)) δ stmtIn γ g) ∉
            outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ ∧
          GammaState k (encode : (Fin k → F) → (ι → A)) δ
            stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
            (stmtIn.2 0) (stmtIn.2 1) γ g) =
        GammaEvent encode δ stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
          (stmtIn.2 0) (stmtIn.2 1) := by
      funext γ
      apply propext
      constructor
      · rintro ⟨g, _, hstate⟩
        exact ⟨g, hstate⟩
      · rintro ⟨g, hstate⟩
        exact ⟨g, fun hmem ↦ hw ⟨_, hmem⟩, hstate⟩
    have hWin : winningSetFor encode δ stmtIn.1.1
        stmtIn.1.2.1 stmtIn.1.2.2 (stmtIn.2 0) (stmtIn.2 1) =
        {γ : F | GammaEvent encode δ stmtIn.1.1
          stmtIn.1.2.1 stmtIn.1.2.2 (stmtIn.2 0) (stmtIn.2 1) γ} := by
      ext γ
      constructor
      · rintro ⟨Wstar, ⟨M, hWeq, hlin⟩, S, hScard, hagree⟩
        refine ⟨M 0, by simpa using hlin 0, S, hScard, fun j hj ↦ ?_⟩
        have h := hagree 0 j hj
        rw [hWeq 0] at h
        simpa using h
      · rintro ⟨m, hlin, S, hScard, hagree⟩
        exact ⟨fun _ ↦ encode m,
          ⟨fun _ ↦ m, fun _ ↦ rfl, fun _ ↦ by simpa using hlin⟩,
          S, hScard, fun i j hj ↦ by simpa using hagree j hj⟩
    refine le_trans (prEvent_mono ($ᵗ F) _
      (GammaEvent encode δ stmtIn.1.1 stmtIn.1.2.1 stmtIn.1.2.2
        (stmtIn.2 0) (stmtIn.2 1))
      (fun γ h ↦ Eq.mp (congrFun hbad γ) h)) ?_
    calc
      Pr{let γ ← $ᵗ F}[GammaEvent encode δ stmtIn.1.1
          stmtIn.1.2.1 stmtIn.1.2.2 (stmtIn.2 0) (stmtIn.2 1) γ] =
          (winningSetRatio x : ENNReal) := by
        rw [SampleableType.prEvent_uniformSample, winningSetRatio, hWin,
          Set.ncard_eq_toFinset_card',
        Set.toFinset_ofPred,
        ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        ENNReal.coe_natCast, ENNReal.coe_natCast]
      _ ≤ (winningSetDensity encode δ : ENNReal) := by
        exact_mod_cast winningSetRatio_le_winningSetDensity x

end Protocol

end Spec

namespace SimplifiedIOR

open Code InterleavedCode ProximityGap
open scoped NNReal ENNReal
open ToyProblem.Spec (Statement OracleStatement Witness)

/-! ### Output types and the output relation

These need only `[Fintype ι]` (for `RelaxedRelationFor`'s `Fintype.card ι`
call) and `[Field F]`. The protocol objects of Construction 6.9 live in
`ToyProblem/Protocol.lean`. -/

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A]
variable (k : ℕ)

/-- Output statement for C6.9: the new `(v, μ_new)` pair. The
constraint count drops from 2 to 1 (a single combined linear
constraint). -/
@[reducible]
def OutputStatement : Type := (Fin k → F) × F

/-- Output oracle statement: the single combined codeword
`f_new := f₁ + γ • f₂ : ι → A`. -/
@[reducible]
def OutputOracleStatement (ι A : Type) : Fin 1 → Type := fun _ ↦ ι → A

/-- Output witness for C6.9: the combined message `M_new := M₁ + γ·M₂`. -/
@[reducible]
def OutputWitness : Type := Fin k → F

/-- The 1-arity relaxed relation `R̃¹_{C,δ}` — the output relation of
the simplified IOR.

Bundles the post-step instance `((v, μ_new), f_new)` together with the
post-step witness `M_new` and asserts that `(v, μ_new, f_new)` is
`δ`-close to `encode M_new` and that `M_new` satisfies the combined
linear constraint.

Its type is `Set ((OutputStatement × (∀ i, OutputOracleStatement ι A i)) × OutputWitness)`,
the shape of the output relation in the knowledge-soundness theorems of Construction 6.9
(`ToyProblem/KnowledgeSoundness.lean`). -/
def outputRelationFor (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0) :
    Set ((OutputStatement (F := F) k × (∀ i, OutputOracleStatement ι A i)) ×
      OutputWitness (F := F) k) :=
  {input |
    (∑ j, input.2 j * input.1.1.1 j = input.1.1.2) ∧
    ∃ S : Finset ι, (1 - (δ : ℝ)) * Fintype.card ι ≤ S.card ∧
      ∀ j ∈ S, input.1.2 0 j = encode input.2 j}

/-- The language-level one-word relaxed relation is precisely the existential
closure of the witness-bearing C6.9 output relation. -/
theorem relaxedRelationFor_iff_exists_outputRelationFor
    (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    (stmt : OutputStatement (F := F) k)
    (oStmt : ∀ i, OutputOracleStatement ι A i) :
    RelaxedRelationFor (ℓ := 1) encode δ stmt.1 (fun _ ↦ stmt.2) oStmt ↔
      ∃ M, ((stmt, oStmt), M) ∈
        outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ := by
  constructor
  · rintro ⟨Wstar, ⟨M, hW, hlin⟩, S, hcard, hagree⟩
    refine ⟨M 0, ?_, S, hcard, ?_⟩
    · simpa using hlin 0
    · intro j hj
      change oStmt 0 j = encode (M 0) j
      rw [hagree 0 j hj, hW 0]
  · rintro ⟨M, hlin, S, hcard, hagree⟩
    refine ⟨fun _ ↦ encode M, ⟨fun _ ↦ M, ?_, ?_⟩, S, hcard, ?_⟩
    · intro i
      fin_cases i
      rfl
    · intro i
      fin_cases i
      simpa using hlin
    · intro i j hj
      fin_cases i
      exact hagree j hj

end SimplifiedIOR

end ToyProblem
