/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Pablo Martín Vinuelas
-/
module

public import ArkLib.Commitments.Functional.Hachi.ZeroCheck.Batch
public import ArkLib.Commitments.Functional.Hachi.Legacy.RingSwitch.Reduction

/-!
  # Batching bridge — Hachi Eqs. (22)–(23)

  The relations and both directions of the bridge live in the native `ZeroCheck/Batch.lean`. This
  legacy file keeps the bridge's `CWSSPackage` over them.

  A zero-round reduction between two readings of the lift's claims:

  * `relLift` — `w̃` opens `t`, the per-row `α`-evaluated constraints hold, `w̃` is short
    (`RingSwitch/Reduction.lean`, the committed-scalar shell at `liftCheckAt`);
  * `relBatched` — `w̃` opens `t`, the batched polynomials `H₀^{w̃}` and `H_α^{w̃}` are identically
    zero (Eqs. (22)–(23), `ZeroCheck/Constraints.lean`).

  The statement and witness are unchanged (`ReduceClaim` at `mapStmt := id`); only the reading of
  the claims changes, which separates the batching algebra from the transcript-tree zero test.
  Shortness is **not** a conjunct of `relBatched`: the range identity `H₀^{w̃} ≡ 0`
  already forces every committed coefficient into `[−(b−1), b−1]`, so `liftShort` is *derived*, not
  assumed — the range machinery is load-bearing.

  The reduction's content is the pull-back `mem_relLift_of_relBatched` from `relBatched` to
  `relLift`: the per-row equation is recovered from `H_α ≡ 0` via `hAlpha_eq_zero_iff`
  and `hAlphaEvals_rowPoint`, and shortness from `H₀ ≡ 0` via `hZero_eq_zero_imp_liftShort`. Its
  hypotheses are the arity bounds `n ≤ 2 ^ m₁` and `(μ + n·δ)·deg φ ≤ 2 ^ m₀`, positivity
  `0 < deg φ`, the range-base fit `b − 1 ≤ bound`, and the digit-base admissibility
  `DigitBaseOk q bound bDig`.

  The **honest direction** `mem_relBatched_of_relLift` is proved here too, so the bridge is settled
  both ways: a lift-valid short witness satisfies the two identities. Its halves are
  `hZero_eq_zero_of_liftShort` (shortness puts every table entry among `P_b`'s roots — the converse
  of the range-side soundness) and `hAlpha_eq_zero_of_rows` (the `n` row equations are the *whole*
  Boolean table, which is zero-padded beyond row `n`). It needs neither arity hypothesis and no
  property of `α`, but it needs the range-base fit in the *other* orientation
  (`bound ≤ b − 1`) together with `DigitBaseOk q (b − 1) b`: at the paper's `bound = b − 1`
  both orientations hold and the two relations coincide.
  The link's perfect completeness, which uses this direction **alone** (through
  `ReduceClaim.reduction_completeness_of_imp`, so neither arity hypothesis of the pull-back is
  needed), is `batchReduction_perfectCompleteness` (`ZeroCheck/Completeness.lean`).

  Weak binding enters the certificate as an *event on the transcript tree*, rather than as a
  `⊕ E` relation summand; its hardness target is the
  short-collision set `LiftCom.Collision`. This bridge has no challenge round, so it carries no
  escape at all and composes with escape-aware neighbours through `CWSSPackage.toEscape`.

  ## References

  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly CPoly ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp OracleSpec ProtocolSpec CoordinateWise

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ} {E : Type} {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable (m₀ m₁ : ℕ) (bound bDig : ℕ)
variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}

/-- **The batching bridge verifier's purity as data** (`Verifier.PureForm`): the statement map is
`id`, so the verdict is the input statement itself and `verify_eq` is `rfl`.

The package carries this instead of a `Verifier.IsPure` instance, because the composed chain must
*run* this verdict at the seam and reading it off the `IsPure` existential would cost
`Classical.choice`. -/
def batchVerifierPureForm
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig)) :
    (ReduceClaim.verifier oSpec
      (id : LiftStatement Φ K.TCom F n μ → LiftStatement Φ K.TCom F n μ)).PureForm where
  verify := fun stmt _ => stmt
  verify_eq := fun _ _ => rfl

/-- **The batching bridge as a (plain) `CWSSPackage`**: zero-round `ReduceClaim` at
`mapStmt := id`,
reducing `relLift` to `relBatched` with no soundness error. Its completed un-batching pull-back
is `mem_relLift_of_relBatched`. The bridge has no challenge round, so it carries no escape event
and lifts to the escape-aware package lattice through `CWSSPackage.toEscape`. -/
def batchPackage (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ) (hb : 1 < b) (hn : n ≤ 2 ^ m₁) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀)
    (hbound : b - 1 ≤ bound) (hdig : DigitBaseOk q bound bDig) :
    CWSSPackage init impl
      (LiftStatement Φ K.TCom F n μ) (LiftedWitness Φ μ n)
      (LiftStatement Φ K.TCom F n μ) (LiftedWitness Φ μ n)
      (!p[] : ProtocolSpec 0) where
  verifier := ReduceClaim.verifier oSpec id
  struct := BlockCWSSStructure.ofIsEmpty
  relIn := relLift Φ bound bDig K φF
  relOut := relBatched Φ m₀ m₁ bound bDig K φF b
  isPure := batchVerifierPureForm Φ bound bDig K
  extractor := ReduceClaim.treeExtractor (fun _ w => w) BlockCWSSStructure.ofIsEmpty
  isCWSS := ReduceClaim.verifier_coordinateWiseSpecialSoundWith
    (relIn := relLift Φ bound bDig K φF)
    (relOut := relBatched Φ m₀ m₁ bound bDig K φF b)
    (mapWitInv := fun _ w => w) (D := BlockCWSSStructure.ofIsEmpty)
    (fun stmtIn witOut h =>
      mem_relLift_of_relBatched Φ m₀ m₁ bound bDig K φF b hb hn hd hμn hbound hdig
        stmtIn witOut h)

end ArkLib.Lattices.Ajtai.InnerOuter
