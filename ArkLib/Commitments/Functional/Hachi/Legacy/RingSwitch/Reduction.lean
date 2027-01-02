/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.Commitments.Functional.Hachi.RingSwitch.LiftRelations
public import ArkLib.Commitments.Functional.Hachi.Legacy.RingSwitch.Rlin
public import ArkLib.Commitments.Functional.Hachi.RingSwitch.RhoDigits
public import ArkLib.Data.Lattices.CyclotomicRing.QuotientLift
public import ArkLib.ProofSystem.RingSwitching.Lift.Reduction
public import CompPoly.Univariate.ToPoly.Impl

/-!
  # Hachi's `Lift` instance (Figure 4 / Lemma 9)

  This file and `RingSwitch/LiftRelations.lean` form the **cyclotomic instance** of generic `Lift`
  (`ProofSystem/RingSwitching/Lift/`): the presentation is `Rq Φ` with canonical
  reduced representatives (`cyclotomicPresentation` in `LiftRelations.lean`, laws discharged from
  the `Rq` quotient bridge in `Data/Lattices/CyclotomicRing/QuotientLift.lean`). The generic layers
  supply everything construction-shaped: the lifted witness and `checkAt` predicate, the `2d`-point
  interpolation/descent recovery, the escape/collision/common-opening extractor, and the CWSS
  plumbing. The composable package is therefore assembled **wholesale from generic `Lift.package`**
  at `cyclotomicPresentation`; the single Hachi-specific obligation handed to it is the norm
  implication `vecLInftyNorm_le_of_liftShort`. (See the note above `liftPackage` on why the CWSS
  certificate is exposed as `liftPackage.isCWSS` rather than a standalone theorem in Hachi's
  relation vocabulary.)

  The data that is genuinely specific to Hachi is in `RingSwitch/LiftRelations.lean`:

  * the coefficient/norm bounds on the lifted witness (`RhoShort`, `liftShort`);
  * how the `R^lin` statement carries its public norm bound (`zOk`/`sideCond` instantiation);
  * the weak-binding `w̃`-commitment interface (`LiftCom`, whose short-collision set
    `LiftCom.Collision` is the escape event's hardness target).

  The name **Lift** refers to turning equality modulo `Φ.φ` into an exact polynomial
  equality with an explicit quotient witness. Its sibling is **Packing**, which instead
  encodes a basis-sized block of small-field coefficients as one large-field coefficient.

  This is intentionally a sibling of the DP24/Binius `Packing` switch
  (`ProofSystem/RingSwitching/Packing/`), not an instance of `RingSwitchingProfile`:
  packing a small-field polynomial into a larger field and evaluating a quotient presentation
  are different algebraic constructions (see the taxonomy in
  `ProofSystem/RingSwitching/Basic.lean`).

  Output relation `relLift`: an opening `w̃` of `t` whose lifted rows vanish at `α` and which is
  short. **CWSS at `k = 2d`** (`scalarStructure`, plain special soundness): each row's defect
  polynomial `∑ⱼ Mᵢⱼ·zⱼ − yᵢ − (X^d+1)·ρᵢ` has degree `≤ 2d − 1`, so `2d` accepting branches at
  pairwise-distinct `α` either exhibit two distinct short openings of `t` — the weak-binding
  **escape event** `CommittedScalar.escEvent` (`LiftCom.Collision`; [NOZ26] Remark 2 / Lemma 7) —
  or share one opening whose row defects have `2d` roots, hence vanish identically: `M z = y` over
  `Rq` plus the range bound, i.e. `relRlin` membership.

  Both halves of that argument are **proven generically**, one layer up: the interpolation descent
  is `RingSwitching.Lift.recover` over an arbitrary `Presentation`, and the collision/extraction
  dispatch is `CommittedScalar.mkWitness_mem`. Hachi supplies only the cyclotomic presentation
  (`cyclotomicPresentation`, `isPresentation_cyclotomic`), the challenge-local predicate
  (`liftCheckAt`) and the norm bookkeeping (`vecLInftyNorm_le_of_liftShort`), all in
  `RingSwitch/LiftRelations.lean`, which does not depend on the oracle-reduction layer. This file
  holds only the resulting `liftPackage`.

  ## The commitment `LiftCom` and the norm bookkeeping

  The interface is abstract, so `LiftCom` carries nothing but `{TCom, com}` over its
  shortness index; `hachiLiftCom` (in `RingSwitch/LiftRelations.lean`) is the concrete Ajtai
  instantiation the nonrecursive chain runs at (see `Hachi/Concrete.lean`).
  Weak binding is **norm-conditioned**, hence that index: this chain instantiates
  `Short := liftShort bound bDig` at the *global* norm parameters, and the short-collision set
  `LiftCom.Collision` — the target of the escape event — reads it. `relLift`
  therefore carries (i) `liftShort bound bDig w̃` — feeding
  both the collision argument and, (ii) via the public sanity conjunct `bound ≤ s.bound`, the
  statement-level `R^lin` bound of the extraction target (assembled statements have
  `s.bound = γ = bound`, so completeness is unaffected). At the concrete instantiation
  `hachiLiftCom`, a short collision is a Module-SIS solution for the key `D`
  (`moduleSIS_relation_of_mem_Collision`).

  ## Paper-model boundary — closed

  Figure 4's *simplified* presentation commits to `(z, r)`; the full protocol decomposes the
  quotient into short base-`b` digits before commitment. That decomposition is in this instance:
  `rhoDigits` (`RingSwitch/RhoDigits.lean`) is the encoding, `liftMessage` commits it, and
  `RhoDigitsShort` is the admissibility it satisfies (both in `RingSwitch/LiftRelations.lean`) —
  unconditionally, at radius `⌊b/2⌋` (`rhoDigitsShort_of_digitBaseOk`). `RhoShort` is the vocabulary
  of the *raw* quotient growth bounds in `QuotientNorms.lean`, which the encoding makes irrelevant
  to the commitment.

  ## References

  * [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp OracleSpec ProtocolSpec CoordinateWise CoordinateWise.ScalarRound

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ}

variable {F : Type} [Field F] (bound bDig : ℕ)

section Protocol

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
variable (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
  (φF : ZMod q →+* F)

/-- Hachi's `Lift` instance as a composable CWSS package, reusing the generic ring-switching
`Lift.package` at the cyclotomic presentation. Hachi supplies only the presentation data
(`cyclotomicPresentation`/`isPresentation_cyclotomic`) and the norm implication
(`vecLInftyNorm_le_of_liftShort`); the CWSS certificate is `liftPackage.isCWSS`.

**Why the certificate is a package field, not a standalone theorem.** `isCWSS` is the uniform
`EscapeCWSSPackage` field (`.../CoordinateWiseSpecialSoundness/Escape.lean`), and it is the field —
not any named theorem — that the chain composition operator `▷` consumes: every link in the Hachi
opening chain (`QuadEval/Bridge.lean`, `QuadEval/Soundness.lean`, `Sumcheck/Rounds.lean`,
`ZeroCheck/Reduction.lean`, …) exposes its certificate the same way,
and `iteration.isCWSS` is assembled from them in `Composition.lean`. Because this package is
built wholesale from generic `Lift.package`, its certificate already arrives in that shape, stated
in the generic `Lift` vocabulary. Restating it as a standalone theorem over Hachi's own
`relRlin`/`relLift` at `Rq Φ` would duplicate the proposition without adding content and would sit
outside the composition
interface, so nothing would consume it. -/
def liftPackage (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (hd : 0 < Φ.φ.natDegree) :
    EscapeCWSSPackage init impl
      (RlinStatement Φ n μ) (PolyVec (Rq Φ) μ)
      (LiftStatement Φ K.TCom F n μ) (LiftedWitness Φ μ n)
      (pSpecScalar K.TCom F) :=
  haveI := isPresentation_cyclotomic Φ hd
  Lift.package (cyclotomicPresentation Φ) φF (fun s => s.M) (fun s => s.yvec)
    (fun s z => vecLInftyNorm Φ z ≤ s.bound) (fun s => bound ≤ s.bound) K
    φF.injective (cyclotomicPresentation_modulus_natDegree Φ)
    (fun s w hshort hside => vecLInftyNorm_le_of_liftShort Φ bound bDig s w hshort hside)
    init impl

end Protocol

end ArkLib.Lattices.Ajtai.InnerOuter
