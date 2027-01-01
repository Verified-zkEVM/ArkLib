/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.ProofSystem.RingSwitching.Lift.Relations
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.CommittedScalar

/-!
  # `Lift` — protocol layer

  The two-round `Lift` reduction, written once over an arbitrary
  `Presentation R S` (`Presentation.lean`) and the committed-scalar shell
  (`OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean`). The
  protocol moves a linear claim over the quotient ring `S` into the field `F` where all
  later checking happens:

  * the prover commits to the **lifted witness** `(z, ρ)` — the `S`-witness of a linear
    relation `M z = y` together with one quotient polynomial per row, of degree `≤ d − 1`;
  * the verifier sends one scalar challenge `α ← F`;
  * the output relation checks the lifted row identities *evaluated at `α`*
    (`checkAt`), commitment consistency, and admissibility.

  The name records the first of these operations: `ρ` lifts equality in `S = R[X]/(φ)` to
  exact equality in `R[X]`; the random evaluation challenge then checks that lift in `F`.

  Soundness rests on the degree structure of the lift: each lifted row identity is a
  polynomial identity of degree `< 2d`, so openings passing `checkAt` at `2d`
  pairwise-distinct challenges determine it exactly, and the identity descends to `S`.
  Coordinate-wise special soundness therefore holds at plain `k = 2d` special soundness: the
  extractor is the committed-scalar assembler `CommittedScalar.treeExtractor`, and the single
  construction-specific obligation — one short opening passing `checkAt` at `2d`
  pairwise-distinct challenges recovers the input relation — is discharged **generically**
  by the presentation's interpolation engine (`recover`). An instance therefore supplies
  only:

  * a `Presentation R S` with its `IsPresentation` laws (e.g. the cyclotomic
    `cyclotomicPresentation` over `Rq Φ`,
    in `Commitments/Functional/Hachi/RingSwitch/Reduction.lean`);
  * how to read the linear statement off its statement type (`getM`, `getY`);
  * its admissibility predicates (`zOk` on input witnesses, `wShort` on lifted openings,
    `sideCond` on statements) and the one implication tying them together;
  * a `BindingCommitment` for the lifted witness.

  The witness type, the relations, the honest lifted witness and the recovery theorem are in
  `Lift/Relations.lean`, which does not depend on the oracle-reduction layer. This file holds the
  protocol object and its security theorems.

  ## Where weak binding lives

  The commitment is only binding on short openings, so the certificate is the **escape-threaded**
  one: `package` is an `EscapeCWSSPackage` whose event is `CommittedScalar.escEvent`, i.e.
  "the tree's branch openings exhibit a short collision of the committed value". Relations and the
  extractor stay ordinary — nothing here is widened by a sum type, and the extractor returns a plain
  `Fin μ → S`. See `CommittedScalar.lean` for why the break has to be an event on `(statement,
  tree)` rather than an extractor output.

  ## Statement-type genericity

  The statement is an abstract `Stmt` with projections `getM : Stmt → Matrix _ _ S` and
  `getY : Stmt → Fin n → S`, so instances can carry extra public data (Hachi: the norm
  bound) without wrapping.

  ## References

  * [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace RingSwitching.Lift

open OracleComp OracleSpec ProtocolSpec CoordinateWise CoordinateWise.ScalarRound
open ArkLib.Lattices CompPoly

variable {R S : Type} [CommRing R] [CommRing S]
variable {n μ d : ℕ} {F : Type} {Stmt : Type}

variable [Field F]
variable (P : Presentation R S) (φF : R →+* F)
variable (getM : Stmt → PolyMatrix S n μ) (getY : Stmt → PolyVec S n)
variable (zOk : Stmt → PolyVec S μ → Prop) (sideCond : Stmt → Prop)
variable {wShort : LiftedWitness R S d μ n → Prop}
variable (K : BindingCommitment (LiftedWitness R S d μ n) wShort)

section Protocol

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}

/-- The switch's pure statement-extending verifier, from the committed-scalar shell. -/
def verifier :
    Verifier oSpec Stmt (CommittedScalar.Statement Stmt K.TCom F)
      (pSpecScalar K.TCom F) :=
  CommittedScalar.verifier K

/-- Honest prover shell. Its commitment is definitionally derived from the output opening. -/
def prover (WitIn : Type) (computeW : Stmt → WitIn → LiftedWitness R S d μ n) :
    Prover oSpec Stmt WitIn (CommittedScalar.Statement Stmt K.TCom F)
      (LiftedWitness R S d μ n) (pSpecScalar K.TCom F) :=
  CommittedScalar.prover K computeW

/-! ### Soundness and completeness -/

/-- The switch's **escape event**: the committed-scalar collision event at this switch's output
relation — the tree's branch openings exhibit a short collision of the committed lifted witness.
This is the only place weak binding enters the certificate. -/
def escEvent [IsPresentation P] (hd : P.modulus.toPoly.natDegree = d) :
    ChallengeTree.EscapeEvent Stmt (pSpecScalar K.TCom F)
      (CWSSStructure.toShape (scalarStructure (Msg := K.TCom) (C := F) (2 * d)
        (by have := hd ▸ P.natDegree_modulus_pos; omega))).arity :=
  CommittedScalar.escEvent
    (by have := hd ▸ P.natDegree_modulus_pos; omega) K (checkAt P φF getM getY sideCond)

/-- The switch's named extractor: the committed-scalar assembler, projecting the common opening to
its `z`-component.

**Computable.** The `k = 2d` branch openings arrive on the leaf witnessing rather than being
recovered by inverting the output relation, so this takes no `checkAt` argument and pulls in no
`Classical.choice`. -/
def treeExtractor [IsPresentation P] (hd : P.modulus.toPoly.natDegree = d) :
    Extractor.TreeBased Stmt (PolyVec S μ) (LiftedWitness R S d μ n) (pSpecScalar K.TCom F)
      (CWSSStructure.toShape (scalarStructure (Msg := K.TCom) (C := F) (2 * d)
        (by have := hd ▸ P.natDegree_modulus_pos; omega))).arity :=
  CommittedScalar.treeExtractor
    (by have := hd ▸ P.natDegree_modulus_pos; omega) K (fun w => w.z)

/-- **CWSS of `Lift`**, escape-threaded, at plain `k = 2d` special soundness: on every structured
accepting tree, either the tree exhibits a short collision of the commitment (`escEvent`) or
`treeExtractor` produces a witness of the input linear relation. Straight from the generic
committed-scalar certificate at `recover`. -/
theorem coordinateWiseSpecialSoundWithEscape [IsPresentation P] (hφF : Function.Injective φF)
    (hd : P.modulus.toPoly.natDegree = d)
    (short_zOk : ∀ s w, wShort w → sideCond s → zOk s w.z)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    Verifier.coordinateWiseSpecialSoundWithEscape init impl
      (scalarStructure (2 * d) (by have := hd ▸ P.natDegree_modulus_pos; omega)).toBlock
      (escEvent P φF getM getY sideCond K hd)
      (relLin getM getY zOk) (relOut P φF getM getY sideCond K)
      (verifier (oSpec := oSpec) (F := F) K)
      (treeExtractor P K hd) :=
  CommittedScalar.coordinateWiseSpecialSoundWithEscape
    (by have := hd ▸ P.natDegree_modulus_pos; omega) K (fun w => w.z)
    (checkAt P φF getM getY sideCond) (relLin getM getY zOk)
    (fun s w fam hinj hcheck hshort =>
      recover P φF getM getY zOk sideCond hφF hd short_zOk s w fam hinj hcheck hshort)
    init impl

/-- **The switch as a protocol object**: the honest prover at `honestWitness` paired with the
statement-extending verifier, i.e. the committed-scalar protocol of this phase. Its verifier is
`verifier K` on the nose (`reduction_verifier`), the verifier `package` certifies, so the two
security directions of the switch cannot drift onto different verifiers. -/
noncomputable def reduction [IsPresentation P] (hd : P.modulus.toPoly.natDegree = d) :
    Reduction oSpec Stmt (PolyVec S μ) (CommittedScalar.Statement Stmt K.TCom F)
      (LiftedWitness R S d μ n) (pSpecScalar K.TCom F) :=
  CommittedScalar.reduction K (honestWitness P getM getY hd)

omit [Field F] in
/-- The protocol object's verifier is the certified one. Holds by `rfl`. -/
@[simp] theorem reduction_verifier [IsPresentation P] (hd : P.modulus.toPoly.natDegree = d) :
    (reduction (oSpec := oSpec) P getM getY K hd).verifier = verifier (oSpec := oSpec) (F := F) K :=
  rfl

/-- **Perfect completeness of a quotient-evaluation switch**, at error exactly `0`, over an
arbitrary input relation.

The input relation is a parameter rather than `relLin` because an honest prover needs *more* than
the plain linear relation: it needs the statement-level `sideCond` too, and for concrete instances
that condition is a property of the statement family (Hachi: the protocol's norm parameter is
dominated by the statement's public bound) which no relation on `(statement, z)` pairs implies. An
instance therefore threads it through its own input relation — the seam relation the preceding link
lands in — and discharges `hside` from membership. On the soundness side the same condition arrives
for free from the accepting transcript (`recover` reads it off `checkAt`), which is why only the
honest direction has to carry it.

The three obligations:

* `hrow` — the linear system holds (the substance of `relLin`);
* `hside` — the statement-level side condition;
* `hshort` — the honest lifted witness is **admissible** for the commitment's shortness regime.
  This is the honest-side range check of the paper's figure (Hachi Figure 4's `‖z‖∞ ≤ b − 1`,
  `‖r‖∞ ≤ b − 1`): a statement about the honest quotients' coefficient growth at the concrete
  parameters, invisible to the abstract `wShort`.

Everything else — commitment consistency, the check at every challenge, the impossibility of
failure — is discharged by `CommittedScalar.reduction_perfectCompleteness` and
`checkAt_honestWitness`. Error `0` because `checkAt_honestWitness` holds at every challenge. -/
theorem reduction_perfectCompleteness_of_relIn [IsPresentation P] [SampleableType F]
    (hd : P.modulus.toPoly.natDegree = d) (relIn : Set (Stmt × PolyVec S μ))
    (hrow : ∀ s z, (s, z) ∈ relIn → getM s *ᵥ z = getY s)
    (hside : ∀ s z, (s, z) ∈ relIn → sideCond s)
    (hshort : ∀ s z, (s, z) ∈ relIn → wShort (honestWitness P getM getY hd s z))
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    (reduction (oSpec := oSpec) P getM getY K hd).perfectCompleteness init impl
      relIn (relOut P φF getM getY sideCond K) :=
  CommittedScalar.reduction_perfectCompleteness K (honestWitness P getM getY hd)
    (checkAt P φF getM getY sideCond) relIn
    (fun s z hIn a =>
      checkAt_honestWitness P φF getM getY sideCond hd s z (hrow s z hIn) (hside s z hIn) a)
    (fun s z hIn => hshort s z hIn) init impl

/-- **Perfect completeness at the plain linear relation `relLin`.** The specialization of
`reduction_perfectCompleteness_of_relIn` that keeps `relLin` as the input relation; `hside` then has
to be supplied for every `relLin` member, which for a statement-carried side condition is usually
too strong to be satisfiable — prefer the general form at a seam relation that carries the
condition. -/
theorem reduction_perfectCompleteness [IsPresentation P] [SampleableType F]
    (hd : P.modulus.toPoly.natDegree = d)
    (hside : ∀ s z, (s, z) ∈ relLin getM getY zOk → sideCond s)
    (hshort : ∀ s z, (s, z) ∈ relLin getM getY zOk →
      wShort (honestWitness P getM getY hd s z))
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    (reduction (oSpec := oSpec) P getM getY K hd).perfectCompleteness init impl
      (relLin getM getY zOk) (relOut P φF getM getY sideCond K) :=
  reduction_perfectCompleteness_of_relIn P φF getM getY sideCond K hd
    (relLin getM getY zOk) (fun _ _ h => h.1) hside hshort init impl

/-- `Lift` as a composable escape-aware CWSS package.

Computable: the purity field carries the verdict function as data (`PureForm`), and the extractor
is the witness-only committed-scalar assembler. -/
def package [IsPresentation P] (hφF : Function.Injective φF)
    (hd : P.modulus.toPoly.natDegree = d)
    (short_zOk : ∀ s w, wShort w → sideCond s → zOk s w.z)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    EscapeCWSSPackage init impl Stmt (PolyVec S μ)
      (CommittedScalar.Statement Stmt K.TCom F) (LiftedWitness R S d μ n)
      (pSpecScalar K.TCom F) where
  verifier := verifier K
  struct := (scalarStructure (2 * d) (by have := hd ▸ P.natDegree_modulus_pos; omega)).toBlock
  relIn := relLin getM getY zOk
  relOut := relOut P φF getM getY sideCond K
  esc := escEvent P φF getM getY sideCond K hd
  isPure := CommittedScalar.verifierPureForm K
  extractor := treeExtractor P K hd
  isCWSS := coordinateWiseSpecialSoundWithEscape P φF getM getY zOk sideCond K hφF hd
    short_zOk init impl

end Protocol

end RingSwitching.Lift
