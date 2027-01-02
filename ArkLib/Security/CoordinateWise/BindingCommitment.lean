/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import Mathlib.Data.Set.Defs

/-!
  # Binding commitments and committed-scalar statements

  The protocol-free data of a commit-then-challenge phase: the prover commits to an opening with a
  deterministic commitment whose binding guarantee holds only for *short* openings, the verifier
  sends one scalar challenge, and the output statement retains the input statement, the commitment
  and the challenge. The output relation asks for commitment consistency, a challenge-local check
  and shortness.

  ## Main definitions

  * `CoordinateWise.BindingCommitment W Short`: a deterministic commitment together with the
    shortness regime `Short` its binding guarantee is restricted to.
  * `CoordinateWise.BindingCommitment.Collision`: its short-collision set, the hardness target of
    a weak-binding escape event.
  * `CoordinateWise.CommittedScalar.Statement`: the output statement `Stmt × TCom × Challenge`.
  * `CoordinateWise.CommittedScalar.rel`: the anchored output relation (commitment consistency,
    `checkAt` and `Short`).

  ## Main statements

  * `CoordinateWise.BindingCommitment.mem_Collision`: membership in the short-collision set,
    unfolded.

  ## Implementation notes

  These declarations keep the names they had in the legacy committed-scalar shell
  (`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean`), which
  now imports this file. They mention no protocol, so the ring-switching `Lift` relation and its
  Hachi instance can be stated without the legacy layer.

  ## References

  * [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace CoordinateWise

/-- A deterministic commitment together with the shortness regime `Short` its binding guarantee is
restricted to.

Lemma-9-style extraction needs nothing but the commitment map itself: weak binding enters as the
*escape event* `CommittedScalar.escLocal`, whose hardness target is the short-collision set
`Collision` below. Exact binding is the degenerate case where `Collision` is empty. -/
structure BindingCommitment (W : Type) (Short : W → Prop) where
  /-- The commitment space (the wire type of the round-0 prover message). -/
  TCom : Type
  /-- The (deterministic) commitment map. -/
  com : W → TCom

namespace BindingCommitment

variable {W : Type} {Short : W → Prop}

/-- The **short-collision set** of the commitment: pairs of distinct `Short` openings that collide.

For an Ajtai-style commitment an element of this set is a Module-SIS solution for the fixed key
([NOZ26] Lemma 7), so it is the hardness target a committed scalar phase's escape event points at.
Taking `Short` from the structure's own index keeps an event from being stated at a mismatched
shortness regime. Note this set is nonempty for every commitment that is compressing on the
`Short` domain (more `Short` openings than commitment values), so a certificate in which some
unnamed extractor exhibits a member says nothing: a constant extractor can return one. The legacy
committed scalar phase therefore states the collision as an *event on the transcript tree*. The
native committed round (`ArkLib/Interactive/Security/SpecialSoundness/CommittedScalar.lean`)
returns the collision as the output of a named, computable extractor, under the break rules of
`ArkLib/Interactive/Security/SpecialSoundness/Composition.lean`. -/
def Collision (K : BindingCommitment W Short) : Set (W × W) :=
  {p | p.1 ≠ p.2 ∧ K.com p.1 = K.com p.2 ∧ Short p.1 ∧ Short p.2}

/-- Membership in the short-collision set, unfolded. -/
theorem mem_Collision (K : BindingCommitment W Short) (w w' : W) :
    (w, w') ∈ K.Collision ↔
      w ≠ w' ∧ K.com w = K.com w' ∧ Short w ∧ Short w' := Iff.rfl

end BindingCommitment

namespace CommittedScalar

variable {Stmt W Challenge : Type} {Short : W → Prop}

/-- Output statement of a committed scalar phase: input statement, commitment, challenge. -/
abbrev Statement (Stmt TCom Challenge : Type) : Type := Stmt × TCom × Challenge

/-- The anchored output relation for a committed scalar phase.

The framework fixes commitment consistency and admissibility (`Short`); an instantiation supplies
only its challenge-local predicate `checkAt`. Soundness additionally requires a recovery theorem
from `k` distinct challenges, so `checkAt` cannot by itself certify a vacuous instance. -/
def rel (K : BindingCommitment W Short) (checkAt : Stmt → Challenge → W → Prop) :
    Set (Statement Stmt K.TCom Challenge × W) :=
  {p | K.com p.2 = p.1.2.1 ∧ checkAt p.1.1 p.1.2.2 p.2 ∧ Short p.2}

end CommittedScalar

end CoordinateWise
