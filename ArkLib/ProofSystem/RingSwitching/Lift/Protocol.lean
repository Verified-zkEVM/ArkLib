/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.ProofSystem.RingSwitching.Lift.Relations
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation

/-!
# `Lift` as a native script

This file states the `Lift` switch of [HMZ25] and [NOZ26] as a plain script of the interaction
layer, in the `protocol` notation, and proves that it is perfectly complete. The prover commits
to its lifted witness `(z, ρ)`, the verifier draws a challenge `α ∈ F`, and the output statement
`(s, t, α)` is the committed-scalar statement of `relOut`. The verifier makes no check: every
condition of the switch lives in `relOut`.

## Main definitions

* `liftSpec`: the wire format, one message `t : TCom` and then one challenge `α : F`.
* `lift`: the switch as a `Choreo.PlainScript`, for a given honest lifted witness.

## Main statements

* `lift_perfectlyComplete`: if the honest lifted witness of every input passes `checkAt` at
  every challenge and is short, the script is perfectly complete into `relOut`.
* `lift_perfectlyComplete_of_honestWitness`: the same statement for an honest lifted witness
  that agrees with `honestWitness`, under the hypotheses of the legacy
  `reduction_perfectCompleteness_of_relIn`.

## Implementation notes

* The honest lifted witness is a parameter `honest`, so that an instance can pass a computable
  one. `honestWitness` is `noncomputable`, since it divides Mathlib polynomials; Hachi passes the
  computable `honestLiftWitnessC` and proves agreement by `honestLiftWitnessC_eq_honestWitness`.
* A plain script's relations carry the input oracle data, which is `Unit`. The relations here are
  the layer-free relations of `Lift/Relations.lean` with that `Unit` component added.

## References

* [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace RingSwitching.Lift

open CoordinateWise ArkLib.Lattices CompPoly OracleComp Interactive

variable {R S : Type} [CommRing R] [CommRing S]
variable {n μ d : ℕ} {F : Type} {Stmt : Type}

/-- **The wire format of `Lift`**: the prover sends the commitment `t : TCom` to its lifted
witness, and the verifier answers with the challenge `α : F`. -/
abbrev liftSpec (TCom F : Type) : ProtocolSpec :=
  ProtocolSpec.message TCom fun _ => ProtocolSpec.challenge F ProtocolSpec.done

variable {wShort : LiftedWitness R S d μ n → Prop}
variable (K : BindingCommitment (LiftedWitness R S d μ n) wShort)

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The `Lift` switch as a native script.** On the statement `s`, the prover holds the
`S`-witness `z`, computes the honest lifted witness `honest s z` and sends its commitment. The
verifier draws `α` and outputs the committed-scalar statement `(s, t, α)`. The prover's final
state is the lifted witness. -/
def lift (honest : Stmt → PolyVec S μ → LiftedWitness R S d μ n) :
    Choreo.PlainScript Stmt (CommittedScalar.Statement Stmt K.TCom F) (liftSpec K.TCom F)
      (PolyVec S μ) (LiftedWitness R S d μ n) :=
  protocol
    input s, witness z
    prover sends t : K.TCom := K.com (honest s z), witness honest s z
    verifier sends challenge α : F
    output (s, t, α)

variable [Field F]
variable (P : Presentation R S) (φF : R →+* F)
variable (getM : Stmt → PolyMatrix S n μ) (getY : Stmt → PolyVec S n) (sideCond : Stmt → Prop)

/-- **Perfect completeness of `Lift`.** Let every input `(s, z)` of `relIn` have an honest lifted
witness `honest s z` that passes `checkAt` at every challenge and is short. Then every honest run
of `lift` accepts, and its output lies in `relOut`. The verifier makes no check, so acceptance is
automatic. Commitment consistency holds because the prover sends the commitment of its final
state. -/
theorem lift_perfectlyComplete (honest : Stmt → PolyVec S μ → LiftedWitness R S d μ n)
    (relIn : Set (Stmt × PolyVec S μ))
    (hcheck : ∀ s z, (s, z) ∈ relIn → ∀ a, checkAt P φF getM getY sideCond s a (honest s z))
    (hshort : ∀ s z, (s, z) ∈ relIn → wShort (honest s z)) :
    Choreo.PerfectlyComplete (lift (F := F) K honest) {x | (x.1.1, x.2) ∈ relIn}
      {x | (x.1.1, x.2) ∈ relOut P φF getM getY sideCond K} := by
  rintro ⟨s, u⟩ z hIn obs hobs
  simp only [Choreo.jointRun, lift, Choreo.jointRunAux, Choreo.liftUnif] at hobs
  rw [mem_support_bind_iff] at hobs
  obtain ⟨x, hx, hobs⟩ := hobs
  replace hx := support_simulateQ_subset _ _ hx
  rw [mem_support_pure_iff] at hx
  subst hx
  rw [mem_support_bind_iff] at hobs
  obtain ⟨res, hres, hobs⟩ := hobs
  rw [mem_support_pure_iff] at hobs
  subst hobs
  rw [Choreo.support_simulateQ_liftChalMessage, mem_support_bind_iff] at hres
  obtain ⟨α, -, hres⟩ := hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨res', hres', hres⟩ := hres
  rw [Choreo.support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hres'
  rw [mem_support_pure_iff] at hres
  subst hres' hres
  exact ⟨by simp, rfl, hcheck s z hIn α, hshort s z hIn⟩

/-- **Perfect completeness of `Lift` at an honest lifted witness that agrees with
`honestWitness`.** The hypotheses are those of the legacy
`reduction_perfectCompleteness_of_relIn`: on `relIn`, the linear system holds, the side condition
holds, and the honest lifted witness is short. The honest witness then passes `checkAt` at every
challenge (`checkAt_honestWitness`). -/
theorem lift_perfectlyComplete_of_honestWitness [IsPresentation P]
    (hd : P.modulus.toPoly.natDegree = d)
    (honest : Stmt → PolyVec S μ → LiftedWitness R S d μ n)
    (hhonest : ∀ s z, honest s z = honestWitness P getM getY hd s z)
    (relIn : Set (Stmt × PolyVec S μ))
    (hrow : ∀ s z, (s, z) ∈ relIn → getM s *ᵥ z = getY s)
    (hside : ∀ s z, (s, z) ∈ relIn → sideCond s)
    (hshort : ∀ s z, (s, z) ∈ relIn → wShort (honest s z)) :
    Choreo.PerfectlyComplete (lift (F := F) K honest) {x | (x.1.1, x.2) ∈ relIn}
      {x | (x.1.1, x.2) ∈ relOut P φF getM getY sideCond K} :=
  lift_perfectlyComplete K P φF getM getY sideCond honest relIn
    (fun s z hIn a => by
      rw [hhonest]
      exact checkAt_honestWitness P φF getM getY sideCond hd s z (hrow s z hIn) (hside s z hIn) a)
    hshort

end RingSwitching.Lift
