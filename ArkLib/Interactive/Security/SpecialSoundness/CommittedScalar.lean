/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Interactive.Security.SpecialSoundness.Composition
public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Security.CoordinateWise.BindingCommitment

/-!
# The committed round

In the *committed round* the prover commits to an opening `w`, the verifier sends one challenge
`c`, and the output statement keeps the input statement, the commitment `t` and `c`. The output
witness is the opening, and the output relation `CoordinateWise.CommittedScalar.rel K checkAt`
asks that `w` opens `t`, that `w` passes the challenge-local check `checkAt` at `c`, and that `w`
is short.

```text
protocol
  input stmt, witness wit
  prover sends t : K.TCom := K.com (computeW stmt wit), witness computeW stmt wit
  verifier sends challenge c : C
  output (stmt, t, c)
```

The extraction step behind Lemmas 9 and 11 of [NOZ26], and behind the ring-switching lift of
[HMZ25], is special soundness of this round. Take `k` accepting transcripts with one commitment
and pairwise distinct challenges (a tree of the threshold shape `k`, [ACK21] Definition 7). Either
all leaf openings agree, and then a recovery theorem for the common opening gives an input
witness, or two of them differ, and then they are two distinct short openings of one commitment.
For an Ajtai commitment such a pair solves Module-SIS ([NOZ26] Lemma 7).

## Breaks

The commitment is binding only on short openings, and every commitment that is compressing on
them has collisions. The extractor therefore returns a witness or a collision: its input witness
type is `WitIn ⊕ (W × W)`, and its input relation is
`orBreak relIn fun _ p => p ∈ K.Collision`. It follows the three break rules of
`ArkLib.Interactive.Security.SpecialSoundness.Composition`: the extractor
`CommittedScalar.extractor` is named, it is computable (it compares openings with
`DecidableEq W`), and its running time is outside these statements. The verifier form counts only
collisions of the fixed commitment `K`.

## Main definitions

* `CommittedScalar.protocolSpec`: the spec `message TCom; challenge C`.
* `CommittedScalar.script`: the round as a `protocol` script, with the honest prover that commits
  to `K.com (computeW stmt wit)` and outputs that opening.
* `CommittedScalar.verifier`, `CommittedScalar.prover`, `CommittedScalar.reduction`: the
  projections of the script. The verifier outputs `(stmt, t, c)` and never rejects.
* `CommittedScalar.witnessOrCollision`: compare every opening with the first, and return the two
  openings if some differs, and the projected common opening otherwise.
* `CommittedScalar.extractor`: `witnessOrCollision` on the leaf openings of a tree of the
  threshold shape `k`.

## Main statements

* `CommittedScalar.extractor_kSpecialSound`: the extractor is special sound for the threshold
  shape `k`, from the output relation at the leaves to "a witness or a collision".
* `CommittedScalar.verifier_specialSound`: the same for the verifier of the script.
* `CommittedScalar.reduction_perfectlyComplete`, `CommittedScalar.reduction_perfectCompleteness`:
  the reduction is complete with error `0`.

## Implementation notes

This file is the native form of the legacy committed scalar phase
(`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean`). The
legacy certificate states the collision as an escape event on the tree; here the extractor returns
it. The extractor needs one leaf to read the first opening from, so it takes `0 < k`. The legacy
round asks for `2 ≤ k`, which implies it.

No guarded variant (a verifier that checks the commitment before it outputs) is given. It has the
same extractor, and its certificate is `extractor_kSpecialSound` with the verifier's acceptance in
place of the output relation.

## References

* [Attema, T., Cramer, R., and Kohl, L., *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO
    2021, ePrint 2021/307][ACK21]
* [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.CommittedScalar

open CoordinateWise Choreo Interaction PFunctor OracleComp OracleSpec
open scoped Interactive.Choreo.ProtocolNotation

variable {Stmt WitIn W C : Type} {Short : W → Prop}

/-! ### The protocol -/

/-- **The spec of the committed round**: the prover sends a commitment `t : TCom`, and the
verifier sends a challenge `c : C`. -/
abbrev protocolSpec (TCom C : Type) : ProtocolSpec :=
  ProtocolSpec.message TCom fun _ => ProtocolSpec.challenge C ProtocolSpec.done

variable (C) in
/-- **The committed round as a script.** The honest prover computes the opening
`computeW stmt wit`, sends its commitment `t`, and keeps the opening as its state. The verifier
sends the challenge `c` and outputs `(stmt, t, c)` without a check. The prover outputs the same
statement and the opening. -/
def script (K : BindingCommitment W Short) (computeW : Stmt → WitIn → W) :
    PlainScript Stmt (CommittedScalar.Statement Stmt K.TCom C) (protocolSpec K.TCom C) WitIn W :=
  protocol
    input stmt, witness wit
    prover sends t : K.TCom := K.com (computeW stmt wit), witness computeW stmt wit
    verifier sends challenge c : C
    output (stmt, t, c)

/-- The verifier of the script checks nothing and outputs `(stmt, t, c)` on the transcript
`(t, c)`. -/
theorem script_eval (K : BindingCommitment W Short) (computeW : Stmt → WitIn → W) (stmt : Stmt)
    (t : K.TCom) (c : C) :
    ((script C K computeW stmt).eval () ⟨t, c, ⟨⟩⟩).1 = [] ∧
      ((script C K computeW stmt).eval () ⟨t, c, ⟨⟩⟩).2.1 = (stmt, t, c) :=
  ⟨rfl, rfl⟩

variable (C) in
/-- **The verifier of the committed round.** On the statement `stmt` and the transcript `(t, c)`
it outputs `(stmt, t, c)`, and it never rejects. It is the verifier of `script` for any honest
prover (`reduction_verifier`); the definition uses the prover whose witness is the opening. -/
def verifier (K : BindingCommitment W Short) :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (protocolSpec K.TCom C) Stmt
      (CommittedScalar.Statement Stmt K.TCom C) :=
  Choreo.verifier (script C K (WitIn := W) fun _ w => w)

variable (C) in
/-- **The honest prover of the committed round**: it commits to `K.com (computeW stmt wit)` and
outputs the statement `(stmt, t, c)` with the opening `computeW stmt wit`. -/
def prover (K : BindingCommitment W Short) (computeW : Stmt → WitIn → W) :
    Prover ([]ₒ : OracleSpec PEmpty.{1}) (protocolSpec K.TCom C) Stmt WitIn
      (CommittedScalar.Statement Stmt K.TCom C) W :=
  Choreo.prover (script C K computeW)

variable (C) in
/-- **The committed round as a reduction**: the honest prover `prover` with the verifier
`verifier`. -/
def reduction (K : BindingCommitment W Short) (computeW : Stmt → WitIn → W) :
    Reduction ([]ₒ : OracleSpec PEmpty.{1}) (protocolSpec K.TCom C) Stmt WitIn
      (CommittedScalar.Statement Stmt K.TCom C) W :=
  Choreo.reduction (script C K computeW)

/-- The prover of the reduction is `prover`. -/
theorem reduction_prover (K : BindingCommitment W Short) (computeW : Stmt → WitIn → W) :
    (reduction C K computeW).prover = prover C K computeW :=
  rfl

/-- The verifier of the reduction is `verifier`, whatever the honest prover computes. -/
theorem reduction_verifier (K : BindingCommitment W Short) (computeW : Stmt → WitIn → W) :
    (reduction C K computeW).verifier = verifier C K :=
  rfl

/-- **What the verifier accepts.** If the verifier may accept the transcript `(t, c)` on the
statement `stmt` with an output in `outputLanguage`, then `(stmt, t, c)` is in
`outputLanguage`. -/
theorem mem_of_verifier_validAcceptance (K : BindingCommitment W Short)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) (stmt : Stmt)
    (tr : Transcript (protocolSpec K.TCom C))
    (outputLanguage : Set (CommittedScalar.Statement Stmt K.TCom C))
    (h : (verifier C K).validAcceptance world stmt tr outputLanguage) :
    (stmt, tr.1, tr.2.1) ∈ outputLanguage := by
  obtain ⟨state, -⟩ := id h
  have : Nonempty world.State := ⟨state⟩
  obtain ⟨-, hmem⟩ :=
    (Choreo.verifier_validAcceptance_iff (script C K (WitIn := W) fun _ w => w) world.impl stmt tr
      outputLanguage).mp h
  rcases tr with ⟨t, c, ⟨⟩⟩
  exact hmem

/-! ### The extractor -/

section Extractor

variable [DecidableEq W]

/-- **A witness or a collision from `k` openings.** Compare every opening `w j` with the first,
`w₀ = w ⟨0, hk⟩`, in the order of `Fin k`. If some opening `w j` differs, return the pair
`(w₀, w j)`; otherwise return `project w₀`. -/
def witnessOrCollision {k : ℕ} (hk : 0 < k) (project : W → WitIn) (w : Fin k → W) :
    WitIn ⊕ (W × W) :=
  match (List.ofFn w).find? fun x => decide (x ≠ w ⟨0, hk⟩) with
  | some x => .inr (w ⟨0, hk⟩, x)
  | none => .inl (project (w ⟨0, hk⟩))

/-- **Correctness of `witnessOrCollision`.** Let `k` openings `w j` of one commitment `t` pass
the check at `k` pairwise distinct challenges `c j`, and let them be short. If two openings
differ, the two that `witnessOrCollision` returns are a collision of `K`. Otherwise `recover`
applies to the common opening. -/
theorem witnessOrCollision_spec {k : ℕ} (hk : 0 < k) (K : BindingCommitment W Short)
    (project : W → WitIn) (checkAt : Stmt → C → W → Prop) (relIn : Stmt → WitIn → Prop)
    (recover : ∀ s w (c : Fin k → C), Function.Injective c → (∀ j, checkAt s (c j) w) →
      Short w → relIn s (project w))
    (s : Stmt) (t : K.TCom) (c : Fin k → C) (w : Fin k → W) (hc : Function.Injective c)
    (hw : ∀ j, ((s, t, c j), w j) ∈ CommittedScalar.rel K checkAt) :
    orBreak relIn (fun _ p => p ∈ K.Collision) s (witnessOrCollision hk project w) := by
  unfold witnessOrCollision
  split
  · next x hx =>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some hx)
    have hdec := List.find?_some hx
    have hne : w j ≠ w ⟨0, hk⟩ := of_decide_eq_true hdec
    exact (K.mem_Collision _ _).mpr ⟨hne.symm, (hw _).1.trans (hw j).1.symm, (hw _).2.2,
      (hw j).2.2⟩
  · next hx =>
    have hall : ∀ j, w j = w ⟨0, hk⟩ := fun j => by
      have := List.find?_eq_none.mp hx (w j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
      simpa using this
    exact recover s _ c hc (fun j => hall j ▸ (hw j).2.1) (hw _).2.2

variable {k : ℕ}

/-- The opening at the leaf `j` of a tree of the committed round with the threshold shape `k`. -/
def opening {TCom : Type}
    (tree : TranscriptTree plainRoles (protocolSpec TCom C) (TreeShape.threshold fun _ => k)
      fun _ => W) (j : Fin k) : W :=
  (tree.child ⟨⟩).child j

/-- The challenge at the child `j` of the challenge node of a tree of the committed round with
the threshold shape `k`. -/
def challenges {TCom : Type} {Leaf : Transcript (protocolSpec TCom C) → Type}
    (tree : TranscriptTree plainRoles (protocolSpec TCom C) (TreeShape.threshold fun _ => k) Leaf)
    (j : Fin k) : C :=
  (tree.child ⟨⟩).moves j

variable (Stmt C) in
/-- **The extractor of the committed round.** On a tree with the commitment `t` and `k` children
of the challenge node, it reads the opening at every leaf and returns
`witnessOrCollision hk project` of them: the pair of the first opening and the first opening that
differs from it, if there is one, and the projected common opening otherwise. -/
def extractor (hk : 0 < k) (TCom : Type) (project : W → WitIn) :
    TreeExtractor plainRoles (protocolSpec TCom C) (TreeShape.threshold fun _ => k) Stmt
      (fun _ _ => W) (fun _ => WitIn ⊕ (W × W)) :=
  fun _ tree => witnessOrCollision hk project (opening tree)

/-- **The committed round is `k`-special sound** with the extractor `extractor`. Let every leaf
opening `w` of a tree with the commitment `t` and `k` distinct challenges satisfy
`((s, t, c), w) ∈ CommittedScalar.rel K checkAt` at its challenge `c`. Then the extractor returns
a valid input witness or a collision of `K`. The one fact about the instance is `recover`: a short
opening that passes the check at `k` distinct challenges projects to a valid input witness. -/
theorem extractor_kSpecialSound (hk : 0 < k) (K : BindingCommitment W Short)
    (project : W → WitIn) (checkAt : Stmt → C → W → Prop) (relIn : Stmt → WitIn → Prop)
    (recover : ∀ s w (c : Fin k → C), Function.Injective c → (∀ j, checkAt s (c j) w) →
      Short w → relIn s (project w)) :
    kSpecialSoundnessWithExtractor plainRoles (fun _ => k)
      (orBreak relIn fun _ p => p ∈ K.Collision)
      (fun s (tr : Transcript (protocolSpec K.TCom C)) w =>
        ((s, tr.1, tr.2.1), w) ∈ CommittedScalar.rel K checkAt)
      (extractor Stmt C hk K.TCom project) := by
  intro s tree hconf hacc
  have hinj : Function.Injective (challenges tree) :=
    ((TranscriptTree.conforms_challenge_iff _).mp
      ((TranscriptTree.conforms_message_iff tree).mp hconf)).1
  exact witnessOrCollision_spec hk K project checkAt relIn recover s (tree.moves ⟨⟩)
    (challenges tree) (opening tree) hinj fun j => hacc ⟨⟩ j

/-- **The verifier of the committed round is `k`-special sound** with the extractor `extractor`,
from "a witness in `relIn` or a collision of `K`" to the output relation
`CommittedScalar.rel K checkAt`, for every ambient world. -/
theorem verifier_specialSound (hk : 0 < k) (K : BindingCommitment W Short)
    (project : W → WitIn) (checkAt : Stmt → C → W → Prop) (relIn : Set (Stmt × WitIn))
    (recover : ∀ s w (c : Fin k → C), Function.Injective c → (∀ j, checkAt s (c j) w) →
      Short w → (s, project w) ∈ relIn)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) :
    (verifier C K).specialSoundnessWithExtractor world (TreeShape.threshold fun _ => k)
      (orBreakRelation relIn {p | p.2 ∈ K.Collision}) (CommittedScalar.rel K checkAt)
      (extractor Stmt C hk K.TCom project) :=
  (extractor_kSpecialSound hk K project checkAt (fun s w => (s, w) ∈ relIn) recover).restrictOutput
    fun s tr _ hacc => mem_of_verifier_validAcceptance K world s tr _ hacc

end Extractor

/-! ### Completeness -/

/-- The one challenge node of the committed round draws from `C`. -/
theorem challengeSpec_protocolSpec {TCom : Type}
    (c : ChallengeNode plainRoles (protocolSpec TCom C)) :
    challengeSpec plainRoles (protocolSpec TCom C) c = C := by
  obtain ⟨n, h⟩ := c
  rcases n with _ | ⟨_, _ | ⟨_, n⟩⟩
  · exact nomatch h
  · rfl
  · exact n.elim

/-- A sampler for `C` draws the challenge of the committed round. -/
instance instSampleableTypeChallengeSpec {TCom : Type} [SampleableType C]
    (c : ChallengeNode plainRoles (protocolSpec TCom C)) :
    SampleableType (challengeSpec plainRoles (protocolSpec TCom C) c) :=
  cast (congrArg SampleableType (challengeSpec_protocolSpec c).symm) inferInstance

/-- **Perfect completeness of the committed round**, for every oracle that answers the
challenge. Let the honest opening `computeW stmt wit` of every input in `relIn` pass the check at
every challenge (`hcheck`) and be short (`hshort`). Then the reduction is complete with error `0`
from `relIn` to `CommittedScalar.rel K checkAt`. The opening opens the commitment by the
definition of the prover. -/
theorem reduction_perfectlyComplete (K : BindingCommitment W Short)
    (computeW : Stmt → WitIn → W) (checkAt : Stmt → C → W → Prop) (relIn : Set (Stmt × WitIn))
    (hcheck : ∀ stmt wit, (stmt, wit) ∈ relIn → ∀ c, checkAt stmt c (computeW stmt wit))
    (hshort : ∀ stmt wit, (stmt, wit) ∈ relIn → Short (computeW stmt wit))
    (oracle : StatefulOracle unifSpec
      (([]ₒ : OracleSpec PEmpty.{1}) + challengeSpec plainRoles (protocolSpec K.TCom C))) :
    (reduction C K computeW).completenessWithOracle oracle relIn
      (CommittedScalar.rel K checkAt) 0 := by
  let : MeasurableSpace (Outcome plainRoles (protocolSpec K.TCom C)
    (fun _ => CommittedScalar.Statement Stmt K.TCom C × W)
    (CommittedScalar.Statement Stmt K.TCom C)) := ⊤
  intro stmt wit hrel
  change 1 - 0 ≤ 𝒟[oracle.experiment ((reduction C K computeW).runOutcome stmt wit)] _
  rw [reduction, Choreo.reduction_runOutcome_eq_jointRun, ← prEvent_eq_evalDist_of_discrete,
    prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs' := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [Choreo.jointRun, script, Choreo.jointRunAux, liftUnif_pure,
      pure_bind, simulateQ_bind, simulateQ_pure, support_map, support_bind, support_pure,
      Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs'
    obtain ⟨_, ⟨_, ⟨c, -, rfl⟩, rfl⟩, rfl⟩ := hobs'
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨(stmt, K.com (computeW stmt wit), c), rfl, rfl,
      rfl, hcheck stmt wit hrel c, hshort stmt wit hrel⟩

/-- **Perfect completeness of the committed round with uniform challenges**: the form
`Reduction.completeness` of `reduction_perfectlyComplete`, for every ambient world. The challenge
is drawn with the sampler of `C` (`instSampleableTypeChallengeSpec`). -/
theorem reduction_perfectCompleteness [SampleableType C] (K : BindingCommitment W Short)
    (computeW : Stmt → WitIn → W) (checkAt : Stmt → C → W → Prop) (relIn : Set (Stmt × WitIn))
    (hcheck : ∀ stmt wit, (stmt, wit) ∈ relIn → ∀ c, checkAt stmt c (computeW stmt wit))
    (hshort : ∀ stmt wit, (stmt, wit) ∈ relIn → Short (computeW stmt wit))
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) :
    (reduction C K computeW).completeness world relIn (CommittedScalar.rel K checkAt) 0 :=
  reduction_perfectlyComplete K computeW checkAt relIn hcheck hshort _

end Interactive.CommittedScalar
