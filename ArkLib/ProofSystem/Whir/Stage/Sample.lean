/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Whir.BatchSchedule
public import ArkLib.ProofSystem.Whir.OutOfDomainSample
public import ArkLib.ProofSystem.Whir.PositionSampler
public import ArkLib.ProofSystem.Whir.Stage.State

/-!
# The sampling stages of WHIR

The stages of this file draw the verifier's randomness of a level and turn it into claims or
positions.

* `oodBlock P s idx` draws `s` out-of-domain challenges together. The prover answers every weight
  of the answer indices `idx`, and each answer is a linear claim on the message.
* `oodSeq P s idx` draws the same `s` samples one after the other, each with its own answer.
* `positions S O` draws a challenge of a position sampler and outputs the positions of its
  ordered list.
* `batchSeed B` draws the seed of a batching schedule and combines the pending claims into
  one claim.

The pending claims are a `List (LinearClaim F n)` on the message of `n` bits. An out-of-domain
sample adds claims at its answers, and the batching stage combines them.

## Main definitions

* `Whir.oodClaims`, `Whir.oodBlockClaims`: the claims of one answer, and of a block of answers.
* `Whir.oodBlock`, `Whir.oodStep`, `Whir.oodSeq`: the out-of-domain stages.
* `Whir.PositionOrder S`: an ordering of the multiset of positions of a sampler.
* `Whir.positions`: the position stage.
* `Whir.batchSeed`: the batching stage.

## Main statements

* `Whir.eval_oodBlock`, `Whir.eval_oodStep`, `Whir.eval_positions`, `Whir.eval_batchSeed`: the
  checks and outputs of each stage on a transcript.
* `Whir.oodBlock_perfectlyComplete`, `Whir.oodSeq_perfectlyComplete`: honest answers give claims
  that hold.
* `Whir.positions_perfectlyComplete`: the output positions are the ordered sample of a challenge.
* `Whir.batchSeed_perfectlyComplete`: the combination of claims that hold is a claim that holds.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {n : ℕ} {Chal Idx : Type}

/-! ## Out-of-domain samples -/

/-- The claims of one out-of-domain answer: for each position `a` of the answer indices `idx`, the
weight `P.weights z (idx a)` with the announced value `ans a`. -/
def oodClaims (P : OutOfDomainSample F n Chal Idx) (idx : List Idx) (z : Chal)
    (ans : Fin idx.length → F) : List (LinearClaim F n) :=
  List.ofFn fun a => ⟨P.weights z (idx.get a), ans a⟩

/-- The honest answer to the challenge `z`: the inner product of every weight of the answer
indices with the message. -/
def oodAnswer (P : OutOfDomainSample F n Chal Idx) (idx : List Idx) (z : Chal)
    (m : Fin (2 ^ n) → F) : Fin idx.length → F :=
  fun a => (P.weights z (idx.get a)).inner m

/-- The claims of a block of `s` answers, in the order of the challenges. -/
def oodBlockClaims (P : OutOfDomainSample F n Chal Idx) (s : ℕ) (idx : List Idx)
    (z : Fin s → Chal) (ans : Fin s → Fin idx.length → F) : List (LinearClaim F n) :=
  (List.finRange s).flatMap fun i => oodClaims P idx (z i) (ans i)

/-- Every answer index occurs in the list `idx`. The weights of `P` at the indices of `idx` are
then all its weights, and agreement on the claims of an answer is agreement of the sample. -/
def CoversIdx (idx : List Idx) : Prop :=
  ∀ j, j ∈ idx

/-- **Agreement on the claims of an answer is agreement of the sample.** If the list `idx` covers
all answer indices, two messages have the same inner product with every weight of the challenge
`z` exactly when they have the same inner product with the weights of the claims of `idx`. -/
theorem agreeOnWeights_iff_oodAnswer (P : OutOfDomainSample F n Chal Idx) (idx : List Idx)
    (hidx : CoversIdx idx) (z : Chal) (m m' : Fin (2 ^ n) → F) :
    AgreeOnWeights (P.weights z) m m' ↔ oodAnswer P idx z m = oodAnswer P idx z m' := by
  constructor
  · exact fun h => funext fun i => h (idx.get i)
  · intro h j
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hidx j)
    exact congrFun h i

/-- **The protocol spec of `oodBlock`**: the verifier draws `s` challenges together, and the prover
sends one answer for each. -/
abbrev oodBlockSpec (F : Type) (Chal : Type) (s : ℕ) (len : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin s → Chal)
    (OracleProtocolSpec.message (Fin s → Fin len → F) fun _ => OracleProtocolSpec.done)

/-- **The out-of-domain block.** The verifier draws `s` challenges `z`. The prover answers every
weight of the answer indices `idx` at every challenge, with the inner product of the message with
the weight. The claims of the answers join the pending claims. The oracles pass through, and the
message stays the prover's state. The block of `P` with `s` samples is `P.block s`: its weights at
`z` and `(i, j)` are those of `P` at `z i` and `j`. -/
def oodBlock {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx) (s : ℕ) (idx : List Idx) :
    Choreo.OracleScript (List (LinearClaim F n)) B (List (LinearClaim F n)) B
      (oodBlockSpec F Chal s idx.length) (Fin (2 ^ n) → F) (Fin (2 ^ n) → F) :=
  protocol
    input cls, oracles o, witness m
    verifier sends challenge z : Fin s → Chal
    prover sends ans : Fin s → Fin idx.length → F := fun i => oodAnswer P idx (z i) m
    output cls ++ oodBlockClaims P s idx z ans, oracles o

/-- On the transcript `(z, ans)`, the block makes no check and appends the claims of the answers to
the pending claims. -/
@[simp]
theorem eval_oodBlock {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx) (s : ℕ)
    (idx : List Idx) (cls : List (LinearClaim F n)) (o : B.Data) (z : Fin s → Chal)
    (ans : Fin s → Fin idx.length → F) :
    (oodBlock (B := B) P s idx cls).eval o ⟨z, ⟨ans, ⟨⟩⟩⟩ =
      ([], cls ++ oodBlockClaims P s idx z ans, o) :=
  rfl

/-- Each honest answer gives a true claim for every listed index. -/
private lemma allHold_oodClaims (P : OutOfDomainSample F n Chal Idx) (idx : List Idx)
    (z : Chal) (m : Fin (2 ^ n) → F) : AllHold (oodClaims P idx z (oodAnswer P idx z m)) m := by
  intro cl hcl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcl
  rfl

/-- **Perfect completeness of `oodBlock`.** If the pending claims hold on the message, then they
still hold after the honest answers are added. The invariant `inv` on the oracle data and the
message passes through. -/
theorem oodBlock_perfectlyComplete {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx)
    (s : ℕ) (idx : List Idx) (inv : B.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (oodBlock (B := B) P s idx)
      {x | AllHold x.1.1 x.2 ∧ inv x.1.2 x.2} {x | AllHold x.1.1 x.2 ∧ inv x.1.2 x.2} := by
  rintro ⟨cls, o⟩ m ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, oodBlock, withInputOracles, jointRunAux_challenge, jointRunAux_send,
    liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨z, -, rfl⟩ := hobs
  refine ⟨rfl, (allHold_append _ _ _).mpr ⟨hcls, ?_⟩, hi⟩
  intro cl hcl
  obtain ⟨i, -, hmem⟩ := List.mem_flatMap.mp hcl
  exact allHold_oodClaims P idx (z i) m cl hmem

/-- **The protocol spec of one out-of-domain step**: the verifier draws a challenge, and the prover
sends the answers of the weights of the answer indices. -/
abbrev oodStepSpec (F : Type) (Chal : Type) (len : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge Chal
    (OracleProtocolSpec.message (Fin len → F) fun _ => OracleProtocolSpec.done)

/-- **One out-of-domain step**: the verifier draws a challenge `z`, and the prover answers every
weight of the answer indices at `z`. The claims of the answers join the pending claims. -/
def oodStep {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx) (idx : List Idx) :
    Choreo.OracleScript (List (LinearClaim F n)) B (List (LinearClaim F n)) B
      (oodStepSpec F Chal idx.length) (Fin (2 ^ n) → F) (Fin (2 ^ n) → F) :=
  protocol
    input cls, oracles o, witness m
    verifier sends challenge z : Chal
    prover sends ans : Fin idx.length → F := oodAnswer P idx z m
    output cls ++ oodClaims P idx z ans, oracles o

/-- On the transcript `(z, ans)`, a step makes no check and appends the claims of the answer to the
pending claims. -/
@[simp]
theorem eval_oodStep {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx) (idx : List Idx)
    (cls : List (LinearClaim F n)) (o : B.Data) (z : Chal) (ans : Fin idx.length → F) :
    (oodStep (B := B) P idx cls).eval o ⟨z, ⟨ans, ⟨⟩⟩⟩ =
      ([], cls ++ oodClaims P idx z ans, o) :=
  rfl

/-- **The protocol spec of `oodSeq`**: `s` steps of `oodStepSpec F Chal idx.length`. -/
abbrev oodSeqSpec (F : Type) (Chal : Type) (s : ℕ) (len : ℕ) : OracleProtocolSpec :=
  Choreo.repeatProtocolSpec (fun _ => oodStepSpec F Chal len) s OracleProtocolSpec.done

/-- **The out-of-domain sequence**: `s` steps `oodStep P idx` one after the other, each with its
own challenge and answer. A later challenge is drawn after the earlier answer, so a prover cannot
choose an earlier answer with the later challenge in view. -/
def oodSeq {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx) (s : ℕ) (idx : List Idx) :
    Choreo.OracleScript (List (LinearClaim F n)) B (List (LinearClaim F n)) B
      (oodSeqSpec F Chal s idx.length) (Fin (2 ^ n) → F) (Fin (2 ^ n) → F) :=
  protocol
    input cls, witness m
    repeat _i < s from cls, statement List (LinearClaim F n), oracles B,
        witness (Fin (2 ^ n) → F), protocol oodStepSpec F Chal idx.length
      run oodStep P idx
    input cls, oracles o, witness m
    output cls, oracles o

/-- **Perfect completeness of `oodSeq`.** If the pending claims hold on the message, then they
still hold after the honest answers of every step are added. The invariant `inv` on the oracle
data and the message passes through. -/
theorem oodSeq_perfectlyComplete {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx)
    (s : ℕ) (idx : List Idx) (inv : B.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (oodSeq (B := B) P s idx)
      {x | AllHold x.1.1 x.2 ∧ inv x.1.2 x.2} {x | AllHold x.1.1 x.2 ∧ inv x.1.2 x.2} := by
  unfold oodSeq
  refine PerfectlyComplete.repeatUp (m := .oracle) (T := fun _ => List (LinearClaim F n))
    (B := fun _ => B) (W := fun _ => Fin (2 ^ n) → F)
    (p := fun _ => oodStepSpec F Chal idx.length) s
    (fun _ => {x | AllHold x.1.1 x.2 ∧ inv x.1.2 x.2}) ?_ ?_
  · rintro i ⟨cls, o⟩ m ⟨hcls, hi⟩ obs hobs
    simp only [jointRun, oodStep, withInputOracles, jointRunAux_challenge, jointRunAux_send,
      liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_bind_iff,
      mem_support_pure_iff] at hobs
    obtain ⟨z, -, rfl⟩ := hobs
    exact ⟨rfl, (allHold_append _ _ _).mpr ⟨hcls, allHold_oodClaims P idx z m⟩, hi⟩
  · intro stmt m hin obs hobs
    simp only [jointRun, withInputOracles, jointRunAux_finish, mem_support_pure_iff] at hobs
    subst obs
    exact ⟨rfl, hin⟩

/-! ## Positions -/

/-- An ordering of the positions of a sampler: for every challenge a list whose multiset is the
sample of the challenge. A verifier reads the positions in this order. -/
structure PositionOrder {ι C : Type} (S : PositionSampler ι C) where
  /-- The positions of a challenge, in the order that the verifier reads them. -/
  order : C → List ι
  /-- The list of a challenge is its sample, as a multiset. -/
  sample_eq : ∀ c, (order c : Multiset ι) = S.sample c

/-- **The protocol spec of `positions`**: the verifier draws one challenge of the sampler. -/
abbrev positionsSpec (C : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge C OracleProtocolSpec.done

/-- **The position stage.** The verifier draws a challenge `ch` of the sampler `S`, and the
statement `x` grows by the positions `O.order ch`. The positions are on the domain `ι` of the old
word. The oracles and the prover's state pass through. -/
def positions {X : Type} {B : OracleBundle} {W : Type} {ι C : Type} {S : PositionSampler ι C}
    (O : PositionOrder S) :
    Choreo.OracleScript X B (X × List ι) B (positionsSpec C) W W :=
  protocol
    input x, oracles o
    verifier sends challenge ch : C
    output (x, O.order ch), oracles o

/-- On the challenge `ch`, the position stage makes no check and outputs the statement with the
positions of `ch`. -/
@[simp]
theorem eval_positions {X : Type} {B : OracleBundle} {W : Type} {ι C : Type}
    {S : PositionSampler ι C} (O : PositionOrder S) (x : X) (o : B.Data) (ch : C) :
    (positions (B := B) (W := W) O x).eval o ⟨ch, ⟨⟩⟩ = ([], (x, O.order ch), o) :=
  rfl

/-- **Perfect completeness of `positions`**, for every invariant `inv` of the statement, the oracle
data and the prover's state. The output positions are the ordered sample of some challenge. -/
theorem positions_perfectlyComplete {X : Type} {B : OracleBundle} {W : Type} {ι C : Type}
    {S : PositionSampler ι C} (O : PositionOrder S) (inv : X → B.Data → W → Prop) :
    Choreo.PerfectlyComplete (positions (B := B) (W := W) O)
      {x | inv x.1.1 x.1.2 x.2}
      {x | inv x.1.1.1 x.1.2 x.2 ∧ ∃ ch, x.1.1.2 = O.order ch ∧
        (x.1.1.2 : Multiset ι) = S.sample ch} := by
  rintro ⟨x, o⟩ w hi obs hobs
  simp only [jointRun, positions, withInputOracles, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨ch, -, rfl⟩ := hobs
  exact ⟨rfl, hi, ch, rfl, O.sample_eq ch⟩

/-! ## Batching -/

/-- **The protocol spec of `batchSeed`**: the verifier draws one seed of the schedule, from the
seed space `C`. -/
abbrev batchSeedSpec (C : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge C OracleProtocolSpec.done

/-- **The batching stage.** The verifier draws the seed `ρ` of the schedule `B` and combines the
first `t` pending claims with the coefficients `B.coeffs ρ`. A missing claim, when the list is
shorter than `t`, is the zero claim. -/
def batchSeed {O : OracleBundle} {W : Type} {C : Type} {t : ℕ} (B : BatchSchedule F C t) :
    Choreo.OracleScript (List (LinearClaim F n)) O (LinearClaim F n) O (batchSeedSpec C) W W :=
  protocol
    input cls, oracles o
    verifier sends challenge ρ : C
    output LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth cls i), oracles o

/-- On the seed `ρ`, the batching stage makes no check and outputs the combination of the pending
claims with the coefficients of the seed. -/
@[simp]
theorem eval_batchSeed {O : OracleBundle} {W : Type} {C : Type} {t : ℕ} (B : BatchSchedule F C t)
    (cls : List (LinearClaim F n)) (o : O.Data) (ρ : C) :
    (batchSeed (n := n) (O := O) (W := W) B cls).eval o ⟨ρ, ⟨⟩⟩ =
      ([], LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth cls i), o) :=
  rfl

/-- Combining true claims preserves truth even when the list needs zero padding. -/
theorem AllHold.combine_nth {cls : List (LinearClaim F n)} {m : Fin (2 ^ n) → F}
    (h : AllHold cls m) {t : ℕ} (γ : Fin t → F) :
    (LinearClaim.combine γ (fun i => LinearClaim.nth cls i)).Holds m := by
  apply LinearClaim.holds_combine
  intro i
  unfold LinearClaim.nth
  by_cases hi : i.val < cls.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact LinearClaim.zero_holds m

/-- **Perfect completeness of `batchSeed`.** If the pending claims hold on the message, then the
combined claim holds on it, at every seed. The invariant `inv` on the oracle data and the message
passes through. -/
theorem batchSeed_perfectlyComplete {O : OracleBundle} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t) (inv : O.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (batchSeed (n := n) (O := O) (W := Fin (2 ^ n) → F) B)
      {x | AllHold x.1.1 x.2 ∧ inv x.1.2 x.2} {x | x.1.1.Holds x.2 ∧ inv x.1.2 x.2} := by
  rintro ⟨cls, o⟩ m ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, batchSeed, withInputOracles, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨ρ, -, rfl⟩ := hobs
  exact ⟨rfl, AllHold.combine_nth hcls (B.coeffs ρ), hi⟩

end Whir
