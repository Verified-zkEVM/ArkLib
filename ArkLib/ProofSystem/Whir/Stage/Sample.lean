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
* `positions O` draws a challenge of a position sampler and outputs the positions of its
  ordered list.
* `batchSeed B` draws the seed of a batching schedule and combines its `t` pending claims into
  one claim. Two statement maps supply the indexed family to `batchSeed`. `batchSeedOfList B`
  checks that the list has at most `t` claims and pads shorter lists with zero claims.
  `batchSeedFor B cls` uses `cls.get` at the actual length.

The pending claims are a `List (LinearClaim F n)` on the message of `n` bits. An out-of-domain
sample adds claims at its answers, and the batching stage combines them.

## Main definitions

* `Whir.oodClaims`, `Whir.oodBlockClaims`: the claims of one answer, and of a block of answers.
  The honest answer `Whir.oodAnswer` is in `ArkLib/ProofSystem/Whir/OutOfDomainSample.lean`.
* `Whir.oodBlock`, `Whir.oodStep`, `Whir.oodSeq`: the out-of-domain stages.
* `Whir.PositionOrder S`: an ordering of the multiset of positions of a sampler.
* `Whir.positions`: the position stage.
* `Whir.oodSeqClaims`: the claims that a transcript of `oodSeq` appends.
* `Whir.batchSeed`, `Whir.batchSeedOfList`, `Whir.batchSeedFor`: the batching stage on `t`
  claims, on a list with an arity check, and on a list with the schedule of its length.

## Main statements

* `Whir.eval_oodBlock`, `Whir.eval_oodStep`, `Whir.eval_oodSeq`, `Whir.eval_positions`,
  `Whir.eval_batchSeed`, `Whir.eval_batchSeedOfList`, `Whir.eval_batchSeedFor`: the checks and
  outputs of each stage on a transcript.
* `Whir.oodBlock_perfectlyComplete`, `Whir.oodStep_perfectlyComplete`,
  `Whir.oodSeq_perfectlyComplete`: honest answers give claims that hold.
* `Whir.positions_perfectlyComplete`: the output positions are the ordered sample of a challenge.
* `Whir.batchSeed_perfectlyComplete`, `Whir.batchSeedOfList_perfectlyComplete`,
  `Whir.batchSeedFor_perfectlyComplete`: the combination of claims that hold is a claim that
  holds.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {n : ℕ} {Chal Idx : Type}

/-! ## Out-of-domain samples -/

/-- The claims of one out-of-domain answer: for each position `a` of the answer indices `idx`, the
weight `P.weights z (idx a)` with the announced value `ans a`. -/
def oodClaims (P : OutOfDomainSample F n Chal Idx) (idx : List Idx) (z : Chal)
    (ans : Fin idx.length → F) : List (LinearClaim F n) :=
  List.ofFn fun a => ⟨P.weights z (idx.get a), ans a⟩

/-- The claims of a block of `s` answers, in the order of the challenges. -/
def oodBlockClaims (P : OutOfDomainSample F n Chal Idx) (s : ℕ) (idx : List Idx)
    (z : Fin s → Chal) (ans : Fin s → Fin idx.length → F) : List (LinearClaim F n) :=
  (List.finRange s).flatMap fun i => oodClaims P idx (z i) (ans i)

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
still hold after the honest answers are added. The output retains the invariant
on the initial statement, oracle data and message. -/
theorem oodBlock_perfectlyComplete {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx)
    (s : ℕ) (idx : List Idx)
    (inv : List (LinearClaim F n) → B.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (oodBlock (B := B) P s idx)
      {x | AllHold x.1.1 x.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | AllHold x.1.1 x.2 ∧ ∃ cls, inv cls x.1.2 x.2 ∧ cls <+: x.1.1 ∧
        x.1.1.length = cls.length + s * idx.length} := by
  rintro ⟨cls, o⟩ m ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, oodBlock, withInputOracles, jointRunAux_challenge, jointRunAux_send,
    liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨z, -, rfl⟩ := hobs
  refine ⟨rfl, (allHold_append _ _ _).mpr ⟨hcls, ?_⟩, cls, hi, ⟨_, rfl⟩, ?_⟩
  case refine_2 => simp [oodBlockClaims, oodClaims, List.map_const']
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

/-- The claims that the first `s` steps of a transcript append, and the rest of the transcript. The
transcript is one of `s` steps followed by the protocol `q`. The recursion peels the last of the
`s` steps, because `repeatProtocolSpec` puts the last round in front of the tail first. -/
def oodSeqRun (P : OutOfDomainSample F n Chal Idx) (idx : List Idx) :
    (s : ℕ) → (q : OracleProtocolSpec) →
      OracleTranscript (Choreo.repeatProtocolSpec (fun _ => oodStepSpec F Chal idx.length) s q) →
        List (LinearClaim F n) × OracleTranscript q
  | 0, _, tr => ([], tr)
  | s + 1, q, tr =>
    let r := oodSeqRun P idx s (FreeM.append (oodStepSpec F Chal idx.length) fun _ => q) tr
    (r.1 ++ oodClaims P idx r.2.1 r.2.2.1, r.2.2.2)

/-- The claims that a transcript of `s` steps of `oodSeq` appends, in the order of the steps. -/
def oodSeqClaims (P : OutOfDomainSample F n Chal Idx) (idx : List Idx) (s : ℕ)
    (tr : OracleTranscript (oodSeqSpec F Chal s idx.length)) : List (LinearClaim F n) :=
  (oodSeqRun P idx s OracleProtocolSpec.done tr).1

/-- A transcript of no steps appends no claims. -/
@[simp]
theorem oodSeqClaims_zero (P : OutOfDomainSample F n Chal Idx) (idx : List Idx)
    (tr : OracleTranscript (oodSeqSpec F Chal 0 idx.length)) :
    oodSeqClaims P idx 0 tr = [] :=
  rfl

/-- The claims of `s + 1` steps are the claims of the first `s` steps and then the claims of the
last step. The last step is read from the rest of the transcript of the first `s` steps. -/
theorem oodSeqClaims_succ (P : OutOfDomainSample F n Chal Idx) (idx : List Idx) (s : ℕ)
    (tr : OracleTranscript (oodSeqSpec F Chal (s + 1) idx.length)) :
    oodSeqClaims P idx (s + 1) tr =
      let r := oodSeqRun P idx s
        (FreeM.append (oodStepSpec F Chal idx.length) fun _ => OracleProtocolSpec.done) tr
      r.1 ++ oodClaims P idx r.2.1 r.2.2.1 :=
  rfl

/-- The loop of out-of-domain steps in front of any tail: the claims of the steps join the
statement that the tail receives, and the rest of the transcript is the tail's. -/
private theorem eval_repeatUp_oodStep {B Out : OracleBundle} (P : OutOfDomainSample F n Chal Idx)
    (idx : List Idx) {R StmtOut : Type} (s : ℕ) {q : OracleProtocolSpec}
    (tail : List (LinearClaim F n) →
      Choreo .oracle (.base B) Out (Fin (2 ^ n) → F) R StmtOut q)
    (cls : List (LinearClaim F n)) (o : B.Data)
    (tr : OracleTranscript
      (Choreo.repeatProtocolSpec (fun _ => oodStepSpec F Chal idx.length) s q)) :
    (Choreo.repeatUp (T := fun _ => List (LinearClaim F n)) (B := fun _ => B)
      (W := fun _ => Fin (2 ^ n) → F) (p := fun _ => oodStepSpec F Chal idx.length) s
      (fun _ => oodStep P idx) tail cls).eval o tr =
      let r := oodSeqRun P idx s q tr
      (tail (cls ++ r.1)).eval o r.2 := by
  induction s generalizing q tail cls with
  | zero => simp [oodSeqRun, Choreo.repeatUp]
  | succ s ih =>
    refine (ih (fun x => (oodStep P idx x).bind tail) cls tr).trans ?_
    simp only [oodSeqRun]
    generalize oodSeqRun P idx s _ tr = r
    obtain ⟨cl, z, ans, rest⟩ := r
    refine (Choreo.eval_bind (oodStep P idx (cls ++ cl)) tail o ⟨z, ⟨ans, ⟨⟩⟩⟩ rest).trans ?_
    rw [eval_oodStep (B := B) P idx (cls ++ cl) o z ans, List.append_assoc]
    rfl

/-- On every transcript, `oodSeq` makes no check, appends the claims of the steps in order to the
pending claims, and passes the oracle data on. -/
theorem eval_oodSeq {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx) (s : ℕ)
    (idx : List Idx) (cls : List (LinearClaim F n)) (o : B.Data)
    (tr : OracleTranscript (oodSeqSpec F Chal s idx.length)) :
    (oodSeq (B := B) P s idx cls).eval o tr = ([], cls ++ oodSeqClaims P idx s tr, o) :=
  eval_repeatUp_oodStep P idx s _ cls o tr

/-- **Perfect completeness of `oodStep`.** If the pending claims hold on the message, then they
still hold after the honest answer of the step is added. The invariant `inv` on the oracle data
and the message passes through. -/
theorem oodStep_perfectlyComplete {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx)
    (idx : List Idx)
    (inv : List (LinearClaim F n) → B.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (oodStep (B := B) P idx)
      {x | AllHold x.1.1 x.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | AllHold x.1.1 x.2 ∧ ∃ cls, inv cls x.1.2 x.2 ∧ cls <+: x.1.1 ∧
        x.1.1.length = cls.length + idx.length} := by
  rintro ⟨cls, o⟩ m ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, oodStep, withInputOracles, jointRunAux_challenge, jointRunAux_send,
    liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨z, -, rfl⟩ := hobs
  refine ⟨rfl, (allHold_append _ _ _).mpr ⟨hcls, allHold_oodClaims P idx z m⟩,
    cls, hi, ⟨_, rfl⟩, ?_⟩
  simp [oodClaims]

/-- **Perfect completeness of `oodSeq`.** If the pending claims hold on the message, then they
still hold after the honest answers of every step are added. The output retains the invariant
on the initial statement, oracle data and message. -/
theorem oodSeq_perfectlyComplete {B : OracleBundle} (P : OutOfDomainSample F n Chal Idx)
    (s : ℕ) (idx : List Idx)
    (inv : List (LinearClaim F n) → B.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (oodSeq (B := B) P s idx)
      {x | AllHold x.1.1 x.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | AllHold x.1.1 x.2 ∧ ∃ cls, inv cls x.1.2 x.2 ∧ cls <+: x.1.1 ∧
        x.1.1.length = cls.length + s * idx.length} := by
  let prior (i : ℕ) (ys : List (LinearClaim F n)) (o : B.Data) (m : Fin (2 ^ n) → F) :=
    ∃ cls, inv cls o m ∧ cls <+: ys ∧ ys.length = cls.length + i * idx.length
  rintro ⟨cls, o⟩ m ⟨hcls, hi⟩
  unfold oodSeq
  refine PerfectlyComplete.repeatUp (m := .oracle) (T := fun _ => List (LinearClaim F n))
    (B := fun _ => B) (W := fun _ => Fin (2 ^ n) → F)
    (p := fun _ => oodStepSpec F Chal idx.length) s
    (fun i => {x | AllHold x.1.1 x.2 ∧ prior i x.1.1 x.1.2 x.2}) ?_ ?_
    (cls, o) m ⟨hcls, cls, hi, List.prefix_refl _, by simp⟩
  · intro i x w hin obs hobs
    obtain ⟨hok, hall, ys, ⟨zs, hz, hp, hl⟩, hp', hl'⟩ :=
      oodStep_perfectlyComplete (B := B) P idx (prior i) x w hin obs hobs
    refine ⟨hok, hall, zs, hz, hp.trans hp', ?_⟩
    rw [hl', hl, Nat.succ_mul, Nat.add_assoc]
  · intro stmt w hin obs hobs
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
data and the prover's state. The output positions are the ordered sample `O.order ch` of some
challenge `ch`. As a multiset they are then `S.sample ch`, by `O.sample_eq`. -/
theorem positions_perfectlyComplete {X : Type} {B : OracleBundle} {W : Type} {ι C : Type}
    {S : PositionSampler ι C} (O : PositionOrder S) (inv : X → B.Data → W → Prop) :
    Choreo.PerfectlyComplete (positions (B := B) (W := W) O)
      {x | inv x.1.1 x.1.2 x.2}
      {x | inv x.1.1.1 x.1.2 x.2 ∧ ∃ ch, x.1.1.2 = O.order ch} := by
  rintro ⟨x, o⟩ w hi obs hobs
  simp only [jointRun, positions, withInputOracles, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨ch, -, rfl⟩ := hobs
  exact ⟨rfl, hi, ch, rfl⟩

/-! ## Batching -/

/-- **The protocol spec of `batchSeed`**: the verifier draws one seed of the schedule, from the
seed space `C`. -/
abbrev batchSeedSpec (C : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge C OracleProtocolSpec.done

/-- **The batching stage.** The input is exactly `t` pending claims, one for each coefficient of
the schedule `B`. The verifier draws the seed `ρ` and combines all the claims with the
coefficients `B.coeffs ρ`. No claim is dropped, because the arity of the input is the arity of the
schedule. -/
def batchSeed {O : OracleBundle} {W : Type} {C : Type} {t : ℕ} (B : BatchSchedule F C t) :
    Choreo.OracleScript (Fin t → LinearClaim F n) O (LinearClaim F n) O (batchSeedSpec C) W W :=
  protocol
    input cls, oracles o
    verifier sends challenge ρ : C
    output LinearClaim.combine (B.coeffs ρ) cls, oracles o

/-- On the seed `ρ`, the batching stage makes no check and outputs the combination of the pending
claims with the coefficients of the seed. -/
@[simp]
theorem eval_batchSeed {O : OracleBundle} {W : Type} {C : Type} {t : ℕ} (B : BatchSchedule F C t)
    (cls : Fin t → LinearClaim F n) (o : O.Data) (ρ : C) :
    (batchSeed (n := n) (O := O) (W := W) B cls).eval o ⟨ρ, ⟨⟩⟩ =
      ([], LinearClaim.combine (B.coeffs ρ) cls, o) :=
  rfl

/-- **Perfect completeness of `batchSeed`.** If every pending claim holds on the message, then the
combined claim holds on it, at every seed. The output retains the invariant
on the initial statement, oracle data and message. -/
theorem batchSeed_perfectlyComplete {O : OracleBundle} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t)
    (inv : (Fin t → LinearClaim F n) → O.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (batchSeed (n := n) (O := O) (W := Fin (2 ^ n) → F) B)
      {x | (∀ i, (x.1.1 i).Holds x.2) ∧ inv x.1.1 x.1.2 x.2}
      {x | x.1.1.Holds x.2 ∧ ∃ cls, inv cls x.1.2 x.2} := by
  rintro ⟨cls, o⟩ m ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, batchSeed, withInputOracles, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨ρ, -, rfl⟩ := hobs
  exact ⟨rfl, LinearClaim.holds_combine _ _ _ hcls, cls, hi⟩

/-- **Batch a list of claims.** The verifier rejects lists longer than the schedule's arity.
For shorter lists, `LinearClaim.nth` supplies zero claims at the unused indices. -/
def batchSeedOfList {O : OracleBundle} {W : Type} {C : Type} {t : ℕ} (B : BatchSchedule F C t) :
    Choreo.OracleScript (List (LinearClaim F n)) O (LinearClaim F n) O (batchSeedSpec C) W W :=
  protocol
    input cls
    verifier checks "batch arity" : cls.length ≤ t
    run fun _ => batchSeed B fun i => LinearClaim.nth cls i

/-- The verifier logs the arity check before combining the indexed claims at seed `ρ`. -/
@[simp]
theorem eval_batchSeedOfList {O : OracleBundle} {W : Type} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t) (cls : List (LinearClaim F n)) (o : O.Data) (ρ : C) :
    (batchSeedOfList (n := n) (O := O) (W := W) B cls).eval o ⟨ρ, ⟨⟩⟩ =
      ([⟨"batch arity", decide (cls.length ≤ t)⟩],
        LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth cls i), o) := by
  rw [batchSeedOfList, eval_check, eval_batchSeed]

private theorem AllHold.nth {cls : List (LinearClaim F n)} {m : Fin (2 ^ n) → F}
    (h : AllHold cls m) (i : ℕ) : (LinearClaim.nth cls i).Holds m := by
  unfold LinearClaim.nth
  by_cases hi : i < cls.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact LinearClaim.zero_holds m

/-- Combining true claims preserves truth even when the list needs zero padding. -/
theorem AllHold.combine_nth {cls : List (LinearClaim F n)} {m : Fin (2 ^ n) → F}
    (h : AllHold cls m) {t : ℕ} (γ : Fin t → F) :
    (LinearClaim.combine γ (fun i => LinearClaim.nth cls i)).Holds m := by
  exact LinearClaim.holds_combine _ _ _ fun i => h.nth i

/-- **Perfect completeness of `batchSeedOfList`.** If the list fits and every claim holds, the
verifier accepts and the combined claim holds at every seed. The output retains the invariant
on the original list, oracle data and message. -/
theorem batchSeedOfList_perfectlyComplete {O : OracleBundle} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t)
    (inv : List (LinearClaim F n) → O.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (batchSeedOfList (n := n) (O := O) (W := Fin (2 ^ n) → F) B)
      {x | x.1.1.length ≤ t ∧ AllHold x.1.1 x.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | x.1.1.Holds x.2 ∧ ∃ cls, inv cls x.1.2 x.2} := by
  rintro ⟨cls, o⟩ m ⟨hlen, hcls, hi⟩ obs hobs
  simp only [jointRun, batchSeedOfList, jointRunAux_check, decide_eq_true hlen] at hobs
  obtain ⟨hacc, hcomb, _, hinv⟩ :=
    batchSeed_perfectlyComplete (O := O) B (fun _ => inv cls)
      ((fun i => LinearClaim.nth cls i), o) m ⟨fun i => hcls.nth i, hi⟩ obs hobs
  exact ⟨hacc, hcomb, cls, hinv⟩

/-- **The batching stage for a given list of claims.** The statement is `Unit`. The stage selects
the schedule `B cls.length` for the length of `cls` before it builds the script, so the protocol
spec is `batchSeedSpec (C cls.length)`, and combines every claim of `cls`. -/
def batchSeedFor {O : OracleBundle} {W : Type} {C : ℕ → Type}
    (B : ∀ t, BatchSchedule F (C t) t) (cls : List (LinearClaim F n)) :
    Choreo.OracleScript Unit O (LinearClaim F n) O (batchSeedSpec (C cls.length)) W W :=
  protocol
    input _u
    run fun _ => batchSeed (B cls.length) cls.get

/-- On the seed `ρ`, `batchSeedFor` makes no check and combines all claims of the list. -/
@[simp]
theorem eval_batchSeedFor {O : OracleBundle} {W : Type} {C : ℕ → Type}
    (B : ∀ t, BatchSchedule F (C t) t) (cls : List (LinearClaim F n)) (o : O.Data)
    (ρ : C cls.length) :
    (batchSeedFor (O := O) (W := W) B cls ()).eval o ⟨ρ, ⟨⟩⟩ =
      ([], LinearClaim.combine ((B cls.length).coeffs ρ) cls.get, o) :=
  eval_batchSeed (O := O) (W := W) (B cls.length) cls.get o ρ

/-- **Perfect completeness of `batchSeedFor`.** If every claim of the list holds on the message,
the combined claim holds on it, at every seed. The output retains the invariant
on the initial statement, oracle data and message. -/
theorem batchSeedFor_perfectlyComplete {O : OracleBundle} {C : ℕ → Type}
    (B : ∀ t, BatchSchedule F (C t) t) (cls : List (LinearClaim F n))
    (inv : Unit → O.Data → (Fin (2 ^ n) → F) → Prop) :
    Choreo.PerfectlyComplete (batchSeedFor (O := O) (W := Fin (2 ^ n) → F) B cls)
      {x | AllHold cls x.2 ∧ inv x.1.1 x.1.2 x.2} {x | x.1.1.Holds x.2 ∧ inv () x.1.2 x.2} := by
  rintro ⟨u, o⟩ m ⟨hcls, hi⟩ obs hobs
  obtain ⟨hacc, hcomb, _, hinv⟩ :=
    batchSeed_perfectlyComplete (O := O) (B cls.length) (fun _ => inv ())
      (cls.get, o) m ⟨fun i => hcls _ (List.get_mem _ i), hi⟩ obs hobs
  exact ⟨hacc, hcomb, hinv⟩

end Whir
