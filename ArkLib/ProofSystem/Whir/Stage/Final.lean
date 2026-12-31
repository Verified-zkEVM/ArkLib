/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Sumcheck.CodecLoop
public import ArkLib.ProofSystem.Whir.Stage.Sample

/-!
# The closing stages of WHIR

The last level of WHIR ends differently from the others. The prover sends its final message in the
clear, the verifier checks the pending claims against it, the remaining variables are handled by a
Sum-check, and a final claim on the message is evaluated or handed to the caller.

* `finalMessage` sends the message of `c` bits in the clear.
* `finalCheck` checks every pending claim on the message, one by one. `finalCheckBatched B` draws
  a batching seed and checks the combination of exactly `t` claims, one for each coefficient of the
  schedule `B`. `finalCheckBatchedOfList B` rejects lists longer than `t` and pads shorter lists
  with zero claims. `finalCheckBatchedFor B cls` takes the schedule `B cls.length` for the length of
  `cls`, so no claim is dropped or padded.
* `tail S D C n W` is the Sum-check loop `Sumcheck.Summand.sumcheckWith` of the summand `S` with
  the codec `C`, under another name. The codecs are those of D21
  (`docs/design/interaction-rebuild/D21-sumcheck-codecs.md`).
* `terminal mode` ends with a final claim on the message. In the direct mode the verifier computes
  the weighted sum itself. In the deferred mode the stage is the identity script: the verifier
  makes no check, and the caller evaluates the weight of the claim in the output statement.

## Main definitions

* `Whir.LinearClaim.evalHolds` checks a claim through its weight evaluator.
* `Whir.finalMessage`: the prover sends its message.
* `Whir.finalCheck`, `Whir.finalCheckBatched`, `Whir.finalCheckBatchedOfList`,
  `Whir.finalCheckBatchedFor`: the verifier checks the pending claims on the message.
* `Whir.tail`: the Sum-check tail.
* `Whir.TerminalMode`, `Whir.terminal`: the final claim, checked or returned.

## Main statements

* `Whir.LinearClaim.evalHolds_iff` relates the verifier check to the claim relation.
* `Whir.eval_terminal_direct`, `Whir.eval_terminal_deferred`: the direct mode checks the final
  claim, and the deferred mode makes no check.
* `Whir.finalMessage_perfectlyComplete`, `Whir.finalCheck_perfectlyComplete`,
  `Whir.finalCheckBatched_perfectlyComplete`, `Whir.finalCheckBatchedOfList_perfectlyComplete`,
  `Whir.finalCheckBatchedFor_perfectlyComplete`, `Whir.terminal_perfectlyComplete`: honest runs
  accept.
* `Whir.tail_eq_sumcheckWith`: the tail is the Sum-check loop, by definition.
* `Whir.tail_perfectlyComplete`: the tail is perfectly complete when the codec is lawful.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {c : ℕ}

/-! ## The final message -/

/-- **The protocol spec of `finalMessage`**: the prover sends its message in the clear. -/
abbrev finalMessageSpec (F : Type) (c : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin (2 ^ c) → F) fun _ => OracleProtocolSpec.done

/-- **The final message.** The prover sends its message of `c` bits in the clear. The statement
grows by the message, and the oracles pass through. -/
def finalMessage {X : Type} {B : OracleBundle} :
    Choreo.OracleScript X B (X × (Fin (2 ^ c) → F)) B (finalMessageSpec F c)
      (Fin (2 ^ c) → F) (Fin (2 ^ c) → F) :=
  protocol
    input x, oracles o, witness m
    prover sends msg : Fin (2 ^ c) → F := m
    output (x, msg), oracles o

omit [Field F] in
/-- On the message `msg`, `finalMessage` makes no check and outputs the statement with the
message. -/
@[simp]
theorem eval_finalMessage {X : Type} {B : OracleBundle} (x : X) (o : B.Data)
    (msg : Fin (2 ^ c) → F) :
    (finalMessage (c := c) (F := F) (B := B) x).eval o ⟨msg, ⟨⟩⟩ = ([], (x, msg), o) :=
  rfl

omit [Field F] in
/-- **Perfect completeness of `finalMessage`**, for every invariant `inv` of the statement, the
oracle data and the message. The sent message is the prover's message. -/
theorem finalMessage_perfectlyComplete {X : Type} {B : OracleBundle}
    (inv : X → B.Data → (Fin (2 ^ c) → F) → Prop) :
    Choreo.PerfectlyComplete (finalMessage (c := c) (F := F) (B := B) (X := X))
      {x | inv x.1.1 x.1.2 x.2} {x | inv x.1.1.1 x.1.2 x.2 ∧ x.1.1.2 = x.2} := by
  rintro ⟨x, o⟩ m hin obs hobs
  simp only [jointRun, finalMessage, withInputOracles, jointRunAux_send, liftUnif_pure,
    pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_pure_iff] at hobs
  subst obs
  exact ⟨rfl, hin, rfl⟩

/-! ## The final checks -/

/-- The verifier computes the inner product through the weight evaluator. -/
abbrev LinearClaim.evalHolds (cl : LinearClaim F c) (msg : Fin (2 ^ c) → F) : Prop :=
  cl.weight.evalInner msg = cl.value

/-- The evaluator check accepts exactly the claims that hold on the message. -/
theorem LinearClaim.evalHolds_iff (cl : LinearClaim F c) (msg : Fin (2 ^ c) → F) :
    cl.evalHolds msg ↔ cl.Holds msg := by
  rw [evalHolds, EvaluableWeight.evalInner_eq, Holds]

private theorem decide_evalHolds [DecidableEq F] (cl : LinearClaim F c) (msg : Fin (2 ^ c) → F) :
    decide (cl.evalHolds msg) = decide (cl.Holds msg) :=
  decide_eq_decide.mpr (cl.evalHolds_iff msg)

private theorem decide_evalAll [DecidableEq F] (cls : List (LinearClaim F c))
    (msg : Fin (2 ^ c) → F) :
    decide (∀ cl ∈ cls, cl.evalHolds msg) = decide (AllHold cls msg) := by
  apply decide_eq_decide.mpr
  simp only [LinearClaim.evalHolds_iff, AllHold]

/-- **The protocol spec of the closing checks that draw no challenge.** -/
abbrev finalCheckSpec : OracleProtocolSpec :=
  OracleProtocolSpec.done

/-- **The final check, claim by claim.** The verifier checks that every pending claim holds on the
message that the prover sent. The output is the message. -/
def finalCheck [DecidableEq F] {B : OracleBundle} {W : Type} :
    Choreo.OracleScript (List (LinearClaim F c) × (Fin (2 ^ c) → F)) B (Fin (2 ^ c) → F) B
      finalCheckSpec W W :=
  protocol
    input (cls, msg), oracles o
    verifier checks "final claims" : ∀ cl ∈ cls, cl.evalHolds msg
    output msg, oracles o

/-- `finalCheck` makes one check, that every pending claim holds on the message, and outputs the
message. -/
@[simp]
theorem eval_finalCheck [DecidableEq F] {B : OracleBundle} {W : Type}
    (cls : List (LinearClaim F c)) (msg : Fin (2 ^ c) → F) (o : B.Data) :
    (finalCheck (B := B) (W := W) (cls, msg)).eval o ⟨⟩ =
      ([⟨"final claims", decide (AllHold cls msg)⟩], msg, o) := by
  rw [← decide_evalAll]
  rfl

/-- **Perfect completeness of `finalCheck`.** If every pending claim holds on the message that the
prover sent, the check passes. The invariant may depend on the pending claims.
The output relation remembers that some claims satisfied it with the returned message. -/
theorem finalCheck_perfectlyComplete [DecidableEq F] {B : OracleBundle} {W : Type}
    (inv : (List (LinearClaim F c) × (Fin (2 ^ c) → F)) → B.Data → W → Prop) :
    Choreo.PerfectlyComplete (finalCheck (c := c) (F := F) (B := B) (W := W))
      {x | AllHold x.1.1.1 x.1.1.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | ∃ cls, inv (cls, x.1.1) x.1.2 x.2} := by
  rintro ⟨⟨cls, msg⟩, o⟩ w ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, finalCheck, withInputOracles, jointRunAux_finish,
    mem_support_pure_iff] at hobs
  subst obs
  exact ⟨by rw [decide_evalAll, decide_eq_true hcls]; rfl, cls, hi⟩

/-- **The final check with a batching seed.** The input is exactly `t` pending claims, one for each
coefficient of the schedule `B`, and the message. The verifier draws the seed `ρ` and checks that
the combination of all the claims with the coefficients `B.coeffs ρ` holds on the message. The
output is the message. -/
def finalCheckBatched [DecidableEq F] {O : OracleBundle} {W : Type} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t) :
    Choreo.OracleScript ((Fin t → LinearClaim F c) × (Fin (2 ^ c) → F)) O (Fin (2 ^ c) → F) O
      (batchSeedSpec C) W W :=
  protocol
    input (cls, msg), oracles o
    verifier sends challenge ρ : C
    verifier checks "combined claim" : (LinearClaim.combine (B.coeffs ρ) cls).evalHolds msg
    output msg, oracles o

/-- On the seed `ρ`, `finalCheckBatched` makes one check, that the combined claim holds on the
message, and outputs the message. -/
@[simp]
theorem eval_finalCheckBatched [DecidableEq F] {O : OracleBundle} {W : Type} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t) (cls : Fin t → LinearClaim F c) (msg : Fin (2 ^ c) → F)
    (o : O.Data) (ρ : C) :
    (finalCheckBatched (O := O) (W := W) B (cls, msg)).eval o ⟨ρ, ⟨⟩⟩ =
      ([⟨"combined claim", decide ((LinearClaim.combine (B.coeffs ρ) cls).Holds msg)⟩],
        msg, o) := by
  rw [← decide_evalHolds]
  rfl

/-- **Perfect completeness of `finalCheckBatched`.** If every one of the `t` claims holds on the
message, the combined check passes at every seed. The invariant may depend on the pending claims.
The output relation remembers that some claims satisfied it with the returned message. -/
theorem finalCheckBatched_perfectlyComplete [DecidableEq F] {O : OracleBundle} {W : Type}
    {C : Type} {t : ℕ} (B : BatchSchedule F C t)
    (inv : ((Fin t → LinearClaim F c) × (Fin (2 ^ c) → F)) → O.Data → W → Prop) :
    Choreo.PerfectlyComplete (finalCheckBatched (c := c) (O := O) (W := W) B)
      {x | (∀ i, (x.1.1.1 i).Holds x.1.1.2) ∧ inv x.1.1 x.1.2 x.2}
      {x | ∃ cls, inv (cls, x.1.1) x.1.2 x.2} := by
  rintro ⟨⟨cls, msg⟩, o⟩ w ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, finalCheckBatched, withInputOracles,
    jointRunAux_challenge,
    jointRunAux_finish, simulateQ_pure, pure_bind, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨ρ, -, rfl⟩ := hobs
  exact ⟨by rw [decide_evalHolds, decide_eq_true (LinearClaim.holds_combine _ _ _ hcls)]; rfl,
    cls, hi⟩

/-- **The batched final check on a list of claims.** The verifier first checks that the list
fits the schedule. It then runs `finalCheckBatched` with zero claims past the end of the list.
An oversized list fails the arity check at every seed. -/
def finalCheckBatchedOfList [DecidableEq F] {O : OracleBundle} {W : Type} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t) :
    Choreo.OracleScript (List (LinearClaim F c) × (Fin (2 ^ c) → F)) O (Fin (2 ^ c) → F) O
      (batchSeedSpec C) W W :=
  protocol
    input (cls, msg)
    verifier checks "final arity" : cls.length ≤ t
    run fun _ => finalCheckBatched B ((fun i => LinearClaim.nth cls i), msg)

/-- The verifier logs the arity check before the combined claim check and outputs the message. -/
@[simp]
theorem eval_finalCheckBatchedOfList [DecidableEq F] {O : OracleBundle} {W : Type} {C : Type}
    {t : ℕ} (B : BatchSchedule F C t) (cls : List (LinearClaim F c))
    (msg : Fin (2 ^ c) → F) (o : O.Data) (ρ : C) :
    (finalCheckBatchedOfList (O := O) (W := W) B (cls, msg)).eval o ⟨ρ, ⟨⟩⟩ =
      ([⟨"final arity", decide (cls.length ≤ t)⟩,
        ⟨"combined claim", decide ((LinearClaim.combine (B.coeffs ρ)
          (fun i => LinearClaim.nth cls i)).Holds msg)⟩], msg, o) := by
  rw [← decide_evalHolds]
  rfl

/-- **Perfect completeness of `finalCheckBatchedOfList`.** If the claims fit the schedule and
all hold on the message, both checks pass at every seed. The invariant may depend on the pending
claims. The output relation remembers that some claims satisfied it with the returned message. -/
theorem finalCheckBatchedOfList_perfectlyComplete [DecidableEq F] {O : OracleBundle} {W : Type}
    {C : Type} {t : ℕ} (B : BatchSchedule F C t)
    (inv : (List (LinearClaim F c) × (Fin (2 ^ c) → F)) → O.Data → W → Prop) :
    Choreo.PerfectlyComplete (finalCheckBatchedOfList (c := c) (O := O) (W := W) B)
      {x | x.1.1.1.length ≤ t ∧ AllHold x.1.1.1 x.1.1.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | ∃ cls, inv (cls, x.1.1) x.1.2 x.2} := by
  rintro ⟨⟨cls, msg⟩, o⟩ w ⟨hlen, hcls, hi⟩ obs hobs
  simp only [jointRun, finalCheckBatchedOfList, jointRunAux_check, decide_eq_true hlen,
    Bool.and_true, finalCheckBatched, withInputOracles, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨ρ, -, rfl⟩ := hobs
  exact ⟨by rw [decide_evalHolds, decide_eq_true (AllHold.combine_nth hcls (B.coeffs ρ))]; rfl,
    cls, hi⟩

/-- **The batched final check for a given list of claims.** The input is the message. The check
selects the schedule `B cls.length` for the length of `cls` before it builds the script, so the
protocol spec is `batchSeedSpec (C cls.length)`, and the combination uses every claim of `cls`. -/
def finalCheckBatchedFor [DecidableEq F] {O : OracleBundle} {W : Type} {C : ℕ → Type}
    (B : ∀ t, BatchSchedule F (C t) t) (cls : List (LinearClaim F c)) :
    Choreo.OracleScript (Fin (2 ^ c) → F) O (Fin (2 ^ c) → F) O
      (batchSeedSpec (C cls.length)) W W :=
  protocol
    input msg
    run fun _ => finalCheckBatched (B cls.length) (cls.get, msg)

/-- On the seed `ρ`, `finalCheckBatchedFor` makes one check, that the combined claim of all the
claims of the list holds on the message, and outputs the message. -/
@[simp]
theorem eval_finalCheckBatchedFor [DecidableEq F] {O : OracleBundle} {W : Type} {C : ℕ → Type}
    (B : ∀ t, BatchSchedule F (C t) t) (cls : List (LinearClaim F c)) (msg : Fin (2 ^ c) → F)
    (o : O.Data) (ρ : C cls.length) :
    (finalCheckBatchedFor (O := O) (W := W) B cls msg).eval o ⟨ρ, ⟨⟩⟩ =
      ([⟨"combined claim", decide ((LinearClaim.combine ((B cls.length).coeffs ρ)
        cls.get).Holds msg)⟩], msg, o) := by
  rw [← decide_evalHolds]
  rfl

/-- **Perfect completeness of `finalCheckBatchedFor`.** If every claim of the list holds on the
message, the combined check passes at every seed. The invariant `inv` on the message, the oracle
data and the prover's state passes through. -/
theorem finalCheckBatchedFor_perfectlyComplete [DecidableEq F] {O : OracleBundle} {W : Type}
    {C : ℕ → Type} (B : ∀ t, BatchSchedule F (C t) t) (cls : List (LinearClaim F c))
    (inv : (Fin (2 ^ c) → F) → O.Data → W → Prop) :
    Choreo.PerfectlyComplete (finalCheckBatchedFor (c := c) (O := O) (W := W) B cls)
      {x | AllHold cls x.1.1 ∧ inv x.1.1 x.1.2 x.2} {x | inv x.1.1 x.1.2 x.2} := by
  rintro ⟨msg, o⟩ w ⟨hcls, hi⟩ obs hobs
  simp only [jointRun, finalCheckBatchedFor, finalCheckBatched, withInputOracles,
    jointRunAux_challenge,
    jointRunAux_finish, simulateQ_pure, pure_bind, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨ρ, -, rfl⟩ := hobs
  exact ⟨by
    rw [decide_evalHolds,
      decide_eq_true (LinearClaim.holds_combine _ _ _ fun i => hcls _ (List.get_mem _ i))]
    rfl, hi⟩

/-! ## The Sum-check tail -/

section Tail

open Sumcheck

variable {R : Type} [CommSemiring R] [DecidableEq R] [Nontrivial R] {deg d : ℕ}

/-- **The Sum-check tail.** It is the Sum-check loop `Summand.sumcheckWith` under another name:
the loop of the summand `S` over the grid `D`, with every round polynomial sent through the codec
`C`, handles the remaining `n` variables of the claim. The prover's private state has type `W`.
The lemmas of the tail are those of `Summand.sumcheckWith`, through `tail_eq_sumcheckWith`. -/
def tail (S : Summand R deg) (D : Fin d → R) (C : Codec R deg) (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt n) (S.Oracle n) (R × S.Stmt 0) (S.Oracle 0)
      (C.sumcheckProtocolSpec n) W W :=
  protocol
    input t
    run S.sumcheckWith D C n W

/-- **The tail is the Sum-check loop with the codec**, by definition. -/
theorem tail_eq_sumcheckWith (S : Summand R deg) (D : Fin d → R) (C : Codec R deg) (n : ℕ)
    (W : Type) : tail S D C n W = S.sumcheckWith D C n W :=
  rfl

/-- **Perfect completeness of the tail**, when the codec is lawful for the grid rule, for every
invariant that fixing a variable keeps. It is `Summand.sumcheckWith_perfectlyComplete`. -/
theorem tail_perfectlyComplete (S : Summand R deg) (D : Fin d → R) (C : Codec R deg)
    (hC : C.Lawful (Rule.grid D)) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (tail S D C n W) (S.relation D inv n) (S.relation D inv 0) :=
  S.sumcheckWith_perfectlyComplete D C hC n inv hinv

end Tail

/-! ## The terminal stage -/

/-- How the verifier ends. In the `direct` mode it computes the weighted sum of the final claim
itself. In the `deferred` mode it returns the claim and the message, and the caller evaluates the
weight. -/
inductive TerminalMode : Type
  /-- The verifier computes the weighted sum and checks it against the claimed value. -/
  | direct
  /-- The verifier returns the final claim without evaluating its weight. -/
  | deferred
  deriving DecidableEq

/-- **The terminal stage.** The input is the final claim and the message. In the direct mode the
verifier evaluates the weight at each Boolean point to check the inner product.
In the deferred mode the stage is the identity script and makes no check. The output is
the claim and the message in both modes, so a caller of the deferred mode evaluates the weight
itself. -/
def terminal [DecidableEq F] (mode : TerminalMode) {B : OracleBundle} {W : Type} :
    Choreo.OracleScript (LinearClaim F c × (Fin (2 ^ c) → F)) B
      (LinearClaim F c × (Fin (2 ^ c) → F)) B finalCheckSpec W W :=
  match mode with
  | .direct =>
    protocol
      input (cl, msg), oracles o
      verifier checks "direct sum" : cl.evalHolds msg
      output (cl, msg), oracles o
  | .deferred =>
    protocol
      input x, oracles o
      output x, oracles o

/-- In the direct mode, `terminal` makes one check, that the final claim holds on the message, and
forwards the claim and the message. -/
@[simp]
theorem eval_terminal_direct [DecidableEq F] {B : OracleBundle} {W : Type}
    (cl : LinearClaim F c) (msg : Fin (2 ^ c) → F) (o : B.Data) :
    (terminal (B := B) (W := W) .direct (cl, msg)).eval o ⟨⟩ =
      ([⟨"direct sum", decide (cl.Holds msg)⟩], (cl, msg), o) := by
  rw [← decide_evalHolds]
  rfl

/-- In the deferred mode, `terminal` makes no check and forwards the claim and the message. -/
@[simp]
theorem eval_terminal_deferred [DecidableEq F] {B : OracleBundle} {W : Type}
    (cl : LinearClaim F c) (msg : Fin (2 ^ c) → F) (o : B.Data) :
    (terminal (B := B) (W := W) .deferred (cl, msg)).eval o ⟨⟩ = ([], (cl, msg), o) :=
  rfl

/-- **Perfect completeness of `terminal`.** If the final claim holds on the message, the check of
the direct mode passes, and the deferred mode makes no check. The invariant `inv` on the claim, the
message, the oracle data and the prover's state is preserved. -/
theorem terminal_perfectlyComplete [DecidableEq F] (mode : TerminalMode) {B : OracleBundle}
    {W : Type} (inv : LinearClaim F c → (Fin (2 ^ c) → F) → B.Data → W → Prop) :
    Choreo.PerfectlyComplete (terminal (c := c) (F := F) (B := B) (W := W) mode)
      {x | x.1.1.1.Holds x.1.1.2 ∧ inv x.1.1.1 x.1.1.2 x.1.2 x.2}
      {x | x.1.1.1.Holds x.1.1.2 ∧ inv x.1.1.1 x.1.1.2 x.1.2 x.2} := by
  rintro ⟨⟨cl, msg⟩, o⟩ w ⟨hcl, hi⟩ obs hobs
  cases mode with
  | direct =>
    simp only [jointRun, terminal, withInputOracles, jointRunAux_finish,
      mem_support_pure_iff] at hobs
    subst obs
    exact ⟨by rw [decide_evalHolds, decide_eq_true hcl]; rfl, hcl, hi⟩
  | deferred =>
    simp only [jointRun, terminal, withInputOracles, jointRunAux_finish,
      mem_support_pure_iff] at hobs
    subst obs
    exact ⟨rfl, hcl, hi⟩

end Whir
