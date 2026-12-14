/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol

/-!
# Rescheduling a WHIR level: the batching seed before the reads

The generic level `Whir.levelStep` reads the columns of the old word and then draws the seed of
the batching schedule. A verifier may instead draw the seed first and read the columns
afterwards, for example to absorb all challenges of a level into its transcript before it opens
any column. This module writes that order as a script and proves that it is the same protocol:
on every transcript, the two scripts make the same checks, in the same order, and output the
same claim and oracles.

The read stage sends nothing (`readSpec` is `OracleProtocolSpec.done`), so moving the seed
before it does not change the protocol spec: the rescheduled script `levelStepDeferredRead` has
the spec `levelSpec L` of the canonical script.

## Main definitions

* `Whir.deferredCombine`: the arity check and the combination of the batching stage, at a seed
  drawn earlier.
* `Whir.levelStepDeferredRead`: one level with the seed drawn before the reads.

## Main statements

* `Whir.levelStepDeferredRead_eval`: on every transcript of `levelSpec L`, the rescheduled level
  evaluates exactly as `levelStep L`.

## Implementation notes

* **The deferred terminal mode.** In the mode `TerminalMode.deferred`, the closing stage does not
  evaluate the weight of the folded claim. Its check `"direct sum"` passes, and it outputs the
  folded claim with the final message. The output relation `whirOutRel .deferred` then asks that
  the claim hold on the message, which the verifier has not checked. A caller discharges it with
  a further protocol whose input is that claim: the Sum-check tail `Whir.tail` of
  `ArkLib.ProofSystem.Whir.Stage.Final` takes the claimed value and the summand of the weight,
  and reduces the weighted sum to a claim on fewer variables. The composite is
  `Choreo.bind (whir W cl) fun out => tail S D C n W' (toTail out)`, for a map `toTail` from the
  claim and the message to the input of the tail. Its completeness and soundness follow from those
  of the parts by the composition theorems of `Choreo`, because the output relation of WHIR in the
  deferred mode is the input relation of the tail.
* **Overflow commitments.** The affine folds raise the degree of a row by one per round. This
  module and `Whir.binaryAffineWhirSpec` keep the messages below the degree of the code
  (`BinaryAffineLevels.Complete`). A verifier may instead commit only the low
  `2 ^ (k' + c')` coefficients and send the top `ℓ` coefficients in the clear
  (`Whir.commitOverflow`). That commitment has another protocol spec, and is not part of the
  generic level.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation

/-! ## The combination at an earlier seed -/

section Combine

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-- **The combination at an earlier seed.** The input is the statement of the read phase, with
the old word and the new word as oracles. The verifier checks the number of pending claims
against the arity of the schedule `B` and combines them into one claim with the coefficients of
the seed `ρ`, which it drew before the read. The output keeps only the new word. The checks and
the combination are those of `batchStage`. -/
def deferredCombine {Bo Bn : OracleBundle} {R : FoldingRound F ι c} {C : Type} {t : ℕ}
    (B : BatchSchedule F C t) (ρ : C) :
    BatchMode → Choreo.OracleScript (ReadStmt R) (Bo.sum Bn) (LinearClaim F c) Bn
      OracleProtocolSpec.done (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .ofList =>
    protocol
      input rs, oracles o
      verifier checks "batch arity" : rs.claims.length ≤ t
      output LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth (rs.claims.take t) i),
        oracles (OracleMap.snd Bo Bn).comp o
  | .exact =>
    protocol
      input rs, oracles o
      verifier checks "batch arity" : rs.claims.length = t
      output LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth rs.claims i),
        oracles (OracleMap.snd Bo Bn).comp o

end Combine

/-! ## The rescheduled level -/

section Level

variable {F : Type} [Field F] [DecidableEq F] {ι ι' : Type} {k k' c' : ℕ}
  {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}

/-- **One level with the seed before the reads.** It is `levelStep L` with one change: after the
reply stage the verifier draws the seed of the batching schedule, then reads and folds the
columns of the old word, and then checks the arity and combines the claims at that seed
(`deferredCombine`). The protocol spec is `levelSpec L`. -/
def levelStepDeferredRead (L : LevelSpec F k k' C₀ C') :
    Choreo.OracleScript (LinearClaim F (k + (k' + c'))) (wordSlot F ι k).bundle
      (LinearClaim F (k' + c')) (wordSlot F ι' k').bundle (levelSpec L)
      (Fin (2 ^ (k + (k' + c'))) → F) (Fin (2 ^ (k' + c')) → F) :=
  protocol
    input cl
    run fs ← fun cl => foldLoop L.R k ⟨cl, []⟩
    run fs ← commit C' k'
    run st ← oodStage L.ood L.oodIdx L.oodMode
    run sp ← positions L.order
    run st ← replyStage C₀ L.replyMode
    verifier sends challenge ρ : L.BatchChal
    run st ← readColumns L.R L.dom C₀ k (OracleMap.fst _ _)
    run deferredCombine L.batch ρ L.batchMode

/-- A common prefix preserves equality of the checks and outputs of two continuations. -/
private theorem eval_bind_congr {A B D : OracleBundle} {X Y P Q R : Type}
    {p q : OracleProtocolSpec} {s : Choreo .oracle (.base A) B P Q X p}
    {f g : Choreo.OracleScript X B Y D q Q R}
    (h : ∀ x d t, (f x).eval d t = (g x).eval d t)
    {o : A.Data} {tr : OracleTranscript (FreeM.append p fun _ => q)} :
    (s.bind f).eval o tr = (s.bind g).eval o tr := by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr]
  refine (Choreo.eval_bind s f o _ _).trans ?_
  refine Eq.trans ?_ (Choreo.eval_bind s g o _ _).symm
  simp only [h]

/-- **The rescheduled level is the same protocol.** On every input claim, input oracle data and
transcript of `levelSpec L`, the level with the seed before the reads makes the same checks in
the same order as `levelStep L`, and outputs the same claim and the same oracle data. -/
theorem levelStepDeferredRead_eval (L : LevelSpec F k k' C₀ C')
    (cl : LinearClaim F (k + (k' + c'))) (o : (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) :
    (levelStepDeferredRead L cl).eval o tr = (levelStep L cl).eval o tr := by
  unfold levelStepDeferredRead levelStep
  iterate 5
    apply eval_bind_congr
    intro x d t
  cases L.batchMode <;> rfl

end Level

end Whir
