/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Level

/-!
# Rescheduling a WHIR level: the batching seed before the reads

The generic level `Whir.levelStep` reads the columns of the old word and then draws the seed of
the batching schedule. A verifier may instead draw the seed first and read the columns
afterwards, for example to absorb all challenges of a level into its transcript before it opens
any column. This module writes that order as a script and proves that it is the same protocol:
on every transcript, the two scripts make the same checks, in the same order, and output the
same claim and oracles. The verifiers of the two scripts therefore make the same decision.

The read stage sends nothing (`readSpec` is `OracleProtocolSpec.done`), so moving the seed
before it does not change the protocol spec: the rescheduled script `levelStepDeferredRead` has
the spec `levelSpec L` of the canonical script. The statements hold for every `LevelSpec`, so
every instance built from ordinary levels can use them.

## Main definitions

* `Whir.deferredCombine`: the arity check and the combination of the batching stage, at a seed
  drawn earlier.
* `Whir.levelStepDeferredRead`: one level with the seed drawn before the reads.

## Main statements

* `Whir.levelStepDeferredRead_eval`: on every transcript of `levelSpec L`, the rescheduled level
  evaluates exactly as `levelStep L`.
* `Whir.levelStepDeferredRead_decision`: on every transcript, the verifier of the rescheduled
  level accepts exactly when the verifier of `levelStep L` accepts, with the same output.

## Implementation notes

The deferred script already has the seed when the read finishes. In list mode it makes the
arity check of `batchSeedOfList` at that point without drawing a second seed. Count-indexed
schedules use the number of claims after the read. This equivalence covers ordinary levels.
Split commitments use `Whir.overflowStep`, which has a different transcript. No lemma here
covers them. The equivalence is stated for one level, and no theorem lifts it to a whole
protocol. No instance runs the rescheduled level yet.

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
the old word and the new word as oracles. The verifier checks the arity of a fixed
schedule or selects a schedule by claim count. It combines the claims using the seed `ρ`
drawn before the read. The output keeps only the new word. The checks and the combination
are those of `batchStage`. -/
def deferredCombine {Bo Bn : OracleBundle} {R : FoldingRound F ι c} {C : Type}
    (ρ : C) :
    BatchMode F C → Choreo.OracleScript (ReadStmt R) (Bo.sum Bn) (LinearClaim F c) Bn
      OracleProtocolSpec.done (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .ofList (t := t) B =>
    protocol
      input rs, oracles o
      verifier checks "batch arity" : rs.claims.length ≤ t
      output LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth rs.claims i),
        oracles (OracleMap.snd Bo Bn).comp o
  | .exact (t := t) B =>
    protocol
      input rs, oracles o
      verifier checks "batch arity" : rs.claims.length = t
      output LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth rs.claims i),
        oracles (OracleMap.snd Bo Bn).comp o
  | .count schedules =>
    protocol
      input rs, oracles o
      output LinearClaim.combine ((schedules rs.claims.length).coeffs ρ) rs.claims.get,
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
    run deferredCombine ρ L.batchMode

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

/-- **The rescheduled level makes the same decision.** On every input claim, input oracle data
and transcript of `levelSpec L`, the verifier of the level with the seed before the reads
rejects exactly when the verifier of `levelStep L` rejects, and otherwise returns the same
claim and oracle data. -/
theorem levelStepDeferredRead_decision (L : LevelSpec F k k' C₀ C')
    (cl : LinearClaim F (k + (k' + c'))) (o : (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (levelSpec L)) :
    (oracleVerifier (levelStepDeferredRead L)).decisionOn (cl, o) tr =
      (oracleVerifier (levelStep L)).decisionOn (cl, o) tr := by
  rw [oracleVerifier_decisionOn_eq, oracleVerifier_decisionOn_eq, levelStepDeferredRead_eval]

end Level

end Whir
