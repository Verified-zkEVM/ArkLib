/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.ClaimByClaimOpening
public import ArkLib.Interactive.BCS.General.CommitFirstOracle
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Instances.ACFY24

/-!
# WHIR as an interactive commitment

This file turns the generic WHIR protocol ([ACFY24], Construction 5.1) into an interactive
commitment to messages `m : F^(2^(k+n))`, read through multilinear evaluations. The committer sends
the interleaved codeword `C.interleavedWord k m` as one oracle message, with no challenge. To open
claims `m̂(z₁) = a₁, …, m̂(zₜ) = aₜ` about the multilinear extension `m̂` of `m`, the prover and the
verifier first batch the claims into one linear claim with a random seed (`batchSeedFor`), then run
`whir W` on the committed word. If WHIR's terminal mode is deferred, the verifier finally checks
the last claim on the message that the prover sent in the clear (`finalClaimCheck`).

The commitment relation says that the encoding of the message agrees with the committed word on at
least `A` positions, that is, the message is a candidate at threshold `A` (`candidates`). The
security theorem works in the unique-decoding range: at most one message is a candidate for each
word. Binding then never fails. Round-by-round knowledge soundness of the batching stage and of
WHIR makes the commitment round-by-round secure, and perfect completeness of both makes it correct
with error zero. The instance with the parameters of [ACFY24] (`ACFY24Params`) is a corollary.

The security theorems state knowledge soundness: an extractor exists. They do not give an efficient
or executable extractor.

## Main definitions

* `Whir.evaluationInterface F m`: messages of length `2 ^ m`, queried by the evaluation of their
  multilinear extension at a point of `F^m`.
* `Whir.claimsOf c`: the evaluation claims `c` as linear claims with equality weights.
* `Whir.finalClaimCheck mode`: in WHIR's deferred terminal mode, the verifier checks the final
  claim of WHIR on the final message. In the direct mode it makes no check, since WHIR has made it.
* `Whir.checkedWhir W`: WHIR followed by `finalClaimCheck`.
* `Whir.whirClaimsScript B W cls`: the opening of the claims `cls`, batching followed by
  `checkedWhir W`.
* `Whir.whirCommitment B W`: the interactive commitment.
* `Whir.whirRelation B W A`: the commitment relation at threshold `A`.
* `Whir.whirOpeningError B W εW`: the round-by-round error of the opening, the batching error at
  the seed and the error `εW` at the challenges of WHIR.

## Main statements

* `Whir.whirCommitment_rbrSecure_of_rbrKnowledgeSoundness`: the commitment is round-by-round
  secure if WHIR is round-by-round knowledge sound with some errors `εW`.
* `Whir.whirCommitment_rbrSecure`: the commitment is round-by-round secure under `WhirSecurity`,
  with the errors `whirRbrError`.
* `Whir.whirCommitment_rbrSecure_of_productEncoding`: the same for a product encoding, with the
  threshold `A` in the unique-decoding range `|D| + (2 ^ n - 1) < 2 A` and `A ≤ |D|`.
* `Whir.acfy24Commitment_rbrSecure`: the same for the parameters of [ACFY24], from
  `ACFY24.acfy24_rbrKnowledgeSoundness`.
* `Whir.whirCommitment_correct`: the commitment is correct with error zero.
* `Whir.compileWithWhir_rbrKnowledgeSoundness`: if a source oracle verifier whose first oracle
  message is read through multilinear evaluations is round-by-round knowledge sound, so is the
  verifier that the general BCS compiler produces when it commits that message with WHIR.

## Implementation notes

* **Claims as linear claims.** The claim `m̂(z) = a` is the linear claim with the equality weight
  `eq(·, z)` and the value `a`. `evaluationInterface` answers a query `z` with the inner product of
  `eq(·, z)` and the message, so a claim holds exactly when its answer is right
  (`allHold_claimsOf_iff`).
* **One opening for all claims.** The opening batches every claim into one linear claim before it
  runs WHIR, so it runs WHIR once, whatever the number of claims.
* **The final check.** `whir W` outputs the final claim and the final message. In the direct
  terminal mode its terminal stage has checked the claim on the message. In the deferred mode it
  leaves this check to its caller. `finalClaimCheck` makes the check in the deferred mode only, and
  in both modes it outputs nothing, as an opening must.
* **Hypotheses.** Soundness needs the hypotheses of WHIR's soundness theorem, zero evasion of the
  batching schedules, and unique decoding at the threshold `A`: every word has at most one
  candidate. Correctness needs `WhirComplete W (2 ^ n)`: the levels and the closing stage are
  complete on messages whose rows have `2 ^ n` entries, which every message has.
* **The threshold.** The thresholds that matter satisfy `A ≤ |D|`. The uniqueness hypothesis alone
  also holds for `A > |D|`, where every candidate list is empty. The theorems stay true there, but
  no checkpoint then commits to any message, not even the honest committer's, so this range is
  degenerate. For a product encoding, the unique-decoding range is
  `|D| + (2 ^ n - 1) < 2 A` with `A ≤ |D|` (`whirCommitment_rbrSecure_of_productEncoding`).
* **Beyond unique decoding.** With more than one candidate per word the relation is not binding,
  and the commitment needs a different relation. This file does not cover that case.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo Interactive.BCS.General OracleComp OracleSpec
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-! ### The interface -/

section Interface

variable {F : Type} [Field F]

variable (F) in
/-- **Messages read through multilinear evaluations.** A query to a message `m` of length `2 ^ m'`
is a point `z : F^m'`, and the answer is the value `m̂(z)` of the multilinear extension of `m`,
computed as the inner product of the equality weight `eq(·, z)` with `m`. -/
@[reducible]
def evaluationInterface (m' : ℕ) : OracleInterface (Fin (2 ^ m') → F) where
  Query := Fin m' → F
  spec := (Fin m' → F) →ₒ F
  answer msg z := (EvaluableWeight.eq z).inner msg

/-- **The evaluation claims as linear claims.** The claim that the answer at the point `z` is `a`
is the linear claim with the equality weight `eq(·, z)` and the value `a`. -/
def claimsOf {m' : ℕ} (c : BCS.Claim (evaluationInterface F m')) : List (LinearClaim F m') :=
  List.ofFn fun i => ⟨EvaluableWeight.eq (c.1.get i), c.2 i⟩

/-- **The linear claims hold exactly when the answers are right.** Every claim of `claimsOf c`
holds on the message `msg` exactly when `c` lists the answers of `msg` to its queries. -/
theorem allHold_claimsOf_iff {m' : ℕ} (c : BCS.Claim (evaluationInterface F m'))
    (msg : Fin (2 ^ m') → F) :
    AllHold (claimsOf c) msg ↔ c.2 = (evaluationInterface F m').batch.answer msg c.1 := by
  rw [AllHold, claimsOf, List.forall_mem_ofFn_iff, funext_iff]
  exact forall_congr' fun _ => eq_comm

end Interface

/-! ### The opening script -/

section Script

variable {F : Type} [Field F] [DecidableEq F]

/-- **The final check**, for WHIR's terminal mode `mode`. The input is the final claim of WHIR, the
final message and the oracles `B`. In the deferred mode WHIR leaves the final claim unchecked, and
the verifier checks that it holds on the message, evaluating the weight at each Boolean point. In
the direct mode WHIR's terminal stage has made this check already (`terminal`), and the verifier
makes none. In both modes it outputs `()` with no oracles. The protocol has no move. The prover's
state has type `W`, and the prover keeps it. -/
def finalClaimCheck (mode : TerminalMode) {c : ℕ} {B : OracleBundle} {W : Type} :
    Choreo.OracleScript (LinearClaim F c × (Fin (2 ^ c) → F)) B PUnit OracleBundle.empty
      OracleProtocolSpec.done W W :=
  match mode with
  | .direct =>
    protocol
      input _x
      output ()
  | .deferred =>
    protocol
      input (cl, msg)
      verifier checks "final claim" : cl.evalHolds msg
      output ()

/-- In the direct mode, `finalClaimCheck` makes no check and outputs `()` with no oracle data. -/
theorem eval_finalClaimCheck_direct {c : ℕ} {B : OracleBundle} {W : Type}
    (x : LinearClaim F c × (Fin (2 ^ c) → F)) (o : B.Data) :
    (finalClaimCheck (B := B) (W := W) .direct x).eval o ⟨⟩ = ([], (), ()) :=
  rfl

/-- In the deferred mode, `finalClaimCheck` makes one check, that the claim holds on the message,
and outputs `()` with no oracle data. -/
theorem eval_finalClaimCheck_deferred {c : ℕ} {B : OracleBundle} {W : Type}
    (cl : LinearClaim F c) (msg : Fin (2 ^ c) → F) (o : B.Data) :
    (finalClaimCheck (B := B) (W := W) .deferred (cl, msg)).eval o ⟨⟩ =
      ([⟨"final claim", decide (cl.evalHolds msg)⟩], (), ()) :=
  rfl

/-- **Round-by-round knowledge soundness of the final check**, from WHIR's output relation in the
terminal mode `mode` to the trivial relation, at every draw and with any errors. The protocol has
no challenge. In the direct mode the output relation always holds. In the deferred mode it asks
the final claim to hold on the final message, which is what the verifier checks. -/
theorem finalClaimCheck_rbrKnowledgeSoundnessUsing {c : ℕ} {B : OracleBundle} {W : Type}
    (mode : TerminalMode)
    (draw : QueryImpl (challengeSpec oracleRoles OracleProtocolSpec.done) ProbComp)
    (ε : ChallengeNode oracleRoles OracleProtocolSpec.done → ℝ≥0∞) :
    (oracleVerifier (finalClaimCheck (F := F) (c := c) (B := B) (W := W) mode))
      |>.rbrKnowledgeSoundnessUsing draw (whirOutRel mode)
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε :=
  oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ draw ε (fun _ => .done)
    (fun _ _ _ => ()) (fun _ => trivial) fun x tr _ hchk _ => by
      obtain ⟨⟩ := tr
      obtain ⟨⟨cl, msg⟩, o⟩ := x
      left
      cases mode with
      | direct => trivial
      | deferred =>
        rw [eval_finalClaimCheck_deferred] at hchk
        exact ⟨trivial, (cl.evalHolds_iff msg).mp
          (of_decide_eq_true (hchk _ (List.mem_singleton_self _)))⟩

/-- **Perfect completeness of the final check.** If the final claim holds on the final message,
the verifier accepts, in both terminal modes. The invariant `inv` may ask anything else of the
input and the prover's state. -/
theorem finalClaimCheck_perfectlyComplete (mode : TerminalMode) {c : ℕ} {B : OracleBundle}
    {W : Type} (inv : (LinearClaim F c × (Fin (2 ^ c) → F)) × B.Data → W → Prop) :
    PerfectlyComplete (finalClaimCheck (F := F) (c := c) (B := B) (W := W) mode)
      {x | x.1.1.1.Holds x.1.1.2 ∧ inv x.1 x.2} Set.univ := by
  rintro ⟨⟨cl, msg⟩, o⟩ w ⟨hcl, -⟩ obs hobs
  cases mode with
  | direct =>
    simp only [jointRun, finalClaimCheck, jointRunAux_finish, mem_support_pure_iff] at hobs
    subst obs
    exact ⟨rfl, trivial⟩
  | deferred =>
    simp only [jointRun, finalClaimCheck, jointRunAux_finish, mem_support_pure_iff] at hobs
    subst obs
    refine ⟨?_, trivial⟩
    rw [decide_eq_true ((cl.evalHolds_iff msg).mpr hcl)]
    rfl

variable {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}

/-- The protocol spec of `checkedWhir W`: the spec of WHIR, then no move. -/
abbrev checkedWhirSpec (W : WhirSpec F D k C) : OracleProtocolSpec :=
  PFunctor.FreeM.append (whirSpec W) fun _ => OracleProtocolSpec.done

/-- **WHIR with the final check.** The input is a linear claim on the message, the committed word
as the oracle and the message as the prover's state. The script runs `whir W`, then
`finalClaimCheck` on its final claim and final message, and outputs `()` with no oracles. -/
def checkedWhir (W : WhirSpec F D k C) :
    Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F D.carrier k).bundle PUnit
      OracleBundle.empty (checkedWhirSpec W) (Fin (2 ^ (k + n)) → F) (Fin (2 ^ W.nf) → F) :=
  protocol
    input cl
    run out ← whir W
    run finalClaimCheck W.close.terminalMode

/-- The protocol spec of `whirClaimsScript`, for the seed space `T` of the batching schedule: the
spec of the batching stage, then that of `checkedWhir W`. -/
abbrev whirClaimsSpec (W : WhirSpec F D k C) (T : Type) : OracleProtocolSpec :=
  PFunctor.FreeM.append (batchSeedSpec T) fun _ => checkedWhirSpec W

variable {Cb : ℕ → Type}

/-- **The opening of linear claims.** For the claims `cls`, the verifier draws a seed and batches
the claims into one linear claim with the schedule `B cls.length` (`batchSeedFor`). The prover and
the verifier then run `checkedWhir W` on the batched claim and the committed word. -/
def whirClaimsScript (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C)
    (cls : List (LinearClaim F (k + n))) :
    Choreo.OracleScript PUnit (wordSlot F D.carrier k).bundle PUnit OracleBundle.empty
      (whirClaimsSpec W (Cb cls.length)) (Fin (2 ^ (k + n)) → F) (Fin (2 ^ W.nf) → F) :=
  protocol
    input _u
    run cl ← batchSeedFor (O := (wordSlot F D.carrier k).bundle) (W := Fin (2 ^ (k + n)) → F) B cls
    run checkedWhir W

/-! ### The commitment -/

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

variable (F D k) in
/-- The oracles that an opening of the WHIR commitment reads: the committed word. -/
abbrev whirOracles : OracleBundle :=
  encodingBundle (wordSlot F D.carrier k).X (wordSlot F D.carrier k).I

/-- **The opening of evaluation claims.** For the claims `c`, the prover and the verifier run
`whirClaimsScript B W (claimsOf c)`. The honest prover knows the message `m` and computes the
committed word as `C.interleavedWord k m`. The verifier passes through no other oracle. -/
def whirBatchOpening (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C) :
    BatchOpening ambient (whirOracles F D k) (Fin (2 ^ (k + n)) → F)
      (evaluationInterface F (k + n)) where
  spec c := whirClaimsSpec W (Cb (claimsOf c).length)
  prover m c := scriptOpenProver (whirClaimsScript B W (claimsOf c)) (C.interleavedWord k m) m
  verifier c := (scriptOpenVerifier (whirClaimsScript B W (claimsOf c))).passThrough
    OracleBundle.empty

/-- **WHIR as an interactive commitment** to messages of length `2 ^ (k + n)`, read through
multilinear evaluations. The committer sends the interleaved codeword `C.interleavedWord k m` as
one oracle message, with no challenge. The opening batches the claims with the schedules `B` and
runs `whir W` once on the batched claim, followed by the check of the final claim. -/
def whirCommitment (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C) :
    InteractiveCommitment ambient (Fin (2 ^ (k + n)) → F) (evaluationInterface F (k + n)) :=
  InteractiveCommitment.ofEncoding (wordSlot F D.carrier k).X (wordSlot F D.carrier k).I
    (C.interleavedWord k) (whirBatchOpening B W)

end Script

/-! ### Round-by-round security -/

section Security

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {D : FinDomain} {k n : ℕ}
  {C : EvaluableCode F n D.carrier} {Cb : ℕ → Type}

/-- **The commitment relation of WHIR at threshold `A`.** A checkpoint commits to the message `m`
when the encoding `C.interleavedWord k m` agrees with its committed word on at least `A` positions,
that is, when `m` is a candidate at threshold `A` (`candidates`). Binding never fails. -/
def whirRelation (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C) (A : ℕ) :
    CommitmentRelation (whirCommitment (ambient := []ₒ) B W).Checkpoint
      (Fin (2 ^ (k + n)) → F) :=
  InteractiveCommitment.encodingRelation (encode := C.interleavedWord k) _
    fun w m => m ∈ candidates C k A w

variable [∀ t, Fintype (Cb t)] [∀ t, SampleableType (Cb t)]

/-- **The round-by-round error of `checkedWhir W`**: the error `εW` at the challenges of WHIR. The
final check has no challenge. -/
noncomputable def checkedWhirError (W : WhirSpec F D k C)
    (εW : ChallengeNode oracleRoles (whirSpec W) → ℝ≥0∞) :
    ChallengeNode oracleRoles (checkedWhirSpec W) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (whirSpec W) (fun _ => OracleProtocolSpec.done) εW
    fun _ _ => 0

/-- **The round-by-round error of the opening of the claims `cls`**: the batching error
`batchError (B cls.length) 1` at the seed, the error of the schedule for one candidate, and the
error `εW` at the challenges of WHIR. -/
noncomputable def whirClaimsError (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C)
    (εW : ChallengeNode oracleRoles (whirSpec W) → ℝ≥0∞) (cls : List (LinearClaim F (k + n))) :
    ChallengeNode oracleRoles (whirClaimsSpec W (Cb cls.length)) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (batchSeedSpec (Cb cls.length))
    (fun _ => checkedWhirSpec W) (fun _ => batchError (B cls.length) 1)
    fun _ => checkedWhirError W εW

/-- **The round-by-round error of the WHIR opening** of the claims `c`: the batching error of the
schedule `B t` for one candidate at the seed, where `t` is the number of claims, and the error `εW`
at the challenges of WHIR. -/
noncomputable def whirOpeningError (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C)
    (εW : ChallengeNode oracleRoles (whirSpec W) → ℝ≥0∞)
    (c : BCS.Claim (evaluationInterface F (k + n))) :
    ChallengeNode oracleRoles ((whirBatchOpening (ambient := []ₒ) B W).spec c) → ℝ≥0∞ :=
  whirClaimsError B W εW (claimsOf c)

variable (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C)
  [HasUniformChallenges (whirSpec W)]
  {A : ℕ} {εW : ChallengeNode oracleRoles (whirSpec W) → ℝ≥0∞}

/-- **Round-by-round knowledge soundness of WHIR with the final check.** If WHIR is round-by-round
knowledge sound from `whirInRel C k A` to its output relation with the errors `εW`, then
`checkedWhir W` is round-by-round knowledge sound from `whirInRel C k A` to the trivial relation,
with the error `εW` at the challenges of WHIR. -/
theorem checkedWhir_rbrKnowledgeSoundness
    (hwhir : (oracleVerifier (whir W)).rbrKnowledgeSoundness (whirInRel C k A)
      (whirOutRel W.close.terminalMode) εW) :
    (oracleVerifier (checkedWhir W)).rbrKnowledgeSoundness (whirInRel C k A)
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
      (checkedWhirError W εW) := by
  rw [rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrKnowledgeSoundnessUsing_bind (whir W) (finalClaimCheck W.close.terminalMode)
    ((rbrKnowledgeSoundness_iff_uniformDraw _ _ _ _).mp hwhir)
    (finalClaimCheck_rbrKnowledgeSoundnessUsing W.close.terminalMode
      ⟨uniformDraw OracleProtocolSpec.done⟩ fun _ => 0)

/-- **Round-by-round knowledge soundness of the opening of linear claims.** Let WHIR be
round-by-round knowledge sound from `whirInRel C k A` with the errors `εW`, let the schedules be
zero-evading with every error vector reachable, and let every word have at most one candidate at
threshold `A`. Then `whirClaimsScript B W cls` is round-by-round knowledge sound from the relation
that asks the witness to be a candidate for the word and to satisfy every claim of `cls`, with the
error `whirClaimsError B W εW cls`. -/
theorem whirClaimsScript_rbrKnowledgeSoundness
    (hwhir : (oracleVerifier (whir W)).rbrKnowledgeSoundness (whirInRel C k A)
      (whirOutRel W.close.terminalMode) εW)
    (hB : ∀ t, (B t).IsZeroEvading) (hreach : ∀ t v, (B t).Reachable v)
    (hunique : ∀ f, (candidates C k A f).card ≤ 1) (cls : List (LinearClaim F (k + n))) :
    (oracleVerifier (whirClaimsScript B W cls)).rbrKnowledgeSoundness
      (batchInRel C k A (S := Unit) (O := (wordSlot F D.carrier k).bundle) (fun x => x.2)
        fun _ => cls)
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
      (whirClaimsError B W εW cls) := by
  rw [rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrKnowledgeSoundnessUsing_bind _ _
    (batchSeedFor_rbrKnowledgeSoundness B C k A cls (O := (wordSlot F D.carrier k).bundle)
      (fun x => x.2) (fun x => x.2) (hB _) (fun _ _ => rfl) (fun _ _ _ => hreach _ _)
      fun x => hunique x.2)
    (checkedWhir_rbrKnowledgeSoundness W hwhir)

/-- **Round-by-round knowledge soundness of one WHIR opening.** Under the hypotheses of
`whirClaimsScript_rbrKnowledgeSoundness`, at every uniform draw, the verifier of the claims `c` is
round-by-round knowledge sound with the error `whirOpeningError B W εW c`, from the relation that
asks the witness to be a candidate for the committed word and to have the claimed answers. -/
theorem whirBatchOpening_rbrKnowledgeSoundnessUsing
    (hwhir : (oracleVerifier (whir W)).rbrKnowledgeSoundness (whirInRel C k A)
      (whirOutRel W.close.terminalMode) εW)
    (hB : ∀ t, (B t).IsZeroEvading) (hreach : ∀ t v, (B t).Reachable v)
    (hunique : ∀ f, (candidates C k A f).card ≤ 1) (c : BCS.Claim (evaluationInterface F (k + n)))
    (draw : ChallengeDraw ((whirBatchOpening (ambient := []ₒ) B W).spec c))
    (hdraw : draw.IsUniform) :
    ((whirBatchOpening (ambient := []ₒ) B W).verifier c).toOracleVerifier
      |>.rbrKnowledgeSoundnessUsing draw
        {z | z.2 ∈ candidates C k A z.1.2.1 ∧
          c.2 = (evaluationInterface F (k + n)).batch.answer z.2 c.1}
        (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
        (whirOpeningError B W εW c) := by
  have hpass := AmbientOracleVerifier.passThrough_rbrKnowledgeSoundnessUsing
    (scriptOpenVerifier (whirClaimsScript B W (claimsOf c))) OracleBundle.empty
    (fun (_ : OracleBundle.empty.Data) (_ : PUnit) => True)
    (scriptOpenVerifier_rbrKnowledgeSoundnessUsing _
      (OracleVerifier.rbrKnowledgeSoundnessUsing_of_uniform
        (whirClaimsScript_rbrKnowledgeSoundness B W hwhir hB hreach hunique (claimsOf c)) hdraw))
  refine OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness Prod.fst
    (fun _ _ hw => ?_) hpass
  exact ⟨hw.1.1, (allHold_claimsOf_iff c _).mp hw.1.2⟩

/-- **Round-by-round security of the WHIR commitment from the soundness of WHIR.** Let WHIR be
round-by-round knowledge sound from `whirInRel C k A` with the errors `εW`, let the schedules `B`
be zero-evading with every error vector reachable, and let every word have at most one candidate
at threshold `A`. Then the commitment is round-by-round secure for `whirRelation B W A`, with zero
binding error. For claims `c`, the opening error is the batching error of the schedule for `t`
claims and one candidate at the seed, and the error `εW` at the challenges of WHIR. -/
theorem whirCommitment_rbrSecure_of_rbrKnowledgeSoundness
    (hwhir : (oracleVerifier (whir W)).rbrKnowledgeSoundness (whirInRel C k A)
      (whirOutRel W.close.terminalMode) εW)
    (hB : ∀ t, (B t).IsZeroEvading) (hreach : ∀ t v, (B t).Reachable v)
    (hunique : ∀ f, (candidates C k A f).card ≤ 1) :
    (whirCommitment (ambient := []ₒ) B W).RbrSecure (whirRelation B W A) 0
      (fun _ c => whirOpeningError B W εW c) :=
  InteractiveCommitment.ofEncoding_rbrSecure _ (fun w m => m ∈ candidates C k A w)
    (fun w _ _ hm hm' => Finset.card_le_one.mp (hunique w) _ hm _ hm') _
    fun c draw hdraw =>
      whirBatchOpening_rbrKnowledgeSoundnessUsing B W hwhir hB hreach hunique c draw hdraw

/-- **Round-by-round security of the WHIR commitment.** Let `P` and `es` be bounds and errors with
`WhirSecurity W P es` at the threshold `A` of the first word, let the schedules `B` be
zero-evading with every error vector reachable, and let every word have at most one candidate at
threshold `A`. Then the commitment is round-by-round secure for `whirRelation B W A`, with zero
binding error. For claims `c`, the opening error is the batching error of the schedule for `t`
claims and one candidate at the seed, and WHIR's errors `whirRbrError W P es` at its challenges. -/
theorem whirCommitment_rbrSecure (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es) (hB : ∀ t, (B t).IsZeroEvading)
    (hreach : ∀ t v, (B t).Reachable v) (hunique : ∀ f, (candidates C k A f).card ≤ 1) :
    (whirCommitment (ambient := []ₒ) B W).RbrSecure (whirRelation B W A) 0
      (fun _ c => whirOpeningError B W (whirRbrError W P es) c) :=
  whirCommitment_rbrSecure_of_rbrKnowledgeSoundness B W (whir_rbrKnowledgeSoundness W P es hsec)
    hB hreach hunique

/-- **Compiling with WHIR keeps round-by-round knowledge soundness.** Let `V` be an oracle verifier
whose protocol starts with one oracle message, a message of length `2 ^ (k + n)` read through
multilinear evaluations, and let `V` be round-by-round knowledge sound from `relIn` to `relOut`
with the error `εV` at a uniform draw. The general BCS compiler commits that message with WHIR,
keeps every later oracle message and opens with the sequential opening phase. Under the hypotheses
of `whirCommitment_rbrSecure`, the compiled verifier is round-by-round knowledge sound from `relIn`
to `relOut` at every uniform draw. Its error is `εV` at the source challenges, zero at the commit
phase, and at the opening the batching error at the seed and WHIR's errors `whirRbrError W P es`
at its challenges. -/
theorem compileWithWhir_rbrKnowledgeSoundness (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es) (hB : ∀ t, (B t).IsZeroEvading)
    (hreach : ∀ t v, (B t).Reachable v) (hunique : ∀ f, (candidates C k A f).card ≤ 1)
    {rest : OracleProtocolSpec} {S T WitIn WitOut : Type} {Bin : OracleBundle}
    (V : OracleVerifier
      (OracleProtocolSpec.oracle (Fin (2 ^ (k + n)) → F) (evaluationInterface F (k + n))
        rest) S T Bin .empty)
    (queryEq : DecidableEq (Fin (k + n) → F))
    {relIn : Set ((S × Bin.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles
      (OracleProtocolSpec.oracle (Fin (2 ^ (k + n)) → F) (evaluationInterface F (k + n))
        rest) → ℝ≥0∞}
    {dV : ChallengeDraw
      (OracleProtocolSpec.oracle (Fin (2 ^ (k + n)) → F) (evaluationInterface F (k + n)) rest)}
    (hdV : dV.IsUniform) (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {draw : ChallengeDraw (protocolWith
      (CommitPlan.commitFirst (whirCommitment B W) queryEq rest)
      (sequentialOpeningPhase (CommitPlan.commitFirst (whirCommitment B W) queryEq rest)))}
    (hdraw : draw.IsUniform) :
    (verifier (CommitPlan.commitFirst (whirCommitment B W) queryEq rest)
      (sequentialOpeningPhase _) V).toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn relOut
        (commitFirstError (whirCommitment B W) queryEq rest εV 0
          (fun _ c => whirOpeningError B W (whirRbrError W P es) c)) :=
  commitFirst_rbrKnowledgeSoundnessUsing V _ queryEq hdV hV
    (whirCommitment_rbrSecure B W P es hsec hB hreach hunique) hdraw

end Security

/-! ### Product encodings -/

section ProductEncodings

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {D : FinDomain} {k n : ℕ}
  {Cb : ℕ → Type} [∀ t, Fintype (Cb t)] [∀ t, SampleableType (Cb t)]

/-- **Round-by-round security of the WHIR commitment for a product encoding.** Let `E` be a
product encoding on the domain `D`, let the threshold `A` lie in its unique-decoding range, that is
`A ≤ |D|` and `|D| + (2 ^ n - 1) < 2 A`, let `WhirSecurity W P es` hold and let the schedules `B`
be zero-evading with every error vector reachable. Then the commitment is round-by-round secure for
`whirRelation B W A`, with zero binding error and the opening errors of
`whirCommitment_rbrSecure`. Every word has at most one candidate by
`ProductEncoding.card_candidates_le_one`. -/
theorem whirCommitment_rbrSecure_of_productEncoding (E : ProductEncoding F n D.carrier)
    (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k E.toEvaluableCode)
    [HasUniformChallenges (whirSpec W)] {A : ℕ} (P : WhirBounds W A) (es : WhirErrors)
    (hsec : WhirSecurity W P es) (hB : ∀ t, (B t).IsZeroEvading)
    (hreach : ∀ t v, (B t).Reachable v)
    (hA : A ≤ Fintype.card D.carrier ∧ Fintype.card D.carrier + (2 ^ n - 1) < 2 * A) :
    (whirCommitment (ambient := []ₒ) B W).RbrSecure (whirRelation B W A) 0
      (fun _ c => whirOpeningError B W (whirRbrError W P es) c) :=
  whirCommitment_rbrSecure B W P es hsec hB hreach (E.card_candidates_le_one hA.2 k)

end ProductEncodings

/-! ### The instance with the parameters of the WHIR paper -/

section ACFY24

open ACFY24

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] {Cb : ℕ → Type}
  [∀ t, Fintype (Cb t)] [∀ t, SampleableType (Cb t)]

/-- **Round-by-round security of the WHIR commitment with the parameters of the WHIR paper.** Let
the
certificate `cs` of the parameters `P` be secure (`ACFY24Cert.Secure`), let the schedules `B` be
zero-evading with every error vector reachable, and let every word have at most one candidate at
the threshold `cs.thr` of the first word. Then the commitment with `acfy24WhirSpec P` is
round-by-round secure for `whirRelation B (acfy24WhirSpec P) cs.thr`, with zero binding error. For
claims `c`, the opening error is the batching error at the seed and the errors of
`acfy24_rbrKnowledgeSoundness` at the challenges of WHIR. -/
theorem acfy24Commitment_rbrSecure (B : ∀ t, BatchSchedule F (Cb t) t) {k c n : ℕ}
    (P : ACFY24Params F k c n) (cs : ACFY24Cert P) (h : cs.Secure)
    (hB : ∀ t, (B t).IsZeroEvading) (hreach : ∀ t v, (B t).Reachable v)
    (hunique : ∀ f, (candidates (FiberChart.foldedCode P.domain c) k cs.thr f).card ≤ 1) :
    (whirCommitment (ambient := []ₒ) B (acfy24WhirSpec P)).RbrSecure
      (whirRelation B (acfy24WhirSpec P) cs.thr) 0
      (fun _ cl => whirOpeningError B (acfy24WhirSpec P)
        (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs)) cl) :=
  whirCommitment_rbrSecure_of_rbrKnowledgeSoundness B (acfy24WhirSpec P)
    (acfy24_rbrKnowledgeSoundness P cs h) hB hreach hunique

end ACFY24

/-! ### Correctness -/

section Correctness

variable {F : Type} [Field F] [DecidableEq F] {D : FinDomain} {k n : ℕ}
  {C : EvaluableCode F n D.carrier} {Cb : ℕ → Type} {ι : Type} {ambient : OracleSpec.{0, 0} ι}
variable (B : ∀ t, BatchSchedule F (Cb t) t) (W : WhirSpec F D k C)

/-- **Perfect completeness of the opening of linear claims.** If every claim of `cls` holds on the
message, the committed word is its encoding and WHIR is complete on messages whose rows have
`2 ^ n` entries, the honest opening is accepted. -/
theorem whirClaimsScript_perfectlyComplete (hW : WhirComplete W (2 ^ n))
    (cls : List (LinearClaim F (k + n))) :
    PerfectlyComplete (whirClaimsScript B W cls)
      {x | AllHold cls x.2 ∧ RowsSupportLT k (2 ^ n) x.2 ∧ x.1.2 = C.interleavedWord k x.2}
      Set.univ := by
  have hbatch := batchSeedFor_perfectlyComplete (O := (wordSlot F D.carrier k).bundle) B cls
    (fun _ o m => RowsSupportLT k (2 ^ n) m ∧ o = C.interleavedWord k m)
  have hwhir : PerfectlyComplete (checkedWhir W) (honestRel C k (2 ^ n)) Set.univ :=
    PerfectlyComplete.bind (whir_perfectlyComplete W hW)
      (finalClaimCheck_perfectlyComplete W.close.terminalMode (c := W.nf)
        (B := (wordSlot F W.Df.carrier W.kf).bundle) (W := Fin (2 ^ W.nf) → F)
        fun y w => y.1.2 = w)
  exact PerfectlyComplete.bind hbatch hwhir

/-- **One honest WHIR opening surely accepts.** On a committed word that is the encoding of `m`,
the honest opening of the true answers to the queries `queries` is accepted at every challenge
draw. -/
theorem whirBatchOpening_surelyAccepts (hW : WhirComplete W (2 ^ n))
    (table : QueryImpl ambient Id) (m : Fin (2 ^ (k + n)) → F) (queries : List (Fin (k + n) → F))
    (oracles : (whirOracles F D k).Data) (hm : oracles.1 = C.interleavedWord k m) :
    SurelyAccepts table
      ((whirBatchOpening B W).prover m
        ⟨queries, (evaluationInterface F (k + n)).batch.answer m queries⟩)
      ((whirBatchOpening B W).verifier
        ⟨queries, (evaluationInterface F (k + n)).batch.answer m queries⟩) oracles := by
  obtain ⟨w, ⟨⟩⟩ := oracles
  dsimp only at hm
  subst hm
  exact SurelyAccepts.passThrough (scriptOpening_surelyAccepts _
    (whirClaimsScript_perfectlyComplete B W hW _) table _ m
    ⟨(allHold_claimsOf_iff _ m).mpr rfl, rowsSupportLT_two_pow k m, rfl⟩)

/-- **Correctness of the WHIR commitment.** If WHIR is complete on messages whose rows have
`2 ^ n` entries (`WhirComplete W (2 ^ n)`), then for every table of ambient answers an honest
commit phase followed by an honest opening of true evaluation claims is accepted with probability
one: the commitment is correct with error zero. -/
theorem whirCommitment_correct (hW : WhirComplete W (2 ^ n)) (table : QueryImpl ambient Id) :
    (whirCommitment (ambient := ambient) B W).Correct table 0 :=
  InteractiveCommitment.ofEncoding_correct _ table fun m queries oracles hm =>
    whirBatchOpening_surelyAccepts B W hW table m queries oracles hm

end Correctness

end Whir
