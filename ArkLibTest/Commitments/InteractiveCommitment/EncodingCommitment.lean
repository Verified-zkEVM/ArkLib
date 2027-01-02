/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.BCS.General.ClaimByClaimOpening
import ArkLib.Interactive.Security.RoundByRound.ChallengeBounds
import ArkLibTest.Interactive.BCS.General.InteractiveCommitment

/-!
# Tests of interactive commitments that send an encoding

Checks of `ArkLib.Interactive.BCS.General.EncodingCommitment` on lines `a + b * t` over `ℕ`, with
the runner `commitThenOpen` of `ArkLibTest.Interactive.BCS.General.InteractiveCommitment`.

* `tableCommitment` sends the table of values of the line as its oracle message, and its batch
  opening has no move: the verifier queries the table at each point of the claims. The honest run
  accepts right claims and no claims, and it rejects a wrong claim.
* `trusting` sends the same table, and its batch opening accepts every claim after one message.
  `InteractiveCommitment.ofEncoding_correct` proves it correct from
  `acceptMessage_surelyAccepts`. It also accepts a wrong claim, so it is not sound.
* `lineCommitment` sends the line itself as its oracle message, read at one point per query, and
  opens by queries to it. `ofEncoding_rbrSecure` proves it round-by-round secure with zero errors
  and no open hypothesis: an accepting opening shows that the claims are right for the line sent.
* The premise of `ofEncoding_rbrSecure` fails for `tableCommitment` with the relation that the
  table is the table of the line. The opening has no challenge, and its verifier accepts the
  empty batch of claims on the table of squares, which is the table of no line
  (`OracleVerifier.not_rbrKnowledgeSoundnessUsing_of_noChallenge`).
* The main statements depend only on the standard axioms.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.EncodingCommitmentTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open Interactive.BCS.General.InteractiveCommitmentTests
open scoped ENNReal

/-- A table of numbers, read at one point per query. -/
abbrev tableInterface : OracleInterface (ℕ → ℕ) := ⟨ℕ, ℕ →ₒ ℕ, fun f t => f t⟩

/-- The oracles that an opening reads: the table sent in the commit phase. -/
abbrev tableOracles : OracleBundle := encodingBundle (ℕ → ℕ) tableInterface

/-- **The opening by table queries.** It has no move. For each claim in order, the verifier
queries the table at the point and compares the answer with the claimed value. -/
def tableOpening {ι : Type} {ambient : OracleSpec.{0, 0} ι} :
    BatchOpening ambient tableOracles Line lineInterface where
  spec _ := .done
  prover _ _ := pure ⟨⟩
  verifier c :=
    { verify := fun _ w => checkClaims (I := lineInterface)
        (fun t => liftM ((ambient + (pathBundle tableOracles OracleProtocolSpec.done
          w.path).spec).query (.inr (.inl (.inl t))))) c.1 c.2
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- The commitment that sends the table of values of the line and opens by table queries. -/
abbrev tableCommitment {ι : Type} (ambient : OracleSpec.{0, 0} ι) :
    InteractiveCommitment ambient Line lineInterface :=
  .ofEncoding (ℕ → ℕ) tableInterface Line.eval tableOpening

-- Right claims and no claims are accepted, and a wrong claim is rejected. The verifier makes no
-- ambient query.
/-- info: [some (true, []), some (true, []), some (false, [])] -/
#guard_msgs in
#eval claimsToRun.map (commitThenOpen (tableCommitment audit) (1, 2))

/-! ### Correctness -/

/-- **The trusting opening.** The prover sends `()`, and the verifier accepts. -/
def trustingOpening {ι : Type} {ambient : OracleSpec.{0, 0} ι} :
    BatchOpening ambient tableOracles Line lineInterface where
  spec _ := .message PUnit fun _ => .done
  prover _ _ := announceProver ⟨⟩
  verifier _ := AmbientOracleVerifier.acceptMessage ambient PUnit tableOracles

/-- The commitment that sends the table of values and accepts every claim. -/
abbrev trusting {ι : Type} (ambient : OracleSpec.{0, 0} ι) :
    InteractiveCommitment ambient Line lineInterface :=
  .ofEncoding (ℕ → ℕ) tableInterface Line.eval trustingOpening

-- The trusting commitment accepts every claim, the wrong one too.
/-- info: [some (true, []), some (true, []), some (true, [])] -/
#guard_msgs in
#eval claimsToRun.map (commitThenOpen (trusting audit) (1, 2))

/-- The trusting commitment is correct with error zero: its honest opening surely accepts. -/
example {ι : Type} {ambient : OracleSpec.{0, 0} ι} (table : QueryImpl ambient Id) :
    (trusting ambient).Correct table 0 :=
  InteractiveCommitment.ofEncoding_correct _ table fun _ _ _ _ => acceptMessage_surelyAccepts _ _

/-! ### Security -/

/-- A line is determined by its table of values. -/
theorem eval_injective : Function.Injective Line.eval := by
  intro l l' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Line.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1
  exact Prod.ext h0 (by omega)

/-- The relation in which a checkpoint commits to the line whose table it sent. Binding never
fails. -/
abbrev tableRelation :
    CommitmentRelation (tableCommitment []ₒ).Checkpoint Line :=
  InteractiveCommitment.encodingRelation (encode := Line.eval) tableOpening
    fun f line => f = line.eval

/-- The relation `tableRelation` never reports broken binding. -/
example (c : (tableCommitment []ₒ).Checkpoint) : tableRelation.bindingBroken c = False := rfl

/-- The empty batch of claims. -/
def noClaims : BCS.Claim lineInterface := ⟨[], fun i => i.elim0⟩

/-- The table of squares `t ↦ t²`. -/
def squares : ℕ → ℕ := fun t => t * t

/-- The table of squares is the table of no line: a line through `(0, 0)` and `(1, 1)` has the
value `2` at `2`, not `4`. -/
theorem squares_ne_eval (line : Line) : squares ≠ line.eval := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [squares, Line.eval] at h0 h1 h2
  omega

/-- **The opening by table queries is not knowledge sound on arbitrary tables.** Its verifier
accepts the empty batch of claims on the table of squares without a challenge, and no line has
that table. So no draw and no error make it round-by-round knowledge sound, and the premise of
`ofEncoding_rbrSecure` fails for `tableCommitment`. -/
example (draw : ChallengeDraw ((tableOpening (ambient := []ₒ)).spec noClaims))
    (ε : ChallengeNode oracleRoles ((tableOpening (ambient := []ₒ)).spec noClaims) → ℝ≥0∞) :
    ¬ OracleVerifier.rbrKnowledgeSoundnessUsing
        ((tableOpening (ambient := []ₒ)).verifier noClaims).toOracleVerifier draw
        {z | z.1.2.1 = Line.eval z.2 ∧ noClaims.2 = lineInterface.batch.answer z.2 noClaims.1}
        (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε :=
  OracleVerifier.not_rbrKnowledgeSoundnessUsing_of_noChallenge (⟨⟩, (squares, ()))
    (fun line h => squares_ne_eval line (And.left h)) ⟨⟩ ⟨⟩
    ((OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mpr
      ⟨⟨⟩, (AmbientOracleVerifier.toOracleVerifier_verifyWith_eq _ _ _ _).trans
        (simulateQ_pure _ _), trivial⟩)
    rfl

/-- A line, read at one point per query. -/
abbrev lineOracles : OracleBundle := encodingBundle Line lineInterface

/-- **The opening by line queries.** It has no move. For each claim in order, the verifier
queries the line sent in the commit phase at the point and compares the answer with the claimed
value. -/
def lineOpening : BatchOpening []ₒ lineOracles Line lineInterface where
  spec _ := .done
  prover _ _ := pure ⟨⟩
  verifier c :=
    { verify := fun _ w => checkClaims (I := lineInterface)
        (fun t => liftM (([]ₒ + (pathBundle lineOracles OracleProtocolSpec.done
          w.path).spec).query (.inr (.inl (.inl t))))) c.1 c.2
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- The commitment that sends the line itself and opens by line queries. -/
abbrev lineCommitment : InteractiveCommitment []ₒ Line lineInterface :=
  .ofEncoding Line lineInterface id lineOpening

/-- The relation in which a checkpoint commits to the line that it sent. -/
abbrev lineRelation : CommitmentRelation lineCommitment.Checkpoint Line :=
  InteractiveCommitment.encodingRelation (encode := id) lineOpening fun m line => m = line

/-- **The opening by line queries is knowledge sound**, with error zero. An accepting run shows
that the claims are right for the line sent, and the extractor returns that line. -/
theorem lineOpening_rbrKnowledgeSoundnessUsing (c : BCS.Claim lineInterface)
    (draw : ChallengeDraw (lineOpening.spec c)) :
    (lineOpening.verifier c).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z | z.1.2.1 = z.2 ∧ c.2 = lineInterface.batch.answer z.2 c.1}
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) 0 :=
  OracleVerifier.rbrKnowledgeSoundnessUsing_of_done_of_accepts _
    (fun data : lineOracles.Data => data.1)
    (fun data : lineOracles.Data => c.2 = lineInterface.batch.answer data.1 c.1)
    (fun stmt w data t hv => by
      have hrun := (AmbientOracleVerifier.toOracleVerifier_verifyWith_eq
        (lineOpening.verifier c) stmt w data).symm.trans hv
      refine checkClaims_eq_batch_answer _ _ data.1.1 (fun q => ?_) c.1 c.2 t hrun
      exact (simulateQ_spec_query _ _).trans rfl)
    (fun _ hgood => by exact ⟨rfl, hgood⟩) draw _

/-- `lineCommitment` is round-by-round secure with zero binding and opening errors. -/
example : lineCommitment.RbrSecure lineRelation 0 (fun _ _ _ => 0) :=
  InteractiveCommitment.ofEncoding_rbrSecure _ (fun m line => m = line)
    (fun _ _ _ h h' => h.symm.trans h') (fun _ _ => 0)
    fun c draw _ => lineOpening_rbrKnowledgeSoundnessUsing c draw

/-! ### Axioms -/

/--
info: 'Interactive.BCS.General.InteractiveCommitment.ofEncoding_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InteractiveCommitment.ofEncoding_correct

/--
info: 'Interactive.BCS.General.EncodingCommitmentTests.lineOpening_rbrKnowledgeSoundnessUsing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lineOpening_rbrKnowledgeSoundnessUsing

/--
info: 'Interactive.BCS.General.InteractiveCommitment.ofEncoding_rbrSecure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InteractiveCommitment.ofEncoding_rbrSecure

/--
info: 'Interactive.BCS.General.scriptOpening_surelyAccepts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scriptOpening_surelyAccepts

/--
info: 'Interactive.BCS.General.scriptOpenVerifier_rbrKnowledgeSoundnessUsing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scriptOpenVerifier_rbrKnowledgeSoundnessUsing

end Interactive.BCS.General.EncodingCommitmentTests
