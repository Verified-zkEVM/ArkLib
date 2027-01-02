/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.BCS.General.ClaimByClaimOpening
import ArkLibTest.Commitments.InteractiveCommitment.EncodingCommitment

/-!
# Tests of opening a batch of claims one claim at a time

Checks of `ArkLib.Interactive.BCS.General.ClaimByClaimOpening` on lines `a + b * t` over `ℕ`,
committed by their tables of values, with the runner `commitThenOpen` of
`ArkLibTest.Interactive.BCS.General.InteractiveCommitment`.

* `recordedOpening` opens one claim `line(t) = a`: the verifier records the point `t` with the
  ambient oracle, queries the table at `t` and compares. `ClaimOpening.toBatchOpening` runs it
  once per claim. The recorded points show that the claims are opened in order and that the
  verifier stops at the first wrong claim. For no claims, the prover sends the value at `0`, and
  the verifier opens that claim.
* The protocol of a batch is the single protocols one after the other (checked by `rfl`).
* `ClaimOpening.toBatchOpening_surelyAccepts` and `InteractiveCommitment.ofEncoding_correct` prove
  the trusting single opening correct after batching.
* `lineClaimOpening` opens one claim by a query to the line itself, sent in the commit phase.
  Its single opening is knowledge sound with error zero, so
  `ClaimOpening.toBatchOpening_rbrKnowledgeSoundnessUsing` applies to it with no open hypothesis.
* The premise of that theorem fails for `checkedOpening`, which queries an arbitrary table. Its
  verifier accepts the claim `t(2) = 4` on the table of squares without a challenge, and no line
  has that table (`OracleVerifier.not_rbrKnowledgeSoundnessUsing_of_noChallenge`).
* The main statements depend only on the standard axioms.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.ClaimByClaimOpeningTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open Interactive.BCS.General.InteractiveCommitmentTests
open Interactive.BCS.General.EncodingCommitmentTests
open scoped ENNReal

/-- **The opening of one claim** `line(t) = a`. It has no move. The verifier records the point
`t` with the ambient oracle, then queries the table at `t` and compares the answer with `a`. -/
def recordedOpening : ClaimOpening audit tableOracles Line lineInterface where
  spec _ _ := .done
  prover _ _ _ := pure ⟨⟩
  verifier t a :=
    { verify := fun _ w => do
        let _ ← (liftM ((audit + (pathBundle tableOracles OracleProtocolSpec.done
          w.path).spec).query (.inl t)) : OptionT (OracleComp (audit + (pathBundle tableOracles
            OracleProtocolSpec.done w.path).spec)) Unit)
        checkClaims (I := lineInterface)
          (fun q => liftM ((audit + (pathBundle tableOracles OracleProtocolSpec.done
            w.path).spec).query (.inr (.inl (.inl q))))) [t] fun _ => a
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- The commitment that sends the table of values and opens the claims one at a time with
`recordedOpening`, with the point `0` for no claims. -/
abbrev recordedCommitment : InteractiveCommitment audit Line lineInterface :=
  .ofEncoding (ℕ → ℕ) tableInterface Line.eval (recordedOpening.toBatchOpening (0 : ℕ))

-- The claims are opened in order, repetitions included. No claims open the value at `0`. The
-- verifier stops at the first wrong claim.
/-- info: [some (true, [4, 5, 4]), some (true, [0]), some (false, [0, 3])] -/
#guard_msgs in
#eval claimsToRun.map (commitThenOpen recordedCommitment (1, 2))

/-- The protocol of two claims is the protocol of the first, then that of the second. -/
example (a : lineInterface.batch.spec ([4, 5] : List ℕ)) :
    ClaimOpening.claimsSpec recordedOpening (0 : ℕ) ([4, 5] : List ℕ) a =
      (recordedOpening.spec (4 : ℕ) (a 0)).append fun _ =>
        recordedOpening.spec (5 : ℕ) (a 1) :=
  rfl

/-- The protocol of no claims is one message, the value at `0`, and then the opening of that
claim. -/
example (a : lineInterface.batch.spec []) :
    ClaimOpening.claimsSpec recordedOpening (0 : ℕ) [] a =
      (OracleProtocolSpec.message ℕ fun _ => .done).append fun path =>
        recordedOpening.spec (0 : ℕ) path.1 :=
  rfl

/-! ### Correctness -/

/-- **The trusting single opening.** The prover sends `()`, and the verifier accepts. -/
def trustingClaim {ι : Type} {ambient : OracleSpec.{0, 0} ι} :
    ClaimOpening ambient tableOracles Line lineInterface where
  spec _ _ := .message PUnit fun _ => .done
  prover _ _ _ := announceProver ⟨⟩
  verifier _ _ := AmbientOracleVerifier.acceptMessage ambient PUnit tableOracles

/-- The trusting single opening, batched, gives a correct commitment with error zero. -/
example {ι : Type} {ambient : OracleSpec.{0, 0} ι} (table : QueryImpl ambient Id) :
    (InteractiveCommitment.ofEncoding (ambient := ambient) (ℕ → ℕ) tableInterface Line.eval
      (trustingClaim.toBatchOpening (0 : ℕ))).Correct table 0 :=
  InteractiveCommitment.ofEncoding_correct _ table fun line queries oracles _ =>
    ClaimOpening.toBatchOpening_surelyAccepts _ (0 : ℕ) line oracles
      (fun _ => acceptMessage_surelyAccepts _ _) queries

/-! ### Security -/

/-- **The opening of one claim without the record**, in the empty ambient, as the soundness
theorem asks. It has no move. The verifier queries the table at `t` and compares the answer with
`a`. -/
def checkedOpening : ClaimOpening []ₒ tableOracles Line lineInterface where
  spec _ _ := .done
  prover _ _ _ := pure ⟨⟩
  verifier t a :=
    { verify := fun _ w => checkClaims (I := lineInterface)
        (fun q => liftM (([]ₒ + (pathBundle tableOracles OracleProtocolSpec.done
          w.path).spec).query (.inr (.inl (.inl q))))) [t] fun _ => a
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- **The single opening by table queries is not knowledge sound on arbitrary tables.** Its
verifier accepts the claim `t(2) = 4` on the table of squares without a challenge, and no line
has that table. So no draw and no error make it round-by-round knowledge sound, and the premise
of `ClaimOpening.toBatchOpening_rbrKnowledgeSoundnessUsing` fails for `checkedOpening`. -/
example (draw : ChallengeDraw (checkedOpening.spec (2 : ℕ) (4 : ℕ)))
    (ε : ChallengeNode oracleRoles (checkedOpening.spec (2 : ℕ) (4 : ℕ)) → ℝ≥0∞) :
    ¬ (checkedOpening.verifier (2 : ℕ) (4 : ℕ)).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z | z.1.2.1 = Line.eval z.2 ∧ (4 : ℕ) = lineInterface.answer z.2 (2 : ℕ)}
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε :=
  OracleVerifier.not_rbrKnowledgeSoundnessUsing_of_noChallenge (⟨⟩, (squares, ()))
    (fun line h => squares_ne_eval line (And.left h)) ⟨⟩ ⟨⟩
    ((OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mpr
      ⟨⟨⟩, (AmbientOracleVerifier.toOracleVerifier_verifyWith_eq _ _ _ _).trans rfl, trivial⟩)
    rfl

/-- **The opening of one claim by a query to the line** `line(t) = a`, in the empty ambient. It is
`lineOpening` on the single claim: it has no move, and the verifier queries the line sent in the
commit phase at `t` and compares the answer with `a`. -/
def lineClaimOpening : ClaimOpening []ₒ lineOracles Line lineInterface where
  spec t a := lineOpening.spec ⟨[t], fun _ => a⟩
  prover x t a := lineOpening.prover x ⟨[t], fun _ => a⟩
  verifier t a := lineOpening.verifier ⟨[t], fun _ => a⟩

/-- **The single opening by a line query is knowledge sound**, with error zero. An accepting run
shows that the claim is right for the line sent, and the extractor returns that line. -/
theorem lineClaimOpening_rbrKnowledgeSoundnessUsing (t a : ℕ)
    (draw : ChallengeDraw (lineClaimOpening.spec t a)) :
    (lineClaimOpening.verifier t a).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z | z.1.2.1 = z.2 ∧ a = lineInterface.answer z.2 t}
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) 0 :=
  OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput
    (fun _ hz => by exact ⟨hz.1, congrFun hz.2 ⟨0, Nat.zero_lt_one⟩⟩)
    (lineOpening_rbrKnowledgeSoundnessUsing ⟨[t], fun _ => a⟩ draw)

/-- Every batch opening of `lineClaimOpening` is round-by-round knowledge sound for the claims
about the line sent, with the errors of `ClaimOpening.claimsError` for zero single errors. -/
example (c : BCS.Claim lineInterface)
    (draw : ChallengeDraw ((lineClaimOpening.toBatchOpening (0 : ℕ)).spec c))
    (hdraw : draw.IsUniform) :
    ((lineClaimOpening.toBatchOpening (0 : ℕ)).verifier c).toOracleVerifier
      |>.rbrKnowledgeSoundnessUsing
      draw {z | z.1.2.1 = z.2 ∧ c.2 = lineInterface.batch.answer z.2 c.1}
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
      (ClaimOpening.claimsError lineClaimOpening (0 : ℕ) (fun _ _ => 0) c.1 c.2) :=
  ClaimOpening.toBatchOpening_rbrKnowledgeSoundnessUsing lineClaimOpening (0 : ℕ)
    (fun data line => data.1 = line) (fun _ _ _ h h' => h.symm.trans h') (fun _ _ => 0)
    (fun t a draw _ => lineClaimOpening_rbrKnowledgeSoundnessUsing t a draw) c draw hdraw

/-- The commitment that sends the line and opens the claims one at a time with
`lineClaimOpening` is round-by-round secure with zero binding error. -/
example : (InteractiveCommitment.ofEncoding Line lineInterface id
      (lineClaimOpening.toBatchOpening (0 : ℕ))).RbrSecure
      (InteractiveCommitment.encodingRelation (encode := id)
        (lineClaimOpening.toBatchOpening (0 : ℕ)) fun m line => m = line) 0
      (fun _ c => ClaimOpening.claimsError lineClaimOpening (0 : ℕ) (fun _ _ => 0) c.1 c.2) :=
  InteractiveCommitment.ofEncoding_rbrSecure _ (fun m line => m = line)
    (fun _ _ _ h h' => h.symm.trans h')
    (fun c => ClaimOpening.claimsError lineClaimOpening (0 : ℕ) (fun _ _ => 0) c.1 c.2)
    fun c draw hdraw =>
      ClaimOpening.toBatchOpening_rbrKnowledgeSoundnessUsing lineClaimOpening (0 : ℕ)
        (fun data line => data.1 = line) (fun _ _ _ h h' => h.symm.trans h') (fun _ _ => 0)
        (fun t a draw _ => lineClaimOpening_rbrKnowledgeSoundnessUsing t a draw) c draw hdraw

/-! ### Axioms -/

/--
info: 'Interactive.BCS.General.ClaimOpening.claimsVerifier_rbrKnowledgeSoundnessUsing' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ClaimOpening.claimsVerifier_rbrKnowledgeSoundnessUsing

/--
info: 'Interactive.BCS.General.ClaimOpening.claimsOpening_surelyAccepts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ClaimOpening.claimsOpening_surelyAccepts

/--
info: 'Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness

end Interactive.BCS.General.ClaimByClaimOpeningTests
