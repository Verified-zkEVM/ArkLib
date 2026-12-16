/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol.Deferred

/-!
# A WHIR telescope of two ordinary levels

Tests of `ArkLib.ProofSystem.Whir.Protocol.Chain` on the telescope
`.cons level17 (.cons second (.nil C1))`. The second level samples the folded message in two
sequential out-of-domain steps (`OodMode.seq 2`) and announces the folded values at the read
positions (`ReplyMode.announce`). The closing stage `Deferred.stage` runs in both terminal modes.

* The verifier accepts the honest run in both modes, and the two out-of-domain challenges differ.
* A false input claim fails the terminal check in direct mode. In deferred mode the verifier
  accepts it and returns a residual claim that fails on the final message.
* A changed answer of the second out-of-domain step fails the terminal check.
* Changed announced symbols fail the check "expected symbols".
* `complete` proves `WhirComplete` in both modes, and `whir_perfectlyComplete` applies.

## References

* `ArkLibTest.ProofSystem.Whir.Protocol` supplies the first level and the eight-entry message.
* `ArkLibTest.ProofSystem.Whir.Protocol.Deferred` supplies the closing stage.
-/

namespace WhirProtocolTest.TwoLevel

open Whir Interactive Interactive.Choreo Interaction OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The second level folds the row bit of the first new word and commits one row under `C1`. It
samples the folded message in two sequential steps and announces the folded values at the three
positions. Its six claims fit the arity. -/
abbrev second : LevelSpec F17 1 0 C1 C1 :=
  { level17 with
    R := FoldingRound.scalar F17 (Fin 6) 1
    ood := OutOfDomainSample.monomial dom17 1
    oodMode := .seq 2
    replyMode := .announce
    arity := 6
    batch := BatchSchedule.power F17 6 }

/-- The levels `level17` and `second`, closed by `Deferred.stage mode`. -/
abbrev spec (mode : TerminalMode) : WhirSpec F17 D6 1 C2 :=
  { whir17 with
    kf := 0
    levels := .cons level17 (.cons second (.nil C1))
    close := Deferred.stage mode }

/-- The scalar round of the second level draws no pre-challenge. -/
instance : SampleableType second.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
/-- The scalar round of the second level draws a field element. -/
instance : SampleableType second.R.Chal := inferInstanceAs (SampleableType F17)

/-- The levels of `spec mode` have uniform challenges. This instance unfolds the recursion of
`whirLevelsSpec`, which instance search does not unfold. -/
instance (mode : TerminalMode) : HasUniformChallenges (whirLevelsSpec (spec mode).levels) :=
  inferInstanceAs (HasUniformChallenges
    (PFunctor.FreeM.append (levelSpec level17) fun _ =>
      PFunctor.FreeM.append (levelSpec second) fun _ => OracleProtocolSpec.done))

/-- Coins that count the draws: draw `i` from `Fin (n + 1)` is `(i + 2) % (n + 1)`. Field draws
with `i < 15` are distinct and nonzero, which covers every field draw of the runs below. -/
def countCoins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := modifyGet fun i => (⟨(i + 2) % (n + 1), Nat.mod_lt _ n.succ_pos⟩, i + 1)

/-- The public coins, which the honest provers of the stages never read. -/
def publicCoins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := pure ⟨0, n.succ_pos⟩

/-- The honest run of `whir (spec mode)` on the claim `cl`, the word `word8` and the message `m8`.
One counter numbers all draws of the run, and the two out-of-domain challenges differ. -/
def run (mode : TerminalMode) (cl : LinearClaim F17 (1 + (1 + 1))) :=
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec (spec mode))) (StateM ℕ) :=
    ⟨fun c => simulateQ countCoins (uniformDraw (whirSpec (spec mode)) c)⟩
  (simulateQ (publicCoins + draw)
    ((Choreo.oracleReduction (whir (spec mode))).runOutcome cl word8 m8)).run' 0

/-- The names of the checks that fail when the verifier of `spec mode` replays `t` on `cl`. -/
def failed (mode : TerminalMode) (cl : LinearClaim F17 (1 + (1 + 1)))
    (t : OracleTranscript (whirSpec (spec mode))) : List String :=
  (((whir (spec mode) cl).eval word8 t).1.filter (!·.holds)).map (·.name)

/-- The transcript `t` with the part of the second level changed by `f`. -/
def mapSecond (mode : TerminalMode)
    (f : OracleTranscript (levelSpec second) → OracleTranscript (levelSpec second))
    (t : OracleTranscript (whirSpec (spec mode))) : OracleTranscript (whirSpec (spec mode)) :=
  let sp := Generic.Transcript.split (whirLevelsSpec (spec mode).levels)
    (fun _ => closeSpec (Deferred.stage mode)) t
  let s₁ := Generic.Transcript.split (levelSpec level17)
    (fun _ => whirLevelsSpec (Levels.cons second (.nil C1))) sp.1
  let s₂ := Generic.Transcript.split (levelSpec second) (fun _ => OracleProtocolSpec.done) s₁.2
  Generic.Transcript.append (whirLevelsSpec (spec mode).levels)
    (fun _ => closeSpec (Deferred.stage mode))
    (Generic.Transcript.append (levelSpec level17)
      (fun _ => whirLevelsSpec (Levels.cons second (.nil C1))) s₁.1
      (Generic.Transcript.append (levelSpec second) (fun _ => OracleProtocolSpec.done)
        (f s₂.1) s₂.2))
    sp.2

/-- The transcript `t` with the answer of the second out-of-domain step increased by one. -/
def withAnswer (mode : TerminalMode) : OracleTranscript (whirSpec (spec mode)) →
    OracleTranscript (whirSpec (spec mode)) :=
  mapSecond mode fun t =>
    let ⟨p, m, c, w, z₁, a₁, z₂, a₂, rest⟩ := t
    ⟨p, m, c, w, z₁, a₁, z₂, (show Fin 1 → F17 from a₂) + 1, rest⟩

/-- The transcript `t` with every announced symbol of the second level increased by one. -/
def withSymbols (mode : TerminalMode) : OracleTranscript (whirSpec (spec mode)) →
    OracleTranscript (whirSpec (spec mode)) :=
  mapSecond mode fun t =>
    let ⟨p, m, c, w, z₁, a₁, z₂, a₂, q, syms, rest⟩ := t
    ⟨p, m, c, w, z₁, a₁, z₂, a₂, q, (show List F17 from syms).map (· + 1), rest⟩

/-! ## Runs -/

-- The verifier accepts the honest run in both modes and no check fails. The second level draws
-- two different out-of-domain challenges.
/-- info: ([], true, [], true, 10, 11) -/
#guard_msgs in
#eval
  let ⟨_, _, _, _, _, _, _, _, _, _, z₁, _, z₂, _⟩ := (run .direct cl8).1
  (failed .direct cl8 (run .direct cl8).1, (run .direct cl8).2.2.isSome,
    failed .deferred cl8 (run .deferred cl8).1, (run .deferred cl8).2.2.isSome, z₁, z₂)

-- A false claim fails the terminal check in direct mode, and the verifier rejects it. In deferred
-- mode no check fails and the verifier accepts. Its residual claim holds on the final message for
-- the true claim and fails for the false claim.
/-- info: (["direct sum"], false, [], some true, some false) -/
#guard_msgs in
#eval
  let residual (cl : LinearClaim F17 (1 + (1 + 1))) : Option Bool :=
    match (run .deferred cl).2.2 with
    | some ((rc, low), _) => some (holds rc low)
    | none => none
  (failed .direct bad8 (run .direct bad8).1, (run .direct bad8).2.2.isSome,
    failed .deferred bad8 (run .deferred bad8).1, residual cl8, residual bad8)

-- A changed answer of the second out-of-domain step changes one batched claim, and the terminal
-- check fails. Changed announced symbols fail the check against the folded columns.
/-- info: (["direct sum"], ["expected symbols"]) -/
#guard_msgs in
#eval
  let t := (run .direct cl8).1
  (failed .direct cl8 (withAnswer .direct t), failed .direct cl8 (withSymbols .direct t))

/-! ## Completeness -/

/-- The second level maps rows of two coefficients to one row of two, and its six claims fit the
arity. -/
private theorem second_complete : LevelComplete second 2 2 where
  encoding := ⟨ProductEncoding.monomial dom17 1, rfl, rfl, FoldingRound.scalar_complete _⟩
  headroom := le_rfl
  rows _ _ := rowsSupportLT_two_pow (c := 1) 0 _
  arity ch := by
    change 1 + 2 * 1 + (List.ofFn ch).length ≤ 6
    simp

/-- The closing stage is complete on rows of two coefficients in both modes. -/
private theorem close_complete (mode : TerminalMode) : CloseComplete (Deferred.stage mode) 2 :=
  ⟨⟨ProductEncoding.monomial dom17 1, rfl, rfl, FoldingRound.scalar_complete _⟩, le_rfl,
    by intro h; cases h⟩

/-- The two-level telescope is complete on every message in both modes. -/
theorem complete (mode : TerminalMode) : WhirComplete (spec mode) 4 :=
  ⟨2, ⟨2, level17_complete, ⟨2, second_complete, rfl⟩⟩, close_complete mode⟩

/-- The composed completeness theorem applies to the two-level telescope. -/
example (mode : TerminalMode) :
    PerfectlyComplete (whir (spec mode)) (honestRel C2 1 4) closeHonestOut :=
  whir_perfectlyComplete (spec mode) (complete mode)

/--
info: 'WhirProtocolTest.TwoLevel.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete

end WhirProtocolTest.TwoLevel
