/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.BindLaws
import ArkLib.Interactive.Choreo.Lift
import ArkLib.Interactive.Choreo.Soundness
import ArkLibTest.Interactive.Choreo.Basic

/-!
# Tests for context lifting

The example lifts a one-message script `inner` into a larger context. The outer statement is a
pair `(t, u)` and the outer witness is a pair `(a, b)`. The inner script sees the claim `t` and
the witness `a` only: it sends `t + a`, checks that the message is at least `t`, and outputs the
message with the witness `a + 1`. The lift `pairLift` carries `u` and `b` around the inner script
unchanged.

1. `run y ← (inner).liftContext pairLift` elaborates in a `protocol` block, and the block is
   `Choreo.bind` of `Choreo.liftContext` by `rfl`.
2. Evaluation of the outer script, by `rfl`.
3. Perfect completeness of the outer script, from that of `inner` through
   `Choreo.PerfectlyComplete.liftContext`, and completeness of its oracle reduction.
4. Round-by-round soundness of the outer script, from that of `inner` through
   `Choreo.liftContext_rbrSoundness` and `Choreo.rbrSoundness_bind`.
5. Runs of the honest prover and of the verifier.
6. The new theorems use only the standard axioms.
-/

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

namespace Choreo.LiftTests

open Choreo.BasicTests

/-! ### 1. A lifted script in a block -/

/-- The protocol of the inner script: one public message. -/
abbrev msgProto : OracleProtocol := OracleProtocol.message ℕ fun _ => OracleProtocol.done

/-- The protocol of the outer script: the inner protocol, then the empty tail. -/
abbrev outerProto : OracleProtocol := FreeM.append msgProto fun _ => OracleProtocol.done

/-- The inner script: on the claim `t` and the witness `a`, the prover sends `t + a`, the verifier
checks that the message is at least `t`, and both output the message. The final witness is
`a + 1`. -/
def inner : OracleScript ℕ .empty ℕ .empty msgProto ℕ ℕ :=
  protocol
    input t, witness a
    prover sends g : ℕ := t + a
    verifier checks "ge" : t ≤ g
    output g, witness a + 1

/-- The lift of `inner` to the statement `(t, u)` and the witness `(a, b)`. The inner script runs
on `t` and `a`. Its output statement `g` becomes `(g, u)`, and its final witness `a'` becomes
`(a', b)`. The oracles stay the same (the default `oracles` field). -/
def pairLift : ContextLift (ℕ × ℕ) ℕ (ℕ × ℕ) ℕ .empty .empty (ℕ × ℕ) ℕ (ℕ × ℕ) ℕ where
  proj x := x.1
  lift x g := (g, x.2)
  get _ w := w.1
  put _ w a' := (a', w.2)

/-- The tail of the outer script outputs `(g + u, u)` and keeps the witness. -/
def tail : OracleScript (ℕ × ℕ) .empty (ℕ × ℕ) .empty OracleProtocol.done (ℕ × ℕ) (ℕ × ℕ) :=
  protocol
    input (g, u), witness w
    output (g + u, u), witness w

/-- The outer script: the lifted `inner`, then `tail`. -/
def outer : OracleScript (ℕ × ℕ) .empty (ℕ × ℕ) .empty outerProto (ℕ × ℕ) (ℕ × ℕ) :=
  protocol
    input x
    run y ← (inner).liftContext pairLift
    run tail

/-- The `run` line of the outer script is `Choreo.bind` of the lifted script. -/
theorem outer_eq : outer = fun x => (Choreo.liftContext inner pairLift x).bind fun y => tail y :=
  rfl

/-- A block whose only line after the input is the lifted script is the lifted script. -/
example : (protocol
    input x
    run (inner).liftContext pairLift : OracleScript (ℕ × ℕ) .empty (ℕ × ℕ) .empty msgProto
      (ℕ × ℕ) (ℕ × ℕ)) = Choreo.liftContext inner pairLift :=
  rfl

/-! ### 2. Evaluation -/

/-- On the message `g`, the outer script checks `t ≤ g` and outputs `(g + u, u)`. -/
theorem eval_outer (t u g : ℕ) :
    (outer (t, u)).eval ()
        (Generic.Transcript.append msgProto (fun _ => OracleProtocol.done) ⟨g, ⟨⟩⟩ ⟨⟩) =
      ([⟨"ge", decide (t ≤ g)⟩], (g + u, u), ()) :=
  rfl

/-! ### 3. Completeness -/

/-- Every honest run of `inner` accepts. -/
theorem inner_perfectlyComplete : PerfectlyComplete inner Set.univ Set.univ := by
  intro stmt w _ obs hobs
  simp only [jointRun, inner, jointRunAux_send, jointRunAux_proverUpdate, jointRunAux_finish,
    liftUnif_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hobs
  obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hobs
  simp

/-- Every honest run of `tail` accepts. -/
theorem tail_perfectlyComplete : PerfectlyComplete tail Set.univ Set.univ := by
  intro stmt w _ obs hobs
  simp only [jointRun, tail, jointRunAux_proverUpdate, jointRunAux_finish,
    liftUnif_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hobs
  subst hobs
  simp

/-- **Completeness of the outer script**, from that of `inner` through the lift. -/
theorem outer_perfectlyComplete : PerfectlyComplete outer Set.univ Set.univ := by
  rw [outer_eq]
  exact PerfectlyComplete.bind
    (inner_perfectlyComplete.liftContext (L := pairLift) (fun _ _ _ _ => trivial)
      fun _ _ _ _ _ _ _ => trivial)
    tail_perfectlyComplete

/-- The oracle reduction of the outer script is complete with error `0`. -/
example (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles outerProto)) :
    (oracleReduction outer).completeness oracle Set.univ Set.univ 0 :=
  outer_perfectlyComplete.completeness oracle

/-! ### 4. Round-by-round soundness -/

/-- **Round-by-round soundness of the outer script.** If `inner` is round-by-round sound from
`innerLang` to `innerOut`, and `tail` from the lifted output language to `outLang`, the outer
script is round-by-round sound from the outer statements whose claim is in `innerLang` to
`outLang`. -/
example {innerLang : Set (ℕ × OracleBundle.empty.Data)}
    {innerOut : Set (OracleVerifier.Output ℕ .empty)}
    {outLang : Set (OracleVerifier.Output (ℕ × ℕ) .empty)}
    {draw₂ : QueryImpl (challengeSpec oracleRoles OracleProtocol.done) ProbComp}
    {draw : QueryImpl (challengeSpec oracleRoles msgProto) ProbComp}
    {ε : ChallengeNode oracleRoles msgProto → ℝ≥0∞}
    {ε₂ : ChallengeNode oracleRoles OracleProtocol.done → ℝ≥0∞}
    (h₁ : (oracleVerifier inner).rbrSoundness innerLang innerOut draw ε)
    (h₂ : (oracleVerifier tail).rbrSoundness {o | (o.1.1, o.2) ∈ innerOut} outLang draw₂ ε₂) :
    (oracleVerifier outer).rbrSoundness {z | (z.1.1, z.2) ∈ innerLang} outLang
      ⟨combineDraw oracleRoles msgProto (fun _ => OracleProtocol.done) draw fun _ => draw₂⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles msgProto (fun _ => OracleProtocol.done) ε
        fun _ => ε₂) := by
  rw [outer_eq]
  exact rbrSoundness_bind _ _
    (liftContext_rbrSoundness inner pairLift ⟨fun _ h => h, fun _ _ _ _ _ h => h⟩ h₁) h₂

/-! ### 5. Runs -/

/-- The challenge handler of `outerProto`, which has no challenges. -/
def outerChallenges : QueryImpl (challengeSpec oracleRoles outerProto) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The honest run of the outer script on the statement `(t, u)` and the witness `(a, b)`: the
message, the prover's output statement and final witness, and the verifier's output statement,
`none` if it rejects. -/
def runOuter (t u a b : ℕ) : ℕ × (ℕ × ℕ) × (ℕ × ℕ) × Option (ℕ × ℕ) :=
  let o := Id.run (simulateQ (detUnifImpl + outerChallenges)
    ((oracleReduction outer).runOutcome (t, u) () (a, b)))
  (o.1.1, o.2.1.1.1, o.2.1.2, o.2.2.map Prod.fst)

-- With `(t, u) = (3, 7)` and `(a, b) = (5, 9)`: the message is `t + a = 8`, both parties output
-- `(8 + 7, 7)`, and the final witness is `(a + 1, b) = (6, 9)`. The inner script never reads `b`.
/-- info: true -/
#guard_msgs in
#eval runOuter 3 7 5 9 == (8, (15, 7), (6, 9), some (15, 7))

/-- The verifier of the outer script on the statement `(t, u)` and the message `g`: its output
statement, `none` if it rejects. -/
def verifyOuter (t u g : ℕ) : Option (ℕ × ℕ) :=
  ((oracleVerifier outer).decisionOn ((t, u), ())
    (Generic.Transcript.append msgProto (fun _ => OracleProtocol.done) ⟨g, ⟨⟩⟩ ⟨⟩)).map Prod.fst

-- The verifier accepts the message `8 ≥ 3` and rejects the message `2 < 3`.
/-- info: true -/
#guard_msgs in
#eval verifyOuter 3 7 8 == some (15, 7) && verifyOuter 3 7 2 == none

end Choreo.LiftTests

/-! ### 6. Axioms -/

run_cmd do
  for decl in [``Interactive.Choreo.jointRunAux_liftState,
      ``Interactive.Choreo.jointRunAux_mapStmt,
      ``Interactive.Choreo.jointRun_liftContext,
      ``Interactive.Choreo.oracleVerifier_mapStmt_run,
      ``Interactive.Choreo.oracleVerifier_liftContext_agrees,
      ``Interactive.Choreo.oracleReduction_liftContext_runOutcome,
      ``Interactive.Choreo.liftContext_soundness,
      ``Interactive.Choreo.liftContext_rbrSoundness,
      ``Interactive.Choreo.liftContext_rbrKnowledgeSoundness,
      ``Interactive.Choreo.liftContext_completeness,
      ``Interactive.Choreo.PerfectlyComplete.liftState,
      ``Interactive.Choreo.PerfectlyComplete.liftContext,
      ``Interactive.Choreo.mem_support_jointRunAux_bindPath_iff,
      ``Interactive.Choreo.jointRunAux_done_bind,
      ``Interactive.Choreo.oracleVerifier_done_bind_agrees,
      ``Interactive.Choreo.append_mem_support_jointRunAux_bind_done_iff,
      ``Interactive.Choreo.oracleVerifier_bind_done_decisionOn,
      ``Interactive.Choreo.append_mem_support_jointRunAux_bind_assoc_iff,
      ``Interactive.Choreo.oracleVerifier_bind_assoc_decisionOn,
      ``Choreo.LiftTests.outer_perfectlyComplete] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
