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
pair `(t, u)` and the outer witness is a pair `(a, b)`. The inner script sees only the claim `t`
and the witness `a`. It sends `t + a`, checks that the message is at least `t`, and outputs the
message with the witness `a + 1`. The lift `pairLift` carries `u` and `b` around the inner script
unchanged.

1. `run y ← (inner).liftContext pairLift` elaborates in a `protocol` block, and the block is
   `Choreo.bind` of `Choreo.liftContext` by `rfl`.
2. Oracle routing: `routeOuter` lifts a script through the projection `OracleMap.snd` of a pair
   of input oracles. Its inner verifier queries the projected input oracle and a new oracle
   message, and the line after the lifted `run` queries the emitted output oracle. An evaluation
   theorem and runs with distinct values for the three oracles pin each route.
3. Evaluation of the outer script, by `rfl`.
4. Perfect completeness of the outer script, from that of `inner` through
   `Choreo.PerfectlyComplete.liftContext`, and completeness of its oracle reduction. The relation
   `carried` requires `b = u`, which pins the hand-through of the carried witness component.
5. Round-by-round soundness of the outer script, from that of `inner` through
   `Choreo.liftContext_rbrSoundnessUsing` and `Choreo.rbrSoundnessUsing_bind`.
6. Runs of the honest prover and of the verifier.
7. The new theorems use only the standard axioms.
-/

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

namespace Choreo.LiftTests

open Choreo.BasicTests

/-! ### 1. A lifted script in a block -/

/-- The protocol of the inner script: one public message. -/
abbrev msgProtocolSpec : OracleProtocolSpec :=
    OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done

/-- The protocol of the outer script: the inner protocol, then the empty tail. -/
abbrev outerProtocolSpec : OracleProtocolSpec :=
    FreeM.append msgProtocolSpec fun _ => OracleProtocolSpec.done

/-- The inner script, on the claim `t` and the witness `a`. The prover sends `t + a`, the verifier
checks that the message is at least `t`, and both output the message. The final witness is
`a + 1`. -/
def inner : OracleScript ℕ .empty ℕ .empty msgProtocolSpec ℕ ℕ :=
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
def tail : OracleScript (ℕ × ℕ) .empty (ℕ × ℕ) .empty OracleProtocolSpec.done (ℕ × ℕ) (ℕ × ℕ) :=
  protocol
    input (g, u), witness w
    output (g + u, u), witness w

/-- The outer script: the lifted `inner`, then `tail`. -/
def outer : OracleScript (ℕ × ℕ) .empty (ℕ × ℕ) .empty outerProtocolSpec (ℕ × ℕ) (ℕ × ℕ) :=
  protocol
    input x
    run y ← (inner).liftContext pairLift
    run tail

/-- The `run` line of the outer script is `Choreo.bind` of the lifted script. -/
theorem outer_eq : outer = fun x => (Choreo.liftContext inner pairLift x).bind fun y => tail y :=
  rfl

/-! ### 2. Oracle routing through a lift -/

section routing

/-- One oracle `ℕ → ℕ`, queried pointwise. -/
abbrev fnSlot : OracleSlot := ⟨ℕ → ℕ, OracleInterface.instFunction⟩

/-- The protocol of `routeInner`: one oracle message `ℕ → ℕ`. -/
abbrev routeProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ℕ → ℕ) OracleInterface.instFunction OracleProtocolSpec.done

/-- The inner script of the routing test, on the claim `t` and the input oracle `f`. The prover
sends the oracle `g = (· + 20)`. The verifier outputs the ordered pair `(f t, g t)` and forwards
`g`. The ordered pair tells the two answers apart: exchanging the handles of the two
queries changes the output. -/
def routeInner : OracleScript ℕ fnSlot.bundle (ℕ × ℕ) fnSlot.bundle routeProtocolSpec :=
  protocol
    input t, oracles f
    prover sends oracle g : ℕ → ℕ := fun z => z + 20
    verifier queries a : ℕ := f t
    verifier queries b : ℕ := g t
    output (a, b), oracles g

/-- The outer context has two input oracles `(f₀, f₁)`. The lift answers the inner input oracle
by `f₁`, the second one (`OracleMap.snd`, not the identity), and pairs the inner output with the
outer statement. -/
def routeLift : ContextLift ℕ ℕ ((ℕ × ℕ) × ℕ) (ℕ × ℕ) (fnSlot.bundle.sum fnSlot.bundle)
    fnSlot.bundle
    Unit Unit Unit Unit where
  proj x := x
  lift x a := (a, x)
  oracles _ := OracleMap.snd fnSlot.bundle fnSlot.bundle
  get _ _ := ()
  put _ _ _ := ()

/-- The outer script of the routing test. It runs the lifted `routeInner`, then a verifier step
that queries the output oracle `G` of the lifted script at `0`. The step is a `verifier runs` line
that names the scope `c₀` and the slot `o` of the query. The shorthand
`verifier queries z : ℕ := G (0 : ℕ)` works here too, because the lifted script outputs the fixed
bundle `fnSlot.bundle` (D15, section 8). -/
def routeOuter : OracleScript ℕ (fnSlot.bundle.sum fnSlot.bundle) (((ℕ × ℕ) × ℕ) × ℕ) .empty
    (FreeM.append routeProtocolSpec fun _ => OracleProtocolSpec.done) :=
  protocol
    input x
    run y, oracles G ← (routeInner).liftContext routeLift
    verifier runs z : ℕ := VerifierComp.query (c₀ := .base fnSlot.bundle) (o := fnSlot) G (0 : ℕ)
    output (y, z)

/-- **The routing, for all data.** On the outer oracles `(f₀, f₁)` and the oracle message `g`, the
inner verifier reads `f₁` (not `f₀`) and `g`. The suffix reads the emitted oracle `g`. -/
theorem eval_routeOuter (x : ℕ) (f₀ f₁ g : ℕ → ℕ) :
    (routeOuter x).eval (f₀, f₁)
        (Generic.Transcript.append routeProtocolSpec (fun _ => OracleProtocolSpec.done)
          ⟨g, ⟨⟩⟩ ⟨⟩) =
      ([], (((f₁ x, g x), x), g 0), ()) :=
  rfl

/-- The verifier of `routeOuter` on the statement `x`, the outer oracles `(1000 + ·, 100 + ·)` and
the oracle message `g`: its output statement, `none` if it rejects. -/
def routeVerify (x : ℕ) (g : ℕ → ℕ) : Option (((ℕ × ℕ) × ℕ) × ℕ) :=
  ((oracleVerifier routeOuter).decisionOn (x, (fun q => 1000 + q, fun q => 100 + q))
    (Generic.Transcript.append routeProtocolSpec (fun _ => OracleProtocolSpec.done) ⟨g, ⟨⟩⟩ ⟨⟩)).map
    Prod.fst

-- The three sources have distinct values. On `x = 7` and `g = (· + 20)`: `f₁ 7 = 107` (`f₀ 7`
-- would be `1007`), `g 7 = 27`, and the suffix reads `g 0 = 20`.
/-- info: true -/
#guard_msgs in
#eval routeVerify 7 (· + 20) == some (((107, 27), 7), 20)

/-- The challenge handler of the routing protocol, which has no challenges. -/
def routeChallenges : QueryImpl
    (challengeSpec oracleRoles
      (FreeM.append routeProtocolSpec fun _ => OracleProtocolSpec.done)) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The honest run of `routeOuter` on `x` and the outer oracles `(1000 + ·, 100 + ·)`: the
prover's output statement and the verifier's output statement, `none` if it rejects. -/
def routeRun (x : ℕ) : (((ℕ × ℕ) × ℕ) × ℕ) × Option (((ℕ × ℕ) × ℕ) × ℕ) :=
  let o := Id.run (simulateQ (detUnifImpl + routeChallenges)
    ((oracleReduction routeOuter).runOutcome x (fun q => 1000 + q, fun q => 100 + q) ()))
  (o.2.1.1.1, o.2.2.map Prod.fst)

/-- info: true -/
#guard_msgs in
#eval routeRun 7 == ((((107, 27), 7), 20), some (((107, 27), 7), 20))

end routing

/-! ### 3. Evaluation -/

/-- On the message `g`, the outer script checks `t ≤ g` and outputs `(g + u, u)`. -/
theorem eval_outer (t u g : ℕ) :
    (outer (t, u)).eval ()
        (Generic.Transcript.append msgProtocolSpec (fun _ => OracleProtocolSpec.done) ⟨g, ⟨⟩⟩ ⟨⟩) =
      ([⟨"ge", decide (t ≤ g)⟩], (g + u, u), ()) :=
  rfl

/-! ### 4. Completeness -/

/-- The relation that pins the carried witness component: the outer witness `(a, b)` has `b = u`
for the outer statement `(t, u)`. The lift must hand `b` through unchanged. -/
def carried : Set (((ℕ × ℕ) × OracleBundle.empty.Data) × (ℕ × ℕ)) := {z | z.2.2 = z.1.1.2}

/-- Every honest run of `inner` accepts. -/
theorem inner_perfectlyComplete : PerfectlyComplete inner Set.univ Set.univ := by
  intro stmt w _ obs hobs
  simp only [jointRun, inner, jointRunAux_send, jointRunAux_proverUpdate, jointRunAux_finish,
    liftUnif_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hobs
  obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hobs
  simp

/-- Every honest run of `tail` accepts and keeps the carried component pinned. -/
theorem tail_perfectlyComplete : PerfectlyComplete tail carried carried := by
  rintro ⟨⟨g, u⟩, d⟩ w hrel obs hobs
  simp only [jointRun, tail, jointRunAux_proverUpdate, jointRunAux_finish,
    liftUnif_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hobs
  subst hobs
  simpa [carried] using hrel

/-- **Completeness of the outer script**, from that of `inner` through the lift. -/
theorem outer_perfectlyComplete : PerfectlyComplete outer carried carried := by
  rw [outer_eq]
  exact PerfectlyComplete.bind
    (inner_perfectlyComplete.liftContext (L := pairLift) (fun _ _ _ _ => trivial)
      fun _ _ _ _ _ hw _ => hw)
    tail_perfectlyComplete

/-- The oracle reduction of the outer script is complete with error `0`. -/
example (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles outerProtocolSpec)) :
    (oracleReduction outer).completenessWithOracle oracle carried carried 0 :=
  outer_perfectlyComplete.completeness oracle

/-! ### 5. Round-by-round soundness -/

/-- **Round-by-round soundness of the outer script.** Let `inner` be round-by-round sound from
`innerLang` to `innerOut`, and `tail` from the lifted output language to `outLang`. Then the outer
script is round-by-round sound from the outer statements whose claim is in `innerLang` to
`outLang`. -/
example {innerLang : Set (ℕ × OracleBundle.empty.Data)}
    {innerOut : Set (OracleVerifier.Output ℕ .empty)}
    {outLang : Set (OracleVerifier.Output (ℕ × ℕ) .empty)}
    {draw₂ : QueryImpl (challengeSpec oracleRoles OracleProtocolSpec.done) ProbComp}
    {draw : QueryImpl (challengeSpec oracleRoles msgProtocolSpec) ProbComp}
    {ε : ChallengeNode oracleRoles msgProtocolSpec → ℝ≥0∞}
    {ε₂ : ChallengeNode oracleRoles OracleProtocolSpec.done → ℝ≥0∞}
    (h₁ : (oracleVerifier inner).rbrSoundnessUsing draw innerLang innerOut ε)
    (h₂ : (oracleVerifier tail).rbrSoundnessUsing
      draw₂ {o | (o.1.1, o.2) ∈ innerOut} outLang ε₂) :
    (oracleVerifier outer).rbrSoundnessUsing
      ⟨combineDraw oracleRoles msgProtocolSpec (fun _ => OracleProtocolSpec.done) draw fun _ =>
        draw₂⟩ {z | (z.1.1, z.2) ∈ innerLang} outLang
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles msgProtocolSpec
        (fun _ => OracleProtocolSpec.done) ε
        fun _ => ε₂) := by
  rw [outer_eq]
  exact rbrSoundnessUsing_bind _ _
    (liftContext_rbrSoundnessUsing inner pairLift ⟨fun _ h => h, fun _ _ _ _ _ h => h⟩ h₁) h₂

/-! ### 6. Runs -/

/-- The challenge handler of `outerProtocolSpec`, which has no challenges. -/
def outerChallenges : QueryImpl (challengeSpec oracleRoles outerProtocolSpec) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The honest run of the outer script on the statement `(t, u)` and the witness `(a, b)`. It
returns the message, the prover's output statement and final witness, and the verifier's output
statement (`none` if the verifier rejects). -/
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
    (Generic.Transcript.append msgProtocolSpec (fun _ => OracleProtocolSpec.done) ⟨g, ⟨⟩⟩
      ⟨⟩)).map Prod.fst

-- The verifier accepts the message `8 ≥ 3` and rejects the message `2 < 3`.
/-- info: true -/
#guard_msgs in
#eval verifyOuter 3 7 8 == some (15, 7) && verifyOuter 3 7 2 == none

end Choreo.LiftTests

/-! ### 7. Axioms -/

run_cmd do
  for decl in [``Interactive.Choreo.jointRunAux_liftState,
      ``Interactive.Choreo.jointRunAux_mapStmt,
      ``Interactive.Choreo.jointRun_liftContext,
      ``Interactive.Choreo.oracleVerifier_mapStmt_run,
      ``Interactive.Choreo.oracleVerifier_liftContext_agrees,
      ``Interactive.Choreo.oracleReduction_liftContext_runOutcome,
      ``Interactive.Choreo.liftContext_nonAdaptiveSoundness,
      ``Interactive.Choreo.liftContext_rbrSoundnessUsing,
      ``Interactive.rbrKnowledgeSoundnessUsing_liftContext,
      ``Interactive.Verifier.liftContext_rbrKnowledgeSoundnessUsing,
      ``Interactive.OracleVerifier.liftContext_rbrKnowledgeSoundnessUsing,
      ``Interactive.Choreo.liftContext_rbrKnowledgeSoundnessUsing,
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
      ``Choreo.LiftTests.outer_perfectlyComplete,
      ``Choreo.LiftTests.eval_routeOuter] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
