/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import ArkLib.Interactive.Security.UniformKnowledgeSoundness

/-!
# A plain extractor with log access

The decoded witness selects a log. A single program reads that bit and then asks if the
selected log is empty. Given a transcript and a possible log entry, the result depends on
the log. Every correct fixed program must pay on every input. The statement-indexed programs
in the measured contract cannot realize this extractor because they receive no logs.

Parts of this file were produced with Codex.
-/

namespace Interactive.UniformTest

open Interaction OracleComp OracleSpec PFunctor FreeM

variable {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)

private def extractor : Extractor.StraightLine ambient protocol Unit Bool Bool :=
  fun _ _ out lp lv => pure (if out then lv.isEmpty else lp.isEmpty)

private inductive Read
  | witness
  | empty (verifier : Bool)

private def access :
    Extractor.Access (Extractor.PlainInput ambient protocol Unit Bool) Unit where
  ops := ⟨Read, fun _ => Bool⟩
  answer x
    | .witness => x.out
    | .empty true => x.verifyLog.isEmpty
    | .empty false => x.proveLog.isEmpty
  cost _ _ := 1
  zero_eq _ h := by
    have := congrFun h ()
    contradiction

private def program : FreeM (access ambient protocol).ops (Option Bool) := do
  let verifier ← FreeM.lift (P := (access ambient protocol).ops) .witness
  some <$> FreeM.lift (P := (access ambient protocol).ops) (.empty verifier)

private theorem realizes :
    (extractor ambient protocol).UniformlyRealizedBy (access ambient protocol)
      (program ambient protocol) := by
  intro stmt tr out lp lv
  cases out <;> rfl

private theorem bounded :
    (access ambient protocol).CostAtMost (program ambient protocol) (fun _ => 2) :=
  ((access ambient protocol).costAtMost_lift .witness).bind (B := fun _ => 1)
    fun v => ((access ambient protocol).costAtMost_lift (.empty v)).map some

-- For any game with the named extractor, the two-read contract holds exactly
-- when the original knowledge statement holds. The error is unchanged.
example [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol Unit Unit) (world : StatefulOracle unifSpec ambient)
    (input output : Set (Unit × Bool)) {ProverOut : Transcript protocol → Type}
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) Unit Bool)
    (ε : ENNReal) :
    V.nonAdaptiveKnowledgeSoundnessWithUniformResources world input output D
      (extractor ambient protocol) ε (access ambient protocol) (program ambient protocol)
      (fun _ => 2) ↔
    V.nonAdaptiveKnowledgeSoundnessWithExtractor world input output D
      (extractor ambient protocol) ε :=
  ⟨And.left, fun h => ⟨h, realizes ambient protocol, bounded ambient protocol⟩⟩

-- Whichever log the witness selects, the writer records two requests.
example (tr : Transcript protocol) (out : Bool) (lp lv : QueryLog ambient) :
    (access ambient protocol).runWithCost (program ambient protocol) ⟨(), tr, out, lp, lv⟩ =
      (some (if out then lv.isEmpty else lp.isEmpty), fun _ => 2) := by
  cases out <;> rfl

-- Only the verifier logged a call. Switching the selected log changes the result.
/-- info: [(some true, 2), (some false, 2)] -/
#guard_msgs in
#eval [false, true].map fun out =>
  let A := access unifSpec (.pure ⟨⟩)
  let code := program unifSpec (.pure ⟨⟩)
  let (result, cost) := A.runWithCost code ⟨(), ⟨⟩, out, [], [⟨0, (0 : Fin 1)⟩]⟩
  (result, cost ())

-- A log entry can change the result while the statement, transcript and witness stay fixed.
private theorem observes_log (tr : Transcript protocol)
    (entry : (t : ambient.Domain) × ambient.Range t) :
    (extractor ambient protocol () tr true [] []).run ≠
      (extractor ambient protocol () tr true [] [entry]).run := by
  intro he
  change (pure (some true) : OracleComp (unifSpec + ambient) _) = pure (some false) at he
  rw [OracleComp.pure_inj] at he
  contradiction

-- A free run on even one input would prevent the program from distinguishing these logs.
example {J : Type} (tr : Transcript protocol) (entry : (t : ambient.Domain) × ambient.Range t)
    (A : Extractor.Access (Extractor.PlainInput ambient protocol Unit Bool) J)
    (code : FreeM A.ops (Option Bool))
    (h : (extractor ambient protocol).UniformlyRealizedBy A code)
    (x : Extractor.PlainInput ambient protocol Unit Bool) : (A.runWithCost code x).2 ≠ 0 := by
  intro hz
  apply observes_log ambient protocol tr entry
  rw [h, h, ← A.run_eq_of_zero_cost x ⟨(), tr, true, [], []⟩ hz,
    ← A.run_eq_of_zero_cost x ⟨(), tr, true, [], [entry]⟩ hz]

-- The statement-indexed contract cannot distinguish the logs at any price.
example {ω : Type} (tr : Transcript protocol) (entry : (t : ambient.Domain) × ambient.Range t)
    (P : Extractor.StraightLineProgram plainRoles protocol Unit Bool Bool ω) :
    ¬ (extractor ambient protocol).RealizedBy P :=
  fun h => observes_log ambient protocol tr entry (h.run_eq_empty_logs () tr true [] [entry]).symm

end Interactive.UniformTest
