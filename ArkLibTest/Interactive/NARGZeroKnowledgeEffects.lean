/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.NonInteractive.ZeroKnowledge

/-! A prover with a constant proof can reveal its witness through the shared world. -/

namespace Interactive.Tests.NARGZeroKnowledgeEffects

open Oracle OracleSpec OracleComp
open scoped ENNReal

private abbrev cellSpec : OracleSpec (Option Bool) := fun _ => Bool

-- The query returns the old bit. A query of the form `some bit` also writes the new bit.
private def world : ProgrammableOracle cellSpec where
  State := Bool
  init := pure false
  impl := ⟨fun write state => pure (state, write.getD state)⟩
  Program := Unit
  install _ state := some state

private abbrev cellQuery (write : Option Bool) : OracleComp (unifSpec + cellSpec) Bool :=
  liftM ((unifSpec + cellSpec).query (.inr write))

private abbrev input : PromiseRelation Unit := .ofRel (fun (_ : Unit) (_ : Bool) => True)

private abbrev counts (q : ℕ ⊕ Option Bool) : Prop := q.isRight

private def reduction : NARG.Reduction cellSpec Unit input.Witness Unit
    (fun _ => Unit) (fun _ => Bool) where
  prover _ wit := pure ⟨(), cellQuery (some wit)⟩
  verifier.decide _ _ _ := pure ()

private def readCell (wit : Bool) : NARG.ZKDistinguisher cellSpec input Unit Bool where
  State := Unit
  choose := pure (⟨(), ⟨wit, trivial⟩⟩, ())
  distinguish _ _ := cellQuery none

private theorem readCell_bound (wit : Bool) : (readCell wit).HasQueryBound counts 1 := by
  simp [NARG.ZKDistinguisher.HasQueryBound, readCell, counts]

private theorem realExp_eq (wit : Bool) :
    NARG.zkRealExp reduction world.toStatefulOracle (fun _ w => w) (readCell wit) =
      pure (some wit) := by
  rfl

private theorem simExp_eq (simulator : NARG.ZKSimulator world Unit Unit) :
    NARG.zkSimExp world simulator (readCell true) =
      NARG.zkSimExp world simulator (readCell false) := by
  rfl

/-- Every simulator has zero-knowledge error at least `1 / 2` at query budget one. The two
distinguishers read their respective witnesses in the real game and have the same simulated
distribution. -/
example (simulator : NARG.ZKSimulator world Unit Unit) (ε : ℝ≥0∞)
    (h : NARG.zeroKnowledgeWith reduction world input (fun _ w => w) counts 1 simulator ε) :
    1 / 2 ≤ ε := by
  have hfalse := h Bool (readCell false) (readCell_bound false)
  have htrue := h Bool (readCell true) (readCell_bound true)
  rw [realExp_eq] at hfalse
  rw [realExp_eq, simExp_eq] at htrue
  let sim := NARG.zkSimExp world simulator (readCell false)
  have ht := discreteTVDist.triangle (pure (some false) : ProbComp _) sim (pure (some true))
  rw [discreteTVDist.comm sim (pure (some true)),
    discreteTVDist.pure_pure_of_ne (by decide)] at ht
  have he := ENNReal.ofReal_le_ofReal ht
  rw [ENNReal.ofReal_one, ENNReal.ofReal_add (discreteTVDist.nonneg _ _)
    (discreteTVDist.nonneg _ _)] at he
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    (by simpa only [mul_two] using he.trans (add_le_add hfalse htrue))

end Interactive.Tests.NARGZeroKnowledgeEffects
