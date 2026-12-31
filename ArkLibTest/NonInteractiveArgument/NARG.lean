/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxi Zheng, Chung Thai Nguyen, Michele Orrù
-/
import ArkLib.NonInteractiveArgument.NARG
import VCVio.OracleComp.RunIO

/-!
# NARG security boundaries

The prover and the extractor can draw private coins despite an empty public oracle interface.
The prover's draws do not enter the extractor's logs. Rejection and missing extraction remain
distinct outcomes. A statement-size bound is part of the failure event, and a family statement
quantifies over its parameters itself.
-/

open OracleComp OracleSpec
open scoped NNReal ProbabilityTheory

namespace NARGSecurityTest

def emptyImpl {σ : Type} : QueryImpl []ₒ (StateT σ ProbComp) where
  toFun q := nomatch q

def coinProver : NARG.Prover []ₒ Unit Unit :=
  (do
    let _ ← samplePrivateUniform (publicSpec := []ₒ) Bool
    pure ((), ()) : OracleComp (unifSpec + []ₒ) (Unit × Unit))

def acceptingVerifier : NARG.Verifier []ₒ Unit Unit Bool := fun _ _ => pure true

-- The extractor samples its own coin and succeeds only on two empty logs.
def checkHiddenCoins : NARG.Extractor []ₒ Unit Unit Unit := fun _ _ logP logV =>
  if logP.isEmpty && logV.isEmpty then do
    let _ ← OptionT.lift (samplePrivateUniform (publicSpec := []ₒ) Bool)
    pure ()
  else failure

-- Verifier rejection never creates a knowledge failure, even with no extracted witness.
example : ¬ nargKSFailEvent (∅ : Set (Unit × Unit)) {true} ((), none, some false) := by
  simp [nargKSFailEvent]

/-- Execute the prover's and extractor's private sampling and check that extraction sees no
prover coin in its logs. -/
def checkRuntime : IO Unit := do
  let (_, witness, accepted) ← OracleComp.runIO <|
    adaptiveNARGKnowledgeSoundnessExp (pure ()) emptyImpl
      acceptingVerifier checkHiddenCoins coinProver
  unless witness == some () && accepted == some true do
    throw (IO.userError "NARG execution exposed private draws or lost the verifier result")

namespace AdaptiveAccess

abbrev publicSpec := Unit →ₒ Fin 7

def publicImpl : QueryImpl publicSpec (StateT ℕ ProbComp) where
  toFun _ := do
    modify (· + 1)
    return Fin.ofNat 7 (← get)

def prover : OracleComp (unifSpec + publicSpec) (Unit × Unit) := do
  let _ ← samplePrivateUniform (publicSpec := publicSpec) (Fin 7)
  let _ ← liftM ((unifSpec + publicSpec).query (.inr ()))
  return ((), ())

def verifier : NARG.Verifier publicSpec Unit Unit Unit := fun _ _ => do
  let _ ← liftM (publicSpec.query ())
  return ()

-- An extractor without public queries lifts to the shared extractor type.
def standalone : Unit → Unit → QueryLog publicSpec → QueryLog publicSpec →
    OptionT ProbComp (Fin 7) := fun _ _ trP trV =>
  if trP.length == 1 && trV.length == 1 then pure 1 else failure

-- A straight-line extractor queries the public oracles in the state the verifier leaves.
def shared : Unit → Unit → QueryLog publicSpec → QueryLog publicSpec →
    OptionT (OracleComp (unifSpec + publicSpec)) (Fin 7) := fun _ _ trP trV => do
  if trP.length == 1 && trV.length == 1 then
    liftM ((unifSpec + publicSpec).query (.inr ()))
  else failure

end AdaptiveAccess

/-- Execute the regression checks for observable oracle routing. -/
def checkSharedState : IO Unit := do
  let (_, witness, accepted) ← OracleComp.runIO <|
    adaptiveNARGKnowledgeSoundnessExp (pure 0) AdaptiveAccess.publicImpl
      AdaptiveAccess.verifier (liftNARGExtractor AdaptiveAccess.standalone)
      AdaptiveAccess.prover
  unless witness == some 1 && accepted == some () do
    throw (IO.userError "adaptive KS exposed private draws in the extractor's public logs")
  let (_, witness, _) ← OracleComp.runIO <|
    adaptiveNARGKnowledgeSoundnessExp (pure 0) AdaptiveAccess.publicImpl
      AdaptiveAccess.verifier AdaptiveAccess.shared AdaptiveAccess.prover
  unless witness == some 3 do
    throw (IO.userError "shared-oracle extraction did not continue the verifier state")

end NARGSecurityTest

namespace NARGParameterizedSecurityTest

-- A size bound `size x ≤ n` enters the event through the input language: the upper boundary is
-- included, whereas the immediately larger false statement is excluded.
example : nargSoundFailEvent {x : ℕ | x ≤ 3 → x ∈ (∅ : Set ℕ)} {true} (some (3, true)) := by
  simp [nargSoundFailEvent]

example : ¬ nargSoundFailEvent {x : ℕ | x ≤ 3 → x ∈ (∅ : Set ℕ)} {true} (some (4, true)) := by
  simp [nargSoundFailEvent]

-- Neither rejection nor a missing verifier result becomes a false-acceptance event.
example : ¬ nargSoundFailEvent {x : ℕ | x ≤ 3 → x ∈ (∅ : Set ℕ)} {true} (some (3, false)) := by
  simp [nargSoundFailEvent]

example : ¬ nargSoundFailEvent {x : ℕ | x ≤ 3 → x ∈ (∅ : Set ℕ)} {true} none := by
  simp [nargSoundFailEvent]

-- For knowledge soundness, the size-restricted verifier rejects an oversized statement, so the
-- event is excluded even when extraction returns no witness.
example : ¬ nargKSFailEvent (Set.univ : Set (ℕ × Unit)) {true} (4, none, some false) := by
  simp [nargKSFailEvent]

-- Query indices depend on the security parameter; answers and stored state depend on n.
def publicSpec (securityParam instanceBound : ℕ) : OracleSpec (Fin (securityParam + 1)) :=
  Fin (securityParam + 1) →ₒ Fin (instanceBound + 1)

def sampleOracle (securityParam instanceBound : ℕ) : ProbComp (Fin (instanceBound + 1)) :=
  pure ⟨securityParam % (instanceBound + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def oracleImpl (securityParam instanceBound : ℕ) :
    QueryImpl (publicSpec securityParam instanceBound)
      (StateT (Fin (instanceBound + 1)) ProbComp) where
  toFun _ := get

-- The NARG-string type also varies with both public parameters.
def verifier (securityParam instanceBound : ℕ) :
    NARG.Verifier (publicSpec securityParam instanceBound) ℕ
      (Fin (securityParam + instanceBound + 1)) Bool := fun _ _ => pure false

def extractor (securityParam instanceBound : ℕ) :
    NARG.Extractor (publicSpec securityParam instanceBound) ℕ Unit
      (Fin (securityParam + instanceBound + 1)) := fun _ _ _ _ => pure ()

-- A family statement quantifies over the parameters and the budget itself. A fixed-configuration
-- probability bound on the experiment supplies each instance of the predicate.
example (language : Set ℕ) (error : ℕ → ℕ → ℕ → ENNReal)
    (h : ∀ sec n t (P : NARG.Prover (publicSpec sec n) ℕ (Fin (sec + n + 1))),
      P.IsQueryBoundP (publicQuerySelector fun _ => True) t →
      Pr{let out ← (adaptiveNARGSoundnessExp (sampleOracle sec n) (oracleImpl sec n)
        (verifier sec n) P)}[nargSoundFailEvent {x | x ≤ n → x ∈ language} {true} out] ≤
        error sec n t) :
    ∀ sec n t, (verifier sec n).adaptiveNARGSoundnessQueryBounded (sampleOracle sec n)
      (oracleImpl sec n) {x | x ≤ n → x ∈ language} {true} (fun _ => True) t (error sec n t) :=
  fun sec n t => h sec n t

-- The named extractor family is fixed before all budgets and adversaries.
example (relation : Set (ℕ × Unit)) (error : ℕ → ℕ → ℕ → ENNReal)
    (h : ∀ sec n t (P : NARG.Prover (publicSpec sec n) ℕ (Fin (sec + n + 1))),
      P.IsQueryBoundP (publicQuerySelector fun _ => True) t →
      Pr{let out ← (adaptiveNARGKnowledgeSoundnessExp (sampleOracle sec n) (oracleImpl sec n)
        (verifier sec n) (extractor sec n) P)}[nargKSFailEvent relation {true} out] ≤
        error sec n t) :
    ∃ E : ∀ sec n, NARG.Extractor (publicSpec sec n) ℕ Unit (Fin (sec + n + 1)),
      ∀ sec n t, (verifier sec n).adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor
        (sampleOracle sec n) (oracleImpl sec n) relation {true} (E sec n) (fun _ => True) t
        (error sec n t) :=
  ⟨extractor, fun sec n t => h sec n t⟩

end NARGParameterizedSecurityTest

/-- Run with `lake env lean --run ArkLibTest/NonInteractiveArgument/NARG.lean`. -/
def main : IO Unit := do
  NARGSecurityTest.checkRuntime
  NARGSecurityTest.checkSharedState
