/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ProofSystem.Fri.Choreo.Completeness
import Mathlib.Algebra.Field.ZMod

/-!
# Executable tests for the FRI `Choreo` scripts

The fixture is FRI over `ZMod 17` on the eight-point coset `3 * ⟨2⟩`, with two binary folds
(`s = ![1, 1]`: one fold round and the final fold), final degree bound `1` and the input
polynomial `X ^ 3 + 2 * X + 5`. The tests run the honest prover and the verifier of each stage
with fixed challenges, threading each stage's output into the next.

1. The honest run is accepted at every stage, with all eight positions queried.
2. With the committed word of round one changed at one point, the verifier rejects a query that
   reads that point and accepts one that does not.
3. The chain prover and the chain verifier are computable definitions.
-/

/--
info: 'Fri.Choreo.chain_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.chain_completeness

namespace Fri.Choreo.Test

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- A generator of the eight-element subgroup of `(ZMod 17)ˣ`. -/
private def root : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- The eight-point coset `3 * {2 ^ i}` of `ZMod 17`. -/
private def domain : SmoothCosetFftDomain 3 (ZMod 17) where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- Two binary folds: one fold round and the final fold. -/
private def schedule : Fin 2 → ℕ+ := fun _ ↦ 1

/-- The honest input polynomial, of degree `3 < 2 ^ 2 * 1`. -/
private def p₀ : CPolynomial (ZMod 17) :=
  CPolynomial.X ^ 3 + CPolynomial.C 2 * CPolynomial.X + CPolynomial.C 5

/-- The input word: the evaluations of `p₀`. -/
private def word₀ : Fin 1 → ZMod 17 → ZMod 17 := fun _ x ↦ p₀.eval x

/-- The private coins of the honest prover. The FRI provers flip none. -/
private def noCoins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.succ_pos n⟩

/-- The challenge `β` of a fold round. -/
private def foldChallenge (β : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (foldProtocol (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The challenge `β` of the final fold. -/
private def finalChallenge (β : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (finalProtocol (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The query positions `zs` of the query round. -/
private def queryChallenge {l : ℕ} (zs : Fin l → Fin (2 ^ 3)) :
    QueryImpl (challengeSpec oracleRoles (queryProtocol 3 l)) Id where
  toFun
  | ⟨.inl _, _⟩ => pure zs
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The honest run of fold round `0` with challenge `5`. -/
private def foldRun :=
  Id.run (simulateQ (noCoins + foldChallenge 5)
    ((Choreo.oracleReduction (foldRound schedule (0 : Fin 1))).runOutcome Fin.elim0 word₀ p₀))

/-- The honest run of the final fold with challenge `7`, from the output of `foldRun`. -/
private def finalRun :=
  Id.run (simulateQ (noCoins + finalChallenge 7)
    ((Choreo.oracleReduction (finalFold schedule 1)).runOutcome foldRun.2.1.1.1
      foldRun.2.1.1.2 foldRun.2.1.2))

/-- The query round with positions `zs` on the words `words`, from the output of `finalRun`. -/
private def queryRun {l : ℕ} (zs : Fin l → Fin (2 ^ 3))
    (words : Fin 2 → ZMod 17 → ZMod 17) :=
  Id.run (simulateQ (noCoins + queryChallenge zs)
    ((Choreo.oracleReduction (queryRound domain schedule l)).runOutcome finalRun.2.1.1.1
      words finalRun.2.1.2))

/-- All eight positions of the domain. -/
private def allPositions : Fin 8 → Fin (2 ^ 3) := fun z ↦ ⟨z.val, z.isLt.trans_le (by decide)⟩

/-- The honest words of `finalRun` with the word of round one changed at the point of index `1` of
its domain. -/
private def corrupted : Fin 2 → ZMod 17 → ZMod 17 := fun j x ↦
  if j = 1 ∧ x = domain.subdomain 1 1 then finalRun.2.1.1.2 j x + 1 else finalRun.2.1.1.2 j x

/-! ### The honest run is accepted -/

-- Every stage accepts, and the two folds leave a constant final polynomial.
/-- info: (true, true, true, 0) -/
#guard_msgs in
#eval (foldRun.2.2.isSome, finalRun.2.2.isSome,
  (queryRun allPositions finalRun.2.1.1.2).2.2.isSome, finalRun.2.1.1.1.2.natDegree)

/-! ### A corrupted word is caught by a query that reads it -/

-- Query `1` reads the corrupted point of the word of round one and rejects. Query `0` reads
-- only the even points of that word and accepts. The vector of all positions contains query `1`
-- and rejects.
/-- info: (false, true, false) -/
#guard_msgs in
#eval ((queryRun ![(1 : Fin (2 ^ 3))] corrupted).2.2.isSome,
  (queryRun ![(0 : Fin (2 ^ 3))] corrupted).2.2.isSome,
  (queryRun allPositions corrupted).2.2.isSome)

/-! ### The chain is executable -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- The chain verifier, as a computable definition. -/
private def chainVerifier :=
  (chain domain schedule 1 2).chain.verifier (chain domain schedule 1 2).compatibility

/-- The chain prover, as a computable definition. -/
private def chainProver := (provers domain schedule 1 2).prover

end Fri.Choreo.Test
