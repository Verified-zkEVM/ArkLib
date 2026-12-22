/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri
public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck

/-!
# Single-oracle Binius64 product-sumcheck opening

The product-sumcheck and FRI folds use the same field challenges. The verifier takes the
final evaluation from the checked terminal FRI word, then checks it against the running
sumcheck claim and the public multiplier.

The execution functions take explicit challenges. They do not implement a challenge sampler
or authenticate oracle queries.

## Main definitions

* `Messages`
* `Statement`
* `roundTarget`
* `prove`
* `checkFinal`

## Main statements

* `checkFinal_eq_some_iff`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 opening verifier][binius64-opening]

[binius64-opening]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/opening.rs

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Opening

/-- The prover's sumcheck messages and successive FRI words. The last word is disclosed
in full during the query phase. The input oracle and verifier challenges are separate. -/
structure Messages (F : Type) where
  /-- One compressed polynomial per field challenge. -/
  rounds : Array (CompressedSumcheck.RoundMessage F)
  /-- The words obtained after the lane fold and each subsequent scheduled fold. -/
  folds : Array (Array F)

variable {F : Type} [CommRing F]

/-- A product-sum claim with a public multilinear multiplier. The prover uses the Boolean
table; the verifier can use any evaluator that agrees with its multilinear extension. -/
structure Statement (F : Type) [CommRing F] (n : ℕ) where
  /-- The claimed sum of products on the Boolean cube. -/
  target : F
  /-- The multiplier's Boolean table. -/
  multiplier : (Fin n → Fin 2) → F
  /-- The multiplier evaluated at an arbitrary field point. -/
  evaluateMultiplier : (Fin n → F) → F
  /-- The evaluator agrees with the multilinear extension of the table. -/
  evaluateMultiplier_eq : ∀ point, evaluateMultiplier point =
    RingSwitching.Packing.ProductSumcheck.Computable.evalTable multiplier point

/-- Evaluate the successive compressed messages at the supplied challenges. -/
def roundTarget (target : F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) : Option F := do
  if rounds.size != challenges.size then failure
  return CompressedSumcheck.finalClaim target (rounds.toList.zip challenges.toList)

/-- Generate the honest product-sumcheck messages and folded oracle words. The caller supplies
the packed witness table, its input oracle, and the public multiplier table. -/
def prove [BEq F] [LawfulBEq F] {n : ℕ} (config : AdditiveFri.Config) (twiddle : Nat → Nat → F)
    (multiplier witness : (Fin n → Fin 2) → F) (input challenges : Array F) :
    Option (Messages F) := do
  if config.challengeCount != n then failure
  let folds ← AdditiveFri.prove config twiddle input challenges
  return ⟨CompressedSumcheck.honestRounds multiplier witness challenges, folds⟩

variable [DecidableEq F]

/-- Check the terminal product against the last sumcheck claim and return the FRI evaluation
on acceptance. -/
def checkFinal (target multiplier value : F) : Option F :=
  if value * multiplier = target then some value else none

/-- The final check returns exactly the FRI value when the product matches the target. -/
theorem checkFinal_eq_some_iff (target multiplier value answer : F) :
    checkFinal target multiplier value = some answer ↔
      value * multiplier = target ∧ value = answer := by
  unfold checkFinal
  split <;> simp_all

/-- Check the sumcheck transcript, run the FRI verifier, and check the terminal product.
The supplied action is the only part of this check that reads oracle words. -/
def verifyWithFri {m : Type → Type*} [Monad m] (target : F)
    (evaluateMultiplier : Array F → F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (verifyFri : Unit → OptionT m F) : OptionT m F := do
  let target ← OptionT.mk (pure (roundTarget target rounds challenges))
  let value ← verifyFri ()
  OptionT.mk (pure (checkFinal target (evaluateMultiplier challenges) value))

/-- Check an opening using the supplied reader. Index zero denotes the input oracle;
the other words follow transcript order. The verifier checks the queried fibers of
earlier words, then reads the last oracle in full to check the remaining claims. -/
def verifyQueriesM {m : Type → Type*} [Monad m] (config : AdditiveFri.Config)
    (twiddle : Nat → Nat → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : Nat → Nat → OptionT m F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (challenges : Array F)
    (queries : Array Nat) : OptionT m F := do
  if !config.isValid then failure
  verifyWithFri target evaluateMultiplier rounds challenges fun () =>
    let terminal := AdditiveFri.readBlockM read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)
    AdditiveFri.verifyQueriesM config twiddle read terminal challenges queries

/-- Run the oracle-query verifier with a pure reader. -/
def verifyQueries (config : AdditiveFri.Config) (twiddle : Nat → Nat → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : Nat → Nat → Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (challenges : Array F)
    (queries : Array Nat) : Option F :=
  (verifyQueriesM (m := Id) config twiddle target evaluateMultiplier read rounds challenges
    queries).run

/-- Run the opening verifier against explicit oracle words. This wrapper supplies the ideal
reader from the input word and the prover's output. -/
def verify (config : AdditiveFri.Config) (twiddle : Nat → Nat → F)
    (target : F) (evaluateMultiplier : Array F → F) (input challenges : Array F)
    (messages : Messages F) (queries : Array Nat) : Option F :=
  (verifyWithFri (m := Id) target evaluateMultiplier messages.rounds challenges
    (fun () => AdditiveFri.verify config twiddle input challenges messages.folds queries)).run

end Binius.Binius64.Opening
