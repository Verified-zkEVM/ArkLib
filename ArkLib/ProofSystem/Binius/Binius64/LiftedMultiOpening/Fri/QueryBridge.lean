/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.VirtualInterleaving
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness

/-!
# Query verification on the common virtual word

Only the initial reads depend on the batch layout. After their values are
combined, the batch and single-input verifiers perform the same committed
folds and terminal check. The single-input reader numbers its folded words
one position later because index zero is reserved for the input word.

## Main definitions

* `virtualReader`

## Main statements

* `reduceCommittedQueriesM_eq_of_shift`
* `verifyQueriesM_eq_virtual`
* `verify_eq_virtual`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

variable {F : Type} [CommRing F] [DecidableEq F]

/-- Readers that agree at corresponding indices yield the same reduced claims. -/
theorem reduceCommittedQueriesM_eq_of_shift {m : Type → Type*} [Monad m]
    (arities : List Nat) (twiddle : Nat → Nat → F)
    (read₁ read₂ : Nat → Nat → OptionT m F) (challenges : Array F)
    (round₁ round₂ consumed logLength : Nat) (claims : Array (Nat × F))
    (hRead : ∀ k i, read₁ (round₁ + k) i = read₂ (round₂ + k) i) :
    reduceCommittedQueriesM arities twiddle read₁ challenges round₁ consumed logLength claims =
      reduceCommittedQueriesM arities twiddle read₂ challenges round₂ consumed
        logLength claims := by
  induction arities generalizing round₁ round₂ consumed logLength claims with
  | nil => rfl
  | cons arity rest ih =>
    have hHere : read₁ round₁ = read₂ round₂ := funext fun i => by simpa using hRead 0 i
    let foldChallenges := challenges.extract consumed (consumed + arity)
    have hStep : reduceClaimM twiddle read₁ round₁ logLength foldChallenges =
        reduceClaimM twiddle read₂ round₂ logLength foldChallenges := by
      funext claim
      simp only [reduceClaimM, readBlockM, hHere]
    simp only [reduceCommittedQueriesM, show challenges.extract consumed (consumed + arity) =
      foldChallenges from rfl, hStep]
    congr 1
    funext next
    exact ih _ _ _ _ next (fun k i => by simpa only [Nat.add_assoc] using hRead (1 + k) i)

namespace Batch

omit [DecidableEq F] in
/-- Read the common virtual word at index zero and the original folded words thereafter. -/
def virtualReader {m : Type → Type*} [Monad m] (config : Config) (inputs : Array (Array F))
    (readFolded : Nat → Nat → OptionT m F) (round i : Nat) : OptionT m F :=
  if round = 0 then OptionT.mk (pure (virtualInterleavedWord config inputs)[i]?)
  else readFolded (round - 1) i

/-- On fixed batch inputs, the actual query verifier agrees with the single-input
query verifier on the common virtual word, for every prescribed in-range query tuple. -/
theorem verifyQueriesM_eq_virtual {m : Type → Type*} [Monad m] [LawfulMonad m]
    (config : Config) (twiddle : Nat → Nat → F) (inputs : Array (Array F))
    (readInput readFolded : Nat → Nat → OptionT m F) (readTerminal : OptionT m (Array F))
    (challenges : Array F) (queries : Array Nat)
    (hRead : ∀ oracle i, readInput oracle i = OptionT.mk (pure (inputs[oracle]?.bind (·[i]?))))
    (hConfig : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (hChallenges : challenges.size = config.toFri.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    verifyQueriesM config twiddle readInput readFolded readTerminal challenges queries =
      AdditiveFri.verifyQueriesM config.toFri twiddle (virtualReader config inputs readFolded)
        readTerminal challenges queries := by
  let prefixChallenges := challenges.extract 0 config.firstChallengeCount
  let word := virtualInterleavedWord config inputs
  let first := foldInterleaved config.toFri.logLength word prefixChallenges
  let read := virtualReader config inputs readFolded
  have hFri : config.toFri.isValid = true := by
    simp only [Config.isValid, Bool.and_eq_true] at hConfig
    exact hConfig.1.2
  have hNativeCount : config.queryCount = config.toFri.queryCount := rfl
  have hCount : prefixChallenges.size = config.firstChallengeCount := by
    simp [prefixChallenges, hChallenges, AdditiveFri.Config.challengeCount, Config.toFri]
  have hWordSize : word.size = 2 ^ config.toFri.logLength * 2 ^ prefixChallenges.size := by
    simp only [word, size_virtualInterleavedWord, AdditiveFri.Config.logInputLength, hCount]
    exact pow_add _ _ _
  have hBatch := firstClaimsM_eq_map_virtual config inputs readInput hRead prefixChallenges
    queries hConfig hInputs hCount hQueries
  have hNative :
      queries.mapM (initialClaimM read config.toFri.logLength prefixChallenges) =
        pure (queries.map fun q => (q, first.getD q 0)) := by
    apply Array.mapM_eq_pure_map_of_mem
    intro q hq
    rw [initial_claimM_eq_foldInterleaved _ _ _ word prefixChallenges hWordSize (hQueries q hq)]
    · simp only [first, Array.getD_eq_getD_getElem?]
    · intro i
      simp only [read, virtualReader, ↓reduceIte, word]
  simp only [Batch.verifyQueriesM, AdditiveFri.verifyQueriesM, hFri, hChallenges, hQueryCount,
    hNativeCount,
    bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change ((firstClaimsM config readInput prefixChallenges queries) >>= fun claims =>
      verifyFoldedQueriesM config.toFri twiddle readFolded 0 readTerminal challenges claims) =
    (queries.mapM (initialClaimM read config.toFri.logLength prefixChallenges) >>= fun claims =>
      verifyFoldedQueriesM config.toFri twiddle read 1 readTerminal challenges claims)
  rw [hBatch, hNative]
  simp only [pure_bind]
  unfold verifyFoldedQueriesM
  rw [reduceCommittedQueriesM_eq_of_shift _ _ readFolded read challenges 0 1 _ _ _
    (fun k i => by simp [read, virtualReader, Nat.add_comm 1 k])]

/-- For a well-shaped batch and in-range queries, explicit verification agrees with
verification on one virtual interleaving and the same folded oracles. -/
theorem verify_eq_virtual (config : Config) (twiddle : Nat → Nat → F) (inputs : Array (Array F))
    (challenges : Array F) (folded : Array (Array F)) (queries : Array Nat)
    (hConfig : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (hChallenges : challenges.size = config.toFri.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    verify config twiddle inputs challenges folded queries =
      AdditiveFri.verify config.toFri twiddle (virtualInterleavedWord config inputs)
        challenges folded queries := by
  simp only [verify, AdditiveFri.verify, hInputs, size_virtualInterleavedWord, bne_self_eq_false,
    Bool.not_true, Bool.false_or]
  split
  · rfl
  · cases hTerminal : folded.back? with
    | none => rfl
    | some terminal =>
      simp only [Option.bind_eq_bind, Option.bind_some, AdditiveFri.verifyQueries]
      let readFolded : Nat → Nat → OptionT Id F := fun oracle i => folded[oracle]?.bind (·[i]?)
      have hEq := verifyQueriesM_eq_virtual (m := Id) config twiddle inputs
        (fun oracle i => inputs[oracle]?.bind (·[i]?)) readFolded
        (some terminal) challenges queries (fun _ _ => rfl) hConfig hInputs hChallenges
        hQueryCount hQueries
      have hShift :
          (fun round i => if round = 0 then (virtualInterleavedWord config inputs)[i]?
            else folded[round - 1]?.bind (·[i]?)) = virtualReader (m := Id)
              config inputs readFolded := by
        funext round i
        by_cases h : round = 0 <;> simp only [virtualReader, h, ite_true, ite_false, readFolded]
        rfl
      rw [hShift]
      exact congrArg OptionT.run hEq

end Batch

end Binius.Binius64.AdditiveFri
