/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.KnowledgeTree

/-!
# Path errors for the Binius64 opening schedule

The shared opening schedule pays one field error per field draw and one query error at the end.

## Main definitions

* `zeroPath`

## Main statements

* `sum_suffixErrors`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped Binius.Binius64

/-- With just one query tuple at the end, a path pays for its field draws and that tuple. -/
theorem sum_suffixErrors {F : Type} (config : AdditiveFri.Config) (field query : ℝ≥0∞) :
    (moves : List Move) → (∀ n q, .queryChallenge n q ∉ moves) →
    (path : Path (protocolSpecOf F (moves ++ [queryMove config]))) →
    ∑ node ∈ challengeNodesOn oracleRoles (protocolSpecOf F (moves ++ [queryMove config])) path,
        suffixErrors F (fun _ => field) query (moves ++ [queryMove config]) node =
      moves.countP Move.isFieldChallenge • field + query
  | [], _, ⟨b, path⟩ => by
    erw [sum_challengeNodesOn_receiver (roles := oracleRoles)
      (a := .challenge (QueryTuple config)) (next := fun _ => OracleProtocolSpec.done) rfl _ b path]
    erw [challengeNodesOn_pure]
    simp [suffixErrors]
  | .polynomial :: moves, hq, ⟨b, path⟩ => by
    have ih := sum_suffixErrors config field query moves
      (fun n q hm => hq n q (List.mem_cons_of_mem _ hm)) path
    erw [sum_challengeNodesOn_sender (roles := oracleRoles)
      (a := .message (CompressedSumcheck.RoundMessage F))
      (next := fun _ : CompressedSumcheck.RoundMessage F => protocolSpecOf F (moves ++
        [queryMove config]))
      rfl _ b path]
    simpa [suffixErrors, Move.isFieldChallenge] using ih
  | .word n :: moves, hq, ⟨b, path⟩ => by
    have ih := sum_suffixErrors config field query moves
      (fun n q hm => hq n q (List.mem_cons_of_mem _ hm)) path
    erw [sum_challengeNodesOn_sender (roles := oracleRoles)
      (next := fun _ : Unit => protocolSpecOf F (moves ++ [queryMove config])) (a :=
        .oracle (Word F n) inferInstance) rfl _ b path]
    simpa [suffixErrors, Move.isFieldChallenge] using ih
  | .fieldChallenge :: moves, hq, ⟨b, path⟩ => by
    have ih := sum_suffixErrors config field query moves
      (fun n q hm => hq n q (List.mem_cons_of_mem _ hm)) path
    erw [sum_challengeNodesOn_receiver (roles := oracleRoles)
      (next := fun _ : Unit => protocolSpecOf F (moves ++ [queryMove config])) (a :=
        .challenge F) rfl _ b path]
    simpa [suffixErrors, List.countP_cons, Move.isFieldChallenge, add_nsmul, add_assoc,
      add_left_comm, add_comm, add_mul] using congrArg (fun s => field + s) ih
  | .queryChallenge n q :: _, hq, _ => (hq n q (by simp)).elim

/-- A witness that the typed schedule has a path, choosing zero-valued prover messages. -/
def zeroPath (F : Type) [Zero F] : (moves : List Move) → Path (protocolSpecOf F moves)
  | [] => ⟨⟩
  | .polynomial :: moves => ⟨⟨0, 0⟩, zeroPath F moves⟩
  | .word _ :: moves => ⟨(), zeroPath F moves⟩
  | .fieldChallenge :: moves => ⟨(), zeroPath F moves⟩
  | .queryChallenge _ _ :: moves => ⟨(), zeroPath F moves⟩

end Binius.Binius64.LiftedMultiOpening.Suffix
