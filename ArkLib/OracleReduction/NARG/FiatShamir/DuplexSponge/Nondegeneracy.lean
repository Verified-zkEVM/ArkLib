/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Codec

/-!
# Nondegenerate rounds for duplex-sponge Fiat–Shamir

**[CO25, Construction 4.3]** pairs each prover-message absorption with a verifier-message squeeze.
Writing `A(ℓ)` for absorption and `S(ℓ)` for squeezing `ℓ` units, the paired schedule is
`A(ℓ_P(1)), S(ℓ_V(1)), …, A(ℓ_P(k)), S(ℓ_V(k))`. Here `ℓ_P(i)` and `ℓ_V(i)` are the
encoded message lengths in pair `i`.

In ArkLib, `ProtocolSpec` permits arbitrary schedules. `DuplexSpongeFS.NondegenerateRounds`
requires both parties to occur, positive encoded lengths, and strict alternation. Either party
may send the first or last message. The steps `A(0)` and `S(0)` leave the sponge unchanged.
Adjacent squeezes `S(a), S(b)` consume `a + b` units from a single squeeze stream.
The salt length is unrestricted, including `δ = 0`.

## Main definitions

* `DuplexSpongeFS.NondegenerateRounds` requires strict alternation, a message from each party,
  and positive encoded message lengths.

## Main results

* `DuplexSpongeFS.NondegenerateRounds.dir_pred_eq_P_to_V` identifies the predecessor of
  every verifier message after the first round.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace DuplexSpongeFS

open ProtocolSpec

variable {n : ℕ}

/-- A strictly alternating schedule containing both parties and having positive encoded lengths.
Either party may send the first or last message: `P…V`, `P…P`, `V…V`, and `V…P` are allowed,
where `P` denotes a prover message and `V` a verifier message. The ellipsis denotes an
alternating interior; both parties must occur even when the endpoints coincide. -/
structure NondegenerateRounds (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] : Prop where
  /-- The schedule contains at least one prover message. -/
  hasProverMessage : Nonempty pSpec.MessageIdx
  /-- The schedule contains at least one verifier message. -/
  hasVerifierMessage : Nonempty pSpec.ChallengeIdx
  /-- Every encoded prover message is nonempty. -/
  proverMessagePos : ∀ i : pSpec.MessageIdx, 0 < proverMessageSize i
  /-- Every encoded verifier message is nonempty. -/
  verifierMessagePos : ∀ i : pSpec.ChallengeIdx, 0 < verifierMessageSize i
  /-- No two verifier messages are adjacent. -/
  noAdjacentVerifierMessages : ∀ i j : Fin n, pSpec.dir i = .V_to_P → pSpec.dir j = .V_to_P →
    (j : ℕ) + 1 = (i : ℕ) → False
  /-- No two prover messages are adjacent. -/
  noAdjacentProverMessages : ∀ i j : Fin n, pSpec.dir i = .P_to_V → pSpec.dir j = .P_to_V →
    (j : ℕ) + 1 = (i : ℕ) → False

namespace NondegenerateRounds

variable {pSpec : ProtocolSpec n} [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]

/-- Every noninitial verifier message is immediately preceded by a prover message. -/
lemma dir_pred_eq_P_to_V (h : NondegenerateRounds pSpec) {i : Fin n}
    (hi : pSpec.dir i = .V_to_P) {k : ℕ} (hk : (i : ℕ) = k + 1) (hkn : k < n) :
    pSpec.dir ⟨k, hkn⟩ = .P_to_V := by
  cases hdir : pSpec.dir ⟨k, hkn⟩ with
  | P_to_V => rfl
  | V_to_P => exact (h.noAdjacentVerifierMessages i ⟨k, hkn⟩ hi hdir hk.symm).elim

/-- A prover-message length is nonzero. -/
lemma proverMessageSize_ne_zero (h : NondegenerateRounds pSpec) (i : pSpec.MessageIdx) :
    proverMessageSize i ≠ 0 := (h.proverMessagePos i).ne'

end NondegenerateRounds

end DuplexSpongeFS
