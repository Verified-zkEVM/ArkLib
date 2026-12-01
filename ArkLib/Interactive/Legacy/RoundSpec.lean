/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Legacy.Protocol
public import ArkLib.Interactive.RoundSpec

/-!
# Round lists for alternating legacy protocols

Pair each prover message with the verifier challenge that follows it. The resulting round list
defines the same plain protocol as the legacy embedding.
-/

@[expose] public section

namespace Interactive.Legacy

variable {n : ℕ}

private def roundSpecFrom (pSpec : ProtocolSpec (2 * n)) (k m : ℕ) (h : k + m = n) :
    RoundSpec m where
  Message i := pSpec.«Type» ⟨2 * ((i : ℕ) + k), by have := i.isLt; omega⟩
  Challenge i := pSpec.«Type» ⟨2 * ((i : ℕ) + k) + 1, by have := i.isLt; omega⟩

/-- Pair the legacy payload types at steps `2 * i` and `2 * i + 1` into round `i`. -/
def toRoundSpec (pSpec : ProtocolSpec (2 * n)) : RoundSpec n :=
  ⟨fun i => pSpec.«Type» ⟨2 * i, by have := i.isLt; omega⟩,
    fun i => pSpec.«Type» ⟨2 * i + 1, by have := i.isLt; omega⟩⟩

private theorem roundSpecFrom_tail (pSpec : ProtocolSpec (2 * n)) (k m : ℕ)
    (h : k + (m + 1) = n) :
    (roundSpecFrom pSpec k (m + 1) h).tail = roundSpecFrom pSpec (k + 1) m (by omega) := by
  unfold RoundSpec.tail roundSpecFrom
  congr 1 <;> funext i <;> apply congrArg pSpec.«Type» <;> apply Fin.ext <;>
    simp only [Fin.val_succ] <;> omega

private theorem suffix_eq_roundSpecFrom (pSpec : ProtocolSpec (2 * n))
    (hMessage : ∀ i : Fin n, pSpec.dir ⟨2 * i, by have := i.isLt; omega⟩ = .P_to_V)
    (hChallenge : ∀ i : Fin n, pSpec.dir ⟨2 * i + 1, by have := i.isLt; omega⟩ = .V_to_P)
    (k m : ℕ) (h : k + m = n) :
    suffix pSpec (2 * k) (2 * m) (by omega) = (roundSpecFrom pSpec k m h).protocol := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    have hLength : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hNext : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    let r := roundSpecFrom pSpec k (m + 1) h
    have hm : plainRound pSpec ⟨2 * k, by omega⟩ = .message (r.Message 0) := by
      have hdir : pSpec.dir ⟨2 * k, by omega⟩ = .P_to_V := hMessage ⟨k, by omega⟩
      simp only [plainRound, hdir, plainPos, r, roundSpecFrom, Fin.val_zero, Nat.zero_add]
    have hc : plainRound pSpec ⟨2 * k + 1, by omega⟩ = .challenge (r.Challenge 0) := by
      have hdir : pSpec.dir ⟨2 * k + 1, by omega⟩ = .V_to_P := hChallenge ⟨k, by omega⟩
      simp only [plainRound, hdir, plainPos, r, roundSpecFrom, Fin.val_zero, Nat.zero_add]
    have hTail : suffix pSpec (2 * k + 1 + 1) (2 * m) (by omega) = r.tail.protocol := by
      simpa only [hNext, roundSpecFrom_tail, r] using ih (k + 1) (by omega)
    change chain (P := PlainPoly) (plainRound pSpec) (2 * k) (2 * (m + 1)) _ = _
    simp only [hLength, chain_succ]
    let prependPair (p : PlainPos × PlainPos × Protocol) : Protocol :=
      .liftBind p.1 fun _ => .liftBind p.2.1 fun _ => p.2.2
    have hPair :
        (plainRound pSpec ⟨2 * k, by omega⟩, plainRound pSpec ⟨2 * k + 1, by omega⟩,
          suffix pSpec (2 * k + 1 + 1) (2 * m) (by omega)) =
        (.message (r.Message 0), .challenge (r.Challenge 0), r.tail.protocol) :=
      Prod.ext hm (Prod.ext hc hTail)
    exact congrArg prependPair hPair

/-- When the legacy directions alternate between a prover message and a verifier challenge,
the legacy embedding agrees with the round-list protocol. -/
theorem protocol_toRoundSpec (pSpec : ProtocolSpec (2 * n))
    (hMessage : ∀ i : Fin n, pSpec.dir ⟨2 * i, by have := i.isLt; omega⟩ = .P_to_V)
    (hChallenge : ∀ i : Fin n, pSpec.dir ⟨2 * i + 1, by have := i.isLt; omega⟩ = .V_to_P) :
    protocol pSpec = (toRoundSpec pSpec).protocol :=
  suffix_eq_roundSpecFrom pSpec hMessage hChallenge 0 n (Nat.zero_add n)

/-- The same protocol equality holds below the salt used by the legacy challenge-key equivalence. -/
theorem saltedProtocol_toRoundSpec (Salt : Type) (pSpec : ProtocolSpec (2 * n))
    (hMessage : ∀ i : Fin n, pSpec.dir ⟨2 * i, by have := i.isLt; omega⟩ = .P_to_V)
    (hChallenge : ∀ i : Fin n, pSpec.dir ⟨2 * i + 1, by have := i.isLt; omega⟩ = .V_to_P) :
    saltedProtocol Salt pSpec = Protocol.message Salt (fun _ => (toRoundSpec pSpec).protocol) :=
  congrArg (fun s => Protocol.message Salt fun _ => s)
    (protocol_toRoundSpec pSpec hMessage hChallenge)

end Interactive.Legacy
