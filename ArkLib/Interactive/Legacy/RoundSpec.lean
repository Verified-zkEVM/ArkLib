/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Legacy.Protocol
public import ArkLib.Interactive.RoundSpec

/-!
# Round lists for alternating legacy protocols

Pair each verifier challenge with the prover message that precedes it. The round list preserves
the optional final prover message and defines the same plain protocol as the legacy embedding.
-/

@[expose] public section

namespace Interactive.Legacy

/-- Use the legacy payload types at steps `2 * i` and `2 * i + 1` as the message and challenge
types of round `i`, respectively. When `hasFinal` is true, step `2 * n` supplies the final prover
message type. -/
def toRoundSpec (n : ℕ) (hasFinal : Bool) (pSpec : _root_.ProtocolSpec (2 * n + hasFinal.toNat)) :
    RoundSpec n where
  Message i := pSpec.«Type» ⟨2 * i, by have := i.isLt; omega⟩
  Challenge i := pSpec.«Type» ⟨2 * i + 1, by have := i.isLt; omega⟩
  finalMessage := if h : hasFinal = true then some (pSpec.«Type» ⟨2 * n, by simp [h]⟩) else none

variable {n : ℕ} {hasFinal : Bool}

private def roundSpecFrom (pSpec : _root_.ProtocolSpec (2 * n + hasFinal.toNat))
    (k m : ℕ) (h : k + m = n) : RoundSpec m where
  Message i := (toRoundSpec n hasFinal pSpec).Message ⟨(i : ℕ) + k, by have := i.isLt; omega⟩
  Challenge i := (toRoundSpec n hasFinal pSpec).Challenge ⟨(i : ℕ) + k, by have := i.isLt; omega⟩
  finalMessage := (toRoundSpec n hasFinal pSpec).finalMessage

private theorem roundSpecFrom_tail (pSpec : _root_.ProtocolSpec (2 * n + hasFinal.toNat)) (k m : ℕ)
    (h : k + (m + 1) = n) :
    (roundSpecFrom pSpec k (m + 1) h).tail = roundSpecFrom pSpec (k + 1) m (by omega) := by
  unfold RoundSpec.tail roundSpecFrom toRoundSpec
  congr 1 <;> funext i <;> apply congrArg pSpec.«Type» <;> apply Fin.ext <;>
    simp only [Fin.val_succ] <;> omega

private theorem suffix_eq_roundSpecFrom (pSpec : _root_.ProtocolSpec (2 * n + hasFinal.toNat))
    (hMessage : ∀ i : Fin n, pSpec.dir ⟨2 * i, by have := i.isLt; omega⟩ = .P_to_V)
    (hChallenge : ∀ i : Fin n, pSpec.dir ⟨2 * i + 1, by have := i.isLt; omega⟩ = .V_to_P)
    (hFinal : ∀ h : hasFinal = true, pSpec.dir ⟨2 * n, by simp [h]⟩ = .P_to_V)
    (k m : ℕ) (h : k + m = n) :
    suffix pSpec (2 * k) (2 * m + hasFinal.toNat) (by omega) =
      (roundSpecFrom pSpec k m h).protocolSpec := by
  induction m generalizing k with
  | zero =>
    have hk : k = n := by omega
    subst k
    cases hasFinal with
    | false => rfl
    | true =>
      have hPosition : plainRound pSpec ⟨2 * n, by simp⟩ =
          .message (pSpec.«Type» ⟨2 * n, by simp⟩) := by
        simp only [plainRound, hFinal rfl, plainPos]
      exact congrArg (fun pos => (.liftBind pos fun _ => ProtocolSpec.done : ProtocolSpec))
        hPosition
  | succ m ih =>
    have hLength : 2 * (m + 1) + hasFinal.toNat = (2 * m + hasFinal.toNat + 1) + 1 := by
      omega
    have hNext : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    let r := roundSpecFrom pSpec k (m + 1) h
    have hm : plainRound pSpec ⟨2 * k, by omega⟩ = .message (r.Message 0) := by
      have hdir : pSpec.dir ⟨2 * k, by omega⟩ = .P_to_V := hMessage ⟨k, by omega⟩
      simp only [plainRound, hdir, plainPos, r, roundSpecFrom,
        toRoundSpec, Fin.val_zero, Nat.zero_add]
    have hc : plainRound pSpec ⟨2 * k + 1, by omega⟩ = .challenge (r.Challenge 0) := by
      have hdir : pSpec.dir ⟨2 * k + 1, by omega⟩ = .V_to_P := hChallenge ⟨k, by omega⟩
      simp only [plainRound, hdir, plainPos, r, roundSpecFrom,
        toRoundSpec, Fin.val_zero, Nat.zero_add]
    have hTail : suffix pSpec (2 * k + 1 + 1) (2 * m + hasFinal.toNat) (by omega) =
        r.tail.protocolSpec := by
      simpa only [hNext, roundSpecFrom_tail, r] using ih (k + 1) (by omega)
    change chain (P := PlainPoly) (plainRound pSpec) (2 * k)
      (2 * (m + 1) + hasFinal.toNat) _ = _
    simp only [hLength, chain_succ]
    let prependPair (p : PlainPos × PlainPos × ProtocolSpec) : ProtocolSpec :=
      .liftBind p.1 fun _ => .liftBind p.2.1 fun _ => p.2.2
    have hPair :
        (plainRound pSpec ⟨2 * k, by omega⟩, plainRound pSpec ⟨2 * k + 1, by omega⟩,
          suffix pSpec (2 * k + 1 + 1) (2 * m + hasFinal.toNat) (by omega)) =
        (.message (r.Message 0), .challenge (r.Challenge 0), r.tail.protocolSpec) :=
      Prod.ext hm (Prod.ext hc hTail)
    exact congrArg prependPair hPair

/-- The legacy embedding of a sequence of message and challenge pairs, with an optional final
prover message, agrees with its round-list protocol. -/
theorem protocol_toRoundSpec (n : ℕ) (hasFinal : Bool)
    (pSpec : _root_.ProtocolSpec (2 * n + hasFinal.toNat))
    (hMessage : ∀ i : Fin n, pSpec.dir ⟨2 * i, by have := i.isLt; omega⟩ = .P_to_V)
    (hChallenge : ∀ i : Fin n, pSpec.dir ⟨2 * i + 1, by have := i.isLt; omega⟩ = .V_to_P)
    (hFinal : ∀ h : hasFinal = true, pSpec.dir ⟨2 * n, by simp [h]⟩ = .P_to_V) :
    protocol pSpec = (toRoundSpec n hasFinal pSpec).protocolSpec :=
  suffix_eq_roundSpecFrom pSpec hMessage hChallenge hFinal 0 n (Nat.zero_add n)

/-- If the legacy steps alternate prover messages and verifier challenges and any final step is
a prover message, the salted embedding is a prover move of type `Salt` followed by the
round-list protocol. -/
theorem saltedProtocol_toRoundSpec (Salt : Type) (n : ℕ) (hasFinal : Bool)
    (pSpec : _root_.ProtocolSpec (2 * n + hasFinal.toNat))
    (hMessage : ∀ i : Fin n, pSpec.dir ⟨2 * i, by have := i.isLt; omega⟩ = .P_to_V)
    (hChallenge : ∀ i : Fin n, pSpec.dir ⟨2 * i + 1, by have := i.isLt; omega⟩ = .V_to_P)
    (hFinal : ∀ h : hasFinal = true, pSpec.dir ⟨2 * n, by simp [h]⟩ = .P_to_V) :
    saltedProtocol Salt pSpec =
      ProtocolSpec.message Salt (fun _ => (toRoundSpec n hasFinal pSpec).protocolSpec) :=
  congrArg (fun protocol => ProtocolSpec.message Salt fun _ => protocol)
    (protocol_toRoundSpec n hasFinal pSpec hMessage hChallenge hFinal)

end Interactive.Legacy
