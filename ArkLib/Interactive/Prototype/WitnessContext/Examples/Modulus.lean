/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Challenge-selected modular arithmetic and public echo -/

@[expose] public section

namespace Interactive.WitnessContext.Examples.Modulus

open PFunctor FreeM OracleSpec

/-- The verifier samples a prime modulus. -/
abbrev Prime := {q : ℕ // q.Prime}

/-- The protocol samples a modulus and receives no public prover message. -/
abbrev fixed : Protocol := .challenge Prime .done

/-- The submitted coefficients are integers of fixed width. -/
def coefficients (width : ℕ) :
    IndexedRelation (Path fixed) (fun _ => (q : Prime) × (Fin width → ZMod q.val)) where
  Witness _ := Fin width → ℤ
  rel _ t w := ∀ i, (w i : ZMod t.1.val) = t.2 i

/-- Every pair of primes produces the same public path. -/
theorem same_path (q r : Prime) :
    Transcript.path (roles := plainRoles) (s := fixed) ⟨q, ()⟩ = Transcript.path
      (roles := plainRoles) (s := fixed) ⟨r, ()⟩ := rfl

/-- The coefficient carrier is the same for any two prime challenges. -/
theorem same_carrier (width : ℕ) (q r : Prime) :
    Submitted (roles := plainRoles) (coefficients width) ⟨q, ()⟩ =
      Submitted (roles := plainRoles) (coefficients width) ⟨r, ()⟩ := rfl

/-- The relation checks the coefficient reductions in the accepted modulus. -/
theorem coefficients_iff (width : ℕ) (q : Prime) (target : Fin width → ZMod q.val)
    (w : Fin width → ℤ) :
    valid (roles := plainRoles) (coefficients width) ⟨⟨q, ()⟩, w, some ⟨q, target⟩⟩ ↔
      (fun i => (w i : ZMod q.val)) = target := by
  exact (valid_some (roles := plainRoles) (coefficients width) ⟨q, ()⟩ w ⟨q, target⟩).trans
    funext_iff.symm

/-- In the echo protocol the prover sends a public prime after receiving the challenge. -/
abbrev echoProtocol : Protocol := .challenge Prime (.message Prime fun _ => .done)

/-- The public echo selects the carrier. -/
def echoed : IndexedRelation (Path echoProtocol) (fun _ => Unit) :=
  ⟨fun p => ZMod p.2.1.val, fun _ _ _ => True⟩

/-- The verifier accepts exactly when the prover echoes the sampled prime. -/
def verdict (q echo : Prime) : Option Unit := if echo = q then some () else none

/-- The verifier checks the echo against the challenge in its view. -/
def echoVerifier : Verifier emptySpec echoProtocol Unit (fun _ => Unit) where
  decide _ p view := OptionT.mk (pure (verdict view.val.1 p.2.1))

/-- An accepting verdict implies that the public echo equals the challenge. -/
theorem echo_of_verdict (q echo : Prime) (t : Unit) (h : verdict q echo = some t) :
    echo = q := by
  by_contra hne
  simp [verdict, hne] at h

/-- The verifier rejects a mismatched echo. -/
theorem verdict_none_of_ne (q echo : Prime) (h : echo ≠ q) : verdict q echo = none := by
  simp [verdict, h]

/-- On the completed view the echo decision is pure and checks the challenged value. -/
theorem echoVerifier_decide (q echo : Prime) :
    (echoVerifier.decide () ⟨(), echo, ()⟩
      (toPlainView echoProtocol ⟨q, echo, ()⟩)).run = pure (verdict q echo) := rfl

/-- The witness carrier follows the public prime for either challenge. -/
theorem echo_carrier (q echo : Prime) :
    Submitted (roles := plainRoles) echoed ⟨q, echo, ()⟩ = ZMod echo.val := rfl

end Interactive.WitnessContext.Examples.Modulus
