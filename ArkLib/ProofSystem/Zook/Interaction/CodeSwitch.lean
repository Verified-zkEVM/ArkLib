/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Zook.Shared.CodeSwitch

/-! # ZOOK: the code switch as a `Choreo` script

Construction 9.9 of [CFW26]: the prover re-encodes its message and randomness in the new code, the
verifier asks for out-of-domain rows of the new message, then queries the old word and batches all
the claims with the coefficients `ze(ρ)`.

The witness is the message and the randomness `(f, r)` of the old code. The honest prover samples
the padding `r_ood` and the randomness `r'` of the new encoding, and its state becomes the message
`(f, r, r_ood)` of the new code with `r'`.

## Correspondence with [CFW26]

* `codeSwitch`: Construction 9.9.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo
open scoped Interactive.Choreo.ProtocolNotation RightActions

variable {R M «Σ'» ι ι' St Dood Dze W' : Type} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
  {ℓ r rood r' w t tood : ℕ}

/-- A word over the alphabet `A`, queried by position. -/
@[reducible]
def wordSlot (ι A : Type) : OracleSlot :=
  ⟨ι → A, OracleInterface.instFunction⟩

/-- The message `(f, r, r_ood)` of the new code. -/
def switchMessage (x : (Fin ℓ → R) × (Fin r → R)) (ood : Fin rood → R) : Fin (ℓ + r + rood) → R :=
  Fin.append (Fin.append x.1 x.2) ood

variable (M «Σ'» ι ι') in
/-- The protocol spec of the code switch: the new word, the out-of-domain sample and its answers,
then the queried positions with the batching randomness. -/
abbrev codeSwitchProtocolSpec (Dood Dze : Type) (t tood : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ι' → «Σ'») OracleInterface.instFunction <|
    OracleProtocolSpec.challenge Dood <|
      OracleProtocolSpec.message (Fin tood → M) fun _ ↦
        OracleProtocolSpec.challenge ((Fin t → ι) × Dze) OracleProtocolSpec.done

/-- The code switch: the prover sends the new word and then the out-of-domain answers, and the
verifier queries the old word at `t` positions and batches the claims. The prover's state after the
protocol is `next` of the new message and its randomness, so that another protocol can follow. -/
def codeSwitch
    [SampleableType R]
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W') :
    OracleScript
      (M × St) (wordSlot ι (Fin w → M)).bundle
      (M × SwitchState St Dood ι Dze t tood w) (wordSlot ι' «Σ'»).bundle
      (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood)
      ((Fin ℓ → R) × (Fin r → R)) W' :=
  protocol
    input (μ, st), oracles y, witness wit
    prover runs fresh ← $ᵗ ((Fin rood → R) × (Fin r' → R))
    prover sends oracle g : ι' → «Σ'» := Enc_C' (switchMessage wit fresh.1, fresh.2),
      witness (switchMessage wit fresh.1, fresh.2)
    verifier sends challenge ρood : Dood
    prover sends ys : Fin tood → M := zeood ρood ⋆ᵥ wit.1
    verifier sends challenge c : (Fin t → ι) × Dze
    verifier queries vals i : Fin w → M := y (c.1 i) for i < t
    output ((switchClaims μ ys vals ᵥ⋆ ze c.2) 0, switchState st ρood c.1 c.2), oracles g,
      witness next wit

end Zook

end Whir

end
