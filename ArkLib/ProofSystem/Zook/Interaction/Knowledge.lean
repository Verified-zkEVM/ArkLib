/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.KnowledgeGlue
public import ArkLib.ProofSystem.Zook.Interaction.Protocol

/-! # ZOOK: the relation of round-by-round knowledge soundness

Theorem 10.2 of [CFW26] states round-by-round knowledge soundness with the relaxed relation of
the first interleaved code as the relaxation. With the levels counted from `0`, as in these
files, this is `R̃^{δ₀}_{C_in,0, sl₀}`; [CFW26] counts them from `1`. `inputRelation` is this
relation with the message and the randomness of the rows as the witness. The theorem is
`zook_rbrKnowledgeSoundness` in `Interaction/ProtocolKnowledge.lean`.

## Correspondence with [CFW26]

* `inputRelation`: Definition 5.7.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped ENNReal RightActions

section Relations

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq «Σ»] [Fintype ι] [Nonempty ι] {K ℓ a dₘ dₛ r : ℕ}

/-- The relaxed relation `R̃^δ_{C^{≡2^K}, sl}` of the interleaved code, with the message and the
randomness of the rows as the witness. Every row has its own mask. -/
def inputRelation (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (δ : ℝ)
    (x : (M × St) × (interleavedSlot ι «Σ» (K + 0)).bundle.Data)
    (w : FlatWitness R K ℓ a (p dₘ dₛ) r) : Prop :=
  relationPre (k := K) Enc_C sl slₐ δ x.1.1 x.1.2 x.2 w.1 w.2 (Enc_C_flat Enc_C w.1 w.2)

/-- The input language is the language of the input relation. -/
theorem inputLanguage_eq (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (δ : ℝ) :
    inputLanguage Enc_C sl slₐ δ = {x | ∃ w, inputRelation Enc_C sl slₐ δ x w} := by
  ext x
  constructor
  · rintro ⟨f, rand, ybar, h_d, h_y, h_μ⟩
    obtain rfl : ybar = Enc_C_flat Enc_C f rand := h_y
    exact ⟨(f, rand), h_d, rfl, h_μ⟩
  · rintro ⟨w, h⟩
    exact ⟨w.1, w.2, _, h⟩

end Relations

end Zook

end Whir
