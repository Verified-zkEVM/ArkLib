/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

import ArkLib.ProofSystem.Whir.Spec.Interaction.Protocol
import ArkLib.ProofSystem.Whir.Spec.Legacy.Reduction

/-!
# WHIR: the evaluation domains

1. A family of domains requires `|Lᵢ| ≥ 2^(mᵢ)`. One variable on a one-point first domain, on
   which the fold of the honest constant-one word over `ZMod 2` is `0`, has no family.
2. The next word of a code switch may be on a domain other than that of the input word: here the
   input word is on a domain of size `2^2` and the next word is on a domain of size `2^3`.
3. The domains `Lᵢ₊₁ = Lᵢ^(2^kᵢ)` are one family.

The scripts of the interaction model compute on CompPoly carriers, so the examples on them are
not `noncomputable`.
-/

open Whir.Spec Interactive.Choreo

variable {F : Type} [Field F] [DecidableEq F]

example (params : FoldingParams 1) (domains : Domains F params) :
    domains.log_order 0 ≠ 0 :=
  fun h ↦ absurd (h ▸ domains.numVarsRec_le 0 : (1 : ℕ) ≤ 0) (by decide)

example {degZ degX : ℕ} [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain 2 F) (domain' : Domain.SmoothCosetFftDomain 3 F)
    (t : ℕ) :
    OracleScript
      (CStatement F 1 degZ degX) (wordSlot F 2).bundle
      (CSumcheckStatement F 1 degZ degX 0) (wordSlot F 3).bundle
      (codeSwitchProtocolSpec F 2 3 t)
      (CMultilinear F 1) (CMultilinear F 1) :=
  codeSwitch domain domain' t

example {num_vars log_order degZ degX : ℕ} [NeZero degZ] [NeZero degX]
    (params : FoldingParams num_vars) (domain : Domain.SmoothCosetFftDomain log_order F)
    (h : num_vars ≤ log_order) :=
  whir (degZ := degZ) (degX := degX) params (Domains.ofSubdomains params domain h)

noncomputable example {ι : Type} (oSpec : OracleSpec ι) [SampleableType F] [Inhabited F]
    {degZ degX : ℕ} [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain 4 F) (domain' : Domain.SmoothCosetFftDomain 3 F)
    (t : ℕ) :=
  foldReduction (degZ := degZ) (degX := degX) oSpec domain domain' 3 2 t (by decide)
