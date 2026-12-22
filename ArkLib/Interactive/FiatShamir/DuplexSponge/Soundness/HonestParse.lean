/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LockstepInjectivity

/-!
# Parsing honest squeeze inputs

Re-exports `HonestOps`, `HonestChain`, and `LockstepInjectivity`, which prove tree-general
honest-parse stability (`honestSqueezeInput_append`) and injectivity
(`Codec.honestSqueezeInput_injective`) under `Codec.ChallengesAligned`.
-/
