/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Close
public import ArkLib.ProofSystem.Whir.Protocol.Domain

/-!
# The generic multi-level WHIR protocol

This module chains levels (`ArkLib.ProofSystem.Whir.Protocol.Level` and
`ArkLib.ProofSystem.Whir.Protocol.Overflow`) into the generic WHIR protocol. A protocol is a
telescope of `M` levels, each with its own domain (`Whir.FinDomain`), codes and folding round,
followed by the closing stage of `ArkLib.ProofSystem.Whir.Protocol.Close`. The telescope `Levels`
allows `M = 0`.

All scripts are in the `protocol` notation. The script of `M` levels is defined by recursion on
the telescope, and `whir` runs the levels and then the closing stage.

## Main definitions

* `Whir.Levels`, `Whir.whirLevelsSpec`, `Whir.whirLevels`: the telescope of levels and its script.
* `Whir.Levels.Sampleable` supplies the individual draws in `Whir.Levels.Samplers`. The instances
  `Whir.whirLevelsSpec.hasUniformChallenges` and `Whir.whirSpec.hasUniformChallenges` combine them.
* `Whir.WhirSpec`, `Whir.whirSpec`, `Whir.whir`: the full protocol.
* `Whir.Levels.Complete`, `Whir.WhirComplete`: the hypotheses of perfect completeness.

## Main statements

* `Whir.whirLevels_perfectlyComplete`, `Whir.whir_perfectlyComplete`: perfect completeness of the
  levels and of the full protocol.

## Implementation notes

The generic script reschedules [ACFY24], Construction 5.1 (`ArkLib.ProofSystem.Whir.Protocol.Level`
lists the differences). `ArkLib.ProofSystem.Whir.Protocol.Reschedule` proves that an ordinary
level with the batching seed drawn before the reads makes the same decision as `levelStep`.
Ordinary levels can sample out of domain, request replies and choose fixed or count-indexed
batching. A split level sends the supported high coefficients, samples the low message and checks
corrected columns. The closing stage supports direct and batched checks and an optional Sum-check
tail.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation

/-! ## The telescope of levels -/

/-- **A telescope of levels.** `Levels F D k C Df kf Cf` runs from a word with `k` row bits and
the code `C` over the domain `D` to a word with `kf` row bits and the code `Cf` over the domain
`Df`. The telescope `nil` has no level. Both `cons` and `overflow` run one level before the suffix.
A split level can use more working coefficients than the committed row contains. -/
inductive Levels (F : Type) [Field F] : (D : FinDomain) → (k : ℕ) → {n : ℕ} →
    EvaluableCode F n D.carrier → (Df : FinDomain) → (kf : ℕ) → {nf : ℕ} →
    EvaluableCode F nf Df.carrier → Type 1
  /-- No level: the word stays. -/
  | nil {D : FinDomain} {k n : ℕ} (C : EvaluableCode F n D.carrier) : Levels F D k C D k C
  /-- The level `L`, then the levels `rest` from the new word of `L`. -/
  | cons {D D' Df : FinDomain} {k k' c' kf nf : ℕ} {C₀ : EvaluableCode F (k' + c') D.carrier}
      {C' : EvaluableCode F c' D'.carrier} {Cf : EvaluableCode F nf Df.carrier}
      (L : LevelSpec F k k' C₀ C') (rest : Levels F D' k' C' Df kf Cf) : Levels F D k C₀ Df kf Cf
  /-- Fold to a larger buffer and commit its low part before continuing from the new word. -/
  | overflow {D D' Df : FinDomain} {k k' ℓ n c' kf nf : ℕ} {C₀ : EvaluableCode F n D.carrier}
      {C' : EvaluableCode F c' D'.carrier} {Cf : EvaluableCode F nf Df.carrier}
      (L : OverflowSpec F k k' ℓ C₀ C') (rest : Levels F D' k' C' Df kf Cf) :
      Levels F D k C₀ Df kf Cf

section Levels

variable {F : Type} [Field F] [DecidableEq F]

/-- **The protocol spec of a telescope**: the specs of its levels, appended in order. -/
def whirLevelsSpec {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → OracleProtocolSpec
  | .nil _ => OracleProtocolSpec.done
  | .cons L rest => FreeM.append (levelSpec L) fun _ => whirLevelsSpec rest
  | .overflow L rest => FreeM.append (overflowSpec L) fun _ => whirLevelsSpec rest

/-- One uniform sampler per level. The suffix may have different challenge types. -/
abbrev Levels.Samplers {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → Type 1
  | .nil _ => PUnit
  | .cons L rest => HasUniformChallenges (levelSpec L) × rest.Samplers
  | .overflow L rest => HasUniformChallenges (overflowSpec L) × rest.Samplers

/-- The tuple of samplers for a telescope. Instance search follows this tuple without
having to infer a decomposition of the input width into row and column bits. -/
class Levels.Sampleable (samplers : Type 1) where
  /-- The draws of each level in order. -/
  draws : samplers

/-- The empty telescope needs no draws. -/
instance Levels.sampleableNil : Levels.Sampleable PUnit := ⟨PUnit.unit⟩

/-- Prepend one ordinary or split level to the sequence of samplers. -/
instance Levels.sampleableCons {p : OracleProtocolSpec} {rest : Type 1}
    [h : HasUniformChallenges p] [t : Levels.Sampleable rest] :
    Levels.Sampleable (HasUniformChallenges p × rest) :=
  ⟨h, t.draws⟩

/-- Compose the leaf samplers in transcript order, including the empty telescope. -/
instance whirLevelsSpec.hasUniformChallenges {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) →
      [Levels.Sampleable Ls.Samplers] → HasUniformChallenges (whirLevelsSpec Ls)
  | .nil _, _ => HasUniformChallenges.done
  | .cons _ rest, h | .overflow _ rest, h =>
    @HasUniformChallenges.append _ _ h.draws.1 fun _ =>
      letI : Levels.Sampleable rest.Samplers := ⟨h.draws.2⟩
      whirLevelsSpec.hasUniformChallenges rest

/-- **The levels of WHIR**: the levels of the telescope, one after the other. The input is a claim
on the first message with the first word as the oracle, and the output is the claim on the last
message with the last word as the oracle. -/
def whirLevels {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) →
      Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F D.carrier k).bundle
        (LinearClaim F (kf + nf)) (wordSlot F Df.carrier kf).bundle (whirLevelsSpec Ls)
        (Fin (2 ^ (k + n)) → F) (Fin (2 ^ (kf + nf)) → F)
  | .nil _ =>
    protocol
      input cl, oracles f
      output cl, oracles f
  | .cons L rest =>
    protocol
      input cl
      run cl ← levelStep L
      run whirLevels rest
  | .overflow L rest =>
    protocol
      input cl
      run cl ← overflowStep L
      run whirLevels rest

end Levels

/-! ## The protocol -/

/-- **The parameters of WHIR**, from a word with `k` row bits and the code `C` over the domain
`D`: the telescope of levels to the last word and the closing stage on it. -/
structure WhirSpec (F : Type) [Field F] [DecidableEq F] (D : FinDomain) (k : ℕ) {n : ℕ}
    (C : EvaluableCode F n D.carrier) : Type 1 where
  /-- The domain of the last word. -/
  Df : FinDomain
  /-- The row bits of the last word. -/
  kf : ℕ
  /-- The message bits of the code of the last word. -/
  nf : ℕ
  /-- The code of the last word. -/
  Cf : EvaluableCode F nf Df.carrier
  /-- The levels. -/
  levels : Levels F D k C Df kf Cf
  /-- The closing stage. -/
  close : CloseSpec F kf Cf

section Whir

variable {F : Type} [Field F] [DecidableEq F] {D : FinDomain} {k n : ℕ}
  {C : EvaluableCode F n D.carrier}

/-- **The protocol spec of WHIR**: the specs of the levels, then the spec of the closing stage. -/
abbrev whirSpec (W : WhirSpec F D k C) : OracleProtocolSpec :=
  FreeM.append (whirLevelsSpec W.levels) fun _ => closeSpec W.close

/-- After the levels the verifier uses the closing sampler on every path. -/
instance whirSpec.hasUniformChallenges (W : WhirSpec F D k C)
    [h : HasUniformChallenges (whirLevelsSpec W.levels)]
    [t : HasUniformChallenges (closeSpec W.close)] :
    HasUniformChallenges (whirSpec W) :=
  @HasUniformChallenges.append _ _ h fun _ => t

/-- **The generic WHIR protocol** runs the levels of the telescope, then
the closing stage. The input is a claim on the message with its committed word as the oracle and
the message as the prover's state. The output consists of the terminal claim, the low coefficients
of the final message and the last word as the oracle. -/
def whir (W : WhirSpec F D k C) :
    Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F D.carrier k).bundle
      (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F)) (wordSlot F W.Df.carrier W.kf).bundle
      (whirSpec W) (Fin (2 ^ (k + n)) → F) (Fin (2 ^ W.nf) → F) :=
  protocol
    input cl
    run cl ← whirLevels W.levels
    run closeStage W.close

end Whir

/-! ## Perfect completeness -/

section Completeness

variable {F : Type} [Field F] [DecidableEq F]

/-- **The hypotheses of perfect completeness of a telescope**, from rows supported below `Din` to
rows supported below `Dout`: each level is complete from the bound of its input to the bound of the
next level. -/
def Levels.Complete {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → ℕ → ℕ → Prop
  | .nil _, Din, Dout => Dout = Din
  | .cons L rest, Din, Dout => ∃ D', LevelComplete L Din D' ∧ rest.Complete D' Dout
  | .overflow L rest, Din, Dout => ∃ D', OverflowComplete L Din D' ∧ rest.Complete D' Dout

/-- **Perfect completeness of the levels.** Every level maps the honest relation of its input word
to the honest relation of its new word, so the telescope maps the honest relation of the first
word to that of the last word. -/
theorem whirLevels_perfectlyComplete {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier}
    (Ls : Levels F D k C Df kf Cf) {Din Dout : ℕ} (h : Ls.Complete Din Dout) :
    Choreo.PerfectlyComplete (whirLevels Ls) (honestRel C k Din) (honestRel Cf kf Dout) := by
  induction Ls generalizing Din with
  | nil C =>
    change Dout = Din at h
    subst Dout
    simp only [whirLevels, whirLevelsSpec]
    intro x w hx a ha
    simp only [jointRun, withInputOracles,
      jointRunAux_finish] at ha
    obtain rfl := (mem_support_pure_iff _ _).mp ha
    exact ⟨rfl, hx⟩
  | cons L rest ih =>
    obtain ⟨D', hL, hr⟩ := h
    exact PerfectlyComplete.bind (levelStep_perfectlyComplete L hL) (ih hr)
  | overflow L rest ih =>
    obtain ⟨D', hL, hr⟩ := h
    exact PerfectlyComplete.bind (overflowStep_perfectlyComplete L hL) (ih hr)

/-- For input rows supported below `Din`, the levels are complete up to some support bound
`Dout` and the closing stage is complete from `Dout`. -/
def WhirComplete {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (Din : ℕ) : Prop :=
  ∃ Dout, W.levels.Complete Din Dout ∧ CloseComplete W.close Dout

/-- **Perfect completeness of WHIR.** Suppose the input message satisfies the claim, its rows
are supported below `Din` and the first word encodes it. The honest execution succeeds and the
terminal claim holds on the returned low coefficients. -/
theorem whir_perfectlyComplete {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) {Din : ℕ} (h : WhirComplete W Din) :
    Choreo.PerfectlyComplete (whir W) (honestRel C k Din) closeHonestOut := by
  obtain ⟨Dout, hls, hc⟩ := h
  exact PerfectlyComplete.bind (whirLevels_perfectlyComplete W.levels hls)
    (closeStage_perfectlyComplete W.close hc)

end Completeness

end Whir
