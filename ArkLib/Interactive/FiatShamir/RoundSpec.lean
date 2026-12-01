/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
public import ArkLib.Interactive.RoundSpec.Budget

/-!
# Fixed-round state restoration and Fiat–Shamir

For an alternating protocol with round errors `ε i`, both transformations have error at most
`Q * (⨆ i, ε i) + ∑ i, ε i`. Each adversarial query contributes at most the largest round error.
Completing the path contributes one error for each challenge. A final prover response is part of
the path and contributes no challenge error.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp Oracle
open scoped ENNReal BigOperators

variable {n : ℕ} {rounds : RoundSpec n} {ι S : Type} {ambient : OracleSpec ι}

variable {T : Path rounds.protocol → Type} {V : Verifier ambient rounds.protocol S T}
  {world : StatefulOracle ambient}
  {input : PromiseRelation S} {output : PromiseRelation.Family (Path rounds.protocol) T}
  {counts : ℕ ⊕ (ι ⊕ (S × ChallengeNode plainSig rounds.protocol)) → Prop} [DecidablePred counts]
  [DecidableEq S] [DecidableEq (ChallengeNode plainSig rounds.protocol)]
  [∀ i, SampleableType (rounds.Challenge i)]
  {ε : rounds.RoundErrors} {Q : ℕ}
  {εNode : ChallengeNode plainSig rounds.protocol → ℝ≥0∞} {e : ℝ≥0∞}

/-- Round-by-round soundness with per-round errors gives state-restoration soundness with
error `Q * (⨆ i, ε i) + ∑ i, ε i`. -/
theorem Verifier.srSoundness_of_rbrSoundness_rounds
    (h : V.rbrSoundness world.impl input output (challengeQueryImpl plainSig rounds.protocol)
      (rounds.roundEps ε))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srSoundness world counts input output Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  V.srSoundness_mono world counts (Verifier.srSoundness_of_rbrSoundness h hcounts) le_rfl
    (rounds.srError_le_rounds ε Q)

/-- For `n` rounds with node errors at most `e`, the state-restoration soundness error is at most
`(Q + n) * e`. -/
theorem Verifier.srSoundness_of_rbrSoundness_rounds_uniform
    (h : V.rbrSoundness world.impl input output (challengeQueryImpl plainSig rounds.protocol) εNode)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    V.srSoundness world counts input output Q ((Q + n : ℕ) * e) :=
  Verifier.srSoundness_of_rbrSoundness_uniform h hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

/-- Round-by-round soundness with per-round errors gives adaptive Fiat–Shamir soundness with
error `Q * (⨆ i, ε i) + ∑ i, ε i`. -/
theorem Verifier.fiatShamir_soundness_of_rbrSoundness_rounds
    (h : V.rbrSoundness world.impl input output (challengeQueryImpl plainSig rounds.protocol)
      (rounds.roundEps ε))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts input output Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  (V.fiatShamir_soundness_iff_sr counts Q world input output _).mpr
    (Verifier.srSoundness_of_rbrSoundness_rounds h hcounts)

/-- For `n` rounds with node errors at most `e`, the adaptive Fiat–Shamir soundness error is at most
`(Q + n) * e`. -/
theorem Verifier.fiatShamir_soundness_of_rbrSoundness_rounds_uniform
    (h : V.rbrSoundness world.impl input output (challengeQueryImpl plainSig rounds.protocol) εNode)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts input output Q
      ((Q + n : ℕ) * e) :=
  V.fiatShamir_soundness_of_rbrSoundness counts Q world h hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

variable {W : S → Transcript plainSig rounds.protocol → Type}
  {relOut : (stmt : S) → (tr : Transcript plainSig rounds.protocol) → T tr.path → W stmt tr → Prop}

section StateRestoration

variable {Out WitOut : S → Path rounds.protocol → Type}
  {statement : (obs : SROutcome ambient S rounds.protocol Out T) → Option (T obs.path)}
  {witness : ∀ stmt path, PlainView rounds.protocol path → ∀ t,
    Out stmt path → Option ((output path).Witness t)}
  {readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path}

/-- Round-by-round knowledge soundness with per-round errors gives state-restoration knowledge
soundness with error `Q * (⨆ i, ε i) + ∑ i, ε i`. The extractor uses the completed transcript
to decode the output witness and returns no input witness if decoding fails. Its running time is
unrestricted. [CO25, Definition 3.14] requires a deterministic polynomial-time extractor that
receives the statement, the final salt tuple, the final prover messages, and the prover's trace. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_rounds
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl input.admissible input.rel relOut
      (challengeQueryImpl plainSig rounds.protocol) (rounds.roundEps ε))
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, input.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (output tr.path).rel t w →
      ∃ d, decode stmt tr (readOut stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundness (Out := Out) world counts input output statement witness readOut Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  V.srKnowledgeSoundness_mono world counts
    (Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness h decode hrel hcounts) le_rfl
    (rounds.srError_le_rounds ε Q)

/-- For `n` rounds with node errors at most `e`, the state-restoration knowledge soundness error
is at most `(Q + n) * e`. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_rounds_uniform
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl input.admissible input.rel relOut
      (challengeQueryImpl plainSig rounds.protocol) εNode)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, input.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (output tr.path).rel t w →
      ∃ d, decode stmt tr (readOut stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    V.srKnowledgeSoundness (Out := Out) world counts input output statement witness readOut
      Q ((Q + n : ℕ) * e) :=
  Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform h decode hrel hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

end StateRestoration

variable {Out Wout : Transcript plainSig (Protocol.narg (Path rounds.protocol)) → Type}

/-- Round-by-round knowledge soundness with per-round errors gives adaptive Fiat–Shamir knowledge
soundness. One extractor achieves error `Q * (⨆ i, ε i) + ∑ i, ε i` at every query budget `Q`.
It uses the verifier's log to reconstruct the completed transcript, including challenges the
prover never queried. The extractor decodes the output witness at that transcript and returns
no input witness if decoding fails. Its running time is unrestricted. [CO25, Definition 3.6]
requires a deterministic polynomial-time extractor that receives the statement, proof, and the
prover's trace. -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness_rounds
    (D : S → Extractor.OutputDecoder (Out := Out) (Wout := Wout)
      (fun p => output (Protocol.narg.pathEquiv p)))
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl input.admissible input.rel relOut
      (challengeQueryImpl plainSig rounds.protocol) (rounds.roundEps ε))
    (decode : ∀ stmt (tr : Transcript plainSig rounds.protocol),
      Wout ⟨tr.path, ()⟩ → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, input.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (output tr.path).rel t w →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _)) counts input output D
      (fun q => q * (⨆ i, ε i) + ∑ i, ε i) := by
  obtain ⟨F, bounded⟩ := h
  apply (V.fiatShamir_knowledgeSoundness_iff_sr_uniform world counts input D _).mpr
  refine ⟨F.srExtractor decode, fun q => ?_⟩
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness (V := V)
    (world := world) (input := input) (output := output) (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) (readOut := FiatShamir.srReadOut D)
    (WitOut := fun _ p => Wout ⟨p, ()⟩) F bounded decode hrel hcounts q
  exact V.srKnowledgeSoundnessWith_mono world counts hs le_rfl (rounds.srError_le_rounds ε q)

/-- For `n` rounds with node errors at most `e`, one extractor achieves adaptive Fiat–Shamir
knowledge soundness error at most `(Q + n) * e` at every query budget `Q`. -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness_rounds_uniform
    (D : S → Extractor.OutputDecoder (Out := Out) (Wout := Wout)
      (fun p => output (Protocol.narg.pathEquiv p)))
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl input.admissible input.rel relOut
      (challengeQueryImpl plainSig rounds.protocol) εNode)
    (decode : ∀ stmt (tr : Transcript plainSig rounds.protocol),
      Wout ⟨tr.path, ()⟩ → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, input.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (output tr.path).rel t w →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _)) counts input output D
      (fun q => (q + n : ℕ) * e) :=
  V.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness world counts D h decode hrel hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

end Interactive
