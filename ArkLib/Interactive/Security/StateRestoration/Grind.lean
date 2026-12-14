/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Grind
public import ArkLib.Interactive.Security.StateRestoration.Insert

/-!
# State-restoration security of a protocol with grinding

This file specializes `Verifier.srSoundness_of_rbrSoundness` and
`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness` (`StateRestoration/OfRoundByRound`) to
the verifier `V.withGrinding g Nonce` of the protocol with grinding `p.withGrinding g Nonce`
(`ArkLib.Interactive.ProtocolSpec.Grind`). The state-restoration game on `p.withGrinding g Nonce`
keys each challenge by the input statement and a challenge node of the protocol with grinding.
That node records the prover messages before it, including the nonces, and not the earlier
challenges. A new nonce gives a new key, and a cache miss at that key gives a fresh uniform
answer. A repeated key returns the cached answer and still counts toward the budget `Q`.

The error bounds are written with the errors and paths of `p`. With error `ε c` at each challenge
node `c` of `p`, and with `δ c = Pr[(g c).pass w]` the probability that a uniform word of the check
`g c` passes, the error at budget `Q` is

`Q * (⨆ c, ε c * δ c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c * δ c`.

It is at most `(Q + k) * e` when every scaled node error `ε c * δ c` is at most `e` and every path
of `p` has at most `k` challenges. With `ε c ≤ e` and `δ c ≤ (2 ^ bits)⁻¹` at every node, the
error is at most `(Q + k) * (e * (2 ^ bits)⁻¹)`, again with at most `k` challenges on every path
of `p`. Every bound assumes that every keyed prover query counts toward `Q`, including a query
whose key is already in the cache (`hcounts`). The check `GrindingCheck.powWord (b c)` meets
`δ c ≤ (2 ^ bits)⁻¹` when `bits ≤ b c` (`GrindingCheck.prEvent_powWord_pass_le`).

## Main statements

* `Verifier.srSoundness_withGrinding`, `Verifier.srSoundness_withGrinding_uniform`,
  `Verifier.srSoundness_withGrinding_of_le_bits`: state-restoration soundness of
  `V.withGrinding g Nonce`.
* `Verifier.srKnowledgeSoundness_withGrinding`,
  `Verifier.srKnowledgeSoundness_withGrinding_uniform`,
  `Verifier.srKnowledgeSoundness_withGrinding_of_le_bits`: state-restoration knowledge soundness
  of `V.withGrinding g Nonce`.
* `Verifier.srKnowledgeSoundnessWith_withGrinding`: the same for the extractor
  `F.srExtractorOfInserted (fun _ x => x.2) decode` built from a knowledge state function `F` of
  `V`, which runs `F` along the transcript without grinding.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
  {g : ChallengeNode plainRoles p → GrindingCheck} {Nonce : ChallengeNode plainRoles p → Type}
  {StmtOut : Type} {V : Verifier ambient p StmtIn StmtOut}
  {world : StatefulOracle unifSpec ambient}
  {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
  {ε : ChallengeNode plainRoles p → ℝ≥0∞} {Q k bits : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.withGrinding g Nonce))]
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.withGrinding g Nonce) c)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (p.withGrinding g Nonce))) → Prop}
  [DecidablePred counts]

/-- **State-restoration soundness with grinding.** Let `V` be round-by-round sound with uniform
challenges and error `ε c` at each challenge node `c`. Then `V.withGrinding g Nonce` is
state-restoration sound with error

`Q * (⨆ c, ε c * δ c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c * δ c`

over the nodes and paths of `p`, where `δ c = Pr[(g c).pass w]` is the probability that a uniform
word of the check `g c` passes. Every keyed prover query counts toward the budget `Q`, including
a query whose key is already in the cache. -/
theorem Verifier.srSoundness_withGrinding [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.withGrinding g Nonce).srSoundness world counts inputLanguage outputLanguage Q
      (Q * (⨆ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true]) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path,
          ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true]) :=
  V.srSoundness_ofInserted h _ _ prEvent_pass_and_le hcounts

/-- **State-restoration soundness with grinding, uniform form.** With `ε c * Pr[(g c).pass w] ≤ e`
at every challenge node of `p` and at most `k` challenge nodes on every path of `p`, the verifier
`V.withGrinding g Nonce` is state-restoration sound with error `(Q + k) * e`. Every keyed prover
query counts toward `Q`, including a query whose key is already in the cache. -/
theorem Verifier.srSoundness_withGrinding_uniform [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding g Nonce).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * e) :=
  V.srSoundness_ofInserted_uniform h _ _ prEvent_pass_and_le hcounts hε hcount

/-- **State-restoration soundness with grinding, minimum bit count.** With `ε c ≤ e` and a pass
probability `Pr[(g c).pass w]` of at most `(2 ^ bits)⁻¹` at every challenge node of `p`, and at
most `k` challenge nodes on every path of `p`, the verifier `V.withGrinding g Nonce` is
state-restoration sound with error `(Q + k) * (e * (2 ^ bits)⁻¹)`. Every keyed prover query counts
toward `Q`, including a query whose key is already in the cache. -/
theorem Verifier.srSoundness_withGrinding_of_le_bits [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hpass : ∀ c, Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤
      ((2 : ℝ≥0∞) ^ bits)⁻¹)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding g Nonce).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  Verifier.srSoundness_withGrinding_uniform h hcounts (fun c => mul_le_mul' (hε c) (hpass c))
    hcount

variable {Out WitOut : StmtIn → Path (p.withGrinding g Nonce) → Type}
  {W : StmtIn → Transcript p → Type} {WitIn DecodedWit : Type}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}
  {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
  {statement : (obs : SROutcome ambient StmtIn (p.withGrinding g Nonce) Out StmtOut) →
    Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles (p.withGrinding g Nonce) path → StmtOut →
    Out stmt path → Option DecodedWit}

/-- **State-restoration knowledge soundness with grinding, with the extractor.** Let `F` be a
knowledge state function of `V` with uniform challenges and local error `ε c` at each challenge
node `c` (`bounded`). Let the decoder `decode` give, from the output witness of an accepted run of
`V.withGrinding g Nonce` on `tr`, a witness that satisfies `relOut` on the transcript without
grinding (`hrel`). Then at every budget `Q` the extractor
`F.srExtractorOfInserted (fun _ x => x.2) decode` meets the error

`Q * (⨆ c, ε c * δ c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c * δ c`,

where `δ c = Pr[(g c).pass w]` is the pass probability of the check `g c`, when every keyed
prover query counts toward `Q`, including a query whose key is already in the cache. The
extractor decodes the output witness and runs `F` backwards along the transcript without
grinding. It takes no error bound (`KnowledgeStateFunction.srExtractorOfInserted`). -/
theorem Verifier.srKnowledgeSoundnessWith_withGrinding
    (F : KnowledgeStateFunction plainRoles p StmtIn W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world.impl stmt tr {t | relOut stmt tr t w})
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding g Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding g Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    (V.withGrinding g Nonce).srKnowledgeSoundnessWith (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness
      (F.srExtractorOfInserted (fun _ x => x.2) decode) Q
      (Q * (⨆ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true]) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path,
          ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true]) :=
  V.srKnowledgeSoundnessWith_ofInserted F bounded _ _ prEvent_pass_and_le decode hrel hcounts Q

/-- **State-restoration knowledge soundness with grinding.** Let `V` be round-by-round knowledge
sound with uniform challenges and error `ε c` at each challenge node `c`. Let the decoder `decode`
give, from the output witness of an accepted run of `V.withGrinding g Nonce` on `tr`, a witness
that satisfies `relOut` on the transcript without grinding (`hrel`). Then
`V.withGrinding g Nonce` is state-restoration knowledge sound with error

`Q * (⨆ c, ε c * δ c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c * δ c`,

where `δ c = Pr[(g c).pass w]` is the pass probability of the check `g c`, when every keyed prover
query counts toward `Q`, including a query whose key is already in the cache. The extractor is that
of `Verifier.srKnowledgeSoundnessWith_withGrinding`: it decodes the output witness and runs the
extractor of `V` backwards along the transcript without grinding. -/
theorem Verifier.srKnowledgeSoundness_withGrinding [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding g Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding g Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.withGrinding g Nonce).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q
      (Q * (⨆ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true]) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path,
          ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true]) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨_, V.srKnowledgeSoundnessWith_withGrinding F bounded decode hrel hcounts Q⟩

/-- **State-restoration knowledge soundness with grinding, uniform form.** With
`ε c * Pr[(g c).pass w] ≤ e` at every challenge node of `p` and at most `k` challenge nodes on
every path of `p`, the error of `Verifier.srKnowledgeSoundness_withGrinding` is at most
`(Q + k) * e`. Every keyed prover query counts toward `Q`, including a query whose key is already
in the cache. -/
theorem Verifier.srKnowledgeSoundness_withGrinding_uniform [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding g Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding g Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding g Nonce).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q ((Q + k : ℕ) * e) :=
  V.srKnowledgeSoundness_ofInserted_uniform h _ _ prEvent_pass_and_le decode hrel hcounts hε
    hcount

/-- **State-restoration knowledge soundness with grinding, minimum bit count.** With `ε c ≤ e`
and a pass probability `Pr[(g c).pass w]` of at most `(2 ^ bits)⁻¹` at every challenge node of
`p`, and at most `k` challenge nodes on every path of `p`, the error of
`Verifier.srKnowledgeSoundness_withGrinding` is at most `(Q + k) * (e * (2 ^ bits)⁻¹)`. Every keyed
prover query counts toward `Q`, including a query whose key is already in the cache. -/
theorem Verifier.srKnowledgeSoundness_withGrinding_of_le_bits [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding g Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding g Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hpass : ∀ c, Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤
      ((2 : ℝ≥0∞) ^ bits)⁻¹)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding g Nonce).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q
      ((Q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  Verifier.srKnowledgeSoundness_withGrinding_uniform h decode hrel hcounts
    (fun c => mul_le_mul' (hε c) (hpass c)) hcount

end Interactive
