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
the verifier `V.withGrinding b Nonce` of the protocol with grinding `p.withGrinding b Nonce`
(`ArkLib.Interactive.ProtocolSpec.Grind`). The state-restoration game on `p.withGrinding b Nonce`
keys each challenge by the input statement and a challenge node of the protocol with grinding.
That node records the prover messages before it, including the nonces, and not the earlier
challenges. A new nonce gives a new key, and a cache miss at that key gives a fresh uniform
answer. A repeated key returns the cached answer and still counts toward the budget `Q`.

The error bounds are written with the errors and paths of `p`. With error `ε c` at each challenge
node `c` of `p`, the error at budget `Q` is

`Q * (⨆ c, ε c * (2 ^ b c)⁻¹) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path,
  ε c * (2 ^ b c)⁻¹`.

It is at most `(Q + k) * e` when every scaled node error `ε c * (2 ^ b c)⁻¹` is at most `e` and
every path of `p` has at most `k` challenges. With `ε c ≤ e` and at least `bits` bits at every
node, the error is at most `(Q + k) * (e * (2 ^ bits)⁻¹)`.

## Main statements

* `grindError_le`: the scaled node error with at least `bits` bits is at most
  `e * (2 ^ bits)⁻¹`.
* `Verifier.srSoundness_withGrinding`, `Verifier.srSoundness_withGrinding_uniform`,
  `Verifier.srSoundness_withGrinding_of_le_bits`: state-restoration soundness of
  `V.withGrinding b Nonce`.
* `Verifier.srKnowledgeSoundness_withGrinding`,
  `Verifier.srKnowledgeSoundness_withGrinding_uniform`,
  `Verifier.srKnowledgeSoundness_withGrinding_of_le_bits`: state-restoration knowledge soundness
  of `V.withGrinding b Nonce`.
* `Verifier.srKnowledgeSoundnessWith_withGrinding`: the same for the extractor built from a
  knowledge state function `F` of `V`, which runs `F` along the transcript without grinding.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

/-- **The scaled node error with a minimum bit count.** If `ε c ≤ e` and the node has at least
`bits` bits, then `ε c * (2 ^ b c)⁻¹ ≤ e * (2 ^ bits)⁻¹`. -/
theorem grindError_le {α : Type} {ε : α → ℝ≥0∞} {b : α → ℕ} {e : ℝ≥0∞} {bits : ℕ}
    (hε : ∀ c, ε c ≤ e) (hb : ∀ c, bits ≤ b c) (c : α) :
    ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ ≤ e * ((2 : ℝ≥0∞) ^ bits)⁻¹ :=
  mul_le_mul' (hε c) (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (hb c)))

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
  {b : ChallengeNode plainRoles p → ℕ} {Nonce : ChallengeNode plainRoles p → Type}
  {StmtOut : Type} {V : Verifier ambient p StmtIn StmtOut}
  {world : StatefulOracle unifSpec ambient}
  {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
  {ε : ChallengeNode plainRoles p → ℝ≥0∞} {Q k bits : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.withGrinding b Nonce))]
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.withGrinding b Nonce) c)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (p.withGrinding b Nonce))) → Prop}
  [DecidablePred counts]

/-- The uniform hypothesis of `Verifier.srSoundness_ofInserted` for grinding, with the Boolean
check of `V.withGrinding b Nonce`. -/
private theorem grind_uniform (c : ChallengeNode plainRoles p)
    (E : challengeSpec plainRoles p c → Prop)
    (hE : Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c) :
    Pr{let x ← $ᵗ (PowWord (b c) × challengeSpec plainRoles p c)}[
      decide (x.1 = 0) = true ∧ E x.2] ≤ ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ := by
  simpa only [decide_eq_true_eq] using prEvent_powWord_eq_zero_and_le c E hE

/-- **State-restoration soundness with grinding.** Let `V` be round-by-round sound with uniform
challenges and error `ε c` at each challenge node `c`. Then `V.withGrinding b Nonce` is
state-restoration sound with error

`Q * (⨆ c, ε c * (2 ^ b c)⁻¹) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path,
  ε c * (2 ^ b c)⁻¹`

over the nodes and paths of `p`, when every keyed challenge query counts toward the budget `Q`. -/
theorem Verifier.srSoundness_withGrinding [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.withGrinding b Nonce).srSoundness world counts inputLanguage outputLanguage Q
      (Q * (⨆ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹) :=
  V.srSoundness_ofInserted h _ _ grind_uniform hcounts

/-- **State-restoration soundness with grinding, uniform form.** With `ε c * (2 ^ b c)⁻¹ ≤ e` at
every challenge node of `p` and at most `k` challenge nodes on every path of `p`, the verifier
`V.withGrinding b Nonce` is state-restoration sound with error `(Q + k) * e`. -/
theorem Verifier.srSoundness_withGrinding_uniform [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding b Nonce).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * e) :=
  V.srSoundness_ofInserted_uniform h _ _ grind_uniform hcounts hε hcount

/-- **State-restoration soundness with grinding, minimum bit count.** With `ε c ≤ e` and at least
`bits` bits at every challenge node of `p`, and at most `k` challenge nodes on every path of `p`,
the verifier `V.withGrinding b Nonce` is state-restoration sound with error
`(Q + k) * (e * (2 ^ bits)⁻¹)`. -/
theorem Verifier.srSoundness_withGrinding_of_le_bits [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e) (hb : ∀ c, bits ≤ b c)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding b Nonce).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  Verifier.srSoundness_withGrinding_uniform h hcounts (grindError_le hε hb) hcount

variable {Out WitOut : StmtIn → Path (p.withGrinding b Nonce) → Type}
  {W : StmtIn → Transcript p → Type} {WitIn DecodedWit : Type}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}
  {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
  {statement : (obs : SROutcome ambient StmtIn (p.withGrinding b Nonce) Out StmtOut) →
    Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles (p.withGrinding b Nonce) path → StmtOut →
    Out stmt path → Option DecodedWit}

/-- **State-restoration knowledge soundness with grinding, with the extractor.** Let `F` be a
knowledge state function of `V` with uniform challenges and local error `ε c` at each challenge
node `c` (`bounded`). Let the decoder `decode` give, from the output witness of an accepted run of
`V.withGrinding b Nonce` on `tr`, a witness that satisfies `relOut` on the transcript without
grinding (`hrel`). Then at every budget `Q` the extractor
`(F.ofInserted bounded (fun _ x => x.2) (fun _ x => decide (x.1 = 0)) _).srExtractor decode`
meets the error

`Q * (⨆ c, ε c * (2 ^ b c)⁻¹) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path,
  ε c * (2 ^ b c)⁻¹`,

when every keyed prover query counts toward `Q`. The extractor decodes the output witness and
runs `F` backwards along the transcript without grinding
(`KnowledgeStateFunction.extractAlong_ofInserted`). -/
theorem Verifier.srKnowledgeSoundnessWith_withGrinding [Nonempty world.State]
    (F : KnowledgeStateFunction plainRoles p StmtIn W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world.impl stmt tr {t | relOut stmt tr t w})
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding b Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding b Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    (V.withGrinding b Nonce).srKnowledgeSoundnessWith (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness
      ((F.ofInserted bounded (fun _ x => x.2) (fun _ x => decide (x.1 = 0))
        ProtocolSpec.InsertBound.withGrinding_decide).srExtractor decode) Q
      (Q * (⨆ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹) :=
  V.srKnowledgeSoundnessWith_ofInserted F bounded _ _ grind_uniform decode hrel hcounts Q

/-- **State-restoration knowledge soundness with grinding.** Let `V` be round-by-round knowledge
sound with uniform challenges and error `ε c` at each challenge node `c`. Let the decoder `decode`
give, from the output witness of an accepted run of `V.withGrinding b Nonce` on `tr`, a witness
that satisfies `relOut` on the transcript without grinding (`hrel`). Then
`V.withGrinding b Nonce` is state-restoration knowledge sound with error

`Q * (⨆ c, ε c * (2 ^ b c)⁻¹) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path,
  ε c * (2 ^ b c)⁻¹`.

The extractor is that of `Verifier.srKnowledgeSoundnessWith_withGrinding`: it decodes the output
witness and runs the extractor of `V` backwards along the transcript without grinding. -/
theorem Verifier.srKnowledgeSoundness_withGrinding [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding b Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding b Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.withGrinding b Nonce).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q
      (Q * (⨆ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨_, V.srKnowledgeSoundnessWith_withGrinding F bounded decode hrel hcounts Q⟩

/-- **State-restoration knowledge soundness with grinding, uniform form.** With
`ε c * (2 ^ b c)⁻¹ ≤ e` at every challenge node of `p` and at most `k` challenge nodes on every
path of `p`, the error of `Verifier.srKnowledgeSoundness_withGrinding` is at most `(Q + k) * e`. -/
theorem Verifier.srKnowledgeSoundness_withGrinding_uniform [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding b Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding b Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding b Nonce).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q ((Q + k : ℕ) * e) :=
  V.srKnowledgeSoundness_ofInserted_uniform h _ _ grind_uniform decode hrel hcounts hε hcount

/-- **State-restoration knowledge soundness with grinding, minimum bit count.** With `ε c ≤ e`
and at least `bits` bits at every challenge node of `p`, and at most `k` challenge nodes on every
path of `p`, the error of `Verifier.srKnowledgeSoundness_withGrinding` is at most
`(Q + k) * (e * (2 ^ bits)⁻¹)`. -/
theorem Verifier.srKnowledgeSoundness_withGrinding_of_le_bits [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding b Nonce)),
      WitOut stmt tr.path → Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding b Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e) (hb : ∀ c, bits ≤ b c)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.withGrinding b Nonce).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q
      ((Q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  Verifier.srKnowledgeSoundness_withGrinding_uniform h decode hrel hcounts
    (grindError_le hε hb) hcount

end Interactive
