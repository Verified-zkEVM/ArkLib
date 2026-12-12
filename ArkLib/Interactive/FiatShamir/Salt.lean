/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
public import ArkLib.Interactive.Security.StateRestoration.Salt

/-!
# Fiat–Shamir for a salted protocol

The Fiat–Shamir transform of the verifier `V.ignoreSalt S` of a salted protocol `p.salt S`
(`ArkLib.Interactive.ProtocolSpec.Salt`) hashes each salt together with the statement and the
messages before it. Its random oracle is keyed by the input statement and a challenge node of the
salted protocol (`keyedChallengeSpec`), and two keys with the same unsalted node and different
salts are different keys (`keyedChallenge_ne_of_salt_ne`). A prover that changes a salt therefore
gets a fresh challenge.

The soundness and knowledge soundness bounds of `V.ignoreSalt S` are those of `V`: with node error
at most `e` and at most `k` challenges on every path of `p`, the error at budget `Q` is
`(Q + k) * e`.

## Main statements

* `keyedChallenge_ne_of_salt_ne`: two random-oracle keys with the same unsalted node and different
  salts are different.
* `Verifier.fiatShamir_soundness_ignoreSalt`: Fiat–Shamir soundness of `V.ignoreSalt S` from
  round-by-round soundness of `V`.
* `Verifier.fiatShamir_knowledgeSoundness_ignoreSalt`: Fiat–Shamir knowledge soundness of
  `V.ignoreSalt S` from round-by-round knowledge soundness of `V`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
  {S : ChallengeNode plainRoles p → Type} {StmtOut : Type}

/-- **Different salts give different keys.** Two keys of the Fiat–Shamir random oracle of
`p.salt S` whose challenge nodes have the same unsalted node and different salts are different
keys, whatever their input statements. -/
theorem keyedChallenge_ne_of_salt_ne {stmt₁ stmt₂ : StmtIn}
    {c₁ c₂ : ChallengeNode plainRoles (p.salt S)} (h : c₁.unsalt = c₂.unsalt)
    (hs : cast (congrArg S h) c₁.salt ≠ c₂.salt) : (stmt₁, c₁) ≠ (stmt₂, c₂) :=
  fun hk => ChallengeNode.ne_of_salt_ne h hs (congrArg Prod.snd hk)

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.salt S))]
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.salt S) c)]
  (world : StatefulOracle unifSpec ambient) (V : Verifier ambient p StmtIn StmtOut)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (p.salt S))) → Prop)
  [DecidablePred counts]

/-- **Fiat–Shamir soundness of a salted protocol.** Let `V` be round-by-round sound with uniform
challenges and error `ε c ≤ e` at each challenge node `c`, and let every path of `p` have at most
`k` challenge nodes. Then the Fiat–Shamir transform of `V.ignoreSalt S` is sound with error
`(Q + k) * e` at budget `Q`, when every keyed challenge query counts. -/
theorem Verifier.fiatShamir_soundness_ignoreSalt [Nonempty world.State] (Q : ℕ)
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.soundness (V.ignoreSalt S).fiatShamir (world.prod (.cached _)) counts
      inputLanguage outputLanguage Q ((Q + k : ℕ) * e) :=
  (V.ignoreSalt S).fiatShamir_soundness_of_rbrSoundness counts Q world
    (V.rbrSoundness_ignoreSalt h) hcounts (fun c => hε c.unsalt)
    fun path => (card_challengeNodesOn_insertMessages path).trans_le (hcount _)

variable {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path (p.salt S))) → Type}
  {WitIn DecodedWit : Type} {outputRelation : Set (StmtOut × DecodedWit)}

/-- **Fiat–Shamir knowledge soundness of a salted protocol.** Let `V` be round-by-round knowledge
sound with uniform challenges and error `ε c ≤ e` at each challenge node `c`, and let every path
of `p` have at most `k` challenge nodes. Let the decoder `decode` give, from a valid compiled output
witness of an accepted run of `V.ignoreSalt S` on `tr`, a witness that satisfies `relOut` on the
transcript without salts (`hrel`). Then the Fiat–Shamir transform of `V.ignoreSalt S` has one
extractor with error `(Q + k) * e` at every budget `Q`. The extractor decodes the output witness
and runs the extractor of `V` backwards along the transcript without salts. -/
theorem Verifier.fiatShamir_knowledgeSoundness_ignoreSalt [Nonempty world.State]
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path (p.salt S)))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.salt S)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.unsalt tr)))
    (hrel : ∀ stmt tr t w,
      (V.ignoreSalt S).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.unsalt tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness (V.ignoreSalt S).fiatShamir (world.prod (.cached _)) counts
      inputRelation outputRelation D (fun q => (q + k : ℕ) * e) :=
  Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness (world := world)
    (V := V.ignoreSalt S) (counts := counts) D (V.rbrKnowledgeSoundnessOfNodes_ignoreSalt h)
    decode hrel hcounts (fun c => hε c.unsalt)
    fun path => (card_challengeNodesOn_insertMessages path).trans_le (hcount _)

end Interactive
