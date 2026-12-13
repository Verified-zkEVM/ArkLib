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
salts are different keys (`keyedChallenge_ne_of_salt_ne`). A changed salt gives a different key,
and a cache miss at that key gives a fresh uniform draw.

The theorems here go through the state-restoration game on `p.salt S`, which is a tree variant of
the salted game of [ChiesaYogev2024, v1.2, §13.2] in which the prover chooses each salt as a
message. The book's game also fixes the salt length and the round schedule and asks for one
time-bounded extractor. The theorems here are not stated for that game, and their extractors have
no time bound (`ArkLib.Interactive.Security.StateRestoration.Salt`).

The soundness and knowledge soundness bounds of `V.ignoreSalt S` are those of `V`: with node error
at most `e` and at most `k` challenges on every path of `p`, the error at budget `Q` is
`(Q + k) * e`. Every keyed prover query counts toward `Q`, including a query whose key is already
in the cache (`hcounts`). A prover whose keyed queries were free could try several salts and keep
one whose challenge makes the verifier accept.

## Main statements

* `keyedChallenge_ne_of_salt_ne`: two random-oracle keys with the same unsalted node and different
  salts are different.
* `Verifier.fiatShamir_soundness_ignoreSalt`: Fiat–Shamir soundness of `V.ignoreSalt S` from
  round-by-round soundness of `V`.
* `Verifier.fiatShamir_knowledgeSoundness_ignoreSalt`: Fiat–Shamir knowledge soundness of
  `V.ignoreSalt S` from round-by-round knowledge soundness of `V`.
* `Verifier.fiatShamir_knowledgeSoundnessWith_ignoreSalt`: the same for the extractor built from a
  knowledge state function `F` of `V`, which runs `F` along the transcript without salts
  (`KnowledgeStateFunction.srExtractorOfInserted`).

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
`(Q + k) * e` at budget `Q`, when every keyed prover query counts toward `Q`, including a query
whose key is already in the cache. -/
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

/-- **Fiat–Shamir knowledge soundness of a salted protocol, with the extractor.** Let `F` be a
knowledge state function of `V` with uniform challenges and local error `ε c ≤ e` at each
challenge node `c` (`bounded`), and let every path of `p` have at most `k` challenge nodes. Let the
decoder `decode` give, from a valid compiled output witness of an accepted run of `V.ignoreSalt S`
on `tr`, a witness that satisfies `relOut` on the transcript without salts (`hrel`). Then at every
budget `Q` the Fiat–Shamir transform of `V.ignoreSalt S` meets the error `(Q + k) * e` with the
extractor `KnowledgeStateFunction.srExtractorOfInserted`, which decodes the output witness and runs
`F` backwards along the transcript without salts. The extractor takes no error bound and runs for
concrete clients. Every keyed prover query counts toward `Q`, including a query whose key is
already in the cache. -/
theorem Verifier.fiatShamir_knowledgeSoundnessWith_ignoreSalt
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path (p.salt S)))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (F : KnowledgeStateFunction plainRoles p StmtIn W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world.impl stmt tr {t | relOut stmt tr t w})
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.salt S)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.unsalt tr)))
    (hrel : ∀ stmt tr t w,
      (V.ignoreSalt S).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.unsalt tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith (V.ignoreSalt S).fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation Q D
      (F.srExtractorOfInserted (fun _ x => x)
        (WitOut := fun _ path => WitOut ⟨path, ()⟩) decode).toNARG ((Q + k : ℕ) * e) := by
  apply ((V.ignoreSalt S).fiatShamir_knowledgeSoundness_iff_sr world counts Q inputRelation D
    _ _).mpr
  rw [SRExtractor.toSR_toNARG, ← F.srExtractor_ofInserted (S := S)
    (Ch := challengeSpec plainRoles p) bounded (fun _ x => x) (fun _ _ => true)
    ProtocolSpec.InsertBound.salt]
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness (V := V.ignoreSalt S)
    (world := world) (inputRelation := inputRelation) (outputRelation := outputRelation)
    (statement := FiatShamir.srClaim D) (witness := FiatShamir.srWitness D)
    (readWitness := FiatShamir.srReadOut D) (WitOut := fun _ path => WitOut ⟨path, ()⟩)
    _ (F.locallyBoundedOfNodes_ofInserted bounded _ _ ProtocolSpec.InsertBound.salt) decode hrel
    hcounts Q
  exact (V.ignoreSalt S).srKnowledgeSoundnessWith_mono world counts hs le_rfl
    (srError_le_uniform (fun c => hε c.unsalt)
      fun path => (card_challengeNodesOn_insertMessages path).trans_le (hcount _))

/-- **Fiat–Shamir knowledge soundness of a salted protocol.** Let `V` be round-by-round knowledge
sound with uniform challenges and error `ε c ≤ e` at each challenge node `c`, and let every path
of `p` have at most `k` challenge nodes. Let the decoder `decode` give, from a valid compiled output
witness of an accepted run of `V.ignoreSalt S` on `tr`, a witness that satisfies `relOut` on the
transcript without salts (`hrel`). Then the Fiat–Shamir transform of `V.ignoreSalt S` has one
extractor with error `(Q + k) * e` at every budget `Q`, when every keyed prover query counts toward
`Q`, including a query whose key is already in the cache. The extractor is that of
`Verifier.fiatShamir_knowledgeSoundnessWith_ignoreSalt`: it decodes the output witness and runs
the extractor of `V` backwards along the transcript without salts. -/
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
      inputRelation outputRelation D (fun q => (q + k : ℕ) * e) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨_, V.fiatShamir_knowledgeSoundnessWith_ignoreSalt world counts D F bounded decode hrel
    hcounts hε hcount⟩

end Interactive
