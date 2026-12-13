/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Salt
public import ArkLib.Interactive.Security.StateRestoration.Insert

/-!
# State-restoration security of a salted protocol

This file specializes `Verifier.srSoundness_of_rbrSoundness` and
`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness` (`StateRestoration/OfRoundByRound`) to
the verifier `V.ignoreSalt S` of the salted protocol `p.salt S`
(`ArkLib.Interactive.ProtocolSpec.Salt`). The state-restoration game on `p.salt S` keys each
challenge by the input statement and a challenge node of the salted protocol, and that node records
the salts before it. A changed salt gives a different key, and a cache miss at that key gives a
fresh uniform draw.

The game on `p.salt S` is a tree variant of the salted game of [ChiesaYogev2024, v1.2, §13.2]. The
prover chooses each salt as a message. On the alternating tree of the book's protocol, encoding
each salt as the prover message right before its challenge turns the book's prefix keys into the
keys of this game. The book's game also fixes the salt length and the round schedule, and its
knowledge notion (Definition 13.2.3) asks for one time-bounded extractor for all salt sizes. The
theorems here are stated for the tree game and not for the book's game, and their extractors have
no time bound. `docs/kb/papers/ChiesaYogev2024.md` compares the two games.

The error bounds are those of `p`, written with the errors and paths of `p`:

`Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c`,

and `(Q + k) * e` when every node error is at most `e` and every path of `p` has at most `k`
challenges. Salting therefore costs nothing in these bounds. The bounds assume that every keyed
prover query counts toward the budget `Q`, including a query whose key is already in the cache
(`hcounts`). A prover whose keyed queries were free could try several salts and keep one whose
challenge makes the verifier accept.

## Main statements

* `Verifier.srSoundness_ignoreSalt`, `Verifier.srSoundness_ignoreSalt_uniform`: state-restoration
  soundness of `V.ignoreSalt S`.
* `Verifier.srKnowledgeSoundness_ignoreSalt`, `Verifier.srKnowledgeSoundness_ignoreSalt_uniform`:
  state-restoration knowledge soundness of `V.ignoreSalt S`.
* `Verifier.srKnowledgeSoundnessWith_ignoreSalt`: the same for the extractor
  `F.srExtractorOfInserted (fun _ x => x) decode` built from a knowledge state function `F` of
  `V`, which runs `F` along the transcript without salts.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
  {S : ChallengeNode plainRoles p → Type} {StmtOut : Type}
  {V : Verifier ambient p StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
  {ε : ChallengeNode plainRoles p → ℝ≥0∞} {Q k : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.salt S))]
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.salt S) c)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (p.salt S))) → Prop}
  [DecidablePred counts]

/-- The uniform hypothesis of `Verifier.srSoundness_ofInserted` for salting: the check always
passes, and a challenge lies in an event with the probability of that event. -/
private theorem salt_uniform (c : ChallengeNode plainRoles p)
    (E : challengeSpec plainRoles p c → Prop)
    (hE : Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c) :
    Pr{let x ← $ᵗ (challengeSpec plainRoles p c)}[(fun _ _ => true) c x = true ∧ E x] ≤ ε c :=
  (prEvent_mono _ _ _ fun _ h => h.2).trans hE

/-- **State-restoration soundness of a salted protocol.** Let `V` be round-by-round sound with
uniform challenges and error `ε c` at each challenge node `c`. Then `V.ignoreSalt S` is
state-restoration sound with error

`Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c`

over the nodes and paths of `p`, when every keyed prover query counts toward the budget `Q`,
including a query whose key is already in the cache. -/
theorem Verifier.srSoundness_ignoreSalt [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.ignoreSalt S).srSoundness world counts inputLanguage outputLanguage Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c) :=
  V.srSoundness_ofInserted h _ _ salt_uniform hcounts

/-- **State-restoration soundness of a salted protocol, uniform form.** With `ε c ≤ e` at every
challenge node of `p` and at most `k` challenge nodes on every path of `p`, the verifier
`V.ignoreSalt S` is state-restoration sound with error `(Q + k) * e`. Every keyed prover query
counts toward `Q`, including a query whose key is already in the cache. -/
theorem Verifier.srSoundness_ignoreSalt_uniform [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.ignoreSalt S).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * e) :=
  V.srSoundness_ofInserted_uniform h _ _ salt_uniform hcounts hε hcount

variable {Out WitOut : StmtIn → Path (p.salt S) → Type}
  {W : StmtIn → Transcript p → Type} {WitIn DecodedWit : Type}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}
  {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
  {statement : (obs : SROutcome ambient StmtIn (p.salt S) Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles (p.salt S) path → StmtOut →
    Out stmt path → Option DecodedWit}

/-- **State-restoration knowledge soundness of a salted protocol, with the extractor.** Let `F` be
a knowledge state function of `V` with uniform challenges and local error `ε c` at each challenge
node `c` (`bounded`). Let the decoder `decode` give, from the output witness of an accepted run of
`V.ignoreSalt S` on `tr`, a witness that satisfies `relOut` on the transcript without salts
(`hrel`). Then at every budget `Q` the extractor `F.srExtractorOfInserted (fun _ x => x) decode`
meets the error

`Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c`,

when every keyed prover query counts toward `Q`, including a query whose key is already in the
cache. The extractor decodes the output witness and runs `F` backwards along the transcript
without salts. It takes no error bound (`KnowledgeStateFunction.srExtractorOfInserted`). -/
theorem Verifier.srKnowledgeSoundnessWith_ignoreSalt
    (F : KnowledgeStateFunction plainRoles p StmtIn W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world.impl stmt tr {t | relOut stmt tr t w})
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.salt S)),
      WitOut stmt tr.path → Option (W stmt (Transcript.unsalt tr)))
    (hrel : ∀ stmt tr t w,
      (V.ignoreSalt S).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.unsalt tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    (V.ignoreSalt S).srKnowledgeSoundnessWith (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness
      (F.srExtractorOfInserted (fun _ x => x) decode) Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c) :=
  V.srKnowledgeSoundnessWith_ofInserted F bounded _ _ salt_uniform decode hrel hcounts Q

/-- **State-restoration knowledge soundness of a salted protocol.** Let `V` be round-by-round
knowledge sound with uniform challenges and error `ε c` at each challenge node `c`. Let the
decoder `decode` give, from the output witness of an accepted run of `V.ignoreSalt S` on `tr`, a
witness that satisfies `relOut` on the transcript without salts (`hrel`). Then `V.ignoreSalt S` is
state-restoration knowledge sound with error

`Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c`,

when every keyed prover query counts toward `Q`, including a query whose key is already in the
cache. The extractor is that of `Verifier.srKnowledgeSoundnessWith_ignoreSalt`: it decodes the
output witness and runs the extractor of `V` backwards along the transcript without salts. -/
theorem Verifier.srKnowledgeSoundness_ignoreSalt [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.salt S)),
      WitOut stmt tr.path → Option (W stmt (Transcript.unsalt tr)))
    (hrel : ∀ stmt tr t w,
      (V.ignoreSalt S).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.unsalt tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.ignoreSalt S).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨_, V.srKnowledgeSoundnessWith_ignoreSalt F bounded decode hrel hcounts Q⟩

/-- **State-restoration knowledge soundness of a salted protocol, uniform form.** With `ε c ≤ e`
at every challenge node of `p` and at most `k` challenge nodes on every path of `p`, the error of
`Verifier.srKnowledgeSoundness_ignoreSalt` is at most `(Q + k) * e`. Every keyed prover query counts
toward `Q`, including a query whose key is already in the cache. -/
theorem Verifier.srKnowledgeSoundness_ignoreSalt_uniform [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.salt S)),
      WitOut stmt tr.path → Option (W stmt (Transcript.unsalt tr)))
    (hrel : ∀ stmt tr t w,
      (V.ignoreSalt S).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.unsalt tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.ignoreSalt S).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness readWitness Q ((Q + k : ℕ) * e) :=
  V.srKnowledgeSoundness_ofInserted_uniform h _ _ salt_uniform decode hrel hcounts hε hcount

end Interactive
