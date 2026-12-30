/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Insert
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound

/-!
# State-restoration security after inserting prover messages

This file applies `Verifier.srSoundness_of_rbrSoundness` and
`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness` (`StateRestoration/OfRoundByRound`) to
the verifier `V.ofInserted π check` of `p.insertMessages S Ch`
(`ArkLib.Interactive.ProtocolSpec.Insert`). The round-by-round transfer
(`ArkLib.Interactive.Security.RoundByRound.Insert`) gives the new verifier the error `ε' c.original`
at each challenge node `c` of the new protocol. The error bound of the state-restoration theorems
then reads in the nodes and paths of the new protocol. This file bounds it by the same expression
over the nodes and paths of `p`:

$$Q \cdot \sup_c \varepsilon'(c) + \sup_{\text{path}} \sum_{c \in \text{path}} \varepsilon'(c).$$

A challenge node of the new protocol comes from one node of `p`, and the challenge nodes along a
path of the new protocol come one-to-one from those along the original path
(`sum_challengeNodesOn_insertMessages`).

Every security theorem here assumes that every keyed prover query counts toward the budget `Q`,
including a query whose key is already in the cache (`hcounts`). Without that charge, a prover
could query several keys of the new protocol for free, for example several salts or nonces, and
keep the one that makes the verifier accept.

## Main definitions

* `KnowledgeStateFunction.extractOfInserted`, `KnowledgeStateFunction.srExtractorOfInserted`:
  both run the knowledge state function `F` of `p` backwards along the original transcript
  from the decoded output witness. They take no error bound and run for concrete clients.

The knowledge theorems use the same sets of statement–witness pairs as the original verifier.

## Main statements

* `sum_challengeNodesOn_insertMessages`: a sum over the challenge nodes along a path of the new
  protocol, of a function of the original node, is the sum over the challenge nodes along the
  original path.
* `card_challengeNodesOn_insertMessages`: a path of the new protocol has as many challenge nodes as
  its original path.
* `srBound_insertMessages_le`: the state-restoration bound of the new protocol is at most the same
  bound over `p`.
* `Verifier.srSoundness_ofInserted`, `Verifier.srSoundness_ofInserted_uniform`: state-restoration
  soundness of `V.ofInserted π check`, with the bound over `p` and its form `(Q + k) * e`.
* `Verifier.srKnowledgeSoundness_ofInserted`, `Verifier.srKnowledgeSoundness_ofInserted_uniform`:
  the same for state-restoration knowledge soundness.
* `Verifier.srKnowledgeSoundnessWithExtractor_ofInserted`: state-restoration knowledge soundness of
  `V.ofInserted π check` for the extractor `F.srExtractorOfInserted π` built from a knowledge
  state function `F` of `V`. The extractor runs `F` backwards along the original transcript.
* `KnowledgeStateFunction.srExtractor_ofInserted`: that extractor is the state-restoration
  extractor of `F.ofInserted`.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

/-! ### Challenge nodes along a path -/

/-- **Challenge nodes along a path of the new protocol.** For a function `f` on the challenge
nodes of `p`, the sum of `f c.original` over the challenge nodes `c` along a path of
`p.insertMessages S Ch` is the sum of `f` over the challenge nodes along the original path. -/
theorem sum_challengeNodesOn_insertMessages {β : Type*} [AddCommMonoid β] :
    {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (path : Path (p.insertMessages S Ch)) → (f : ChallengeNode plainRoles p → β) →
      ∑ c ∈ challengeNodesOn plainRoles (p.insertMessages S Ch) path, f c.original =
        ∑ c ∈ challengeNodesOn plainRoles p (Path.original path), f c
  | .pure _, _, _, _, _ => rfl
  | .liftBind (.message X) next, S, Ch, ⟨x, path⟩, f =>
    (sum_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message X)
      (next := fun x => ProtocolSpec.insertMessages (next x) (ChallengeNode.restrictChild S x)
        (ChallengeNode.restrictChild Ch x)) rfl _ x path).trans
      ((sum_challengeNodesOn_insertMessages (p := next x) (S := ChallengeNode.restrictChild S x)
        (Ch := ChallengeNode.restrictChild Ch x) path (ChallengeNode.restrictChildFun f x)).trans
      (sum_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message X) (next := next)
        rfl f x (Path.original path)).symm)
  | .liftBind (.challenge C) next, S, Ch, ⟨s, ⟨u, path⟩⟩, f =>
    (sum_challengeNodesOn_sender (roles := plainRoles)
      (a := PlainPos.message (S (ChallengeNode.plainRoot C next)))
      (next := fun _ => ProtocolSpec.challenge (Ch (ChallengeNode.plainRoot C next))
        (ProtocolSpec.insertMessages (next ()) (ChallengeNode.restrictChild S ())
          (ChallengeNode.restrictChild Ch ()))) rfl _ s ⟨u, path⟩).trans
      ((sum_challengeNodesOn_receiver (roles := plainRoles)
        (a := PlainPos.challenge (Ch (ChallengeNode.plainRoot C next)))
        (next := fun _ => ProtocolSpec.insertMessages (next ()) (ChallengeNode.restrictChild S ())
          (ChallengeNode.restrictChild Ch ())) rfl _ u path).trans
      ((congrArg (f (ChallengeNode.plainRoot C next) + ·)
        (sum_challengeNodesOn_insertMessages (p := next ()) (S := ChallengeNode.restrictChild S ())
          (Ch := ChallengeNode.restrictChild Ch ()) path
          (ChallengeNode.restrictChildFun f ()))).trans
      (sum_challengeNodesOn_receiver (roles := plainRoles) (a := PlainPos.challenge C)
        (next := next) rfl f () (Path.original path)).symm))

/-- A path of `p.insertMessages S Ch` has as many challenge nodes as its original path. -/
theorem card_challengeNodesOn_insertMessages {p : ProtocolSpec}
    {S Ch : ChallengeNode plainRoles p → Type} (path : Path (p.insertMessages S Ch)) :
    (challengeNodesOn plainRoles (p.insertMessages S Ch) path).card =
      (challengeNodesOn plainRoles p (Path.original path)).card := by
  simpa only [Finset.card_eq_sum_ones] using
    sum_challengeNodesOn_insertMessages (β := ℕ) path fun _ => 1

/-- **The state-restoration bound after inserting prover messages.** With the error `ε c.original`
at each challenge node `c` of `p.insertMessages S Ch`, the bound of
`Verifier.srSoundness_of_rbrSoundness` for the new protocol is at most the same bound for `p` with
the errors `ε`. -/
theorem srBound_insertMessages_le {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type}
    (Q : ℕ) (ε : ChallengeNode plainRoles p → ℝ≥0∞) :
    Q * (⨆ c : ChallengeNode plainRoles (p.insertMessages S Ch), ε c.original) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles (p.insertMessages S Ch) path, ε c.original ≤
      Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c :=
  srError_comap_le Q ε _ Path.original fun path => (sum_challengeNodesOn_insertMessages path ε).le

/-! ### The extractor -/

namespace KnowledgeStateFunction

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
  {S Ch : ChallengeNode plainRoles p → Type} {WitIn DecodedWit : Type}
  {relIn : StmtIn → WitIn → Prop} {validOutput : StmtIn → Transcript p → DecodedWit → Prop}

/-- The extractor runs `F` backwards along `Transcript.original π tr` from the output witness
`out`. It returns `none` if extraction fails. It uses no draw and no error bound, so a client
whose errors have no executable code, such as `1 / 2 : ℝ≥0∞`, can still compile and run it. -/
def extractOfInserted
    (F : KnowledgeStateFunction plainRoles p StmtIn (fun _ _ => DecodedWit) (fun _ => WitIn)
      relIn validOutput)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (stmt : StmtIn) (tr : Transcript (p.insertMessages S Ch)) (out : DecodedWit) :
    Option WitIn :=
  F.extractAlong stmt (Transcript.original π tr) out

/-- The state-restoration extractor applies `F.extractOfInserted π` to the completed view.
It ignores both query logs and uses no queries, draw, error or proof of a bound.
The equality `srExtractor_ofInserted` identifies it with the extractor of `F.ofInserted`. -/
def srExtractorOfInserted
    (F : KnowledgeStateFunction plainRoles p StmtIn (fun _ _ => DecodedWit) (fun _ => WitIn)
      relIn validOutput)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) :
    SRExtractor ambient StmtIn (p.insertMessages S Ch) WitIn DecodedWit where
  extract stmt _ view out _ _ :=
    OptionT.mk (pure (F.extractOfInserted π stmt view.val out))

/-- The state-restoration extractor of `F.insertMessages hF π gate H` is
`F.srExtractorOfInserted π`. -/
theorem srExtractor_insertMessages
    {draw : QueryImpl (challengeSpec plainRoles p) ProbComp}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp}
    {ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞}
    (F : KnowledgeStateFunction plainRoles p StmtIn (fun _ _ => DecodedWit) (fun _ => WitIn)
      relIn validOutput)
    (hF : F.LocallyBounded draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (gate : ∀ c, Ch c → Prop) (H : ProtocolSpec.InsertBound π gate draw ε draw' ε') :
    (F.insertMessages hF π gate H).srExtractor (ambient := ambient) =
      F.srExtractorOfInserted π := by
  simp only [srExtractor, srExtractorOfInserted, extractOfInserted, extractAlong_insertMessages]

/-- **The extractor of the verifier after inserting prover messages.** The state-restoration
extractor of `F.ofInserted hF π check H` is `F.srExtractorOfInserted π`. -/
theorem srExtractor_ofInserted {σ StmtOut : Type} {V : Verifier ambient p StmtIn StmtOut}
    {impl : QueryImpl ambient (StateT σ ProbComp)}
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
    {draw : QueryImpl (challengeSpec plainRoles p) ProbComp}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp}
    {ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞}
    (F : KnowledgeStateFunction plainRoles p StmtIn (fun _ _ => DecodedWit) (fun _ => WitIn)
      (fun stmt w => (stmt, w) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance impl stmt tr {t | (t, w) ∈ outputRelation})
    (hF : F.LocallyBounded draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (check : ∀ c, Ch c → Bool)
    (H : ProtocolSpec.InsertBound π (fun c x => check c x = true) draw ε draw' ε') :
    (F.ofInserted hF π check H).srExtractor (ambient := ambient) =
      F.srExtractorOfInserted π := by
  simp only [srExtractor, srExtractorOfInserted, extractOfInserted, extractAlong_ofInserted]

end KnowledgeStateFunction

/-! ### Verifiers -/

section Verifier

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
  {S Ch : ChallengeNode plainRoles p → Type} {StmtOut : Type}
  {V : Verifier ambient p StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
  {ε ε' : ChallengeNode plainRoles p → ℝ≥0∞} {Q k : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.insertMessages S Ch))]
  [∀ c, SampleableType (challengeSpec plainRoles p c)] [∀ c, SampleableType (Ch c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.insertMessages S Ch) c)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (p.insertMessages S Ch))) → Prop}
  [DecidablePred counts]

/-- **State-restoration soundness after inserting prover messages.** Let `V` be round-by-round
sound with uniform challenges and error `ε c` at each challenge node `c`. Let a uniform `x : Ch c`
pass its check with `π c x` in an event `E` with probability at most `ε' c` whenever `E` has
probability at most `ε c`. Then `V.ofInserted π check` is state-restoration sound with error

`Q * (⨆ c, ε' c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε' c`

over the nodes and paths of `p`, when every keyed prover query counts toward the budget `Q`,
including a query whose key is already in the cache. -/
theorem Verifier.srSoundness_ofInserted [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (hπ : ∀ c (E : challengeSpec plainRoles p c → Prop),
      Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c →
        Pr{let x ← $ᵗ (Ch c)}[check c x = true ∧ E (π c x)] ≤ ε' c)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.ofInserted π check).srSoundness world counts inputLanguage outputLanguage Q
      (Q * (⨆ c, ε' c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε' c) :=
  (V.ofInserted π check).srSoundness_mono world counts
    (Verifier.srSoundness_of_rbrSoundness
      (V.rbrSoundnessUsing_ofInserted h π check (ProtocolSpec.InsertBound.of_uniform hπ)) hcounts)
    le_rfl (srBound_insertMessages_le Q ε')

/-- **State-restoration soundness after inserting prover messages, uniform form.** With
`ε' c ≤ e` at every challenge node of `p` and at most `k` challenge nodes on every path of `p`,
the error of `Verifier.srSoundness_ofInserted` is at most `(Q + k) * e`. Every keyed prover query
counts toward `Q`, including a query whose key is already in the cache. -/
theorem Verifier.srSoundness_ofInserted_uniform [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (hπ : ∀ c (E : challengeSpec plainRoles p c → Prop),
      Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c →
        Pr{let x ← $ᵗ (Ch c)}[check c x = true ∧ E (π c x)] ≤ ε' c)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε' c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.ofInserted π check).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * e) :=
  (V.ofInserted π check).srSoundness_mono world counts
    (V.srSoundness_ofInserted h π check hπ hcounts) le_rfl
    (srError_le_uniform (Q := Q) hε hcount)

variable {Out : StmtIn → Path (p.insertMessages S Ch) → Type}
  {WitIn DecodedWit : Type}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {statement : (obs : SROutcome ambient StmtIn (p.insertMessages S Ch) Out StmtOut) →
    Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles (p.insertMessages S Ch) path → StmtOut →
    Out stmt path → Option DecodedWit}

/-- **State-restoration knowledge soundness after inserting prover messages, with the extractor.**
Let `F` be a knowledge state function of `V` with uniform challenges and local error `ε c` at each
challenge node `c` (`bounded`), and let `π` and `check` satisfy the hypothesis `hπ` of
`Verifier.srSoundness_ofInserted`.
Then at every budget `Q` the extractor `F.srExtractorOfInserted π`
meets the error

`Q * (⨆ c, ε' c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε' c`

over the nodes and paths of `p`, when every keyed prover query counts toward `Q`, including a
query whose key is already in the cache. The extractor runs `F`
backwards along the original transcript. It takes no error bound, and it equals the extractor of
`F.ofInserted` (`KnowledgeStateFunction.srExtractor_ofInserted`). -/
theorem Verifier.srKnowledgeSoundnessWithExtractor_ofInserted
    (F : KnowledgeStateFunction plainRoles p StmtIn (fun _ _ => DecodedWit) (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world.impl stmt tr {t | (t, w) ∈ outputRelation})
    (bounded : F.LocallyBounded (challengeQueryImpl plainRoles p) ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (hπ : ∀ c (E : challengeSpec plainRoles p c → Prop),
      Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c →
        Pr{let x ← $ᵗ (Ch c)}[check c x = true ∧ E (π c x)] ≤ ε' c)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    (V.ofInserted π check).srKnowledgeSoundnessWithExtractor (Out := Out) world counts inputRelation
      outputRelation statement witness (F.srExtractorOfInserted π) Q
      (Q * (⨆ c, ε' c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε' c) := by
  rw [← F.srExtractor_ofInserted bounded π check (ProtocolSpec.InsertBound.of_uniform hπ)]
  exact (V.ofInserted π check).srKnowledgeSoundnessWithExtractor_mono world counts
    (Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness _
      (F.locallyBounded_ofInserted bounded π check _) hcounts Q)
    le_rfl (srBound_insertMessages_le Q ε')

/-- **State-restoration knowledge soundness after inserting prover messages.** Let `V` be
round-by-round knowledge sound with uniform challenges and error `ε c` at each challenge node `c`,
and let `π` and `check` satisfy the hypothesis `hπ` of `Verifier.srSoundness_ofInserted`.
Then `V.ofInserted π check` is state-restoration knowledge sound with error

`Q * (⨆ c, ε' c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε' c`

over the nodes and paths of `p`, when every keyed prover query counts toward `Q`, including a
query whose key is already in the cache. The extractor runs backwards along the
original transcript. -/
theorem Verifier.srKnowledgeSoundness_ofInserted [Nonempty world.State]
    (h : V.rbrKnowledgeSoundness world.impl inputRelation outputRelation ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (hπ : ∀ c (E : challengeSpec plainRoles p c → Prop),
      Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c →
        Pr{let x ← $ᵗ (Ch c)}[check c x = true ∧ E (π c x)] ≤ ε' c)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (V.ofInserted π check).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness Q
      (Q * (⨆ c, ε' c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε' c) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨_,
    V.srKnowledgeSoundnessWithExtractor_ofInserted F bounded π check hπ hcounts Q⟩

/-- **State-restoration knowledge soundness after inserting prover messages, uniform form.** With
`ε' c ≤ e` at every challenge node of `p` and at most `k` challenge nodes on every path of `p`,
the error of `Verifier.srKnowledgeSoundness_ofInserted` is at most `(Q + k) * e`. Every keyed prover
query counts toward `Q`, including a query whose key is already in the cache. -/
theorem Verifier.srKnowledgeSoundness_ofInserted_uniform [Nonempty world.State]
    (h : V.rbrKnowledgeSoundness world.impl inputRelation outputRelation ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (hπ : ∀ c (E : challengeSpec plainRoles p c → Prop),
      Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c →
        Pr{let x ← $ᵗ (Ch c)}[check c x = true ∧ E (π c x)] ≤ ε' c)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε' c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    (V.ofInserted π check).srKnowledgeSoundness (Out := Out) world counts inputRelation
      outputRelation statement witness Q ((Q + k : ℕ) * e) :=
  (V.ofInserted π check).srKnowledgeSoundness_mono world counts
    (V.srKnowledgeSoundness_ofInserted h π check hπ hcounts) le_rfl
    (srError_le_uniform (Q := Q) hε hcount)

end Verifier

end Interactive
