/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness

/-!
# State restoration and Fiat–Shamir for scripts with uniform challenges

A Choreo script states round-by-round knowledge soundness of its oracle verifier with the uniform
sampler of its protocol `p`:
```text
(oracleVerifier s).rbrKnowledgeSoundness relIn relOut errorAt
```
The theorems that turn round-by-round knowledge soundness into state-restoration and Fiat–Shamir
knowledge soundness are `Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform` and
`Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`. They ask for it of a plain
verifier over a world `world`, with the sampler `challengeQueryImpl plainRoles protocol`. That
sampler draws each challenge by `$ᵗ` of a `SampleableType` instance of its type. This module
connects the two forms.

The oracle statement is, by definition, round-by-round knowledge soundness of the plain verifier
`V.toPlain` of `p.toPlain` over the empty spec, with the state `Unit`, the sampler
`p.plainDrawImpl ⟨uniformDraw p⟩` and the error `fun c => errorAt c.erase`. Two steps remain.

* **The sampler.** At a plain challenge node `c`, `p.plainDrawImpl ⟨uniformDraw p⟩` draws `$ᵗ C`
  with the `SampleableType` instance that the evidence `HasUniformChallenges p` records for the
  erased node, and `challengeQueryImpl plainRoles p.toPlain` draws `$ᵗ` with the instance given for
  `c`. The two programs are equal when the instance at `c` is the recorded one
  (`Choreo.challengeQueryImpl_toPlain`). For other instances they may be different programs. Both
  are uniform, and every event has the same probability under both
  (`Choreo.prEvent_challengeQueryImpl_toPlain`). Round-by-round knowledge soundness reads the
  sampler only through such probabilities (`rbrKnowledgeSoundnessUsing_of_prEvent_eq`).
* **The world.** The plain verifier `V.toPlain` queries no oracle. Its valid acceptance is
  therefore the same over every world for the empty spec with a nonempty state.

## Main definitions

* `OracleProtocolSpec.pathOfPlain`: the path of `p` that a path of `p.toPlain` comes from.
* `Choreo.UniformChallenges.plainSampleable`: the `SampleableType` instances of the challenge types
  of `p.toPlain` that evidence for `p` gives. The instance
  `Choreo.HasUniformChallenges.sampleablePlain` lets instance search find them.

## Main statements

* `rbrKnowledgeSoundnessUsing_of_prEvent_eq`: round-by-round knowledge soundness moves between
  two samplers that give every event at every node the same probability.
* `OracleProtocolSpec.card_challengeNodesOn_pathOfPlain`: a path of `p.toPlain` meets as many
  challenges as the path of `p` it comes from.
* `OracleProtocolSpec.sum_challengeNodesOn_pathOfPlain`: the errors of the erased nodes along a
  path of `p.toPlain` sum to the errors along the path of `p` it comes from.
* `Choreo.challengeQueryImpl_toPlain`: with the instances that `HasUniformChallenges p` gives, the
  plain sampler of `p.toPlain` is `p.plainDrawImpl ⟨uniformDraw p⟩`.
* `Choreo.prEvent_challengeQueryImpl_toPlain`: with any instances, the two samplers give every
  event the same probability.
* `Choreo.toPlain_rbrKnowledgeSoundness`: round-by-round knowledge soundness of an oracle
  verifier with the uniform sampler gives that of its plain verifier, over every world, with the
  plain sampler and the errors of the erased nodes.
* `Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness`: state-restoration knowledge soundness of
  the plain verifier with error `(Q + k) * e`.
* `Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`: Fiat–Shamir knowledge soundness
  of the plain verifier with error `(Q + k) * e` at every budget `Q`.

In the last two, every node error is at most `e`, and every path of `p` meets at most `k`
challenges. The decoder hypothesis reads the oracle verifier's valid acceptance and the oracle
transcript of the plain transcript.

## Implementation notes

The statements take an arbitrary oracle verifier `V` of `p`. They apply to
`Choreo.oracleVerifier s` and to every verifier built from it. They take the `SampleableType`
instances of `p.toPlain` as instance arguments, as the plain theorems do. The conclusion then
means what the plain theorems mean for the instances given. Instance search fills them with
`Choreo.HasUniformChallenges.sampleablePlain` unless the caller gives others.

The corollaries also take `DecidableEq` instances for the plain challenge nodes
`ChallengeNode plainRoles p.toPlain` and for the bundled input statement `StmtIn × In.Data`. The
cached keyed challenge oracle of the state-restoration and Fiat–Shamir games needs them to compare
keys. Instance search often finds neither. A statement type written in its unfolded form, such as
`(ZMod 17 × Unit) × Sumcheck.Input (ZMod 17) 1 2` for two rounds of Sum-check, often has
a computable instance that `inferInstanceAs` supplies. A use in a proof only can supply the node
equality with a local instance:
```text
noncomputable local instance : DecidableEq (ChallengeNode plainRoles p.toPlain) :=
  Classical.decEq _
```
An executable client, which runs the cached oracle, needs a computable equality on its keys
instead. `ArkLibTest/Interactive/Choreo/FiatShamir.lean` shows both instances for Sum-check.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp OracleSpec MeasureTheory Interaction.TwoParty.Lens
open scoped ENNReal

universe uA

/-! ### Changing the sampler -/

/-- **Round-by-round knowledge soundness moves between samplers with the same event
probabilities.** If the samplers `draw` and `draw'` give every event at every challenge node the
same probability, round-by-round knowledge soundness with `draw` gives it with `draw'`, with the
same knowledge state function and errors. -/
theorem rbrKnowledgeSoundnessUsing_of_prEvent_eq {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {StmtIn : Type} {WitIn : StmtIn → Type}
    {protocol : FreeM P Unit} {W : StmtIn → Generic.Transcript roles protocol → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {draw draw' : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (hdraw : ∀ c (event : challengeSpec roles protocol c → Prop),
      Pr{let x ← draw c}[event x] = Pr{let x ← draw' c}[event x])
    (h : rbrKnowledgeSoundnessUsing roles protocol relIn validOutput draw ε) :
    rbrKnowledgeSoundnessUsing roles protocol relIn validOutput draw' ε := by
  have hmap : ∀ c {β : Type} (f : challengeSpec roles protocol c → β) (event : β → Prop),
      Pr{let x ← f <$> draw c}[event x] = Pr{let x ← f <$> draw' c}[event x] := by
    intro c β f event
    rw [prEvent_map, prEvent_map]
    exact hdraw c (fun x => event (f x))
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun stmt a next pathPrefix h history => ?_⟩
  refine le_of_eq_of_le ?_ (hF stmt a next pathPrefix h history)
  simp only [prefixSampleAt_ofNodes, sampleAt]
  exact (hmap (spineChallenge roles pathPrefix h) _ _).symm

namespace OracleProtocolSpec

/-- The path of `protocol` that a path of `protocol.toPlain` comes from. A path of the plain
protocol records the value of each former oracle message, and a path of `protocol` records only
the marker `⟨⟩`. This map forgets the value. -/
def pathOfPlain : (protocol : OracleProtocolSpec) → Path protocol.toPlain → Path protocol
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, path⟩ => ⟨x, pathOfPlain (next x) path⟩
  | .liftBind (.challenge _) next, ⟨_, path⟩ => ⟨⟨⟩, pathOfPlain (next ⟨⟩) path⟩
  | .liftBind (.oracle _ _) next, ⟨_, path⟩ => ⟨⟨⟩, pathOfPlain (next ⟨⟩) path⟩

/-- A path of `protocol.toPlain` meets as many challenge nodes as the path of `protocol` it comes
from. -/
theorem card_challengeNodesOn_pathOfPlain : (protocol : OracleProtocolSpec) →
    (path : Path protocol.toPlain) →
    (challengeNodesOn plainRoles protocol.toPlain path).card =
      (challengeNodesOn oracleRoles protocol (pathOfPlain protocol path)).card
  | .pure _, _ => rfl
  | .liftBind (.message _) next, ⟨x, path⟩ =>
    (card_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message _)
      (next := fun x => toPlain (next x)) rfl x path).trans
      ((card_challengeNodesOn_pathOfPlain (next x) path).trans
        (card_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.message _)
          (next := next) rfl x _).symm)
  | .liftBind (.challenge _) next, ⟨_, path⟩ =>
    (card_challengeNodesOn_receiver (roles := plainRoles) (a := PlainPos.challenge _)
      (next := fun _ => toPlain (next ⟨⟩)) rfl ⟨⟩ path).trans
      ((congrArg (· + 1) (card_challengeNodesOn_pathOfPlain (next ⟨⟩) path)).trans
        (card_challengeNodesOn_receiver (roles := oracleRoles) (a := OraclePos.challenge _)
          (next := next) rfl ⟨⟩ _).symm)
  | .liftBind (.oracle _ _) next, ⟨x, path⟩ =>
    (card_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message _)
      (next := fun _ => toPlain (next ⟨⟩)) rfl x path).trans
      ((card_challengeNodesOn_pathOfPlain (next ⟨⟩) path).trans
        (card_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.oracle _ _)
          (next := next) rfl ⟨⟩ _).symm)

/-- The errors of the erased nodes along a path of `protocol.toPlain` sum to the errors along the
path of `protocol` it comes from. -/
theorem sum_challengeNodesOn_pathOfPlain {M : Type*} [AddCommMonoid M] :
    (protocol : OracleProtocolSpec) → (path : Path protocol.toPlain) →
    (ε : ChallengeNode oracleRoles protocol → M) →
    ∑ c ∈ challengeNodesOn plainRoles protocol.toPlain path, ε c.erase =
      ∑ c ∈ challengeNodesOn oracleRoles protocol (pathOfPlain protocol path), ε c
  | .pure _, _, _ => rfl
  | .liftBind (.message X) next, ⟨x, path⟩, ε =>
    (sum_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message _)
      (next := fun x => toPlain (next x)) rfl
      (fun c => ε (ChallengeNode.erase (protocol := .liftBind (.message X) next) c)) x path).trans
      ((sum_challengeNodesOn_pathOfPlain (next x) path
        (fun c => ε ⟨.inr ⟨x, c.val⟩, c.property⟩)).trans
        (sum_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.message _)
          (next := next) rfl ε x _).symm)
  | .liftBind (.challenge C) next, ⟨_, path⟩, ε =>
    (sum_challengeNodesOn_receiver (roles := plainRoles) (a := PlainPos.challenge _)
      (next := fun _ => toPlain (next ⟨⟩)) rfl
      (fun c => ε (ChallengeNode.erase (protocol := .liftBind (.challenge C) next) c)) ⟨⟩
      path).trans
      ((congrArg (ε ⟨.inl ⟨⟩, rfl⟩ + ·) (sum_challengeNodesOn_pathOfPlain (next ⟨⟩) path
        (fun c => ε ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩))).trans
        (sum_challengeNodesOn_receiver (roles := oracleRoles) (a := OraclePos.challenge _)
          (next := next) rfl ε ⟨⟩ _).symm)
  | .liftBind (.oracle X I) next, ⟨x, path⟩, ε =>
    (sum_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message _)
      (next := fun _ => toPlain (next ⟨⟩)) rfl
      (fun c => ε (ChallengeNode.erase (protocol := .liftBind (.oracle X I) next) c)) x path).trans
      ((sum_challengeNodesOn_pathOfPlain (next ⟨⟩) path
        (fun c => ε ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)).trans
        (sum_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.oracle _ _)
          (next := next) rfl ε ⟨⟩ _).symm)

end OracleProtocolSpec

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type} {In Out : OracleBundle}

/-- Valid acceptance of the plain verifier `V.toPlain`, over any implementation of the empty spec
with a nonempty state, is valid acceptance of `V` at the oracle transcript of the plain
transcript. -/
theorem toPlain_validAcceptance_iff_ofPlainTranscript {σ : Type} [Nonempty σ]
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (impl : QueryImpl ([]ₒ : OracleSpec PEmpty.{1}) (StateT σ ProbComp))
    (stmt : StmtIn × In.Data) (tr : Transcript protocol.toPlain)
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out)) :
    V.toPlain.validAcceptance impl stmt tr outputLanguage ↔
      V.validAcceptance stmt (protocol.ofPlainTranscript tr) outputLanguage := by
  conv_lhs => rw [← protocol.toPlainTranscript_ofPlainTranscript tr]
  exact toPlain_validAcceptance_iff V impl stmt _ outputLanguage

end OracleVerifier

namespace Choreo

/-! ### The plain sampler of a protocol with uniform challenges -/

namespace UniformChallenges

/-- **The transported uniform sampler is uniform.** At every challenge node `c` of `p.toPlain`,
the draw of `p.plainDrawImpl ⟨u.draw⟩` has the uniform distribution on the challenge type. -/
theorem evalDist_plainDraw {p : OracleProtocolSpec} (u : UniformChallenges p)
    (c : ChallengeNode plainRoles p.toPlain)
    [MeasurableSpace (challengeSpec plainRoles p.toPlain c)]
    [MeasurableSingletonClass (challengeSpec plainRoles p.toPlain c)] :
    𝒟[p.plainDrawImpl ⟨u.draw⟩ c] = ProbabilityTheory.uniformOn Set.univ := by
  induction u with
  | done => exact c.1.elim
  | message X next ih =>
    rcases c with ⟨_ | ⟨x, n⟩, h⟩
    · exact nomatch h
    · exact @ih x ⟨n, h⟩ ‹_› ‹_›
  | oracle X I next ih =>
    rcases c with ⟨_ | ⟨_, n⟩, h⟩
    · exact nomatch h
    · exact @ih ⟨n, h⟩ ‹_› ‹_›
  | challenge C next ih =>
    rcases c with ⟨_ | ⟨_, n⟩, h⟩
    · exact @SampleableType.evalDist_uniformSample C _ ‹_› ‹_›
    · exact @ih ⟨n, h⟩ ‹_› ‹_›

/-- **The `SampleableType` instances of `p.toPlain`** given by evidence that the challenges of `p`
are uniform. At each challenge node `c` of `p.toPlain`, the sampler is the draw of
`p.plainDrawImpl ⟨u.draw⟩` at `c`, which is `$ᵗ C` with the instance recorded for the erased
node. -/
@[instance_reducible]
def plainSampleable {p : OracleProtocolSpec} (u : UniformChallenges p)
    (c : ChallengeNode plainRoles p.toPlain) :
    SampleableType (challengeSpec plainRoles p.toPlain c) where
  selectElem := p.plainDrawImpl ⟨u.draw⟩ c
  evalDist_selectElem_eq_uniform := u.evalDist_plainDraw c

end UniformChallenges

/-- Instance search finds a `SampleableType` instance for each challenge type of `p.toPlain` from
the evidence `HasUniformChallenges p`. -/
instance HasUniformChallenges.sampleablePlain (p : OracleProtocolSpec) [h : HasUniformChallenges p]
    (c : ChallengeNode plainRoles p.toPlain) :
    SampleableType (challengeSpec plainRoles p.toPlain c) :=
  h.uniform.plainSampleable c

/-- **The plain sampler is the transported uniform sampler.** With the instances that
`HasUniformChallenges p` gives (`HasUniformChallenges.sampleablePlain`), the sampler
`challengeQueryImpl plainRoles p.toPlain` of the state-restoration and Fiat–Shamir theorems is
`p.plainDrawImpl ⟨uniformDraw p⟩`, the sampler of `OracleVerifier.rbrKnowledgeSoundnessUsing`
with the uniform sampler of `p`. -/
theorem challengeQueryImpl_toPlain (p : OracleProtocolSpec) [HasUniformChallenges p] :
    challengeQueryImpl plainRoles p.toPlain = p.plainDrawImpl ⟨uniformDraw p⟩ :=
  rfl

/-- **The plain sampler and the transported uniform sampler give every event the same
probability**, for any `SampleableType` instances of the challenge types of `p.toPlain`. Both draw
each challenge uniformly. -/
theorem prEvent_challengeQueryImpl_toPlain (p : OracleProtocolSpec) [HasUniformChallenges p]
    [∀ c, SampleableType (challengeSpec plainRoles p.toPlain c)]
    (c : ChallengeNode plainRoles p.toPlain) (event : challengeSpec plainRoles p.toPlain c → Prop) :
    Pr{let x ← challengeQueryImpl plainRoles p.toPlain c}[event x] =
      Pr{let x ← p.plainDrawImpl ⟨uniformDraw p⟩ c}[event x] := by
  let : MeasurableSpace (challengeSpec plainRoles p.toPlain c) := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, challengeQueryImpl_apply,
    SampleableType.evalDist_uniformSample, UniformChallenges.evalDist_plainDraw]

/-! ### The plain verifier -/

section PlainVerifier

variable {p : OracleProtocolSpec} [HasUniformChallenges p]
  [∀ c, SampleableType (challengeSpec plainRoles p.toPlain c)]
  {StmtIn StmtOut : Type} {In Out : OracleBundle}

/-- **Round-by-round knowledge soundness of the plain verifier.** Let the oracle verifier `V` of `p`
be round-by-round knowledge sound with the uniform sampler of `p` and the node errors `errorAt`.
Then its plain verifier `V.toPlain` is round-by-round knowledge sound over every world `world` for
the empty spec. The sampler is `challengeQueryImpl plainRoles p.toPlain`, and the error at each
plain challenge node is the error of the erased node. The output witnesses and the output relation
read the oracle transcript of the plain transcript. This is the hypothesis of the state-restoration
and Fiat–Shamir theorems for plain verifiers. -/
theorem toPlain_rbrKnowledgeSoundness
    {WitIn : (StmtIn × In.Data) → Type} {W : (StmtIn × In.Data) → OracleTranscript p → Type}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    {errorAt : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundness relIn relOut errorAt) :
    V.toPlain.rbrKnowledgeSoundness world.impl relIn
      (W := fun stmt tr => W stmt (p.ofPlainTranscript tr))
      (fun stmt tr out wit => relOut stmt (p.ofPlainTranscript tr) out wit)
      (fun c => errorAt c.erase) := by
  have hvalid : ∀ stmt tr outputLanguage,
      V.toPlain.validAcceptance world.impl stmt tr outputLanguage ↔
        V.toPlain.validAcceptance (σ := Unit) QueryImpl.empty stmt tr outputLanguage :=
    fun stmt tr outputLanguage =>
      (OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript V _ stmt tr
        outputLanguage).trans
      (OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript V _ stmt tr
        outputLanguage).symm
  unfold Verifier.rbrKnowledgeSoundness Verifier.rbrKnowledgeSoundnessUsing
    Verifier.rbrKnowledgeSoundnessPrefixDraw
  simp only [hvalid]
  exact rbrKnowledgeSoundnessUsing_of_prEvent_eq
    (fun c event => (prEvent_challengeQueryImpl_toPlain p c event).symm) h

end PlainVerifier

/-! ### State restoration and Fiat–Shamir -/

section Corollaries

variable {p : OracleProtocolSpec} [HasUniformChallenges p]
  [∀ c, SampleableType (challengeSpec plainRoles p.toPlain c)]
  [DecidableEq (ChallengeNode plainRoles p.toPlain)]
  {StmtIn StmtOut : Type} {In Out : OracleBundle} [DecidableEq (StmtIn × In.Data)]
  {WitIn DecodedWit : Type} {W : (StmtIn × In.Data) → OracleTranscript p → Type}
  {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × DecodedWit)}
  {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) →
    OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
  {errorAt : ChallengeNode oracleRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((StmtIn × In.Data) × ChallengeNode plainRoles p.toPlain)) → Prop}
  [DecidablePred counts]

/-- **State-restoration knowledge soundness from round-by-round knowledge soundness with the uniform
sampler.** Let the oracle verifier `V` of `p` be round-by-round knowledge sound with the uniform
sampler of `p` and node errors at most `e`, and let every path of `p` meet at most `k` challenges.
Then the plain verifier `V.toPlain` is state-restoration knowledge sound over `world` with error `(Q
+ k) * e` at budget `Q`. All keyed challenge queries must count toward the budget. The decoder
`decode` must turn every valid decoded output witness of an accepted output into an output witness
of `relOut` at the oracle transcript (`hrel`). -/
theorem srKnowledgeSoundness_of_rbrKnowledgeSoundness
    {Payload WitOut : (StmtIn × In.Data) → Path p.toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) (StmtIn × In.Data) p.toPlain Payload
      (OracleVerifier.Output StmtOut Out) → Option (OracleVerifier.Output StmtOut Out)}
    {witness : ∀ stmt path, TranscriptAt plainRoles p.toPlain path →
      OracleVerifier.Output StmtOut Out → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, OracleVerifier.Output StmtOut Out → DecodedWit →
      WitOut stmt path}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (Q : ℕ)
    (h : V.rbrKnowledgeSoundness (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut errorAt)
    (decode : ∀ stmt (tr : Transcript p.toPlain), WitOut stmt tr.path →
      Option (W stmt (p.ofPlainTranscript tr)))
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt (p.ofPlainTranscript tr) {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (p.ofPlainTranscript tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, errorAt c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) :
    V.toPlain.srKnowledgeSoundness (Out := Payload) world counts inputRelation outputRelation
      statement witness readWitness Q ((Q + k : ℕ) * e) :=
  Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform
    (toPlain_rbrKnowledgeSoundness V world h) decode
    (fun stmt tr t w hacc hw => hrel stmt tr t w
      ((OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript V _ stmt tr _).mp hacc) hw)
    hcounts (fun c => hε c.erase)
    (fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain p path).trans_le
      (hcount _))

/-- **Fiat–Shamir knowledge soundness from round-by-round knowledge soundness with the uniform
sampler.** Let the oracle verifier `V` of `p` be round-by-round knowledge sound with the uniform
sampler of `p` and node errors at most `e`, and let every path of `p` meet at most `k` challenges.
Then the Fiat–Shamir transform of the plain verifier `V.toPlain` has one extractor with error `(Q +
k) * e` at every budget `Q`. All keyed challenge queries must count toward the budget. The decoder
`decode` must turn every valid output witness that `D` decodes from an accepted proof into an output
witness of `relOut` at the oracle transcript (`hrel`). -/
theorem fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path p.toPlain)) → Type}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : StmtIn × In.Data → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path p.toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (OracleVerifier.Output StmtOut Out) DecodedWit)
    (h : V.rbrKnowledgeSoundness (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut errorAt)
    (decode : ∀ stmt (tr : Transcript p.toPlain), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (p.ofPlainTranscript tr)))
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt (p.ofPlainTranscript tr) {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (p.ofPlainTranscript tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, errorAt c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness V.toPlain.fiatShamir (world.prod (.cached _)) counts
      inputRelation outputRelation D (fun q => (q + k : ℕ) * e) :=
  V.toPlain.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness world counts D
    (toPlain_rbrKnowledgeSoundness V world h) decode
    (fun stmt tr t w hacc hw => hrel stmt tr t w
      ((OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript V _ stmt tr _).mp hacc) hw)
    hcounts (fun c => hε c.erase)
    (fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain p path).trans_le
      (hcount _))

end Corollaries

end Choreo

end Interactive
