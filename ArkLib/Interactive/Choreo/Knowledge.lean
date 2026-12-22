/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Agreement
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeOfSoundness

/-!
# Round-by-round knowledge soundness of composed scripts

This module proves that `Choreo.bindPath`, `Choreo.bind`, `Choreo.repeatUp` and
`Choreo.repeatDown` preserve round-by-round knowledge soundness of the oracle verifier. It is the
knowledge counterpart of `ArkLib.Interactive.Choreo.Soundness`, and its proofs follow the same
pattern. The verifier of `fun stmt => (s₁ stmt).bindPath s₂` agrees with `OracleVerifier.append`
of the verifiers of the parts (`Choreo.bindPath_oracleVerifier_agrees_append`). The state function
`OracleVerifier.appendKnowledgeStateFunction` composes knowledge state functions along the append,
and the agreement turns it into a state function of the composed script
(`OracleVerifier.Agrees.validAcceptance_iff`). The composite state functions have names.
`Choreo/MeasuredKnowledge.lean` gives measured extraction programs for `bindPath`, `bind` and
`repeatUp`.

The module also states, for scripts, that round-by-round soundness gives round-by-round knowledge
soundness when the relations have witness `Unit`
(`OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`). A protocol that sends its
witness as an oracle (`Choreo.attachWitness`) and then runs scripts with witness `Unit` combines
the two: the first step is knowledge sound, and the rest are sound.

## Main definitions

* `Choreo.bindPathKnowledgeStateFunction`, `Choreo.bindKnowledgeStateFunction`: the knowledge
  state function of a composition, from state functions of its parts.
* `Choreo.repeatUpKnowledgeStateFunction`: the knowledge state function of a loop, from state
  functions of its rounds and of its tail.
* `Choreo.repeatDownKnowledgeStateFunction`: the same for a loop that counts down.

## Main statements

* `KnowledgeStateFunction.extractAlong_comapFamily` selects the extractor at the input parameter.
* `Choreo.bindKnowledgeStateFunction_extractAlong_split` splits an arbitrary transcript.
* `Choreo.bindKnowledgeStateFunction_extractAlong`,
  `Choreo.bindPathKnowledgeStateFunction_extractAlong` describe extraction across two scripts.
* `Choreo.boundedAt_bindPathKnowledgeStateFunction`,
  `Choreo.boundedAt_bindKnowledgeStateFunction_uniform`: the bound of a composition at one
  statement. The suffix bound uses the intermediate claim from every prefix transcript,
  including those on which a check fails.
* `Choreo.locallyBounded_bindPathKnowledgeStateFunction`,
  `Choreo.locallyBounded_bindKnowledgeStateFunction`,
  `Choreo.locallyBounded_bindKnowledgeStateFunction_uniform`,
  `Choreo.locallyBounded_repeatUpKnowledgeStateFunction`,
  `Choreo.locallyBounded_repeatUpKnowledgeStateFunction_uniform`,
  `Choreo.locallyBounded_repeatDownKnowledgeStateFunction`,
  `Choreo.locallyBounded_repeatDownKnowledgeStateFunction_uniform`,
  `Choreo.locallyBounded_repeatDownKnowledgeStateFunction_anyUniform`: the composite state
  functions are locally bounded with the combined samplers and errors.
* `Choreo.rbrKnowledgeSoundnessUsing_bindPath`, `Choreo.rbrKnowledgeSoundnessUsing_bind`:
  round-by-round knowledge soundness of a composition from that of its parts, which meet at an
  intermediate relation. The relations read the claim and the witness, not the transcript, and the
  witness types are fixed types.
* `Choreo.rbrKnowledgeSoundnessUsing_bindPath_general`: the same for the general relations of
  `OracleVerifier.rbrKnowledgeSoundnessUsing`. These may read the input claim and the
  transcript, and their witness types may depend on both. The statement takes maps between the
  witnesses of the parts and the witnesses of the composition.
* `Choreo.rbrKnowledgeSoundnessUsing_repeatUp`: round-by-round knowledge soundness of a loop from
  that of each round, with a relation `rel i` and a witness type `Wit i` at each boundary.
* `Choreo.rbrKnowledgeSoundness_repeatUp`: the same with uniform samplers.
* `Choreo.rbrKnowledgeSoundnessUsing_repeatDown`, `Choreo.rbrKnowledgeSoundness_repeatDown`:
  the same for a loop that counts down, where round `k` goes from `rel (k + 1)` to `rel k`.
* `Choreo.rbrKnowledgeSoundnessUsing_comap`: round-by-round knowledge soundness of
  `fun x => s (f x)` from that of `s`, with the relations read at the statement `f x`.
* `Choreo.rbrKnowledgeSoundnessUsing_param`: round-by-round knowledge soundness of a script
  `fun x => S (param x) x` that reads a parameter from its input statement and runs a script that
  depends on it, from that of `S r` for every parameter `r`.
* `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`: round-by-round soundness of a script
  gives round-by-round knowledge soundness with witness `Unit`, with the same sampler and errors.

## Implementation notes

The simple forms fix the witness types (`WitIn`, `WitMid`, `WitOut`, or `Wit : ℕ → Type` for a
loop) and write each output relation as `fun _ _ => relOut`, a relation on the output claim and
the output witness. Then the output relation of one part is the input relation of the next, the
witness maps of `OracleVerifier.appendKnowledgeStateFunction` are identities, and its two side
conditions hold by `id`. `repeatUpKnowledgeStateFunction` recurses as `Choreo.repeatUp` does,
which binds the last round to the tail, and the proof of its local bound is the induction of
`Choreo.rbrSoundnessUsing_repeatUp`. The theorems take state functions out of their hypotheses with
`OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded` and conclude with the
named composite. For a loop that counts down, `repeatDownKnowledgeStateFunction` binds the
first round to the rest of the loop, just as `Choreo.repeatDown` does.

`rbrKnowledgeSoundnessUsing_comap` and `rbrKnowledgeSoundnessUsing_param` are the two cases of
`Interactive.rbrKnowledgeSoundnessPrefixDraw_comap`. The verifier of `fun x => S (param x) x` at the
statement `x` is the verifier of `S (param x)` at `x`, by definition. The knowledge state function
may depend on the statement, and the proof uses the state function of `S (param x)` at `x`. The
protocol, the sampler and the errors must be the same for every parameter. A script such as
`fun (s, r) => S r (s, ![])` combines the two lemmas: `rbrKnowledgeSoundnessUsing_param` with the
parameter `Prod.snd`, applied to `rbrKnowledgeSoundnessUsing_comap` for each `r`.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

/-- Extraction after selecting a state function by the statement uses that member of the family
at the mapped statement. -/
theorem KnowledgeStateFunction.extractAlong_comapFamily
    {p : OracleProtocolSpec} {ρ : Type*} {X Y : Type}
    {W : ρ → X → OracleTranscript p → Type} {V : ρ → X → Type}
    {rel : (r : ρ) → (x : X) → V r x → Prop}
    {valid : (r : ρ) → (x : X) → (tr : OracleTranscript p) → W r x tr → Prop}
    (F : ∀ r, KnowledgeStateFunction oracleRoles p X (W r) (V r) (rel r) (valid r))
    (param : Y → ρ) (f : Y → X) (y : Y) (tr : OracleTranscript p) (w : W (param y) (f y) tr) :
    (KnowledgeStateFunction.comapFamily F param f).extractAlong y tr w =
      (F (param y)).extractAlong (f y) tr w := by
  have aux : ∀ {t : OracleProtocolSpec} (path : Cursor.Spine p t)
      (h : PartialTranscriptAt oracleRoles path) (u : OracleTranscript t)
      (v : W (param y) (f y) (PartialTranscriptAt.completeWith oracleRoles path h u)),
      (KnowledgeStateFunction.comapFamily F param f).extractFrom y path h u v =
        (F (param y)).extractFrom (f y) path h u v := by
    intro t
    induction t with
    | pure => intros; rfl
    | liftBind a next ih =>
      rintro path h ⟨x, u⟩ v
      exact congrArg ((F (param y)).extractStep (f y) path h x) (ih _ _ _ u v)
  exact congrArg ((F (param y)).extractRoot (f y)) (aux (.root p) ⟨⟩ tr _)

namespace Choreo

/-! ### Uniform samplers -/

section uniform

variable {StmtIn StmtOut : Type} {p : OracleProtocolSpec} {In Out : OracleBundle}

/-- Round-by-round knowledge soundness of an oracle verifier whose protocol has uniform challenges
is `OracleVerifier.rbrKnowledgeSoundnessUsing` with the uniform sampler `⟨uniformDraw p⟩`. -/
theorem rbrKnowledgeSoundness_iff_uniformDraw [HasUniformChallenges p]
    {WitIn : (StmtIn × In.Data) → Type} {W : (StmtIn × In.Data) → OracleTranscript p → Type}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞) :
    V.rbrKnowledgeSoundness relIn relOut ε ↔
      V.rbrKnowledgeSoundnessUsing relIn relOut ⟨uniformDraw p⟩ ε :=
  Iff.rfl

end uniform

/-! ### Composition -/

section bind

variable {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}

/-- **The knowledge state function of `bindPath`, general form.** From a state function `F₁` of
the verifier of `s₁` and state functions `F₂ path` of the verifiers of `s₂ path`, this is the state
function `OracleVerifier.appendKnowledgeStateFunction` of the appended verifiers, with the valid
outputs of the composed script (`Choreo.bindPath_oracleVerifier_agrees_append`). The witness maps
and the side conditions are those of `rbrKnowledgeSoundnessUsing_bindPath_general`. -/
def bindPathKnowledgeStateFunction {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w)) :
    (oracleVerifier fun stmt => (s₁ stmt).bindPath s₂).KnowledgeStateFunction relIn relOut :=
  KnowledgeStateFunction.restrictOutput
    (OracleVerifier.appendKnowledgeStateFunction (oracleVerifier s₁)
      (fun path => oracleVerifier (s₂ path))
      (OracleVerifier.OutputCompatibility.ofAccepts (oracleVerifier s₁)
        (fun path => oracleVerifier (s₂ path)) (oracleAccepts s₁))
      (oracleAccepts s₁) midWitness outWitness F₁ F₂ glue hout)
    fun stmt tr _ h => ((bindPath_oracleVerifier_agrees_append s₁ s₂ _).validAcceptance_iff stmt
      tr _).mp h

/-- **The state function of `bindPath` is locally bounded** with the combined samplers and errors,
if the state functions of the parts are. -/
theorem locallyBounded_bindPathKnowledgeStateFunction {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : (path : Path p₁) → QueryImpl (challengeSpec oracleRoles (p₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    {ε₂ : (path : Path p₁) → ChallengeNode oracleRoles (p₂ path) → ℝ≥0∞}
    (h₁ : KnowledgeStateFunction.LocallyBounded F₁ draw₁ ε₁)
    (h₂ : ∀ path, KnowledgeStateFunction.LocallyBounded (F₂ path) (draw₂ path)
      (ε₂ path)) :
    KnowledgeStateFunction.LocallyBounded
      (bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue hout)
      ⟨combineDraw oracleRoles p₁ p₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂) := fun stmt =>
  KnowledgeStateFunction.BoundedAtPrefixDraw.restrictOutput
    (OracleVerifier.locallyBounded_appendKnowledgeStateFunction _ _ _ _ midWitness
      outWitness F₁ F₂ glue hout h₁ h₂ stmt)

/-- **The state function of `bindPath` is bounded at a statement** with the combined samplers and
errors, if the state function of `s₁` is bounded at the statement and, after every first transcript
`tr₁`, the state function of `s₂ tr₁.path` is bounded at the intermediate claim computed by
`s₁`, even when a prefix check fails. -/
theorem boundedAt_bindPathKnowledgeStateFunction {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : (path : Path p₁) → QueryImpl (challengeSpec oracleRoles (p₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    {ε₂ : (path : Path p₁) → ChallengeNode oracleRoles (p₂ path) → ℝ≥0∞}
    (stmt : StmtIn × In.Data)
    (h₁ : KnowledgeStateFunction.BoundedAt F₁ draw₁ ε₁ stmt)
    (h₂ : ∀ tr₁ : OracleTranscript p₁, KnowledgeStateFunction.BoundedAt (F₂ tr₁.path)
      (draw₂ tr₁.path) (ε₂ tr₁.path) ((oracleAccepts s₁).claim stmt tr₁)) :
    KnowledgeStateFunction.BoundedAt
      (bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue hout)
      ⟨combineDraw oracleRoles p₁ p₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂) stmt :=
  KnowledgeStateFunction.BoundedAtPrefixDraw.restrictOutput
    (OracleVerifier.boundedAt_appendKnowledgeStateFunction _ _ _ _ midWitness
      outWitness F₁ F₂ glue hout stmt h₁ h₂)

/-- **Round-by-round knowledge soundness of `bindPath`, general form.** This is
`OracleVerifier.rbrKnowledgeSoundnessUsing_append` for the verifiers of scripts. The verifier of
`s₁` must be round-by-round knowledge sound from `relIn` to `relOut₁`, and for every path of `s₁`'s
protocol, the verifier of `s₂ path` from `relMid` to `relOut₂ path`. The relations may read the
input claim and the transcript. The intermediate claim on a first transcript `tr₁` is the claim
`(oracleAccepts s₁).claim stmt tr₁` that the verifier of `s₁` accepts. `midWitness` maps an input
witness of `s₂` at that claim to an output witness of `s₁`, and `glue` says that it preserves the
relations. `outWitness` maps an output witness of the composition to one of `s₂`, and `hout` says
that it preserves the output relations. The sampler and the error at each challenge node are those
of the part that contains the node. -/
theorem rbrKnowledgeSoundnessUsing_bindPath_general {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : (path : Path p₁) → QueryImpl (challengeSpec oracleRoles (p₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    {ε₂ : (path : Path p₁) → ChallengeNode oracleRoles (p₂ path) → ℝ≥0∞}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    (h₁ : (oracleVerifier s₁).rbrKnowledgeSoundnessUsing relIn relOut₁ draw₁ ε₁)
    (h₂ : ∀ path, (oracleVerifier (s₂ path)).rbrKnowledgeSoundnessUsing relMid (relOut₂ path)
      (draw₂ path) (ε₂ path))
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w)) :
    (oracleVerifier fun stmt => (s₁ stmt).bindPath s₂).rbrKnowledgeSoundnessUsing relIn relOut
      ⟨combineDraw oracleRoles p₁ p₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂) := by
  obtain ⟨F₁, hF₁⟩ :=
    ((oracleVerifier s₁).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp h₁
  choose F₂ hF₂ using fun path =>
    ((oracleVerifier (s₂ path)).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp
      (h₂ path)
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue hout,
      locallyBounded_bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue
        hout hF₁ hF₂⟩

variable {WitIn WitMid WitOut : Type} {relIn : StmtIn × In.Data → WitIn → Prop}
  {relMid : OracleVerifier.Output StmtMid Mid → WitMid → Prop}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- **The knowledge state function of `bind`.** From state functions of the verifiers of `s₁`, from
`relIn` to `relMid`, and of `s₂`, from `relMid` to `relOut`, with fixed witness types, this is
`bindPathKnowledgeStateFunction` with identity witness maps. -/
def bindKnowledgeStateFunction {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid))
    (F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)) :
    (oracleVerifier fun stmt => (s₁ stmt).bind s₂).KnowledgeStateFunction
      (W := fun _ _ => WitOut) relIn (fun _ _ => relOut) :=
  bindPathKnowledgeStateFunction (p₂ := fun _ => p₂) s₁ (fun _ => s₂) (WitIn₂ := fun _ => WitMid)
    (W₂ := fun _ _ _ => WitOut) (relOut₂ := fun _ _ _ => relOut) (fun _ _ w => w)
    (fun _ _ _ w => w) F₁ (fun _ => F₂) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)

section extraction

variable {p : OracleProtocolSpec} {S : Type} {A : S → Type}
  {B : S → OracleTranscript p → Type} {rel : (s : S) → A s → Prop}
  {out out' : (s : S) → (tr : OracleTranscript p) → B s tr → Prop}

/-- Restricting which outputs are valid leaves the extraction maps unchanged. -/
private theorem extractAlong_restrictOutput
    (G : KnowledgeStateFunction oracleRoles p S B A rel out)
    (h : ∀ s tr w, out' s tr w → out s tr w) (s : S) (tr : OracleTranscript p) (w : B s tr) :
    (G.restrictOutput h).extractAlong s tr w = G.extractAlong s tr w := rfl

/-- Conditioning the states on a predicate leaves the extraction maps unchanged. -/
private theorem extractAlong_condition
    (G : KnowledgeStateFunction oracleRoles p S B A rel out) (gate : S → Prop)
    (h : ∀ s tr w, out' s tr w → gate s ∧ out s tr w)
    (s : S) (tr : OracleTranscript p) (w : B s tr) :
    (G.condition gate h).extractAlong s tr w = G.extractAlong s tr w := rfl

end extraction

/-- **Extraction along `bindPath`.** The extractor first extracts a witness of `s₂ tr₁.path` from
the second transcript, maps it with `midWitness`, and then extracts from the first transcript. -/
theorem bindPathKnowledgeStateFunction_extractAlong {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript (p₂ tr₁.path))
    (w : W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂)) :
    (bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue hout).extractAlong
      stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) w =
      ((F₂ tr₁.path).extractAlong ((oracleAccepts s₁).claim stmt tr₁) tr₂
        (outWitness stmt tr₁ tr₂ w)).bind
        fun v => F₁.extractAlong stmt tr₁ (midWitness stmt tr₁ v) := by
  unfold bindPathKnowledgeStateFunction OracleVerifier.appendKnowledgeStateFunction
  erw [extractAlong_restrictOutput, KnowledgeStateFunction.extractAlong_append]
  unfold OracleVerifier.appendSuffixKnowledgeStateFunction
  erw [extractAlong_condition, KnowledgeStateFunction.extractAlong_comap]
  rw [Option.bind_map]
  rfl

/-- Extraction along two scripts first extracts the intermediate witness from the second
transcript, then uses that witness to extract from the first transcript. -/
theorem bindKnowledgeStateFunction_extractAlong {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid))
    (F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut))
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂)
    (w : WitOut) :
    (bindKnowledgeStateFunction s₁ s₂ F₁ F₂).extractAlong stmt
      (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) w =
      (F₂.extractAlong ((oracleAccepts s₁).claim stmt tr₁) tr₂ w).bind
        (F₁.extractAlong stmt tr₁) := by
  unfold bindKnowledgeStateFunction bindPathKnowledgeStateFunction
    OracleVerifier.appendKnowledgeStateFunction
  erw [extractAlong_restrictOutput, KnowledgeStateFunction.extractAlong_append]
  unfold OracleVerifier.appendSuffixKnowledgeStateFunction
  erw [extractAlong_condition, KnowledgeStateFunction.extractAlong_comap]
  simp

/-- On an arbitrary transcript, extraction uses the suffix witness to extract from the prefix. -/
theorem bindKnowledgeStateFunction_extractAlong_split {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid))
    (F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut))
    (stmt : StmtIn × In.Data) (tr : OracleTranscript (p₁.append fun _ => p₂)) (w : WitOut) :
    (bindKnowledgeStateFunction s₁ s₂ F₁ F₂).extractAlong stmt tr w =
      (F₂.extractAlong ((oracleAccepts s₁).claim stmt
        (Generic.Transcript.split p₁ (fun _ => p₂) tr).1)
        (Generic.Transcript.split p₁ (fun _ => p₂) tr).2 w).bind
        (F₁.extractAlong stmt (Generic.Transcript.split p₁ (fun _ => p₂) tr).1) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, tr = Generic.Transcript.append p₁ (fun _ => p₂) a b :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  rw [bindKnowledgeStateFunction_extractAlong, Generic.Transcript.split_append]

/-- **The state function of `bind` is locally bounded** with the combined samplers and errors, if
the state functions of the parts are. -/
theorem locallyBounded_bindKnowledgeStateFunction {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : QueryImpl (challengeSpec oracleRoles p₂) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (h₁ : KnowledgeStateFunction.LocallyBounded F₁ draw₁ ε₁)
    (h₂ : KnowledgeStateFunction.LocallyBounded F₂ draw₂ ε₂) :
    KnowledgeStateFunction.LocallyBounded (bindKnowledgeStateFunction s₁ s₂ F₁ F₂)
      ⟨combineDraw oracleRoles p₁ (fun _ => p₂) draw₁ fun _ => draw₂⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ fun _ => ε₂) :=
  locallyBounded_bindPathKnowledgeStateFunction (p₂ := fun _ => p₂) s₁ (fun _ => s₂) _ _ F₁
    (fun _ => F₂) _ _ h₁ fun _ => h₂

/-- **The state function of `bind` is bounded at a statement with uniform samplers**, if the state
function of `s₁` is bounded at the statement and the state function of `s₂` is bounded at the
intermediate claim from each prefix transcript, even if a check fails. Each bound must hold
for every uniform sampler of its protocol. -/
theorem boundedAt_bindKnowledgeStateFunction_uniform {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (stmt : StmtIn × In.Data)
    (h₁ : ∀ u : HasUniformChallenges p₁,
      KnowledgeStateFunction.BoundedAt F₁ ⟨u.uniform.draw⟩ ε₁ stmt)
    (h₂ : ∀ (tr₁ : OracleTranscript p₁) (u : HasUniformChallenges p₂),
      KnowledgeStateFunction.BoundedAt F₂ ⟨u.uniform.draw⟩ ε₂ ((oracleAccepts s₁).claim stmt tr₁))
    (u : UniformChallenges (p₁.append fun _ => p₂)) :
    KnowledgeStateFunction.BoundedAt (bindKnowledgeStateFunction s₁ s₂ F₁ F₂) ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ fun _ => ε₂) stmt := by
  obtain ⟨v, w, rfl⟩ := split_uniform p₁ p₂ u
  rw [UniformChallenges.draw_append]
  exact boundedAt_bindPathKnowledgeStateFunction (p₂ := fun _ => p₂) s₁ (fun _ => s₂) _ _ F₁
    (fun _ => F₂) _ _ stmt (h₁ ⟨v⟩) fun tr₁ => h₂ tr₁ ⟨w tr₁.path⟩

/-- **The state function of `bind` is locally bounded with uniform samplers**, if the state
functions of the parts are locally bounded with any uniform samplers of their protocols. The
sampler of the second part may differ from one path of the first part to another. -/
theorem locallyBounded_bindKnowledgeStateFunction_uniform {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (h₁ : ∀ u : HasUniformChallenges p₁,
      KnowledgeStateFunction.LocallyBounded F₁ ⟨u.uniform.draw⟩ ε₁)
    (h₂ : ∀ u : HasUniformChallenges p₂,
      KnowledgeStateFunction.LocallyBounded F₂ ⟨u.uniform.draw⟩ ε₂)
    (u : UniformChallenges (p₁.append fun _ => p₂)) :
    KnowledgeStateFunction.LocallyBounded (bindKnowledgeStateFunction s₁ s₂ F₁ F₂) ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ fun _ => ε₂) :=
  fun stmt => boundedAt_bindKnowledgeStateFunction_uniform s₁ s₂ stmt (fun u => h₁ u stmt)
    (fun _ u => h₂ u _) u

/-- **Round-by-round knowledge soundness of `bindPath`.** The verifier of the composition is
round-by-round knowledge sound from `relIn` to `relOut` if the verifiers of the parts are. The
verifier of `s₁` must be round-by-round knowledge sound from `relIn` to `relMid`. For every path
of `s₁`'s protocol, the verifier of `s₂ path` must be round-by-round knowledge sound from `relMid`
to `relOut`. The relations read the claim and the witness only, and the witness types `WitIn`,
`WitMid` and `WitOut` are fixed. At each challenge node, the sampler and the error of the
composition are those of the part that contains the node. -/
theorem rbrKnowledgeSoundnessUsing_bindPath {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : (path : Path p₁) → QueryImpl (challengeSpec oracleRoles (p₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    {ε₂ : (path : Path p₁) → ChallengeNode oracleRoles (p₂ path) → ℝ≥0∞}
    (h₁ : (oracleVerifier s₁).rbrKnowledgeSoundnessUsing relIn (fun _ _ => relMid) draw₁ ε₁)
    (h₂ : ∀ path, (oracleVerifier (s₂ path)).rbrKnowledgeSoundnessUsing relMid
      (fun _ _ => relOut) (draw₂ path) (ε₂ path)) :
    (oracleVerifier fun stmt => (s₁ stmt).bindPath s₂).rbrKnowledgeSoundnessUsing relIn
      (fun _ _ => relOut)
      ⟨combineDraw oracleRoles p₁ p₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂) :=
  rbrKnowledgeSoundnessUsing_bindPath_general s₁ s₂ (WitIn₂ := fun _ => WitMid)
    (W₂ := fun _ _ _ => WitOut) (relOut₂ := fun _ _ _ => relOut)
    (fun _ _ w => w) (fun _ _ _ w => w) h₁ h₂ (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)

/-- **Round-by-round knowledge soundness of `bind`.** The verifier of `s₁` followed by `s₂` is
round-by-round knowledge sound from `relIn` to `relOut` if the verifiers of the parts are. The
verifier of `s₁` must be round-by-round knowledge sound from `relIn` to `relMid`, and that of `s₂`
from `relMid` to `relOut`. `combineDraw` combines the samplers and the errors. -/
theorem rbrKnowledgeSoundnessUsing_bind {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : QueryImpl (challengeSpec oracleRoles p₂) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (h₁ : (oracleVerifier s₁).rbrKnowledgeSoundnessUsing relIn (fun _ _ => relMid) draw₁ ε₁)
    (h₂ : (oracleVerifier s₂).rbrKnowledgeSoundnessUsing relMid (fun _ _ => relOut) draw₂ ε₂) :
    (oracleVerifier fun stmt => (s₁ stmt).bind s₂).rbrKnowledgeSoundnessUsing relIn
      (fun _ _ => relOut)
      ⟨combineDraw oracleRoles p₁ (fun _ => p₂) draw₁ fun _ => draw₂⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ fun _ => ε₂) := by
  obtain ⟨F₁, hF₁⟩ :=
    ((oracleVerifier s₁).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp h₁
  obtain ⟨F₂, hF₂⟩ :=
    ((oracleVerifier s₂).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp h₂
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨bindKnowledgeStateFunction s₁ s₂ F₁ F₂,
      locallyBounded_bindKnowledgeStateFunction s₁ s₂ hF₁ hF₂⟩

end bind

/-! ### Loops -/

section repeatUp

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type} {Wit : ℕ → Type} {WitOut : Type}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- **The knowledge state function of a loop.** From state functions `Fbody i` of the verifiers
of the rounds, from `rel i` to `rel (i + 1)`, and a state function `Ftail` of the verifier of the
tail, from `rel n` to `relOut`, this is the state function of `repeatUp n body tail` from `rel 0`
to `relOut`. It recurses as `repeatUp` does: the last round and the tail compose with
`bindKnowledgeStateFunction` into a new tail. -/
def repeatUpKnowledgeStateFunction : (n : ℕ) → {q : OracleProtocolSpec} →
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q) →
    (rel : (i : ℕ) → T i × (B i).Data → Wit i → Prop) →
    (Fbody : ∀ i : Fin n, (oracleVerifier (body i)).KnowledgeStateFunction
      (W := fun _ _ => Wit (i + 1)) (rel i) (fun _ _ => rel (i + 1))) →
    (Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel n)
      (fun _ _ => relOut)) →
    (oracleVerifier (repeatUp n body tail)).KnowledgeStateFunction (W := fun _ _ => WitOut)
      (rel 0) (fun _ _ => relOut)
  | 0, _, _, _, _, _, Ftail => Ftail
  | n + 1, _, body, _, rel, Fbody, Ftail =>
    repeatUpKnowledgeStateFunction n (fun i => body i.castSucc) _ rel (fun i => Fbody i.castSucc)
      (bindKnowledgeStateFunction _ _ (Fbody (Fin.last n)) Ftail)

/-- **The state function of a loop is locally bounded** with the samplers and errors of
`Choreo.repeatNodes`, if the state functions of the rounds and of the tail are. -/
theorem locallyBounded_repeatUpKnowledgeStateFunction (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (rel : (i : ℕ) → T i × (B i).Data → Wit i → Prop)
    {Fbody : ∀ i : Fin n, (oracleVerifier (body i)).KnowledgeStateFunction
      (W := fun _ _ => Wit (i + 1)) (rel i) (fun _ _ => rel (i + 1))}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel n)
      (fun _ _ => relOut)}
    (draw : (i : Fin n) → QueryImpl (challengeSpec oracleRoles (p i)) ProbComp)
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ i, KnowledgeStateFunction.LocallyBounded (Fbody i) (draw i) (ε i))
    (htail : KnowledgeStateFunction.LocallyBounded Ftail drawTail εTail) :
    KnowledgeStateFunction.LocallyBounded
      (repeatUpKnowledgeStateFunction n body tail rel Fbody Ftail)
      ⟨repeatNodes n q (fun i => draw i) drawTail⟩
      (repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  induction n generalizing q with
  | zero => exact htail
  | succ n ih =>
    exact ih (fun i => body i.castSucc) _ (fun i => draw i.castSucc) (fun i => ε i.castSucc)
      (fun i => hbody i.castSucc)
      (locallyBounded_bindKnowledgeStateFunction _ _ (hbody (Fin.last n)) htail)

/-- **The state function of a loop is locally bounded with uniform samplers**, if the state
functions of the rounds and of the tail are locally bounded with theirs. -/
theorem locallyBounded_repeatUpKnowledgeStateFunction_uniform (n : ℕ)
    {q : OracleProtocolSpec} [∀ i : Fin n, HasUniformChallenges (p i)] [HasUniformChallenges q]
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (rel : (i : ℕ) → T i × (B i).Data → Wit i → Prop)
    {Fbody : ∀ i : Fin n, (oracleVerifier (body i)).KnowledgeStateFunction
      (W := fun _ _ => Wit (i + 1)) (rel i) (fun _ _ => rel (i + 1))}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel n)
      (fun _ _ => relOut)}
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ i, KnowledgeStateFunction.LocallyBounded (Fbody i) ⟨uniformDraw (p i)⟩
      (ε i))
    (htail : KnowledgeStateFunction.LocallyBounded Ftail ⟨uniformDraw q⟩ εTail) :
    KnowledgeStateFunction.LocallyBounded
      (repeatUpKnowledgeStateFunction n body tail rel Fbody Ftail)
      ⟨uniformDraw (repeatProtocolSpec p n q)⟩ (repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  rw [uniformDraw_repeatProtocolSpec]
  exact locallyBounded_repeatUpKnowledgeStateFunction n body tail rel
    (fun i => ⟨uniformDraw (p i)⟩) ε hbody htail

/-- **Round-by-round knowledge soundness of a loop.** For every `i < n`, let the verifier of round
`i` be round-by-round knowledge sound from the relation `rel i` to `rel (i + 1)`, with the sampler
`draw i` and the errors `ε i`. The relation `rel i` relates the claims at boundary `i` to the
witnesses of type `Wit i`. Let the verifier of the tail be round-by-round knowledge sound from
`rel n` to `relOut`. Then the verifier of the loop is round-by-round knowledge sound from `rel 0`
to `relOut`. At each challenge node, its sampler and its error are those of the round or the tail
that contains the node (`Choreo.repeatNodes`). -/
theorem rbrKnowledgeSoundnessUsing_repeatUp (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (rel : (i : ℕ) → T i × (B i).Data → Wit i → Prop)
    (draw : (i : Fin n) → QueryImpl (challengeSpec oracleRoles (p i)) ProbComp)
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ i : Fin n, (oracleVerifier (body i)).rbrKnowledgeSoundnessUsing (rel i)
      (fun _ _ => rel (i + 1)) (draw i) (ε i))
    (htail : (oracleVerifier tail).rbrKnowledgeSoundnessUsing (rel n) (fun _ _ => relOut)
      drawTail εTail) :
    (oracleVerifier (repeatUp n body tail)).rbrKnowledgeSoundnessUsing (rel 0)
      (fun _ _ => relOut) ⟨repeatNodes n q (fun i => draw i) drawTail⟩
      (repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  choose Fbody hFbody using fun i =>
    ((oracleVerifier (body i)).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp
      (hbody i)
  obtain ⟨Ftail, hFtail⟩ :=
    ((oracleVerifier tail).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp htail
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨repeatUpKnowledgeStateFunction n body tail rel Fbody Ftail,
      locallyBounded_repeatUpKnowledgeStateFunction n body tail rel draw ε hFbody hFtail⟩

/-- **Round-by-round knowledge soundness of a loop with uniform samplers.** If each of the `n`
rounds and the tail are round-by-round knowledge sound with their uniform samplers, the loop is
round-by-round knowledge sound with the uniform sampler of its protocol. The relations are those of
`rbrKnowledgeSoundnessUsing_repeatUp`. -/
theorem rbrKnowledgeSoundness_repeatUp (n : ℕ) {q : OracleProtocolSpec}
    [∀ i : Fin n, HasUniformChallenges (p i)] [HasUniformChallenges q]
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (rel : (i : ℕ) → T i × (B i).Data → Wit i → Prop)
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ i : Fin n, (oracleVerifier (body i)).rbrKnowledgeSoundness (rel i)
      (fun _ _ => rel (i + 1)) (ε i))
    (htail : (oracleVerifier tail).rbrKnowledgeSoundness (rel n) (fun _ _ => relOut) εTail) :
    (oracleVerifier (repeatUp n body tail)).rbrKnowledgeSoundness (rel 0)
      (fun _ _ => relOut)
      (repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  rw [rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_repeatProtocolSpec]
  exact rbrKnowledgeSoundnessUsing_repeatUp n body tail rel (fun i => ⟨uniformDraw (p i)⟩) ε hbody
    htail

end repeatUp

section repeatDown

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type} {Wit : ℕ → Type} {WitOut : Type}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- **The knowledge state function of a loop that counts down.** From state functions `Fbody k`
of the verifiers of the rounds, from `rel (k + 1)` to `rel k`, and a state function `Ftail` of the
verifier of the tail, from `rel 0` to `relOut`, this is the state function of
`repeatDown n body tail` from `rel n` to `relOut`. It recurses as `repeatDown` does: the first
round, the one that runs from `rel (n + 1)` to `rel n`, composes with the state function of the
rest of the loop (`bindKnowledgeStateFunction`). -/
def repeatDownKnowledgeStateFunction : (n : ℕ) → {q : OracleProtocolSpec} →
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)) →
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q) →
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop) →
    (Fbody : ∀ k : Fin n, (oracleVerifier (body k)).KnowledgeStateFunction
      (W := fun _ _ => Wit k) (rel (k + 1)) (fun _ _ => rel k)) →
    (Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel 0)
      (fun _ _ => relOut)) →
    (oracleVerifier (repeatDown n body tail)).KnowledgeStateFunction (W := fun _ _ => WitOut)
      (rel n) (fun _ _ => relOut)
  | 0, _, _, _, _, _, Ftail => Ftail
  | n + 1, _, body, tail, rel, Fbody, Ftail =>
    bindKnowledgeStateFunction _ _ (Fbody (Fin.last n))
      (repeatDownKnowledgeStateFunction n (fun k => body k.castSucc) tail rel
        (fun k => Fbody k.castSucc) Ftail)

/-- **The state function of a loop that counts down is locally bounded** with the samplers and
errors of `Choreo.repeatDownNodes`, if the state functions of the rounds and of the tail are. -/
theorem locallyBounded_repeatDownKnowledgeStateFunction (n : ℕ) {q : OracleProtocolSpec}
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop)
    {Fbody : ∀ k : Fin n, (oracleVerifier (body k)).KnowledgeStateFunction
      (W := fun _ _ => Wit k) (rel (k + 1)) (fun _ _ => rel k)}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel 0)
      (fun _ _ => relOut)}
    (draw : (k : Fin n) → QueryImpl (challengeSpec oracleRoles (p k)) ProbComp)
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k, KnowledgeStateFunction.LocallyBounded (Fbody k) (draw k) (ε k))
    (htail : KnowledgeStateFunction.LocallyBounded Ftail drawTail εTail) :
    KnowledgeStateFunction.LocallyBounded
      (repeatDownKnowledgeStateFunction n body tail rel Fbody Ftail)
      ⟨repeatDownNodes n q (fun k => draw k) drawTail⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  induction n with
  | zero => exact htail
  | succ n ih =>
    exact locallyBounded_bindKnowledgeStateFunction (body (Fin.last n))
      (repeatDown n (fun k => body k.castSucc) tail) (hbody (Fin.last n))
      (ih (fun k => body k.castSucc) (fun k => draw k.castSucc) (fun k => ε k.castSucc)
        fun k => hbody k.castSucc)

/-- **The state function of a loop that counts down is locally bounded with uniform samplers**,
if the state functions of the rounds and of the tail are locally bounded with theirs. -/
theorem locallyBounded_repeatDownKnowledgeStateFunction_uniform (n : ℕ)
    {q : OracleProtocolSpec} [∀ k : Fin n, HasUniformChallenges (p k)] [HasUniformChallenges q]
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop)
    {Fbody : ∀ k : Fin n, (oracleVerifier (body k)).KnowledgeStateFunction
      (W := fun _ _ => Wit k) (rel (k + 1)) (fun _ _ => rel k)}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel 0)
      (fun _ _ => relOut)}
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k, KnowledgeStateFunction.LocallyBounded (Fbody k) ⟨uniformDraw (p k)⟩
      (ε k))
    (htail : KnowledgeStateFunction.LocallyBounded Ftail ⟨uniformDraw q⟩ εTail) :
    KnowledgeStateFunction.LocallyBounded
      (repeatDownKnowledgeStateFunction n body tail rel Fbody Ftail)
      ⟨uniformDraw (repeatDownProtocolSpec p n q)⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  rw [uniformDraw_repeatDownProtocolSpec]
  exact locallyBounded_repeatDownKnowledgeStateFunction n body tail rel
    (fun k => ⟨uniformDraw (p k)⟩) ε hbody htail

/-- **The state function of a loop that counts down is locally bounded with any uniform
sampler**, if the state functions of the rounds and of the tail are locally bounded with any
uniform samplers of their protocols. The evidence `u` may differ from the instance that instance
search builds for the loop. -/
theorem locallyBounded_repeatDownKnowledgeStateFunction_anyUniform (n : ℕ)
    {q : OracleProtocolSpec}
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop)
    {Fbody : ∀ k : Fin n, (oracleVerifier (body k)).KnowledgeStateFunction
      (W := fun _ _ => Wit k) (rel (k + 1)) (fun _ _ => rel k)}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel 0)
      (fun _ _ => relOut)}
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ (k : Fin n) (u : HasUniformChallenges (p k)),
      KnowledgeStateFunction.LocallyBounded (Fbody k) ⟨u.uniform.draw⟩ (ε k))
    (htail : ∀ u : HasUniformChallenges q,
      KnowledgeStateFunction.LocallyBounded Ftail ⟨u.uniform.draw⟩ εTail)
    (u : UniformChallenges (repeatDownProtocolSpec p n q)) :
    KnowledgeStateFunction.LocallyBounded
      (repeatDownKnowledgeStateFunction n body tail rel Fbody Ftail) ⟨u.draw⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  induction n with
  | zero => exact htail ⟨u⟩
  | succ n ih =>
    exact locallyBounded_bindKnowledgeStateFunction_uniform (body (Fin.last n))
      (repeatDown n (fun k => body k.castSucc) tail) (hbody (Fin.last n))
      (fun v => ih (fun k => body k.castSucc) (fun k => ε k.castSucc)
        (fun k => hbody k.castSucc) v.uniform) u

/-- **Round-by-round knowledge soundness of a loop that counts down.** For every `k < n`, let the
verifier of round `k` be round-by-round knowledge sound from the relation `rel (k + 1)` to
`rel k`, with the sampler `draw k` and the errors `ε k`. The relation `rel k` relates the claims
at boundary `k` to the witnesses of type `Wit k`. Let the verifier of the tail be round-by-round
knowledge sound from `rel 0` to `relOut`. Then the verifier of the loop is round-by-round
knowledge sound from `rel n` to `relOut`. At each challenge node, its sampler and its error are
those of the round or the tail that contains the node (`Choreo.repeatDownNodes`). -/
theorem rbrKnowledgeSoundnessUsing_repeatDown (n : ℕ) {q : OracleProtocolSpec}
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop)
    (draw : (k : Fin n) → QueryImpl (challengeSpec oracleRoles (p k)) ProbComp)
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k : Fin n, (oracleVerifier (body k)).rbrKnowledgeSoundnessUsing (rel (k + 1))
      (fun _ _ => rel k) (draw k) (ε k))
    (htail : (oracleVerifier tail).rbrKnowledgeSoundnessUsing (rel 0) (fun _ _ => relOut)
      drawTail εTail) :
    (oracleVerifier (repeatDown n body tail)).rbrKnowledgeSoundnessUsing (rel n)
      (fun _ _ => relOut) ⟨repeatDownNodes n q (fun k => draw k) drawTail⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  choose Fbody hFbody using fun k =>
    ((oracleVerifier (body k)).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp
      (hbody k)
  obtain ⟨Ftail, hFtail⟩ :=
    ((oracleVerifier tail).rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp htail
  exact (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨repeatDownKnowledgeStateFunction n body tail rel Fbody Ftail,
      locallyBounded_repeatDownKnowledgeStateFunction n body tail rel draw ε hFbody hFtail⟩

/-- **Round-by-round knowledge soundness of a loop that counts down, with uniform samplers.** If
each of the `n` rounds and the tail are round-by-round knowledge sound with their uniform
samplers, the loop is round-by-round knowledge sound with the uniform sampler of its protocol. The
relations are those of `rbrKnowledgeSoundnessUsing_repeatDown`. -/
theorem rbrKnowledgeSoundness_repeatDown (n : ℕ) {q : OracleProtocolSpec}
    [∀ k : Fin n, HasUniformChallenges (p k)] [HasUniformChallenges q]
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop)
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k : Fin n, (oracleVerifier (body k)).rbrKnowledgeSoundness (rel (k + 1))
      (fun _ _ => rel k) (ε k))
    (htail : (oracleVerifier tail).rbrKnowledgeSoundness (rel 0) (fun _ _ => relOut) εTail) :
    (oracleVerifier (repeatDown n body tail)).rbrKnowledgeSoundness (rel n)
      (fun _ _ => relOut)
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  rw [rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_repeatDownProtocolSpec]
  exact rbrKnowledgeSoundnessUsing_repeatDown n body tail rel (fun k => ⟨uniformDraw (p k)⟩) ε hbody
    htail

end repeatDown

/-! ### Statement maps and parameters -/

section comap

variable {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
  {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} {ε : ChallengeNode oracleRoles p → ℝ≥0∞}

/-- **Round-by-round knowledge soundness of a script after a statement map.** If the verifier of
`s` is round-by-round knowledge sound from `relIn` to `relOut`, the verifier of `fun x => s (f x)`
is round-by-round knowledge sound with the same sampler and errors. Its relations are `relIn` and
`relOut` at the statement `f x`, with the same input oracle data. -/
theorem rbrKnowledgeSoundnessUsing_comap {StmtIn' : Type}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) (f : StmtIn' → StmtIn)
    {WitIn : StmtIn × In.Data → Type} {W : StmtIn × In.Data → OracleTranscript p → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (h : (oracleVerifier s).rbrKnowledgeSoundnessUsing relIn relOut draw ε) :
    (oracleVerifier fun x => s (f x)).rbrKnowledgeSoundnessUsing
      (fun (x : StmtIn' × In.Data) w => relIn (f x.1, x.2) w)
      (fun (x : StmtIn' × In.Data) tr out w => relOut (f x.1, x.2) tr out w) draw ε :=
  Interactive.rbrKnowledgeSoundnessPrefixDraw_comap (fun _ => ())
    (fun x : StmtIn' × In.Data => (f x.1, x.2))
    fun _ => h

/-- **Round-by-round knowledge soundness of a script that reads a parameter from its input.** Let
`S r` be a script for each parameter `r`, on one protocol `p`. For every `r`, let the verifier of
`S r` be round-by-round knowledge sound from `relIn r` to `relOut r`, with one sampler and one
error for all `r`. The script `fun x => S (param x) x` reads the parameter `param x` from its
input statement and runs `S (param x)`. Its verifier is round-by-round knowledge sound from
`relIn (param x)` to `relOut (param x)` at each input `x`, with the same sampler and errors. -/
theorem rbrKnowledgeSoundnessUsing_param {ρ : Type*}
    (S : ρ → StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) (param : StmtIn → ρ)
    {WitIn : ρ → StmtIn × In.Data → Type} {W : ρ → StmtIn × In.Data → OracleTranscript p → Type}
    {relIn : (r : ρ) → (stmt : StmtIn × In.Data) → WitIn r stmt → Prop}
    {relOut : (r : ρ) → (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output StmtOut Out → W r stmt tr → Prop}
    (h : ∀ r, (oracleVerifier (S r)).rbrKnowledgeSoundnessUsing (relIn r) (relOut r) draw ε) :
    (oracleVerifier fun x => S (param x) x).rbrKnowledgeSoundnessUsing
      (fun (x : StmtIn × In.Data) => relIn (param x.1) x) (fun x => relOut (param x.1) x) draw ε :=
  Interactive.rbrKnowledgeSoundnessPrefixDraw_comap (fun x => param x.1) id h

end comap

/-! ### Knowledge from soundness, for witness `Unit` -/

/-- **Round-by-round knowledge soundness of a script from its round-by-round soundness, for
witness `Unit`.** If the verifier of `s` is round-by-round sound from `inputLanguage` to
`outputLanguage`, it is round-by-round knowledge sound with the same sampler and errors. The input
relation holds at `(stmt, ())` when `stmt ∈ inputLanguage`, and the output relation at `(out, ())`
when `out ∈ outputLanguage`. The extractor returns `()`. -/
theorem rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing {In Out : OracleBundle}
    {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p}
    {inputLanguage : Set (StmtIn × In.Data)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : (oracleVerifier s).rbrSoundnessUsing inputLanguage outputLanguage draw ε) :
    (oracleVerifier s).rbrKnowledgeSoundnessUsing (fun stmt (_ : Unit) => stmt ∈ inputLanguage)
      (fun _ _ out (_ : Unit) => out ∈ outputLanguage) draw ε :=
  OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing h

end Choreo

end Interactive
