/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Prefix
public import ArkLib.Interactive.Security.Soundness

/-!
# Round-by-round soundness

Round-by-round soundness is a property of the verifier. It bounds the cheating probability one
challenge at a time instead of over the whole run. Following [CCHLRRW19] (full version, ePrint
2018/1004, Definition 5.3), a public-coin `V` is round-by-round sound with errors `ε_i` if there
is a state function `State(x, τ)` on inputs and partial transcripts such that, for every
`x ∉ L`:
```text
1. State(x, ∅) is false.
2. If State(x, τ) is false, then for every prover message a,
     Pr_c[ State(x, τ ‖ a ‖ c) is true ]  ≤  ε_i      (c the i-th challenge).
3. If τ is complete and State(x, τ) is false, V rejects τ.
```
A cheating prover must turn a false state true at some challenge, so soundness error is at most
the sum of the `ε_i` (`Implications/RoundByRound.lean`).

## From the paper to the Lean definition

* **Partial transcripts.** A protocol may branch on the prover's messages, so the Lean
  definition indexes positions by a cursor `sp : Cursor.Spine s t` into the protocol `s`, and a
  partial transcript at it is `history : PartialTranscriptAt l sp` (`RoundByRound/Prefix.lean`).
* **The state function.** `StateFunction.toFun sp history stmt` is `State(x, τ)`. Its three
  fields are the three obligations, stated for every input:
  * The empty-transcript condition (`emptyTranscript`): an admissible input whose state at the root
    is true is in the language.
  * The prover-move condition (`proverMove`): a false state stays false after any prover message.
    In the paper this is folded into
    condition 2, where the prover's message comes before the challenge.
  * The full-transcript condition (`fullTranscript`): at a complete transcript with a false state,
    the verifier does not accept.
* **The bound.** `rbrSoundness` asks for one state function that meets condition 2 at every
  receiver cursor and history, for every false input. The challenge `x` is drawn by `sampleAt`
  from the handler `draw`, and the error is `ε` of that challenge node. The paper assumes a
  public-coin protocol, whose challenges are independent and uniform (its Section 5.1). The
  definition here holds relative to any `draw`, and the uniform handler `challengeQueryImpl`
  is the case to compare with the paper.
* **Acceptance.** `accepts stmt tr` is the leaf event. `Verifier.rbrSoundness` and
  `OracleVerifier.rbrSoundness` take it to be `validAcceptance` (`Security/Soundness.lean`) with
  the output language, so condition 3 says the verifier cannot accept with a true output claim.

The bound holds at every partial transcript, so it holds against every prover without an
adversary model. `AdversaryModel.soundness` bounds the probability of the bad event over a
full run.

## References

* [Canetti, R., Chen, Y., Holmgren, J., Lombardi, A., Rothblum, G. N., Rothblum, R. D., and
    Wichs, D., *Fiat-Shamir: from practice to theory*][CCHLRRW19]
-/
@[expose] public section

universe uA vDraw

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)

/-- A state function: a predicate on the input statement at every partial transcript, with
the three obligations of round-by-round soundness. The challenge obligation is in
`rbrSoundness`. -/
structure StateFunction (s : FreeM P Unit) (S : Type)
    (admissible language : S → Prop) (accepts : S → Transcript l s → Prop) where
  /-- `State(x, τ)` at the cursor `sp` with partial transcript `τ`. -/
  toFun : ∀ {t}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → S → Prop
  /-- Empty-transcript condition. An admissible input with a true state is in the language. -/
  emptyTranscript : ∀ stmt, admissible stmt → toFun (.root s) ⟨⟩ stmt → language stmt
  /-- A prover message keeps a false state false. -/
  proverMove : ∀ {a next} (sp : Cursor.Spine s (.liftBind a next)) history stmt,
    owner l a = .sender → ¬ toFun sp history stmt → ∀ x,
      ¬ toFun (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) stmt
  /-- The verifier does not accept a complete transcript with a false state. -/
  fullTranscript : ∀ (sp : Cursor.Spine s (.pure ⟨⟩)) history stmt,
    ¬ toFun sp history stmt → ¬ accepts stmt (PartialTranscriptAt.complete l sp history)

/-- Round-by-round soundness for any role assignment `l`. Some state function `F` satisfies the
challenge bound. Take an admissible false input, a receiver cursor `sp` and a history at it.
Then the challenge drawn from `draw` turns a false `F` true with probability at most
`ε (spineChallenge l sp h)`. -/
def rbrSoundness {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)
    {S : Type} (s : FreeM P Unit)
    (admissible language : S → Prop) (accepts : S → Transcript l s → Prop)
    (draw : QueryImpl (challengeSpec l s) ProbComp) (ε : ChallengeNode l s → ℝ≥0∞) : Prop :=
  ∃ F : StateFunction l s S admissible language accepts,
    ∀ stmt, admissible stmt → ¬ language stmt →
    ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (sp : Cursor.Spine s (.liftBind a next)) (h : owner l a = .receiver)
      (history : PartialTranscriptAt l sp),
      letI : MeasurableSpace (Move l a) := ⊤
      𝒟[sampleAt l draw sp h] {x | ¬ F.toFun sp history stmt ∧
        F.toFun (sp.comp (.down (l.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc l sp history x) stmt} ≤ ε (spineChallenge l sp h)

/-- Round-by-round soundness of a plain verifier: `Interactive.rbrSoundness` for `plainRoles`, with
the admissibility and language of `input`.

The leaf event is `V.validAcceptance`: from some ambient state, the verifier accepts the
completed transcript with an output in the language at its shape path. `draw` draws the
challenges and `impl` answers the verifier's ambient queries. -/
abbrev Verifier.rbrSoundness {ι σ : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type} (V : Verifier ambient s S T)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (input : PromiseRelation S) (output : PromiseRelation.Family (Path s) T)
    (draw : QueryImpl (challengeSpec plainRoles s) ProbComp)
    (ε : ChallengeNode plainRoles s → ℝ≥0∞) : Prop :=
  Interactive.rbrSoundness plainRoles s (input.admissible) (input.language)
    (fun stmt tr => V.validAcceptance impl stmt tr
      ((output tr.path).language)) draw ε

namespace OracleVerifier
variable {ι σ : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}

/-- Round-by-round soundness of an oracle verifier. The input is a pair `(x, d)` with the input
oracle data, and the leaf event is `OracleVerifier.validAcceptance`. -/
abbrev rbrSoundness (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (input : PromiseRelation (S × inputs.Data))
    (output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs))
    (draw : QueryImpl (challengeSpec oracleRoles s) ProbComp)
    (ε : ChallengeNode oracleRoles s → ℝ≥0∞) : Prop :=
  Interactive.rbrSoundness oracleRoles s (input.admissible) (input.language)
    (fun stmt tr => V.validAcceptance impl stmt tr
      ((output tr.path).language)) draw ε

end OracleVerifier

end Interactive
