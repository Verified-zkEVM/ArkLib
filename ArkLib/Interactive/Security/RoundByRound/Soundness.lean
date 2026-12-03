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

* **Partial transcripts.** A protocol may branch on the prover's messages, so the Lean definition
  indexes positions by a cursor `pathPrefix : Cursor.Spine protocol t` into the protocol
  `protocol`, and a partial transcript at it is `history : PartialTranscriptAt roles pathPrefix`
  (`RoundByRound/Prefix.lean`).
* **The state function.** `StateFunction.toFun pathPrefix history stmt` is `State(x, τ)`. Its three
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

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- A state function: a predicate on the input statement at every partial transcript, with
the three obligations of round-by-round soundness. The challenge obligation is in
`rbrSoundness`. -/
structure StateFunction (protocol : FreeM P Unit) (StmtIn : Type)
    (admissible language : StmtIn → Prop) (accepts : StmtIn → Transcript roles protocol →
      Prop) where
  /-- `State(x, τ)` at the cursor `pathPrefix` with partial transcript `τ`. -/
  toFun : ∀ {t}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles pathPrefix →
    StmtIn → Prop
  /-- Empty-transcript condition. An admissible input with a true state is in the language. -/
  emptyTranscript : ∀ stmt, admissible stmt → toFun (.root protocol) ⟨⟩ stmt → language stmt
  /-- A prover message keeps a false state false. -/
  proverMove : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)) history stmt,
    owner roles a = .sender → ¬ toFun pathPrefix history stmt → ∀ x,
      ¬ toFun (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) stmt
  /-- The verifier does not accept a complete transcript with a false state. -/
  fullTranscript : ∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) history stmt,
    ¬ toFun pathPrefix history stmt → ¬ accepts stmt (PartialTranscriptAt.complete roles pathPrefix
      history)

/-- Round-by-round soundness for any role assignment `roles`. Some state function `F` satisfies the
challenge bound. Take an admissible false input, a receiver cursor `pathPrefix` and a history at
it. Then the challenge drawn from `draw` turns a false `F` true with probability at most
`ε (spineChallenge roles pathPrefix h)`. -/
def rbrSoundness {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} (protocol : FreeM P Unit)
    (admissible language : StmtIn → Prop) (accepts : StmtIn → Transcript roles protocol → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) (ε : ChallengeNode roles protocol →
      ℝ≥0∞) : Prop :=
  ∃ F : StateFunction roles protocol StmtIn admissible language accepts,
    ∀ stmt, admissible stmt → ¬ language stmt →
    ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      letI : MeasurableSpace (Move roles a) := ⊤
      𝒟[sampleAt roles draw pathPrefix h] {x | ¬ F.toFun pathPrefix history stmt ∧
        F.toFun (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history x) stmt} ≤ ε (spineChallenge roles
            pathPrefix h)

/-- Round-by-round soundness of a plain verifier: `Interactive.rbrSoundness` for `plainRoles`, with
the admissibility and language of `input`.

The leaf event is `V.validAcceptance`: from some ambient state, the verifier accepts the
completed transcript with an output in the language at its shape path. `draw` draws the
challenges and `impl` answers the verifier's ambient queries. -/
abbrev Verifier.rbrSoundness {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol :
    Protocol}
    {StmtOut : Path protocol → Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) : Prop :=
  Interactive.rbrSoundness plainRoles protocol (inputRelation.admissible) (inputRelation.language)
    (fun stmt tr => V.validAcceptance impl stmt tr
      ((outputRelation tr.path).language)) draw ε

namespace OracleVerifier
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Round-by-round soundness of an oracle verifier. The input is a pair `(x, d)` with the input
oracle data, and the leaf event is `OracleVerifier.validAcceptance`. -/
abbrev rbrSoundness (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (inputRelation : PromiseRelation (StmtIn × inputOracles.Data))
    (outputRelation : PromiseRelation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) : Prop :=
  Interactive.rbrSoundness oracleRoles protocol (inputRelation.admissible) (inputRelation.language)
    (fun stmt tr => V.validAcceptance impl stmt tr
      ((outputRelation tr.path).language)) draw ε

end OracleVerifier

end Interactive
