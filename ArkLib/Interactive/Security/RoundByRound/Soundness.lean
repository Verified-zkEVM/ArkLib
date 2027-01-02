/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.ToPlain
public import ArkLib.Interactive.Security.Soundness

/-!
# Round-by-round soundness

Round-by-round soundness is a property of the verifier. It bounds the cheating probability one
challenge at a time instead of over the whole run. Following [CCHLRRW19] (full version, ePrint
2018/1004, Definition 5.3), a public-coin `V` is round-by-round sound with errors `ε_i` if there
is a state function `State(x, τ)` on inputs and partial transcripts such that:
```text
1. If x ∉ L, then State(x, ∅) is false.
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
  * The empty-transcript condition (`emptyTranscript`): an input whose state at the root
    is true is in the language.
  * The prover-move condition (`proverMove`): a false state stays false after any prover message.
    In the paper this is folded into
    condition 2, where the prover's message comes before the challenge.
  * The full-transcript condition (`fullTranscript`): at a complete transcript with a false state,
    the verifier does not accept.
* **Challenge nodes.** A challenge node (`ChallengeNode`) is a receiver position of the protocol
  tree, identified by its branch path: the branches that the earlier moves select. For
  `plainRoles` and `oracleRoles`, only a public prover message selects a branch, so a challenge
  node is its round together with the earlier public prover messages, and the error cannot depend
  on earlier challenges or on the contents of oracle messages. A public prover message can choose
  the rest of the protocol, so a round number alone does not name a challenge. Under another role
  assignment a receiver move may also select a branch, and the path then records the branch that
  the challenge selects, which may depend on only part of the challenge. The error `ε` takes a
  challenge node where the paper's `ε_i` takes a round.
* **The bound.** `rbrSoundnessUsing` asks for one state function that meets condition 2 at every
  receiver cursor and history, for every input outside the language. The paper asks for
  condition 2 on every input. The two definitions are equivalent: on inputs in the language, a
  state function can be true everywhere, which meets conditions 1 to 3 there. The challenge `x` is
  drawn by `sampleAt` from the handler `draw`, and the error is `ε` of that challenge node.
* **Two forms.** The paper assumes a public-coin protocol, whose challenges are independent and
  uniform (its Section 5.1). `rbrSoundness` is the notion of the paper: each challenge is a fresh
  uniform sample (`challengeQueryImpl`). `rbrSoundnessUsing` holds relative to any challenge draw
  `draw` per challenge node, and `rbrSoundness_iff_using` shows that the headline is this form
  with the uniform draw. `rbrSoundnessUsing_of_evalDistEq` shows that `rbrSoundnessUsing` depends
  only on the distribution of the draw at each node.
* **Acceptance.** `accepts stmt tr` is the leaf event. `Verifier.rbrSoundness`,
  `OracleVerifier.rbrSoundness` and their `Using` forms take it to be `validAcceptance`
  (`Security/Soundness.lean`) with the output language, so condition 3 says the verifier cannot
  accept with a true output claim. `Verifier.rbrSoundnessUsing` requires a nonempty ambient state
  type. With an empty state type `validAcceptance` never holds, and condition 3 would hold for
  every verifier. The oracle verifier's decision queries no oracle, so
  `OracleVerifier.validAcceptance` has no state.
* **Oracle verifiers.** `OracleVerifier.rbrSoundnessUsing` is `Verifier.rbrSoundnessUsing` of the
  plain verifier `V.toPlain` (`Oracle/ToPlain.lean`). Each plain challenge node draws and has the
  error of its erased node. `OracleProtocolSpec.rbrSoundnessUsing_toPlain_iff` shows that the
  conditions on the two protocols are the same, through the match of partial transcripts in
  `RoundByRound/ToPlain.lean`, and `OracleVerifier.rbrSoundnessUsing_iff` restates the oracle
  notion over the partial transcripts of the oracle protocol. `OracleVerifier.rbrSoundness` fixes
  the uniform draw.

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

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- A state function: a predicate on the input statement at every partial transcript, with
the three obligations of round-by-round soundness. The challenge obligation is in
`rbrSoundnessUsing`. -/
structure StateFunction (protocol : FreeM P Unit) (StmtIn : Type)
    (language : Set StmtIn) (accepts : StmtIn → Generic.Transcript roles protocol →
      Prop) where
  /-- `State(x, τ)` at the cursor `pathPrefix` with partial transcript `τ`. -/
  toFun : ∀ {t}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles pathPrefix →
    StmtIn → Prop
  /-- Empty-transcript condition. An input with a true state is in the language. -/
  emptyTranscript : ∀ stmt, toFun (.root protocol) ⟨⟩ stmt → stmt ∈ language
  /-- A prover message keeps a false state false. -/
  proverMove : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)) history stmt,
    owner roles a = .sender → ¬ toFun pathPrefix history stmt → ∀ x,
      ¬ toFun (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) stmt
  /-- The verifier does not accept a complete transcript with a false state. -/
  fullTranscript : ∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) history stmt,
    ¬ toFun pathPrefix history stmt → ¬ accepts stmt (PartialTranscriptAt.complete roles pathPrefix
      history)

/-- Round-by-round soundness for any role assignment `roles`, with the challenge draw `draw` and one
error per challenge node. Some state function `F` satisfies the challenge bound. Take
`stmt ∉ language`, a receiver cursor `pathPrefix` and a history at it. Then the challenge drawn
from `draw` turns a false `F` true with probability at most
`ε (spineChallenge roles pathPrefix h)`. -/
def rbrSoundnessUsing {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} (protocol : FreeM P Unit)
    (language : Set StmtIn) (accepts : StmtIn → Generic.Transcript roles protocol → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) (ε : ChallengeNode roles protocol →
      ℝ≥0∞) : Prop :=
  ∃ F : StateFunction roles protocol StmtIn language accepts,
    ∀ stmt ∉ language,
    ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      Pr{let challenge ← sampleAt roles draw pathPrefix h}[
        ¬ F.toFun pathPrefix history stmt ∧
        F.toFun (pathPrefix.comp (.down (roles.toFunB a challenge) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history challenge) stmt] ≤
        ε (spineChallenge roles pathPrefix h)

/-- **Round-by-round soundness** with fresh uniform challenges (`challengeQueryImpl`) and one error
per challenge node. This is the round-by-round soundness of the paper that the module docstring
cites, for a public-coin protocol, with errors indexed by challenge nodes instead of rounds. A
challenge node is a receiver position of the protocol tree, identified by the branches that lead
to it (`ChallengeNode`). For `plainRoles` and `oracleRoles` it is the round together with the
earlier public prover messages. Under a role assignment in which a receiver move selects a branch,
it also records the branch that the earlier challenge selects. -/
abbrev rbrSoundness {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} (protocol : FreeM P Unit)
    [∀ c, SampleableType (challengeSpec roles protocol c)]
    (language : Set StmtIn) (accepts : StmtIn → Generic.Transcript roles protocol → Prop)
    (ε : ChallengeNode roles protocol → ℝ≥0∞) : Prop :=
  rbrSoundnessUsing roles protocol language accepts (challengeQueryImpl roles protocol) ε

/-- Round-by-round soundness is `rbrSoundnessUsing` with the uniform draw `challengeQueryImpl`. -/
theorem rbrSoundness_iff_using {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} (protocol : FreeM P Unit)
    [∀ c, SampleableType (challengeSpec roles protocol c)]
    (language : Set StmtIn) (accepts : StmtIn → Generic.Transcript roles protocol → Prop)
    (ε : ChallengeNode roles protocol → ℝ≥0∞) :
    rbrSoundness roles protocol language accepts ε ↔
      rbrSoundnessUsing roles protocol language accepts (challengeQueryImpl roles protocol) ε :=
  Iff.rfl

/-- Round-by-round soundness of a plain verifier with the challenge draw `draw`:
`Interactive.rbrSoundnessUsing` for `plainRoles`, with the input language `inputLanguage`.

The leaf event is `V.validAcceptance`: from some ambient state, the verifier accepts the
completed transcript with an output in `outputLanguage`. `draw` draws the
challenges and `world.impl` answers ambient queries. The type `world.State` must be nonempty.
With no state the verifier could never accept, and every verifier would be round-by-round sound
with error `0`. -/
abbrev Verifier.rbrSoundnessUsing {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : ProtocolSpec}
    {StmtOut : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) : Prop :=
  Interactive.rbrSoundnessUsing plainRoles protocol inputLanguage
    (fun stmt transcript => V.validAcceptance world stmt transcript outputLanguage) draw ε

/-- **Round-by-round soundness of a plain verifier**, with fresh uniform challenges
(`challengeQueryImpl`) and one error per challenge node. It is `Verifier.rbrSoundnessUsing` with
the uniform draw (`Verifier.rbrSoundness_iff_using`). -/
abbrev Verifier.rbrSoundness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) : Prop :=
  V.rbrSoundnessUsing world (challengeQueryImpl plainRoles protocol)
    inputLanguage outputLanguage ε

/-- Round-by-round soundness of a plain verifier is `Verifier.rbrSoundnessUsing` with the uniform
draw `challengeQueryImpl`. -/
theorem Verifier.rbrSoundness_iff_using {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    V.rbrSoundness world inputLanguage outputLanguage ε ↔
      V.rbrSoundnessUsing world
        (challengeQueryImpl plainRoles protocol) inputLanguage outputLanguage ε :=
  Iff.rfl

/-- Round-by-round soundness of an oracle protocol is round-by-round soundness of its plain
protocol, with the same leaf event and the same per-node errors. The plain draw at a challenge
node is the oracle draw at its erased node (`plainDrawImpl`), and so is its error. -/
theorem OracleProtocolSpec.rbrSoundnessUsing_toPlain_iff {StmtIn : Type}
    (protocol : OracleProtocolSpec)
    (language : Set StmtIn) (accepts : StmtIn → OracleTranscript protocol → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    rbrSoundnessUsing plainRoles protocol.toPlain language
        (fun stmt transcript => accepts stmt (protocol.ofPlainTranscript transcript))
        (protocol.plainDrawImpl draw) (fun c => ε c.erase) ↔
      rbrSoundnessUsing oracleRoles protocol language accepts draw ε := by
  open OracleProtocolSpec in
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨{ toFun := fun pathPrefix history stmt =>
                F.toFun (prefixToPlain pathPrefix history).1 (prefixToPlain pathPrefix history).2
                  stmt
              emptyTranscript := F.emptyTranscript
              proverMove := ?_
              fullTranscript := ?_ }, ?_⟩
    · intro a next pathPrefix history stmt hsender hfalse x
      cases a with
      | message X =>
        rw [prefixToPlain_snoc_message]
        exact F.proverMove _ _ stmt rfl hfalse x
      | oracle X I =>
        rw [prefixToPlain_snoc_oracle]
        exact F.proverMove _ _ stmt rfl hfalse x
      | challenge C => cases hsender
    · intro pathPrefix history stmt hfalse hacc
      refine F.fullTranscript _ _ stmt hfalse ?_
      rwa [ofPlainTranscript_complete_prefixToPlain]
    · intro stmt hstmt a next pathPrefix hreceiver history
      cases a with
      | challenge C =>
        have bound := hF stmt hstmt _ _ (prefixToPlain pathPrefix history).1 rfl
          (prefixToPlain pathPrefix history).2
        rw [← sampleAt_prefixToPlain draw pathPrefix history rfl hreceiver,
          ← erase_spineChallenge_prefixToPlain pathPrefix history rfl hreceiver]
        refine le_of_eq_of_le (prEvent_congr _ _ _ fun challenge => ?_) bound
        dsimp only
        rw [prefixToPlain_snoc_challenge]
        exact Iff.rfl
      | message X => cases hreceiver
      | oracle X I => cases hreceiver
  · rintro ⟨F, hF⟩
    -- The oracle state at the oracle prefix with the same moves.
    have back : ∀ {t : OracleProtocolSpec} (pathPrefix : Cursor.Spine protocol t)
        (history : PartialTranscriptAt oracleRoles pathPrefix) stmt,
        F.toFun (prefixOfPlain protocol (prefixToPlain pathPrefix history).1
            (prefixToPlain pathPrefix history).2).2.1
          (prefixOfPlain protocol (prefixToPlain pathPrefix history).1
            (prefixToPlain pathPrefix history).2).2.2 stmt ↔
          F.toFun pathPrefix history stmt := by
      intro t pathPrefix history stmt
      rw [prefixOfPlain_prefixToPlain]
    refine ⟨{ toFun := fun pathPrefix history stmt =>
                F.toFun (prefixOfPlain protocol pathPrefix history).2.1
                  (prefixOfPlain protocol pathPrefix history).2.2 stmt
              emptyTranscript := fun stmt htrue =>
                F.emptyTranscript stmt ((back (.root protocol) ⟨⟩ stmt).1 htrue)
              proverMove := ?_
              fullTranscript := ?_ }, ?_⟩
    · intro a' next' pathPrefix' history' stmt hsender hfalse x
      obtain ⟨t, pathPrefix, history, e⟩ := exists_prefixToPlain protocol pathPrefix' history'
      rcases t with _ | ⟨a, next⟩
      · cases e
      cases a with
      | message X =>
        cases e
        have step := congrArg (fun rest => F.toFun (prefixOfPlain protocol rest.1 rest.2).2.1
          (prefixOfPlain protocol rest.1 rest.2).2.2 stmt)
          (prefixToPlain_snoc_message pathPrefix history x)
        exact fun htrue => F.proverMove pathPrefix history stmt rfl ((back _ _ _).not.1 hfalse) x
          ((back _ _ _).1 (step.mpr htrue))
      | oracle X I =>
        cases e
        have step := congrArg (fun rest => F.toFun (prefixOfPlain protocol rest.1 rest.2).2.1
          (prefixOfPlain protocol rest.1 rest.2).2.2 stmt)
          (prefixToPlain_snoc_oracle pathPrefix history x)
        exact fun htrue => F.proverMove pathPrefix history stmt rfl ((back _ _ _).not.1 hfalse) x
          ((back _ _ _).1 (step.mpr htrue))
      | challenge C =>
        cases e
        cases hsender
    · intro pathPrefix' history' stmt hfalse hacc
      obtain ⟨t, pathPrefix, history, e⟩ := exists_prefixToPlain protocol pathPrefix' history'
      rcases t with ⟨⟨⟩⟩ | ⟨a, next⟩
      · cases e
        refine F.fullTranscript pathPrefix history stmt ((back _ _ _).not.1 hfalse) ?_
        rwa [← ofPlainTranscript_complete_prefixToPlain]
      · cases a <;> cases e
    · intro stmt hstmt a' next' pathPrefix' hreceiver history'
      obtain ⟨t, pathPrefix, history, e⟩ := exists_prefixToPlain protocol pathPrefix' history'
      rcases t with _ | ⟨a, next⟩
      · cases e
      cases a with
      | challenge C =>
        cases e
        rw [sampleAt_prefixToPlain draw pathPrefix history _ rfl]
        refine le_of_eq_of_le (prEvent_congr _ _ _ fun challenge => ?_)
          ((hF stmt hstmt _ _ pathPrefix rfl history).trans_eq
            (congrArg ε (erase_spineChallenge_prefixToPlain pathPrefix history _ rfl).symm))
        have step := congrArg (fun rest => F.toFun (prefixOfPlain protocol rest.1 rest.2).2.1
          (prefixOfPlain protocol rest.1 rest.2).2.2 stmt)
          (prefixToPlain_snoc_challenge pathPrefix history challenge)
        exact and_congr (back _ _ _).not ((Iff.of_eq step).symm.trans (back _ _ _))
      | message X => cases e; cases hreceiver
      | oracle X I => cases e; cases hreceiver

/-- Round-by-round soundness depends only on the distribution of the challenge at each node. -/
theorem rbrSoundnessUsing_of_evalDistEq {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {StmtIn : Type} {protocol : FreeM P Unit} {language : Set StmtIn}
    {accepts : StmtIn → Generic.Transcript roles protocol → Prop}
    {draw draw' : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞} (hdraw : ∀ c, draw c =ᵈ draw' c)
    (h : rbrSoundnessUsing roles protocol language accepts draw ε) :
    rbrSoundnessUsing roles protocol language accepts draw' ε := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun stmt hstmt a next pathPrefix hrec history => ?_⟩
  rw [← prEvent_eq_of_evalDistEq (sampleAt_evalDistEq hdraw pathPrefix hrec)]
  exact hF stmt hstmt a next pathPrefix hrec history

namespace OracleVerifier
variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Round-by-round soundness of an oracle verifier with the challenge draw `draw`:
`Verifier.rbrSoundnessUsing` of the plain verifier `V.toPlain`. The plain verifier queries no
oracle, so its empty spec is answered by `QueryImpl.empty` with the state type `Unit`. The plain
challenge draw at a node is `draw` at its erased node (`plainDrawImpl`), and so is its error.
`rbrSoundnessUsing_iff` states the same property over the partial transcripts of `protocol`, with
the leaf event `OracleVerifier.validAcceptance`. -/
abbrev rbrSoundnessUsing
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) : Prop :=
  V.toPlain.rbrSoundnessUsing (StatefulOracle.mk Unit (pure ()) QueryImpl.empty)
    (protocol.plainDrawImpl draw) inputLanguage outputLanguage (fun c => ε c.erase)

/-- Round-by-round soundness of an oracle verifier over the partial transcripts of its own
protocol. The input is a pair `(x, d)` with the input oracle data, and the leaf event is
`OracleVerifier.validAcceptance`. -/
theorem rbrSoundnessUsing_iff
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrSoundnessUsing draw inputLanguage outputLanguage ε ↔
      Interactive.rbrSoundnessUsing oracleRoles protocol inputLanguage
        (fun stmt transcript => V.validAcceptance stmt transcript outputLanguage) draw ε := by
  rw [← OracleProtocolSpec.rbrSoundnessUsing_toPlain_iff]
  have leaf : (fun stmt transcript =>
      V.toPlain.validAcceptanceWithImpl (σ := Unit) QueryImpl.empty
        stmt transcript outputLanguage) =
      fun stmt transcript =>
        V.validAcceptance stmt (protocol.ofPlainTranscript transcript) outputLanguage := by
    funext stmt transcript
    rw [← toPlain_validAcceptance_iff (σ := Unit) V QueryImpl.empty,
      OracleProtocolSpec.toPlainTranscript_ofPlainTranscript]
  simp only [rbrSoundnessUsing, Verifier.rbrSoundnessUsing,
    Verifier.validAcceptance, leaf]

/-- **Round-by-round soundness of an oracle verifier**, with fresh uniform challenges
(`challengeQueryImpl`) and one error per challenge node of the oracle protocol. It is
`OracleVerifier.rbrSoundnessUsing` with the uniform draw (`rbrSoundness_iff_using`). -/
abbrev rbrSoundness [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) : Prop :=
  V.rbrSoundnessUsing (challengeQueryImpl oracleRoles protocol)
    inputLanguage outputLanguage ε

/-- Round-by-round soundness of an oracle verifier is `OracleVerifier.rbrSoundnessUsing` with the
uniform draw `challengeQueryImpl`. -/
theorem rbrSoundness_iff_using [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrSoundness inputLanguage outputLanguage ε ↔
      V.rbrSoundnessUsing
        (challengeQueryImpl oracleRoles protocol) inputLanguage outputLanguage ε :=
  Iff.rfl

end OracleVerifier

end Interactive
