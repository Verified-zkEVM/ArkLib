/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: restated for knowledge state functions on protocol trees, with no component
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Typed/Component.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Typed/SampleChallenge.lean
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.Extraction

/-!
# Challenge bounds that every knowledge state function obeys

Round-by-round knowledge soundness asks for a knowledge state function whose bad challenges are
unlikely at every receiver prefix (`KnowledgeStateFunction.BoundedAtPrefixDraw`). This file proves
three consequences that hold for every such function, whatever its witness types and backward maps.

* **Larger errors.** A bound at the errors `ε` is a bound at any errors `ε'` with `ε ≤ ε'` at
  every prefix, for the same state function.
* **Transcripts without challenges.** Only prover moves lie on a transcript with no challenge node,
  and a prover move keeps a true state true at the extracted witness. So a valid output on such a
  transcript extracts to a valid input witness. A statement with no input witness that has a
  valid output on such a transcript therefore admits no knowledge state function, and no
  round-by-round knowledge soundness at any draw or error.
* **Escapes at the first challenge.** Let the first move be a challenge, and let the statement
  have no input witness. Call a first challenge `ch` an *escape* when some continuation of `ch`
  with no further challenge has a valid output. An escape is a bad challenge for every state
  function, so the error at the first challenge is at least the probability of drawing an escape.
  When every first challenge is an escape, the error is at least `1`.

A transcript `tr` has no challenge node when `challengeNodesOn roles _ tr.path = ∅`.

## Main statements

* `KnowledgeStateFunction.BoundedAtPrefixDraw.mono`,
  `KnowledgeStateFunction.LocallyBoundedPrefixDraw.mono`,
  `KnowledgeStateFunction.LocallyBounded.mono`, `rbrKnowledgeSoundnessPrefixDraw_mono`,
  `rbrKnowledgeSoundnessUsing_mono`, `OracleVerifier.rbrKnowledgeSoundnessUsing_mono`: a bound at
  errors `ε` is a bound at pointwise larger errors.
* `KnowledgeStateFunction.not_badChallengeFrom_of_noChallenge`: a remaining transcript with no
  challenge node has no bad challenge.
* `KnowledgeStateFunction.toFun_extractFrom_of_noChallenge`: a valid output makes the state true,
  at the extracted witness, at every cursor whose remaining transcript has no challenge node.
* `KnowledgeStateFunction.exists_extractAlong_of_noChallenge`: a valid output on a transcript with
  no challenge node extracts to a valid input witness.
* `isEmpty_knowledgeStateFunction_of_noChallenge`,
  `not_rbrKnowledgeSoundnessPrefixDraw_of_noChallenge`,
  `OracleVerifier.not_rbrKnowledgeSoundnessUsing_of_noChallenge`: a statement with no input witness
  and a valid output on a transcript with no challenge node rules out every knowledge state
  function.
* `KnowledgeStateFunction.escape_mem_badChallenge`: an escape is a bad challenge at the root.
* `KnowledgeStateFunction.BoundedAtPrefixDraw.prEvent_escape_le`,
  `prEvent_escape_le_of_rbrKnowledgeSoundnessUsing`: the error at the first challenge bounds
  the probability of an escape.
* `KnowledgeStateFunction.BoundedAtPrefixDraw.one_le_of_escape`,
  `one_le_of_rbrKnowledgeSoundnessUsing_of_escape`: when every first challenge is an escape,
  the error at the first challenge is at least `1`.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### Larger errors -/

namespace KnowledgeStateFunction

section mono

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly} {StmtIn : Type}
  {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}

/-- A state function bounded at the errors `ε` for the statement `stmt` is bounded at any errors
`ε'` that are at least `ε` at every receiver prefix and history. -/
theorem BoundedAtPrefixDraw.mono {draw : PrefixDraw roles ProbComp protocol}
    {ε ε' : PrefixError roles protocol} {stmt : StmtIn} (h : F.BoundedAtPrefixDraw draw ε stmt)
    (hε : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (ho : owner roles a = .receiver) (history : PartialTranscriptAt roles pathPrefix),
      ε pathPrefix ho history ≤ ε' pathPrefix ho history) :
    F.BoundedAtPrefixDraw draw ε' stmt := by
  intro a next pathPrefix ho history
  exact (h a next pathPrefix ho history).trans (hε pathPrefix ho history)

/-- A state function locally bounded at the errors `ε` is locally bounded at any errors `ε'` that
are at least `ε` at every receiver prefix and history. -/
theorem LocallyBoundedPrefixDraw.mono {draw : PrefixDraw roles ProbComp protocol}
    {ε ε' : PrefixError roles protocol} (h : F.LocallyBoundedPrefixDraw draw ε)
    (hε : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (ho : owner roles a = .receiver) (history : PartialTranscriptAt roles pathPrefix),
      ε pathPrefix ho history ≤ ε' pathPrefix ho history) :
    F.LocallyBoundedPrefixDraw draw ε' := by
  exact fun stmt => (h stmt).mono hε

/-- A state function locally bounded at the node errors `ε` is locally bounded at any node errors
`ε'` with `ε c ≤ ε' c` at every challenge node `c`. -/
theorem LocallyBounded.mono {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε ε' : ChallengeNode roles protocol → ℝ≥0∞} (h : F.LocallyBounded draw ε)
    (hε : ∀ c, ε c ≤ ε' c) :
    F.LocallyBounded draw ε' := by
  exact LocallyBoundedPrefixDraw.mono h fun pathPrefix ho _ => hε
    (spineChallenge roles pathPrefix ho)

end mono

end KnowledgeStateFunction

section mono

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly} {StmtIn : Type}
  {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

/-- **Round-by-round knowledge soundness at larger errors.** Round-by-round knowledge soundness at
the errors `ε` gives it at any errors `ε'` that are at least `ε` at every receiver prefix and
history, with the same knowledge state function. -/
theorem rbrKnowledgeSoundnessPrefixDraw_mono {draw : PrefixDraw roles ProbComp protocol}
    {ε ε' : PrefixError roles protocol}
    (h : rbrKnowledgeSoundnessPrefixDraw roles protocol relIn validOutput draw ε)
    (hε : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (ho : owner roles a = .receiver) (history : PartialTranscriptAt roles pathPrefix),
      ε pathPrefix ho history ≤ ε' pathPrefix ho history) :
    rbrKnowledgeSoundnessPrefixDraw roles protocol relIn validOutput draw ε' := by
  obtain ⟨F, hF⟩ := (rbrKnowledgeSoundnessPrefixDraw_iff_exists_locallyBoundedPrefixDraw roles).mp h
  exact ⟨F, hF.mono hε⟩

/-- **Round-by-round knowledge soundness at larger node errors.** Round-by-round knowledge
soundness at the node errors `ε` gives it at any node errors `ε'` with `ε c ≤ ε' c` at every
challenge node `c`. -/
theorem rbrKnowledgeSoundnessUsing_mono
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε ε' : ChallengeNode roles protocol → ℝ≥0∞}
    (h : rbrKnowledgeSoundnessUsing roles protocol relIn validOutput draw ε)
    (hε : ∀ c, ε c ≤ ε' c) :
    rbrKnowledgeSoundnessUsing roles protocol relIn validOutput draw ε' := by
  exact rbrKnowledgeSoundnessPrefixDraw_mono h fun pathPrefix ho _ => hε
    (spineChallenge roles pathPrefix ho)

end mono

/-- **Round-by-round knowledge soundness of an oracle verifier at larger node errors.** It holds
at any node errors `ε'` with `ε c ≤ ε' c` at every challenge node `c` once it holds at `ε`. -/
theorem OracleVerifier.rbrKnowledgeSoundnessUsing_mono {StmtIn StmtOut : Type}
    {protocol : OracleProtocolSpec} {inputOracles outputOracles : OracleBundle}
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε ε' : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε) (hε : ∀ c, ε c ≤ ε' c) :
    V.rbrKnowledgeSoundnessUsing relIn relOut draw ε' := by
  rw [V.rbrKnowledgeSoundnessUsing_iff] at h ⊢
  exact Interactive.rbrKnowledgeSoundnessUsing_mono h hε

/-! ### Transcripts without challenges -/

namespace KnowledgeStateFunction

section noChallenge

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {StmtIn : Type}
  {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)

/-- A remaining transcript `tr` below a cursor with no challenge node on it has no bad challenge,
for any output witness: every move on it is the prover's. -/
theorem not_badChallengeFrom_of_noChallenge (stmt : StmtIn) {t : FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol t) (history : PartialTranscriptAt roles pathPrefix)
    (tr : Generic.Transcript roles t)
    (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr))
    (hno : challengeNodesOn roles t tr.path = ∅) :
    ¬ F.BadChallengeFrom stmt pathPrefix history tr w := by
  induction t using FreeM.rec with
  | pure _ => exact id
  | liftBind a next ih =>
    obtain ⟨x, tr⟩ := tr
    have hc : (challengeNodesOn roles (.liftBind a next)
        ⟨roles.toFunB a x, Generic.Transcript.path tr⟩).card = 0 :=
      Finset.card_eq_zero.mpr hno
    cases ho : owner roles a with
    | sender =>
      rw [card_challengeNodesOn_sender ho] at hc
      rintro (⟨hr, _⟩ | rest)
      · cases ho.symm.trans hr
      · exact ih _ _ (PartialTranscriptAt.snoc roles pathPrefix history x) tr w
          (Finset.card_eq_zero.mp hc) rest
    | receiver =>
      rw [card_challengeNodesOn_receiver ho] at hc
      exact (Nat.succ_ne_zero _ hc).elim

/-- **A valid output on a remaining transcript with no challenge makes the state true.** Let the
remaining transcript `tr` below the cursor `pathPrefix` have no challenge node, and let the output
witness `w` be valid on the transcript that `tr` completes. Then the state at the cursor is true at
the witness that backward extraction computes from `w`. -/
theorem toFun_extractFrom_of_noChallenge (stmt : StmtIn) {t : FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol t) (history : PartialTranscriptAt roles pathPrefix)
    (tr : Generic.Transcript roles t)
    (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr))
    (hv : validOutput stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr) w)
    (hno : challengeNodesOn roles t tr.path = ∅) :
    F.toFun stmt pathPrefix history (F.extractFrom stmt pathPrefix history tr w) := by
  exact (F.state_or_badChallengeFrom stmt pathPrefix history tr w hv).resolve_right
    (F.not_badChallengeFrom_of_noChallenge stmt pathPrefix history tr w hno)

/-- **A valid output on a transcript with no challenge extracts to a valid input witness.** If
the complete transcript `tr` has no challenge node and the output witness `w` is valid on it,
then backward extraction along `tr` returns an input witness in the input relation. -/
theorem exists_extractAlong_of_noChallenge (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (w : W stmt tr) (hv : validOutput stmt tr w)
    (hno : challengeNodesOn roles protocol tr.path = ∅) :
    ∃ wit ∈ F.extractAlong stmt tr w, relIn stmt wit := by
  by_contra hf
  have bad := F.extraction_failure_implies_badChallengeAlong stmt tr w hv
    fun wit hw hrel => hf ⟨wit, hw, hrel⟩
  exact F.not_badChallengeFrom_of_noChallenge stmt (.root _) ⟨⟩ tr _ hno bad

end noChallenge

end KnowledgeStateFunction

section noChallenge

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {StmtIn : Type}
  {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

/-- **No knowledge state function reaches a valid output without a witness and a challenge.**
Let the statement `stmt` have no input witness, and let some transcript `tr` with no challenge
node have a valid output witness `w`. Then there is no knowledge state function from `relIn` to
`validOutput`. -/
theorem isEmpty_knowledgeStateFunction_of_noChallenge (stmt : StmtIn)
    (hin : ∀ wit, ¬ relIn stmt wit) (tr : Generic.Transcript roles protocol) (w : W stmt tr)
    (hv : validOutput stmt tr w) (hno : challengeNodesOn roles protocol tr.path = ∅) :
    IsEmpty (KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨wit, _, hrel⟩ := F.exists_extractAlong_of_noChallenge stmt tr w hv hno
  exact hin wit hrel

/-- **No round-by-round knowledge soundness at any error.** Let the statement `stmt` have no input
witness, and let some transcript `tr` with no challenge node have a valid output witness `w`.
Then the protocol is not round-by-round knowledge sound from `relIn` to `validOutput`, for every
draw and every error. -/
theorem not_rbrKnowledgeSoundnessPrefixDraw_of_noChallenge
    {draw : PrefixDraw roles ProbComp protocol}
    {ε : PrefixError roles protocol} (stmt : StmtIn) (hin : ∀ wit, ¬ relIn stmt wit)
    (tr : Generic.Transcript roles protocol) (w : W stmt tr) (hv : validOutput stmt tr w)
    (hno : challengeNodesOn roles protocol tr.path = ∅) :
    ¬ rbrKnowledgeSoundnessPrefixDraw roles protocol relIn validOutput draw ε := by
  rintro ⟨F, _⟩
  exact (isEmpty_knowledgeStateFunction_of_noChallenge stmt hin tr w hv hno).false F

end noChallenge

/-- **No round-by-round knowledge soundness of an oracle verifier at any error.** Let the input
`stmt` (statement and input oracle data) have no input witness, and let the verifier `V` accept
some oracle transcript `tr` with no challenge node, with an output `out` related to an output
witness `w` by `relOut`. Then `V` is not round-by-round knowledge sound from `relIn` to `relOut`,
for every node draw and every node error. -/
theorem OracleVerifier.not_rbrKnowledgeSoundnessUsing_of_noChallenge {StmtIn StmtOut : Type}
    {protocol : OracleProtocolSpec} {inputOracles outputOracles : OracleBundle}
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (stmt : StmtIn × inputOracles.Data) (hin : ∀ wit, ¬ relIn stmt wit)
    (tr : OracleTranscript protocol) (w : W stmt tr)
    (hacc : V.validAcceptance stmt tr {out | relOut stmt tr out w})
    (hno : challengeNodesOn oracleRoles protocol tr.path = ∅) :
    ¬ V.rbrKnowledgeSoundnessUsing relIn relOut draw ε := by
  rw [V.rbrKnowledgeSoundnessUsing_iff]
  exact not_rbrKnowledgeSoundnessPrefixDraw_of_noChallenge stmt hin tr w hacc hno

/-! ### Escapes at the first challenge -/

namespace KnowledgeStateFunction

section escape

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {StmtIn : Type}
  {a : P.A} {next : P.B a → FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
    W stmt tr → Prop}
  (F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput)

/-- **An escape is a bad challenge.** Let the statement `stmt` have no input witness. If the first
move `ch` has a continuation `tr` with no challenge node and a valid output witness, then `ch` is a
bad challenge of `F` at the root. -/
theorem escape_mem_badChallenge (stmt : StmtIn) (hin : ∀ wit, ¬ relIn stmt wit)
    (ch : Move roles a) (tr : Generic.Transcript roles (next (roles.toFunB a ch)))
    (w : W stmt ⟨ch, tr⟩) (hv : validOutput stmt ⟨ch, tr⟩ w)
    (hno : challengeNodesOn roles _ tr.path = ∅) :
    ch ∈ F.badChallenge (.root _) ⟨⟩ stmt := by
  have bad := F.extraction_failure_implies_badChallengeAlong stmt ⟨ch, tr⟩ w hv
    fun wit _ => hin wit
  obtain ⟨_, before, after⟩ | rest := (F.badChallengeAlong_liftBind stmt ch tr w).mp bad
  · exact ⟨_, before, after⟩
  · exact ((F.child ch).not_badChallengeFrom_of_noChallenge stmt (.root _) ⟨⟩ tr _ hno rest).elim

/-- **The error at the first challenge bounds the probability of an escape.** Let the first move
be a challenge, let `F` be bounded at the draw `draw` and the errors `ε` for the statement `stmt`,
and let `stmt` have no input witness. Then the drawn first challenge has, with probability at most
the error at the root, a continuation with no challenge node and a valid output witness. -/
theorem BoundedAtPrefixDraw.prEvent_escape_le {draw : PrefixDraw roles ProbComp (.liftBind a next)}
    {ε : PrefixError roles (.liftBind a next)} {stmt : StmtIn}
      (hF : F.BoundedAtPrefixDraw draw ε stmt)
    (h : owner roles a = .receiver) (hin : ∀ wit, ¬ relIn stmt wit) :
    Pr{let ch ← prefixSampleAt roles draw (.root _) h ⟨⟩}[
      ∃ (tr : Generic.Transcript roles (next (roles.toFunB a ch))) (w : W stmt ⟨ch, tr⟩),
        challengeNodesOn roles _ tr.path = ∅ ∧ validOutput stmt ⟨ch, tr⟩ w] ≤
      ε (.root _) h ⟨⟩ := by
  refine le_trans (prEvent_mono _ _ _ ?_) (hF a next (.root _) h ⟨⟩)
  rintro ch ⟨tr, w, hno, hv⟩
  exact F.escape_mem_badChallenge stmt hin ch tr w hv hno

/-- **No bound below one when every first challenge escapes.** Let the first move be a challenge,
let `F` be bounded at the draw `draw` and the errors `ε` for the statement `stmt`, and let `stmt`
have no input witness. If every first challenge has a continuation with no challenge node and a
valid output witness, then the error at the root is at least `1`. -/
theorem BoundedAtPrefixDraw.one_le_of_escape {draw : PrefixDraw roles ProbComp (.liftBind a next)}
    {ε : PrefixError roles (.liftBind a next)} {stmt : StmtIn}
      (hF : F.BoundedAtPrefixDraw draw ε stmt)
    (h : owner roles a = .receiver) (hin : ∀ wit, ¬ relIn stmt wit)
    (hesc : ∀ ch : Move roles a, ∃ (tr : Generic.Transcript roles (next (roles.toFunB a ch)))
      (w : W stmt ⟨ch, tr⟩), challengeNodesOn roles _ tr.path = ∅ ∧
        validOutput stmt ⟨ch, tr⟩ w) :
    1 ≤ ε (.root _) h ⟨⟩ := by
  refine le_trans (le_of_eq ?_) (BoundedAtPrefixDraw.prEvent_escape_le F hF h hin)
  exact ((OracleComp.prEvent_eq_one_iff _ _).mpr fun ch _ => hesc ch).symm

end escape

end KnowledgeStateFunction

section escape

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {StmtIn : Type}
  {a : P.A} {next : P.B a → FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
    W stmt tr → Prop}

/-- **The error at the first challenge node bounds the probability of an escape.** Let the
protocol be round-by-round knowledge sound with the node draw `draw` and the node errors `ε`, let
its first move be a challenge, and let the statement `stmt` have no input witness. Then the first
challenge, drawn by `draw` at the root node, has with probability at most `ε` at the root node a
continuation with no challenge node and a valid output witness. -/
theorem prEvent_escape_le_of_rbrKnowledgeSoundnessUsing
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (hsound : rbrKnowledgeSoundnessUsing roles (.liftBind a next) relIn validOutput draw ε)
    (h : owner roles a = .receiver) (stmt : StmtIn) (hin : ∀ wit, ¬ relIn stmt wit) :
    Pr{let ch ← rootDraw roles a next draw h}[
      ∃ (tr : Generic.Transcript roles (next (roles.toFunB a ch))) (w : W stmt ⟨ch, tr⟩),
        challengeNodesOn roles _ tr.path = ∅ ∧ validOutput stmt ⟨ch, tr⟩ w] ≤
      ε ⟨.inl ⟨⟩, h⟩ := by
  obtain ⟨F, hF⟩ := (rbrKnowledgeSoundnessPrefixDraw_iff_exists_locallyBoundedPrefixDraw roles).mp
    hsound
  have bound := KnowledgeStateFunction.BoundedAtPrefixDraw.prEvent_escape_le F (hF stmt) h hin
  have draw_eq : prefixSampleAt roles (PrefixDraw.ofNodes roles draw) (.root _) h ⟨⟩ =
      rootDraw roles a next draw h := LawfulFunctor.id_map _
  rw [draw_eq] at bound
  exact bound

/-- **No round-by-round knowledge soundness below error one when every first challenge escapes.**
Let the protocol be round-by-round knowledge sound with the node draw `draw` and the node errors
`ε`, and let its first move be a challenge. If some statement with no input witness has, after
every first challenge, a continuation with no challenge node and a valid output witness, then the
error at the root node is at least `1`. -/
theorem one_le_of_rbrKnowledgeSoundnessUsing_of_escape
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (hsound : rbrKnowledgeSoundnessUsing roles (.liftBind a next) relIn validOutput draw ε)
    (h : owner roles a = .receiver) (stmt : StmtIn) (hin : ∀ wit, ¬ relIn stmt wit)
    (hesc : ∀ ch : Move roles a, ∃ (tr : Generic.Transcript roles (next (roles.toFunB a ch)))
      (w : W stmt ⟨ch, tr⟩), challengeNodesOn roles _ tr.path = ∅ ∧
        validOutput stmt ⟨ch, tr⟩ w) :
    1 ≤ ε ⟨.inl ⟨⟩, h⟩ := by
  obtain ⟨F, hF⟩ := (rbrKnowledgeSoundnessPrefixDraw_iff_exists_locallyBoundedPrefixDraw roles).mp
    hsound
  exact KnowledgeStateFunction.BoundedAtPrefixDraw.one_le_of_escape F (hF stmt) h hin hesc

end escape

end Interactive
