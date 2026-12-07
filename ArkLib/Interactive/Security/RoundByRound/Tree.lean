/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Soundness

/-!
# Binder-style round-by-round soundness certificates (`RBRTree`)

This module defines `RBRTree`, a proof-side inductive certificate for `Interactive.rbrSoundness`
over any move polynomial `P : PFunctor.{uA, 0}` and role assignment
`roles : PFunctor.Lens P rolePoly0` (covering both `PlainPoly`/`plainRoles` and
`OraclePoly`/`oracleRoles`).

Unlike `Interactive.StateFunction`, which asks for a state predicate indexed by `Cursor.Spine` and
`PartialTranscriptAt`, `RBRTree` binds every prover message (including concrete oracle messages)
and every verifier challenge as ordinary Lean binders. Both Markovian state functions (such as
Sumcheck) and history-carrying state functions (such as FRI) write their predicates directly in
terms of the bound moves in scope, with zero cursor or partial-transcript plumbing.

## Main definitions

* `RBRTree`: binder-style RBR soundness certificate over `roles : PFunctor.Lens P rolePoly0`.
* `RBRTree.plainMessage`, `RBRTree.plainMessageKeep`, `RBRTree.plainChallenge`: smart
  constructors for plain protocols (`PlainPoly`, `plainRoles`).
* `RBRTree.message`, `RBRTree.messageKeep`, `RBRTree.oracle`, `RBRTree.oracleKeep`,
  `RBRTree.oracleChallenge`: smart constructors for oracle protocols (`OraclePoly`, `oracleRoles`).
* `RBRTree.weaken`: weaken the root state or strengthen the leaf acceptance predicate.
* `RBRTree.stateAt`: evaluate an `RBRTree` at any cursor and partial transcript.

## Main statements

* `RBRTree.toRbrSoundness`: compile an `RBRTree` family directly to `Interactive.rbrSoundness`.
* `RBRTree.verifier_rbrSoundness`: compile directly to `Verifier.rbrSoundness`.
* `RBRTree.oracleVerifier_rbrSoundness`: compile directly to `OracleVerifier.rbrSoundness`.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

universe uA

/-! ### Child draws and child error bounds -/

/-- Restrict a challenge draw into the child subtree after move `x : Move roles a`. -/
def drawChild {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit}
    (draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp)
    (x : Move roles a) :
    QueryImpl (challengeSpec roles (next (roles.toFunB a x))) ProbComp :=
  ⟨childDraw roles a next draw (roles.toFunB a x)⟩

/-- Restrict a per-node error bound into the child subtree after move `x : Move roles a`. -/
def errChild {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit}
    (ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞)
    (x : Move roles a) :
    ChallengeNode roles (next (roles.toFunB a x)) → ℝ≥0∞ :=
  fun ch => ε (ChallengeNode.child (roles.toFunB a x) ch)

/-! ### Generic `RBRTree` -/

/-- A binder-style, proof-side round-by-round soundness certificate for `p : FreeM P Unit`
under role assignment `roles : PFunctor.Lens P rolePoly0`. Every prover move (public or oracle) and
every challenge enters scope as an ordinary Lean binder. -/
inductive RBRTree {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0) :
    (p : FreeM P Unit) →
    (curState : Prop) →
    (accepts : Generic.Transcript roles p → Prop) →
    (draw : QueryImpl (challengeSpec roles p) ProbComp) →
    (ε : ChallengeNode roles p → ℝ≥0∞) → Type uA
  | done {curState : Prop} {accepts : Generic.Transcript roles (.pure ()) → Prop}
      {draw : QueryImpl (challengeSpec roles (.pure ())) ProbComp}
      {ε : ChallengeNode roles (.pure ()) → ℝ≥0∞}
      (hfull : ¬ curState → ¬ accepts ⟨⟩) :
      RBRTree roles (.pure ()) curState accepts draw ε
  | proverMove {a : P.A} {next : P.B a → FreeM P Unit}
      (hsender : owner roles a = .sender)
      {curState : Prop}
      {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
      {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
      {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
      (nextState : Move roles a → Prop)
      (hmove : ¬ curState → ∀ x, ¬ nextState x)
      (k : ∀ x : Move roles a,
        RBRTree roles (next (roles.toFunB a x)) (nextState x) (fun tr => accepts ⟨x, tr⟩)
          (drawChild roles draw x) (errChild roles ε x)) :
      RBRTree roles (.liftBind a next) curState accepts draw ε
  | challenge {a : P.A} {next : P.B a → FreeM P Unit}
      (hrec : owner roles a = .receiver)
      {curState : Prop}
      {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
      {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
      {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
      (nextState : Move roles a → Prop)
      (hbound : ¬ curState →
        letI : MeasurableSpace (Move roles a) := ⊤
        𝒟[rootDraw roles a next draw hrec]
          {ch : Move roles a | nextState ch} ≤ ε ⟨.inl ⟨⟩, hrec⟩)
      (k : ∀ ch : Move roles a,
        RBRTree roles (next (roles.toFunB a ch)) (nextState ch) (fun tr => accepts ⟨ch, tr⟩)
          (drawChild roles draw ch) (errChild roles ε ch)) :
      RBRTree roles (.liftBind a next) curState accepts draw ε

namespace RBRTree

/-! ### Smart constructors for `PlainPoly` and `OraclePoly` -/

/-- Prover message node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainMessage {X : Type} {next : X → Protocol} {curState : Prop}
    {accepts : Transcript (Protocol.message X next) → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.message X next) → ℝ≥0∞}
    (nextState : X → Prop)
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : X,
      RBRTree plainRoles (next x) (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild plainRoles draw x) (errChild plainRoles ε x)) :
    RBRTree plainRoles (Protocol.message X next) curState accepts draw ε :=
  .proverMove rfl nextState hmove k

/-- Prover message node for a plain protocol that preserves `curState`. -/
abbrev plainMessageKeep {X : Type} {next : X → Protocol} {curState : Prop}
    {accepts : Transcript (Protocol.message X next) → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRTree plainRoles (next x) curState (fun tr => accepts ⟨x, tr⟩)
        (drawChild plainRoles draw x) (errChild plainRoles ε x)) :
    RBRTree plainRoles (Protocol.message X next) curState accepts draw ε :=
  .proverMove rfl (fun _ => curState) (fun h _ => h) k

/-- Challenge node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainChallenge {C : Type} {rest : Protocol} {curState : Prop}
    {accepts : Transcript (Protocol.challenge C rest) → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.challenge C rest)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.challenge C rest) → ℝ≥0∞}
    (nextState : C → Prop)
    (hbound : ¬ curState →
      letI : MeasurableSpace C := ⊤
      𝒟[@id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)] {ch : C | nextState ch} ≤ ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRTree plainRoles rest (nextState ch) (fun tr => accepts ⟨ch, tr⟩)
        (drawChild plainRoles draw ch) (errChild plainRoles ε ch)) :
    RBRTree plainRoles (Protocol.challenge C rest) curState accepts draw ε :=
  .challenge rfl nextState hbound k

/-- Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev message {X : Type} {next : X → OracleProtocol} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocol.message X next) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.message X next) → ℝ≥0∞}
    (nextState : X → Prop)
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : X,
      RBRTree oracleRoles (next x) (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRTree oracleRoles (OracleProtocol.message X next) curState accepts draw ε :=
  .proverMove rfl nextState hmove k

/-- Public prover message node for an oracle protocol that preserves `curState`. -/
abbrev messageKeep {X : Type} {next : X → OracleProtocol} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocol.message X next) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRTree oracleRoles (next x) curState (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRTree oracleRoles (OracleProtocol.message X next) curState accepts draw ε :=
  .proverMove rfl (fun _ => curState) (fun h _ => h) k

/-- Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracle {X : Type} {I : OracleInterface X} {rest : OracleProtocol} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocol.oracle X I rest) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.oracle X I rest) → ℝ≥0∞}
    (nextState : X → Prop)
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : X,
      RBRTree oracleRoles rest (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRTree oracleRoles (OracleProtocol.oracle X I rest) curState accepts draw ε :=
  .proverMove rfl nextState hmove k

/-- Oracle message node for an oracle protocol that preserves `curState`. -/
abbrev oracleKeep {X : Type} {I : OracleInterface X} {rest : OracleProtocol} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocol.oracle X I rest) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.oracle X I rest) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRTree oracleRoles rest curState (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRTree oracleRoles (OracleProtocol.oracle X I rest) curState accepts draw ε :=
  .proverMove rfl (fun _ => curState) (fun h _ => h) k

/-- Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracleChallenge {C : Type} {rest : OracleProtocol} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocol.challenge C rest) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.challenge C rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.challenge C rest) → ℝ≥0∞}
    (nextState : C → Prop)
    (hbound : ¬ curState →
      letI : MeasurableSpace C := ⊤
      𝒟[@id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)] {ch : C | nextState ch} ≤ ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRTree oracleRoles rest (nextState ch) (fun tr => accepts ⟨ch, tr⟩)
        (drawChild oracleRoles draw ch) (errChild oracleRoles ε ch)) :
    RBRTree oracleRoles (OracleProtocol.challenge C rest) curState accepts draw ε :=
  .challenge rfl nextState hbound k

namespace Plain

/-- Alias for `RBRTree.plainMessage`. -/
abbrev message := @RBRTree.plainMessage

/-- Alias for `RBRTree.plainMessageKeep`. -/
abbrev messageKeep := @RBRTree.plainMessageKeep

/-- Alias for `RBRTree.plainChallenge`. -/
abbrev challenge := @RBRTree.plainChallenge

end Plain

namespace Oracle

/-- Alias for `RBRTree.message`. -/
abbrev message := @RBRTree.message

/-- Alias for `RBRTree.messageKeep`. -/
abbrev messageKeep := @RBRTree.messageKeep

/-- Alias for `RBRTree.oracle`. -/
abbrev oracle := @RBRTree.oracle

/-- Alias for `RBRTree.oracleKeep`. -/
abbrev oracleKeep := @RBRTree.oracleKeep

/-- Alias for `RBRTree.oracleChallenge`. -/
abbrev challenge := @RBRTree.oracleChallenge

end Oracle

/-! ### Structural transformations and cursor evaluation -/

/-- Weaken the root state (`¬ curState' → ¬ curState`) and strengthen the leaf acceptance
predicate (`∀ tr, accepts' tr → accepts tr`). -/
def weaken {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState curState' : Prop} →
    {accepts accepts' : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (¬ curState' → ¬ curState) →
    (∀ tr, accepts' tr → accepts tr) →
    RBRTree roles p curState accepts draw ε →
    RBRTree roles p curState' accepts' draw ε
  | _, _, _, _, _, _, _, hcur, hacc, .done hfull => .done fun h' ha => hfull (hcur h') (hacc ⟨⟩ ha)
  | _, _, _, _, _, _, _, hcur, hacc, .proverMove hsender nextState hmove k =>
      .proverMove hsender nextState (fun h' => hmove (hcur h')) fun x =>
        (k x).weaken (fun h => h) (fun tr ha => hacc ⟨x, tr⟩ ha)
  | _, _, _, _, _, _, _, hcur, hacc, .challenge hrec nextState hbound k =>
      .challenge hrec nextState (fun h' => hbound (hcur h')) fun ch =>
        (k ch).weaken (fun h => h) (fun tr ha => hacc ⟨ch, tr⟩ ha)

/-- Evaluate an `RBRTree` at any cursor `pathPrefix` and partial transcript `history`.
Use `stateAt_root` to rewrite `T.stateAt (.root _) _` to `curState`. -/
def stateAt {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p t : FreeM P Unit} {curState : Prop}
    {accepts : Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRTree roles p curState accepts draw ε) :
    (pathPrefix : Cursor.Spine p t) → PartialTranscriptAt roles pathPrefix → Prop
  | .root _, _ => curState
  | .down _ tail, history =>
      match T with
      | .proverMove _ _ _ k =>
          let ⟨⟨x, hx⟩, rest⟩ := history
          (k x).stateAt (hx ▸ tail) (by cases hx; exact rest)
      | .challenge _ _ _ k =>
          let ⟨⟨ch, hch⟩, rest⟩ := history
          (k ch).stateAt (hch ▸ tail) (by cases hch; exact rest)

@[simp] theorem stateAt_root {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {curState : Prop}
    {accepts : Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRTree roles p curState accepts draw ε)
    (history : PartialTranscriptAt roles (.root p)) :
    T.stateAt (.root p) history = curState := by
  unfold stateAt
  rfl

@[simp] theorem stateAt_proverMove_down {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0}
    {a : P.A} {next : P.B a → FreeM P Unit} {t : FreeM P Unit}
    (hsender : owner roles a = .sender)
    {curState : Prop} {nextState : Move roles a → Prop}
    {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : Move roles a,
      RBRTree roles (next (roles.toFunB a x)) (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild roles draw x) (errChild roles ε x))
    (x : Move roles a) (tail : Cursor.Spine (next (roles.toFunB a x)) t)
    (rest : PartialTranscriptAt roles tail) :
    (RBRTree.proverMove hsender nextState hmove k).stateAt
      (.down (roles.toFunB a x) tail) (⟨x, rfl⟩, rest) = (k x).stateAt tail rest := by
  conv_lhs => unfold stateAt
  rfl

@[simp] theorem stateAt_challenge_down {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0}
    {a : P.A} {next : P.B a → FreeM P Unit} {t : FreeM P Unit}
    (hrec : owner roles a = .receiver)
    {curState : Prop} {nextState : Move roles a → Prop}
    {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (hbound : ¬ curState →
      letI : MeasurableSpace (Move roles a) := ⊤
      𝒟[rootDraw roles a next draw hrec]
        {ch | nextState ch} ≤ ε ⟨.inl ⟨⟩, hrec⟩)
    (k : ∀ ch : Move roles a,
      RBRTree roles (next (roles.toFunB a ch)) (nextState ch) (fun tr => accepts ⟨ch, tr⟩)
        (drawChild roles draw ch) (errChild roles ε ch))
    (ch : Move roles a) (tail : Cursor.Spine (next (roles.toFunB a ch)) t)
    (rest : PartialTranscriptAt roles tail) :
    (RBRTree.challenge hrec nextState hbound k).stateAt
      (.down (roles.toFunB a ch) tail) (⟨ch, rfl⟩, rest) = (k ch).stateAt tail rest := by
  conv_lhs => unfold stateAt
  rfl

/-! ### Soundness obligations for `stateAt` -/

/-- Every prover move preserves falsity of `stateAt`. -/
theorem stateAt_proverMove {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState : Prop} →
    {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRTree roles p curState accepts draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (history : PartialTranscriptAt roles pathPrefix) →
    owner roles a = .sender →
    ¬ T.stateAt pathPrefix history →
    ∀ x, ¬ T.stateAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x)
  | _, _, _, _, _, .done _, _, _, pathPrefix, _, _, _ => by
      cases pathPrefix
  | _, _, _, _, _, .proverMove _ _ hmove k, _, _, pathPrefix, history, hsender, hfalse => by
      cases pathPrefix with
      | root _ =>
          intro x
          change ¬ (RBRTree.proverMove _ _ hmove k).stateAt
            (.down (roles.toFunB _ x) (.root _)) (⟨x, rfl⟩, ())
          rw [stateAt_proverMove_down, stateAt_root]
          erw [stateAt_root] at hfalse
          exact hmove hfalse x
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_proverMove (k y) tail rest hsender hfalse
  | _, _, _, _, _, .challenge hrec _ _ k, _, _, pathPrefix, history, hsender, hfalse => by
      cases pathPrefix with
      | root _ => exact absurd (hrec.symm.trans hsender) (by intro h; cases h)
      | down _ tail =>
          rcases history with ⟨⟨ch, hch⟩, rest⟩
          cases hch
          exact stateAt_proverMove (k ch) tail rest hsender hfalse

/-- A complete transcript with false `stateAt` cannot accept. -/
theorem stateAt_fullTranscript {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState : Prop} →
    {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRTree roles p curState accepts draw ε) →
    (pathPrefix : Cursor.Spine p (.pure ⟨⟩)) →
    (history : PartialTranscriptAt roles pathPrefix) →
    ¬ T.stateAt pathPrefix history →
    ¬ accepts (PartialTranscriptAt.complete roles pathPrefix history)
  | _, _, _, _, _, .done hfull, pathPrefix, _, hfalse => by
      cases pathPrefix
      exact hfull hfalse
  | _, _, _, _, _, .proverMove _ _ _ k, pathPrefix, history, hfalse => by
      cases pathPrefix with
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_fullTranscript (k y) tail rest hfalse
  | _, _, _, _, _, .challenge _ _ _ k, pathPrefix, history, hfalse => by
      cases pathPrefix with
      | down _ tail =>
          rcases history with ⟨⟨ch, hch⟩, rest⟩
          cases hch
          exact stateAt_fullTranscript (k ch) tail rest hfalse

/-- Every receiver cursor satisfies its challenge probability bound. -/
theorem stateAt_challengeBound {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState : Prop} →
    {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRTree roles p curState accepts draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (h : owner roles a = .receiver) →
    (history : PartialTranscriptAt roles pathPrefix) →
    letI : MeasurableSpace (Move roles a) := ⊤
    𝒟[sampleAt roles draw pathPrefix h]
      {ch | ¬ T.stateAt pathPrefix history ∧
        T.stateAt (pathPrefix.comp (.down (roles.toFunB a ch) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history ch)} ≤
      ε (spineChallenge roles pathPrefix h)
  | _, _, _, _, _, .done _, _, _, pathPrefix, _, _ => by
      cases pathPrefix
  | _, _, _, _, _, .proverMove hsender _ _ k, _, _, pathPrefix, h, history => by
      cases pathPrefix with
      | root _ => exact absurd (hsender.symm.trans h) (by intro heq; cases heq)
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_challengeBound (k y) tail h rest
  | _, _, _, _, _, .challenge (a := a) (next := next) (curState := curState) (draw := draw)
      hrec nextState hbound k, _, _, pathPrefix, h, history => by
      cases pathPrefix with
      | root _ =>
          have hsetEq :
              {ch | ¬ (RBRTree.challenge hrec nextState hbound k).stateAt (.root _) history ∧
                (RBRTree.challenge hrec nextState hbound k).stateAt
                  ((Cursor.Spine.root _).comp (.down (roles.toFunB _ ch) (.root _)))
                  (PartialTranscriptAt.snoc roles (.root _) history ch)} =
              {ch | ¬ curState ∧ nextState ch} := by
            ext ch
            change (¬ (RBRTree.challenge hrec nextState hbound k).stateAt (.root _) history ∧
              (RBRTree.challenge hrec nextState hbound k).stateAt
                (.down (roles.toFunB _ ch) (.root _)) (⟨ch, rfl⟩, ())) ↔
              (¬ curState ∧ nextState ch)
            rw [stateAt_root, stateAt_challenge_down, stateAt_root]
          refine le_of_eq_of_le (congrArg _ hsetEq) ?_
          by_cases hcur : curState
          · have hempty : {ch | ¬ curState ∧ nextState ch} = ∅ := by
              ext ch
              simp [hcur]
            rw [hempty, measure_empty]
            exact zero_le
          · have hset : {ch | ¬ curState ∧ nextState ch} = {ch | nextState ch} := by
              ext ch
              simp [hcur]
            rw [hset]
            have hsam : sampleAt roles draw (.root _) h = rootDraw roles a next draw hrec :=
              LawfulFunctor.id_map _
            rw [hsam]
            exact hbound hcur
      | down _ tail =>
          rcases history with ⟨⟨ch, hch⟩, rest⟩
          cases hch
          exact stateAt_challengeBound (k ch) tail h rest

/-! ### Compilation to `Interactive` RBR soundness -/

/-- Compile an `RBRTree` family into `Interactive.rbrSoundness` for any role assignment `roles`. -/
theorem toRbrSoundness {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {StmtIn : Type} {protocol : FreeM P Unit}
    (language : Set StmtIn)
    (accepts : StmtIn → Generic.Transcript roles protocol → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (build : ∀ stmt ∉ language,
      RBRTree roles protocol False (accepts stmt) draw ε) :
    Interactive.rbrSoundness roles protocol language accepts draw ε := by
  classical
  refine ⟨{
    toFun := fun pathPrefix history stmt =>
      if h : stmt ∈ language then True else (build stmt h).stateAt pathPrefix history
    emptyTranscript := fun stmt h => by
      by_cases hx : stmt ∈ language
      · exact hx
      · simp [hx] at h
    proverMove := fun pathPrefix history stmt hsender hfalse move => by
      by_cases hx : stmt ∈ language
      · simp [hx] at hfalse
      · simp only [hx, ↓reduceDIte] at hfalse ⊢
        exact (build stmt hx).stateAt_proverMove pathPrefix history hsender hfalse move
    fullTranscript := fun pathPrefix history stmt hfalse => by
      by_cases hx : stmt ∈ language
      · simp [hx] at hfalse
      · simp only [hx, ↓reduceDIte] at hfalse
        exact (build stmt hx).stateAt_fullTranscript pathPrefix history hfalse
  }, ?_⟩
  intro stmt hstmt a next pathPrefix hrec history
  simp only [hstmt, ↓reduceDIte]
  exact (build stmt hstmt).stateAt_challengeBound pathPrefix hrec history

/-- Compile a plain-protocol `RBRTree` family directly into `Verifier.rbrSoundness`. -/
theorem verifier_rbrSoundness {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (build : ∀ stmt ∉ inputLanguage,
      RBRTree plainRoles protocol False
        (fun tr => V.validAcceptance impl stmt tr outputLanguage) draw ε) :
    V.rbrSoundness impl inputLanguage outputLanguage draw ε :=
  toRbrSoundness plainRoles inputLanguage _ draw ε build

/-- Compile an oracle-protocol `RBRTree` family directly into `OracleVerifier.rbrSoundness`. -/
theorem oracleVerifier_rbrSoundness {protocol : OracleProtocol} {StmtIn StmtOut : Type}
    {In Out : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (build : ∀ x ∉ inputLanguage,
      RBRTree oracleRoles protocol False
        (fun tr => V.validAcceptance x tr outputLanguage) draw ε) :
    V.rbrSoundness inputLanguage outputLanguage draw ε := by
  rw [OracleVerifier.rbrSoundness_iff]
  exact toRbrSoundness oracleRoles inputLanguage _ draw ε build

end RBRTree

end Interactive
