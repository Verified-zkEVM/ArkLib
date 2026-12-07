/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.Interactive.Security.RoundByRound.Tree

/-!
# Binder-style round-by-round knowledge soundness certificates (`RBRKnowledgeTree`)

This module defines `RBRKnowledgeTree` and `RBRKnowledgeCert`, proof-side inductive certificates
for `Interactive.rbrKnowledgeSoundness` over any move polynomial `P : PFunctor.{uA, 0}` and role
assignment `roles : PFunctor.Lens P rolePoly0` (covering both `PlainPoly`/`plainRoles` and
`OraclePoly`/`oracleRoles`).

Unlike `KnowledgeStateFunction`, which requires defining intermediate witness types, predicates,
and backward extraction maps indexed by `Cursor.Spine` and `PartialTranscriptAt`,
`RBRKnowledgeTree` binds every prover move (including concrete oracle messages) and every verifier
challenge as ordinary Lean binders, with local witness types `Wit`, local validity predicates
`good : Wit → Prop`, and local one-step backward extractors `extractMove` and `extractChallenge`
directly in scope.

## Main definitions

* `prefixDrawChild`: restrict a `PrefixDraw` (or `PrefixError`) into a child subtree after a move.
* `RBRKnowledgeTree`: binder-style RBR knowledge soundness tree over `roles`.
* `RBRKnowledgeTree.plainMessage`, `RBRKnowledgeTree.plainMessageKeep`,
  `RBRKnowledgeTree.plainChallenge`: smart constructors for plain protocols (`PlainPoly`).
* `RBRKnowledgeTree.message`, `RBRKnowledgeTree.messageKeep`, `RBRKnowledgeTree.oracle`,
  `RBRKnowledgeTree.oracleKeep`, `RBRKnowledgeTree.oracleChallenge`: smart constructors for oracle
  protocols (`OraclePoly`), along with node-indexed `OfNodes` variants.
* `RBRKnowledgeTree.weaken`: weaken `good` or strengthen `validOut`.
* `RBRKnowledgeTree.WitnessAt`, `RBRKnowledgeTree.stateAt`, `RBRKnowledgeTree.extractStepAt`,
  `RBRKnowledgeTree.extractLeafAt`: cursor-indexed evaluation of an `RBRKnowledgeTree`.
* `RBRKnowledgeCert`: root-extraction bundle wrapping an `RBRKnowledgeTree`.

## Main statements

* `RBRKnowledgeCert.toKnowledgeStateFunction`: compile an `RBRKnowledgeCert` family to a
  `KnowledgeStateFunction`.
* `RBRKnowledgeCert.toRbrKnowledgeSoundness`, `RBRKnowledgeCert.toRbrKnowledgeSoundnessOfNodes`:
  compile to `Interactive.rbrKnowledgeSoundness` and `Interactive.rbrKnowledgeSoundnessOfNodes`.
* `RBRKnowledgeCert.verifier_rbrKnowledgeSoundness`,
  `RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessOfNodes`: compile to plain verifier RBR
  knowledge soundness.
* `RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundness`,
  `RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes`: compile to oracle verifier RBR
  knowledge soundness.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

universe uA vDraw

/-! ### Child prefix draws and prefix errors -/

/-- Restrict a `PrefixDraw` (or `PrefixError`) into the child subtree after move `x₀`. -/
def prefixDrawChild {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type vDraw} {a₀ : P.A} {next₀ : P.B a₀ → FreeM P Unit}
    (draw : PrefixDraw roles m (.liftBind a₀ next₀)) (x₀ : Move roles a₀) :
    PrefixDraw roles m (next₀ (roles.toFunB a₀ x₀)) :=
  fun tail h rest => draw (.down (roles.toFunB a₀ x₀) tail) h ⟨⟨x₀, rfl⟩, rest⟩

/-- `prefixDrawChild` on `PrefixDraw.ofNodes` equals `PrefixDraw.ofNodes` on `drawChild`. -/
@[simp] theorem prefixDrawChild_ofNodes {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0) {a₀ : P.A} {next₀ : P.B a₀ → FreeM P Unit}
    (draw : QueryImpl (challengeSpec roles (.liftBind a₀ next₀)) ProbComp)
    (x₀ : Move roles a₀) {a : P.A} {next : P.B a → FreeM P Unit}
    (tail : Cursor.Spine (next₀ (roles.toFunB a₀ x₀)) (.liftBind a next))
    (h : owner roles a = .receiver)
    (rest : PartialTranscriptAt roles tail) :
    prefixDrawChild roles (PrefixDraw.ofNodes roles draw) x₀ tail h rest =
      PrefixDraw.ofNodes roles (drawChild roles draw x₀) tail h rest :=
  rfl

/-- `prefixDrawChild` on `PrefixError.ofNodes` equals `PrefixError.ofNodes` on `errChild`. -/
@[simp] theorem prefixErrorChild_ofNodes {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0) {a₀ : P.A} {next₀ : P.B a₀ → FreeM P Unit}
    (ε : ChallengeNode roles (.liftBind a₀ next₀) → ℝ≥0∞)
    (x₀ : Move roles a₀) {a : P.A} {next : P.B a → FreeM P Unit}
    (tail : Cursor.Spine (next₀ (roles.toFunB a₀ x₀)) (.liftBind a next))
    (h : owner roles a = .receiver)
    (rest : PartialTranscriptAt roles tail) :
    prefixDrawChild (m := fun _ => ℝ≥0∞) roles
        (PrefixError.ofNodes roles ε) x₀ tail h rest =
      PrefixError.ofNodes roles (errChild roles ε x₀) tail h rest :=
  rfl

/-! ### Generic `RBRKnowledgeTree` -/

/-- A binder-style, proof-side round-by-round knowledge soundness tree for `p : FreeM P Unit`
under role assignment `roles : PFunctor.Lens P rolePoly0`. Every prover move (public or oracle) and
every challenge enters scope as an ordinary Lean binder, carrying local witness types `Wit`, local
validity predicates `good`, and local one-step backward extractors. -/
inductive RBRKnowledgeTree {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0) :
    (p : FreeM P Unit) →
    (Wit : Type) →
    (good : Wit → Prop) →
    (W : Generic.Transcript roles p → Type) →
    (validOut : (tr : Generic.Transcript roles p) → W tr → Prop) →
    (draw : PrefixDraw roles ProbComp p) →
    (ε : PrefixError roles p) →
    Type (max uA 1)
  | done {Wit : Type} {good : Wit → Prop}
      {W : Generic.Transcript roles (.pure ()) → Type}
      {validOut : (tr : Generic.Transcript roles (.pure ())) → W tr → Prop}
      {draw : PrefixDraw roles ProbComp (.pure ())}
      {ε : PrefixError roles (.pure ())}
      (extractLeaf : W ⟨⟩ → Wit)
      (hfull : ∀ w, validOut ⟨⟩ w → good (extractLeaf w)) :
      RBRKnowledgeTree roles (.pure ()) Wit good W validOut draw ε
  | proverMove {a : P.A} {next : P.B a → FreeM P Unit}
      (hsender : owner roles a = .sender)
      {Wit : Type} {good : Wit → Prop}
      {W : Generic.Transcript roles (.liftBind a next) → Type}
      {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
      {draw : PrefixDraw roles ProbComp (.liftBind a next)}
      {ε : PrefixError roles (.liftBind a next)}
      (WitNext : Move roles a → Type)
      (goodNext : ∀ x, WitNext x → Prop)
      (extractMove : ∀ x, WitNext x → Wit)
      (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
      (k : ∀ x : Move roles a,
        RBRKnowledgeTree roles (next (roles.toFunB a x)) (WitNext x) (goodNext x)
          (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
          (prefixDrawChild roles draw x)
          (prefixDrawChild (m := fun _ => ℝ≥0∞) roles ε x)) :
      RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut draw ε
  | challenge {a : P.A} {next : P.B a → FreeM P Unit}
      (hrec : owner roles a = .receiver)
      {Wit : Type} {good : Wit → Prop}
      {W : Generic.Transcript roles (.liftBind a next) → Type}
      {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
      {draw : PrefixDraw roles ProbComp (.liftBind a next)}
      {ε : PrefixError roles (.liftBind a next)}
      (WitNext : Move roles a → Type)
      (goodNext : ∀ ch, WitNext ch → Prop)
      (extractChallenge : ∀ ch, WitNext ch → Wit)
      (hbound : letI : MeasurableSpace (Move roles a) := ⊤
        𝒟[draw (.root _) hrec ⟨⟩]
          {ch : Move roles a |
            ∃ w' : WitNext ch, ¬ good (extractChallenge ch w') ∧ goodNext ch w'} ≤
          ε (.root _) hrec ⟨⟩)
      (k : ∀ ch : Move roles a,
        RBRKnowledgeTree roles (next (roles.toFunB a ch)) (WitNext ch) (goodNext ch)
          (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
          (prefixDrawChild roles draw ch)
          (prefixDrawChild (m := fun _ => ℝ≥0∞) roles ε ch)) :
      RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut draw ε

namespace RBRKnowledgeTree

/-! ### Smart constructors for `PlainPoly` and `OraclePoly` -/

/-- Prover message node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainMessage {X : Type} {next : X → Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.message X next) → Type}
    {validOut : (tr : Transcript (Protocol.message X next)) → W tr → Prop}
    {draw : PrefixDraw plainRoles ProbComp (Protocol.message X next)}
    {ε : PrefixError plainRoles (Protocol.message X next)}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extractMove : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
    (k : ∀ x : X,
      RBRKnowledgeTree plainRoles (next x) (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (prefixDrawChild plainRoles draw x)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) plainRoles ε x)) :
    RBRKnowledgeTree plainRoles (Protocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl WitNext goodNext extractMove hmove k

/-- Prover message node for a plain protocol that keeps `Wit`, `good`, and the witness. -/
abbrev plainMessageKeep {X : Type} {next : X → Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.message X next) → Type}
    {validOut : (tr : Transcript (Protocol.message X next)) → W tr → Prop}
    {draw : PrefixDraw plainRoles ProbComp (Protocol.message X next)}
    {ε : PrefixError plainRoles (Protocol.message X next)}
    (k : ∀ x : X,
      RBRKnowledgeTree plainRoles (next x) Wit good
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (prefixDrawChild plainRoles draw x)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) plainRoles ε x)) :
    RBRKnowledgeTree plainRoles (Protocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl (fun _ => Wit) (fun _ => good) (fun _ w => w) (fun _ _ h => h) k

/-- Challenge node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainChallenge {C : Type} {rest : Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.challenge C rest) → Type}
    {validOut : (tr : Transcript (Protocol.challenge C rest)) → W tr → Prop}
    {draw : PrefixDraw plainRoles ProbComp (Protocol.challenge C rest)}
    {ε : PrefixError plainRoles (Protocol.challenge C rest)}
    (WitNext : C → Type) (goodNext : ∀ ch, WitNext ch → Prop)
    (extractChallenge : ∀ ch, WitNext ch → Wit)
    (hbound : letI : MeasurableSpace C := ⊤
      𝒟[@id (ProbComp C) (draw (.root _) rfl ⟨⟩)]
        {ch : C | ∃ w' : WitNext ch, ¬ good (extractChallenge ch w') ∧ goodNext ch w'} ≤
        ε (.root _) rfl ⟨⟩)
    (k : ∀ ch : C,
      RBRKnowledgeTree plainRoles rest (WitNext ch) (goodNext ch)
        (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
        (prefixDrawChild plainRoles draw ch)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) plainRoles ε ch)) :
    RBRKnowledgeTree plainRoles (Protocol.challenge C rest) Wit good W validOut draw ε :=
  .challenge rfl WitNext goodNext extractChallenge hbound k

/-- Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev message {X : Type} {next : X → OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.message X next) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.message X next)) → W tr → Prop}
    {draw : PrefixDraw oracleRoles ProbComp (OracleProtocol.message X next)}
    {ε : PrefixError oracleRoles (OracleProtocol.message X next)}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extractMove : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles (next x) (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (prefixDrawChild oracleRoles draw x)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl WitNext goodNext extractMove hmove k

/-- Public prover message node for an oracle protocol that keeps `Wit`, `good`, and the witness. -/
abbrev messageKeep {X : Type} {next : X → OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.message X next) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.message X next)) → W tr → Prop}
    {draw : PrefixDraw oracleRoles ProbComp (OracleProtocol.message X next)}
    {ε : PrefixError oracleRoles (OracleProtocol.message X next)}
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles (next x) Wit good
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (prefixDrawChild oracleRoles draw x)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl (fun _ => Wit) (fun _ => good) (fun _ w => w) (fun _ _ h => h) k

/-- Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracle {X : Type} {I : OracleInterface X} {rest : OracleProtocol}
    {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.oracle X I rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.oracle X I rest)) → W tr → Prop}
    {draw : PrefixDraw oracleRoles ProbComp (OracleProtocol.oracle X I rest)}
    {ε : PrefixError oracleRoles (OracleProtocol.oracle X I rest)}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extractMove : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles rest (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (prefixDrawChild oracleRoles draw x)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.oracle X I rest) Wit good W validOut draw ε :=
  .proverMove rfl WitNext goodNext extractMove hmove k

/-- Oracle message node for an oracle protocol that keeps `Wit`, `good`, and the witness. -/
abbrev oracleKeep {X : Type} {I : OracleInterface X} {rest : OracleProtocol}
    {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.oracle X I rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.oracle X I rest)) → W tr → Prop}
    {draw : PrefixDraw oracleRoles ProbComp (OracleProtocol.oracle X I rest)}
    {ε : PrefixError oracleRoles (OracleProtocol.oracle X I rest)}
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles rest Wit good
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (prefixDrawChild oracleRoles draw x)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.oracle X I rest) Wit good W validOut draw ε :=
  .proverMove rfl (fun _ => Wit) (fun _ => good) (fun _ w => w) (fun _ _ h => h) k

/-- Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracleChallenge {C : Type} {rest : OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.challenge C rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.challenge C rest)) → W tr → Prop}
    {draw : PrefixDraw oracleRoles ProbComp (OracleProtocol.challenge C rest)}
    {ε : PrefixError oracleRoles (OracleProtocol.challenge C rest)}
    (WitNext : C → Type) (goodNext : ∀ ch, WitNext ch → Prop)
    (extractChallenge : ∀ ch, WitNext ch → Wit)
    (hbound : letI : MeasurableSpace C := ⊤
      𝒟[@id (ProbComp C) (draw (.root _) rfl ⟨⟩)]
        {ch : C | ∃ w' : WitNext ch, ¬ good (extractChallenge ch w') ∧ goodNext ch w'} ≤
        ε (.root _) rfl ⟨⟩)
    (k : ∀ ch : C,
      RBRKnowledgeTree oracleRoles rest (WitNext ch) (goodNext ch)
        (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
        (prefixDrawChild oracleRoles draw ch)
        (prefixDrawChild (m := fun _ => ℝ≥0∞) oracleRoles ε ch)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.challenge C rest) Wit good W validOut draw ε :=
  .challenge rfl WitNext goodNext extractChallenge hbound k

/-! ### Node-indexed (`OfNodes`) convenience constructors -/

/-- Node-indexed prover move constructor for any role assignment `roles`. -/
abbrev proverMoveOfNodes {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit} (hsender : owner roles a = .sender)
    {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles (.liftBind a next) → Type}
    {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (WitNext : Move roles a → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extractMove : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
    (k : ∀ x : Move roles a,
      RBRKnowledgeTree roles (next (roles.toFunB a x)) (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (PrefixDraw.ofNodes roles (drawChild roles draw x))
        (PrefixError.ofNodes roles (errChild roles ε x))) :
    RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut
      (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε) :=
  .proverMove hsender WitNext goodNext extractMove hmove k

/-- Node-indexed challenge constructor for any role assignment `roles`. -/
def challengeOfNodes {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit} (hrec : owner roles a = .receiver)
    {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles (.liftBind a next) → Type}
    {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (WitNext : Move roles a → Type) (goodNext : ∀ ch, WitNext ch → Prop)
    (extractChallenge : ∀ ch, WitNext ch → Wit)
    (hbound : letI : MeasurableSpace (Move roles a) := ⊤
      𝒟[rootDraw roles a next draw hrec]
        {ch : Move roles a |
          ∃ w' : WitNext ch, ¬ good (extractChallenge ch w') ∧ goodNext ch w'} ≤
        ε ⟨.inl ⟨⟩, hrec⟩)
    (k : ∀ ch : Move roles a,
      RBRKnowledgeTree roles (next (roles.toFunB a ch)) (WitNext ch) (goodNext ch)
        (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
        (PrefixDraw.ofNodes roles (drawChild roles draw ch))
        (PrefixError.ofNodes roles (errChild roles ε ch))) :
    RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut
      (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε) :=
  .challenge hrec WitNext goodNext extractChallenge (by
    have hdraw : PrefixDraw.ofNodes roles draw (.root _) hrec ⟨⟩ =
        rootDraw roles a next draw hrec := by
      exact LawfulFunctor.id_map _
    rw [hdraw]
    exact hbound) k

/-- Node-indexed prover message constructor for a plain protocol. -/
abbrev plainMessageOfNodes {X : Type} {next : X → Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.message X next) → Type}
    {validOut : (tr : Transcript (Protocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.message X next) → ℝ≥0∞}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extractMove : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
    (k : ∀ x : X,
      RBRKnowledgeTree plainRoles (next x) (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (PrefixDraw.ofNodes plainRoles (drawChild plainRoles draw x))
        (PrefixError.ofNodes plainRoles (errChild plainRoles ε x))) :
    RBRKnowledgeTree plainRoles (Protocol.message X next) Wit good W validOut
      (PrefixDraw.ofNodes plainRoles draw) (PrefixError.ofNodes plainRoles ε) :=
  proverMoveOfNodes plainRoles rfl WitNext goodNext extractMove hmove k

/-- Node-indexed prover message constructor for a plain protocol that keeps `Wit`, `good`, and the
witness. -/
abbrev plainMessageKeepOfNodes {X : Type} {next : X → Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.message X next) → Type}
    {validOut : (tr : Transcript (Protocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRKnowledgeTree plainRoles (next x) Wit good
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (PrefixDraw.ofNodes plainRoles (drawChild plainRoles draw x))
        (PrefixError.ofNodes plainRoles (errChild plainRoles ε x))) :
    RBRKnowledgeTree plainRoles (Protocol.message X next) Wit good W validOut
      (PrefixDraw.ofNodes plainRoles draw) (PrefixError.ofNodes plainRoles ε) :=
  proverMoveOfNodes plainRoles rfl (fun _ => Wit) (fun _ => good) (fun _ w => w)
    (fun _ _ h => h) k

/-- Node-indexed challenge constructor for a plain protocol. -/
abbrev plainChallengeOfNodes {C : Type} {rest : Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.challenge C rest) → Type}
    {validOut : (tr : Transcript (Protocol.challenge C rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.challenge C rest)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.challenge C rest) → ℝ≥0∞}
    (WitNext : C → Type) (goodNext : ∀ ch, WitNext ch → Prop)
    (extractChallenge : ∀ ch, WitNext ch → Wit)
    (hbound : letI : MeasurableSpace C := ⊤
      𝒟[@id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)]
        {ch : C | ∃ w' : WitNext ch, ¬ good (extractChallenge ch w') ∧ goodNext ch w'} ≤
        ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRKnowledgeTree plainRoles rest (WitNext ch) (goodNext ch)
        (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
        (PrefixDraw.ofNodes plainRoles (drawChild plainRoles draw ch))
        (PrefixError.ofNodes plainRoles (errChild plainRoles ε ch))) :
    RBRKnowledgeTree plainRoles (Protocol.challenge C rest) Wit good W validOut
      (PrefixDraw.ofNodes plainRoles draw) (PrefixError.ofNodes plainRoles ε) :=
  challengeOfNodes plainRoles rfl WitNext goodNext extractChallenge hbound k

/-- Node-indexed public prover message constructor for an oracle protocol. -/
abbrev messageOfNodes {X : Type} {next : X → OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.message X next) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.message X next) → ℝ≥0∞}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extractMove : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles (next x) (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (PrefixDraw.ofNodes oracleRoles (drawChild oracleRoles draw x))
        (PrefixError.ofNodes oracleRoles (errChild oracleRoles ε x))) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.message X next) Wit good W validOut
      (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε) :=
  proverMoveOfNodes oracleRoles rfl WitNext goodNext extractMove hmove k

/-- Node-indexed public prover message constructor for an oracle protocol that keeps `Wit`,
`good`, and the witness. -/
abbrev messageKeepOfNodes {X : Type} {next : X → OracleProtocol}
    {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.message X next) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles (next x) Wit good
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (PrefixDraw.ofNodes oracleRoles (drawChild oracleRoles draw x))
        (PrefixError.ofNodes oracleRoles (errChild oracleRoles ε x))) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.message X next) Wit good W validOut
      (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε) :=
  proverMoveOfNodes oracleRoles rfl (fun _ => Wit) (fun _ => good) (fun _ w => w)
    (fun _ _ h => h) k

/-- Node-indexed oracle message constructor for an oracle protocol. -/
abbrev oracleOfNodes {X : Type} {I : OracleInterface X} {rest : OracleProtocol}
    {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.oracle X I rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.oracle X I rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.oracle X I rest) → ℝ≥0∞}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop)
    (extractMove : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w', goodNext x w' → good (extractMove x w'))
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles rest (WitNext x) (goodNext x)
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (PrefixDraw.ofNodes oracleRoles (drawChild oracleRoles draw x))
        (PrefixError.ofNodes oracleRoles (errChild oracleRoles ε x))) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.oracle X I rest) Wit good W validOut
      (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε) :=
  proverMoveOfNodes oracleRoles rfl WitNext goodNext extractMove hmove k

/-- Node-indexed oracle message constructor for an oracle protocol that keeps `Wit`, `good`, and
the witness. -/
abbrev oracleKeepOfNodes {X : Type} {I : OracleInterface X} {rest : OracleProtocol}
    {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.oracle X I rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.oracle X I rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.oracle X I rest) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles rest Wit good
        (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
        (PrefixDraw.ofNodes oracleRoles (drawChild oracleRoles draw x))
        (PrefixError.ofNodes oracleRoles (errChild oracleRoles ε x))) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.oracle X I rest) Wit good W validOut
      (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε) :=
  proverMoveOfNodes oracleRoles rfl (fun _ => Wit) (fun _ => good) (fun _ w => w)
    (fun _ _ h => h) k

/-- Node-indexed challenge constructor for an oracle protocol. -/
abbrev oracleChallengeOfNodes {C : Type} {rest : OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.challenge C rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.challenge C rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.challenge C rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.challenge C rest) → ℝ≥0∞}
    (WitNext : C → Type) (goodNext : ∀ ch, WitNext ch → Prop)
    (extractChallenge : ∀ ch, WitNext ch → Wit)
    (hbound : letI : MeasurableSpace C := ⊤
      𝒟[@id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)]
        {ch : C | ∃ w' : WitNext ch, ¬ good (extractChallenge ch w') ∧ goodNext ch w'} ≤
        ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRKnowledgeTree oracleRoles rest (WitNext ch) (goodNext ch)
        (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
        (PrefixDraw.ofNodes oracleRoles (drawChild oracleRoles draw ch))
        (PrefixError.ofNodes oracleRoles (errChild oracleRoles ε ch))) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.challenge C rest) Wit good W validOut
      (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε) :=
  challengeOfNodes oracleRoles rfl WitNext goodNext extractChallenge hbound k

namespace Plain

/-- Alias for `RBRKnowledgeTree.plainMessage`. -/
abbrev message := @RBRKnowledgeTree.plainMessage

/-- Alias for `RBRKnowledgeTree.plainMessageKeep`. -/
abbrev messageKeep := @RBRKnowledgeTree.plainMessageKeep

/-- Alias for `RBRKnowledgeTree.plainChallenge`. -/
abbrev challenge := @RBRKnowledgeTree.plainChallenge

/-- Alias for `RBRKnowledgeTree.plainMessageOfNodes`. -/
abbrev messageOfNodes := @RBRKnowledgeTree.plainMessageOfNodes

/-- Alias for `RBRKnowledgeTree.plainMessageKeepOfNodes`. -/
abbrev messageKeepOfNodes := @RBRKnowledgeTree.plainMessageKeepOfNodes

/-- Alias for `RBRKnowledgeTree.plainChallengeOfNodes`. -/
abbrev challengeOfNodes := @RBRKnowledgeTree.plainChallengeOfNodes

end Plain

namespace Oracle

/-- Alias for `RBRKnowledgeTree.message`. -/
abbrev message := @RBRKnowledgeTree.message

/-- Alias for `RBRKnowledgeTree.messageKeep`. -/
abbrev messageKeep := @RBRKnowledgeTree.messageKeep

/-- Alias for `RBRKnowledgeTree.oracle`. -/
abbrev oracle := @RBRKnowledgeTree.oracle

/-- Alias for `RBRKnowledgeTree.oracleKeep`. -/
abbrev oracleKeep := @RBRKnowledgeTree.oracleKeep

/-- Alias for `RBRKnowledgeTree.oracleChallenge`. -/
abbrev challenge := @RBRKnowledgeTree.oracleChallenge

/-- Alias for `RBRKnowledgeTree.messageOfNodes`. -/
abbrev messageOfNodes := @RBRKnowledgeTree.messageOfNodes

/-- Alias for `RBRKnowledgeTree.messageKeepOfNodes`. -/
abbrev messageKeepOfNodes := @RBRKnowledgeTree.messageKeepOfNodes

/-- Alias for `RBRKnowledgeTree.oracleOfNodes`. -/
abbrev oracleOfNodes := @RBRKnowledgeTree.oracleOfNodes

/-- Alias for `RBRKnowledgeTree.oracleKeepOfNodes`. -/
abbrev oracleKeepOfNodes := @RBRKnowledgeTree.oracleKeepOfNodes

/-- Alias for `RBRKnowledgeTree.oracleChallengeOfNodes`. -/
abbrev challengeOfNodes := @RBRKnowledgeTree.oracleChallengeOfNodes

end Oracle

/-! ### Structural transformations and cursor evaluation -/

/-- Weaken the root predicate (`∀ w, good w → good' w`) and strengthen the leaf output validity
predicate (`∀ tr w, validOut' tr w → validOut tr w`). -/
def weaken {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good good' : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut validOut' : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (hgood : ∀ w, good w → good' w)
    (hval : ∀ tr w, validOut' tr w → validOut tr w)
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) :
    RBRKnowledgeTree roles p Wit good' W validOut' draw ε :=
  @RBRKnowledgeTree.casesOn P roles
    (fun p Wit good W validOut draw ε _ =>
      ∀ (good' : Wit → Prop) (validOut' : (tr : Generic.Transcript roles p) → W tr → Prop),
        (∀ w, good w → good' w) →
        (∀ tr w, validOut' tr w → validOut tr w) →
        RBRKnowledgeTree roles p Wit good' W validOut' draw ε)
    _ _ _ _ _ _ _ T
    (fun {Wit good W validOut draw ε} extractLeaf hfull good' validOut' hgood hval =>
      .done extractLeaf fun w hw => hgood _ (hfull w (hval ⟨⟩ w hw)))
    (fun {a next} hsender {Wit good W validOut draw ε} WitNext goodNext extractMove hmove k
        good' validOut' hgood hval =>
      .proverMove hsender WitNext goodNext extractMove (fun x w' hw' => hgood _ (hmove x w' hw'))
        fun x => weaken (fun _ h => h) (fun tr w hw => hval ⟨x, tr⟩ w hw) (k x))
    (fun {a next} hrec {Wit good W validOut draw ε} WitNext goodNext extractChallenge hbound k
        good' validOut' hgood hval =>
      .challenge hrec WitNext goodNext extractChallenge
        (le_trans (measure_mono (by
          rintro ch ⟨w', hnot, hnext⟩
          exact ⟨w', fun hg => hnot (hgood _ hg), hnext⟩)) hbound)
        fun ch => weaken (fun _ h => h) (fun tr w hw => hval ⟨ch, tr⟩ w hw) (k ch))
    good' validOut' hgood hval

/-- Fuel-indexed helper computing `WitnessAt`. -/
def witnessAtFuel {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    (n : ℕ) → {p t : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : PrefixDraw roles ProbComp p} → {ε : PrefixError roles p} →
    RBRKnowledgeTree roles p Wit good W validOut draw ε →
    (pathPrefix : Cursor.Spine p t) → PartialTranscriptAt roles pathPrefix → Type
  | 0, _, _, Wit, _, _, _, _, _, _, _, _ => Wit
  | n + 1, _, _, _, _, _, _, _, _, T, pathPrefix, history =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ _ _ _ =>
          ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine p t),
            PartialTranscriptAt roles pathPrefix → Type)
        _ _ _ _ _ _ _ T
        (fun {Wit _ _ _ _ _} _ _ {t} pathPrefix =>
          match t, pathPrefix with
          | _, .root _ => fun _ => Wit)
        (fun {_ _} _ {Wit _ _ _ _ _} _ _ _ _ k {t} pathPrefix =>
          match t, pathPrefix with
          | _, .root _ => fun _ => Wit
          | _, .down _ tail => fun history =>
              let ⟨⟨x, hx⟩, rest⟩ := history
              witnessAtFuel n (k x) (hx ▸ tail) (by cases hx; exact rest))
        (fun {_ _} _ {Wit _ _ _ _ _} _ _ _ _ k {t} pathPrefix =>
          match t, pathPrefix with
          | _, .root _ => fun _ => Wit
          | _, .down _ tail => fun history =>
              let ⟨⟨ch, hch⟩, rest⟩ := history
              witnessAtFuel n (k ch) (hch ▸ tail) (by cases hch; exact rest))
        _ pathPrefix history

/-- Intermediate witness type extracted at cursor `pathPrefix` and partial transcript
`history`. -/
def WitnessAt {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p t : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    (pathPrefix : Cursor.Spine p t) (history : PartialTranscriptAt roles pathPrefix) : Type :=
  witnessAtFuel pathPrefix.length T pathPrefix history

@[simp] theorem WitnessAt_root {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    (history : PartialTranscriptAt roles (.root p)) :
    T.WitnessAt (.root p) history = Wit :=
  rfl

/-- Fuel-indexed helper computing `stateAt`. -/
def stateAtFuel {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    (n : ℕ) → {p t : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : PrefixDraw roles ProbComp p} → {ε : PrefixError roles p} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    (pathPrefix : Cursor.Spine p t) → (history : PartialTranscriptAt roles pathPrefix) →
    witnessAtFuel n T pathPrefix history → Prop
  | 0, _, _, _, good, _, _, _, _, _, _, _, w => good w
  | n + 1, _, _, _, _, _, _, _, _, T, pathPrefix, history, w =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ _ _ T =>
          ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine p t)
            (history : PartialTranscriptAt roles pathPrefix),
            witnessAtFuel (n + 1) T pathPrefix history → Prop)
        _ _ _ _ _ _ _ T
        (fun {_ good _ _ _ _} _ _ {t} pathPrefix =>
          match t, pathPrefix with
          | _, .root _ => fun _ w => good w)
        (fun {_ _} _ {_ good _ _ _ _} _ _ _ _ k {t} pathPrefix =>
          match t, pathPrefix with
          | _, .root _ => fun _ w => good w
          | _, .down _ tail => fun history w => by
              rcases history with ⟨⟨x, hx⟩, rest⟩
              cases hx
              exact stateAtFuel n (k x) tail rest w)
        (fun {_ _} _ {_ good _ _ _ _} _ _ _ _ k {t} pathPrefix =>
          match t, pathPrefix with
          | _, .root _ => fun _ w => good w
          | _, .down _ tail => fun history w => by
              rcases history with ⟨⟨ch, hch⟩, rest⟩
              cases hch
              exact stateAtFuel n (k ch) tail rest w)
        _ pathPrefix history w

/-- Evaluate the knowledge state predicate of an `RBRKnowledgeTree` at cursor `pathPrefix`,
partial transcript `history`, and intermediate witness `w`. -/
def stateAt {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p t : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    (pathPrefix : Cursor.Spine p t) (history : PartialTranscriptAt roles pathPrefix)
    (w : T.WitnessAt pathPrefix history) : Prop :=
  stateAtFuel pathPrefix.length T pathPrefix history w

@[simp] theorem stateAt_root {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    (history : PartialTranscriptAt roles (.root p)) (w : Wit) :
    T.stateAt (.root p) history w = good w :=
  rfl

/-- Fuel-indexed helper computing `extractStepAt`. -/
def extractStepFuel {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    (n : ℕ) → {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : PrefixDraw roles ProbComp p} → {ε : PrefixError roles p} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    pathPrefix.length = n →
    (history : PartialTranscriptAt roles pathPrefix) →
    (x : Move roles a) →
    T.WitnessAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x) →
    T.WitnessAt pathPrefix history
  | 0, _, _, _, _, _, _, _, T, a, next, pathPrefix, hn, history, x, w =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ _ _ T =>
          ∀ {a : P.A} {next : P.B a → FreeM P Unit}
            (pathPrefix : Cursor.Spine p (.liftBind a next)),
            pathPrefix.length = 0 →
            (history : PartialTranscriptAt roles pathPrefix) →
            (x : Move roles a) →
            T.WitnessAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
              (PartialTranscriptAt.snoc roles pathPrefix history x) →
            T.WitnessAt pathPrefix history)
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ {_ _} pathPrefix => nomatch pathPrefix)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ extractMove _ _ {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ x w => extractMove x w
          | .down _ _ => fun _ _ _ => nomatch hn)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ extractChallenge _ _ {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ x w => extractChallenge x w
          | .down _ _ => fun _ _ _ => nomatch hn)
        a next pathPrefix hn history x w
  | n + 1, _, _, _, _, _, _, _, T, a, next, pathPrefix, hn, history, x, w =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ _ _ T =>
          ∀ {a : P.A} {next : P.B a → FreeM P Unit}
            (pathPrefix : Cursor.Spine p (.liftBind a next)),
            pathPrefix.length = n + 1 →
            (history : PartialTranscriptAt roles pathPrefix) →
            (x : Move roles a) →
            T.WitnessAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
              (PartialTranscriptAt.snoc roles pathPrefix history x) →
            T.WitnessAt pathPrefix history)
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ {_ _} pathPrefix => nomatch pathPrefix)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ _ => nomatch hn
          | .down _ tail => fun history x w => by
              rcases history with ⟨⟨y, hy⟩, rest⟩
              cases hy
              exact extractStepFuel n (k y) tail (Nat.succ.inj hn) rest x w)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ _ => nomatch hn
          | .down _ tail => fun history x w => by
              rcases history with ⟨⟨ch, hch⟩, rest⟩
              cases hch
              exact extractStepFuel n (k ch) tail (Nat.succ.inj hn) rest x w)
        a next pathPrefix hn history x w

/-- Backward one-step witness extractor induced by an `RBRKnowledgeTree`. -/
def extractStepAt {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine p (.liftBind a next))
    (history : PartialTranscriptAt roles pathPrefix)
    (x : Move roles a)
    (w : T.WitnessAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x)) :
    T.WitnessAt pathPrefix history :=
  extractStepFuel pathPrefix.length T pathPrefix rfl history x w

/-- Fuel-indexed helper computing `extractLeafAt`. -/
def extractLeafFuel {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    (n : ℕ) → {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : PrefixDraw roles ProbComp p} → {ε : PrefixError roles p} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    (pathPrefix : Cursor.Spine p (.pure ())) →
    pathPrefix.length = n →
    (history : PartialTranscriptAt roles pathPrefix) →
    W (PartialTranscriptAt.complete roles pathPrefix history) →
    T.WitnessAt pathPrefix history
  | 0, _, _, _, _, _, _, _, T, pathPrefix, hn, history, w =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ W _ _ _ T =>
          ∀ (pathPrefix : Cursor.Spine p (.pure ())),
            pathPrefix.length = 0 →
            (history : PartialTranscriptAt roles pathPrefix) →
            W (PartialTranscriptAt.complete roles pathPrefix history) →
            T.WitnessAt pathPrefix history)
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} extractLeaf _ pathPrefix _ =>
          match pathPrefix with
          | .root _ => fun _ w => extractLeaf w)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ _ pathPrefix hn =>
          match pathPrefix with
          | .down _ _ => fun _ _ => nomatch hn)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ _ pathPrefix hn =>
          match pathPrefix with
          | .down _ _ => fun _ _ => nomatch hn)
        pathPrefix hn history w
  | n + 1, _, _, _, _, _, _, _, T, pathPrefix, hn, history, w =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ W _ _ _ T =>
          ∀ (pathPrefix : Cursor.Spine p (.pure ())),
            pathPrefix.length = n + 1 →
            (history : PartialTranscriptAt roles pathPrefix) →
            W (PartialTranscriptAt.complete roles pathPrefix history) →
            T.WitnessAt pathPrefix history)
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ => nomatch hn)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k pathPrefix hn =>
          match pathPrefix with
          | .down _ tail => fun history w => by
              rcases history with ⟨⟨y, hy⟩, rest⟩
              cases hy
              exact extractLeafFuel n (k y) tail (Nat.succ.inj hn) rest w)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k pathPrefix hn =>
          match pathPrefix with
          | .down _ tail => fun history w => by
              rcases history with ⟨⟨ch, hch⟩, rest⟩
              cases hch
              exact extractLeafFuel n (k ch) tail (Nat.succ.inj hn) rest w)
        pathPrefix hn history w

/-- Leaf witness extractor induced by an `RBRKnowledgeTree`. -/
def extractLeafAt {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    (pathPrefix : Cursor.Spine p (.pure ()))
    (history : PartialTranscriptAt roles pathPrefix)
    (w : W (PartialTranscriptAt.complete roles pathPrefix history)) :
    T.WitnessAt pathPrefix history :=
  extractLeafFuel pathPrefix.length T pathPrefix rfl history w

/-! ### Knowledge soundness obligations for `stateAt` -/

private theorem stateAt_proverMove_fuel {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} :
    (n : ℕ) → {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : PrefixDraw roles ProbComp p} → {ε : PrefixError roles p} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    pathPrefix.length = n →
    (history : PartialTranscriptAt roles pathPrefix) →
    owner roles a = .sender →
    ∀ x wit,
      T.stateAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) wit →
      T.stateAt pathPrefix history (T.extractStepAt pathPrefix history x wit)
  | 0, _, _, _, _, _, _, _, T, a, next, pathPrefix, hn, history, hsender, x, wit, hnext =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ _ _ T =>
          ∀ {a : P.A} {next : P.B a → FreeM P Unit}
            (pathPrefix : Cursor.Spine p (.liftBind a next)),
            pathPrefix.length = 0 →
            (history : PartialTranscriptAt roles pathPrefix) →
            owner roles a = .sender →
            ∀ x wit,
              T.stateAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
                (PartialTranscriptAt.snoc roles pathPrefix history x) wit →
              T.stateAt pathPrefix history (T.extractStepAt pathPrefix history x wit))
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ {_ _} pathPrefix => nomatch pathPrefix)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ hmove _ {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ x wit hnext => hmove x wit hnext
          | .down _ _ => fun _ _ _ _ _ => nomatch hn)
        (fun {_ _} hrec {_ _ _ _ _ _} _ _ _ _ _ {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ hsender _ _ _ => absurd (hrec.symm.trans hsender) (by intro h; cases h)
          | .down _ _ => fun _ _ _ _ _ => nomatch hn)
        a next pathPrefix hn history hsender x wit hnext
  | n + 1, _, _, _, _, _, _, _, T, a, next, pathPrefix, hn, history, hsender, x, wit, hnext =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ _ _ T =>
          ∀ {a : P.A} {next : P.B a → FreeM P Unit}
            (pathPrefix : Cursor.Spine p (.liftBind a next)),
            pathPrefix.length = n + 1 →
            (history : PartialTranscriptAt roles pathPrefix) →
            owner roles a = .sender →
            ∀ x wit,
              T.stateAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
                (PartialTranscriptAt.snoc roles pathPrefix history x) wit →
              T.stateAt pathPrefix history (T.extractStepAt pathPrefix history x wit))
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ {_ _} pathPrefix => nomatch pathPrefix)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ _ _ _ => nomatch hn
          | .down _ tail => fun history hsender x wit hnext => by
              rcases history with ⟨⟨y, hy⟩, rest⟩
              cases hy
              exact stateAt_proverMove_fuel n (k y) tail (Nat.succ.inj hn) rest hsender x wit hnext)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ _ _ _ => nomatch hn
          | .down _ tail => fun history hsender x wit hnext => by
              rcases history with ⟨⟨ch, hch⟩, rest⟩
              cases hch
              exact stateAt_proverMove_fuel n (k ch) tail (Nat.succ.inj hn) rest hsender x wit
                hnext)
        a next pathPrefix hn history hsender x wit hnext

/-- Every prover move preserves truth of `stateAt` backwards along `extractStepAt`. -/
theorem stateAt_proverMove {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine p (.liftBind a next))
    (history : PartialTranscriptAt roles pathPrefix)
    (hsender : owner roles a = .sender)
    (x : Move roles a)
    (wit : T.WitnessAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x))
    (hnext : T.stateAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x) wit) :
    T.stateAt pathPrefix history (T.extractStepAt pathPrefix history x wit) :=
  stateAt_proverMove_fuel pathPrefix.length T pathPrefix rfl history hsender x wit hnext

private theorem stateAt_fullTranscript_fuel {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} :
    (n : ℕ) → {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : PrefixDraw roles ProbComp p} → {ε : PrefixError roles p} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    (pathPrefix : Cursor.Spine p (.pure ())) →
    pathPrefix.length = n →
    (history : PartialTranscriptAt roles pathPrefix) →
    (wit : W (PartialTranscriptAt.complete roles pathPrefix history)) →
    validOut (PartialTranscriptAt.complete roles pathPrefix history) wit →
    T.stateAt pathPrefix history (T.extractLeafAt pathPrefix history wit)
  | 0, _, _, _, _, _, _, _, T, pathPrefix, hn, history, wit, hvalid =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ W validOut _ _ T =>
          ∀ (pathPrefix : Cursor.Spine p (.pure ())),
            pathPrefix.length = 0 →
            (history : PartialTranscriptAt roles pathPrefix) →
            (wit : W (PartialTranscriptAt.complete roles pathPrefix history)) →
            validOut (PartialTranscriptAt.complete roles pathPrefix history) wit →
            T.stateAt pathPrefix history (T.extractLeafAt pathPrefix history wit))
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ hfull pathPrefix _ =>
          match pathPrefix with
          | .root _ => fun _ wit hvalid => hfull wit hvalid)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ _ pathPrefix hn =>
          match pathPrefix with
          | .down _ _ => fun _ _ _ => nomatch hn)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ _ pathPrefix hn =>
          match pathPrefix with
          | .down _ _ => fun _ _ _ => nomatch hn)
        pathPrefix hn history wit hvalid
  | n + 1, _, _, _, _, _, _, _, T, pathPrefix, hn, history, wit, hvalid =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ W validOut _ _ T =>
          ∀ (pathPrefix : Cursor.Spine p (.pure ())),
            pathPrefix.length = n + 1 →
            (history : PartialTranscriptAt roles pathPrefix) →
            (wit : W (PartialTranscriptAt.complete roles pathPrefix history)) →
            validOut (PartialTranscriptAt.complete roles pathPrefix history) wit →
            T.stateAt pathPrefix history (T.extractLeafAt pathPrefix history wit))
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ _ => nomatch hn)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k pathPrefix hn =>
          match pathPrefix with
          | .down _ tail => fun history wit hvalid => by
              rcases history with ⟨⟨y, hy⟩, rest⟩
              cases hy
              exact stateAt_fullTranscript_fuel n (k y) tail (Nat.succ.inj hn) rest wit hvalid)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k pathPrefix hn =>
          match pathPrefix with
          | .down _ tail => fun history wit hvalid => by
              rcases history with ⟨⟨ch, hch⟩, rest⟩
              cases hch
              exact stateAt_fullTranscript_fuel n (k ch) tail (Nat.succ.inj hn) rest wit hvalid)
        pathPrefix hn history wit hvalid

/-- A valid output witness at a complete transcript makes `stateAt` true at `extractLeafAt`. -/
theorem stateAt_fullTranscript {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    (pathPrefix : Cursor.Spine p (.pure ()))
    (history : PartialTranscriptAt roles pathPrefix)
    (wit : W (PartialTranscriptAt.complete roles pathPrefix history))
    (hvalid : validOut (PartialTranscriptAt.complete roles pathPrefix history) wit) :
    T.stateAt pathPrefix history (T.extractLeafAt pathPrefix history wit) :=
  stateAt_fullTranscript_fuel pathPrefix.length T pathPrefix rfl history wit hvalid

private theorem stateAt_challengeBound_fuel {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} :
    (n : ℕ) → {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : PrefixDraw roles ProbComp p} → {ε : PrefixError roles p} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    pathPrefix.length = n →
    (h : owner roles a = .receiver) →
    (history : PartialTranscriptAt roles pathPrefix) →
    letI : MeasurableSpace (Move roles a) := ⊤
    𝒟[prefixSampleAt roles draw pathPrefix h history] {ch | ∃ wit,
      ¬ T.stateAt pathPrefix history (T.extractStepAt pathPrefix history ch wit) ∧
      T.stateAt (pathPrefix.comp (.down (roles.toFunB a ch) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history ch) wit} ≤
      ε pathPrefix h history
  | 0, _, _, _, _, _, _, _, T, a, next, pathPrefix, hn, h, history =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ draw ε T =>
          ∀ {a : P.A} {next : P.B a → FreeM P Unit}
            (pathPrefix : Cursor.Spine p (.liftBind a next)),
            pathPrefix.length = 0 →
            (h : owner roles a = .receiver) →
            (history : PartialTranscriptAt roles pathPrefix) →
            letI : MeasurableSpace (Move roles a) := ⊤
            𝒟[prefixSampleAt roles draw pathPrefix h history] {ch | ∃ wit,
              ¬ T.stateAt pathPrefix history (T.extractStepAt pathPrefix history ch wit) ∧
              T.stateAt (pathPrefix.comp (.down (roles.toFunB a ch) (.root _)))
                (PartialTranscriptAt.snoc roles pathPrefix history ch) wit} ≤
              ε pathPrefix h history)
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ {_ _} pathPrefix => nomatch pathPrefix)
        (fun {_ _} hsender {_ _ _ _ _ _} _ _ _ _ _ {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun h _ => absurd (hsender.symm.trans h) (by intro heq; cases heq)
          | .down _ _ => fun _ _ => nomatch hn)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ hbound _ {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ history => by
              cases history
              exact hbound
          | .down _ _ => fun _ _ => nomatch hn)
        a next pathPrefix hn h history
  | n + 1, _, _, _, _, _, _, _, T, a, next, pathPrefix, hn, h, history =>
      @RBRKnowledgeTree.casesOn P roles
        (fun p _ _ _ _ draw ε T =>
          ∀ {a : P.A} {next : P.B a → FreeM P Unit}
            (pathPrefix : Cursor.Spine p (.liftBind a next)),
            pathPrefix.length = n + 1 →
            (h : owner roles a = .receiver) →
            (history : PartialTranscriptAt roles pathPrefix) →
            letI : MeasurableSpace (Move roles a) := ⊤
            𝒟[prefixSampleAt roles draw pathPrefix h history] {ch | ∃ wit,
              ¬ T.stateAt pathPrefix history (T.extractStepAt pathPrefix history ch wit) ∧
              T.stateAt (pathPrefix.comp (.down (roles.toFunB a ch) (.root _)))
                (PartialTranscriptAt.snoc roles pathPrefix history ch) wit} ≤
              ε pathPrefix h history)
        _ _ _ _ _ _ _ T
        (fun {_ _ _ _ _ _} _ _ {_ _} pathPrefix => nomatch pathPrefix)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ => nomatch hn
          | .down _ tail => fun h history => by
              revert h
              rcases history with ⟨⟨y, hy⟩, rest⟩
              cases hy
              intro h
              exact stateAt_challengeBound_fuel n (k y) tail (Nat.succ.inj hn) h rest)
        (fun {_ _} _ {_ _ _ _ _ _} _ _ _ _ k {_ _} pathPrefix hn =>
          match pathPrefix with
          | .root _ => fun _ _ => nomatch hn
          | .down _ tail => fun h history => by
              revert h
              rcases history with ⟨⟨ch, hch⟩, rest⟩
              cases hch
              intro h
              exact stateAt_challengeBound_fuel n (k ch) tail (Nat.succ.inj hn) h rest)
        a next pathPrefix hn h history

/-- Every receiver cursor satisfies its local knowledge-extraction failure bound. -/
theorem stateAt_challengeBound {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε)
    {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine p (.liftBind a next))
    (h : owner roles a = .receiver)
    (history : PartialTranscriptAt roles pathPrefix) :
    letI : MeasurableSpace (Move roles a) := ⊤
    𝒟[prefixSampleAt roles draw pathPrefix h history] {ch | ∃ wit,
      ¬ T.stateAt pathPrefix history (T.extractStepAt pathPrefix history ch wit) ∧
      T.stateAt (pathPrefix.comp (.down (roles.toFunB a ch) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history ch) wit} ≤
      ε pathPrefix h history :=
  stateAt_challengeBound_fuel pathPrefix.length T pathPrefix rfl h history

end RBRKnowledgeTree

/-! ### `RBRKnowledgeCert` and compilation to `Interactive` RBR knowledge soundness -/

/-- A root-extraction bundle wrapping an `RBRKnowledgeTree`: specifies the root witness type
`WitRoot`, root validity predicate `goodRoot`, `extractRoot : WitRoot → Option WitIn`, and
proof `hroot` showing every `goodRoot` witness extracts a valid input witness. -/
structure RBRKnowledgeCert {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (p : FreeM P Unit) (WitIn : Type) (relIn : WitIn → Prop)
    (W : Generic.Transcript roles p → Type)
    (validOut : (tr : Generic.Transcript roles p) → W tr → Prop)
    (draw : PrefixDraw roles ProbComp p) (ε : PrefixError roles p) : Type (max uA 1) where
  WitRoot : Type
  goodRoot : WitRoot → Prop
  extractRoot : WitRoot → Option WitIn
  hroot : ∀ w, goodRoot w → ∃ wi, extractRoot w = some wi ∧ relIn wi
  tree : RBRKnowledgeTree roles p WitRoot goodRoot W validOut draw ε

namespace RBRKnowledgeCert

/-- Weaken the input relation (`∀ wi, relIn wi → relIn' wi`) and strengthen the leaf validity
predicate (`∀ tr w, validOut' tr w → validOut tr w`). -/
def weaken {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {WitIn : Type} {relIn relIn' : WitIn → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut validOut' : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : PrefixDraw roles ProbComp p} {ε : PrefixError roles p}
    (hrel : ∀ wi, relIn wi → relIn' wi)
    (hval : ∀ tr w, validOut' tr w → validOut tr w)
    (C : RBRKnowledgeCert roles p WitIn relIn W validOut draw ε) :
    RBRKnowledgeCert roles p WitIn relIn' W validOut' draw ε where
  WitRoot := C.WitRoot
  goodRoot := C.goodRoot
  extractRoot := C.extractRoot
  hroot := fun w hw =>
    let ⟨wi, hex, hri⟩ := C.hroot w hw
    ⟨wi, hex, hrel wi hri⟩
  tree := C.tree.weaken (fun _ h => h) hval

/-- Compile an `RBRKnowledgeCert` family into a `KnowledgeStateFunction`. -/
def toKnowledgeStateFunction {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0)
    {StmtIn : Type} {WitIn : StmtIn → Type} {protocol : FreeM P Unit}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol}
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt)
      (W stmt) (validOutput stmt) draw ε) :
    KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput where
  Witness stmt {_} pathPrefix history := (build stmt).tree.WitnessAt pathPrefix history
  toFun stmt {_} pathPrefix history w := (build stmt).tree.stateAt pathPrefix history w
  extractRoot stmt w := (build stmt).extractRoot w
  extractStep stmt {_ _} pathPrefix history x w :=
    (build stmt).tree.extractStepAt pathPrefix history x w
  extractLeaf stmt pathPrefix history w :=
    (build stmt).tree.extractLeafAt pathPrefix history w
  emptyTranscript stmt wit h := (build stmt).hroot wit h
  proverMove pathPrefix history stmt hsender x wit h :=
    (build stmt).tree.stateAt_proverMove pathPrefix history hsender x wit h
  fullTranscript pathPrefix history stmt wit hvalid :=
    (build stmt).tree.stateAt_fullTranscript pathPrefix history wit hvalid

/-- Compile an `RBRKnowledgeCert` family into `Interactive.rbrKnowledgeSoundness`. -/
theorem toRbrKnowledgeSoundness {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {StmtIn : Type} {WitIn : StmtIn → Type} {protocol : FreeM P Unit}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : PrefixDraw roles ProbComp protocol) (ε : PrefixError roles protocol)
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt)
      (W stmt) (validOutput stmt) draw ε) :
    Interactive.rbrKnowledgeSoundness roles protocol relIn validOutput draw ε := by
  refine ⟨toKnowledgeStateFunction roles relIn validOutput build, ?_⟩
  intro stmt a next pathPrefix hrec history
  exact (build stmt).tree.stateAt_challengeBound pathPrefix hrec history

/-- Compile a node-indexed `RBRKnowledgeCert` family into
`Interactive.rbrKnowledgeSoundnessOfNodes`. -/
theorem toRbrKnowledgeSoundnessOfNodes {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0)
    {StmtIn : Type} {WitIn : StmtIn → Type} {protocol : FreeM P Unit}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt)
      (W stmt) (validOutput stmt)
      (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε)) :
    Interactive.rbrKnowledgeSoundnessOfNodes roles protocol relIn validOutput draw ε :=
  toRbrKnowledgeSoundness roles relIn validOutput
    (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε) build

/-- Compile a plain-protocol `RBRKnowledgeCert` family into `Verifier.rbrKnowledgeSoundness`. -/
theorem verifier_rbrKnowledgeSoundness {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Type}
    {W : StmtIn → Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop)
    (draw : PrefixDraw plainRoles ProbComp protocol)
    (ε : PrefixError plainRoles protocol)
    (build : ∀ stmt, RBRKnowledgeCert plainRoles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (fun tr wit => V.validAcceptance impl stmt tr {stmtOut | relOut stmt tr stmtOut wit})
      draw ε) :
    V.rbrKnowledgeSoundness impl relIn relOut draw ε :=
  toRbrKnowledgeSoundness plainRoles relIn _ draw ε build

/-- Compile a node-indexed plain-protocol `RBRKnowledgeCert` family into
`Verifier.rbrKnowledgeSoundnessOfNodes`. -/
theorem verifier_rbrKnowledgeSoundnessOfNodes {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Type}
    {W : StmtIn → Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (build : ∀ stmt, RBRKnowledgeCert plainRoles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (fun tr wit => V.validAcceptance impl stmt tr {stmtOut | relOut stmt tr stmtOut wit})
      (PrefixDraw.ofNodes plainRoles draw) (PrefixError.ofNodes plainRoles ε)) :
    V.rbrKnowledgeSoundnessOfNodes impl relIn relOut draw ε :=
  toRbrKnowledgeSoundnessOfNodes plainRoles relIn _ draw ε build

/-- Compile an oracle-protocol `RBRKnowledgeCert` family into
`OracleVerifier.rbrKnowledgeSoundness`. -/
theorem oracleVerifier_rbrKnowledgeSoundness {protocol : OracleProtocol} {StmtIn StmtOut : Type}
    {In Out : OracleBundle}
    {WitIn : (StmtIn × In.Data) → Type}
    {W : (StmtIn × In.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol)
    (ε : PrefixError oracleRoles protocol)
    (build : ∀ x, RBRKnowledgeCert oracleRoles protocol (WitIn x) (relIn x) (W x)
      (fun tr wit => V.validAcceptance x tr {stmtOut | relOut x tr stmtOut wit})
      (PrefixDraw.ofView draw) ε) :
    V.rbrKnowledgeSoundness relIn relOut draw ε := by
  rw [OracleVerifier.rbrKnowledgeSoundness_iff]
  exact toRbrKnowledgeSoundness oracleRoles relIn _ (PrefixDraw.ofView draw) ε build

/-- Compile a node-indexed oracle-protocol `RBRKnowledgeCert` family into
`OracleVerifier.rbrKnowledgeSoundnessOfNodes`. -/
theorem oracleVerifier_rbrKnowledgeSoundnessOfNodes {protocol : OracleProtocol}
    {StmtIn StmtOut : Type} {In Out : OracleBundle}
    {WitIn : (StmtIn × In.Data) → Type}
    {W : (StmtIn × In.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (build : ∀ x, RBRKnowledgeCert oracleRoles protocol (WitIn x) (relIn x) (W x)
      (fun tr wit => V.validAcceptance x tr {stmtOut | relOut x tr stmtOut wit})
      (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε)) :
    V.rbrKnowledgeSoundnessOfNodes relIn relOut draw ε := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_nodes]
  exact toRbrKnowledgeSoundnessOfNodes oracleRoles relIn _ draw ε build

end RBRKnowledgeCert

end Interactive
