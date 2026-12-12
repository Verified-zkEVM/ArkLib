/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.ProtocolSpec
public import ArkLib.Interactive.Prover
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Challenge samplers

In the papers a public-coin verifier does two things: during the run it sends fresh random
challenges, and at the end it decides. Its challenges never depend on what it has seen. The library
therefore splits the verifier in two. The sampler, defined here, plays the verifier's side during
the run. The decision (`ArkLib.Interactive.Verifier`) reads the whole transcript at the end.

At a challenge node the sampler makes a draw, and at a prover message and at the end of the
protocol it does nothing. `sampler roles protocol draw` takes one computation `draw c` per
challenge node `c` and assumes nothing about it. `Verifier.run` (`ArkLib.Interactive.Execution`)
uses queries to the challenge oracle `challengeSpec` as the draws, and the security experiment
answers those queries, for example with uniform samples. So the uniformity of the challenges is a
property of the experiment, not of the sampler.

## Main definitions

* `sampler roles protocol draw`: the sampler of the protocol `protocol` with the draws `draw`.
* `samplerNode`: the sampler's step at one node.
* `publicCoinSampler`: the sampler in PolyFun's public-coin form, which gives each draw next to the
  rest of the sampler.

## Main statements

* `sampler_message`, `sampler_challenge`: the sampler at a prover message and at a challenge of a
  plain protocol.
* `run_sampler_sender`, `run_sampler_receiver`: a run against the sampler, one node at a time.
* `toCounterpart_publicCoinSampler`, `toCounterpart_publicCoinOracleSampler`: the public-coin
  sampler is `sampler`.
-/

@[expose] public section

universe v uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- The draws of the subtree after the branch `b`, taken from the draws of the whole tree. -/
def childDraw {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type v} (a : P.A) (next : P.B a → FreeM P Unit)
    (draw : (c : ChallengeNode roles (.liftBind a next)) →
      m (challengeSpec roles (.liftBind a next) c)) (b : P.B a)
    (c : ChallengeNode roles (next b)) : m (challengeSpec roles (next b) c) :=
  draw (ChallengeNode.child b c)

/-- The draw at the root of the tree, when the root is a challenge node. -/
def rootDraw {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type v} (a : P.A) (next : P.B a → FreeM P Unit)
    (draw : (c : ChallengeNode roles (.liftBind a next)) →
      m (challengeSpec roles (.liftBind a next) c)) (h : owner roles a = .receiver) :
    m (Move roles a) := draw ⟨.inl ⟨⟩, h⟩

/-- The sampler's step at one node. At a prover move (`sender`) it draws nothing and waits for the
move. At a challenge (`receiver`) it runs `draw` and pairs the drawn value with the continuation. It
assumes nothing about the distribution of `draw`. -/
def samplerNode {m : Type → Type} [Applicative m] {X : Type} {A : X → Type} :
    (role : Interaction.TwoParty.Role) → (role = .receiver → m X) →
    ((x : X) → A x) → m (Choice .counterpart role X A)
  | .sender, _, next => pure next
  | .receiver, draw, next => (fun x => ⟨x, next x⟩) <$> draw rfl

section Nodes

variable {m : Type → Type} [Applicative m]

/-- At a sender node, the sampler returns the continuation unchanged. -/
private theorem cast_samplerNode_sender {X : Type} {B : X → Type} {r : Interaction.TwoParty.Role}
    (h : r = .sender) (draw : r = .receiver → m X) (next : ∀ x, B x) :
    cast (congrArg (fun r => m (Choice .counterpart r X B)) h)
      (samplerNode r draw next) = pure next := by
  subst h
  rfl

/-- At a receiver node, the sampler maps the continuation over the root draw. -/
private theorem cast_samplerNode_receiver {X : Type} {B : X → Type} {r : Interaction.TwoParty.Role}
    (h : r = .receiver) (draw : r = .receiver → m X) (next : ∀ x, B x) :
    cast (congrArg (fun r => m (Choice .counterpart r X B)) h)
      (samplerNode r draw next) = (fun x => ⟨x, next x⟩) <$> draw h := by
  subst h
  rfl

end Nodes

/-- Mapping over the continuations of `samplerNode` changes only the continuations. -/
theorem samplerNode_map {m : Type → Type} [Applicative m] [LawfulApplicative m]
    {X : Type} {A B : X → Type} (role : Interaction.TwoParty.Role)
    (draw : role = .receiver → m X) (next : (x : X) → A x) (f : ∀ x, A x → B x) :
    Choice.map .counterpart role f <$> samplerNode role draw next =
      samplerNode role draw (fun x => f x (next x)) := by
  cases role <;> simp only [samplerNode, Choice.map, LawfulApplicative.map_pure,
    Functor.map_map]

/-- Answering the queries of `samplerNode` answers the queries of its draw. -/
theorem simulateQ_samplerNode {ι : Type} {spec : OracleSpec ι}
    {n : Type → Type} [Monad n] [LawfulMonad n] {X : Type} {A : X → Type}
    (F : QueryImpl spec n) (role : Interaction.TwoParty.Role)
    (draw : role = .receiver → OracleComp spec X) (next : ∀ x, A x) :
    simulateQ F (samplerNode role draw next) =
      samplerNode role (fun h => simulateQ F (draw h)) next := by
  cases role <;> simp only [samplerNode, simulateQ_pure, simulateQ_map]

/-- The sampler of `protocol` in PolyFun's `PureEnd` form, which does nothing at the leaf.
`sampler` is this sampler as a strategy. -/
def samplerEnd {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type} [Monad m] :
    (protocol' : FreeM P Unit) →
    ((c : ChallengeNode roles protocol') → m (challengeSpec roles protocol' c)) →
    PureEnd roles m .counterpart protocol' (fun _ => Unit)
  | .pure _, _ => ⟨⟩
  | .liftBind a next, draw =>
    samplerNode (owner roles a) (rootDraw roles a next draw) (fun x =>
      samplerEnd roles (next (roles.toFunB a x)) (childDraw roles a next draw (roles.toFunB a x)))

/-- The sampler of the protocol `protocol`: the verifier's side of a run, before the decision. At
each challenge node `c` it runs `draw c`, and elsewhere it does nothing. The draws may be any
computations. That challenges are uniform is a property of the experiment that answers them, not an
assumption of the sampler. -/
def sampler {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type} [Monad m] (protocol : FreeM P Unit)
    (draw : (c : ChallengeNode roles protocol) → m (challengeSpec roles protocol c)) :
    Counterpart roles m protocol (fun _ => Unit) := (samplerEnd roles protocol draw).toStrategy

/-- At a node, the sampler makes the node's draw if it is a challenge node, and continues with the
sampler of the subtree that the move selects. -/
theorem sampler_node {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type} [Monad m] [LawfulApplicative m]
    (a : P.A) (next : P.B a → FreeM P Unit)
    (draw : (c : ChallengeNode roles (.liftBind a next)) →
      m (challengeSpec roles (.liftBind a next) c)) :
    sampler roles (.liftBind a next) draw =
      Choice.map .counterpart (owner roles a) (fun x (_ : Unit) =>
        sampler roles (next (roles.toFunB a x)) (childDraw roles a next draw (roles.toFunB a x)))
          <$>
          samplerNode (owner roles a) (rootDraw roles a next draw) (fun _ => PUnit.unit) := by
  simp only [sampler, PureEnd.toStrategy, PureEnd.mapOutput, samplerEnd, samplerNode_map]
  rfl

/-- At a message node, the sampler draws nothing and continues on the sent message. -/
theorem sampler_message {M : Type → Type} [Monad M] [LawfulApplicative M] (X : Type)
    (rest : X → ProtocolSpec)
    (draw : (c : ChallengeNode plainRoles (.liftBind (PlainPos.message X) rest)) →
      M (challengeSpec plainRoles (.liftBind (PlainPos.message X) rest) c)) :
    sampler plainRoles (.liftBind (PlainPos.message X) rest) draw =
      pure (fun x =>
        sampler plainRoles (rest x) (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩)) := by
  change Choice.map .counterpart .sender _ <$> pure _ = _
  erw [LawfulApplicative.map_pure]
  rfl

/-- At a challenge node, the sampler draws the challenge and continues on it. -/
theorem sampler_challenge {M : Type → Type} [Monad M] [LawfulFunctor M] (C : Type)
    (rest : PUnit → ProtocolSpec)
    (draw : (c : ChallengeNode plainRoles (.liftBind (PlainPos.challenge C) rest)) →
      M (challengeSpec plainRoles (.liftBind (PlainPos.challenge C) rest) c)) :
    sampler plainRoles (.liftBind (PlainPos.challenge C) rest) draw =
      (fun x => ⟨x, sampler plainRoles (rest ⟨⟩)
        (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)⟩) <$> draw ⟨.inl ⟨⟩, rfl⟩ := by
  change Choice.map .counterpart .receiver _ <$> (_ <$> _) = _
  erw [Functor.map_map]
  rfl

section SamplerLemmas

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

section Sampler

variable {m : Type → Type} [Monad m]

/-- The sampler passes over a sender node. -/
private theorem sampler_sender [LawfulApplicative m] {a : P.A}
    {next : P.B a → FreeM P Unit}
    (h : owner roles a = .sender)
    (d : (c : ChallengeNode roles (.liftBind a next)) → m (challengeSpec roles (.liftBind a next)
      c)) :
    cast (congrArg (fun r => m (Choice .counterpart r (Move roles a)
      (fun x => Counterpart roles m (next (roles.toFunB a x)) (fun _ => Unit)))) h)
      (sampler roles (.liftBind a next) d) =
    pure fun x => sampler roles (next (roles.toFunB a x))
      fun c => d ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩ := by
  rw [sampler_node, samplerNode_map]
  exact cast_samplerNode_sender h _ _

/-- The sampler draws at a receiver node, then samples the rest of the protocol. -/
private theorem sampler_receiver [LawfulFunctor m] {a : P.A}
    {next : P.B a → FreeM P Unit}
    (h : owner roles a = .receiver)
    (d : (c : ChallengeNode roles (.liftBind a next)) → m (challengeSpec roles (.liftBind a next)
      c)) :
    cast (congrArg (fun r => m (Choice .counterpart r (Move roles a)
      (fun x => Counterpart roles m (next (roles.toFunB a x)) (fun _ => Unit)))) h)
      (sampler roles (.liftBind a next) d) =
    (fun x => ⟨x, sampler roles (next (roles.toFunB a x))
      fun c => d ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩⟩) <$> d ⟨.inl ⟨⟩, h⟩ := by
  change _ = (fun x => (⟨x, sampler roles (next (roles.toFunB a x))
      (childDraw roles a next d (roles.toFunB a x))⟩ :
      (x : Move roles a) × Counterpart roles m (next (roles.toFunB a x)) (fun _ => Unit))) <$>
    rootDraw roles a next d h
  simp only [sampler, PureEnd.toStrategy, PureEnd.mapOutput, samplerEnd]
  generalize rootDraw roles a next d = draw at *
  generalize owner roles a = r at draw h ⊢
  subst h
  simp only [samplerNode, Choice.map, Functor.map_map]
  rfl

/-- At a sender node the prover sends a move, then the rest of the protocol runs. -/
theorem run_sampler_sender [LawfulMonad m] {β : Type} {a : P.A}
    {next : P.B a → FreeM P Unit}
    (h : owner roles a = .sender) {ProverOut : Generic.Transcript roles (.liftBind a next) → Type}
    (p : Focal roles m (.liftBind a next) ProverOut)
    (d : (c : ChallengeNode roles (.liftBind a next)) → m (challengeSpec roles (.liftBind a next)
      c))
    (g : ((tr : Generic.Transcript roles (.liftBind a next)) × ProverOut tr × Unit) → m β) :
    (Interaction.TwoParty.Lens.run (.liftBind a next) p (sampler roles _ d) >>= g) =
      (cast (congrArg (fun r => m (Choice .focal r (Move roles a)
          (fun x => Focal roles m (next (roles.toFunB a x)) (fun tr => ProverOut ⟨x, tr⟩)))) h)
            p >>= fun v =>
        Interaction.TwoParty.Lens.run (next (roles.toFunB a v.1)) v.2
          (sampler roles _ fun c => d ⟨.inr ⟨roles.toFunB a v.1, c.val⟩, c.property⟩) >>= fun r =>
            g ⟨⟨v.1, r.1⟩, r.2.1, r.2.2⟩) := by
  rw [run_node, step_bind]
  refine (step_sender (owner roles a) h _ _ _).trans ?_
  refine bind_congr fun v => ?_
  refine (congrArg (· >>= _) (sampler_sender h d)).trans ?_
  simp only [bind_assoc]
  exact (LawfulMonad.pure_bind (m := m) _ _).trans
    (bind_congr fun _ => LawfulMonad.pure_bind (m := m) _ _)

/-- At a receiver node the prover fixes a reply to each move, the move is drawn, then the rest of
the protocol runs. -/
theorem run_sampler_receiver [LawfulMonad m] {β : Type} {a : P.A}
    {next : P.B a → FreeM P Unit}
    (h : owner roles a = .receiver) {ProverOut : Generic.Transcript roles (.liftBind a next) → Type}
    (p : Focal roles m (.liftBind a next) ProverOut)
    (d : (c : ChallengeNode roles (.liftBind a next)) → m (challengeSpec roles (.liftBind a next)
      c))
    (g : ((tr : Generic.Transcript roles (.liftBind a next)) × ProverOut tr × Unit) → m β) :
    (Interaction.TwoParty.Lens.run (.liftBind a next) p (sampler roles _ d) >>= g) =
      (cast (congrArg (fun r => m (Choice .focal r (Move roles a)
          (fun x => Focal roles m (next (roles.toFunB a x)) (fun tr => ProverOut ⟨x, tr⟩)))) h)
            p >>= fun f =>
        (d ⟨.inl ⟨⟩, h⟩ : m (Move roles a)) >>= fun x =>
        Interaction.TwoParty.Lens.run (next (roles.toFunB a x)) (f x)
          (sampler roles _ fun c => d ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩) >>= fun r =>
            g ⟨⟨x, r.1⟩, r.2.1, r.2.2⟩) := by
  rw [run_node, step_bind]
  refine (step_receiver (owner roles a) h _ _ _).trans ?_
  refine bind_congr fun f => ?_
  refine (congrArg (· >>= _) (sampler_receiver h d)).trans ?_
  simp only [bind_assoc]
  exact (bind_map_left (m := m) _ _ _).trans
    (bind_congr fun _ => bind_congr fun _ => LawfulMonad.pure_bind (m := m) _ _)

end Sampler

end SamplerLemmas

/-- The sampler in PolyFun's public-coin form, which gives each challenge draw next to the rest of
the sampler rather than inside it. PolyFun can therefore replay a run on recorded challenges without
drawing. For plain and oracle protocols, `toCounterpart_publicCoinSampler` and
`toCounterpart_publicCoinOracleSampler` show that its counterpart is `sampler`. -/
def publicCoinSampler {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type} [Monad m] :
    (protocol' : FreeM P Unit) →
    ((c : ChallengeNode roles protocol') → m (challengeSpec roles protocol' c)) →
    PublicCoinCounterpart roles m protocol' (fun _ => Unit)
  | .pure _, _ => ⟨⟩
  | .liftBind a next, draw =>
    match h : owner roles a with
    | .sender => by
      simpa only [PublicCoinCounterpart, StrategyOver, contexts, publicCoinSyntax, h] using
        (fun x => publicCoinSampler roles (next (roles.toFunB a x))
            (fun c => draw ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩) :
          (x : Move roles a) → PublicCoinCounterpart roles m (next (roles.toFunB a x))
            (fun _ => PUnit))
    | .receiver => by
      simpa only [PublicCoinCounterpart, StrategyOver, contexts, publicCoinSyntax, h] using
        ((draw ⟨.inl ⟨⟩, h⟩, fun x => publicCoinSampler roles (next (roles.toFunB a x))
            (fun c => draw ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩)) :
          m (Move roles a) × ((x : Move roles a) → PublicCoinCounterpart roles m (next
            (roles.toFunB a x))
            (fun _ => PUnit)))

/-- For a plain protocol, the counterpart of the public-coin sampler is `sampler`. -/
theorem toCounterpart_publicCoinSampler {m : Type → Type} [Monad m] [LawfulMonad m]
    (protocol' : ProtocolSpec) (draw : (c : ChallengeNode plainRoles protocol') → m (challengeSpec
      plainRoles protocol' c)) :
    (publicCoinSampler plainRoles protocol' draw).toCounterpart = sampler plainRoles protocol'
      draw := by
  induction protocol' using FreeM.rec with
  | pure a => rfl
  | liftBind a next ih =>
    cases a with
    | message X =>
      refine Eq.trans (b := pure fun x => (publicCoinSampler plainRoles (next x)
        (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩)).toCounterpart)
        rfl ?_
      refine Eq.trans ?_ (LawfulApplicative.map_pure _ _).symm
      congr 1
      funext x
      exact ih x _
    | challenge C =>
      refine Eq.trans (b := draw ⟨.inl ⟨⟩, rfl⟩ >>= fun x =>
        pure ⟨x, (publicCoinSampler plainRoles (next ⟨⟩)
          (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)).toCounterpart⟩) rfl ?_
      refine Eq.trans ?_ (Functor.map_map _ _ _).symm
      rw [map_eq_bind_pure_comp]
      congr 1
      funext x
      exact congrArg _ (congrArg _ (ih ⟨⟩ _))

/-- For an oracle protocol, the counterpart of the public-coin sampler is `sampler`. -/
theorem toCounterpart_publicCoinOracleSampler {m : Type → Type} [Monad m] [LawfulMonad m]
    (protocol : OracleProtocolSpec)
    (draw : (c : ChallengeNode oracleRoles protocol) → m (challengeSpec oracleRoles protocol c)) :
    (publicCoinSampler oracleRoles protocol draw).toCounterpart = sampler oracleRoles protocol
      draw := by
  induction protocol using FreeM.rec with
  | pure a => rfl
  | liftBind a next ih =>
    cases a with
    | message X =>
      refine Eq.trans (b := pure fun x => (publicCoinSampler oracleRoles (next x)
        (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩)).toCounterpart)
        rfl ?_
      refine Eq.trans ?_ (LawfulApplicative.map_pure _ _).symm
      congr 1
      funext x
      exact ih x _
    | challenge C =>
      refine Eq.trans (b := draw ⟨.inl ⟨⟩, rfl⟩ >>= fun x =>
        pure ⟨x, (publicCoinSampler oracleRoles (next ⟨⟩)
          (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)).toCounterpart⟩) rfl ?_
      refine Eq.trans ?_ (Functor.map_map _ _ _).symm
      rw [map_eq_bind_pure_comp]
      congr 1
      funext x
      exact congrArg _ (congrArg _ (ih ⟨⟩ _))
    | oracle X I =>
      refine Eq.trans (b := pure fun _ => (publicCoinSampler oracleRoles (next ⟨⟩)
        (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)).toCounterpart)
        rfl ?_
      refine Eq.trans ?_ (LawfulApplicative.map_pure _ _).symm
      congr 1
      funext x
      exact ih ⟨⟩ _

end Interactive
