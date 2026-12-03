/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Soundness
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.Interactive.Security.Soundness
public import ArkLib.Interactive.Security.Composition.Experiment
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Round-by-round soundness implies soundness

The paper statement is: if `V` is round-by-round sound with errors `ε_i`, it is sound with error
`∑ ε_i`. The proof is a union bound. Classical runs use coins, world and challenges in that order.
A verifier reaches the world through its embedding. On a false input the state starts false.
Every accepting run ends at a true state, so some challenge turned the state from false to true.
Each such challenge has probability at most its error.

## The main results

* `Verifier.soundness_of_rbrSoundness` proves `Verifier.soundness` for plain verifiers.
  `OracleVerifier.soundness_of_rbrSoundness` proves `OracleVerifier.soundness` for oracle
  verifiers. The error is `⨆ path, ∑ c ∈ challengeNodesOn sig s path, ε c`, where `sig` is
  `plainRoles` for a plain verifier and `oracleRoles` for an oracle verifier. A protocol may
  branch on the prover's messages. The sum therefore runs over the challenge nodes of one
  shape path, and the bound takes the worst path.
* The `_tsum` forms bound this by the sum of all node errors, and the `_uniform` forms by
  `k • e` when every node error is at most `e` and every path has at most `k` challenges.
* The `soundnessWith_of_rbrSoundness` and `soundnessUsing_of_rbrSoundness` forms give the bound
  under interpretations that preserve the prescribed challenge distributions.

## The proof

* An escape (`EscapeAlong`) is a challenge on a completed transcript where the state goes from
  false to true. `StateFunction.escapeAlong` shows that every accepting run on a false input has
  one.
* A flip (`ReceiverPrefix.Flips`) is the same event at one receiver prefix. `flip_random_*`
  bound it by the node error, also when the prefix before the challenge is random, or chosen
  together with the node by a program that may fail.
* `prEvent_runPrefixChallenges_le` sums the flip bounds along the run, for any role assignment,
  any lawful monad with a probability semantics, and challenges that may read the prefix.
  `prEvent_runPrefixChallenges_soundness` adds a final step after the interaction. It assumes
  that positive probability of the final event implies the state function's acceptance event.
  The verifier theorems do not use either lemma: they apply `prEvent_run_state_le_of_local` to
  the run with the verifier's decision as its continuation.

At `oracleRoles` the prefix contains the oracle messages, so a prefix-dependent challenge in the
generic bound may read data that an oracle verifier sees only through queries in its decision.

## Relation to the public-coin bound

Chiesa and Yogev [ChiesaYogev2024, Definition 31.1.2 and Claim 31.1.3] define round-by-round
soundness of a public-coin IOP by a local flip condition and bound its soundness error by the sum
of the round errors. Chiesa, Manohar and Spooner [CMS19, Definition 8.4] state the local condition
at each fixed prefix. The bound here charges only the challenge nodes on a shape path and takes the
supremum over paths, so different public branches may contain different challenges. Each draw may
follow any prescribed law, and the run may lose mass in a subprobability monad. With a
rank-indexed error, `iSup_sum_challengeNodesOn_le_rank_sum` recovers the classical finite sum when
the ranks are distinct along each path and lie in a fixed range.

## References

* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Chiesa, A., Manohar, P., and Spooner, N., *Succinct Arguments in the Quantum Random Oracle
    Model*][CMS19]
-/

@[expose] public section

universe uA v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

section Escape

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)

/-- The challenge nodes met along a shape path. -/
def challengeNodesOn : (s : FreeM P Unit) → Path s → Finset (ChallengeNode l s)
  | .pure _, _ => ∅
  | .liftBind a next, ⟨b, p⟩ =>
    let rest := (challengeNodesOn (next b) p).map
      ⟨fun c => ⟨.inr ⟨b, c.val⟩, c.property⟩, fun c c' h => Subtype.ext (by
        have h' := congrArg Subtype.val h
        dsimp only at h'
        injection h' with h'
        injection h' with _ h')⟩
    match h : owner l a with
    | .receiver => .cons ⟨.inl ⟨⟩, h⟩ rest (by
        rw [Finset.mem_map]
        rintro ⟨c, -, hc⟩
        exact Sum.inr_ne_inl (congrArg Subtype.val hc))
    | .sender => rest

/-- Some receiver node on the transcript turns the state from false to true. -/
def EscapeAlong : (s : FreeM P Unit) →
    (∀ {t : FreeM P Unit}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Prop) →
    Transcript l s → Prop
  | .pure _, _, _ => False
  | .liftBind a next, G, ⟨x, tr⟩ =>
    (owner l a = .receiver ∧ ¬ G (.root _) ⟨⟩ ∧
      G (.down (l.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩) ∨
    EscapeAlong (next (l.toFunB a x))
      (fun sp history => G (.down (l.toFunB a x) sp) ⟨⟨x, rfl⟩, history⟩) tr

/-- A family false at the root, kept false by sender moves and false only at rejected leaves,
has an escape (`EscapeAlong`) along every accepted transcript. -/
theorem escapeAlong_of_accepts (s : FreeM P Unit) :
    ∀ (G : ∀ {t : FreeM P Unit}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Prop)
      (accepts : Transcript l s → Prop),
      (∀ {a next} (sp : Cursor.Spine s (.liftBind a next)) history, owner l a = .sender →
        ¬ G sp history → ∀ x,
          ¬ G (sp.comp (.down (l.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc l sp history x)) →
      (∀ (sp : Cursor.Spine s (.pure ⟨⟩)) history,
        ¬ G sp history → ¬ accepts (PartialTranscriptAt.complete l sp history)) →
      ¬ G (.root s) ⟨⟩ → ∀ tr, accepts tr → EscapeAlong l s G tr := by
  induction s using FreeM.rec with
  | pure u =>
    cases u
    intro G accepts _ hleaf hroot tr hacc
    exact hleaf (.root _) ⟨⟩ hroot hacc
  | liftBind a next ih =>
    intro G accepts hsend hleaf hroot tr hacc
    rcases tr with ⟨x, tr⟩
    by_cases hx : G (.down (l.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩
    · left
      refine ⟨?_, hroot, hx⟩
      cases hown : owner l a with
      | sender => exact absurd hx (hsend (.root _) ⟨⟩ hown hroot x)
      | receiver => rfl
    · right
      exact ih (l.toFunB a x) (fun sp history => G (.down (l.toFunB a x) sp) ⟨⟨x, rfl⟩, history⟩)
        (fun tr => accepts ⟨x, tr⟩)
        (fun sp history hown hG y => hsend (.down _ sp) ⟨⟨x, rfl⟩, history⟩ hown hG y)
        (fun sp history hG => hleaf (.down _ sp) ⟨⟨x, rfl⟩, history⟩ hG) hx tr hacc

/-- On an accepted transcript of a false admissible statement, some challenge node on the path
turns the state from false to true. -/
theorem StateFunction.escapeAlong {s : FreeM P Unit} {S : Type}
    {admissible language : S → Prop} {accepts : S → Transcript l s → Prop}
    (F : StateFunction l s S admissible language accepts) {stmt : S}
    (hadm : admissible stmt) (hlang : ¬ language stmt) {tr : Transcript l s}
    (hacc : accepts stmt tr) :
    EscapeAlong l s (fun sp history => F.toFun sp history stmt) tr :=
  escapeAlong_of_accepts l s (fun sp history => F.toFun sp history stmt) (accepts stmt)
    (fun sp history hown hG x => F.proverMove sp history stmt hown hG x)
    (fun sp history hG => F.fullTranscript sp history stmt hG) (fun h => hlang (F.emptyTranscript
      stmt hadm h)) tr hacc

/-- A receiver node reached by a structural cursor, with the full moves before it. -/
structure ReceiverPrefix (s : FreeM P Unit) where
  /-- The position at the node. -/
  pos : P.A
  /-- The subtrees after the node. -/
  next : P.B pos → FreeM P Unit
  /-- The structural cursor from the root to the node. -/
  spine : Cursor.Spine s (.liftBind pos next)
  /-- The receiver owns the node. -/
  receiver : owner l pos = .receiver
  /-- The full moves before the node, including erased oracle messages. -/
  history : PartialTranscriptAt l spine

/-- The challenge node at which a receiver prefix ends. -/
abbrev ReceiverPrefix.node {s : FreeM P Unit} (pfx : ReceiverPrefix l s) :
    ChallengeNode l s :=
  spineChallenge l pfx.spine pfx.receiver

/-- A fresh move at the end of a receiver prefix turns the state from false to true. -/
abbrev ReceiverPrefix.Flips {s : FreeM P Unit}
    (G : ∀ {t : FreeM P Unit}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Prop)
    (pfx : ReceiverPrefix l s) (x : Move l pfx.pos) : Prop :=
  ¬ G pfx.spine pfx.history ∧
    G (pfx.spine.comp (.down (l.toFunB pfx.pos x) (.root _)))
      (PartialTranscriptAt.snoc l pfx.spine pfx.history x)

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)

/-- At a fixed receiver node, a flip averaged over a random full prefix before the node has
probability at most any bound on the flip probability at each prefix. -/
theorem flip_random_history_le {α : Type} {s : FreeM P PUnit}
    (G : ∀ {t : FreeM P PUnit}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Prop)
    (draw : QueryImpl (challengeSpec l s) ProbComp) {a : P.A} {next : P.B a → FreeM P PUnit}
    (sp : Cursor.Spine s (.liftBind a next)) (h : owner l a = .receiver) {e : ℝ≥0∞}
    (hlocal : ∀ history : PartialTranscriptAt l sp,
      letI : MeasurableSpace (Move l a) := ⊤
      𝒟[sampleAt l draw sp h] {x | ¬ G sp history ∧
        G (sp.comp (.down (l.toFunB a x) (.root _))) (PartialTranscriptAt.snoc l sp history x)} ≤ e)
    (author : ProbComp α) (prefixOf : α → PartialTranscriptAt l sp) :
    Pr{let y ← author; let x ← sampleAt l draw sp h}[¬ G sp (prefixOf y) ∧
      G (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp (prefixOf y) x)] ≤ e := by
  let : MeasurableSpace (Move l a) := ⊤
  have bound := prEvent_bind_le_of_forall_le author (fun y => (fun x => ¬ G sp (prefixOf y) ∧
    G (sp.comp (.down (l.toFunB a x) (.root _))) (PartialTranscriptAt.snoc l sp (prefixOf y) x)) <$>
      sampleAt l draw sp h) (fun z => z) (ε := e) fun y => by
    rw [prEvent_map, prEvent_eq_evalDist (α := Move l a) _ _ measurable_from_top]
    exact hlocal (prefixOf y)
  rwa [id_map'] at bound

/-- A flip at a receiver prefix has probability at most a model's bound `e`. The hypotheses are
that every event on the encoded move `encode x` has the same probability under `action` as under
`sample`, and that the flip is the model event `modelEvent` on the encoded move. The model's
sample and encoding may both depend on the full prefix. -/
theorem ReceiverPrefix.flip_le_of_encoded_marginals
    {m : Type → Type v} [Monad m] [EvalDistSemantics m] {s : FreeM P PUnit}
    (G : ∀ {t : FreeM P PUnit}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Prop)
    (pfx : ReceiverPrefix l s) (action : m (Move l pfx.pos))
    {Result : Type} (sample : ProbComp Result) (encode : Move l pfx.pos → Result)
    (modelEvent : Result → Prop) {e : ℝ≥0∞}
    (marginals : ∀ event : Result → Prop,
      Pr{let x ← action}[event (encode x)] =
        Pr{let r ← sample}[event r])
    (extension : ∀ x, pfx.Flips l G x ↔ modelEvent (encode x))
    (localBound : Pr{let r ← sample}[modelEvent r] ≤ e) :
    Pr{let x ← action}[pfx.Flips l G x] ≤ e := by
  have events : pfx.Flips l G = fun x => modelEvent (encode x) :=
    funext fun x => propext (extension x)
  rw [events, marginals]
  exact localBound

/-- A possibly failing program `author` selects `a`, then `sample a` draws a result and the
event `event a` is tested. If each `event a` has probability at most `error a ≤ e`, the whole
program reports the event with probability at most `e`. Author failure contributes no mass, and
no node-indexed sampler is needed. -/
theorem flip_random_model_le {α : Type} (author : OptionT ProbComp α)
    {Result : α → Type} (sample : (a : α) → ProbComp (Result a))
    (event : (a : α) → Result a → Prop) (error : α → ℝ≥0∞) {e : ℝ≥0∞}
    (hlocal : ∀ a, Pr{let x ← sample a}[event a x] ≤ error a)
    (herror : ∀ a, error a ≤ e) :
    Pr{let flip ← (author >>= fun a => event a <$> OptionT.lift (sample a))}[flip] ≤ e := by
  have bound := prEvent_bind_le_of_forall_le author
    (fun a => event a <$> OptionT.lift (sample a)) id (ε := e) fun a => by
      rw [prEvent_map, OptionT.prEvent_lift]
      exact (hlocal a).trans (herror a)
  simpa only [prEvent_norm, id_eq] using bound

/-- A possibly failing author selects a receiver node and a full prefix before it, then a fresh
move is drawn at the selected node. If every node bounds the flip probability at each of its
prefixes by its error, and each selectable node has error at most `e`, the flip has probability at
most `e`. Author failure contributes no mass. -/
theorem flip_random_prefix_le {α : Type} {s : FreeM P PUnit}
    (G : ∀ {t : FreeM P PUnit}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Prop)
    (draw : QueryImpl (challengeSpec l s) ProbComp) (ε : ChallengeNode l s → ℝ≥0∞)
    (hlocal : ∀ (a : P.A) (next : P.B a → FreeM P PUnit)
      (sp : Cursor.Spine s (.liftBind a next)) (h : owner l a = .receiver)
      (history : PartialTranscriptAt l sp),
      letI : MeasurableSpace (Move l a) := ⊤
      𝒟[sampleAt l draw sp h] {x | ¬ G sp history ∧
        G (sp.comp (.down (l.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc l sp history x)} ≤ ε (spineChallenge l sp h))
    (author : OptionT ProbComp α) (select : α → ReceiverPrefix l s) {e : ℝ≥0∞}
    (hselect : ∀ y, ε (select y).node ≤ e) :
    Pr{let flip ← (author >>= fun y => (select y).Flips l G <$>
      OptionT.lift (sampleAt l draw (select y).spine (select y).receiver))}[flip] ≤ e := by
  have bound := prEvent_bind_le_of_forall_le author (fun y => (select y).Flips l G <$>
    OptionT.lift (sampleAt l draw (select y).spine (select y).receiver)) id (ε := e) fun y => by
      let : MeasurableSpace (Move l (select y).pos) := ⊤
      rw [prEvent_map, OptionT.prEvent_lift,
        prEvent_eq_evalDist (α := Move l (select y).pos) _ _ measurable_from_top]
      exact (hlocal _ _ (select y).spine (select y).receiver (select y).history).trans
        (hselect y)
  simpa only [prEvent_norm, id_eq] using bound

end Escape

section Run

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}

/-- The node errors along a path through a sender node are those of the subpath. -/
theorem sum_challengeNodesOn_sender {a : P.A} {next : P.B a → FreeM P Unit}
    (h : owner l a = .sender) (ε : ChallengeNode l (.liftBind a next) → ℝ≥0∞) (b : P.B a)
    (path : Path (next b)) :
    ∑ c ∈ challengeNodesOn l (.liftBind a next) ⟨b, path⟩, ε c =
      ∑ c ∈ challengeNodesOn l (next b) path, ε ⟨.inr ⟨b, c.val⟩, c.property⟩ := by
  simp only [challengeNodesOn]
  split
  · rename_i h'
    cases h.symm.trans h'
  · exact Finset.sum_map _ _ _

/-- The node errors along a path through a receiver node are the node's error plus those of
the subpath. -/
theorem sum_challengeNodesOn_receiver {a : P.A} {next : P.B a → FreeM P Unit}
    (h : owner l a = .receiver) (ε : ChallengeNode l (.liftBind a next) → ℝ≥0∞) (b : P.B a)
    (path : Path (next b)) :
    ∑ c ∈ challengeNodesOn l (.liftBind a next) ⟨b, path⟩, ε c =
      ε ⟨.inl ⟨⟩, h⟩ + ∑ c ∈ challengeNodesOn l (next b) path, ε ⟨.inr ⟨b, c.val⟩, c.property⟩ := by
  simp only [challengeNodesOn]
  split
  · rw [Finset.sum_cons, Finset.sum_map]
    rfl
  · rename_i h'
    cases h.symm.trans h'

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly}

/-- Sampling at the root receiver node is the root draw. -/
private theorem sampleAt_root {a : P.A} {next : P.B a → FreeM P PUnit}
    (draw : QueryImpl (challengeSpec l (.liftBind a next)) ProbComp)
    (h : owner l a = .receiver) :
    sampleAt l draw (.root _) h = (draw ⟨.inl ⟨⟩, h⟩ : ProbComp (Move l a)) :=
  LawfulFunctor.id_map _

private theorem prEvent_state_map {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β σ : Type}
    (c : StateT σ m α) (f : α → β) (st : σ) (event : β → Prop) :
    Pr{let x ← (f <$> c).run' st}[event x] =
      Pr{let x ← c.run' st}[event (f x)] := by
  rw [StateT.run'_map', prEvent_map]

private theorem prEvent_state_run' {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α σ : Type}
    (c : StateT σ m α) (st : σ) (event : α → Prop) :
    Pr{let x ← c.run' st}[event x] = Pr{let x ← c.run st}[event x.1] := by
  rw [StateT.run'_eq, prEvent_map]

/-- Interpret a challenge at a cursor and transport its move to the cursor's position. -/
def challengeActionAt {m : Type → Type v} [Monad m] {ι : Type} {spec : OracleSpec ι}
    {σ : Type} {t : FreeM P PUnit} (H : QueryImpl spec (StateT σ m))
    (d : (c : ChallengeNode l t) → OracleComp spec (challengeSpec l t c))
    {a : P.A} {next : P.B a → FreeM P PUnit}
    (sp : Cursor.Spine t (.liftBind a next)) (h : owner l a = .receiver) :
    StateT σ m (Move l a) :=
  (fun x => Eq.mp (congrArg (Move l) (spineNode_position sp)) x) <$>
    simulateQ H (d (spineChallenge l sp h))

/-- If the interpreted challenge programs `d` give every event the probability it has under
`draw`, at every node and state, then `challengeActionAt H d` gives every event the probability
it has under `sampleAt l draw`. -/
theorem challengeActionAt_marginals {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {spec : OracleSpec ι} {t : FreeM P PUnit}
    (H : QueryImpl spec (StateT σ m))
    (d : (c : ChallengeNode l t) → OracleComp spec (challengeSpec l t c))
    (draw : QueryImpl (challengeSpec l t) ProbComp)
    (marginals : ∀ c st (event : challengeSpec l t c → Prop),
      Pr{let x ← (simulateQ H (d c)).run' st}[event x] = Pr{let x ← draw c}[event x])
    {a : P.A} {next : P.B a → FreeM P PUnit}
    (sp : Cursor.Spine t (.liftBind a next)) (h : owner l a = .receiver)
    (st : σ) (event : Move l a → Prop) :
    Pr{let x ← (challengeActionAt H d sp h).run' st}[event x] =
      Pr{let x ← sampleAt l draw sp h}[event x] :=
  (prEvent_state_map (simulateQ H (d (spineChallenge l sp h))) _ st _).trans
    ((marginals (spineChallenge l sp h) st _).trans
      (prEvent_map (draw (spineChallenge l sp h)) _ event).symm)

/-- The root cursor does not change the type of the interpreted move. -/
private theorem challengeActionAt_root {m : Type → Type v} [Monad m] [LawfulMonad m]
    {ι σ : Type} {spec : OracleSpec ι} {a : P.A} {next : P.B a → FreeM P PUnit}
    (H : QueryImpl spec (StateT σ m))
    (d : (c : ChallengeNode l (.liftBind a next)) →
      OracleComp spec (challengeSpec l (.liftBind a next) c)) (h : owner l a = .receiver) :
    challengeActionAt H d (.root (.liftBind a next)) h = simulateQ H (d ⟨.inl ⟨⟩, h⟩) :=
  LawfulFunctor.id_map _

/-- A run whose continuation accepts only after an escape accepts with probability at most the
supremum, over shape paths, of the summed node errors along the path. -/
theorem prEvent_run_state_le_of_local {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec (StateT σ m)) (ev : β → Prop) (t : FreeM P PUnit) :
    ∀ {Out : Transcript l t → Type}
      (G : ∀ {t' : FreeM P PUnit}, (sp : Cursor.Spine t t') → PartialTranscriptAt l sp → Prop)
      (ε : ChallengeNode l t → ℝ≥0∞)
      (d : (c : ChallengeNode l t) → OracleComp spec (challengeSpec l t c))
      (k : (tr : Transcript l t) → Out tr → OracleComp spec β),
      (∀ (a : P.A) (next : P.B a → FreeM P PUnit)
        (sp : Cursor.Spine t (.liftBind a next)) (h : owner l a = .receiver)
        (history : PartialTranscriptAt l sp) (st : σ),
        Pr{let x ← (challengeActionAt H d sp h).run' st}[¬ G sp history ∧
          G (sp.comp (.down (l.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc l sp history x)] ≤ ε (spineChallenge l sp h)) →
      (∀ tr out st, ¬ EscapeAlong l t G tr →
        Pr{let y ← (simulateQ H (k tr out)).run' st}[ev y] = 0) →
      ∀ (p : Focal l (OracleComp spec) t Out) (st : σ),
      Pr{let y ← (simulateQ H (Interaction.TwoParty.Lens.run t p (sampler l t d) >>=
          fun r => k r.1 r.2.1)).run' st}[ev y] ≤
        ⨆ path : Path t, ∑ c ∈ challengeNodesOn l t path, ε c := by
  induction t using FreeM.rec with
  | pure u =>
    cases u
    intro Out G ε d k hlocal hk p st
    refine le_trans ?_ zero_le
    have hrun : (Interaction.TwoParty.Lens.run (.pure ⟨⟩ : FreeM P PUnit) p (sampler l _ d) >>=
        fun r => k r.1 r.2.1) = p >>= k ⟨⟩ := by
      refine (congrArg (fun x => x >>= fun r => k r.1 r.2.1)
        (run_done (l := l) (OutC := fun _ => PUnit) p
        (sampler l (.pure ⟨⟩) d : OracleComp spec PUnit))).trans ?_
      refine (bind_assoc _ _ _).trans (bind_congr fun out => ?_)
      exact LawfulMonad.pure_bind _ _
    rw [hrun, simulateQ_bind, StateT.run'_bind']
    exact prEvent_bind_le_of_forall_le _ _ _ fun z => (hk ⟨⟩ z.1 z.2 id).le
  | liftBind a next ih =>
    intro Out G ε d k hlocal hk p st
    -- The induction hypothesis below the move `x`, with every index shifted past the node.
    have hsub := fun (x : Move l a) hk'
        (q : Focal l (OracleComp spec) (next (l.toFunB a x)) (fun tr => Out ⟨x, tr⟩))
        (st' : σ) => ih (l.toFunB a x)
      (fun sp history => G (.down (l.toFunB a x) sp) ⟨⟨x, rfl⟩, history⟩)
      (fun c => ε ⟨.inr ⟨l.toFunB a x, c.val⟩, c.property⟩)
      (fun c => d ⟨.inr ⟨l.toFunB a x, c.val⟩, c.property⟩) (fun tr out => k ⟨x, tr⟩ out)
      (fun a' next' sp h history st => hlocal a' next' (.down _ sp) h ⟨⟨x, rfl⟩, history⟩ st)
      hk' q st'
    rcases (show owner l a = .sender ∨ owner l a = .receiver by
      cases owner l a <;> simp) with hown | hown
    · rw [run_sampler_sender hown, simulateQ_bind, StateT.run'_bind']
      refine prEvent_bind_le_of_forall_le _ _ _ fun z => ?_
      refine (hsub z.1.1 (fun tr out st hne => hk ⟨z.1.1, tr⟩ out st fun hesc =>
          hesc.elim (fun h => nomatch h.1.symm.trans hown) hne) z.1.2 z.2).trans ?_
      refine iSup_le fun path => le_iSup_of_le ⟨l.toFunB a z.1.1, path⟩ ?_
      rw [sum_challengeNodesOn_sender hown]
    · obtain ⟨q, hq⟩ : ∃ q : OracleComp spec ((x : Move l a) →
          Focal l (OracleComp spec) (next (l.toFunB a x)) (fun tr => Out ⟨x, tr⟩)),
          cast (congrArg (fun r => OracleComp spec (Choice .focal r (Move l a)
            (fun x => Focal l (OracleComp spec) (next (l.toFunB a x))
              (fun tr => Out ⟨x, tr⟩)))) hown) p = q := ⟨_, rfl⟩
      rw [run_sampler_receiver hown, hq, simulateQ_bind, StateT.run'_bind']
      simp only [simulateQ_bind H (d ⟨.inl ⟨⟩, hown⟩),
        StateT.run'_bind' (simulateQ H (d ⟨.inl ⟨⟩, hown⟩))]
      rcases isEmpty_or_nonempty (Path (FreeM.liftBind a next)) with hempty | hne
      · refine le_trans ?_ zero_le
        refine prEvent_bind_le_of_forall_le _ _ _ fun z =>
          prEvent_bind_le_of_forall_le _ _ _ fun w => ?_
        let x := w.1
        have : IsEmpty (Transcript l (next (l.toFunB a x))) :=
          ⟨fun tr => hempty.false ⟨_, tr.path⟩⟩
        refine (hsub x (fun tr => isEmptyElim tr) _ w.2).trans ?_
        have : IsEmpty (Path (next (l.toFunB a x))) := ⟨fun path => hempty.false ⟨_, path⟩⟩
        rw [iSup_of_empty]
        exact bot_le
      · refine prEvent_bind_le_of_forall_le _ _ _ fun z => ?_
        refine (prEvent_bind_le_prEvent_add
          ((simulateQ H (d ⟨.inl ⟨⟩, hown⟩)).run z.2)
          (fun w => (simulateQ H (Interaction.TwoParty.Lens.run (next (l.toFunB a w.1))
            (z.1 w.1) (sampler l _ fun c => d ⟨.inr ⟨l.toFunB a w.1, c.val⟩, c.property⟩) >>=
              fun r => k ⟨w.1, r.1⟩ r.2.1)).run' w.2)
          (fun w => ¬ G (.root _) ⟨⟩ ∧
            G (.down (l.toFunB a w.1) (.root _)) ⟨⟨w.1, rfl⟩, ⟨⟩⟩) ev
          (ε := ⨆ path : Path (FreeM.liftBind a next),
            ∑ c ∈ challengeNodesOn l (next path.1) path.2,
              ε ⟨.inr ⟨path.1, c.val⟩, c.property⟩)
          fun w hx => (hsub w.1 (fun tr out st hne => hk ⟨w.1, tr⟩ out st fun hesc =>
            hesc.elim (fun h => hx ⟨h.2.1, h.2.2⟩) hne) _ w.2).trans
            (iSup_le fun path => le_iSup_of_le ⟨l.toFunB a w.1, path⟩ le_rfl)).trans ?_
        have hflip := hlocal a next (.root _) hown ⟨⟩ z.2
        rw [challengeActionAt_root] at hflip
        have hflip' : Pr{let w ← (simulateQ H (d ⟨.inl ⟨⟩, hown⟩)).run z.2}[
            ¬ G (.root _) ⟨⟩ ∧ G (.down (l.toFunB a w.1) (.root _))
              ⟨⟨w.1, rfl⟩, ⟨⟩⟩] ≤ ε ⟨.inl ⟨⟩, hown⟩ := by
          exact (prEvent_state_run' (simulateQ H (d ⟨.inl ⟨⟩, hown⟩)) z.2 _).symm.le.trans hflip
        refine (add_le_add hflip' le_rfl).trans ?_
        rw [ENNReal.add_iSup]
        exact iSup_le fun path => le_iSup_of_le path
          (le_of_eq (sum_challengeNodesOn_receiver hown ε path.1 path.2).symm)

/-- `prEvent_run_state_le_of_local` with the local bound stated for `draw`. Assume that the
interpreted challenge programs `d` give every event the probability it has under `draw`, from
every state, and that every flip under `draw` has probability at most its node error. Assume also
that the continuation gives `ev` positive probability only after an escape. Then the run gives
`ev` probability at most the supremum, over shape paths, of the summed node errors. -/
theorem prEvent_run_state_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec (StateT σ m)) (ev : β → Prop) (t : FreeM P PUnit) :
    ∀ {Out : Transcript l t → Type}
      (G : ∀ {t' : FreeM P PUnit}, (sp : Cursor.Spine t t') → PartialTranscriptAt l sp → Prop)
      (draw : QueryImpl (challengeSpec l t) ProbComp)
      (ε : ChallengeNode l t → ℝ≥0∞)
      (d : (c : ChallengeNode l t) → OracleComp spec (challengeSpec l t c))
      (k : (tr : Transcript l t) → Out tr → OracleComp spec β),
      (∀ c st (event : challengeSpec l t c → Prop),
        Pr{let x ← (simulateQ H (d c)).run' st}[event x] =
          Pr{let x ← draw c}[event x]) →
      (∀ (a : P.A) (next : P.B a → FreeM P PUnit)
        (sp : Cursor.Spine t (.liftBind a next)) (h : owner l a = .receiver)
        (history : PartialTranscriptAt l sp),
        letI : MeasurableSpace (Move l a) := ⊤
        𝒟[sampleAt l draw sp h] {x | ¬ G sp history ∧
          G (sp.comp (.down (l.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc l sp history x)} ≤ ε (spineChallenge l sp h)) →
      (∀ tr out st, ¬ EscapeAlong l t G tr →
        Pr{let y ← (simulateQ H (k tr out)).run' st}[ev y] = 0) →
      ∀ (p : Focal l (OracleComp spec) t Out) (st : σ),
      Pr{let y ← (simulateQ H (Interaction.TwoParty.Lens.run t p (sampler l t d) >>=
          fun r => k r.1 r.2.1)).run' st}[ev y] ≤
        ⨆ path : Path t, ∑ c ∈ challengeNodesOn l t path, ε c := by
  intro Out G draw ε d k hd hlocal hk p st
  apply prEvent_run_state_le_of_local H ev t G ε d k _ hk p st
  intro a next sp h history st
  let event : Move l a → Prop := fun x => ¬ G sp history ∧
    G (sp.comp (.down (l.toFunB a x) (.root _))) (PartialTranscriptAt.snoc l sp history x)
  let : MeasurableSpace (Move l a) := ⊤
  calc
    _ = Pr{let x ← sampleAt l draw sp h}[event x] :=
      challengeActionAt_marginals H d draw hd sp h st event
    _ ≤ _ := by
      rw [prEvent_eq_evalDist_of_discrete]
      exact hlocal a next sp h history

/-- `prEvent_run_state_le` for a stateless interpretation `H` in any lawful monad with a
probability semantics. If the interpreted challenge programs give every event the probability it
has under `draw`, and every flip under `draw` has probability at most its node error, then `ev`
has probability at most the supremum, over shape paths, of the summed node errors. The prover and
the final continuation may fail. No attachment or losslessness is required. -/
theorem prEvent_run_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec m) (ev : β → Prop) (t : FreeM P PUnit)
    {Out : Transcript l t → Type}
    (G : ∀ {t' : FreeM P PUnit}, (sp : Cursor.Spine t t') → PartialTranscriptAt l sp → Prop)
    (draw : QueryImpl (challengeSpec l t) ProbComp)
    (ε : ChallengeNode l t → ℝ≥0∞)
    (d : (c : ChallengeNode l t) → OracleComp spec (challengeSpec l t c))
    (k : (tr : Transcript l t) → Out tr → OracleComp spec β)
    (hd : ∀ c (event : challengeSpec l t c → Prop),
      Pr{let x ← simulateQ H (d c)}[event x] = Pr{let x ← draw c}[event x])
    (hlocal : ∀ (a : P.A) (next : P.B a → FreeM P PUnit)
      (sp : Cursor.Spine t (.liftBind a next)) (h : owner l a = .receiver)
      (history : PartialTranscriptAt l sp),
      letI : MeasurableSpace (Move l a) := ⊤
      𝒟[sampleAt l draw sp h] {x | ¬ G sp history ∧
        G (sp.comp (.down (l.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc l sp history x)} ≤ ε (spineChallenge l sp h))
    (hk : ∀ tr out, ¬ EscapeAlong l t G tr →
      Pr{let y ← simulateQ H (k tr out)}[ev y] = 0)
    (p : Focal l (OracleComp spec) t Out) :
    Pr{let y ← simulateQ H (Interaction.TwoParty.Lens.run t p (sampler l t d) >>=
      fun r => k r.1 r.2.1)}[ev y] ≤
        ⨆ path : Path t, ∑ c ∈ challengeNodesOn l t path, ε c := by
  have hlift {α : Type} (program : OracleComp spec α) (st : Unit) :
      (simulateQ (H.liftTarget (StateT Unit m)) program).run' st =
        simulateQ H program := by
    rw [simulateQ_liftTarget, StateT.liftM_def, StateT.run'_lift']
  simpa only [hlift] using prEvent_run_state_le (H.liftTarget (StateT Unit m)) ev t G
    draw ε d k (fun c st event => by rw [hlift]; exact hd c event) hlocal
    (fun tr out st hne => by rw [hlift]; exact hk tr out hne) p ()

end Run

section Experiment

/-- An accepted output, read through a map, is an accepted result read through that map. -/
private theorem exists_map_some_iff {T U : Type} (f : T → U) (L : U → Prop) (v : Option T) :
    (∃ u, v.map f = some u ∧ L u) ↔ ∃ t, v = some t ∧ L (f t) := by
  cases v <;> simp

/-- Lifting an ambient handler threads an unused state through the entire computation. -/
private theorem simulateQ_stateLift_run' {m : Type → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} {σ α : Type} {spec : OracleSpec.{0, 0} ι} (H : QueryImpl spec m)
    (c : OracleComp spec α) (st : σ) :
    (simulateQ (H.liftTarget (StateT σ m)) c).run' st = simulateQ H c := by
  rw [simulateQ_liftTarget, StateT.liftM_def, StateT.run'_lift']

/-- Deterministic bundle answers commute with an unused state lift. -/
private theorem stateLift_addLift {m : Type → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} {κ : Type} {σ : Type}
    {spec : OracleSpec.{0, 0} ι} {bundle : OracleSpec.{0, 0} κ}
    (H : QueryImpl spec m) (answer : QueryImpl bundle Id) :
    ((H.liftTarget (StateT σ m)).addLift answer : QueryImpl (spec + bundle) (StateT σ m)) =
      (H.addLift answer : QueryImpl (spec + bundle) m).liftTarget (StateT σ m) := by
  ext q : 1
  rcases q with q | q
  · rfl
  · change (pure (answer q).run : StateT σ m _) = StateT.lift (pure (answer q).run)
    funext st
    change (pure ((answer q).run, st) : m _) =
      (pure (answer q).run >>= fun a => pure (a, st))
    rw [LawfulMonad.pure_bind]

end Experiment

section PrefixExecution

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)

/-- A run against prefix-dependent challenge programs (`runPrefixChallenges`) gives `ev`
probability at most the supremum, over shape paths, of the summed node errors. The hypotheses are
that each program `d sp h history` flips the state at its own history with probability at most
the node error, and that `k` gives `ev` probability zero without an escape. The monad may lose
probability mass. -/
theorem prEvent_runPrefixChallenges_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {ι β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec m) (ev : β → Prop) (s : FreeM P PUnit) :
    ∀ {Out : Transcript l s → Type}
      (G : ∀ {t}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Prop)
      (ε : ChallengeNode l s → ℝ≥0∞) (d : PrefixChallengePrograms l spec s)
      (k : (tr : Transcript l s) → Out tr → OracleComp spec β),
      (∀ a next (sp : Cursor.Spine s (.liftBind a next)) (h : owner l a = .receiver) history,
        Pr{let x ← simulateQ H (d sp h history)}[¬ G sp history ∧
          G (sp.comp (.down (l.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc l sp history x)] ≤ ε (spineChallenge l sp h)) →
      (∀ tr out, ¬ EscapeAlong l s G tr → Pr{let y ← simulateQ H (k tr out)}[ev y] = 0) →
      ∀ p : Focal l (OracleComp spec) s Out,
      Pr{let y ← simulateQ H (runPrefixChallenges l s p d >>= fun r => k r.1 r.2.1)}[ev y] ≤
        ⨆ path : Path s, ∑ c ∈ challengeNodesOn l s path, ε c := by
  induction s using FreeM.rec with
  | pure u =>
    cases u
    intro Out G ε d k hlocal hk p
    simp only [runPrefixChallenges_done, bind_assoc, LawfulMonad.pure_bind, simulateQ_bind]
    exact (prEvent_bind_le_of_forall_le _ _ _ fun out => (hk ⟨⟩ out id).le).trans zero_le
  | liftBind a next ih =>
    intro Out G ε d k hlocal hk p
    have hsub := fun (x : Move l a) hk'
        (q : Focal l (OracleComp spec) (next (l.toFunB a x)) (fun tr => Out ⟨x, tr⟩)) =>
      ih (l.toFunB a x)
        (fun sp history => G (.down (l.toFunB a x) sp) ⟨⟨x, rfl⟩, history⟩)
        (fun c => ε ⟨.inr ⟨l.toFunB a x, c.val⟩, c.property⟩)
        (fun sp h history => d (.down (l.toFunB a x) sp) h ⟨⟨x, rfl⟩, history⟩)
        (fun tr out => k ⟨x, tr⟩ out)
        (fun a' next' sp h history => hlocal a' next' (.down _ sp) h ⟨⟨x, rfl⟩, history⟩)
        hk' q
    simp only [simulateQ_bind] at hsub
    cases hown : owner l a with
    | sender =>
      rw [runPrefixChallenges_sender l hown]
      simp only [simulateQ_bind, bind_assoc, LawfulMonad.pure_bind]
      refine prEvent_bind_le_of_forall_le _ _ _ fun v => ?_
      refine (hsub v.1 (fun tr out hne => hk ⟨v.1, tr⟩ out fun hesc =>
        hesc.elim (fun h => nomatch h.1.symm.trans hown) hne) v.2).trans ?_
      refine iSup_le fun path => le_iSup_of_le ⟨l.toFunB a v.1, path⟩ ?_
      rw [sum_challengeNodesOn_sender hown]
    | receiver =>
      rw [runPrefixChallenges_receiver l hown]
      simp only [simulateQ_bind, bind_assoc, LawfulMonad.pure_bind]
      refine prEvent_bind_le_of_forall_le _ _ _ fun f => ?_
      rcases isEmpty_or_nonempty (Path (FreeM.liftBind a next)) with hempty | hne
      · refine le_trans ?_ zero_le
        refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
        let : IsEmpty (Transcript l (next (l.toFunB a x))) :=
          ⟨fun tr => hempty.false ⟨_, tr.path⟩⟩
        refine (hsub x (fun tr => isEmptyElim tr) (f x)).trans ?_
        let : IsEmpty (Path (next (l.toFunB a x))) := ⟨fun path => hempty.false ⟨_, path⟩⟩
        rw [iSup_of_empty]
        exact bot_le
      · refine (prEvent_bind_le_prEvent_add _ _
          (fun x => ¬ G (.root _) ⟨⟩ ∧
            G (.down (l.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩) ev
          (ε := ⨆ path : Path (FreeM.liftBind a next),
            ∑ c ∈ challengeNodesOn l (next path.1) path.2,
              ε ⟨.inr ⟨path.1, c.val⟩, c.property⟩)
          fun x hx => (hsub x (fun tr out hne => hk ⟨x, tr⟩ out fun hesc =>
            hesc.elim (fun h => hx ⟨h.2.1, h.2.2⟩) hne) (f x)).trans
            (iSup_le fun path => le_iSup_of_le ⟨l.toFunB a x, path⟩ le_rfl)).trans ?_
        refine (add_le_add (hlocal a next (.root _) hown ⟨⟩) le_rfl).trans ?_
        rw [ENNReal.add_iSup]
        exact iSup_le fun path => le_iSup_of_le path
          (le_of_eq (sum_challengeNodesOn_receiver hown ε path.1 path.2).symm)

/-- A state function bounds soundness against prefix-dependent challenge programs: on an
admissible false input, `ev` has probability at most the supremum, over shape paths, of the summed
node errors. The final continuation `k` is explicit and may fail. The premise `final` requires
the state function's acceptance predicate only when the final event has positive probability.
`Verifier.soundnessUsing_of_localSoundness` and `OracleVerifier.soundnessUsing_of_localSoundness`
prove the same link from the verifier's decision for runs with node-indexed challenges, through
`prEvent_run_state_le_of_local`. -/
theorem prEvent_runPrefixChallenges_soundness {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι β : Type} {spec : OracleSpec ι} {s : FreeM P PUnit} {S : Type}
    {admissible language : S → Prop} {accepts : S → Transcript l s → Prop}
    (F : StateFunction l s S admissible language accepts)
    (H : QueryImpl spec m) (ev : β → Prop) (ε : ChallengeNode l s → ℝ≥0∞)
    (d : PrefixChallengePrograms l spec s) {Out : Transcript l s → Type}
    (k : (tr : Transcript l s) → Out tr → OracleComp spec β)
    (stmt : S) (hadm : admissible stmt) (hlang : ¬ language stmt)
    (hlocal : ∀ a next (sp : Cursor.Spine s (.liftBind a next))
      (h : owner l a = .receiver) history,
      Pr{let x ← simulateQ H (d sp h history)}[¬ F.toFun sp history stmt ∧
        F.toFun (sp.comp (.down (l.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc l sp history x) stmt] ≤ ε (spineChallenge l sp h))
    (final : ∀ tr out, 0 < Pr{let y ← simulateQ H (k tr out)}[ev y] → accepts stmt tr)
    (p : Focal l (OracleComp spec) s Out) :
    Pr{let y ← simulateQ H (runPrefixChallenges l s p d >>= fun r => k r.1 r.2.1)}[ev y] ≤
      ⨆ path : Path s, ∑ c ∈ challengeNodesOn l s path, ε c := by
  apply prEvent_runPrefixChallenges_le l H ev s (fun sp history => F.toFun sp history stmt)
    ε d k hlocal _ p
  intro tr out hne
  by_contra hpos
  exact hne (F.escapeAlong l hadm hlang (final tr out (pos_iff_ne_zero.2 hpos)))

end PrefixExecution

section PathBounds

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
  {s : FreeM P Unit}

/-- The path supremum of summed node errors is at most the sum of all node errors. -/
theorem iSup_sum_challengeNodesOn_le_tsum (ε : ChallengeNode l s → ℝ≥0∞) :
    ⨆ path : Path s, ∑ c ∈ challengeNodesOn l s path, ε c ≤ ∑' c, ε c :=
  iSup_le fun _ => sum_le_tsum _

/-- Distinct challenge ranks along each path bound the path error by the finite rank sum.
The ranks need not be consecutive, and errors may vary arbitrarily with the rank. -/
theorem iSup_sum_challengeNodesOn_le_rank_sum (ε : ChallengeNode l s → ℝ≥0∞)
    (rank : ChallengeNode l s → ℕ) (error : ℕ → ℝ≥0∞) (first count : ℕ)
    (hinj : ∀ path, Set.InjOn rank (challengeNodesOn l s path))
    (hrange : ∀ path c, c ∈ challengeNodesOn l s path → rank c ∈ Finset.Ico first count)
    (hε : ∀ c, ε c ≤ error (rank c)) :
    ⨆ path : Path s, ∑ c ∈ challengeNodesOn l s path, ε c ≤
      ∑ j ∈ Finset.Ico first count, error j := by
  classical
  refine iSup_le fun path => ?_
  calc
    ∑ c ∈ challengeNodesOn l s path, ε c ≤
        ∑ c ∈ challengeNodesOn l s path, error (rank c) :=
      Finset.sum_le_sum fun c _ => hε c
    _ = ∑ j ∈ (challengeNodesOn l s path).image rank, error j :=
      (Finset.sum_image (hinj path)).symm
    _ ≤ ∑ j ∈ Finset.Ico first count, error j :=
      Finset.sum_le_sum_of_subset (by
        intro j hj
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
        exact hrange path c hc)

/-- If every node error is at most `e` and every shape path meets at most `k` challenge nodes,
the path supremum of summed node errors is at most `k • e`. -/
theorem iSup_sum_challengeNodesOn_le_nsmul {ε : ChallengeNode l s → ℝ≥0∞} {e : ℝ≥0∞} {k : ℕ}
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn l s path).card ≤ k) :
    ⨆ path : Path s, ∑ c ∈ challengeNodesOn l s path, ε c ≤ k • e :=
  iSup_le fun path => (Finset.sum_le_sum fun c _ => hε c).trans <| by
    rw [Finset.sum_const]
    exact nsmul_le_nsmul_left zero_le (hcount path)

end PathBounds

section Plain

/-- Soundness when the queries are answered by a stateful implementation `H`, starting from an
initial state drawn from `init`. The local bound must hold from every ambient state `st`, and the
leaf condition asks for acceptance from some ambient state. The conclusion bounds the cheating
probability for every initial distribution by the worst-path sum of the node errors; `run'`
discards the final state. -/
theorem Verifier.soundnessUsing_of_localSoundness
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {S : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {V : Verifier ambient s S T} {init : m σ}
    {H : QueryImpl (ambient + challengeSpec plainRoles s) (StateT σ m)}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    (F : StateFunction plainRoles s _ (input.admissible) (input.language)
      (fun stmt tr => ∃ st, V.validAcceptanceUsing ⟨fun q => H (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr))
    (localBound : ∀ stmt, input.admissible stmt → ¬ input.language stmt →
      ∀ a next (sp : Cursor.Spine s (.liftBind a next)) (h : owner plainRoles a = .receiver)
        (history : PartialTranscriptAt plainRoles sp) st,
        Pr{let x ← (challengeActionAt H
          (fun c => liftM ((ambient + challengeSpec plainRoles s).query (.inr c)))
            sp h).run' st}[¬ F.toFun sp history stmt ∧
              F.toFun (sp.comp (.down (plainRoles.toFunB a x) (.root _)))
                (PartialTranscriptAt.snoc plainRoles sp history x) stmt] ≤
                  ε (spineChallenge plainRoles sp h)) :
    V.soundnessUsing (fun c => do (simulateQ H c).run' (← init)) input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn plainRoles s path, ε c) := by
  intro Out stmt hadm hlang (p : Prover plainRoles ambient s Out)
  change Pr{let obs ← (do (simulateQ H (V.run stmt p)).run' (← init))}[_] ≤ _
  refine prEvent_bind_le_of_forall_le _ _ _ fun st => ?_
  let k : (tr : Transcript plainRoles s) → Out tr →
      OracleComp (ambient + challengeSpec plainRoles s) (Outcome plainRoles s Out T) :=
    fun tr out => (fun v => (⟨tr, out, v⟩ : Outcome plainRoles s Out T)) <$>
      OracleComp.liftComp
        (V.decide stmt tr.path (toPlainView s tr)).run
        (ambient + challengeSpec plainRoles s)
  have hrun : V.run stmt p = Interaction.TwoParty.Lens.run s
      (Prover.simulate ⟨fun q => liftM ((ambient + challengeSpec plainRoles s).query (.inl q))⟩ p)
      (sampler plainRoles s fun c => liftM ((ambient + challengeSpec plainRoles s).query (.inr c)))
        >>= fun r => k r.1 r.2.1 := by
    unfold Verifier.run
    refine bind_congr fun r => ?_
    exact LawfulMonad.bind_pure_comp _ _
  rw [hrun]
  refine prEvent_run_state_le_of_local H _ s
    (fun sp history => F.toFun sp history stmt) ε _ k
    (localBound stmt hadm hlang) ?_ _ st
  intro tr out st hne
  by_contra hpos
  apply hne
  apply StateFunction.escapeAlong plainRoles F hadm hlang
  refine ⟨st, pos_iff_ne_zero.2 ?_⟩
  have hdec := QueryImpl.simulateQ_liftComp_left_eq_of_apply H
    ⟨fun q => H (.inl q)⟩ (fun _ => rfl)
    (V.decide stmt tr.path (toPlainView s tr)).run
  simpa only [Verifier.validAcceptanceUsing, k, simulateQ_map, hdec,
    StateT.run'_eq, StateT.run_map, prEvent_map] using hpos

/-- Round-by-round soundness implies `Verifier.soundnessUsing` for a stateful interpretation `H`
whose challenge answers have the distribution of `draw` from every state (`FreshChallengesAt`).
The error is the supremum, over shape paths, of the summed node errors. -/
theorem Verifier.soundnessUsing_of_rbrSoundness
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {S : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {V : Verifier ambient s S T} {init : m σ}
    {H : QueryImpl (ambient + challengeSpec plainRoles s) (StateT σ m)}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {draw : QueryImpl (challengeSpec plainRoles s) ProbComp}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    (fresh : FreshChallengesAt H draw)
    (h : Interactive.rbrSoundness plainRoles s (input.admissible) (input.language)
      (fun stmt tr => ∃ st, V.validAcceptanceUsing ⟨fun q => H (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) draw ε) :
    V.soundnessUsing (fun c => do (simulateQ H c).run' (← init)) input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn plainRoles s path, ε c) := by
  obtain ⟨F, hF⟩ := h
  apply Verifier.soundnessUsing_of_localSoundness F
  intro stmt hadm hlang a next sp h history st
  let event : Move plainRoles a → Prop := fun x => ¬ F.toFun sp history stmt ∧
    F.toFun (sp.comp (.down (plainRoles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles sp history x) stmt
  let : MeasurableSpace (Move plainRoles a) := ⊤
  calc
    _ = Pr{let x ← sampleAt plainRoles draw sp h}[event x] :=
      challengeActionAt_marginals H _ draw (fun c st event => by
        rw [simulateQ_spec_query]
        exact fresh st c event) sp h st event
    _ ≤ _ := by
      rw [prEvent_eq_evalDist_of_discrete]
      exact hF stmt hadm hlang a next sp h history

/-- Round-by-round soundness implies `Verifier.soundnessWith H` when `H` answers challenges with
the distribution of `draw` (`FreshChallenges`). The error is the supremum, over shape paths, of
the summed node errors. The monad `m` is any lawful monad with a probability semantics, and it may
lose probability mass. -/
theorem Verifier.soundnessWith_of_rbrSoundness {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type} {V : Verifier ambient s S T}
    {H : QueryImpl (ambient + challengeSpec plainRoles s) m}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {draw : QueryImpl (challengeSpec plainRoles s) ProbComp}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundness plainRoles s (input.admissible) (input.language)
      (V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language)) draw ε) :
    V.soundnessWith H input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn plainRoles s path, ε c) := by
  let H' := H.liftTarget (StateT Unit m)
  have hlift {α : Type} (c : OracleComp (ambient + challengeSpec plainRoles s) α)
      (st : Unit) : (simulateQ H' c).run' st = simulateQ H c := by
    rw [simulateQ_liftTarget, StateT.liftM_def, StateT.run'_lift']
  have hfresh : FreshChallengesAt H' draw := by
    intro st c event
    simpa only [H', QueryImpl.liftTarget_apply, StateT.liftM_def, StateT.run'_lift']
      using fresh c event
  have hacc : ∀ stmt tr,
      (∃ st : Unit, V.validAcceptanceUsing ⟨fun q => H' (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) ↔
      V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language) stmt tr := by
    intro stmt tr
    change (∃ st : Unit, 0 < Pr{let v ←
      (simulateQ (QueryImpl.liftTarget (StateT Unit m)
          (⟨fun q => H (.inl q)⟩ : QueryImpl ambient m))
        (V.decide stmt tr.path (toPlainView s tr)).run).run' st}[
          ∃ t, v = some t ∧ (output tr.path).language t]) ↔ _
    simp only [simulateQ_stateLift_run', exists_const]
    rfl
  have h' : Interactive.rbrSoundness plainRoles s (input.admissible) (input.language)
      (fun stmt tr => ∃ st : Unit, V.validAcceptanceUsing ⟨fun q => H' (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) draw ε := by
    simpa only [hacc] using h
  have bound := Verifier.soundnessUsing_of_rbrSoundness (init := pure ()) hfresh h'
  simpa only [hlift, LawfulMonad.pure_bind] using bound

/-- Round-by-round soundness implies `Verifier.soundnessWith H` with the sum of all node errors,
when `H` answers challenges with the distribution of `draw` (`FreshChallenges`). -/
theorem Verifier.soundnessWith_of_rbrSoundness_tsum {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type} {V : Verifier ambient s S T}
    {H : QueryImpl (ambient + challengeSpec plainRoles s) m}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {draw : QueryImpl (challengeSpec plainRoles s) ProbComp}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundness plainRoles s (input.admissible) (input.language)
      (V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language)) draw ε) :
    V.soundnessWith H input output (∑' c, ε c) := fun Out stmt hadm hlang p =>
  (soundnessWith_of_rbrSoundness fresh h Out stmt hadm hlang p).trans
    (iSup_sum_challengeNodesOn_le_tsum ε)

/-- Round-by-round soundness implies `Verifier.soundnessWith H` with error `k • e`, when `H`
answers challenges with the distribution of `draw`, every node error is at most `e` and every
shape path meets at most `k` challenge nodes. -/
theorem Verifier.soundnessWith_of_rbrSoundness_uniform {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type} {V : Verifier ambient s S T}
    {H : QueryImpl (ambient + challengeSpec plainRoles s) m}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {draw : QueryImpl (challengeSpec plainRoles s) ProbComp}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    {e : ℝ≥0∞} {k : ℕ}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundness plainRoles s (input.admissible) (input.language)
      (V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language)) draw ε)
    (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles s path).card ≤ k) :
    V.soundnessWith H input output (k • e) := fun Out stmt hadm hlang p =>
  (soundnessWith_of_rbrSoundness fresh h Out stmt hadm hlang p).trans
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

/-- Round-by-round soundness implies soundness for every initial state distribution. The error is
the supremum, over shape paths, of the sum of the node errors along the path. -/
theorem Verifier.soundness_of_rbrSoundness {ι : Type} {S : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {V : Verifier ambient s S T}
    {world : StatefulOracle unifSpec ambient}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {draw : QueryImpl (challengeSpec plainRoles s) ProbComp}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    (h : V.rbrSoundness world.impl input output draw ε) :
    V.soundness (world.prod (.ofStateless draw)) input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn plainRoles s path, ε c) := by
  apply (V.soundness_iff_soundnessUsing _ input output _).mpr
  simp only [Verifier.soundnessUsing,
    StatefulOracle.experiment_reassocRight, StatefulOracle.experiment_prod_ofStateless]
  apply Verifier.soundnessUsing_of_rbrSoundness (init := world.init)
    (freshChallengesAt_addLift world.withImports.impl draw)
  have hacc (stmt : S) (tr : Transcript plainRoles s) :
      (∃ st : world.withImports.State,
        (V.liftWorld (ambient := unifSpec + ambient)).validAcceptanceUsing world.withImports.impl
          (fun x => x.run' st) (fun p => (output p).language) stmt tr) ↔
      (∃ st : world.State, V.validAcceptanceUsing world.impl
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) := by
    refine exists_congr fun st => ?_
    unfold Verifier.validAcceptanceUsing
    change 0 < Pr{let v ← (simulateQ world.withImports.impl
      (liftComp (V.decide stmt tr.path (toPlainView s tr)).run _)).run' st}[_] ↔ _
    simp only [StatefulOracle.withImports, QueryImpl.passthrough_add,
      QueryImpl.simulateQ_add_liftComp_right]
  have ambientHandler : (⟨fun q => world.withImports.impl q⟩ :
      QueryImpl (unifSpec + ambient) (StateT world.State ProbComp)) = world.withImports.impl := rfl
  simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inl, QueryImpl.liftTarget_self,
    ambientHandler, hacc]
  simpa only [Verifier.rbrSoundness,
    Verifier.validAcceptance_iff_validAcceptanceUsing (event := fun p => (output p).language)]
    using h

/-- Round-by-round soundness implies soundness with the sum of all node errors. -/
theorem Verifier.soundness_of_rbrSoundness_tsum {ι : Type} {S : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {V : Verifier ambient s S T}
    {world : StatefulOracle unifSpec ambient}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {draw : QueryImpl (challengeSpec plainRoles s) ProbComp}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    (h : V.rbrSoundness world.impl input output draw ε) :
    V.soundness (world.prod (.ofStateless draw)) input output (∑' c, ε c) := by
  have hs := soundness_of_rbrSoundness (world := world) h
  rw [Verifier.soundness_iff] at hs ⊢
  intro Out stmt hadm hlang p
  exact (hs Out stmt hadm hlang p).trans (iSup_sum_challengeNodesOn_le_tsum ε)

/-- If every node error is at most `e` and every shape path meets at most `k` challenge nodes,
round-by-round soundness implies soundness with error `k • e`. -/
theorem Verifier.soundness_of_rbrSoundness_uniform {ι : Type} {S : Type}
    {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {V : Verifier ambient s S T}
    {world : StatefulOracle unifSpec ambient}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {draw : QueryImpl (challengeSpec plainRoles s) ProbComp}
    {ε : ChallengeNode plainRoles s → ℝ≥0∞} {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrSoundness world.impl input output draw ε) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles s path).card ≤ k) :
    V.soundness (world.prod (.ofStateless draw)) input output (k • e) := by
  have hs := soundness_of_rbrSoundness (world := world) h
  rw [Verifier.soundness_iff] at hs ⊢
  intro Out stmt hadm hlang p
  exact (hs Out stmt hadm hlang p).trans (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end Plain

/-- Soundness when the queries are answered by a stateful implementation `H`, starting from an
initial state drawn from `init`. The local bound must hold from every ambient state `st`, and the
leaf condition asks for acceptance from some ambient state. The conclusion bounds the cheating
probability for every initial distribution by the worst-path sum of the node errors; `run'`
discards the final state. -/
theorem OracleVerifier.soundnessUsing_of_localSoundness
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {S : Type} {ambient : OracleSpec ι}
  {s : OracleProtocol} {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}
  {V : OracleVerifier ambient s S T inputs outputs} {init : m σ}
  {H : QueryImpl (ambient + challengeSpec oracleRoles s) (StateT σ m)}
  {input : PromiseRelation (S × inputs.Data)}
  {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
  {ε : ChallengeNode oracleRoles s → ℝ≥0∞}
    (F : StateFunction oracleRoles s _ (input.admissible) (input.language)
      (fun stmt tr => ∃ st, V.validAcceptanceUsing ⟨fun q => H (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr))
    (localBound : ∀ stmt, input.admissible stmt → ¬ input.language stmt →
      ∀ a next (sp : Cursor.Spine s (.liftBind a next)) (h : owner oracleRoles a = .receiver)
        (history : PartialTranscriptAt oracleRoles sp) st,
        Pr{let x ← (challengeActionAt H
          (fun c => liftM ((ambient + challengeSpec oracleRoles s).query (.inr c)))
            sp h).run' st}[¬ F.toFun sp history stmt ∧
              F.toFun (sp.comp (.down (oracleRoles.toFunB a x) (.root _)))
                (PartialTranscriptAt.snoc oracleRoles sp history x) stmt] ≤
                  ε (spineChallenge oracleRoles sp h)) :
    V.soundnessUsing (fun c => do (simulateQ H c).run' (← init)) input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn oracleRoles s path, ε c) := by
  intro Out stmt hadm hlang (p : Prover oracleRoles ambient s Out)
  change Pr{let obs ← (do (simulateQ H (V.run stmt.1 stmt.2 p)).run' (← init))}[_] ≤ _
  refine prEvent_bind_le_of_forall_le _ _ _ fun st => ?_
  let liftAmbient : QueryImpl ambient (OracleComp (ambient + challengeSpec oracleRoles s)) :=
    (QueryImpl.id' (ambient + challengeSpec oracleRoles s)).restrictLeft
  let k : (tr : Transcript oracleRoles s) → Out tr →
      OracleComp (ambient + challengeSpec oracleRoles s)
        (Outcome oracleRoles s Out (OracleVerifier.Output T outputs)) := fun tr out =>
    (fun v => (⟨tr, out, v.map fun t => (t, (V.outputMap stmt.1 tr.path
        (toView s tr)).f (stmt.2, oracleMessages s tr))⟩ :
        Outcome oracleRoles s Out (OracleVerifier.Output T outputs))) <$>
      simulateQ (QueryImpl.addLift liftAmbient
        ((pathBundle inputs s tr.path).answer
          (stmt.2, oracleMessages s tr)))
        (V.decide stmt.1 tr.path (toView s tr)).run
  have hrun : V.run stmt.1 stmt.2 p = TwoParty.Lens.run s (Prover.simulate liftAmbient p)
      (sampler oracleRoles s fun c => liftM ((ambient + challengeSpec oracleRoles s).query
        (.inr c)))
        >>= fun r => k r.1 r.2.1 := by
    rw [OracleVerifier.run_eq]
    refine bind_congr fun r => ?_
    exact LawfulMonad.bind_pure_comp _ _
  rw [hrun]
  refine prEvent_run_state_le_of_local H _ s
    (fun sp history => F.toFun sp history stmt) ε _ k
    (localBound stmt hadm hlang) ?_ _ st
  intro tr out st hne
  by_contra hpos
  apply hne
  apply StateFunction.escapeAlong oracleRoles F hadm hlang
  refine ⟨st, pos_iff_ne_zero.2 ?_⟩
  unfold k liftAmbient QueryImpl.restrictLeft at hpos
  simpa only [OracleVerifier.validAcceptanceUsing, QueryImpl.id'_apply, simulateQ_map,
    simulateQ_bundleAnswer, StateT.run'_eq, StateT.run_map, prEvent_map,
    exists_map_some_iff] using hpos

/-- Round-by-round soundness of an oracle verifier implies `OracleVerifier.soundnessUsing` for a
stateful interpretation `H` whose challenge answers have the distribution of `draw` from every
state (`FreshChallengesAt`). The error is the supremum, over shape paths, of the summed node
errors. -/
theorem OracleVerifier.soundnessUsing_of_rbrSoundness
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {S : Type} {ambient : OracleSpec ι}
  {s : OracleProtocol} {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}
  {V : OracleVerifier ambient s S T inputs outputs} {init : m σ}
  {H : QueryImpl (ambient + challengeSpec oracleRoles s) (StateT σ m)}
  {input : PromiseRelation (S × inputs.Data)}
  {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
  {draw : QueryImpl (challengeSpec oracleRoles s) ProbComp}
  {ε : ChallengeNode oracleRoles s → ℝ≥0∞}
    (fresh : FreshChallengesAt H draw)
    (h : Interactive.rbrSoundness oracleRoles s (input.admissible) (input.language)
      (fun stmt tr => ∃ st, V.validAcceptanceUsing ⟨fun q => H (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) draw ε) :
    V.soundnessUsing (fun c => do (simulateQ H c).run' (← init)) input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn oracleRoles s path, ε c) := by
  obtain ⟨F, hF⟩ := h
  apply OracleVerifier.soundnessUsing_of_localSoundness F
  intro stmt hadm hlang a next sp h history st
  let event : Move oracleRoles a → Prop := fun x => ¬ F.toFun sp history stmt ∧
    F.toFun (sp.comp (.down (oracleRoles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc oracleRoles sp history x) stmt
  let : MeasurableSpace (Move oracleRoles a) := ⊤
  calc
    _ = Pr{let x ← sampleAt oracleRoles draw sp h}[event x] :=
      challengeActionAt_marginals H _ draw (fun c st event => by
        rw [simulateQ_spec_query]
        exact fresh st c event) sp h st event
    _ ≤ _ := by
      rw [prEvent_eq_evalDist_of_discrete]
      exact hF stmt hadm hlang a next sp h history

/-- Round-by-round soundness of an oracle verifier implies `OracleVerifier.soundnessWith H` when
`H` answers challenges with the distribution of `draw` (`FreshChallenges`). The error is the
supremum, over shape paths, of the summed node errors. The monad `m` is any lawful monad with a
probability semantics. The run answers bundle queries from the actual data and reads the output
through the verifier's output oracle map. -/
theorem OracleVerifier.soundnessWith_of_rbrSoundness {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
    {T : Path s → Type} {inputs : OracleBundle}
    {outputs : Path s → OracleBundle}
    {V : OracleVerifier ambient s S T inputs outputs}
    {H : QueryImpl (ambient + challengeSpec oracleRoles s) m}
    {input : PromiseRelation (S × inputs.Data)}
    {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
    {draw : QueryImpl (challengeSpec oracleRoles s) ProbComp}
    {ε : ChallengeNode oracleRoles s → ℝ≥0∞}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundness oracleRoles s (input.admissible) (input.language)
      (V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language)) draw ε) :
    V.soundnessWith H input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn oracleRoles s path, ε c) := by
  let H' := H.liftTarget (StateT Unit m)
  have hlift {α : Type} (c : OracleComp (ambient + challengeSpec oracleRoles s) α)
      (st : Unit) : (simulateQ H' c).run' st = simulateQ H c := by
    rw [simulateQ_liftTarget, StateT.liftM_def, StateT.run'_lift']
  have hfresh : FreshChallengesAt H' draw := by
    intro st c event
    simpa only [H', QueryImpl.liftTarget_apply, StateT.liftM_def, StateT.run'_lift']
      using fresh c event
  have hacc : ∀ stmt tr,
      (∃ st : Unit, V.validAcceptanceUsing ⟨fun q => H' (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) ↔
      V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language) stmt tr := by
    intro stmt tr
    dsimp only [OracleVerifier.validAcceptanceUsing, OracleVerifier.validAcceptanceWith]
    change (∃ st : Unit, 0 < Pr{let v ←
      (simulateQ ((QueryImpl.liftTarget (StateT Unit m)
        (⟨fun q => H (.inl q)⟩ : QueryImpl ambient m)).addLift
        ((pathBundle inputs s tr.path).answer
          (stmt.2, oracleMessages s tr)) : QueryImpl
            (ambient + (pathBundle inputs s tr.path).spec)
            (StateT Unit m))
        (V.decide stmt.1 tr.path (toView s tr)).run).run' st}[
          ∃ t, v = some t ∧ (output tr.path).language
            (t, (V.outputMap stmt.1 tr.path (toView s tr)).f
              (stmt.2, oracleMessages s tr))]) ↔ _
    simp only [stateLift_addLift, simulateQ_stateLift_run', exists_const]
  have h' : Interactive.rbrSoundness oracleRoles s (input.admissible) (input.language)
      (fun stmt tr => ∃ st : Unit, V.validAcceptanceUsing ⟨fun q => H' (.inl q)⟩
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) draw ε := by
    simpa only [hacc] using h
  have bound := OracleVerifier.soundnessUsing_of_rbrSoundness (init := pure ()) hfresh h'
  simpa only [hlift, LawfulMonad.pure_bind] using bound

/-- Round-by-round soundness of an oracle verifier implies `OracleVerifier.soundnessWith H` with
the sum of all node errors, when `H` answers challenges with the distribution of `draw`
(`FreshChallenges`). -/
theorem OracleVerifier.soundnessWith_of_rbrSoundness_tsum {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
    {T : Path s → Type} {inputs : OracleBundle}
    {outputs : Path s → OracleBundle}
    {V : OracleVerifier ambient s S T inputs outputs}
    {H : QueryImpl (ambient + challengeSpec oracleRoles s) m}
    {input : PromiseRelation (S × inputs.Data)}
    {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
    {draw : QueryImpl (challengeSpec oracleRoles s) ProbComp}
    {ε : ChallengeNode oracleRoles s → ℝ≥0∞}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundness oracleRoles s (input.admissible) (input.language)
      (V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language)) draw ε) :
    V.soundnessWith H input output (∑' c, ε c) := fun Out stmt hadm hlang p =>
  (soundnessWith_of_rbrSoundness fresh h Out stmt hadm hlang p).trans
    (iSup_sum_challengeNodesOn_le_tsum ε)

/-- Round-by-round soundness of an oracle verifier implies `OracleVerifier.soundnessWith H` with
error `k • e`, when `H` answers challenges with the distribution of `draw`, every node error is
at most `e` and every shape path meets at most `k` challenge nodes. -/
theorem OracleVerifier.soundnessWith_of_rbrSoundness_uniform {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
    {T : Path s → Type} {inputs : OracleBundle}
    {outputs : Path s → OracleBundle}
    {V : OracleVerifier ambient s S T inputs outputs}
    {H : QueryImpl (ambient + challengeSpec oracleRoles s) m}
    {input : PromiseRelation (S × inputs.Data)}
    {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
    {draw : QueryImpl (challengeSpec oracleRoles s) ProbComp}
    {ε : ChallengeNode oracleRoles s → ℝ≥0∞}
    {e : ℝ≥0∞} {k : ℕ}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundness oracleRoles s (input.admissible) (input.language)
      (V.validAcceptanceWith ⟨fun q => H (.inl q)⟩ (fun p => (output p).language)) draw ε)
    (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles s path).card ≤ k) :
    V.soundnessWith H input output (k • e) := fun Out stmt hadm hlang p =>
  (soundnessWith_of_rbrSoundness fresh h Out stmt hadm hlang p).trans
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

section OracleVerifier

variable {ι : Type} {S : Type} {ambient : OracleSpec ι}
  {s : OracleProtocol} {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}
  {V : OracleVerifier ambient s S T inputs outputs} {world : StatefulOracle unifSpec ambient}
  {input : PromiseRelation (S × inputs.Data)}
  {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
  {draw : QueryImpl (challengeSpec oracleRoles s) ProbComp}
  {ε : ChallengeNode oracleRoles s → ℝ≥0∞}

/-- Round-by-round soundness of an oracle verifier implies its soundness for every initial state
distribution. The error is the supremum, over shape paths, of the sum of the node errors along the
path. Acceptance is the verifier's decision on the input data and the run's oracle messages, with
its output read through the verifier's output oracle map. -/
theorem OracleVerifier.soundness_of_rbrSoundness
    (h : V.rbrSoundness world.impl input output draw ε) :
    V.soundness (world.prod (.ofStateless draw)) input output
      (⨆ path : Path s, ∑ c ∈ challengeNodesOn oracleRoles s path, ε c) := by
  apply (V.soundness_iff_soundnessUsing _ input output _).mpr
  simp only [OracleVerifier.soundnessUsing,
    StatefulOracle.experiment_reassocRight, StatefulOracle.experiment_prod_ofStateless]
  apply OracleVerifier.soundnessUsing_of_rbrSoundness (init := world.init)
    (freshChallengesAt_addLift world.withImports.impl draw)
  have hacc (stmt : S × inputs.Data) (tr : Transcript oracleRoles s) :
      (∃ st : world.withImports.State,
        (V.liftWorld (ambient := unifSpec + ambient)).validAcceptanceUsing world.withImports.impl
          (fun x => x.run' st) (fun p => (output p).language) stmt tr) ↔
      (∃ st : world.State, V.validAcceptanceUsing world.impl
        (fun x => x.run' st) (fun p => (output p).language) stmt tr) := by
    refine exists_congr fun st => ?_
    unfold OracleVerifier.validAcceptanceUsing
    let path := tr.path
    let view := toView s tr
    let data : (pathBundle inputs s path).Data := (stmt.2, oracleMessages s tr)
    let V' := V.liftWorld (ambient := unifSpec + ambient)
    have hsim :
        simulateQ (r := StateT world.State ProbComp)
          (world.withImports.impl.addLift ((pathBundle inputs s path).answer data))
          (V'.decide stmt.1 path view).run =
        simulateQ (r := StateT world.State ProbComp)
          (world.impl.addLift ((pathBundle inputs s path).answer data))
          (V.decide stmt.1 path view).run := by
      calc
        _ = simulateQ world.withImports.impl (V'.decideWith stmt.1 path view data) :=
          (V'.simulateQ_decideWith world.withImports.impl stmt.1 path view data).symm
        _ = simulateQ world.impl (V.decideWith stmt.1 path view data) := by
          dsimp only [V']
          simp only [OracleVerifier.decideWith_liftWorld_coins,
            QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right]
        _ = _ := V.simulateQ_decideWith world.impl stmt.1 path view data
    change 0 < Pr{let v ← (StateT.run'
      (simulateQ (world.withImports.impl.addLift ((pathBundle inputs s path).answer data))
        (V'.decide stmt.1 path view).run) st)}[_] ↔ _
    rw [hsim]
    rfl
  have ambientHandler : (⟨fun q => world.withImports.impl q⟩ :
      QueryImpl (unifSpec + ambient) (StateT world.State ProbComp)) = world.withImports.impl := rfl
  simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inl, QueryImpl.liftTarget_self,
    ambientHandler, hacc]
  simpa only [OracleVerifier.rbrSoundness,
    OracleVerifier.validAcceptance_iff_validAcceptanceUsing (event := fun p => (output p).language)]
    using h

/-- Round-by-round soundness of an oracle verifier implies its soundness with the sum of all node
errors. -/
theorem OracleVerifier.soundness_of_rbrSoundness_tsum
    (h : V.rbrSoundness world.impl input output draw ε) :
    V.soundness (world.prod (.ofStateless draw)) input output (∑' c, ε c) := by
  have hs := soundness_of_rbrSoundness (world := world) h
  rw [OracleVerifier.soundness_iff] at hs ⊢
  intro Out stmt hadm hlang p
  exact (hs Out stmt hadm hlang p).trans (iSup_sum_challengeNodesOn_le_tsum ε)

/-- If every node error is at most `e` and every shape path meets at most `k` challenge nodes,
round-by-round soundness of an oracle verifier implies its soundness with error `k • e`. -/
theorem OracleVerifier.soundness_of_rbrSoundness_uniform {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrSoundness world.impl input output draw ε) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles s path).card ≤ k) :
    V.soundness (world.prod (.ofStateless draw)) input output (k • e) := by
  have hs := soundness_of_rbrSoundness (world := world) h
  rw [OracleVerifier.soundness_iff] at hs ⊢
  intro Out stmt hadm hlang p
  exact (hs Out stmt hadm hlang p).trans (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end OracleVerifier

end Interactive
