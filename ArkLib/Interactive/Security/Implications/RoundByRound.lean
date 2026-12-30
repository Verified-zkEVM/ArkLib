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
A verifier reaches the world through its embedding. The state starts false on a statement
outside the input language.
Since every accepting run ends at a true state, some challenge turned the state from false
to true.
Each such challenge has probability at most its error.

## The main results

* `Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing` proves `Verifier.nonAdaptiveSoundness` for
  plain verifiers. `OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing` proves
  `OracleVerifier.nonAdaptiveSoundness` for oracle verifiers. The error is
  `⨆ path, ∑ c ∈ challengeNodesOn roles protocol path, ε c`, where `sig` is `plainRoles` for a plain
  verifier and `oracleRoles` for an oracle verifier. A protocol may branch on the prover's messages.
  The sum therefore runs over the challenge nodes of one path of the protocol spec, and the bound
  takes the worst path.
* The `_tsum` forms bound this by the sum of all node errors, and the `_uniform` forms by
  `k • e` when every node error is at most `e` and every path has at most `k` challenges.
* `card_challengeNodesOn_append` splits the challenge count of a path through an appended
  protocol into the counts of its two parts. `card_challengeNodesOn_countdown_le` bounds the
  count on a protocol that appends the same suffix on every path of each stage, as chains built
  by uniform-suffix builders such as `StageChain.Composed.consFreeSeg` do, by the sum of the stage
  counts. This supplies the `k` of the `_uniform` forms for such a chain.
* `sum_challengeNodesOn_combineDraw` splits the errors that `combineDraw` assigns along a path
  through an appended protocol into the errors of its two parts. With
  `OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing`, it bounds the soundness error of a
  chain whose stages have different errors by the sum of a bound for each stage.
* For plain verifiers, the `nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing` and
  `nonAdaptiveSoundnessWithRun_of_rbrSoundnessUsing` forms give the bound under interpretations that
  preserve the prescribed challenge distributions. An oracle verifier queries no oracle besides its
  input and message oracles, so its non-adaptive forms need no such interpretation.

## The proof

* An escape (`EscapeAlong`) is a challenge on a completed transcript where the state goes from
  false to true. `StateFunction.escapeAlong` shows that every accepting run on a statement outside
  the input language has one.
* A flip (`ReceiverPrefix.Flips`) is the same event at one receiver prefix. `flip_random_*`
  bound it by the node error, also when the prefix before the challenge is random, or chosen
  together with the node by a program that may fail.
* `prEvent_runPrefixChallenges_le` sums the flip bounds along the run, for any role assignment,
  any lawful monad with a probability semantics, and challenges that may read the prefix.
  `prEvent_runPrefixChallenges_soundness` adds a final step after the interaction. It assumes
  that positive probability of the final event implies the state function's acceptance event.
  The verifier theorems do not use either lemma. They apply `prEvent_run_state_le_of_local` to
  the run with the verifier's decision as its continuation.
* `Verifier.prEvent_run_le_of_local` and `OracleVerifier.prEvent_run_le_of_escape` state this step
  for a run of a verifier, for any prefix family and any event that holds only after an escape.
  `Verifier.prEvent_run_le_of_escape` is the plain form with fresh challenges. The soundness
  theorems here and the knowledge soundness theorems of `Implications/KnowledgeSoundness.lean`
  are proved from these bounds.

At `oracleRoles` the prefix contains the oracle messages, so a prefix-dependent challenge in the
generic bound may read data that an oracle verifier sees only through queries in its decision.

## Relation to the public-coin bound

Chiesa and Yogev [ChiesaYogev2024, Definition 31.1.2 and Claim 31.1.3] define round-by-round
soundness of a public-coin IOP by a local flip condition and bound its soundness error by the sum
of the round errors. Chiesa, Manohar and Spooner [CMS19, Definition 8.4] state the local condition
at each fixed prefix. The bound here charges only the challenge nodes on a path of the protocol spec
and takes the supremum over paths, so different public branches may contain different challenges.
Each draw may follow any prescribed distribution, and the run may lose mass in a subprobability
monad. With a rank-indexed error, `iSup_sum_challengeNodesOn_le_rank_sum` recovers the classical
finite sum when the ranks are distinct along each path and lie in a fixed range.

## References

* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Chiesa, A., Manohar, P., and Spooner, N., *Succinct Arguments in the Quantum Random Oracle
    Model*][CMS19]
-/

@[expose] public section

universe uA v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

section Escape

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- The challenge nodes met along a path of the protocol spec. -/
def challengeNodesOn : (protocol : FreeM P Unit) → Path protocol → Finset (ChallengeNode roles
    protocol)
  | .pure _, _ => ∅
  | .liftBind a next, ⟨b, path⟩ =>
    let rest := (challengeNodesOn (next b) path).map
      ⟨fun c => ⟨.inr ⟨b, c.val⟩, c.property⟩, fun c c' h => Subtype.ext (by
        have h' := congrArg Subtype.val h
        dsimp only at h'
        injection h' with h'
        injection h' with _ h')⟩
    match h : owner roles a with
    | .receiver => .cons ⟨.inl ⟨⟩, h⟩ rest (by
        rw [Finset.mem_map]
        rintro ⟨c, -, hc⟩
        exact Sum.inr_ne_inl (congrArg Subtype.val hc))
    | .sender => rest

/-- Some receiver node on the transcript turns the state from false to true. -/
def EscapeAlong : (protocol : FreeM P Unit) →
    (∀ {t : FreeM P Unit}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles
      pathPrefix → Prop) →
    Generic.Transcript roles protocol → Prop
  | .pure _, _, _ => False
  | .liftBind a next, G, ⟨x, tr⟩ =>
    (owner roles a = .receiver ∧ ¬ G (.root _) ⟨⟩ ∧
      G (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩) ∨
    EscapeAlong (next (roles.toFunB a x))
      (fun pathPrefix history => G (.down (roles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩, history⟩) tr

/-- A family false at the root, kept false by sender moves and false only at rejected leaves,
has an escape (`EscapeAlong`) along every accepted transcript. -/
theorem escapeAlong_of_accepts (protocol : FreeM P Unit) :
    ∀ (G : ∀ {t : FreeM P Unit}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles
      pathPrefix → Prop)
      (accepts : Generic.Transcript roles protocol → Prop),
      (∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)) history, owner roles a =
        .sender →
        ¬ G pathPrefix history → ∀ x,
          ¬ G (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc roles pathPrefix history x)) →
      (∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) history,
        ¬ G pathPrefix history → ¬ accepts (PartialTranscriptAt.complete roles pathPrefix history))
          →
      ¬ G (.root protocol) ⟨⟩ → ∀ tr, accepts tr → EscapeAlong roles protocol G tr := by
  induction protocol using FreeM.rec with
  | pure u =>
    cases u
    intro G accepts _ hleaf hroot tr hacc
    exact hleaf (.root _) ⟨⟩ hroot hacc
  | liftBind a next ih =>
    intro G accepts hsend hleaf hroot tr hacc
    rcases tr with ⟨x, tr⟩
    by_cases hx : G (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩
    · left
      refine ⟨?_, hroot, hx⟩
      cases hown : owner roles a with
      | sender => exact absurd hx (hsend (.root _) ⟨⟩ hown hroot x)
      | receiver => rfl
    · right
      exact ih (roles.toFunB a x) (fun pathPrefix history => G (.down (roles.toFunB a x)
        pathPrefix) ⟨⟨x, rfl⟩, history⟩)
        (fun tr => accepts ⟨x, tr⟩)
        (fun pathPrefix history hown hG y => hsend (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ hown hG
          y)
        (fun pathPrefix history hG => hleaf (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ hG) hx tr hacc

/-- When the verifier accepts a statement outside the input language, some challenge
on the transcript turns the state from false to true. -/
theorem StateFunction.escapeAlong {protocol : FreeM P Unit} {StmtIn : Type}
    {language : Set StmtIn} {accepts : StmtIn → Generic.Transcript roles protocol → Prop}
    (F : StateFunction roles protocol StmtIn language accepts) {stmt : StmtIn}
    (hlang : stmt ∉ language) {tr : Generic.Transcript roles protocol}
    (hacc : accepts stmt tr) :
    EscapeAlong roles protocol (fun pathPrefix history => F.toFun pathPrefix history stmt) tr :=
  escapeAlong_of_accepts roles protocol (fun pathPrefix history => F.toFun pathPrefix history stmt)
    (accepts stmt)
    (fun pathPrefix history hown hG x => F.proverMove pathPrefix history stmt hown hG x)
    (fun pathPrefix history hG => F.fullTranscript pathPrefix history stmt hG) (fun h => hlang
      (F.emptyTranscript
      stmt h)) tr hacc

/-- A receiver node reached by a structural cursor, with the full moves before it. -/
structure ReceiverPrefix (protocol : FreeM P Unit) where
  /-- The position at the node. -/
  pos : P.A
  /-- The subtrees after the node. -/
  next : P.B pos → FreeM P Unit
  /-- The structural cursor from the root to the node. -/
  spine : Cursor.Spine protocol (.liftBind pos next)
  /-- The receiver owns the node. -/
  receiver : owner roles pos = .receiver
  /-- The full moves before the node, including erased oracle messages. -/
  history : PartialTranscriptAt roles spine

/-- The challenge node at which a receiver prefix ends. -/
abbrev ReceiverPrefix.node {protocol : FreeM P Unit} (pfx : ReceiverPrefix roles protocol) :
    ChallengeNode roles protocol :=
  spineChallenge roles pfx.spine pfx.receiver

/-- A fresh move at the end of a receiver prefix turns the state from false to true. -/
abbrev ReceiverPrefix.Flips {protocol : FreeM P Unit}
    (G : ∀ {t : FreeM P Unit}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles
      pathPrefix → Prop)
    (pfx : ReceiverPrefix roles protocol) (x : Move roles pfx.pos) : Prop :=
  ¬ G pfx.spine pfx.history ∧
    G (pfx.spine.comp (.down (roles.toFunB pfx.pos x) (.root _)))
      (PartialTranscriptAt.snoc roles pfx.spine pfx.history x)

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)

/-- At a fixed receiver node, a flip averaged over a random full prefix before the node has
probability at most any bound on the flip probability at each prefix. -/
theorem flip_random_history_le {α : Type} {protocol : FreeM P PUnit}
    (G : ∀ {t : FreeM P PUnit}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles
      pathPrefix → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) {a : P.A} {next : P.B a → FreeM P
      PUnit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      {e : ℝ≥0∞}
    (hlocal : ∀ history : PartialTranscriptAt roles pathPrefix,
      Pr{let x ← sampleAt roles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (roles.toFunB a x) (.root _))) (PartialTranscriptAt.snoc roles
          pathPrefix history x)] ≤ e)
    (author : ProbComp α) (prefixOf : α → PartialTranscriptAt roles pathPrefix) :
    Pr{let y ← author; let x ← sampleAt roles draw pathPrefix h}[¬ G pathPrefix (prefixOf y) ∧
      G (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix (prefixOf y) x)] ≤ e := by
  have bound := prEvent_bind_le_of_forall_le author (fun y => (fun x => ¬ G pathPrefix (prefixOf y)
    ∧
    G (pathPrefix.comp (.down (roles.toFunB a x) (.root _))) (PartialTranscriptAt.snoc roles
      pathPrefix (prefixOf y) x)) <$>
      sampleAt roles draw pathPrefix h) (fun z => z) (ε := e) fun y => by
    rw [prEvent_map]
    exact hlocal (prefixOf y)
  rwa [id_map'] at bound

/-- A flip at a receiver prefix has probability at most a model's bound `e`. The hypotheses are
that every event on the encoded move `encode x` has the same probability under `action` as under
`sample`, and that the flip is the model event `modelEvent` on the encoded move. The model's
sample and encoding may both depend on the full prefix. -/
theorem ReceiverPrefix.flip_le_of_encoded_marginals
    {m : Type → Type v} [Monad m] [EvalDistSemantics m] {protocol : FreeM P PUnit}
    (G : ∀ {t : FreeM P PUnit}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles
      pathPrefix → Prop)
    (pfx : ReceiverPrefix roles protocol) (action : m (Move roles pfx.pos))
    {Result : Type} (sample : ProbComp Result) (encode : Move roles pfx.pos → Result)
    (modelEvent : Result → Prop) {e : ℝ≥0∞}
    (marginals : ∀ event : Result → Prop,
      Pr{let x ← action}[event (encode x)] =
        Pr{let r ← sample}[event r])
    (extension : ∀ x, pfx.Flips roles G x ↔ modelEvent (encode x))
    (localBound : Pr{let r ← sample}[modelEvent r] ≤ e) :
    Pr{let x ← action}[pfx.Flips roles G x] ≤ e := by
  have events : pfx.Flips roles G = fun x => modelEvent (encode x) :=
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
theorem flip_random_prefix_le {α : Type} {protocol : FreeM P PUnit}
    (G : ∀ {t : FreeM P PUnit}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles
      pathPrefix → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) (ε : ChallengeNode roles protocol →
      ℝ≥0∞)
    (hlocal : ∀ (a : P.A) (next : P.B a → FreeM P PUnit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      Pr{let x ← sampleAt roles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history x)] ≤ ε (spineChallenge roles
            pathPrefix h))
    (author : OptionT ProbComp α) (select : α → ReceiverPrefix roles protocol) {e : ℝ≥0∞}
    (hselect : ∀ y, ε (select y).node ≤ e) :
    Pr{let flip ← (author >>= fun y => (select y).Flips roles G <$>
      OptionT.lift (sampleAt roles draw (select y).spine (select y).receiver))}[flip] ≤ e := by
  have bound := prEvent_bind_le_of_forall_le author (fun y => (select y).Flips roles G <$>
    OptionT.lift (sampleAt roles draw (select y).spine (select y).receiver)) id (ε := e) fun y => by
      rw [prEvent_map, OptionT.prEvent_lift]
      exact (hlocal _ _ (select y).spine (select y).receiver (select y).history).trans
        (hselect y)
  simpa only [prEvent_norm, id_eq] using bound

end Escape

section Run

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- The node errors along a path through a sender node are those of the subpath. The errors may
take values in any additive commutative monoid; `card_challengeNodesOn_sender` is the case of the
constant `1`. -/
theorem sum_challengeNodesOn_sender {M : Type*} [AddCommMonoid M] {a : P.A}
    {next : P.B a → FreeM P Unit} (h : owner roles a = .sender)
    (ε : ChallengeNode roles (.liftBind a next) → M) (b : P.B a)
    (path : Path (next b)) :
    ∑ c ∈ challengeNodesOn roles (.liftBind a next) ⟨b, path⟩, ε c =
      ∑ c ∈ challengeNodesOn roles (next b) path, ε ⟨.inr ⟨b, c.val⟩, c.property⟩ := by
  simp only [challengeNodesOn]
  split
  · rename_i h'
    cases h.symm.trans h'
  · exact Finset.sum_map _ _ _

/-- The node errors along a path through a receiver node are the node's error plus those of
the subpath. The errors may take values in any additive commutative monoid;
`card_challengeNodesOn_receiver` is the case of the constant `1`. -/
theorem sum_challengeNodesOn_receiver {M : Type*} [AddCommMonoid M] {a : P.A}
    {next : P.B a → FreeM P Unit} (h : owner roles a = .receiver)
    (ε : ChallengeNode roles (.liftBind a next) → M) (b : P.B a)
    (path : Path (next b)) :
    ∑ c ∈ challengeNodesOn roles (.liftBind a next) ⟨b, path⟩, ε c =
      ε ⟨.inl ⟨⟩, h⟩ + ∑ c ∈ challengeNodesOn roles (next b) path, ε ⟨.inr ⟨b, c.val⟩,
        c.property⟩ := by
  simp only [challengeNodesOn]
  split
  · rw [Finset.sum_cons, Finset.sum_map]
    rfl
  · rename_i h'
    cases h.symm.trans h'

/-- A finished protocol has no challenge nodes on its one path. -/
@[simp] theorem challengeNodesOn_pure (u : Unit) (path : Path (FreeM.pure (P := P) u)) :
    challengeNodesOn roles (.pure u) path = ∅ :=
  rfl

/-- A path through a sender node meets the challenge nodes of its subpath; the counting form of
`sum_challengeNodesOn_sender`. -/
theorem card_challengeNodesOn_sender {a : P.A} {next : P.B a → FreeM P Unit}
    (h : owner roles a = .sender) (b : P.B a) (path : Path (next b)) :
    (challengeNodesOn roles (.liftBind a next) ⟨b, path⟩).card =
      (challengeNodesOn roles (next b) path).card := by
  simpa only [Finset.card_eq_sum_ones] using sum_challengeNodesOn_sender h (fun _ => 1) b path

/-- A path through a receiver node meets one more challenge node than its subpath, the node
itself; the counting form of `sum_challengeNodesOn_receiver`. -/
theorem card_challengeNodesOn_receiver {a : P.A} {next : P.B a → FreeM P Unit}
    (h : owner roles a = .receiver) (b : P.B a) (path : Path (next b)) :
    (challengeNodesOn roles (.liftBind a next) ⟨b, path⟩).card =
      (challengeNodesOn roles (next b) path).card + 1 := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, add_comm]
  exact sum_challengeNodesOn_receiver h (fun _ => 1) b path

/-- **Challenges along an appended protocol.** A path of `protocol₁.append protocol₂` is a path
`path₁` of `protocol₁` followed by a path of the suffix `protocol₂ path₁` (`Path.split`). The
challenge nodes it meets are those `path₁` meets in `protocol₁` and those the suffix path meets in
`protocol₂ path₁`, so their numbers add. When every challenge node of the composition has error
at most a common `e`, and the sum of the stages' challenge counts is at most `k` on every complete
path, `OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform` gives the soundness bound
`k • e`. -/
theorem card_challengeNodesOn_append :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    (path : Path (protocol₁.append protocol₂)) →
    (challengeNodesOn roles (protocol₁.append protocol₂) path).card =
      (challengeNodesOn roles protocol₁ (Path.split protocol₁ protocol₂ path).1).card +
        (challengeNodesOn roles (protocol₂ (Path.split protocol₁ protocol₂ path).1)
          (Path.split protocol₁ protocol₂ path).2).card
  | .pure _, _, _ => (zero_add _).symm
  | .liftBind a next, protocol₂, ⟨b, path⟩ => by
    have ih := card_challengeNodesOn_append (next b) (fun path' => protocol₂ ⟨b, path'⟩) path
    dsimp only [Path.split]
    rcases h : owner roles a
    · rw [card_challengeNodesOn_sender (next := next) h, ← ih]
      exact card_challengeNodesOn_sender (next := fun b => (next b).append fun path' =>
        protocol₂ ⟨b, path'⟩) h b path
    · rw [card_challengeNodesOn_receiver (next := next) h, add_right_comm, ← ih]
      exact card_challengeNodesOn_receiver (next := fun b => (next b).append fun path' =>
        protocol₂ ⟨b, path'⟩) h b path

/-- **Errors along an appended protocol.** Sum the errors that `combineDraw` combines along a path
of `p₁.append p₂`. The result is the sum of `ε₁` along the first part of the path (`Path.split`)
plus the sum of `ε₂` along the second part. With
`OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing`, this bounds the soundness error of a
chain whose stages have different errors by the sum of a bound for each stage. -/
theorem sum_challengeNodesOn_combineDraw :
    (p₁ : FreeM P Unit) → (p₂ : Path p₁ → FreeM P Unit) →
    (ε₁ : ChallengeNode roles p₁ → ℝ≥0∞) →
    (ε₂ : (path : Path p₁) → ChallengeNode roles (p₂ path) → ℝ≥0∞) →
    (path : Path (p₁.append p₂)) →
    ∑ c ∈ challengeNodesOn roles (p₁.append p₂) path,
        combineDraw (m := fun _ => ℝ≥0∞) roles p₁ p₂ ε₁ ε₂ c =
      ∑ c ∈ challengeNodesOn roles p₁ (Path.split p₁ p₂ path).1, ε₁ c +
        ∑ c ∈ challengeNodesOn roles (p₂ (Path.split p₁ p₂ path).1)
          (Path.split p₁ p₂ path).2, ε₂ _ c
  | .pure _, _, _, _, _ => (zero_add _).symm
  | .liftBind a next, p₂, ε₁, ε₂, ⟨b, path⟩ => by
    have ih := sum_challengeNodesOn_combineDraw (next b) (fun path' => p₂ ⟨b, path'⟩)
      (fun c => ε₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path' => ε₂ ⟨b, path'⟩) path
    dsimp only [Path.split]
    rcases h : owner roles a
    · rw [sum_challengeNodesOn_sender (next := next) h, ← ih]
      exact sum_challengeNodesOn_sender (next := fun b => (next b).append fun path' =>
        p₂ ⟨b, path'⟩) h _ b path
    · rw [sum_challengeNodesOn_receiver (next := next) h, add_assoc, ← ih]
      exact sum_challengeNodesOn_receiver (next := fun b => (next b).append fun path' =>
        p₂ ⟨b, path'⟩) h _ b path

/-- **Challenges along a count-down iteration.** Let `protocol k` be a protocol with `k` stages
left, in which `protocol (k + 1)` runs the stage protocol `stage k` and then `protocol k` on
every path. If every path of `stage i` meets at most `count i` challenge nodes and every path of
`protocol 0` at most `last`, then every path of `protocol k` meets at most
`∑ i < k, count i + last`. This is the special case of `card_challengeNodesOn_append` in which
the suffix `protocol k` is the same on every path of `stage k`. Chains built by
`StageChain.Composed.iterateDownFree` with a uniform-suffix builder such as
`StageChain.Composed.consFreeSeg` have this shape; a builder that continues with different
suffixes on different paths does not. Sum-check's chain, for example, has one challenge per
stage and none after the last. -/
theorem card_challengeNodesOn_countdown_le (protocol stage : ℕ → FreeM P Unit)
    (hprotocol : ∀ k, protocol (k + 1) = (stage k).append fun _ => protocol k)
    (count : ℕ → ℕ) (last : ℕ)
    (hstage : ∀ k path, (challengeNodesOn roles (stage k) path).card ≤ count k)
    (hlast : ∀ path, (challengeNodesOn roles (protocol 0) path).card ≤ last) :
    ∀ k path, (challengeNodesOn roles (protocol k) path).card ≤
      ∑ i ∈ Finset.range k, count i + last
  | 0, path => by simpa using hlast path
  | k + 1, path => by
    revert path
    rw [hprotocol k]
    intro path
    rw [card_challengeNodesOn_append, Finset.sum_range_succ]
    have h₁ := hstage k (Path.split (stage k) (fun _ => protocol k) path).1
    have h₂ := card_challengeNodesOn_countdown_le protocol stage hprotocol count last hstage hlast
      k (Path.split (stage k) (fun _ => protocol k) path).2
    omega

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}

/-- Sampling at the root receiver node is the root draw. -/
private theorem sampleAt_root {a : P.A} {next : P.B a → FreeM P PUnit}
    (draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp)
    (h : owner roles a = .receiver) :
    sampleAt roles draw (.root _) h = (draw ⟨.inl ⟨⟩, h⟩ : ProbComp (Move roles a)) :=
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
    (d : (c : ChallengeNode roles t) → OracleComp spec (challengeSpec roles t c))
    {a : P.A} {next : P.B a → FreeM P PUnit}
    (pathPrefix : Cursor.Spine t (.liftBind a next)) (h : owner roles a = .receiver) :
    StateT σ m (Move roles a) :=
  (fun x => Eq.mp (congrArg (Move roles) (spineNode_position pathPrefix)) x) <$>
    simulateQ H (d (spineChallenge roles pathPrefix h))

/-- If the interpreted challenge programs `d` give every event the probability it has under
`draw`, at every node and state, then `challengeActionAt H d` gives every event the probability
it has under `sampleAt roles draw`. -/
theorem challengeActionAt_marginals {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {spec : OracleSpec ι} {t : FreeM P PUnit}
    (H : QueryImpl spec (StateT σ m))
    (d : (c : ChallengeNode roles t) → OracleComp spec (challengeSpec roles t c))
    (draw : QueryImpl (challengeSpec roles t) ProbComp)
    (marginals : ∀ c st (event : challengeSpec roles t c → Prop),
      Pr{let x ← (simulateQ H (d c)).run' st}[event x] = Pr{let x ← draw c}[event x])
    {a : P.A} {next : P.B a → FreeM P PUnit}
    (pathPrefix : Cursor.Spine t (.liftBind a next)) (h : owner roles a = .receiver)
    (st : σ) (event : Move roles a → Prop) :
    Pr{let x ← (challengeActionAt H d pathPrefix h).run' st}[event x] =
      Pr{let x ← sampleAt roles draw pathPrefix h}[event x] :=
  (prEvent_state_map (simulateQ H (d (spineChallenge roles pathPrefix h))) _ st _).trans
    ((marginals (spineChallenge roles pathPrefix h) st _).trans
      (prEvent_map (draw (spineChallenge roles pathPrefix h)) _ event).symm)

/-- The root cursor does not change the type of the interpreted move. -/
private theorem challengeActionAt_root {m : Type → Type v} [Monad m] [LawfulMonad m]
    {ι σ : Type} {spec : OracleSpec ι} {a : P.A} {next : P.B a → FreeM P PUnit}
    (H : QueryImpl spec (StateT σ m))
    (d : (c : ChallengeNode roles (.liftBind a next)) →
      OracleComp spec (challengeSpec roles (.liftBind a next) c)) (h : owner roles a = .receiver) :
    challengeActionAt H d (.root (.liftBind a next)) h = simulateQ H (d ⟨.inl ⟨⟩, h⟩) :=
  LawfulFunctor.id_map _

/-- A run whose continuation accepts only after an escape accepts with probability at most the
supremum, over paths of the protocol spec, of the summed node errors along the path. -/
theorem prEvent_run_state_le_of_local {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec (StateT σ m)) (ev : β → Prop) (t : FreeM P PUnit) :
    ∀ {ProverOut : Generic.Transcript roles t → Type}
      (G : ∀ {t' : FreeM P PUnit}, (pathPrefix : Cursor.Spine t t') → PartialTranscriptAt roles
        pathPrefix → Prop)
      (ε : ChallengeNode roles t → ℝ≥0∞)
      (d : (c : ChallengeNode roles t) → OracleComp spec (challengeSpec roles t c))
      (k : (tr : Generic.Transcript roles t) → ProverOut tr → OracleComp spec β),
      (∀ (a : P.A) (next : P.B a → FreeM P PUnit)
        (pathPrefix : Cursor.Spine t (.liftBind a next)) (h : owner roles a = .receiver)
        (history : PartialTranscriptAt roles pathPrefix) (st : σ),
        Pr{let x ← (challengeActionAt H d pathPrefix h).run' st}[¬ G pathPrefix history ∧
          G (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc roles pathPrefix history x)] ≤ ε (spineChallenge roles
              pathPrefix h)) →
      (∀ tr out st, ¬ EscapeAlong roles t G tr →
        Pr{let y ← (simulateQ H (k tr out)).run' st}[ev y] = 0) →
      ∀ (p : Focal roles (OracleComp spec) t ProverOut) (st : σ),
      Pr{let y ← (simulateQ H (Interaction.TwoParty.Lens.run t p (sampler roles t d) >>=
          fun r => k r.1 r.2.1)).run' st}[ev y] ≤
        ⨆ path : Path t, ∑ c ∈ challengeNodesOn roles t path, ε c := by
  induction t using FreeM.rec with
  | pure u =>
    cases u
    intro ProverOut G ε d k hlocal hk p st
    refine le_trans ?_ zero_le
    have hrun : (Interaction.TwoParty.Lens.run (.pure ⟨⟩ : FreeM P PUnit) p (sampler roles _ d) >>=
        fun r => k r.1 r.2.1) = p >>= k ⟨⟩ := by
      refine (congrArg (fun x => x >>= fun r => k r.1 r.2.1)
        (run_done (l := roles) (OutC := fun _ => PUnit) p
        (sampler roles (.pure ⟨⟩) d : OracleComp spec PUnit))).trans ?_
      refine (bind_assoc _ _ _).trans (bind_congr fun out => ?_)
      exact LawfulMonad.pure_bind _ _
    rw [hrun, simulateQ_bind, StateT.run'_bind']
    exact prEvent_bind_le_of_forall_le _ _ _ fun z => (hk ⟨⟩ z.1 z.2 id).le
  | liftBind a next ih =>
    intro ProverOut G ε d k hlocal hk p st
    -- The induction hypothesis below the move `x`, with every index shifted past the node.
    have hsub := fun (x : Move roles a) hk'
        (q : Focal roles (OracleComp spec) (next (roles.toFunB a x)) (fun tr => ProverOut ⟨x, tr⟩))
        (st' : σ) => ih (roles.toFunB a x)
      (fun pathPrefix history => G (.down (roles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩, history⟩)
      (fun c => ε ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩)
      (fun c => d ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩) (fun tr out => k ⟨x, tr⟩ out)
      (fun a' next' pathPrefix h history st => hlocal a' next' (.down _ pathPrefix) h ⟨⟨x, rfl⟩,
        history⟩ st)
      hk' q st'
    rcases (show owner roles a = .sender ∨ owner roles a = .receiver by
      cases owner roles a <;> simp) with hown | hown
    · rw [run_sampler_sender hown, simulateQ_bind, StateT.run'_bind']
      refine prEvent_bind_le_of_forall_le _ _ _ fun z => ?_
      refine (hsub z.1.1 (fun tr out st hne => hk ⟨z.1.1, tr⟩ out st fun hesc =>
          hesc.elim (fun h => nomatch h.1.symm.trans hown) hne) z.1.2 z.2).trans ?_
      refine iSup_le fun path => le_iSup_of_le ⟨roles.toFunB a z.1.1, path⟩ ?_
      rw [sum_challengeNodesOn_sender hown]
    · obtain ⟨q, hq⟩ : ∃ q : OracleComp spec ((x : Move roles a) →
          Focal roles (OracleComp spec) (next (roles.toFunB a x)) (fun tr => ProverOut ⟨x, tr⟩)),
          cast (congrArg (fun r => OracleComp spec (Choice .focal r (Move roles a)
            (fun x => Focal roles (OracleComp spec) (next (roles.toFunB a x))
              (fun tr => ProverOut ⟨x, tr⟩)))) hown) p = q := ⟨_, rfl⟩
      rw [run_sampler_receiver hown, hq, simulateQ_bind, StateT.run'_bind']
      simp only [simulateQ_bind H (d ⟨.inl ⟨⟩, hown⟩),
        StateT.run'_bind' (simulateQ H (d ⟨.inl ⟨⟩, hown⟩))]
      rcases isEmpty_or_nonempty (Path (FreeM.liftBind a next)) with hempty | hne
      · refine le_trans ?_ zero_le
        refine prEvent_bind_le_of_forall_le _ _ _ fun z =>
          prEvent_bind_le_of_forall_le _ _ _ fun w => ?_
        let x := w.1
        have : IsEmpty (Generic.Transcript roles (next (roles.toFunB a x))) :=
          ⟨fun tr => hempty.false ⟨_, tr.path⟩⟩
        refine (hsub x (fun tr => isEmptyElim tr) _ w.2).trans ?_
        have : IsEmpty (Path (next (roles.toFunB a x))) := ⟨fun path => hempty.false ⟨_, path⟩⟩
        rw [iSup_of_empty]
        exact bot_le
      · refine prEvent_bind_le_of_forall_le _ _ _ fun z => ?_
        refine (prEvent_bind_le_prEvent_add
          ((simulateQ H (d ⟨.inl ⟨⟩, hown⟩)).run z.2)
          (fun w => (simulateQ H (Interaction.TwoParty.Lens.run (next (roles.toFunB a w.1))
            (z.1 w.1) (sampler roles _ fun c => d ⟨.inr ⟨roles.toFunB a w.1, c.val⟩, c.property⟩)
              >>=
              fun r => k ⟨w.1, r.1⟩ r.2.1)).run' w.2)
          (fun w => ¬ G (.root _) ⟨⟩ ∧
            G (.down (roles.toFunB a w.1) (.root _)) ⟨⟨w.1, rfl⟩, ⟨⟩⟩) ev
          (ε := ⨆ path : Path (FreeM.liftBind a next),
            ∑ c ∈ challengeNodesOn roles (next path.1) path.2,
              ε ⟨.inr ⟨path.1, c.val⟩, c.property⟩)
          fun w hx => (hsub w.1 (fun tr out st hne => hk ⟨w.1, tr⟩ out st fun hesc =>
            hesc.elim (fun h => hx ⟨h.2.1, h.2.2⟩) hne) _ w.2).trans
            (iSup_le fun path => le_iSup_of_le ⟨roles.toFunB a w.1, path⟩ le_rfl)).trans ?_
        have hflip := hlocal a next (.root _) hown ⟨⟩ z.2
        rw [challengeActionAt_root] at hflip
        have hflip' : Pr{let w ← (simulateQ H (d ⟨.inl ⟨⟩, hown⟩)).run z.2}[
            ¬ G (.root _) ⟨⟩ ∧ G (.down (roles.toFunB a w.1) (.root _))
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
`ev` probability at most the supremum, over paths of the protocol spec, of the summed node errors.
-/
theorem prEvent_run_state_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec (StateT σ m)) (ev : β → Prop) (t : FreeM P PUnit) :
    ∀ {ProverOut : Generic.Transcript roles t → Type}
      (G : ∀ {t' : FreeM P PUnit}, (pathPrefix : Cursor.Spine t t') → PartialTranscriptAt roles
        pathPrefix → Prop)
      (draw : QueryImpl (challengeSpec roles t) ProbComp)
      (ε : ChallengeNode roles t → ℝ≥0∞)
      (d : (c : ChallengeNode roles t) → OracleComp spec (challengeSpec roles t c))
      (k : (tr : Generic.Transcript roles t) → ProverOut tr → OracleComp spec β),
      (∀ c st (event : challengeSpec roles t c → Prop),
        Pr{let x ← (simulateQ H (d c)).run' st}[event x] =
          Pr{let x ← draw c}[event x]) →
      (∀ (a : P.A) (next : P.B a → FreeM P PUnit)
        (pathPrefix : Cursor.Spine t (.liftBind a next)) (h : owner roles a = .receiver)
        (history : PartialTranscriptAt roles pathPrefix),
        Pr{let x ← sampleAt roles draw pathPrefix h}[¬ G pathPrefix history ∧
          G (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc roles pathPrefix history x)] ≤ ε (spineChallenge roles
              pathPrefix h)) →
      (∀ tr out st, ¬ EscapeAlong roles t G tr →
        Pr{let y ← (simulateQ H (k tr out)).run' st}[ev y] = 0) →
      ∀ (p : Focal roles (OracleComp spec) t ProverOut) (st : σ),
      Pr{let y ← (simulateQ H (Interaction.TwoParty.Lens.run t p (sampler roles t d) >>=
          fun r => k r.1 r.2.1)).run' st}[ev y] ≤
        ⨆ path : Path t, ∑ c ∈ challengeNodesOn roles t path, ε c := by
  intro ProverOut G draw ε d k hd hlocal hk p st
  apply prEvent_run_state_le_of_local H ev t G ε d k _ hk p st
  intro a next pathPrefix h history st
  let event : Move roles a → Prop := fun x => ¬ G pathPrefix history ∧
    G (pathPrefix.comp (.down (roles.toFunB a x) (.root _))) (PartialTranscriptAt.snoc roles
      pathPrefix history x)
  calc
    _ = Pr{let x ← sampleAt roles draw pathPrefix h}[event x] :=
      challengeActionAt_marginals H d draw hd pathPrefix h st event
    _ ≤ _ := hlocal a next pathPrefix h history

/-- `prEvent_run_state_le` for a stateless interpretation `H` in any lawful monad with a
probability semantics. If the interpreted challenge programs give every event the probability it
has under `draw`, and every flip under `draw` has probability at most its node error, then `ev`
has probability at most the supremum, over paths of the protocol spec, of the summed node errors.
The prover and the final continuation may fail. No attachment or losslessness is required. -/
theorem prEvent_run_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec m) (ev : β → Prop) (t : FreeM P PUnit)
    {ProverOut : Generic.Transcript roles t → Type}
    (G : ∀ {t' : FreeM P PUnit}, (pathPrefix : Cursor.Spine t t') → PartialTranscriptAt roles
      pathPrefix → Prop)
    (draw : QueryImpl (challengeSpec roles t) ProbComp)
    (ε : ChallengeNode roles t → ℝ≥0∞)
    (d : (c : ChallengeNode roles t) → OracleComp spec (challengeSpec roles t c))
    (k : (tr : Generic.Transcript roles t) → ProverOut tr → OracleComp spec β)
    (hd : ∀ c (event : challengeSpec roles t c → Prop),
      Pr{let x ← simulateQ H (d c)}[event x] = Pr{let x ← draw c}[event x])
    (hlocal : ∀ (a : P.A) (next : P.B a → FreeM P PUnit)
      (pathPrefix : Cursor.Spine t (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      Pr{let x ← sampleAt roles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history x)] ≤ ε (spineChallenge roles
            pathPrefix h))
    (hk : ∀ tr out, ¬ EscapeAlong roles t G tr →
      Pr{let y ← simulateQ H (k tr out)}[ev y] = 0)
    (p : Focal roles (OracleComp spec) t ProverOut) :
    Pr{let y ← simulateQ H (Interaction.TwoParty.Lens.run t p (sampler roles t d) >>=
      fun r => k r.1 r.2.1)}[ev y] ≤
        ⨆ path : Path t, ∑ c ∈ challengeNodesOn roles t path, ε c := by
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

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)

/-- A run against prefix-dependent challenge programs (`runPrefixChallenges`) gives `ev`
probability at most the supremum, over paths of the protocol spec, of the summed node errors. The
hypotheses are that each program `d pathPrefix h history` flips the state at its own history with
probability at most the node error, and that `k` gives `ev` probability zero without an escape. The
monad may lose probability mass. -/
theorem prEvent_runPrefixChallenges_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {ι β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec m) (ev : β → Prop) (protocol : FreeM P PUnit) :
    ∀ {ProverOut : Generic.Transcript roles protocol → Type}
      (G : ∀ {t}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles pathPrefix →
        Prop)
      (ε : ChallengeNode roles protocol → ℝ≥0∞) (d : PrefixChallengePrograms roles spec protocol)
      (k : (tr : Generic.Transcript roles protocol) → ProverOut tr → OracleComp spec β),
      (∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a =
        .receiver) history,
        Pr{let x ← simulateQ H (d pathPrefix h history)}[¬ G pathPrefix history ∧
          G (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
            (PartialTranscriptAt.snoc roles pathPrefix history x)] ≤ ε (spineChallenge roles
              pathPrefix h)) →
      (∀ tr out, ¬ EscapeAlong roles protocol G tr → Pr{let y ← simulateQ H (k tr out)}[ev y] = 0) →
      ∀ p : Focal roles (OracleComp spec) protocol ProverOut,
      Pr{let y ← simulateQ H (runPrefixChallenges roles protocol p d >>= fun r => k r.1 r.2.1)}[ev
        y] ≤
        ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn roles protocol path, ε c := by
  induction protocol using FreeM.rec with
  | pure u =>
    cases u
    intro ProverOut G ε d k hlocal hk p
    simp only [runPrefixChallenges_done, bind_assoc, LawfulMonad.pure_bind, simulateQ_bind]
    exact (prEvent_bind_le_of_forall_le _ _ _ fun out => (hk ⟨⟩ out id).le).trans zero_le
  | liftBind a next ih =>
    intro ProverOut G ε d k hlocal hk p
    have hsub := fun (x : Move roles a) hk'
        (q : Focal roles (OracleComp spec) (next (roles.toFunB a x)) (fun tr => ProverOut ⟨x, tr⟩))
          =>
      ih (roles.toFunB a x)
        (fun pathPrefix history => G (.down (roles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩, history⟩)
        (fun c => ε ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩)
        (fun pathPrefix h history => d (.down (roles.toFunB a x) pathPrefix) h ⟨⟨x, rfl⟩, history⟩)
        (fun tr out => k ⟨x, tr⟩ out)
        (fun a' next' pathPrefix h history => hlocal a' next' (.down _ pathPrefix) h ⟨⟨x, rfl⟩,
          history⟩)
        hk' q
    simp only [simulateQ_bind] at hsub
    cases hown : owner roles a with
    | sender =>
      rw [runPrefixChallenges_sender roles hown]
      simp only [simulateQ_bind, bind_assoc, LawfulMonad.pure_bind]
      refine prEvent_bind_le_of_forall_le _ _ _ fun v => ?_
      refine (hsub v.1 (fun tr out hne => hk ⟨v.1, tr⟩ out fun hesc =>
        hesc.elim (fun h => nomatch h.1.symm.trans hown) hne) v.2).trans ?_
      refine iSup_le fun path => le_iSup_of_le ⟨roles.toFunB a v.1, path⟩ ?_
      rw [sum_challengeNodesOn_sender hown]
    | receiver =>
      rw [runPrefixChallenges_receiver roles hown]
      simp only [simulateQ_bind, bind_assoc, LawfulMonad.pure_bind]
      refine prEvent_bind_le_of_forall_le _ _ _ fun f => ?_
      rcases isEmpty_or_nonempty (Path (FreeM.liftBind a next)) with hempty | hne
      · refine le_trans ?_ zero_le
        refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
        let : IsEmpty (Generic.Transcript roles (next (roles.toFunB a x))) :=
          ⟨fun tr => hempty.false ⟨_, tr.path⟩⟩
        refine (hsub x (fun tr => isEmptyElim tr) (f x)).trans ?_
        let : IsEmpty (Path (next (roles.toFunB a x))) := ⟨fun path => hempty.false ⟨_, path⟩⟩
        rw [iSup_of_empty]
        exact bot_le
      · refine (prEvent_bind_le_prEvent_add _ _
          (fun x => ¬ G (.root _) ⟨⟩ ∧
            G (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩) ev
          (ε := ⨆ path : Path (FreeM.liftBind a next),
            ∑ c ∈ challengeNodesOn roles (next path.1) path.2,
              ε ⟨.inr ⟨path.1, c.val⟩, c.property⟩)
          fun x hx => (hsub x (fun tr out hne => hk ⟨x, tr⟩ out fun hesc =>
            hesc.elim (fun h => hx ⟨h.2.1, h.2.2⟩) hne) (f x)).trans
            (iSup_le fun path => le_iSup_of_le ⟨roles.toFunB a x, path⟩ le_rfl)).trans ?_
        refine (add_le_add (hlocal a next (.root _) hown ⟨⟩) le_rfl).trans ?_
        rw [ENNReal.add_iSup]
        exact iSup_le fun path => le_iSup_of_le path
          (le_of_eq (sum_challengeNodesOn_receiver hown ε path.1 path.2).symm)

/-- A state function bounds soundness against prefix-dependent challenge programs. On a
statement outside the input language, `ev` has probability at most the supremum of the
summed node errors over paths of the protocol spec. The final continuation `k` is explicit and may
fail. The premise `final` requires the state function's acceptance predicate only when the final
event has positive probability. `Verifier.nonAdaptiveSoundnessWithRun_of_localSoundness` proves the
same link from a plain verifier's decision for runs with node-indexed challenges, through
`prEvent_run_state_le_of_local`. -/
theorem prEvent_runPrefixChallenges_soundness {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι β : Type} {spec : OracleSpec ι} {protocol : FreeM P PUnit} {StmtIn : Type}
    {language : Set StmtIn} {accepts : StmtIn → Generic.Transcript roles protocol → Prop}
    (F : StateFunction roles protocol StmtIn language accepts)
    (H : QueryImpl spec m) (ev : β → Prop) (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (d : PrefixChallengePrograms roles spec protocol)
    {ProverOut : Generic.Transcript roles protocol → Type}
    (k : (tr : Generic.Transcript roles protocol) → ProverOut tr → OracleComp spec β)
    (stmt : StmtIn) (hlang : stmt ∉ language)
    (hlocal : ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (h : owner roles a = .receiver) history,
      Pr{let x ← simulateQ H (d pathPrefix h history)}[¬ F.toFun pathPrefix history stmt ∧
        F.toFun (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history x) stmt] ≤ ε
          (spineChallenge roles pathPrefix h))
    (final : ∀ tr out, 0 < Pr{let y ← simulateQ H (k tr out)}[ev y] → accepts stmt tr)
    (p : Focal roles (OracleComp spec) protocol ProverOut) :
    Pr{let y ← simulateQ H (runPrefixChallenges roles protocol p d >>= fun r => k r.1 r.2.1)}[ev y]
      ≤
      ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn roles protocol path, ε c := by
  apply prEvent_runPrefixChallenges_le roles H ev protocol (fun pathPrefix history => F.toFun
    pathPrefix history stmt)
    ε d k hlocal _ p
  intro tr out hne
  by_contra hpos
  exact hne (F.escapeAlong roles hlang (final tr out (pos_iff_ne_zero.2 hpos)))

end PrefixExecution

section PathBounds

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {protocol : FreeM P Unit}

/-- The path supremum of summed node errors is at most the sum of all node errors. -/
theorem iSup_sum_challengeNodesOn_le_tsum (ε : ChallengeNode roles protocol → ℝ≥0∞) :
    ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn roles protocol path, ε c ≤ ∑' c, ε c :=
  iSup_le fun _ => sum_le_tsum _

/-- Distinct challenge ranks along each path bound the path error by the finite rank sum.
The ranks need not be consecutive, and errors may vary arbitrarily with the rank. -/
theorem iSup_sum_challengeNodesOn_le_rank_sum (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (rank : ChallengeNode roles protocol → ℕ) (error : ℕ → ℝ≥0∞) (first count : ℕ)
    (hinj : ∀ path, Set.InjOn rank (challengeNodesOn roles protocol path))
    (hrange : ∀ path c, c ∈ challengeNodesOn roles protocol path → rank c ∈ Finset.Ico first count)
    (hε : ∀ c, ε c ≤ error (rank c)) :
    ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn roles protocol path, ε c ≤
      ∑ j ∈ Finset.Ico first count, error j := by
  classical
  refine iSup_le fun path => ?_
  calc
    ∑ c ∈ challengeNodesOn roles protocol path, ε c ≤
        ∑ c ∈ challengeNodesOn roles protocol path, error (rank c) :=
      Finset.sum_le_sum fun c _ => hε c
    _ = ∑ j ∈ (challengeNodesOn roles protocol path).image rank, error j :=
      (Finset.sum_image (hinj path)).symm
    _ ≤ ∑ j ∈ Finset.Ico first count, error j :=
      Finset.sum_le_sum_of_subset (by
        intro j hj
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
        exact hrange path c hc)

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, the path supremum of summed node errors is at most `k • e`. -/
theorem iSup_sum_challengeNodesOn_le_nsmul {ε : ChallengeNode roles protocol → ℝ≥0∞} {e : ℝ≥0∞}
    {k : ℕ}
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn roles protocol path).card ≤ k) :
    ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn roles protocol path, ε c ≤ k • e :=
  iSup_le fun path => (Finset.sum_le_sum fun c _ => hε c).trans <| by
    rw [Finset.sum_const]
    exact nsmul_le_nsmul_left zero_le (hcount path)

/-- Pulling node errors back along a map of challenge nodes does not increase the
state-restoration bound `Q * (⨆ c, ε c) + ⨆ path, ∑ ε c`, if every path sum of the pulled-back
errors is bounded by the corresponding path sum of `ε`. The protocols may use different
functors and roles. -/
theorem srError_comap_le {P' : PFunctor.{v, 0}} {roles' : PFunctor.Lens P' rolePoly0}
    {protocol' : FreeM P' Unit} (Q : ℕ)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (f : ChallengeNode roles' protocol' → ChallengeNode roles protocol)
    (g : Path protocol' → Path protocol)
    (hsum : ∀ path, ∑ c ∈ challengeNodesOn roles' protocol' path, ε (f c) ≤
      ∑ c ∈ challengeNodesOn roles protocol (g path), ε c) :
    Q * (⨆ c, ε (f c)) + ⨆ path, ∑ c ∈ challengeNodesOn roles' protocol' path, ε (f c) ≤
      Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn roles protocol path, ε c := by
  gcongr
  · exact iSup_le fun c => le_iSup ε (f c)
  · exact iSup_le fun path => (hsum path).trans
      (le_iSup (fun path => ∑ c ∈ challengeNodesOn roles protocol path, ε c) (g path))

end PathBounds

section Plain

/-- A run of `V` gives an event on its outcome probability at most the supremum, over paths of the
protocol spec, of the summed node errors, under two conditions. First, the queries are answered by a
stateful implementation `H`, and from every state the interpreted challenge at each receiver node
makes the prefix family `G` go from false to true with probability at most the node error. Second,
the event has positive probability after the verifier's decision at a transcript only if `G` escapes
along that transcript. Plain soundness and plain knowledge soundness both reduce to this bound. -/
theorem Verifier.prEvent_run_le_of_local
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    {ProverOut : Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (H : QueryImpl (ambient + challengeSpec plainRoles protocol) (StateT σ m))
    (G : ∀ {t : ProtocolSpec}, (pathPrefix : Cursor.Spine protocol t) →
      PartialTranscriptAt plainRoles pathPrefix → Prop)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (localBound : ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (h : owner plainRoles a = .receiver) (history : PartialTranscriptAt plainRoles pathPrefix) st,
      Pr{let x ← (challengeActionAt H
        (fun c => liftM ((ambient + challengeSpec plainRoles protocol).query (.inr c)))
          pathPrefix h).run' st}[¬ G pathPrefix history ∧
            G (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
              (PartialTranscriptAt.snoc plainRoles pathPrefix history x)] ≤
        ε (spineChallenge plainRoles pathPrefix h))
    (stmt : StmtIn) (event : Outcome plainRoles protocol ProverOut StmtOut → Prop)
    (escape : ∀ tr out st, 0 < Pr{let verdict ← (simulateQ
        (⟨fun q => H (.inl q)⟩ : QueryImpl ambient (StateT σ m))
        (V.verify stmt tr).run).run' st}[event ⟨tr, out, verdict⟩] →
      EscapeAlong plainRoles protocol G tr)
    (prover : ProverStrategy ambient protocol ProverOut) (st : σ) :
    Pr{let obs ← (simulateQ H (V.run stmt prover)).run' st}[event obs] ≤
      ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c := by
  let k : (tr : Transcript protocol) → ProverOut tr →
      OracleComp (ambient + challengeSpec plainRoles protocol)
        (Outcome plainRoles protocol ProverOut StmtOut) :=
    fun tr out => (fun v => (⟨tr, out, v⟩ : Outcome plainRoles protocol ProverOut StmtOut)) <$>
      OracleComp.liftComp (V.verify stmt tr).run (ambient + challengeSpec plainRoles protocol)
  have hrun : V.run stmt prover = Interaction.TwoParty.Lens.run protocol
      (Generic.ProverStrategy.simulate
        ⟨fun q => liftM ((ambient + challengeSpec plainRoles protocol).query (.inl q))⟩ prover)
      (sampler plainRoles protocol fun c => liftM ((ambient + challengeSpec plainRoles
        protocol).query (.inr c)))
        >>= fun r => k r.1 r.2.1 := by
    unfold Verifier.run
    refine bind_congr fun r => ?_
    exact LawfulMonad.bind_pure_comp _ _
  rw [hrun]
  refine prEvent_run_state_le_of_local H event protocol G ε _ k localBound ?_ _ st
  intro tr out st hne
  by_contra hpos
  apply hne
  apply escape tr out st
  refine pos_iff_ne_zero.2 ?_
  have hdec := QueryImpl.simulateQ_liftComp_left_eq_of_apply H
    ⟨fun q => H (.inl q)⟩ (fun _ => rfl) (V.verify stmt tr).run
  simpa only [k, simulateQ_map, hdec, StateT.run'_eq, StateT.run_map, prEvent_map] using hpos

/-- `Verifier.prEvent_run_le_of_local` when `H` answers every challenge with the distribution of
`draw` from every state (`FreshChallengesAt`). The flip bound is then a bound under `draw`: at
each receiver node, the challenge makes `G` go from false to true with probability at most the
node error. -/
theorem Verifier.prEvent_run_le_of_escape
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    {ProverOut : Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (H : QueryImpl (ambient + challengeSpec plainRoles protocol) (StateT σ m))
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    (fresh : FreshChallengesAt H draw)
    (G : ∀ {t : ProtocolSpec}, (pathPrefix : Cursor.Spine protocol t) →
      PartialTranscriptAt plainRoles pathPrefix → Prop)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (localBound : ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (h : owner plainRoles a = .receiver) (history : PartialTranscriptAt plainRoles pathPrefix),
      Pr{let x ← sampleAt plainRoles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc plainRoles pathPrefix history x)] ≤
        ε (spineChallenge plainRoles pathPrefix h))
    (stmt : StmtIn) (event : Outcome plainRoles protocol ProverOut StmtOut → Prop)
    (escape : ∀ tr out st, 0 < Pr{let verdict ← (simulateQ
        (⟨fun q => H (.inl q)⟩ : QueryImpl ambient (StateT σ m))
        (V.verify stmt tr).run).run' st}[event ⟨tr, out, verdict⟩] →
      EscapeAlong plainRoles protocol G tr)
    (prover : ProverStrategy ambient protocol ProverOut) (st : σ) :
    Pr{let obs ← (simulateQ H (V.run stmt prover)).run' st}[event obs] ≤
      ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c := by
  refine V.prEvent_run_le_of_local H G ε (fun a next pathPrefix h history st => ?_) stmt event
    escape prover st
  let flip : Move plainRoles a → Prop := fun x => ¬ G pathPrefix history ∧
    G (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles pathPrefix history x)
  calc
    _ = Pr{let x ← sampleAt plainRoles draw pathPrefix h}[flip x] :=
      challengeActionAt_marginals H _ draw (fun c st event => by
        rw [simulateQ_spec_query]
        exact fresh st c event) pathPrefix h st flip
    _ ≤ _ := localBound a next pathPrefix h history

/-- Soundness when the queries are answered by a stateful implementation `H`, starting from an
initial state drawn from `init`. The local bound must hold from every ambient state `st`, and the
full-transcript condition asks for acceptance from some ambient state. The conclusion bounds the
cheating probability for every initial distribution by the worst-path sum of the node errors;
`run'` discards the final state. -/
theorem Verifier.nonAdaptiveSoundnessWithRun_of_localSoundness
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type} {V : Verifier ambient protocol StmtIn
      StmtOut} {init : m σ}
    {H : QueryImpl (ambient + challengeSpec plainRoles protocol) (StateT σ m)}
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (F : StateFunction plainRoles protocol _ inputLanguage
      (fun stmt tr => ∃ st, V.validAcceptanceWithRun ⟨fun q => H (.inl q)⟩
        (fun x => x.run' st) outputLanguage stmt tr))
    (localBound : ∀ stmt ∉ inputLanguage,
      ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner plainRoles a =
        .receiver)
        (history : PartialTranscriptAt plainRoles pathPrefix) st,
        Pr{let x ← (challengeActionAt H
          (fun c => liftM ((ambient + challengeSpec plainRoles protocol).query (.inr c)))
            pathPrefix h).run' st}[¬ F.toFun pathPrefix history stmt ∧
              F.toFun (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
                (PartialTranscriptAt.snoc plainRoles pathPrefix history x) stmt] ≤
                  ε (spineChallenge plainRoles pathPrefix h)) :
    V.nonAdaptiveSoundnessWithRun (fun c => do (simulateQ H c).run' (← init)) inputLanguage
      outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  intro ProverOut stmt hlang (p : ProverStrategy ambient protocol ProverOut)
  change Pr{let obs ← (do (simulateQ H (V.run stmt p)).run' (← init))}[_] ≤ _
  refine prEvent_bind_le_of_forall_le _ _ _ fun st => ?_
  refine V.prEvent_run_le_of_local H (fun pathPrefix history => F.toFun pathPrefix history stmt)
    ε (localBound stmt hlang) stmt _ (fun tr out st hpos => ?_) p st
  exact StateFunction.escapeAlong plainRoles F hlang ⟨st, hpos⟩

/-- Round-by-round soundness implies `Verifier.nonAdaptiveSoundnessWithRun` for a stateful
interpretation `H` whose challenge answers have the distribution of `draw` from every state
(`FreshChallengesAt`). The error is the supremum, over paths of the protocol spec, of the summed
node errors. -/
theorem Verifier.nonAdaptiveSoundnessWithRun_of_rbrSoundnessUsing
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type} {V : Verifier ambient protocol StmtIn
      StmtOut} {init : m σ}
    {H : QueryImpl (ambient + challengeSpec plainRoles protocol) (StateT σ m)}
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (fresh : FreshChallengesAt H draw)
    (h : Interactive.rbrSoundnessUsing plainRoles protocol
      inputLanguage
      (fun stmt tr => ∃ st, V.validAcceptanceWithRun ⟨fun q => H (.inl q)⟩
        (fun x => x.run' st) outputLanguage stmt tr) draw ε) :
    V.nonAdaptiveSoundnessWithRun (fun c => do (simulateQ H c).run' (← init)) inputLanguage
      outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  obtain ⟨F, hF⟩ := h
  apply Verifier.nonAdaptiveSoundnessWithRun_of_localSoundness F
  intro stmt hlang a next pathPrefix h history st
  let event : Move plainRoles a → Prop := fun x => ¬ F.toFun pathPrefix history stmt ∧
    F.toFun (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles pathPrefix history x) stmt
  calc
    _ = Pr{let x ← sampleAt plainRoles draw pathPrefix h}[event x] :=
      challengeActionAt_marginals H _ draw (fun c st event => by
        rw [simulateQ_spec_query]
        exact fresh st c event) pathPrefix h st event
    _ ≤ _ := hF stmt hlang a next pathPrefix h history

/-- Round-by-round soundness implies `Verifier.nonAdaptiveSoundnessWithHandler H` when `H` answers
challenges with the distribution of `draw` (`FreshChallenges`). The error is the supremum, over
paths of the protocol spec, of the summed node errors. The monad `m` is any lawful monad with a
probability semantics, and it may lose probability mass. -/
theorem Verifier.nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing {m : Type → Type v} [Monad m]
    [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type} {V : Verifier ambient protocol StmtIn StmtOut}
    {H : QueryImpl (ambient + challengeSpec plainRoles protocol) m}
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundnessUsing plainRoles protocol
      inputLanguage
      (V.validAcceptanceWithHandler ⟨fun q => H (.inl q)⟩ outputLanguage)
        draw ε) :
    V.nonAdaptiveSoundnessWithHandler H inputLanguage outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  let H' := H.liftTarget (StateT Unit m)
  have hlift {α : Type} (c : OracleComp (ambient + challengeSpec plainRoles protocol) α)
      (st : Unit) : (simulateQ H' c).run' st = simulateQ H c := by
    rw [simulateQ_liftTarget, StateT.liftM_def, StateT.run'_lift']
  have hfresh : FreshChallengesAt H' draw := by
    intro st c event
    simpa only [H', QueryImpl.liftTarget_apply, StateT.liftM_def, StateT.run'_lift']
      using fresh c event
  have hacc : ∀ stmt tr,
      (∃ st : Unit, V.validAcceptanceWithRun ⟨fun q => H' (.inl q)⟩
        (fun x => x.run' st) outputLanguage stmt tr) ↔
      V.validAcceptanceWithHandler ⟨fun q => H (.inl q)⟩ outputLanguage
        stmt tr := by
    intro stmt tr
    change (∃ st : Unit, 0 < Pr{let v ←
      (simulateQ (QueryImpl.liftTarget (StateT Unit m)
          (⟨fun q => H (.inl q)⟩ : QueryImpl ambient m))
        (V.verify stmt tr).run).run' st}[
          ∃ t, v = some t ∧ t ∈ outputLanguage]) ↔ _
    simp only [simulateQ_stateLift_run', exists_const]
    rfl
  have h' : Interactive.rbrSoundnessUsing plainRoles protocol
    inputLanguage
      (fun stmt tr => ∃ st : Unit, V.validAcceptanceWithRun ⟨fun q => H' (.inl q)⟩
        (fun x => x.run' st) outputLanguage stmt tr) draw ε := by
    simpa only [hacc] using h
  have bound :=
    Verifier.nonAdaptiveSoundnessWithRun_of_rbrSoundnessUsing (init := pure ()) hfresh h'
  simpa only [hlift, LawfulMonad.pure_bind] using bound

/-- Round-by-round soundness implies `Verifier.nonAdaptiveSoundnessWithHandler H` with the sum of
all node errors, when `H` answers challenges with the distribution of `draw` (`FreshChallenges`). -/
theorem Verifier.nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing_tsum {m : Type → Type v}
    [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type} {V : Verifier ambient protocol StmtIn StmtOut}
    {H : QueryImpl (ambient + challengeSpec plainRoles protocol) m}
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundnessUsing plainRoles protocol
      inputLanguage
      (V.validAcceptanceWithHandler ⟨fun q => H (.inl q)⟩ outputLanguage)
        draw ε) :
    V.nonAdaptiveSoundnessWithHandler H inputLanguage outputLanguage (∑' c, ε c) :=
  fun ProverOut stmt hlang p =>
  (nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing fresh h ProverOut stmt hlang p).trans
    (iSup_sum_challengeNodesOn_le_tsum ε)

/-- Round-by-round soundness implies `Verifier.nonAdaptiveSoundnessWithHandler H` with error
`k • e`, when `H` answers challenges with the distribution of `draw`, every node error is at most
`e` and every path of the protocol spec meets at most `k` challenge nodes. -/
theorem Verifier.nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing_uniform {m : Type → Type v}
    [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type} {V : Verifier ambient protocol StmtIn StmtOut}
    {H : QueryImpl (ambient + challengeSpec plainRoles protocol) m}
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    {e : ℝ≥0∞} {k : ℕ}
    (fresh : FreshChallenges H draw)
    (h : Interactive.rbrSoundnessUsing plainRoles protocol
      inputLanguage
      (V.validAcceptanceWithHandler ⟨fun q => H (.inl q)⟩ outputLanguage)
        draw ε)
    (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.nonAdaptiveSoundnessWithHandler H inputLanguage outputLanguage (k • e) :=
  fun ProverOut stmt hlang p =>
  (nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing fresh h ProverOut stmt hlang p).trans
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

/-- Round-by-round soundness implies soundness for every initial state distribution. The error is
the supremum, over paths of the protocol spec, of the sum of the node errors along the path. -/
theorem Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type} {V : Verifier ambient protocol StmtIn
      StmtOut}
    {world : StatefulOracle unifSpec ambient} [Nonempty world.State]
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (h : V.rbrSoundnessUsing world.impl inputLanguage outputLanguage draw ε) :
    V.nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  apply (V.nonAdaptiveSoundness_iff_nonAdaptiveSoundnessWithRun _ inputLanguage
    outputLanguage _).mpr
  simp only [Verifier.nonAdaptiveSoundnessWithRun,
    StatefulOracle.experiment_reassocRight, StatefulOracle.experiment_prod_ofStateless]
  apply Verifier.nonAdaptiveSoundnessWithRun_of_rbrSoundnessUsing (init := world.init)
    (freshChallengesAt_addLift world.withImports.impl draw)
  have hacc (stmt : StmtIn) (tr : Transcript protocol) :
      (∃ st : world.withImports.State,
        (V.liftWorld (ambient := unifSpec + ambient)).validAcceptanceWithRun world.withImports.impl
          (fun x => x.run' st) outputLanguage stmt tr) ↔
      (∃ st : world.State, V.validAcceptanceWithRun world.impl
        (fun x => x.run' st) outputLanguage stmt tr) := by
    refine exists_congr fun st => ?_
    unfold Verifier.validAcceptanceWithRun
    change 0 < Pr{let v ← (simulateQ world.withImports.impl
      (liftComp (V.verify stmt tr).run _)).run' st}[_] ↔ _
    simp only [StatefulOracle.withImports, QueryImpl.passthrough_add,
      QueryImpl.simulateQ_add_liftComp_right]
  have ambientHandler : (⟨fun q => world.withImports.impl q⟩ :
      QueryImpl (unifSpec + ambient) (StateT world.State ProbComp)) = world.withImports.impl := rfl
  simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inl, QueryImpl.liftTarget_self,
    ambientHandler, hacc]
  simpa only [Verifier.rbrSoundnessUsing,
    Verifier.validAcceptance_iff_validAcceptanceWithRun (outputLanguage := outputLanguage)]
    using h

/-- Round-by-round soundness implies soundness with the sum of all node errors. -/
theorem Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_tsum {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type} {V : Verifier ambient protocol StmtIn
      StmtOut}
    {world : StatefulOracle unifSpec ambient} [Nonempty world.State]
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (h : V.rbrSoundnessUsing world.impl inputLanguage outputLanguage draw ε) :
    V.nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage
      (∑' c, ε c) := by
  have hs := nonAdaptiveSoundness_of_rbrSoundnessUsing (world := world) h
  rw [Verifier.nonAdaptiveSoundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans (iSup_sum_challengeNodesOn_le_tsum ε)

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, round-by-round soundness implies soundness with error `k • e`. -/
theorem Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type} {V : Verifier ambient protocol StmtIn
      StmtOut}
    {world : StatefulOracle unifSpec ambient} [Nonempty world.State]
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrSoundnessUsing world.impl inputLanguage outputLanguage draw ε) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage
      (k • e) := by
  have hs := nonAdaptiveSoundness_of_rbrSoundnessUsing (world := world) h
  rw [Verifier.nonAdaptiveSoundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end Plain

section OracleVerifier

variable {StmtIn : Type} {protocol : OracleProtocolSpec} {StmtOut : Type}
  {inputOracles : OracleBundle} {outputOracles : OracleBundle}
  {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
  {inputLanguage : Set (StmtIn × inputOracles.Data)}
  {outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}

/-- A run of the oracle verifier `V` in which every challenge is drawn fresh from `draw` gives an
event on its outcome probability at most the supremum, over paths of the protocol spec, of the
summed node errors, under two conditions. First, at each receiver node the challenge drawn by `draw`
makes the prefix family `G` go from false to true with probability at most the node error. Second,
the event holds at the outcome with the verifier's decision (`OracleVerifier.decisionOn`) only if
`G` escapes along the transcript. Oracle soundness and oracle knowledge soundness both reduce to
this bound. -/
theorem OracleVerifier.prEvent_run_le_of_escape {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (G : ∀ {t : OracleProtocolSpec}, (pathPrefix : Cursor.Spine protocol t) →
      PartialTranscriptAt oracleRoles pathPrefix → Prop)
    (localBound : ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (h : owner oracleRoles a = .receiver) (history : PartialTranscriptAt oracleRoles pathPrefix),
      Pr{let x ← sampleAt oracleRoles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (oracleRoles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc oracleRoles pathPrefix history x)] ≤
        ε (spineChallenge oracleRoles pathPrefix h))
    (stmt : StmtIn × inputOracles.Data)
    (event : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles) →
      Prop)
    (escape : ∀ tr out, event ⟨tr, out, V.decisionOn stmt tr⟩ →
      EscapeAlong oracleRoles protocol G tr)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    Pr{let obs ← (StatefulOracle.ofStateless draw).experiment (V.run stmt.1 stmt.2 prover)}[
      event obs] ≤
      ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c := by
  let spec := unifSpec + challengeSpec oracleRoles protocol
  let k : (tr : OracleTranscript protocol) → ProverOut tr →
      OracleComp spec
        (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) :=
    fun tr out => pure ⟨tr, out, V.decisionOn stmt tr⟩
  have hrun : V.run stmt.1 stmt.2 prover =
      TwoParty.Lens.run protocol (prover.simulate ⟨fun q => liftM (spec.query (.inl q))⟩)
        (sampler oracleRoles protocol fun c => liftM (spec.query (.inr c))) >>=
        fun r => k r.1 r.2.1 := by
    rw [OracleVerifier.run_eq]
    rfl
  rw [experiment_ofStateless, hrun]
  refine prEvent_run_le (QueryImpl.id' unifSpec + draw) event protocol G draw ε
    (fun c => liftM (spec.query (.inr c))) k ?_ localBound ?_ _
  · intro c event
    rw [simulateQ_spec_query]
    rfl
  · intro tr out hne
    classical
    simp only [k, simulateQ_pure, LawfulApplicative.map_pure, prEvent_pure_prop]
    exact ite_eq_right fun accepts => (hne (escape tr out accepts)).elim

/-- Round-by-round soundness of an oracle verifier implies its soundness when every challenge is
drawn fresh from `draw`. The error is the supremum, over paths of the protocol spec, of the sum of
the node errors along the path. Acceptance is the verifier's decision on the input data and the
run's oracle messages, with its output read through the verifier's output oracle map. -/
theorem OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw ε) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) := by
  obtain ⟨F, hF⟩ := (V.rbrSoundnessUsing_iff inputLanguage outputLanguage draw ε).mp h
  rw [OracleVerifier.nonAdaptiveSoundness_iff]
  intro ProverOut stmt hlang p
  let : MeasurableSpace
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete]
  exact V.prEvent_run_le_of_escape (fun pathPrefix history => F.toFun pathPrefix history stmt)
    (hF stmt hlang) stmt (fun obs => ∃ stmtOut, obs.2.2 = some stmtOut ∧ stmtOut ∈ outputLanguage)
    (fun _ _ accepts => StateFunction.escapeAlong oracleRoles F hlang accepts) p

/-- Round-by-round soundness of an oracle verifier implies its soundness with the sum of all node
errors. -/
theorem OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_tsum
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw ε) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage (∑' c, ε c) := by
  have hs := nonAdaptiveSoundness_of_rbrSoundnessUsing h
  rw [OracleVerifier.nonAdaptiveSoundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans (iSup_sum_challengeNodesOn_le_tsum ε)

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, round-by-round soundness of an oracle verifier implies its soundness with error
`k • e`. -/
theorem OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw ε) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles protocol path).card ≤ k) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage (k • e) := by
  have hs := nonAdaptiveSoundness_of_rbrSoundnessUsing h
  rw [OracleVerifier.nonAdaptiveSoundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end OracleVerifier

end Interactive
