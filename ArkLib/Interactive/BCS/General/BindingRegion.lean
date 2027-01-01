/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.CommitTranscript

/-!
# Knowledge trees through a commit phase

Inside the commit phase of one committed oracle message, the compiled verifier's knowledge tree
keeps the witness of the source protocol and adds one proposition: that binding already failed in
the commit phase. A round-by-round binding state function gives this proposition at each node. The
tree therefore changes the state only at the challenges of the commit phase, where the binding
error bounds the change.

## Main definitions

* `BindingCert q brokenAt ε`: a state function for the event `brokenAt` on full transcripts of `q`,
  bounded by `ε` at a uniform draw.
* `BindingState q brokenAt ε B`: some binding certificate has the root state `B`.
* `BindingState.nextState`, `BindingState.child`: the binding state after one move.
* `bindingRegionTree q k`: the knowledge tree of `q.append k` that adds the binding state to the
  predicate of a fixed witness in `q`, and continues with a given tree of `k` at the end of `q`.

## Main statements

* `BindingState.of_rbrSoundnessUsing`: round-by-round soundness of `q` for the empty language and
  the event `brokenAt` gives a binding state that is false at the root.
* `BindingState.not_brokenAt`: at the end of the protocol, a false binding state rules out the
  event.

## Implementation notes

* The proposition `B` at each node is given by a binding certificate chosen with
  `Classical.choose`. It only appears in propositions, so the trees stay computable.
* The error of `bindingRegionTree` is `combineDraw q k ε εk`: the binding error at the challenges of
  `q`, and the error of the continuation after it.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25], Definition 4.4.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace BCS.General

/-! ### Binding states -/

/-- A state function for the event `brokenAt` on full transcripts of `q`, whose challenge bound at
a uniform draw is `ε`. Its input language is free, so that it restricts to every subprotocol. -/
structure BindingCert (q : OracleProtocolSpec) (brokenAt : OracleTranscript q → Prop)
    (ε : ChallengeNode oracleRoles q → ℝ≥0∞) where
  /-- The input language of the state function. -/
  language : Set Unit
  /-- The state function. -/
  state : StateFunction oracleRoles q Unit language (fun _ tr => brokenAt tr)
  /-- A uniform draw at which the state function is bounded. -/
  draw : ChallengeDraw q
  /-- The draw is uniform. -/
  draw_isUniform : draw.IsUniform
  /-- The challenge bound of the state function. -/
  bounded : state.BoundedAt draw ε ()

/-- Some binding certificate for `brokenAt` has the root state `B`. -/
def BindingState (q : OracleProtocolSpec) (brokenAt : OracleTranscript q → Prop)
    (ε : ChallengeNode oracleRoles q → ℝ≥0∞) (B : Prop) : Prop :=
  ∃ c : BindingCert q brokenAt ε, (c.state.toFun (.root q) ⟨⟩ () ↔ B)

namespace BindingState

variable {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec}
  {brokenAt : OracleTranscript (.liftBind a next) → Prop}
  {ε : ChallengeNode oracleRoles (.liftBind a next) → ℝ≥0∞} {B : Prop}

/-- The binding state after the first move `x`, for the certificate chosen by `h`. -/
def nextState (h : BindingState (.liftBind a next) brokenAt ε B) (x : Move oracleRoles a) : Prop :=
  (Classical.choose h).state.toFun (.down (oracleRoles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩ ()

/-- The binding state after the first move is a binding state of the rest of the protocol. -/
theorem child (h : BindingState (.liftBind a next) brokenAt ε B) (x : Move oracleRoles a) :
    BindingState (next (oracleRoles.toFunB a x)) (fun tr => brokenAt ⟨x, tr⟩)
      (errChild oracleRoles ε x) (nextState h x) :=
  ⟨⟨_, (Classical.choose h).state.child x, (Classical.choose h).draw.child _,
    (Classical.choose h).draw_isUniform.child _, (Classical.choose h).bounded.child x⟩, Iff.rfl⟩

/-- A prover move does not make a false binding state true. -/
theorem next_imp (h : BindingState (.liftBind a next) brokenAt ε B)
    (hsender : owner oracleRoles a = .sender) (x : Move oracleRoles a) : nextState h x → B := by
  intro hx
  by_contra hB
  exact (Classical.choose h).state.proverMove (.root _) ⟨⟩ () hsender
    (fun hroot => hB ((Classical.choose_spec h).1 hroot)) x hx

/-- A challenge makes a false binding state true with probability at most the binding error, under
every draw of uniform challenges. -/
theorem prEvent_nextState_le {next' : OraclePoly.B a → OracleProtocolSpec}
    (h : BindingState (.liftBind a next) brokenAt ε B) (hrec : owner oracleRoles a = .receiver)
    {draw : ChallengeDraw (.liftBind a next')} (hdraw : draw.IsUniform) :
    Pr{let ch ← rootDraw oracleRoles a next' draw hrec}[¬ B ∧ nextState h ch] ≤
      ε ⟨.inl ⟨⟩, hrec⟩ := by
  set c := Classical.choose h
  have hc : c.state.toFun (.root _) ⟨⟩ () ↔ B := Classical.choose_spec h
  rw [prEvent_eq_of_evalDistEq
    (ChallengeDraw.rootDraw_evalDistEq hdraw c.draw_isUniform hrec)]
  have he : sampleAt oracleRoles c.draw (.root _) hrec = rootDraw oracleRoles a next c.draw hrec :=
    LawfulFunctor.id_map _
  rw [← he]
  refine le_trans (prEvent_mono _ _
    (fun ch => ¬ c.state.toFun (.root _) ⟨⟩ () ∧ nextState h ch)
    fun ch hch => ⟨fun hroot => hch.1 (hc.1 hroot), hch.2⟩) ?_
  exact c.bounded _ _ (.root _) hrec ⟨⟩

end BindingState

/-- At the end of a protocol, a false binding state rules out the event. -/
theorem BindingState.not_brokenAt {brokenAt : OracleTranscript (.pure ()) → Prop}
    {ε : ChallengeNode oracleRoles (.pure ()) → ℝ≥0∞} {B : Prop}
    (h : BindingState (.pure ()) brokenAt ε B) : ¬ B → ¬ brokenAt ⟨⟩ := by
  obtain ⟨c, hc⟩ := h
  exact fun hB => c.state.fullTranscript (.root _) ⟨⟩ () fun hroot => hB (hc.1 hroot)

/-- Round-by-round soundness of `q` for the empty language and the event `brokenAt`, at a uniform
draw, gives a binding state that is false at the root. -/
theorem BindingState.of_rbrSoundnessUsing {q : OracleProtocolSpec}
    {brokenAt : OracleTranscript q → Prop} {ε : ChallengeNode oracleRoles q → ℝ≥0∞}
    {draw : ChallengeDraw q} (hdraw : draw.IsUniform)
    (h : rbrSoundnessUsing oracleRoles q (∅ : Set Unit) (fun _ tr => brokenAt tr) draw ε) :
    BindingState q brokenAt ε False := by
  obtain ⟨F, hF⟩ := h
  exact ⟨⟨∅, F, draw, hdraw, hF () (Set.notMem_empty _)⟩,
    ⟨fun hroot => F.emptyTranscript () hroot, False.elim⟩⟩

/-! ### The tree through a commit phase -/

variable {Wit : Type} {G : Wit → Prop} {WO : Type}

/-- **The knowledge tree through a commit phase.** The witness type `Wit` stays fixed through `q`,
and the predicate at each node is `B ∨ G w`, where `B` is the binding state at the node. At the end
of `q` the tree continues with `cont`, which receives the transcript `trq` of `q`, the binding
state `B` at its end and the fact that a false `B` rules out `brokenAt trq`.

The error is the binding error `ε` at the challenges of `q`, and the error `εk` of the continuation
after them. -/
def bindingRegionTree : (q : OracleProtocolSpec) → (k : Path q → OracleProtocolSpec) →
    (brokenAt : OracleTranscript q → Prop) → (ε : ChallengeNode oracleRoles q → ℝ≥0∞) →
    (εk : (r : Path q) → ChallengeNode oracleRoles (k r) → ℝ≥0∞) →
    (valid : OracleTranscript (q.append k) → WO → Prop) →
    (cont : (trq : OracleTranscript q) → (B : Prop) → (¬ B → ¬ brokenAt trq) →
      (draw : ChallengeDraw (k (toView q trq).path)) → draw.IsUniform →
      RBRKnowledgeTree oracleRoles (k (toView q trq).path) Wit (fun w => B ∨ G w) (fun _ => WO)
        (fun tr w => valid (appendView q k trq tr) w) draw (εk (toView q trq).path)) →
    (B : Prop) → BindingState q brokenAt ε B →
    (draw : ChallengeDraw (q.append k)) → draw.IsUniform →
    RBRKnowledgeTree oracleRoles (q.append k) Wit (fun w => B ∨ G w) (fun _ => WO) valid draw
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles q k ε εk)
  | .pure _, _, _, _, _, _, cont, B, hB, draw, hdraw =>
    cont ⟨⟩ B (BindingState.not_brokenAt hB) draw hdraw
  | .liftBind (.message _) next, k, brokenAt, ε, εk, valid, cont, _, hB, _, hdraw =>
    .proverMove rfl (fun _ => Wit) (fun x w => BindingState.nextState hB x ∨ G w)
      (fun _ w => w)
      (fun x _ hw => hw.imp_left (BindingState.next_imp hB rfl x))
      fun x => bindingRegionTree (next x) (fun r => k ⟨x, r⟩) (fun tr => brokenAt ⟨x, tr⟩)
        (errChild oracleRoles ε x) (fun r => εk ⟨x, r⟩) (fun tr w => valid ⟨x, tr⟩ w)
        (fun trq => cont ⟨x, trq⟩) (BindingState.nextState hB x) (BindingState.child hB x) _
        (hdraw.child _)
  | .liftBind (.challenge _) next, k, brokenAt, ε, εk, valid, cont, _, hB, _, hdraw =>
    .challenge rfl (fun _ => Wit) (fun x w => BindingState.nextState hB x ∨ G w)
      (fun _ w => w)
      (le_trans (prEvent_mono _ _ _ fun _ ⟨_, hnot, hw⟩ =>
          ⟨fun hb => hnot (.inl hb), hw.resolve_right fun hg => hnot (.inr hg)⟩)
        (BindingState.prEvent_nextState_le hB rfl hdraw))
      fun x => bindingRegionTree (next ()) (fun r => k ⟨(), r⟩) (fun tr => brokenAt ⟨x, tr⟩)
        (errChild oracleRoles ε x) (fun r => εk ⟨(), r⟩) (fun tr w => valid ⟨x, tr⟩ w)
        (fun trq => cont ⟨x, trq⟩) (BindingState.nextState hB x) (BindingState.child hB x) _
        (hdraw.child _)
  | .liftBind (.oracle _ _) next, k, brokenAt, ε, εk, valid, cont, _, hB, _, hdraw =>
    .proverMove rfl (fun _ => Wit) (fun x w => BindingState.nextState hB x ∨ G w)
      (fun _ w => w)
      (fun x _ hw => hw.imp_left (BindingState.next_imp hB rfl x))
      fun x => bindingRegionTree (next ()) (fun r => k ⟨(), r⟩) (fun tr => brokenAt ⟨x, tr⟩)
        (errChild oracleRoles ε x) (fun r => εk ⟨(), r⟩) (fun tr w => valid ⟨x, tr⟩ w)
        (fun trq => cont ⟨x, trq⟩) (BindingState.nextState hB x) (BindingState.child hB x) _
        (hdraw.child _)

end BCS.General

end Interactive
