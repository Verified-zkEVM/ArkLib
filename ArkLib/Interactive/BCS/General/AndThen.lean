/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Oracle.Verifier

/-!
# Running one honest oracle prover after another

`OracleProverStrategy.andThen` is the prover of an appended oracle protocol that runs one prover and
then a second prover, which may depend on the full transcript and the output of the first. A
compiled prover of the general BCS compiler uses it twice: it continues after the commit phase of an
interactive commitment, and it opens the committed messages one after the other.

What a verifier sees of a run is its view and the oracle messages on the path of the view
(`ViewWithMessages`). `run_andThen` describes a run of the combined prover in these terms, for any
continuation that only depends on what the verifier sees.

## Main definitions

* `OracleProverStrategy.andThen`: run the first prover, and then the second.
* `ViewWithMessages q`: a view of `q` with the oracle messages on its path.
* `ViewWithMessages.split`: split a view of an appended protocol with its oracle messages.
* `viewWithMessages q tr`: what the verifier sees of the full transcript `tr`.

## Main statements

* `run_andThen`: a run of `andThen` is a run of the first prover followed by a run of the second.

## Implementation notes

`Generic.ProverStrategy.append` indexes the second protocol by the path of the full transcript. A
verifier reads the path of the view. The two paths agree only by a proof, so a prover whose second
protocol is indexed by the view would need casts. `OracleProverStrategy.andThen` is indexed by the
view and needs none, and neither does `run_andThen`.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- The prover of `q.append k` that runs `prover` on `q` and then the prover that `next` selects
from the full transcript and the output of `prover`. -/
def OracleProverStrategy.andThen {ι : Type} {spec : OracleSpec ι} {D : Type} :
    (q : OracleProtocolSpec) → (k : Path q → OracleProtocolSpec) →
    {Mid : OracleTranscript q → Type} → OracleProverStrategy spec q Mid →
    ((tr : OracleTranscript q) → Mid tr →
      OracleProverStrategy spec (k (toView q tr).path) (fun _ => D)) →
    OracleProverStrategy spec (q.append k) (fun _ => D)
  | .pure _, _, Mid, prover, next =>
    Strategy.joinSlot (next ⟨⟩ <$> (show OracleComp spec (Mid ⟨⟩) from prover))
  | .liftBind (.message _) rest, k, _, prover, next => do
    let ⟨x, tail⟩ ← (show OracleComp spec _ from prover)
    pure ⟨x, andThen (rest x) (fun r => k ⟨x, r⟩) tail fun tr => next ⟨x, tr⟩⟩
  | .liftBind (.challenge _) rest, k, _, prover, next => do
    let respond ← (show OracleComp spec _ from prover)
    pure fun c => andThen (rest ()) (fun r => k ⟨(), r⟩) (respond c) fun tr => next ⟨c, tr⟩
  | .liftBind (.oracle _ _) rest, k, _, prover, next => do
    let ⟨x, tail⟩ ← (show OracleComp spec _ from prover)
    pure ⟨x, andThen (rest ()) (fun r => k ⟨(), r⟩) tail fun tr => next ⟨x, tr⟩⟩

/-- What a verifier of `q` sees of a run: its view and the oracle messages on the path of the view.
It may read the view, and it may query the oracle messages. -/
structure ViewWithMessages (q : OracleProtocolSpec) where
  /-- The view, in which an oracle message is only a marker. -/
  view : ViewTranscript q
  /-- The oracle messages on the path of the view. -/
  messages : (oracleMessageBundle q view.path).Data

/-- What the verifier sees of the full transcript `tr`. -/
def viewWithMessages (q : OracleProtocolSpec) (tr : OracleTranscript q) :
    ViewWithMessages q :=
  ⟨toView q tr, viewMessages q tr⟩

/-- Split a view of `q.append k` and its oracle messages into those of `q` and those of the
second protocol. -/
def ViewWithMessages.split (q : OracleProtocolSpec) (k : Path q → OracleProtocolSpec)
    (seen : ViewWithMessages (q.append k)) :
    (first : ViewWithMessages q) × ViewWithMessages (k first.view.path) :=
  let messages := (splitOracleMessages q k seen.view).f seen.messages
  ⟨⟨(Generic.Transcript.split q k seen.view).1, messages.1⟩,
    ⟨(Generic.Transcript.split q k seen.view).2, messages.2⟩⟩

/-- A run of `andThen` against a sampler runs the first prover with the draws for the first
protocol, and then the second prover with the draws for the protocol at the path of the first view.
This holds for every continuation `g` that reads the views, the oracle messages and the output of
the prover. -/
theorem run_andThen {ι : Type} {spec : OracleSpec ι} {D β : Type} (q : OracleProtocolSpec)
    (k : Path q → OracleProtocolSpec) {Mid : OracleTranscript q → Type}
    (prover : OracleProverStrategy spec q Mid)
    (next : (tr : OracleTranscript q) → Mid tr →
      OracleProverStrategy spec (k (toView q tr).path) (fun _ => D))
    (draw : (c : ChallengeNode oracleRoles (q.append k)) →
      OracleComp spec (challengeSpec oracleRoles (q.append k) c))
    (g : (first : ViewWithMessages q) × ViewWithMessages (k first.view.path) → D →
      OracleComp spec β) :
    (Interaction.TwoParty.Lens.run (q.append k) (OracleProverStrategy.andThen q k prover next)
      (sampler oracleRoles _ draw) >>= fun z =>
        g (ViewWithMessages.split q k (viewWithMessages _ z.1)) z.2.1) =
    (Interaction.TwoParty.Lens.run q prover
      (sampler oracleRoles _ (prefixDraw oracleRoles q k draw)) >>= fun z =>
        Interaction.TwoParty.Lens.run (k (toView q z.1).path) (next z.1 z.2.1)
          (sampler oracleRoles _ (suffixDraw oracleRoles q k draw (toView q z.1).path)) >>=
            fun w => g ⟨viewWithMessages q z.1, viewWithMessages _ w.1⟩ w.2.1) := by
  induction q using FreeM.rec with
  | pure u =>
    cases u
    erw [OracleProverStrategy.andThen, run_joinSlot, bind_map_left, bind_assoc,
      run_done (l := oracleRoles) (OutP := Mid) (OutC := fun _ => Unit) prover (pure ()),
      bind_assoc]
    refine bind_congr fun mid => ?_
    simp only [LawfulMonad.pure_bind]
    rfl
  | liftBind a rest ih =>
    cases a with
    | message X =>
      erw [run_sampler_sender (roles := oracleRoles) (a := .message X)
        (next := fun x => (rest x).append fun r => k ⟨x, r⟩) rfl,
        run_sampler_sender (roles := oracleRoles) (a := .message X) (next := rest) rfl,
        cast_eq, cast_eq, OracleProverStrategy.andThen, bind_assoc]
      refine bind_congr fun ⟨x, tail⟩ => ?_
      erw [LawfulMonad.pure_bind]
      exact ih x (fun r => k ⟨x, r⟩) tail (fun tr => next ⟨x, tr⟩)
        (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (fun seen => g ⟨⟨⟨x, seen.1.view⟩, seen.1.messages⟩, seen.2⟩)
    | challenge C =>
      erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge C)
        (next := fun _ => (rest ()).append fun r => k ⟨(), r⟩) rfl,
        run_sampler_receiver (roles := oracleRoles) (a := .challenge C) (next := rest) rfl,
        cast_eq, cast_eq, OracleProverStrategy.andThen, bind_assoc]
      refine bind_congr fun respond => ?_
      erw [LawfulMonad.pure_bind]
      refine bind_congr fun c => ?_
      exact ih () (fun r => k ⟨(), r⟩) (respond c) (fun tr => next ⟨c, tr⟩)
        (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (fun seen => g ⟨⟨⟨c, seen.1.view⟩, seen.1.messages⟩, seen.2⟩)
    | oracle X I =>
      erw [run_sampler_sender (roles := oracleRoles) (a := .oracle X I)
        (next := fun _ => (rest ()).append fun r => k ⟨(), r⟩) rfl,
        run_sampler_sender (roles := oracleRoles) (a := .oracle X I) (next := rest) rfl,
        cast_eq, cast_eq, OracleProverStrategy.andThen, bind_assoc]
      refine bind_congr fun ⟨x, tail⟩ => ?_
      erw [LawfulMonad.pure_bind]
      exact ih () (fun r => k ⟨(), r⟩) tail (fun tr => next ⟨x, tr⟩)
        (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (fun seen => g ⟨⟨⟨(), seen.1.view⟩, (x, seen.1.messages)⟩, seen.2⟩)

end Interactive
