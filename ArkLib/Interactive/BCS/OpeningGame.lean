/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Coupling
public import ArkLib.Interactive.BCS.Interleaving

/-!
# Projecting a compiled opening run into one extraction game

The reduction plays the unselected openings locally and asks the game to supply the selected
batch's challenges. All prover actions, including the final action, run in their original order.

## Main definitions

* `selectedClaims` projects a complete transcript to the opening checked by the game.
* `selectedDraw` installs the game's sampler at exactly that opening.

## Main statements

* `collect_selectBatch` identifies the game's completed claims with the projection of the run.
* `selectedDraw_eq_dist` compares uniform draws even when their enumerations differ.

## Implementation notes

The first statement is an equality of programs, before interpreting any queries. The second
compares distributions only after fixing the uniform samplers.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open FunctionalCommitment

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}

/-- The game receives no claims when the reduction selects no oracle node. -/
def emptyClaims (b : OracleScheme ambient) : OnlineAdversary.Claims b.scheme.fc.sequentialBatch :=
  ⟨0, Fin.elim0, Fin.elim0⟩

/-- A single opening against the unique publication of this game. -/
def singleClaim (b : OracleScheme ambient) (c : Claim b.iface)
    (tr : Transcript (b.scheme.fc.sequentialBatch.openProtocolSpec c.1)) :
    OnlineAdversary.Claims b.scheme.fc.sequentialBatch :=
  ⟨1, fun _ => 0, fun _ => ⟨c, tr⟩⟩

/-- Project the first selected opening and discard the other transcripts. -/
def selectedClaims (b : OracleScheme ambient) : {p : OracleProtocolSpec} →
    (s : Schemes ambient p) → NodeSelection s b → (r : Path p) → (c : Claims s r) →
    Transcript (openings s r c) → OnlineAdversary.Claims b.scheme.fc.sequentialBatch
  | .pure _, _, _, _, _, _ => emptyClaims b
  | .liftBind (.message _) next, s, m, ⟨x, r⟩, c, tr =>
    selectedClaims b (p := next x) (s x) (fun i => m ⟨x, i⟩) r c tr
  | .liftBind (.challenge _) next, s, m, ⟨_, r⟩, c, tr =>
    selectedClaims b (p := next ()) s m r c tr
  | .liftBind (.oracle X I) next, s, m, ⟨_, r⟩, c, tr =>
    let q := s.1.fc.sequentialBatch.openProtocolSpec c.1.1
    let tail := openings (p := next ()) s.2 r c.2
    let parts := Generic.Transcript.split q (fun _ => tail) tr
    match m (.inl ()) with
    | some h => cast (congrArg (fun z : OracleScheme ambient =>
        OnlineAdversary.Claims z.scheme.fc.sequentialBatch) h.down)
        (singleClaim ⟨X, I, s.1⟩ c.1 parts.1)
    | none => selectedClaims b (p := next ()) s.2 (fun i => m (.inr i)) r c.2 parts.2

/-- Use the game's challenge sampler on the first marked batch and compiled draws elsewhere. -/
def selectedDraw (b : OracleScheme ambient) (chal : b.scheme.fc.sequentialBatch.ChallengeSampler) :
    {p : OracleProtocolSpec} → (s : Schemes ambient p) → NodeSelection s b →
    (r : Path p) → (c : Claims s r) → Draw (openings s r c) → Draw (openings s r c)
  | .pure _, _, _, _, _, draw => draw
  | .liftBind (.message _) next, s, m, ⟨x, r⟩, c, draw =>
    selectedDraw b chal (p := next x) (s x) (fun i => m ⟨x, i⟩) r c draw
  | .liftBind (.challenge _) next, s, m, ⟨_, r⟩, c, draw =>
    selectedDraw b chal (p := next ()) s m r c draw
  | .liftBind (.oracle _ _) next, s, m, ⟨_, r⟩, c, draw =>
    let q := s.1.fc.sequentialBatch.openProtocolSpec c.1.1
    let tail := openings (p := next ()) s.2 r c.2
    match m (.inl ()) with
    | some h =>
      let game := cast (congrArg (fun z : OracleScheme ambient =>
        z.scheme.fc.sequentialBatch.ChallengeSampler) h.down.symm) chal
      ⟨combineDraw plainRoles q (fun _ => tail) (game c.1.1)
        (suffixDraw plainRoles q (fun _ => tail) draw)⟩
    | none =>
      ⟨combineDraw plainRoles q (fun _ => tail) (prefixDraw plainRoles q (fun _ => tail) draw)
        (fun path => selectedDraw b chal (p := next ()) s.2 (fun i => m (.inr i)) r c.2
          ⟨suffixDraw plainRoles q (fun _ => tail) draw path⟩)⟩

/-- Split a play with lifted private draws at the boundary between two opening protocols. -/
private theorem run_combined (q tail : ProtocolSpec)
    (P : OpeningStrategy ambient (q.append fun _ => tail))
    (first : (i : ChallengeNode plainRoles q) → ProbComp (challengeSpec plainRoles q i))
    (more : Path q → (i : ChallengeNode plainRoles tail) →
      ProbComp (challengeSpec plainRoles tail i)) :
    Interaction.TwoParty.Lens.run (q.append fun _ => tail) P
      (sampler plainRoles _ fun i => liftCompLeft
        (combineDraw plainRoles q (fun _ => tail) first more i)) =
    (do
      let ⟨tr, next, _⟩ ← Interaction.TwoParty.Lens.run q
        (Focal.splitPrefix (s₁ := q) (s₂ := fun _ => tail) (Out := fun _ => PUnit) P)
        (sampler plainRoles q fun i => liftCompLeft (first i))
      let ⟨rest, out, openingPhase⟩ ← Interaction.TwoParty.Lens.run tail next
        (sampler plainRoles tail fun i => liftCompLeft (more (Generic.Transcript.path
          (roles := plainRoles) (s := q) tr) i))
      pure ⟨Generic.Transcript.append q (fun _ => tail) tr rest, out, openingPhase⟩) := by
  let draws := combineDraw plainRoles q (fun _ => tail) first more
  have prefixEq : prefixDraw plainRoles q (fun _ => tail)
      (fun c => liftCompLeft (extraSpec := ambient) (draws c)) =
      fun c => liftCompLeft (first c) := by
    funext c
    rw [prefixDraw_comp plainRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftCompLeft x) q (fun _ => tail) draws c]
    simp only [draws, prefixDraw_combineDraw]
  have suffixEq : suffixDraw plainRoles q (fun _ => tail)
      (fun c => liftCompLeft (extraSpec := ambient) (draws c)) =
      fun path c => liftCompLeft (more path c) := by
    funext path c
    rw [suffixDraw_comp plainRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftCompLeft x) q (fun _ => tail) draws path c]
    simp only [draws, suffixDraw_combineDraw]
  rw [plainSampler_append_eq q (fun _ => tail), prefixEq, suffixEq, run_splitSampler]

/-- Execute the chain and keep its chosen publication indices with the openings. -/
def collectClaims (b : OracleScheme ambient) (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (plan : b.scheme.fc.sequentialBatch.OnlineOpenings) :
    OracleComp (unifSpec + ambient) (OnlineAdversary.Claims b.scheme.fc.sequentialBatch) := do
  let os ← JointBinding.collect b.scheme.fc.sequentialBatch chal plan.L plan.prover
  pure ⟨plan.L, plan.target, os⟩

/-- The prover still runs its final action when the chain has no claims. -/
theorem collectClaims_empty (b : OracleScheme ambient)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (act : OracleComp (unifSpec + ambient) PUnit) :
    collectClaims b chal ⟨0, Fin.elim0, act⟩ = (act >>= fun _ => pure (emptyClaims b)) := by
  simp only [collectClaims, JointBinding.collect, bind_map_left, chainProtocolSpec]
  erw [run_pure]
  simp only [sampler, samplerEnd, PureEnd.toStrategy, PureEnd.mapOutput,
    bind_assoc, LawfulMonad.pure_bind]
  rfl

/-- A submitted batch uses the game's draws, then plays the remaining openings locally. -/
private theorem collect_submit (b : OracleScheme ambient)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (c : Claim b.iface) (tail : ProtocolSpec)
    (draw : Draw ((b.scheme.fc.sequentialBatch.openProtocolSpec c.1).append fun _ => tail))
    (P : OpeningStrategy ambient
      ((b.scheme.fc.sequentialBatch.openProtocolSpec c.1).append fun _ => tail)) :
    let q := b.scheme.fc.sequentialBatch.openProtocolSpec c.1
    collectClaims b chal (submitBatch b c tail draw P) =
    (Interaction.TwoParty.Lens.run (q.append fun _ => tail) P
      (sampler plainRoles _ fun i => liftCompLeft (combineDraw plainRoles q (fun _ => tail)
        (chal c.1) (suffixDraw plainRoles q (fun _ => tail) draw) i)) >>= fun z =>
      pure (singleClaim b c (Generic.Transcript.split q (fun _ => tail) z.1).1)) := by
  let fc := b.scheme.fc.sequentialBatch
  let q := fc.openProtocolSpec c.1
  let first := Focal.splitPrefix (s₁ := q) (s₂ := fun _ => tail) (Out := fun _ => PUnit) P
  let more := suffixDraw plainRoles q (fun _ => tail) draw
  dsimp only
  rw [run_combined]
  simp only [collectClaims, JointBinding.collect, bind_map_left, submitBatch]
  refine (run_sampler_sender (roles := plainRoles)
    (a := .message ((qs : b.iface.batch.Query) × b.iface.batch.spec qs))
    (next := fun qr => (fc.openProtocolSpec qr.1).append fun _ => fc.chainProtocolSpec 0)
    rfl _ _ _).trans ?_
  change (Interaction.TwoParty.Lens.run _
    (Generic.ProverStrategy.append (s₁ := q) (s₂ := fun _ => ProtocolSpec.done)
      (Out := fun _ => PUnit) first (fun tr rest => pure (runRemainder (q := tail)
        ⟨more (Generic.Transcript.path (roles := plainRoles) (s := q) tr)⟩ rest)))
    (sampler plainRoles _ (combineDraw plainRoles _ _ (JointBinding.openingDraw fc chal c.1)
      (fun _ => JointBinding.chainDraw fc chal 0))) >>= _) = _
  erw [← appendSampler_eq, run_appendSampler]
  simp only [LawfulMonad.pure_bind, bind_assoc]
  erw [bind_assoc]
  refine bind_congr fun head => ?_
  erw [run_pure]
  simp only [runRemainder, sampler, samplerEnd, PureEnd.toStrategy, PureEnd.mapOutput,
    bind_assoc, LawfulMonad.pure_bind, JointBinding.openings, Generic.Transcript.split_append]
  erw [bind_assoc]
  refine bind_congr fun rest => ?_
  erw [LawfulMonad.pure_bind, Generic.Transcript.split_append]
  unfold singleClaim
  congr 2
  funext i
  cases i using Fin.cases
  · rfl
  · exact Fin.elim0 ‹Fin 0›

/-- Playing the chain returned by `selectBatch` produces exactly the selected claims of
the complete interaction, including all world queries and private draws. -/
theorem collect_selectBatch (b : OracleScheme ambient)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (s : Schemes ambient p) (m : NodeSelection s b) (r : Path p) (c : Claims s r)
    (draw : Draw (openings s r c)) (P : OpeningStrategy ambient (openings s r c)) :
    (selectBatch b s m r c draw P >>= fun plan =>
      JointBinding.collect b.scheme.fc.sequentialBatch chal plan.L plan.prover >>= fun os =>
      pure (⟨plan.L, plan.target, os⟩ : OnlineAdversary.Claims b.scheme.fc.sequentialBatch)) =
    (Interaction.TwoParty.Lens.run (openings s r c) P
      (sampler plainRoles _ fun i => liftCompLeft (selectedDraw b chal s m r c draw i)) >>=
      fun z => pure (selectedClaims b s m r c z.1)) := by
  change (selectBatch b s m r c draw P >>= collectClaims b chal) = _
  induction p with
  | pure =>
    erw [selectBatch, LawfulMonad.pure_bind, collectClaims_empty]
    erw [run_pure]
    conv_rhs => erw [bind_assoc]
    refine bind_congr fun a => ?_
    change pure (emptyClaims b) = (do
      let _ ← (pure PUnit.unit : OracleComp (unifSpec + ambient) PUnit)
      let _ ← (pure PUnit.unit : OracleComp (unifSpec + ambient) PUnit)
      pure (emptyClaims b))
    rfl
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, r⟩ := r
      exact ih x (s x) (fun i => m ⟨x, i⟩) r c draw P
    | challenge X =>
      obtain ⟨⟨⟩, r⟩ := r
      exact ih () s m r c draw P
    | oracle X I =>
      obtain ⟨⟨⟩, r⟩ := r
      rw [selectBatch]
      split
      · rename_i h hm
        have he : (⟨X, I, s.1⟩ : OracleScheme ambient) = b := h.down
        subst b
        simp only [selectedDraw, selectedClaims, hm, LawfulMonad.pure_bind]
        exact collect_submit ⟨X, I, s.1⟩ chal c.1 (openings (p := next ()) s.2 r c.2) draw P
      · rename_i hm
        simp only [selectedDraw, selectedClaims, hm, bind_assoc]
        conv_rhs => erw [run_combined, bind_assoc]
        refine bind_congr fun head => ?_
        conv_rhs => erw [bind_assoc]
        rw [ih () s.2 (fun i => m (.inr i)) r c.2]
        refine bind_congr fun rest => ?_
        erw [LawfulMonad.pure_bind, Generic.Transcript.split_append]

/-- Replacing the selected batch's challenges by the game's draws preserves uniformity. -/
private theorem selectedDraw_uniform (b : OracleScheme ambient)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (s : Schemes ambient p) (m : NodeSelection s b) (r : Path p) (c : Claims s r)
    (draw : Draw (openings s r c)) (hu : IsUniformDraw draw) (hc : ∀ qs, IsUniformDraw (chal qs)) :
    IsUniformDraw (selectedDraw b chal s m r c draw) := by
  induction p with
  | pure => exact hu
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, r⟩ := r
      exact ih x (s x) (fun i => m ⟨x, i⟩) r c draw hu
    | challenge X =>
      obtain ⟨⟨⟩, r⟩ := r
      exact ih () s m r c draw hu
    | oracle X I =>
      obtain ⟨⟨⟩, r⟩ := r
      let q := s.1.fc.sequentialBatch.openProtocolSpec c.1.1
      let tail := openings (p := next ()) s.2 r c.2
      have splitDraw := uniform_split q tail draw hu
      rw [selectedDraw]
      split
      · rename_i h _
        have he : (⟨X, I, s.1⟩ : OracleScheme ambient) = b := h.down
        subst b
        exact uniform_append q tail (chal c.1.1)
          (fun path => ⟨suffixDraw plainRoles q (fun _ => tail) draw path⟩)
          (hc _) splitDraw.2
      · exact uniform_append q tail ⟨prefixDraw plainRoles q (fun _ => tail) draw⟩ _
          splitDraw.1 fun path =>
            ih () s.2 (fun i => m (.inr i)) r c.2 _ (splitDraw.2 path)

/-- The selected sampler and the compiled sampler have the same law at every challenge. -/
theorem selectedDraw_eq_dist (b : OracleScheme ambient)
    (chal : b.scheme.fc.sequentialBatch.ChallengeSampler)
    (s : Schemes ambient p) (m : NodeSelection s b) (r : Path p) (c : Claims s r)
    (draw : Draw (openings s r c)) (hu : IsUniformDraw draw) (hc : ∀ qs, IsUniformDraw (chal qs))
    (i : ChallengeNode plainRoles (openings s r c)) :
    selectedDraw b chal s m r c draw i =ᵈ draw i := by
  obtain ⟨x, hx⟩ := selectedDraw_uniform b chal s m r c draw hu hc i
  obtain ⟨y, hy⟩ := hu i
  rw [hx, hy]
  exact SampleableType.uniformSample_eq_dist x y

/-- Pointwise equality in distribution of the draws preserves every continuation of the
private simulation, even one that reads the full history of publication logs. -/
private theorem simulatePlay_draws {A : Type} (w : StatefulOracle unifSpec ambient)
    (q : ProtocolSpec) (P : OpeningStrategy ambient q) (draw draw' : Draw q)
    (h : ∀ i, draw i =ᵈ draw' i) (mem : Memory w)
    (f : Transcript q → PUnit → (ℕ → QueryLog ambient) → Memory w → ProbComp A) :
    simulatePlay w q draw mem P f =ᵈ simulatePlay w q draw' mem P f := by
  induction q generalizing mem with
  | pure => exact .refl _
  | liftBind a next ih =>
    cases a with
    | message X =>
      rw [simulatePlay, simulatePlay]
      refine EvalDistEq.bind_right _ fun ⟨⟨x, tail⟩, st⟩ => ?_
      exact ih x tail
        ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
        ⟨fun c => draw' ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
        (fun c => h ⟨.inr ⟨x, c.val⟩, c.property⟩) st _
    | challenge X =>
      rw [simulatePlay, simulatePlay]
      refine EvalDistEq.bind_right _ fun ⟨more, st⟩ => ?_
      refine EvalDistEq.bind (h ⟨.inl ⟨⟩, rfl⟩) fun x => ?_
      exact ih () (more x)
        ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        ⟨fun c => draw' ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        (fun c => h ⟨.inr ⟨(), c.val⟩, c.property⟩) st _

/-- The complete interaction has the same transcript, output and final memory law when the
challenge samplers agree in distribution at each node. -/
theorem logged_run_eq_dist (w : StatefulOracle unifSpec ambient) (q : ProtocolSpec)
    (P : OpeningStrategy ambient q) (draw draw' : Draw q) (h : ∀ i, draw i =ᵈ draw' i)
    (mem : Memory w) :
    (simulateQ (logging w) (Interaction.TwoParty.Lens.run q P
      (sampler plainRoles q fun i => liftCompLeft (draw i)))).run mem =ᵈ
    (simulateQ (logging w) (Interaction.TwoParty.Lens.run q P
      (sampler plainRoles q fun i => liftCompLeft (draw' i)))).run mem := by
  let f := fun (tr : Transcript q) (out : PUnit) (last : Memory w) =>
    (pure ((⟨tr, out, ()⟩ : (_ : Transcript q) × PUnit × Unit), last) : ProbComp _)
  have eq := simulatePlay_draws w q P draw draw' h mem (fun tr out _ => f tr out)
  rw [simulatePlay_ignore_cuts w q draw mem P f, simulatePlay_ignore_cuts w q draw' mem P f] at eq
  dsimp only [f] at eq
  erw [_root_.bind_pure, _root_.bind_pure] at eq
  exact eq

end Interactive.BCS
