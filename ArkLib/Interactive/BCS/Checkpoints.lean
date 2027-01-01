/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Coupling
public import ArkLib.Interactive.BCS.OpeningGame

/-!
# Publication checkpoints for the extraction game

## Main statements

* `runPublished` relates the game's publication log to the cuts of the compiled prover.

## Implementation notes

A world query extends the prover log. A publication copies that log into a checkpoint.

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
  {A D Z : Type} (b : OracleScheme ambient) (w : StatefulOracle unifSpec ambient)

/-- Checkpoints at marked oracle nodes, in the order in which the prover published the
commitments. -/
def selectedPoints : {p : OracleProtocolSpec} → (s : Schemes ambient p) → NodeSelection s b →
    (v : ViewTranscript p) → Commitments s v.path → (ℕ → QueryLog ambient) →
    List b.scheme.fc.sequentialBatch.OnlineCheckpoint
  | .pure _, _, _, _, _, _ => []
  | .liftBind (.message _) next, s, m, ⟨x, v⟩, cm, cuts =>
    selectedPoints (p := next x) (s x) (fun i => m ⟨x, i⟩) v cm (fun n => cuts (n+1))
  | .liftBind (.challenge _) next, s, m, ⟨_, v⟩, cm, cuts =>
    selectedPoints (p := next ()) s m v cm cuts
  | .liftBind (.oracle _ _) next, s, m, ⟨_, v⟩, cm, cuts =>
    let tail := selectedPoints (p := next ()) s.2 (fun i => m (.inr i)) v cm.2
      (fun n => cuts (n+1))
    match m (.inl ()) with
    | none => tail
    | some h =>
      ⟨cast (congrArg (fun z : OracleScheme ambient => z.scheme.fc.Cm) h.down) cm.1, cuts 0⟩ :: tail

/-- Interpret an adversary program from the current memory and project its publications. -/
def markedRun (act : OracleComp (unifSpec + ambient + (b.scheme.fc.sequentialBatch.Cm →ₒ Unit)) D)
    (mem : Memory w)
    (f : D → Memory w → List b.scheme.fc.sequentialBatch.OnlineCheckpoint → ProbComp Z) :
    ProbComp Z := do
  let ((x, log), st) ← (simulateQ (ambientImpl w.impl)
    (simulateQ (OnlineAdversary.publishImpl b.scheme.fc.sequentialBatch) act.withQueryLog)).run
      mem.1
  f x (st, mem.2 ++ log.fst.snd)
    (OnlineAdversary.checkpoints b.scheme.fc.sequentialBatch mem.2.reverse log)

/-- An action without publications updates just the simulated world and its query log. -/
theorem markedRun_lift (a : OracleComp (unifSpec + ambient) A)
    (k : A → OracleComp (unifSpec + ambient + (b.scheme.fc.sequentialBatch.Cm →ₒ Unit)) D)
    (mem : Memory w)
    (f : D → Memory w → List b.scheme.fc.sequentialBatch.OnlineCheckpoint → ProbComp Z) :
    markedRun b w (liftCompLeft a >>= k) mem f = (do
      let (x, st) ← (simulateQ (logging w) a).run mem
      markedRun b w (k x) st f) := by
  induction a using OracleComp.inductionOn generalizing mem with
  | pure a => simp [liftCompLeft]
  | query_bind q k' ih =>
    rw [liftCompLeft, liftComp_bind, liftComp_query, bind_assoc, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [bind_map_left]
    change markedRun b w (liftM
      ((unifSpec + ambient + (b.scheme.fc.sequentialBatch.Cm →ₒ Unit)).query (.inl q)) >>=
        fun x => liftCompLeft (k' x) >>= k) mem f = _
    unfold markedRun
    rw [withQueryLog_bind, withQueryLog_query]
    rw [bind_assoc]
    simp only [LawfulMonad.pure_bind]
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, bind_assoc]
    have hf : OnlineAdversary.publishImpl b.scheme.fc.sequentialBatch (.inl q) =
        liftM ((unifSpec + ambient).query q) := rfl
    rw [hf, simulateQ_spec_query]
    simp only [simulateQ_map, StateT.run_map, bind_map_left]
    rcases q with q | q
    · have coin : (ambientImpl w.impl (.inl q)).run mem.1 =
          (do let x ← liftM (unifSpec.query q); pure (x, mem.1)) := rfl
      have logged : (logging w (.inl q)).run mem =
          (do let x ← liftM (unifSpec.query q); pure (x, mem)) := rfl
      rw [coin, logged]
      simp only [bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun a => ih a mem
    · have logged : (logging w (.inr q)).run mem =
          (do let x ← (w.impl q).run mem.1; pure (x.1, x.2, mem.2 ++ [⟨q, x.1⟩])) := rfl
      rw [logged, bind_assoc]
      refine bind_congr fun a => ?_
      rw [LawfulMonad.pure_bind]
      refine Eq.trans ?_ (ih a.1 (a.2, mem.2 ++ [⟨q, a.1⟩]))
      simp only [markedRun, List.reverse_append, List.reverse_singleton, List.append_assoc]
      rfl

/-- Publishing freezes the current log and leaves the rest of the play unchanged. -/
private theorem markedRun_publish (cm : b.scheme.fc.sequentialBatch.Cm)
    (a : OracleComp (unifSpec + ambient + (b.scheme.fc.sequentialBatch.Cm →ₒ Unit)) D)
    (mem : Memory w)
    (f : D → Memory w → List b.scheme.fc.sequentialBatch.OnlineCheckpoint → ProbComp Z) :
    markedRun b w (QueryImpl.id' _ (.inr cm) >>= fun _ => a) mem f =
      markedRun b w a mem (fun d st pts => f d st (⟨cm, mem.2⟩ :: pts)) := by
  unfold markedRun
  rw [withQueryLog_bind]
  erw [withQueryLog_query, bind_assoc]
  simp only [LawfulMonad.pure_bind, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, OnlineAdversary.publishImpl, StateT.run_map, bind_map_left]
  refine bind_congr fun z => ?_
  simp [OnlineAdversary.checkpoints, QueryLog.fst]

/-- The last two private actions contribute no further publications. -/
private theorem markedRun_final (a : OracleComp (unifSpec + ambient) A)
    (k : A → OracleComp (unifSpec + ambient) D)
    (mem : Memory w)
    (f : D → Memory w → List b.scheme.fc.sequentialBatch.OnlineCheckpoint → ProbComp Z) :
    markedRun b w (liftCompLeft a >>= fun x => liftCompLeft (k x)) mem f = (do
      let (d, st) ← (simulateQ (logging w) (a >>= k)).run mem
      f d st []) := by
  rw [markedRun_lift, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine bind_congr fun ⟨x, st⟩ => ?_
  have h := markedRun_lift b w (k x) pure st f
  rw [_root_.bind_pure] at h
  dsimp only
  rw [h]
  refine bind_congr fun ⟨d, t⟩ => ?_
  simp [markedRun, OnlineAdversary.checkpoints, QueryLog.fst, QueryLog.snd]

/-- Run the prefix with publications, then evaluate the continuation on the compiled run.
Every checkpoint contains the cumulative log through the send of its commitment. -/
theorem runPublished (s : Schemes ambient p) (m : NodeSelection s b)
    (k : Path p → ProtocolSpec) (draw : Draw (commitPhase s k)) (hu : IsUniformDraw draw)
    (P : OpeningStrategy ambient (commitPhase s k)) (mem : Memory w)
    (plan : (v : ViewTranscript p) → Draw (k v.path) → OpeningStrategy ambient (k v.path) →
      OracleComp (unifSpec + ambient) b.scheme.fc.sequentialBatch.OnlineOpenings)
    (collect : b.scheme.fc.sequentialBatch.OnlineOpenings → OracleComp (unifSpec + ambient) D)
    (projected : (v : ViewTranscript p) → Transcript (k v.path) → D)
    (h : ∀ v d P mem, IsUniformDraw d → ∀ f : D → Memory w → ProbComp Z,
      (do let (cs, last) ← (simulateQ (logging w) (plan v d P >>= collect)).run mem
          f cs last) =ᵈ simulatePlay w (k v.path) d mem P
            (fun tr _ _ last => f (projected v tr) last))
    (f : D → Memory w → List b.scheme.fc.sequentialBatch.OnlineCheckpoint → ProbComp Z) :
    markedRun b w (publishSelected b s m k draw P plan >>= fun a => liftCompLeft (collect a))
      mem f =ᵈ
    simulatePlay w (commitPhase s k) draw mem P (fun tr _ cuts last =>
      let z := parse s k tr
      f (projected z.1 z.2.2) last (selectedPoints b s m z.1 z.2.1 cuts)) := by
  induction p generalizing mem f with
  | pure u =>
    cases u
    erw [publishSelected, markedRun_final]
    exact h ⟨⟩ draw P mem hu (fun d last => f d last [])
  | liftBind a next ih =>
    cases a with
    | message X =>
      erw [publishSelected, bind_assoc, markedRun_lift, simulatePlay]
      refine EvalDistEq.bind_right _ fun ⟨⟨x, tail⟩, st⟩ => ?_
      exact ih x (s x) (fun i => m ⟨x, i⟩) (fun r => k ⟨x, r⟩)
        ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩
        (fun c => hu ⟨.inr ⟨x, c.val⟩, c.property⟩) tail st
        (fun v => plan ⟨x, v⟩) (fun v => projected ⟨x, v⟩) (fun v => h ⟨x, v⟩) f
    | challenge X =>
      erw [publishSelected, bind_assoc, markedRun_lift, simulatePlay]
      refine EvalDistEq.bind_right _ fun ⟨more, st⟩ => ?_
      dsimp only
      erw [bind_assoc, markedRun_lift, logging_liftCompLeft, StateT.run_liftM, bind_assoc]
      simp only [LawfulMonad.pure_bind]
      refine EvalDistEq.bind_right _ fun x => ?_
      exact ih () s m (fun r => k ⟨(), r⟩)
        ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        (fun c => hu ⟨.inr ⟨(), c.val⟩, c.property⟩) (more x) st
        (fun v => plan ⟨x, v⟩) (fun v => projected ⟨x, v⟩) (fun v => h ⟨x, v⟩) f
    | oracle X I =>
      erw [publishSelected, bind_assoc, markedRun_lift, simulatePlay]
      refine EvalDistEq.bind_right _ fun ⟨⟨cm, tail⟩, st⟩ => ?_
      have ht := ih () s.2 (fun i => m (.inr i)) (fun r => k ⟨(), r⟩)
        ⟨fun c => draw ⟨.inr ⟨cm, c.val⟩, c.property⟩⟩
        (fun c => hu ⟨.inr ⟨cm, c.val⟩, c.property⟩) tail st
        (fun v => plan ⟨(), v⟩) (fun v => projected ⟨(), v⟩) (fun v => h ⟨(), v⟩)
      dsimp only
      split
      · rename_i eq hm
        erw [bind_assoc, markedRun_publish]
        simp only [parse, selectedPoints, hm]
        exact ht (fun d last pts => f d last
          (⟨cast (congrArg (fun z : OracleScheme ambient => z.scheme.fc.Cm) eq.down) cm,
            st.2⟩ :: pts))
      · rename_i hm
        have hn : m (.inl ()) = none := by
          cases he : m (.inl ()) with
          | none => rfl
          | some h => exact False.elim (hm h he)
        simp only [parse, selectedPoints, hn]
        exact ht f

end Interactive.BCS
