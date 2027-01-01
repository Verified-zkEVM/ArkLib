/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Checkpoints

/-!
# Comparing the verifier with the check in a selected extraction game

## Main definitions

* `runChecks` evaluates the extraction game's checks after the opening interaction.

## Main statements

* `openVerifier_le` bounds the probability of acceptance when extraction fails by the win
  probability in the selected game.

## Implementation notes

The compiled verifier stops at the first rejection. Dropping the acceptance condition on
earlier batches can only increase success, but these batches still change the world state.
`Stable` lets us remove their effects on the selected check.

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
  {b : OracleScheme ambient} (w : StatefulOracle unifSpec ambient)

/-- Check all submitted claims and record their verdicts without extending the prover log. -/
def runChecks (b : OracleScheme ambient) (w : StatefulOracle unifSpec ambient)
    (claims : OnlineAdversary.Claims b.scheme.fc.sequentialBatch) (mem : Memory w)
    (pts : List b.scheme.fc.sequentialBatch.OnlineCheckpoint) :
    ProbComp b.scheme.fc.sequentialBatch.OnlineExtractionTranscript :=
  (simulateQ (ambientImpl w.impl) (do
    let verdicts ← Fin.mOfFn claims.L
      (OnlineAdversary.check b.scheme.fc.sequentialBatch b.scheme.pp pts claims)
    pure ⟨b.scheme.pp, pts, mem.2, OnlineAdversary.attempts b.scheme.fc.sequentialBatch claims
      verdicts⟩)).run' mem.1

/-- If extraction fails for a single claim, the game wins whenever its verifier accepts. -/
private theorem single_le (b : OracleScheme ambient) (a : Budget b)
    (cm : b.scheme.fc.Cm) (log : QueryLog ambient)
    (pts : List b.scheme.fc.sequentialBatch.OnlineCheckpoint) (last : Memory w)
    (c : Claim b.iface) (tr : Transcript (b.scheme.fc.sequentialBatch.openProtocolSpec c.1))
    (failure : c.2 ≠ b.iface.batch.answer (a.ext.extract b.scheme.pp cm log) c.1 ∨
      a.ext.extract b.scheme.pp cm log ≠ a.ext.extract b.scheme.pp cm last.2) :
    Pr{let y ← (simulateQ w.impl
      ((b.scheme.fc.sequentialBatch.verifier c.1).verify (b.scheme.pp, cm, c.2) tr).run).run'
        last.1}[y.isSome] ≤
    Pr{let z ← runChecks b w (singleClaim b c tr) last (⟨cm, log⟩ :: pts)}[Wins a.ext z] := by
  simp only [runChecks, singleClaim, Fin.mOfFn_succ, Fin.mOfFn_zero,
    LawfulMonad.pure_bind, bind_assoc, OnlineAdversary.check,
    List.getElem?_cons_zero, JointBinding.decision, Verifier.run_verify_liftAmbient,
    bind_map_left, ambientImpl, QueryImpl.withUniformCoins,
    QueryImpl.addLift_def, QueryImpl.liftTarget_self, simulateQ_bind, simulateQ_pure,
    QueryImpl.simulateQ_add_liftComp_right, StateT.run'_bind', StateT.run'_pure']
  rw [StateT.run', ← map_eq_pure_bind, prEvent_map, prEvent_map]
  refine prEvent_mono _ _ _ fun y hy => ?_
  rcases failure with claim | drift
  · left
    refine ⟨⟨0, c, y.1.isSome⟩, ?_, hy, ⟨cm, log⟩, rfl, claim⟩
    simp [OnlineAdversary.attempts, List.ofFn_succ]
  · exact Or.inr ⟨⟨cm, log⟩, List.mem_cons_self, drift⟩

/-- A later decision cannot turn a rejection into acceptance. -/
private theorem first_le (st : w.State) (before : OracleComp ambient Unit)
    (x y : OptionT (OracleComp ambient) PUnit) :
    Pr{let z ← (simulateQ w.impl (before >>= fun _ => (x >>= fun _ => y).run)).run' st}[z.isSome] ≤
    Pr{let z ← (simulateQ w.impl (before >>= fun _ => x.run)).run' st}[z.isSome] := by
  simp only [OptionT.run_bind, Option.elimM, simulateQ_bind, StateT.run'_bind']
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨_, s⟩ => ?_
  rw [StateT.run']
  erw [← LawfulMonad.bind_pure_comp (f := Prod.fst)]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨v, s'⟩ => ?_
  cases v
  · simp
  · simp only [prEvent_pure, Option.isSome_some, ite_true]
    exact prEvent_le_one _

/-- Dropping the first success condition still runs the first check in the ambient world. -/
private theorem second_le (st : w.State) (before : OracleComp ambient Unit)
    (x y : OptionT (OracleComp ambient) PUnit) :
    Pr{let z ← (simulateQ w.impl (before >>= fun _ => (x >>= fun _ => y).run)).run' st}[z.isSome] ≤
    Pr{let z ← (simulateQ w.impl
      ((before >>= fun _ => x.run >>= fun _ => pure ()) >>=
        fun _ => y.run)).run' st}[z.isSome] := by
  simp only [OptionT.run_bind, Option.elimM, bind_assoc, LawfulMonad.pure_bind,
    simulateQ_bind, StateT.run'_bind']
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨_, s⟩ => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨v, s'⟩ => ?_
  cases v
  · simp
  · exact le_rfl

variable {J : Type}

/-- An extraction failure occurs at an oracle node on the transcript's path. -/
private theorem label_mem (s : Schemes ambient p) (d : Budgets s)
    (label : OracleNode p → J) (j : J) (v : ViewTranscript p) (cm : Commitments s v.path)
    (c : Claims s v.path) (cuts : ℕ → QueryLog ambient) (last : QueryLog ambient)
    (failure : ExtractionFailure s d (fun i => label i = j) v cm c cuts last) :
    j ∈ (oracleNodes (p := p) v.path).map label := by
  induction p generalizing cuts with
  | pure => exact False.elim failure
  | liftBind a next ih =>
    cases a with
    | message X =>
      obtain ⟨x, v⟩ := v
      change ViewTranscript (next x) at v
      change j ∈ ((oracleNodes (p := next x) v.path).map (Sigma.mk x)).map label
      rw [List.map_map]
      exact ih x (s x) (fun i => d ⟨x, i⟩) (fun i => label ⟨x, i⟩) v cm c
        (fun n => cuts (n+1)) failure
    | challenge X =>
      obtain ⟨x, v⟩ := v
      exact ih () s d label v cm c cuts failure
    | oracle X I =>
      obtain ⟨⟨⟩, v⟩ := v
      change ViewTranscript (next ()) at v
      change j ∈ (Sum.inl () :: (oracleNodes (p := next ()) v.path).map Sum.inr).map label
      rw [List.map_cons, List.map_map]
      rcases failure with ⟨hit, _⟩ | tail
      · exact List.mem_cons.mpr (Or.inl hit.symm)
      · exact List.mem_cons.mpr (Or.inr (ih () s.2 (fun i => d (.inr i))
          (fun i => label (.inr i)) v cm.2 c.2 (fun n => cuts (n+1)) tail))

/-- Compare after an arbitrary verifier prefix. The prefix grows until the selected
oracle node. -/
private theorem check_le (b : OracleScheme ambient) (a : Budget b) (stable : Stable w b)
    (s : Schemes ambient p) (d : Budgets s) (label : OracleNode p → J) (j : J)
    (m : NodeSelection s b) (marked : ∀ i, (m i).isSome ↔ label i = j)
    (same : ∀ i, label i = j →
      (⟨oracleScheme s i, d i⟩ : (z : OracleScheme ambient) × Budget z) = ⟨b, a⟩)
    (v : ViewTranscript p) (cm : Commitments s v.path) (c : Claims s v.path)
    (tr : Transcript (openings s v.path c)) (cuts : ℕ → QueryLog ambient)
    (last : Memory w) (before : OracleComp ambient Unit)
    (unique : ((oracleNodes (p := p) v.path).map label).Nodup)
    (failure : ExtractionFailure s d (fun i => label i = j) v cm c cuts last.2) :
    Pr{let y ← (simulateQ w.impl (before >>= fun _ =>
      ((openVerifier s v.path c cm).verify ⟨⟩ tr).run)).run' last.1}[y.isSome] ≤
    Pr{let z ← (runChecks b w (selectedClaims b s m v.path c tr)
      last (selectedPoints b s m v cm cuts))}[Wins a.ext z] := by
  induction p generalizing cuts before with
  | pure => exact False.elim failure
  | liftBind pos next ih =>
    cases pos with
    | message X =>
      obtain ⟨x, v⟩ := v
      change ViewTranscript (next x) at v
      change ((oracleNodes (p := next x) v.path).map (Sigma.mk x) |>.map label).Nodup at unique
      rw [List.map_map] at unique
      exact ih x (s x) (fun i => d ⟨x, i⟩) (fun i => label ⟨x, i⟩)
        (fun i => m ⟨x, i⟩) (fun i => marked ⟨x, i⟩) (fun i => same ⟨x, i⟩) v cm c tr
        (fun n => cuts (n+1)) before unique failure
    | challenge X =>
      obtain ⟨x, v⟩ := v
      exact ih () s d label m marked same v cm c tr cuts before unique failure
    | oracle X I =>
      obtain ⟨⟨⟩, v⟩ := v
      change ViewTranscript (next ()) at v
      let q := s.1.fc.sequentialBatch.openProtocolSpec c.1.1
      let tail := openings (p := next ()) s.2 v.path c.2
      let parts := Generic.Transcript.split q (fun _ => tail) tr
      let x := (s.1.fc.sequentialBatch.verifier c.1.1).verify (s.1.pp, cm.1, c.1.2) parts.1
      let y := (openVerifier (p := next ()) s.2 v.path c.2 cm.2).verify ⟨⟩ parts.2
      change ((Sum.inl () :: (oracleNodes (p := next ()) v.path).map Sum.inr).map label).Nodup
        at unique
      rw [List.map_cons, List.map_map, List.nodup_cons] at unique
      rcases failure with ⟨hit, disagree⟩ | rest
      · have he : (⟨X, I, s.1⟩ : OracleScheme ambient) = b := (Sigma.mk.inj (same _ hit)).1
        subst b
        have ha : d (.inl ()) = a := eq_of_heq (Sigma.mk.inj (same _ hit)).2
        subst a
        obtain ⟨h, hm⟩ := Option.isSome_iff_exists.mp ((marked _).mpr hit)
        refine (first_le w last.1 before x y).trans ?_
        refine (stable last.1 before cm.1 c.1 parts.1).le.trans ?_
        erw [selectedClaims]
        simp only [selectedPoints, hm]
        exact single_le w ⟨X, I, s.1⟩ _ cm.1 (cuts 0) _ last c.1 parts.1 disagree
      · have hm : m (.inl ()) = none := by
          apply Option.eq_none_iff_forall_not_mem.mpr
          intro h hh
          have hit := (marked (.inl ())).mp (Option.isSome_iff_exists.mpr ⟨h, hh⟩)
          apply unique.1
          rw [hit]
          exact label_mem (p := next ()) s.2 (fun i => d (.inr i)) (fun i => label (.inr i)) j
            v cm.2 c.2 (fun n => cuts (n+1)) last.2 rest
        refine (second_le w last.1 before x y).trans ?_
        erw [selectedClaims]
        simp only [selectedPoints, hm]
        exact ih () s.2 (fun i => d (.inr i)) (fun i => label (.inr i)) (fun i => m (.inr i))
          (fun i => marked (.inr i)) (fun i => same (.inr i)) v cm.2 c.2 parts.2
          (fun n => cuts (n+1)) _ unique.2 rest

/-- Suppose extraction fails at the selected label. Starting from the same final prover
memory, the probability of winning the selected extraction game is at least the probability
that every opening verifies. -/
theorem openVerifier_le (s : Schemes ambient p) (d : Budgets s)
    (w : StatefulOracle unifSpec ambient) (C : ExtractionGames s d) (j : C.J)
    (stable : Stable w (C.game j)) (v : ViewTranscript p) (cm : Commitments s v.path)
    (c : Claims s v.path) (tr : Transcript (openings s v.path c))
    (cuts : ℕ → QueryLog ambient) (last : Memory w)
    (failure : ExtractionFailure s d (fun i => C.label i = j) v cm c cuts last.2) :
    Pr{let y ← (simulateQ w.impl
      ((openVerifier s v.path c cm).verify ⟨⟩ tr).run).run' last.1}[y.isSome] ≤
    Pr{let z ← (runChecks (C.game j) w (selectedClaims (C.game j) s (C.mark j) v.path c tr)
      last (selectedPoints (C.game j) s (C.mark j) v cm cuts))}[Wins (C.budget j).ext z] := by
  refine check_le w (C.game j) (C.budget j) stable s d C.label j (C.mark j) ?_ ?_
    v cm c tr cuts last (pure ()) (C.unique _) failure
  · intro i
    simp only [ExtractionGames.mark]
    split <;> simp [*]
  · intro i hi
    subst j
    exact C.same i

end Interactive.BCS
