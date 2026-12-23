/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Interactive.BCS.Replay
public import ArkLib.Interactive.Security.Completeness
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Completeness of the interactive BCS transform

The compiled reduction of `ArkLib.Interactive.BCS.Transform` has the completeness error of the
source oracle reduction, when every slot's vector commitment is perfectly complete. The compiled
experiment answers hash queries with the lazy random oracle and draws fresh uniform challenges:
its world is `(StatefulOracle.cached (X →ₒ Y)).prod (.fresh _)`.

## Proof outline

The proof follows the compiled run move by move, against the source run (`le_run`). Public
messages and challenges are the same in both runs; the challenges have the same uniform law. At
each oracle message, the compiled prover commits. After the last move, it computes the honest
terminal message. Every outcome of the hash oracle agrees with some function `H`, and the cache
only grows, so every commitment of the run is honest under the final `H` (`HashWorld`). Under `H`
the compiled verifier returns the source decision (`BCS.verify_honest`), which accepts with the
source probability.

## Main statements

* `BCS.reduction_completeness`: the compiled reduction is complete with the source error in the
  world `(StatefulOracle.cached (X →ₒ Y)).prod (.fresh _)`.
* `BCS.reduction_completeness_of_cache`: the same, starting from any cache of the random oracle.

## Implementation notes

The source completeness notion has no ambient oracle, so its world is `.fresh` challenges only.
The output relation of the source is stated on `OracleVerifier.Output StmtOut .empty`, whose
output oracle data is `Unit`; the hypothesis forgets it.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

namespace BCS

open DuplexSponge

variable {X Y : Type}

section Core
variable {σ : Type}

/-- The probability of a stateful event, run from the state `st`. -/
private noncomputable def probFrom (st : σ) (oa : StateT σ ProbComp Prop) : ℝ≥0∞ :=
  prEvent (Prod.fst <$> oa.run st)

private theorem probFrom_bind {α : Type} (st : σ) (x : StateT σ ProbComp α)
    (k : α → StateT σ ProbComp Prop) :
    probFrom st (x >>= k) = prEvent (x.run st >>= fun z => Prod.fst <$> (k z.1).run z.2) := by
  simp only [probFrom, StateT.run_bind, _root_.map_bind]

private theorem le_probFrom_bind {α : Type} (q : ProbComp Prop) (st : σ) (x : StateT σ ProbComp α)
    (k : α → StateT σ ProbComp Prop)
    (h : ∀ z ∈ support (x.run st), prEvent q ≤ probFrom z.2 (k z.1)) :
    prEvent q ≤ probFrom st (x >>= k) := by
  rw [probFrom_bind, ← OracleComp.prEvent_bind_const (x.run st) q]
  exact prEvent_bind_mono_of_support _ _ _ h

variable (F : QueryImpl (unifSpec + (X →ₒ Y)) (StateT σ ProbComp)) (Ag : σ → (X → Y) → Prop)

/-- The handler `F` passes coins through unchanged, and it answers hash queries consistently with
every hash function `H` that agrees with its final state (`Ag`). Agreement with the final state
implies agreement with every earlier state. -/
private structure HashWorld : Prop where
  coin : ∀ {α : Type} (oa : ProbComp α) (st : σ),
    (simulateQ F (liftComp oa (unifSpec + (X →ₒ Y)))).run st = (fun a => (a, st)) <$> oa
  agree : ∀ {α : Type} (oa : OracleComp (unifSpec + (X →ₒ Y)) α) (st : σ),
    ∀ z ∈ support ((simulateQ F oa).run st), ∀ H, Ag z.2 H →
      Ag st H ∧ z.1 ∈ support (simulateQ (VectorCommitment.fixedOracleImpl H) oa)

private theorem HashWorld.probFrom_coin {F : QueryImpl (unifSpec + (X →ₒ Y)) (StateT σ ProbComp)}
    {Ag : σ → (X → Y) → Prop} (hF : HashWorld F Ag) {α : Type} (oa : ProbComp α) (st : σ)
    (k : α → StateT σ ProbComp Prop) :
    probFrom st (simulateQ F (liftComp oa (unifSpec + (X →ₒ Y))) >>= k) =
      prEvent (oa >>= fun a => Prod.fst <$> (k a).run st) := by
  rw [probFrom_bind, hF.coin, bind_map_left]

/-- The challenge draws of the source run (`d₁`) and of the compiled run (`d₂`) have the same law
at every challenge, and the compiled draws leave the state unchanged. -/
private def DrawsAgree {T : Type} : (s : Schedule) → (B : Schemes X Y s) →
    ((c : ChallengeNode oracleRoles s.toOracle) → ProbComp (challengeSpec oracleRoles _ c)) →
    ((c : ChallengeNode plainRoles (targetSchedule T s B).toProtocol) →
      StateT σ ProbComp (challengeSpec plainRoles _ c)) → Prop
  | .done, _, _, _ => True
  | .message A tail, B, d₁, d₂ => ∀ x : A, DrawsAgree tail B
      (fun c => d₁ ⟨.inr ⟨x, c.val⟩, c.property⟩) (fun c => d₂ ⟨.inr ⟨x, c.val⟩, c.property⟩)
  | .oracle _ _ tail, B, d₁, d₂ => ∀ x : B.1.Cm, DrawsAgree tail B.2
      (fun c => d₁ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) (fun c => d₂ ⟨.inr ⟨x, c.val⟩, c.property⟩)
  | .challenge C tail, B, d₁, d₂ =>
      (∀ (st : σ) (f : C → ProbComp Prop),
        prEvent ((show ProbComp C from d₁ ⟨.inl ⟨⟩, rfl⟩) >>= f) =
        prEvent ((show StateT σ ProbComp C from d₂ ⟨.inl ⟨⟩, rfl⟩).run st >>= fun z => f z.1) ∧
        ∀ z ∈ support ((show StateT σ ProbComp C from d₂ ⟨.inl ⟨⟩, rfl⟩).run st), z.2 = st) ∧
      DrawsAgree tail B
        (fun c => d₁ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) (fun c => d₂ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)

/-- The move-by-move comparison of the source run and the compiled run. Suppose that every
source outcome in `S` leads to the compiled event `K` with probability one, from every reachable
state whose hash functions make the commitments honest. Then the compiled event is at least as
likely as `S`. -/
private theorem le_run {Out' T : Type} (hF : HashWorld F Ag) :
    (s : Schedule) → (B : Schemes X Y s) →
    {Out : OracleTranscript s.toOracle → Type} →
    (p : OracleProverStrategy unifSpec s.toOracle Out) →
    (finish : (tr : OracleTranscript s.toOracle) → Trapdoors s B → Out tr →
      OracleComp (unifSpec + (X →ₒ Y)) (T × Out')) →
    (d₁ : (c : ChallengeNode oracleRoles s.toOracle) → ProbComp (challengeSpec oracleRoles _ c)) →
    (d₂ : (c : ChallengeNode plainRoles (targetSchedule T s B).toProtocol) →
      StateT σ ProbComp (challengeSpec plainRoles _ c)) → DrawsAgree s B d₁ d₂ →
    (st : σ) → (S : (tr : OracleTranscript s.toOracle) → Out tr → Prop) →
    (K : Transcript (targetSchedule T s B).toProtocol → Out' → StateT σ ProbComp Prop) →
    (∀ tr o st' cm td, (∀ H, Ag st' H → Ag st H ∧
        Honest H s B (toView _ tr) (viewMessages _ tr) cm td) → S tr o →
      1 ≤ probFrom st' (simulateQ F (finish tr td o) >>= fun t =>
        K (joinTranscript s B (toView _ tr) cm t.1) t.2)) →
    prEvent (Interaction.TwoParty.Lens.run s.toOracle p (sampler oracleRoles _ d₁) >>=
        fun r => (pure (S r.1 r.2.1) : ProbComp Prop)) ≤
      probFrom st (Interaction.TwoParty.Lens.run (targetSchedule T s B).toProtocol
        ((compileProver s B finish p).simulate F) (sampler plainRoles _ d₂) >>=
          fun r => K r.1 r.2.1)
  | .done, B, Out, p, finish, d₁, d₂, hd, st, S, K, h => by
      have e1 : Interaction.TwoParty.Lens.run (Schedule.done).toOracle p
          (sampler oracleRoles _ d₁) = (show ProbComp (Out ⟨⟩) from p) >>= fun o =>
            pure ⟨⟨⟩, o, ()⟩ := by
        refine (run_pure (l := oracleRoles) (OutC := fun _ => Unit) p (pure ())).trans ?_
        refine bind_congr fun o => LawfulMonad.pure_bind _ _
      rw [e1, LawfulMonad.bind_assoc]
      erw [run_sampler_sender (roles := plainRoles) (a := .message T) rfl]
      have e : (cast rfl ((compileProver Schedule.done B finish p).simulate F) :
          StateT σ ProbComp ((_ : T) × Focal plainRoles (StateT σ ProbComp)
            StaticProtocol.done.toProtocol (fun _ => Out'))) =
          (simulateQ F (liftComp (show ProbComp (Out ⟨⟩) from p) (unifSpec + (X →ₒ Y))) >>=
            fun o => simulateQ F (finish ⟨⟩ () o) >>= fun r =>
              pure ⟨r.1, (pure r.2 : StateT σ ProbComp Out')⟩) := by
        change Choice.map .focal .sender _ <$> simulateQ F (liftComp _ _ >>= fun o =>
          finish ⟨⟩ () o >>= fun r => pure _) = _
        rw [simulateQ_bind, _root_.map_bind]
        refine bind_congr fun r => ?_
        rw [simulateQ_bind, _root_.map_bind]
        refine bind_congr fun c => ?_
        rw [simulateQ_pure, LawfulApplicative.map_pure]
        rfl
      erw [e]
      rw [LawfulMonad.bind_assoc, hF.probFrom_coin]
      refine prEvent_bind_mono_of_support _ _ _ fun o _ => ?_
      rw [LawfulMonad.pure_bind]
      by_cases hS : S ⟨⟩ o
      · refine le_trans ?_ ((h ⟨⟩ o st () () (fun H hA => ⟨hA, trivial⟩) hS).trans (le_of_eq ?_))
        · exact prEvent_le_one _
        · change probFrom st _ = probFrom st _
          rw [LawfulMonad.bind_assoc]
          refine congrArg (probFrom st) (bind_congr fun r => ?_)
          rw [LawfulMonad.pure_bind]
          have e2 := run_pure (P := PlainPoly) (l := plainRoles) (m := StateT σ ProbComp)
            (OutP := fun _ => Out') (OutC := fun _ => Unit) (pure r.2) (pure ())
          rw [LawfulMonad.pure_bind, LawfulMonad.pure_bind] at e2
          let G : ((tr : PathAlong plainRoles (FreeM.pure PUnit.unit : FreeM PlainPoly PUnit)) ×
              Out' × Unit) → StateT σ ProbComp Prop := fun q => K ⟨r.1, q.1⟩ q.2.1
          exact ((congrArg (fun x => x >>= G) e2).trans (LawfulMonad.pure_bind _ _)).symm
      · simp [hS]
  | .message A tail, B, Out, p, finish, d₁, d₂, hd, st, S, K, h => by
      erw [run_sampler_sender (roles := oracleRoles) (a := .message A) rfl,
        run_sampler_sender (roles := plainRoles) (a := .message A) rfl]
      have e : (cast rfl ((compileProver (Schedule.message A tail) B finish p).simulate F) :
          StateT σ ProbComp ((x : A) × Focal plainRoles (StateT σ ProbComp)
            (targetSchedule T tail B).toProtocol (fun _ => Out'))) =
          (simulateQ F (liftComp (show ProbComp _ from p) (unifSpec + (X →ₒ Y))) >>= fun r =>
            pure ⟨r.1,
              (compileProver tail B (fun tr td o => finish ⟨r.1, tr⟩ td o) r.2).simulate F⟩) := by
        change Choice.map .focal .sender _ <$> simulateQ F (liftComp _ _ >>= fun r => pure _) = _
        rw [simulateQ_bind, _root_.map_bind]
        refine bind_congr fun r => ?_
        rw [simulateQ_pure, LawfulApplicative.map_pure]
        rfl
      erw [e]
      rw [LawfulMonad.bind_assoc, hF.probFrom_coin]
      refine prEvent_bind_mono_of_support _ _ _ fun r _ => ?_
      rw [LawfulMonad.pure_bind]
      exact le_run hF tail B r.2 _ _ _ (hd r.1) st (fun tr o => S ⟨r.1, tr⟩ o)
        (fun tr o => K ⟨r.1, tr⟩ o) (fun tr o st' cm td hH hS => h ⟨r.1, tr⟩ o st' cm td hH hS)
  | .oracle len Sym tail, B, Out, p, finish, d₁, d₂, hd, st, S, K, h => by
      erw [run_sampler_sender (roles := oracleRoles) (a := .oracle _ _) rfl,
        run_sampler_sender (roles := plainRoles) (a := .message B.1.Cm) rfl]
      have e : (cast rfl ((compileProver (Schedule.oracle len Sym tail) B finish p).simulate F) :
          StateT σ ProbComp ((x : B.1.Cm) × Focal plainRoles (StateT σ ProbComp)
            (targetSchedule T tail B.2).toProtocol (fun _ => Out'))) =
          (simulateQ F (liftComp (show ProbComp _ from p) (unifSpec + (X →ₒ Y))) >>= fun r =>
            simulateQ F (B.1.vc.commit r.1) >>= fun c =>
            pure ⟨c.1, (compileProver tail B.2
              (fun tr td o => finish ⟨r.1, tr⟩ (c.2, td) o) r.2).simulate F⟩) := by
        change Choice.map .focal .sender _ <$> simulateQ F (liftComp _ _ >>= fun r =>
          B.1.vc.commit _ >>= fun c => pure _) = _
        rw [simulateQ_bind, _root_.map_bind]
        refine bind_congr fun r => ?_
        rw [simulateQ_bind, _root_.map_bind]
        refine bind_congr fun c => ?_
        rw [simulateQ_pure, LawfulApplicative.map_pure]
        rfl
      erw [e]
      rw [LawfulMonad.bind_assoc, hF.probFrom_coin]
      refine prEvent_bind_mono_of_support _ _ _ fun r _ => ?_
      rw [LawfulMonad.bind_assoc]
      refine le_probFrom_bind _ _ _ _ fun z hz => ?_
      rw [LawfulMonad.pure_bind]
      refine le_run hF tail B.2 r.2 _ _ _ (hd z.1.1) z.2 (fun tr o => S ⟨r.1, tr⟩ o)
        (fun tr o => K ⟨z.1.1, tr⟩ o) (fun tr o st' cm td hH hS =>
          h ⟨r.1, tr⟩ o st' (z.1.1, cm) (z.1.2, td) (fun H hA => ?_) hS)
      have h1 := hH H hA
      have h2 := hF.agree _ _ z hz H h1.1
      exact ⟨h2.1, h2.2, h1.2⟩
  | .challenge C tail, B, Out, p, finish, d₁, d₂, hd, st, S, K, h => by
      erw [run_sampler_receiver (roles := oracleRoles) (a := .challenge C) rfl,
        run_sampler_receiver (roles := plainRoles) (a := .challenge C) rfl]
      have e : (cast rfl ((compileProver (Schedule.challenge C tail) B finish p).simulate F) :
          StateT σ ProbComp (C → Focal plainRoles (StateT σ ProbComp)
            (targetSchedule T tail B).toProtocol (fun _ => Out'))) =
          (simulateQ F (liftComp (show ProbComp _ from p) (unifSpec + (X →ₒ Y))) >>= fun k =>
            pure fun c => (compileProver tail B
              (fun tr td o => finish ⟨c, tr⟩ td o) (k c)).simulate F) := by
        change Choice.map .focal .receiver _ <$> simulateQ F (liftComp _ _ >>= fun r => pure _) = _
        rw [simulateQ_bind, _root_.map_bind]
        refine bind_congr fun r => ?_
        rw [simulateQ_pure, LawfulApplicative.map_pure]
        rfl
      erw [e]
      rw [LawfulMonad.bind_assoc, hF.probFrom_coin]
      refine prEvent_bind_mono_of_support _ _ _ fun k _ => ?_
      rw [LawfulMonad.pure_bind]
      refine le_trans ?_ (le_of_eq (probFrom_bind st
        (show StateT σ ProbComp C from d₂ ⟨.inl ⟨⟩, rfl⟩) _).symm)
      refine ((hd.1 st _).1).le.trans ?_
      refine prEvent_bind_mono_of_support _ _ _ fun z hz => ?_
      have hz2 := (hd.1 st fun _ => pure True).2 z hz
      rw [hz2]
      exact le_run hF tail B (k z.1) _ _ _ hd.2 st (fun tr o => S ⟨z.1, tr⟩ o)
        (fun tr o => K ⟨z.1, tr⟩ o) (fun tr o st' cm td hH hS => h ⟨z.1, tr⟩ o st' cm td hH hS)
end Core


/-! ### The lazy random oracle is a `HashWorld` -/

section Rom
variable [DecidableEq X] [SampleableType Y]

/-- The hash function `H` agrees with every entry of the cache of the lazy random oracle. -/
private def CacheAgrees (st : (X →ₒ Y).QueryCache × PUnit) (H : X → Y) : Prop :=
  ∀ x u, st.1 x = some u → H x = u

variable {κ : Type} {C : OracleSpec.{0, 0} κ} [∀ q, SampleableType (C q)]

/-- The world of the compiled experiment: the lazy random oracle for `X →ₒ Y`, started from the
cache `c₀`, and fresh uniform challenges `C`. With the empty cache it is
`(StatefulOracle.cached (X →ₒ Y)).prod (.fresh C)`. -/
noncomputable abbrev romWorld (c₀ : (X →ₒ Y).QueryCache) (C : OracleSpec.{0, 0} κ)
    [∀ q, SampleableType (C q)] : StatefulOracle unifSpec ((X →ₒ Y) + C) :=
  (StatefulOracle.ofHandler (X →ₒ Y).randomOracle c₀).prod (.fresh C)

/-- The handler of the compiled prover's coin and hash queries in the compiled experiment. -/
private noncomputable def romHandler (c₀ : (X →ₒ Y).QueryCache) (C : OracleSpec.{0, 0} κ)
    [∀ q, SampleableType (C q)] :
    QueryImpl (unifSpec + (X →ₒ Y)) (StateT ((X →ₒ Y).QueryCache × PUnit) ProbComp) :=
  ⟨fun q => simulateQ (romWorld c₀ C).withImports.impl
    (QueryImpl.proverWithCoins (ambient := (X →ₒ Y)) (chal := C) q)⟩

private theorem romHandler_inl (c₀ : (X →ₒ Y).QueryCache) (n : ℕ)
    (st : (X →ₒ Y).QueryCache × PUnit) :
    (romHandler c₀ C (.inl n)).run st =
      (fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  have e : romHandler c₀ C (.inl n) = (romWorld c₀ C).withImports.impl (.inl n) :=
    simulateQ_spec_query _ (Sum.inl n)
  rw [e]
  rfl

private theorem romHandler_inr (c₀ : (X →ₒ Y).QueryCache) (x : X)
    (st : (X →ₒ Y).QueryCache × PUnit) :
    (romHandler c₀ C (.inr x)).run st =
      (fun z => (z.1, z.2, st.2)) <$> ((X →ₒ Y).randomOracle x).run st.1 := by
  have e : romHandler c₀ C (.inr x) = (romWorld c₀ C).withImports.impl (.inr (.inl x)) :=
    simulateQ_spec_query _ (Sum.inr (Sum.inl x))
  rw [e]
  rfl

/-- The lazy random oracle is a `HashWorld`, with agreement on the cache. -/
private theorem hashWorld_romHandler (c₀ : (X →ₒ Y).QueryCache) :
    HashWorld (romHandler c₀ C) (CacheAgrees (X := X) (Y := Y)) where
  coin oa st := by
    induction oa using OracleComp.inductionOn with
    | pure a => simp
    | query_bind n k ih =>
        rw [liftComp_bind, simulateQ_bind, StateT.run_bind]
        have e : simulateQ (romHandler c₀ C) (liftComp (liftM (unifSpec.query n) : ProbComp _)
            (unifSpec + (X →ₒ Y))) = romHandler c₀ C (.inl n) := by
          exact simulateQ_spec_query (romHandler c₀ C) (Sum.inl n)
        rw [e, romHandler_inl, bind_map_left, _root_.map_bind]
        exact bind_congr fun a => ih a
  agree oa := by
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro st z hz H hA
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨hA, by simp⟩
    | query_bind q k ih =>
        intro st z hz H hA
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz
        obtain ⟨h1, h2⟩ := ih w.1 w.2 z hz H hA
        rw [simulateQ_bind, simulateQ_spec_query]
        rcases q with n | x
        · erw [romHandler_inl, _root_.support_map] at hw
          obtain ⟨a, ha, rfl⟩ := hw
          exact ⟨h1, (mem_support_bind_iff _ _ _).mpr ⟨a, ha, h2⟩⟩
        · erw [romHandler_inr, _root_.support_map] at hw
          obtain ⟨a, ha, rfl⟩ := hw
          have key : CacheAgrees st H ∧ H x = a.1 := by
            rcases hc : st.1 x with _ | u
            · erw [QueryImpl.withCaching_run_none _ hc, _root_.support_map] at ha
              obtain ⟨u, -, rfl⟩ := ha
              refine ⟨fun y v hy => h1 y v ?_, h1 x u ?_⟩
              · have : y ≠ x := by rintro rfl; rw [hc] at hy; cases hy
                simpa [QueryCache.cacheQuery_of_ne _ _ this] using hy
              · simp
            · erw [QueryImpl.withCaching_run_some _ hc, support_pure] at ha
              cases ha
              exact ⟨h1, h1 x u hc⟩
          refine ⟨key.1, (mem_support_bind_iff _ _ _).mpr ⟨H x, ?_, ?_⟩⟩
          · change H x ∈ support (pure (H x) : ProbComp Y)
            simp
          · rw [key.2]; exact h2

omit [DecidableEq X] in
/-- Every cache agrees with some hash function. -/
private theorem exists_cacheAgrees (st : (X →ₒ Y).QueryCache × PUnit) :
    ∃ H : X → Y, CacheAgrees st H := by
  classical
  have : Nonempty Y := inferInstance
  exact ⟨fun x => (st.1 x).getD (Classical.arbitrary Y), fun x u h => by simp [h]⟩

/-- An event that holds on every outcome has probability one. -/
private theorem one_le_probFrom {σ α : Type} (st : σ) (x : StateT σ ProbComp α) (P : α → Prop)
    (h : ∀ z ∈ support (x.run st), P z.1) : 1 ≤ probFrom st (x >>= fun a => pure (P a)) := by
  rw [probFrom_bind]
  refine le_of_eq (Eq.symm ?_)
  have := prEvent_eq_one_of_forall_mem_support (x.run st) (fun z => P z.1) h
  simpa using this

/-- `probFrom` is the probability of the event on the final value of the stateful run. -/
private theorem prEvent_run'_eq {σ α : Type} (st : σ) (x : StateT σ ProbComp α) (P : α → Prop) :
    Pr{let a ← x.run' st}[P a] = probFrom st (x >>= fun a => pure (P a)) := by
  rw [probFrom_bind, StateT.run'_eq]
  simp

/-- The compiled verifier's hash queries, answered in the compiled world, use the same handler as
the prover's. -/
private theorem simulateQ_verifierWithCoins (c₀ : (X →ₒ Y).QueryCache) {α : Type}
    (oa : OracleComp (X →ₒ Y) α) :
    simulateQ (romWorld c₀ C).withImports.impl (simulateQ
      (QueryImpl.verifierWithCoins (ambient := (X →ₒ Y)) (chal := C)) oa) =
      simulateQ (romHandler c₀ C) (liftComp oa (unifSpec + (X →ₒ Y))) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      rw [liftComp_bind]
      simp only [simulateQ_bind]
      refine congrArg₂ (· >>= ·) ?_ (funext ih)
      rw [simulateQ_spec_query]
      exact (simulateQ_spec_query (romHandler c₀ C) (Sum.inr q)).symm
end Rom


/-- The uniform law does not depend on the sampler instance. -/
private theorem prEvent_uniformSample_bind_inst {A : Type} (i₁ i₂ : SampleableType A)
    (f : A → ProbComp Prop) :
    prEvent (@uniformSample A i₁ >>= f) = prEvent (@uniformSample A i₂ >>= f) := by
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent]
  refine tsum_congr fun x => ?_
  rw [@SampleableType.prEvent_uniformSample_eq_singleton_natCard A i₁ x,
    @SampleableType.prEvent_uniformSample_eq_singleton_natCard A i₂ x]

/-- Uniform draws in the source and the compiled run satisfy `DrawsAgree`. -/
private theorem drawsAgree_uniform {X Y σ T : Type} : (s : Schedule) → (B : Schemes X Y s) →
    (d₁ : (c : ChallengeNode oracleRoles s.toOracle) → ProbComp (challengeSpec oracleRoles _ c)) →
    (d₂ : (c : ChallengeNode plainRoles (targetSchedule T s B).toProtocol) →
      StateT σ ProbComp (challengeSpec plainRoles _ c)) →
    (i₁ : ∀ c, SampleableType (challengeSpec oracleRoles s.toOracle c)) →
    (i₂ : ∀ c, SampleableType (challengeSpec plainRoles (targetSchedule T s B).toProtocol c)) →
    (∀ c, d₁ c = @uniformSample _ (i₁ c)) →
    (∀ c st, (d₂ c).run st = (fun a => (a, st)) <$> @uniformSample _ (i₂ c)) → DrawsAgree s B d₁ d₂
  | .done, _, _, _, _, _, _, _ => trivial
  | .message _ tail, B, _, _, i₁, i₂, h₁, h₂ => fun x =>
      drawsAgree_uniform tail B _ _ (fun c => i₁ ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (fun c => i₂ ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (fun c => h₁ ⟨.inr ⟨x, c.val⟩, c.property⟩) (fun c => h₂ ⟨.inr ⟨x, c.val⟩, c.property⟩)
  | .oracle _ _ tail, B, _, _, i₁, i₂, h₁, h₂ => fun x =>
      drawsAgree_uniform tail B.2 _ _ (fun c => i₁ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)
        (fun c => i₂ ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (fun c => h₁ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) (fun c => h₂ ⟨.inr ⟨x, c.val⟩, c.property⟩)
  | .challenge C tail, B, d₁, d₂, i₁, i₂, h₁, h₂ => by
      refine ⟨fun st f => ⟨?_, fun z hz => ?_⟩,
        drawsAgree_uniform tail B _ _ (fun c => i₁ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)
        (fun c => i₂ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)
        (fun c => h₁ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) (fun c => h₂ ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)⟩
      · have e1 : (show ProbComp C from d₁ ⟨.inl ⟨⟩, rfl⟩) =
          @uniformSample C (i₁ ⟨.inl ⟨⟩, rfl⟩) := h₁ _
        have e2 : (show StateT σ ProbComp C from d₂ ⟨.inl ⟨⟩, rfl⟩).run st =
          (fun a => (a, st)) <$> @uniformSample C (i₂ ⟨.inl ⟨⟩, rfl⟩) := h₂ _ st
        rw [e1, e2, bind_map_left]
        exact prEvent_uniformSample_bind_inst _ _ f
      · have e2 : (show StateT σ ProbComp C from d₂ ⟨.inl ⟨⟩, rfl⟩).run st =
          (fun a => (a, st)) <$> @uniformSample C (i₂ ⟨.inl ⟨⟩, rfl⟩) := h₂ _ st
        rw [e2, _root_.support_map] at hz
        obtain ⟨a, -, rfl⟩ := hz
        rfl

section Final
variable {StmtIn WitIn StmtOut WitOut : Type} {inputOracles : OracleBundle}
variable [DecidableEq X] [SampleableType Y]

/-- The source experiment as the run of the honest prover against uniform draws. -/
private theorem source_prEvent_eq (s : Schedule)
    [∀ q, SampleableType (challengeSpec oracleRoles s.toOracle q)]
    (R : OracleReduction s.toOracle StmtIn inputOracles WitIn StmtOut .empty WitOut)
    (stmt : StmtIn) (data : inputOracles.Data) (wit : WitIn)
    (P : Outcome oracleRoles s.toOracle (fun _ => OracleVerifier.Output StmtOut .empty × WitOut)
      (OracleVerifier.Output StmtOut .empty) → Prop) :
    prEvent (P <$> (StatefulOracle.fresh (challengeSpec oracleRoles s.toOracle)).experiment
      (R.runOutcome stmt data wit)) =
    prEvent (Interaction.TwoParty.Lens.run s.toOracle (R.prover stmt data wit)
      (sampler oracleRoles _ fun c =>
        ($ᵗ (challengeSpec oracleRoles s.toOracle c) : ProbComp _)) >>=
      fun r => (pure (P ⟨r.1, r.2.1, (R.verifier.verifyWith stmt (toView _ r.1)
        (data, viewMessages _ r.1)).map fun t => (t, (R.verifier.outputMap stmt (toView _ r.1)).f
          (data, viewMessages _ r.1))⟩) : ProbComp Prop)) := by
  rw [experiment_ofStateless, OracleReduction.runOutcome, OracleVerifier.run_eq, simulateQ_bind,
    simulateQ_run_simulate_sampler]
  have hp : (⟨fun q => simulateQ (QueryImpl.id' unifSpec +
      (uniformSampleImpl : QueryImpl (challengeSpec oracleRoles s.toOracle) ProbComp))
      ((⟨fun q => liftM ((unifSpec + challengeSpec oracleRoles s.toOracle).query (.inl q))⟩ :
        QueryImpl unifSpec (OracleComp (unifSpec + challengeSpec oracleRoles s.toOracle))) q)⟩ :
      QueryImpl unifSpec ProbComp) = QueryImpl.id' unifSpec := by
    ext q
    exact simulateQ_spec_query _ (Sum.inl q)
  have hd : (fun c => simulateQ (QueryImpl.id' unifSpec +
      (uniformSampleImpl : QueryImpl (challengeSpec oracleRoles s.toOracle) ProbComp))
      (liftM ((unifSpec + challengeSpec oracleRoles s.toOracle).query (.inr c)) :
        OracleComp (unifSpec + challengeSpec oracleRoles s.toOracle) _)) =
      fun c => ($ᵗ (challengeSpec oracleRoles s.toOracle c) : ProbComp _) := by
    funext c
    exact simulateQ_spec_query _ (Sum.inr c)
  erw [hp, hd, Generic.ProverStrategy.simulate_id']
  simp only [simulateQ_pure, _root_.map_bind]
  rfl

/-- The compiled experiment as a stateful run from the cache `c₀`. -/
private theorem target_prEvent_eq (s : Schedule) (B : Schemes X Y s)
    [∀ q, SampleableType (challengeSpec plainRoles (targetProtocol s B) q)]
    (R : OracleReduction s.toOracle StmtIn inputOracles WitIn StmtOut .empty WitOut)
    (c₀ : (X →ₒ Y).QueryCache) (stmt : StmtIn × inputOracles.Data) (wit : WitIn)
    (P : Outcome plainRoles (targetProtocol s B) (fun _ => StmtOut × WitOut) StmtOut → Prop) :
    prEvent (P <$> (romWorld c₀ (challengeSpec plainRoles (targetProtocol s B))).experiment
      ((reduction s B R).runOutcome stmt wit)) =
    probFrom (c₀, PUnit.unit) (Interaction.TwoParty.Lens.run (targetProtocol s B)
      (((reduction s B R).prover stmt wit).simulate
        (romHandler c₀ (challengeSpec plainRoles (targetProtocol s B))))
      (sampler plainRoles _ fun c => simulateQ
        (romWorld c₀ (challengeSpec plainRoles (targetProtocol s B))).withImports.impl
        (QueryImpl.challengeWithCoins c)) >>= fun r =>
        simulateQ (romHandler c₀ (challengeSpec plainRoles (targetProtocol s B)))
          (liftComp ((reduction s B R).verifier.verify stmt r.1).run (unifSpec + (X →ₒ Y))) >>=
          fun v => pure (P ⟨r.1, r.2.1, v⟩)) := by
  have e : (romWorld c₀ (challengeSpec plainRoles (targetProtocol s B))).experiment
      ((reduction s B R).runOutcome stmt wit) =
      (simulateQ (romWorld c₀ (challengeSpec plainRoles (targetProtocol s B))).withImports.impl
        ((reduction s B R).runOutcome stmt wit)).run' (c₀, PUnit.unit) := by
    simp [StatefulOracle.experiment, StatefulOracle.runGame]
  rw [e]
  refine (prEvent_run'_eq _ _ P).trans (congrArg _ ?_)
  rw [Reduction.runOutcome, Verifier.runWithCoins, simulateQ_bind, simulateQ_run_simulate_sampler,
    LawfulMonad.bind_assoc]
  refine bind_congr fun r => ?_
  simp only [simulateQ_bind, simulateQ_pure, Verifier.liftWorld_self, LawfulMonad.bind_assoc,
    LawfulMonad.pure_bind]
  erw [simulateQ_verifierWithCoins]

/-- **Completeness with the source error**, from every starting cache `c₀` of the random oracle.
Suppose that the source oracle reduction is complete with error `ε` and that every slot's
commitment is perfectly complete. Then the compiled reduction is complete with error `ε`. Its hash
queries go to the lazy random oracle started from `c₀`, and its challenges are fresh and
uniform. -/
theorem reduction_completeness_of_cache (s : Schedule) (B : Schemes X Y s)
    [i₁ : ∀ q, SampleableType (challengeSpec oracleRoles s.toOracle q)]
    [i₂ : ∀ q, SampleableType (challengeSpec plainRoles (targetProtocol s B) q)]
    (hB : Schemes.PerfectlyComplete s B)
    (R : OracleReduction s.toOracle StmtIn inputOracles WitIn StmtOut .empty WitOut)
    (c₀ : (X →ₒ Y).QueryCache)
    (Rin : Set ((StmtIn × inputOracles.Data) × WitIn)) (Rout : Set (StmtOut × WitOut)) (ε : ℝ≥0∞)
    (h : R.completeness (.fresh _) Rin {o | (o.1.1, o.2) ∈ Rout} ε) :
    (reduction s B R).completeness (romWorld c₀ _) Rin Rout ε := by
  intro stmt wit hrel
  have h' := h stmt wit hrel
  dsimp only at h' ⊢
  let _ : MeasurableSpace (Outcome oracleRoles s.toOracle
    (fun _ => OracleVerifier.Output StmtOut .empty × WitOut)
    (OracleVerifier.Output StmtOut .empty)) := ⊤
  let _ : MeasurableSpace
    (Outcome plainRoles (targetProtocol s B) (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  refine h'.trans ?_
  rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
  refine (le_of_eq (source_prEvent_eq s R stmt.1 stmt.2 wit _)).trans (le_trans ?_
    (le_of_eq (target_prEvent_eq s B R c₀ stmt wit _).symm))
  refine le_run (romHandler c₀ _) CacheAgrees (hashWorld_romHandler c₀) s B
    (R.prover stmt.1 stmt.2 wit) _ _ _
    (drawsAgree_uniform s B _ _ i₁ i₂ (fun _ => rfl) (fun c st => ?_)) _
    (fun tr o => OutputJudgement.ofPair.honest {o | (o.1.1, o.2) ∈ Rout}
      ⟨tr, o, (R.verifier.verifyWith stmt.1 (toView _ tr) (stmt.2, viewMessages _ tr)).map
        fun t => (t, (R.verifier.outputMap stmt.1 (toView _ tr)).f (stmt.2, viewMessages _ tr))⟩)
    (fun tr o => simulateQ (romHandler c₀ (challengeSpec plainRoles (targetProtocol s B)))
          (liftComp ((reduction s B R).verifier.verify stmt tr).run (unifSpec + (X →ₒ Y))) >>=
          fun v => pure (OutputJudgement.ofPair.honest Rout ⟨tr, o, v⟩)) ?_
  · have e : simulateQ
        (romWorld c₀ (challengeSpec plainRoles (targetProtocol s B))).withImports.impl
        (QueryImpl.challengeWithCoins (ambient := (X →ₒ Y)) c) =
        (romWorld c₀ (challengeSpec plainRoles (targetProtocol s B))).withImports.impl
          (.inr (.inr c)) :=
      simulateQ_spec_query _ (Sum.inr (Sum.inr c))
    rw [e]
    change Prod.map id (st.1, ·) <$> (StateT.run (liftM
      ($ᵗ (challengeSpec plainRoles (targetProtocol s B) c) : ProbComp _) :
        StateT PUnit ProbComp _) st.2) = _
    rw [StateT.run_liftM]
    simp [Prod.map]
  · intro tr o st' cm td hH hS
    rw [simulateQ_pure, LawfulMonad.pure_bind]
    refine one_le_probFrom _ _ _ fun z hz => ?_
    obtain ⟨H, hA⟩ := exists_cacheAgrees z.2
    obtain ⟨hA', hz'⟩ := (hashWorld_romHandler c₀).agree _ _ z hz H hA
    have hHon := (hH H hA').2
    rw [VectorCommitment.simulateQ_fixedOracleImpl_liftComp, support_pure] at hz'
    have hv : z.1 = R.verifier.verifyWith stmt.1 (toView _ tr) (stmt.2, viewMessages _ tr) :=
      hz'.trans (verify_honest H s B hB R.verifier stmt tr cm td hHon)
    rw [hv]
    rw [OutputJudgement.ofPair_honest_iff] at hS ⊢
    obtain ⟨t, h1, h2, h3⟩ := hS
    dsimp only at h1 h2 h3 ⊢
    rw [Option.map_eq_some_iff] at h1
    obtain ⟨t', ht', rfl⟩ := h1
    exact ⟨t', ht', congrArg Prod.fst h2, h3⟩

/-- **Completeness of the interactive BCS transform.** Suppose that the source oracle reduction
is complete with error `ε` and that every slot's commitment is perfectly complete. Then the
compiled reduction is complete with error `ε` in the world
`(StatefulOracle.cached (X →ₒ Y)).prod (.fresh _)`, with lazy random-oracle hashes and fresh
uniform challenges. -/
theorem reduction_completeness (s : Schedule) (B : Schemes X Y s)
    [∀ q, SampleableType (challengeSpec oracleRoles s.toOracle q)]
    [∀ q, SampleableType (challengeSpec plainRoles (targetProtocol s B) q)]
    (hB : Schemes.PerfectlyComplete s B)
    (R : OracleReduction s.toOracle StmtIn inputOracles WitIn StmtOut .empty WitOut)
    (Rin : Set ((StmtIn × inputOracles.Data) × WitIn)) (Rout : Set (StmtOut × WitOut)) (ε : ℝ≥0∞)
    (h : R.completeness (.fresh _) Rin {o | (o.1.1, o.2) ∈ Rout} ε) :
    (reduction s B R).completeness ((StatefulOracle.cached (X →ₒ Y)).prod (.fresh _)) Rin Rout ε :=
  reduction_completeness_of_cache s B hB R ∅ Rin Rout ε h
end Final


end BCS

end Interactive
