/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.FiatShamir.Compiler
public import ArkLib.Interactive.NonInteractive.Logged
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound

/-!
# Fiat–Shamir and state-restoration adversaries

Both adversaries choose a statement and a path using the same oracle interface. The translations
change how the adversary returns its answers.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec Oracle

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol}
  {Out : Transcript plainRoles (Protocol.narg (Path s)) → Type}
  {Payload : S → Path s → Type}

local notation "World" => ambient + keyedChallengeSpec S s

/-- Run the chooser, message and output computations as one SR prover. -/
def AdaptiveProver.toSR (adv : AdaptiveProver World S (Protocol.narg (Path s)) Out) :
    SRProver ambient S s (fun _ p => Out ⟨p, ()⟩) :=
  (fun z => ⟨z.1, z.2⟩) <$> adv.nargProgram

/-- Choose the SR prover's statement, send its path, and pack its payload with a pure function. -/
def SRProver.toNARG (adv : SRProver ambient S s Payload)
    (pack : ∀ stmt p, Payload stmt p → Out ⟨p, ()⟩) :
    AdaptiveProver World S (Protocol.narg (Path s)) Out where
  State := (p : Path s) × Out ⟨p, ()⟩
  choose := (fun z => (z.1, ⟨z.2.1, pack z.1 z.2.1 z.2.2⟩)) <$> adv
  prover _ z := pure ⟨z.1, pure z.2⟩

/-- The translated one-message prover's flattened program runs the SR prover and repackages its
result. All queries occur in the chooser. -/
theorem SRProver.nargProgram_toNARG (adv : SRProver ambient S s Payload)
    (pack : ∀ stmt p, Payload stmt p → Out ⟨p, ()⟩) :
    (adv.toNARG pack).nargProgram = (fun z => (z.1, ⟨z.2.1, pack z.1 z.2.1 z.2.2⟩)) <$> adv := by
  unfold AdaptiveProver.nargProgram toNARG
  rw [bind_map_left]
  conv_rhs => rw [map_eq_pure_bind]
  apply bind_congr
  intro z
  rfl

variable (counts : ℕ ⊕ (ι ⊕ (S × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]
  (Q : ℕ)

/-- Flattening the one-message adversary preserves its budget for every query selector. -/
theorem AdaptiveProver.isQueryBoundP_toSR_iff
    (adv : AdaptiveProver World S (Protocol.narg (Path s)) Out) :
    IsQueryBoundP adv.toSR counts Q ↔ IsQueryBoundP adv.nargProgram counts Q :=
  isQueryBoundP_map_iff _ _ Q

/-- Sending the SR path as the proof preserves the SR prover's budget. -/
theorem SRProver.isQueryBoundP_toNARG_iff (adv : SRProver ambient S s Payload)
    (pack : ∀ stmt p, Payload stmt p → Out ⟨p, ()⟩) :
    IsQueryBoundP (adv.toNARG pack).nargProgram counts Q ↔ IsQueryBoundP adv counts Q := by
  rw [nargProgram_toNARG, isQueryBoundP_map_iff]

variable {T : Path s → Type} (V : Verifier ambient s S T) {α : Type}

private def decidePath (stmt : S) (path : Path s) :
    OracleComp (unifSpec + World) (Option (T path)) := do
  let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt path)
  simulateQ QueryImpl.verifierWithCoins (V.decide stmt path view).run

private theorem map_srGame (adv : SRProver ambient S s Payload)
    (f : (stmt : S) → (p : Path s) → Payload stmt p → Option (T p) → α) :
    (fun obs => f obs.stmt obs.path obs.proverOut obs.verdict) <$> srGame V adv = (do
      let z ← adv
      f z.1 z.2.1 z.2.2 <$> decidePath V z.1 z.2.1) := by
  simp only [srGame, Verifier.liftWorld_self, _root_.map_bind, LawfulApplicative.map_pure]
  let k (z : (stmt : S) × (path : Path s) × Payload stmt path) := do
    let view ← simulateQ QueryImpl.challengeWithCoins (complete z.1 z.2.1)
    let v ← simulateQ QueryImpl.verifierWithCoins (V.decide z.1 z.2.1 view).run.withQueryLog
    pure (f z.1 z.2.1 z.2.2 v.1)
  change (adv.withQueryLog >>= fun z => k z.1) = _
  refine (loggingOracle.run_simulateQ_bind_fst adv k).trans ?_
  apply bind_congr
  rintro ⟨stmt, path, out⟩
  simp only [k, decidePath, _root_.map_bind]
  apply bind_congr
  intro view
  let d := (V.decide stmt path view).run
  change (simulateQ QueryImpl.verifierWithCoins d.withQueryLog >>= fun z =>
    pure (f stmt path out z.1)) = _
  have erase : Prod.fst <$> d.withQueryLog = d := loggingOracle.fst_map_run_simulateQ d
  change _ = f stmt path out <$> simulateQ QueryImpl.verifierWithCoins d
  conv_rhs => rw [← erase, simulateQ_map, Functor.map_map, map_eq_pure_bind]

variable [DecidableEq S] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)] (world : StatefulOracle unifSpec ambient)

private theorem map_nargGame (adv : AdaptiveProver World S (Protocol.narg (Path s)) Out)
    (f : S → (p : Path s) → Out ⟨p, ()⟩ → Option (T p) → α) :
    (fun z => f z.1 z.2.1.1 z.2.2.1 z.2.2.2) <$>
      ((world.prod (.cached _)).prod (.fresh _)).experiment (V.fiatShamir.adaptiveRun adv) =
    (world.prod (.cached _)).experiment (do
      let z ← adv.nargProgram
      f z.1 z.2.1 z.2.2 <$> decidePath V z.1 z.2.1) := by
  rw [NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod (world.prod (.cached _)) (.fresh _) PUnit.unit rfl,
    ← StatefulOracle.experiment_map]
  apply congrArg
  rw [_root_.map_bind]
  apply bind_congr
  rintro ⟨stmt, path, out⟩
  simp only [liftComp_fiatShamir_decide, decidePath, map_eq_pure_bind, bind_assoc]
  rfl

/-- Package the path, payload and verdict of an SR outcome as a one-message outcome. -/
def SROutcome.nargOutcome (obs : SROutcome ambient S s (fun _ p => Out ⟨p, ()⟩) T) :
    Outcome plainRoles (Protocol.narg (Path s)) Out (fun p => T (Protocol.narg.pathEquiv p)) :=
  ⟨⟨obs.path, ()⟩, obs.proverOut, obs.verdict⟩

/-- Projecting the SR game to its compiled outcome preserves the entire adaptive outcome law. -/
theorem Verifier.experiment_fiatShamir_outcome
    (adv : AdaptiveProver World S (Protocol.narg (Path s)) Out) :
    ((world.prod (.cached _)).prod (.fresh _)).experiment (V.fiatShamir.adaptiveRun adv) =
      (fun obs => (obs.stmt, obs.nargOutcome)) <$>
        (world.prod (.cached _)).experiment (srGame V adv.toSR) := by
  let pack (stmt : S) (p : Path s) (out : Out ⟨p, ()⟩) (v : Option (T p)) :=
    (stmt, (⟨⟨p, ()⟩, out, v⟩ : Outcome plainRoles (Protocol.narg (Path s)) Out
      (fun p => T (Protocol.narg.pathEquiv p))))
  have h := map_nargGame V world adv pack
  change id <$> _ = _ at h
  rw [LawfulFunctor.id_map] at h
  erw [h, ← StatefulOracle.experiment_map, map_srGame V adv.toSR (fun x p o v => pack x p o v),
    AdaptiveProver.toSR, bind_map_left]

/-- The compiled and SR experiments agree on every observation of the chosen statement,
path and verdict, including rejection. -/
theorem Verifier.experiment_fiatShamir_toSR
    (adv : AdaptiveProver World S (Protocol.narg (Path s)) Out)
    (f : S → (p : Path s) → Option (T p) → α) :
    (fun z => f z.1 z.2.1.1 z.2.2.2) <$>
      ((world.prod (.cached _)).prod (.fresh _)).experiment (V.fiatShamir.adaptiveRun adv) =
    (fun obs => f obs.stmt obs.path obs.verdict) <$>
      (world.prod (.cached _)).experiment (srGame V adv.toSR) := by
  rw [map_nargGame V world _ (fun x p _ => f x p), ← StatefulOracle.experiment_map,
    map_srGame V _ (fun x p _ => f x p), AdaptiveProver.toSR, bind_map_left]

/-- Sending the SR path as a proof preserves the interpreted law of statement, path and verdict. -/
theorem Verifier.experiment_fiatShamir_toNARG (adv : SRProver ambient S s Payload)
    (f : S → (p : Path s) → Option (T p) → α) :
    (fun z => f z.1 z.2.1.1 z.2.2.2) <$>
      ((world.prod (.cached _)).prod (.fresh _)).experiment
        (V.fiatShamir.adaptiveRun (adv.toNARG (Out := fun tr => (stmt : S) × Payload stmt tr.1)
          (fun stmt _ out => ⟨stmt, out⟩))) =
    (fun obs => f obs.stmt obs.path obs.verdict) <$>
      (world.prod (.cached _)).experiment (srGame V adv) := by
  rw [map_nargGame V world _ (fun x p _ => f x p), ← StatefulOracle.experiment_map,
    map_srGame V _ (fun x p _ => f x p), SRProver.nargProgram_toNARG, bind_map_left]

open MeasureTheory
open scoped ENNReal

private theorem mass_eq_of_events {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (x : ProbComp A) (y : ProbComp B) (p : A → Prop) (q : B → Prop)
    (hp : MeasurableSet {a | p a}) (hq : MeasurableSet {b | q b})
    (h : p <$> x = q <$> y) : 𝒟[x] {a | p a} = 𝒟[y] {b | q b} := by
  rw [← prEvent_eq_evalDist x p (measurableSet_setOfPred.mp hp),
    ← prEvent_eq_evalDist y q (measurableSet_setOfPred.mp hq)]
  have hx := prEvent_map x p id
  rw [h, prEvent_map] at hx
  exact hx.symm

private theorem measurable_soundEvent {A B : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] [DiscreteMeasurableSpace B] (p : A → Prop) (q : B → Prop) :
    MeasurableSet {z : A × B | p z.1 ∧ q z.2} :=
  (measurable_fst (MeasurableSet.of_discrete (s := {a | p a}))).inter
    (measurable_snd (MeasurableSet.of_discrete (s := {b | q b})))

/-- Adaptive Fiat–Shamir soundness and adaptive state-restoration soundness hold at the same
bounds on queries and error. Both games start with an empty statement-keyed challenge cache
([ChiesaYogev2024, v1.2, Lemma 14.2.1 and Theorem 14.3.1] and [CO25, Theorem 3.18]). -/
theorem Verifier.fiatShamir_soundness_iff_sr (input : PromiseRelation S)
    (output : PromiseRelation.Family (Path s) T) (ε : ℝ≥0∞) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts input output Q ε ↔
      V.srSoundness world counts input output Q ε := by
  let bad (stmt : S) (path : Path s) (v : Option (T path)) :=
    input.admissible stmt ∧ ¬ input.language stmt ∧ ∃ t, v = some t ∧ (output path).language t
  have measurableEvent {A : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
      (path : A → Path s) (v : (a : A) → Option (T (path a))) :
      letI : MeasurableSpace S := ⊤
      MeasurableSet {z : S × A | bad z.1 (path z.2) (v z.2)} := by
    let : MeasurableSpace S := ⊤
    simpa only [bad, and_assoc] using measurable_soundEvent
      (fun x => input.admissible x ∧ ¬ input.language x)
      (fun a => ∃ t, v a = some t ∧ (output (path a)).language t)
  constructor
  · intro hs Payload adv
    let : MeasurableSpace S := ⊤
    let : MeasurableSpace (SROutcome ambient S s Payload T) := ⊤
    let Obs := Outcome plainRoles (Protocol.narg (Path s))
      (fun tr => (stmt : S) × Payload stmt tr.1) (fun p => T (Protocol.narg.pathEquiv p))
    let : MeasurableSpace Obs := ⊤
    let pack (stmt : S) (p : Path s) (out : Payload stmt p) : (x : S) × Payload x p := ⟨stmt, out⟩
    have hn := hs _ ⟨adv.val.toNARG (Out := fun tr => (stmt : S) × Payload stmt tr.1) pack,
      (SRProver.isQueryBoundP_toNARG_iff ..).mpr adv.property⟩
    refine Eq.trans_le ?_ hn
    apply Eq.symm
    dsimp only [Verifier.adaptiveModelOn, Verifier.srModel]
    apply mass_eq_of_events
    · exact measurableEvent (A := Obs) (fun a => Protocol.narg.pathEquiv a.1.path) (fun a => a.2.2)
    · exact measurableEvent SROutcome.path SROutcome.verdict
    rw [StatefulOracle.experiment_map, Functor.map_map]
    exact V.experiment_fiatShamir_toNARG world adv.val bad
  · intro hs Out adv
    let : MeasurableSpace S := ⊤
    let : MeasurableSpace (SROutcome ambient S s (fun _ p => Out ⟨p, ()⟩) T) := ⊤
    let Obs := Outcome plainRoles (Protocol.narg (Path s)) Out
      (fun p => T (Protocol.narg.pathEquiv p))
    let : MeasurableSpace Obs := ⊤
    have hr := hs _ ⟨adv.val.toSR, (AdaptiveProver.isQueryBoundP_toSR_iff ..).mpr adv.property⟩
    refine Eq.trans_le ?_ hr
    dsimp only [Verifier.adaptiveModelOn, Verifier.srModel]
    apply mass_eq_of_events
    · exact measurableEvent (A := Obs) (fun a => Protocol.narg.pathEquiv a.1.path) (fun a => a.2.2)
    · exact measurableEvent SROutcome.path SROutcome.verdict
    rw [StatefulOracle.experiment_map, Functor.map_map]
    exact V.experiment_fiatShamir_toSR world adv.val bad

/-- Round-by-round soundness gives Fiat–Shamir error `(Q + k) * e` at budget `Q` when all keyed
challenge queries count, each round has error at most `e`, and every path has at most `k`
challenges ([ChiesaYogev2024, v1.2, Theorem 31.2.1]). -/
theorem Verifier.fiatShamir_soundness_of_rbrSoundness {input : PromiseRelation S}
    {output : PromiseRelation.Family (Path s) T} {ε : ChallengeNode plainRoles s → ℝ≥0∞}
    {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world.impl input output (challengeQueryImpl plainRoles s) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles s path).card ≤ k) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts input output Q
      ((Q + k : ℕ) * e) :=
  (V.fiatShamir_soundness_iff_sr counts Q world input output _).mpr
    (Verifier.srSoundness_of_rbrSoundness_uniform h hcounts hε hcount)

end Interactive
