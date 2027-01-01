/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.BCS.Soundness

/-!
# Earlier verifier effects in interactive BCS

## Main definitions

* `sequential` puts a writing check before a reading check.
* `world` starts with a zero bit and sets it on the first write.

## Main statements

* `isolated` rules out a single wrong answer in the states allowed by the isolated game.
* `writer_extractable` and `reader_extractable` bound the isolated batch games at every budget.
* `onlineExtractable_iff` reduces the remaining security obligation for both games to stability.
* `unstable` rules out the stability certificate for the second check.
* `counterexample` proves the source bound and refutes the compiled bound at zero prover cost.

## Implementation notes

Two distinct positions must contain the same bit. Because the source requires them to
differ, an accepting record always represents a false statement.

### Isolated online extractability

In both games the extractor returns the published commitment. Extraction cannot drift
because the extractor ignores the log. Fix any verification and publication budgets and any
adversary with prover budget `t = 0`. Setup is pure. Private coins and publications leave memory
unchanged, and the budget excludes world calls through the final opening action. Thus
verification starts at false, whatever claims and targets the adversary chooses.

In the reader game every check preserves false. In the writer game equality is required
in every state. These invariants persist across attempts, including when a batch stops
at its first rejection. An invalid target rejects without a check. For a valid target,
acceptance requires equality at every position of the batch. The answer vector therefore
agrees with the extracted bit even for repeated queries or an empty list. Neither winning event
can occur. This gives the `OnlineExtractability` rate zero at `t = 0` and one otherwise.
With one call a prover can set the bit, publish false and open a singleton as true in
the reader game.

The compiled prover sends the fixed `wire` without world queries. With one label per
oracle node, `games.error 0 = 0`. Yet the compiled verifier accepts the false claim with
probability one. Its first check writes the bit before the second check reads it. The proof
of `game_facts` uses `writer_extractable` and `reader_extractable` to justify the two rates
in this sum.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.BCS.Tests.Mutable

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-- Two names for the same bit. -/
abbrev bit : OracleInterface Bool where
  Query := Bool
  spec := Bool →ₒ Bool
  answer b _ := b

/-- False reads the bit and true sets it. -/
abbrev memory : OracleSpec Bool := Bool →ₒ Bool

/-- A writer checks equality. A reader also accepts if the stored bit is true. -/
abbrev scheme (write : Bool) : FunctionalCommitment memory Bool bit where
  PP := Unit
  Cm := Bool
  Aux := Unit
  setup := pure ()
  commit _ b := pure (b, ())
  openProtocolSpec _ := .done
  prover _ _ _ _ _ _ := pure ⟨⟩
  verifier _ := ⟨fun x _ => OptionT.mk do
    let b ← QueryImpl.id' memory write
    return if BEq.beq (α := Bool) x.2.1 x.2.2 || (!write && b) then some ⟨⟩ else none⟩

/-- Package the verifier and its fixed public parameter. -/
abbrev bcsScheme (write : Bool) : Scheme memory bit :=
  ⟨scheme write, (), inferInstanceAs (DecidableEq Bool)⟩

/-- The first message is read only to force an honest check. -/
abbrev source : OracleProtocolSpec := .oracle Bool bit (.oracle Bool bit .done)

/-- The decision requires different answers from the second oracle. -/
def unequal : OracleVerifier source Unit Unit .empty .empty where
  verify _ v := match v with
    | ⟨(), (), ⟨⟩⟩ =>
      let spec := (pathBundle .empty source ⟨(), (), ⟨⟩⟩).spec
      OptionT.mk do
        let _ ← (liftM (spec.query (.inr (.inl false))) : OracleComp spec Bool)
        let a ← (liftM (spec.query (.inr (.inr (.inl false)))) : OracleComp spec Bool)
        let b ← (liftM (spec.query (.inr (.inr (.inl true)))) : OracleComp spec Bool)
        return if a != b then some () else none
  outputMap _ _ := OracleMap.toEmpty _

-- Every possible source transcript rejects.
example (a b : Bool) : unequal.verifyWith () ⟨(), (), ⟨⟩⟩ ((), a, b, ()) = none := by
  cases b <;> rfl

/-- A writer precedes a reader. -/
abbrev sequential : Schemes memory source := (bcsScheme true, bcsScheme false, ⟨⟩)

/-- The adversary claims distinct answers and publishes false. -/
abbrev lie : Claim bit := ⟨[false, true], fun i => i.val == 1⟩

/-- Both openings have empty transcripts. -/
abbrev wire : Transcript (protocol sequential) :=
  ⟨false, false, (⟨[false], fun _ => false⟩, lie, ()), ⟨⟩⟩

/-- Return the old bit and apply the command. -/
def step (write state : Bool) : Bool × Bool := (state, state || write)

/-- Mutable state for the stability condition. -/
abbrev world : StatefulOracle unifSpec memory :=
  .mk Bool (pure false) ⟨fun q s => pure (step q s)⟩

/-- Replay one or both checks from the initial state. -/
def run (act : OracleComp memory (Option Unit)) : Bool × List Bool :=
  let (result, log) := (simulateQ (⟨step⟩ : QueryImpl memory (StateM Bool))
    act.withQueryLog).run' false
  (result.isSome, log.map (·.1))

/-- Convert a batch verdict to a unit option. -/
def alone (write : Bool) (claim : Claim bit)
    (tr : Transcript ((scheme write).sequentialBatch.openProtocolSpec claim.1)) :
    OracleComp memory (Option Unit) := do
  let z ← (((scheme write).sequentialBatch.verifier claim.1).verify ((), false, claim.2) tr).run
  return z.map fun _ => ()

/-- Check the true first claim and then the false second claim. -/
def together := ((verifier sequential unequal).verify ((), ()) wire).run

/-- info: [(true, [true]), (false, [false, false]), (true, [true, false, false])] -/
#guard_msgs in
#eval [run (alone true ⟨[false], fun _ => false⟩ ⟨⟩), run (alone false lie ⟨⟩), run together]

/-- A single false answer fails when checking a writer from any state, or a reader from zero. -/
theorem isolated (write state cm ans q : Bool) (hs : state = false ∨ write = true)
    (hne : cm ≠ ans) :
    (simulateQ (⟨step⟩ : QueryImpl memory (StateM Bool))
      (((scheme write).verifier q).verify ((), cm, ans) ⟨⟩).run).run state =
        (none, state || write) := by
  cases write <;> cases state <;> cases cm <;> cases ans <;> simp_all <;> rfl

/-- A single write changes the acceptance probability from zero to one. -/
theorem unstable : ¬ Stable world ⟨Bool, bit, bcsScheme false⟩ := by
  intro h
  let before : OracleComp memory Unit := do
    let _ ← QueryImpl.id' memory true
    pure ()
  have heq := h false before false lie ⟨⟩
  change Pr{let z ← (pure (some PUnit.unit) : ProbComp (Option PUnit))}[z.isSome] =
    Pr{let z ← (pure none : ProbComp (Option PUnit))}[z.isSome] at heq
  simp at heq

open FunctionalCommitment
open OnlineAdversary

/-- The batch scheme for one oracle message in the compiled protocol. -/
abbrev batch (write : Bool) := (scheme write).sequentialBatch

/-- A publication fixes the extracted bit independently of the log. -/
def extract (write : Bool) : (batch write).OnlineExtractor := ⟨fun _ cm _ => cm⟩

/-- Private draws leave the initial bit unchanged throughout the logged prover phase. -/
private theorem unchanged {α : Type} (act : OracleComp (unifSpec + memory) α)
    (bound : IsQueryBoundP act (publicQuerySelector (fun _ => True)) 0)
    (z : α × Bool) (hz : z ∈ support ((simulateQ (ambientImpl world.impl) act).run false)) :
    z.2 = false := by
  induction act using OracleComp.inductionOn with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    exact congrArg Prod.snd hz
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    rcases q with n | q
    · rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨u, st⟩, hu, hk⟩ := hz
      simp only [ambientImpl, QueryImpl.withUniformCoins, QueryImpl.addLift_def,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift,
        mem_support_bind_iff, mem_support_pure_iff] at hu
      obtain ⟨_, _, h⟩ := hu
      have hst : st = false := congrArg Prod.snd h
      subst st
      exact ih u (by simpa [publicQuerySelector] using bound.2 u) hk
    · simp [publicQuerySelector] at bound

/-- A reader must see false. A writer can start in either state. -/
private abbrev Good (write st : Bool) := st = false ∨ write = true

/-- Even a rejected batch preserves the state condition for the next attempt. -/
private theorem batch_safe (write cm : Bool) (qs : List bit.Query) (ans : bit.batch.spec qs)
    (tr : Transcript (Batch.protocol (scheme write) qs)) (st : Bool) (hs : Good write st)
    (z : Option PUnit × Bool)
    (hz : z ∈ support ((simulateQ world.impl
      ((Batch.verifier (scheme write) () cm qs ans).verify ⟨⟩ tr).run).run st)) :
    Good write z.2 ∧ (z.1.isSome → ans = bit.batch.answer cm qs) := by
  induction qs generalizing st with
  | nil =>
    change z ∈ support (pure (some PUnit.unit, st) : ProbComp _) at hz
    rw [mem_support_pure_iff] at hz
    subst z
    exact ⟨hs, fun _ => funext fun i => Fin.elim0 i⟩
  | cons q qs ih =>
    erw [Batch.verifier, Verifier.append_verify, OptionT.run_bind, Option.elimM,
      simulateQ_bind, StateT.run_bind] at hz
    let tail : Transcript (Batch.protocol (scheme write) qs) := tr
    have next : Good write (st || write) := by
      rcases hs with rfl | rfl
      · cases write <;> simp [Good]
      · exact .inr rfl
    have off : (!write && st) = false := by
      rcases hs with rfl | rfl <;> simp
    let suffix := Batch.verifier (scheme write) () cm qs (fun i => ans i.succ)
    change z ∈ support ((simulateQ world.impl
      ((if (cm == (ans 0 : Bool)) || (!write && st) then some PUnit.unit else none).elim
        (pure none) (fun x => (suffix.verify x tail).run))).run (st || write)) at hz
    simp only [off, Bool.or_false, beq_iff_eq] at hz
    split at hz
    · rename_i head
      obtain ⟨last, rest⟩ := ih (fun i => ans i.succ) tail _ next hz
      refine ⟨last, fun ok => ?_⟩
      funext i
      refine Fin.cases head.symm (fun i => ?_) i
      exact congrFun (rest ok) i
    · change z ∈ support (pure (none, st || write) : ProbComp (Option PUnit × Bool)) at hz
      rw [mem_support_pure_iff] at hz
      subst z
      exact ⟨next, by simp⟩

/-- Thread the state condition through the game's sequence of attempts. -/
private theorem checks_safe (write : Bool) (n : ℕ)
    (f : Fin n → OracleComp (unifSpec + memory) Bool) (P : Fin n → Bool → Prop)
    (each : ∀ i st, Good write st → ∀ z,
      z ∈ support ((simulateQ (ambientImpl world.impl) (f i)).run st) →
        Good write z.2 ∧ P i z.1)
    (st : Bool) (hs : Good write st) (z : (Fin n → Bool) × Bool)
    (hz : z ∈ support ((simulateQ (ambientImpl world.impl) (Fin.mOfFn n f)).run st)) :
    ∀ i, P i (z.1 i) := by
  induction n generalizing st with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    simp only [Fin.mOfFn_succ, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := hz
    obtain ⟨next, head⟩ := each 0 st hs first hfirst
    have tail := ih (fun i => f i.succ) (fun i => P i.succ) (fun i => each i.succ)
      _ next rest hrest
    intro i
    exact Fin.cases head tail i

private theorem check_safe (write : Bool) (pts : List (batch write).OnlineCheckpoint)
    (claims : OnlineAdversary.Claims (batch write)) (i : Fin claims.L)
    (st : Bool) (hs : Good write st)
    (z : Bool × Bool) (hz : z ∈ support ((simulateQ (ambientImpl world.impl)
      (check (batch write) () pts claims i)).run st)) :
    Good write z.2 ∧ (z.1 = true → ∀ point, pts[claims.target i]? = some point →
      (claims.opening i).1.2 = bit.batch.answer point.cm (claims.opening i).1.1) := by
  unfold OnlineAdversary.check at hz
  split at hz
  · change z ∈ support (pure (false, st) : ProbComp _) at hz
    rw [mem_support_pure_iff] at hz
    subst z
    exact ⟨hs, by simp⟩
  · rename_i point hp
    simp only [JointBinding.decision, Verifier.run_verify_liftAmbient, simulateQ_map,
      ambientImpl, QueryImpl.withUniformCoins, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
      QueryImpl.simulateQ_add_liftComp_right, StateT.run_map, _root_.support_map,
      Set.mem_image] at hz
    obtain ⟨out, hout, rfl⟩ := hz
    have h := batch_safe write point.cm (claims.opening i).1.1 (claims.opening i).1.2
      (claims.opening i).2 st hs out hout
    refine ⟨h.1, fun ok other ho => ?_⟩
    cases Option.some.inj (hp.symm.trans ho)
    exact h.2 ok

private theorem isolated_extractable (write : Bool) (chal : (batch write).ChallengeSampler) :
    (batch write).OnlineExtractability world.init world.impl chal (extract write)
      (fun t _ _ => if t = 0 then 0 else 1) := by
  intro t v n A bounded
  unfold onlineExtractionAdvantage
  dsimp only
  split
  · rename_i ht
    subst t
    let fc := batch write
    have bound := (isQueryBoundP_iff_of_map_eq (p := publicQuerySelector (fun _ => True))
      (n := 0) (play_worldLog fc chal A ())).mp
        ((isQueryBoundP_withQueryLog_iff _ _ _).mpr (bounded ()).1)
    rw [isQueryBoundP_map_iff] at bound
    have setup : fc.setup = pure () := rfl
    erw [runGame_eq, LawfulMonad.pure_bind, onlineExtractionGame, setup,
      LawfulMonad.pure_bind, afterSetup, simulateQ_bind, StateT.run'_bind']
    refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz win => ?_)
    rw [mem_support_bind_iff] at hz
    obtain ⟨⟨⟨claims, log⟩, st⟩, hplay, hz⟩ := hz
    have hst : st = false := unchanged _ bound _ hplay
    subst st
    dsimp only at hz
    erw [simulateQ_bind, StateT.run'_bind', mem_support_bind_iff] at hz
    obtain ⟨⟨verdicts, last⟩, hv, hz⟩ := hz
    dsimp only at hz
    erw [simulateQ_pure, StateT.run'_pure', mem_support_pure_iff] at hz
    subst z
    rcases win with ⟨a, ha, ok, point, hp, bad⟩ | ⟨_, _, drift⟩
    · change a ∈ attempts fc claims verdicts at ha
      rw [attempts, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      let pts := checkpoints fc [] log
      have safe := checks_safe write claims.L (check fc () pts claims)
        (fun j b => b = true → ∀ p, pts[claims.target j]? = some p →
          (claims.opening j).1.2 = bit.batch.answer p.cm (claims.opening j).1.1)
        (check_safe write pts claims) false (.inl rfl) (verdicts, last) hv
      exact bad (safe i ok point hp)
    · exact drift rfl
  · exact prEvent_le_one _

/-- Every accepted writer batch agrees with the publication, even after earlier writes. -/
theorem writer_extractable (chal : (batch true).ChallengeSampler) :
    (batch true).OnlineExtractability world.init world.impl chal (extract true)
      (fun t _ _ => if t = 0 then 0 else 1) :=
  isolated_extractable true chal

/-- With zero prover queries the reader's bit stays false across all attempts. -/
theorem reader_extractable (chal : (batch false).ChallengeSampler) :
    (batch false).OnlineExtractability world.init world.impl chal (extract false)
      (fun t _ _ => if t = 0 then 0 else 1) :=
  isolated_extractable false chal

/-- The writer is read once and the reader twice. Each component check costs one call. -/
def budgets : Budgets sequential
  | .inl _ => ⟨extract true, 1, 1⟩
  | .inr (.inl _) => ⟨extract false, 2, 1⟩
  | .inr (.inr i) => nomatch i

local instance : DecidableEq (OracleNode source) :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ Empty)))

/-- Assign each oracle node a separate label and the rate from its isolated game. -/
def games : ExtractionGames sequential budgets :=
  ExtractionGames.ofNodes sequential budgets (fun _ t _ _ => if t = 0 then 0 else 1)

/-- With one game per oracle node, the total error is zero at prover budget zero. -/
theorem zero_error : games.error 0 = 0 := by
  unfold games
  rw [ExtractionGames.error_ofNodes]
  simp

/-- In the shared world, the compiled verifier accepts the false claim with certainty. -/
example : Pr{let z ← (simulateQ world.impl together).run' false}[z.isSome] = 1 := by
  change Pr{let z ← (pure (some ()) : ProbComp (Option Unit))}[z.isSome] = 1
  simp

/-- The setup, check cost and online extraction clauses of `OnlineExtractable` for both games. -/
def GameFacts : Prop :=
  ∀ j, let b := games.game j
       let a := games.budget j
       b.scheme.fc.setup = pure b.scheme.pp ∧ CheckBound b a.cost ∧
       ∃ inst : ∀ q c, SampleableType
          (challengeSpec plainRoles (b.scheme.fc.sequentialBatch.openProtocolSpec q) c),
         letI := inst
         b.scheme.fc.sequentialBatch.OnlineExtractability world.init world.impl
           (ChallengeSampler.uniform _) a.ext (games.rate j)

private theorem cost (write : Bool) : CheckBound ⟨Bool, bit, bcsScheme write⟩ 1 := by
  intro q pp cm ans tr
  exact ⟨Nat.le_refl 1, fun _ => Nat.le_refl 1⟩

/-- Both oracle schemes satisfy all requirements except possibly stability. -/
theorem game_facts : GameFacts := by
  rintro (⟨⟩ | ⟨⟩ | i)
  · refine ⟨rfl, cost true, batchSampleable (scheme true) (fun _ c => c.val.elim), ?_⟩
    exact writer_extractable _
  · refine ⟨rfl, cost false, batchSampleable (scheme false) (fun _ c => c.val.elim), ?_⟩
    exact reader_extractable _
  · exact i.elim

/-- Only stability remains to establish `OnlineExtractable` for these games. -/
theorem onlineExtractable_iff : OnlineExtractable sequential budgets world games ↔
    ∀ j, Stable world (games.game j) := by
  refine ⟨fun h j => (h j).2.1, fun h j => ?_⟩
  obtain ⟨setup, bound, online⟩ := game_facts j
  exact ⟨setup, h j, bound, online⟩

/-- The verifier issues the same three reads even when the replies are inconsistent. -/
private theorem reads : ReadBound sequential budgets unequal := by
  rintro x ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ result log h
  simp only [unequal, OptionT.run_mk, withQueryLog_bind, withQueryLog_query, withQueryLog_pure,
    mem_support_bind_iff, mem_support_pure_iff, LawfulApplicative.map_pure,
    _root_.support_map, Set.mem_image] at h
  obtain ⟨_, ⟨a, _, rfl⟩, _, ⟨_, ⟨b, _, rfl⟩, _, ⟨_, ⟨c, _, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
  have eq := congrArg Prod.snd h
  dsimp only at eq
  subst log
  exact ⟨le_rfl, le_rfl, trivial⟩

local instance sourceSampleable (c : ChallengeNode oracleRoles source) :
    SampleableType (challengeSpec oracleRoles source c) := by
  rcases c with ⟨_ | ⟨_, _ | ⟨_, i⟩⟩, h⟩
  · contradiction
  · contradiction
  · exact i.elim

local instance (c : ChallengeNode plainRoles (protocol sequential)) :
    SampleableType (challengeSpec plainRoles (protocol sequential) c) :=
  protocolSampleable sequential sourceSampleable (fun
    | .inl _ => fun _ i => i.val.elim
    | .inr (.inl _) => fun _ i => i.val.elim
    | .inr (.inr i) => nomatch i) c

open MeasureTheory

/-- The source verifier rejects every prover on the unique false input. -/
private theorem source_sound :
    unequal.nonAdaptiveSoundness ∅ {y | y.1 ∈ (Set.univ : Set Unit)} 0 := by
  refine (unequal.nonAdaptiveSoundness_iff (.fresh _) _ _ _).mpr ?_
  rintro O ⟨⟨⟩, ⟨⟩⟩ _ prover
  let : MeasurableSpace (Outcome oracleRoles source O (Unit × Unit)) := ⊤
  refine le_of_eq (evalDist.apply_eq_zero_of_disjoint_support _
    MeasurableSpace.measurableSet_top ?_)
  rintro z hz ⟨y, hy, _⟩
  have h := StatefulOracle.support_experiment_subset _ _ hz
  rw [OracleVerifier.run_eq, mem_support_bind_iff] at h
  obtain ⟨⟨⟨a, b, ⟨⟩⟩, out, _⟩, _, h⟩ := h
  rw [mem_support_pure_iff] at h
  subst z
  cases b <;> contradiction

private abbrev Out (_ : Transcript (protocol sequential)) := Unit

/-- Publish two false bits and claim inconsistent answers about the second. -/
private def player : AdaptiveProver memory (Unit × Unit) (protocol sequential) Out :=
  .ofProverStrategy ⟨((), ()), pure ⟨false, pure ⟨false,
    pure ⟨(⟨[false], fun _ => false⟩, lie, ()), pure ()⟩⟩⟩⟩

private theorem play : player.program = pure (((), ()), ⟨wire, ()⟩) := by rfl

private abbrev Result := (Unit × Unit) × Outcome plainRoles (protocol sequential) Out Unit

private def trial : ProbComp Result :=
  (world.prod (.fresh _)).experiment ((verifier sequential unequal).adaptiveRun player)

private theorem deterministic : trial = pure (((), ()), ⟨wire, (), some ()⟩) := by
  unfold trial
  rw [Verifier.adaptiveRun_eq_program _ player (SubSpec.identity memory), play,
    LawfulMonad.pure_bind]
  rfl

/-- A zero-query prover wins the compiled soundness game with probability one. -/
private theorem compiled_failure :
    ¬ (verifier sequential unequal).boundedSoundness world (fun _ => True)
      ∅ Set.univ 0 (0 + games.error 0) := by
  intro sound
  let adv : BoundedAdaptiveProver memory (Unit × Unit) (protocol sequential) Out
      (fun _ => True) 0 := ⟨player, by rw [play]; exact isQueryBoundP_pure _ _ _⟩
  let : MeasurableSpace Result := ⊤
  let fail := fun z : Result =>
    z.1 ∉ (∅ : Set (Unit × Unit)) ∧ ∃ y, z.2.2.2 = some y ∧ y ∈ (Set.univ : Set Unit)
  have h : 𝒟[trial] {z | fail z} ≤ 0 + games.error 0 := sound Out adv
  rw [← prEvent_eq_evalDist_of_discrete, deterministic, zero_error, add_zero,
    prEvent_eq_one_of_forall_mem_support] at h
  · exact one_ne_zero (le_antisymm h bot_le)
  · intro z hz
    rw [mem_support_pure_iff] at hz
    subst z
    exact ⟨Set.notMem_empty _, (), rfl, Set.mem_univ _⟩

/-- At zero prover cost, the source and read bounds hold, as do the bounds for each
commitment scheme in isolation. The reader fails stability, and the compiled argument
violates the predicted zero soundness bound. -/
theorem counterexample :
    unequal.nonAdaptiveSoundness ∅ {y | y.1 ∈ (Set.univ : Set Unit)} 0 ∧
    ReadBound sequential budgets unequal ∧ GameFacts ∧ games.error 0 = 0 ∧
    ¬ Stable world (games.game (.inr (.inl ()))) ∧
    ¬ (verifier sequential unequal).boundedSoundness world (fun _ => True)
      ∅ Set.univ 0 (0 + games.error 0) :=
  ⟨source_sound, reads, game_facts, zero_error, unstable, compiled_failure⟩

end Interactive.BCS.Tests.Mutable
