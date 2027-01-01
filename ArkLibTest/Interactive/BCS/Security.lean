/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.BCS.KnowledgeSoundness
import ArkLib.Interactive.BCS.Stability

/-!
# Adaptive security of a compiled one-bit IOP

## Main definitions

* `source` sends one bit as an oracle message.
* `experiment` runs the honest compiled prover and then the supplied extractor.

## Main statements

The input `some b` has witness `b`. The verifier compares the oracle message with the input
and returns the bit. The output witness must be its complement. The input `none` is false.

We instantiate the general and clear forms of `bcs_boundedSoundness` and
`bcs_boundedKnowledgeSoundness` from #1876. The failure experiment checks that a missing
extractor matters when a decoder supplies a valid witness.

## Implementation notes

Clear openings send no messages. Every batch protocol therefore reduces to the empty
protocol, even when a malicious prover chooses the list of queries.

## References

* [ChiesaYogev2024, Theorem 24.3.1 and Lemma 24.3.2]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.BCS.SecurityTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open FunctionalCommitment

local notation "envSpec" => ([]ₒ : OracleSpec PEmpty)
local notation "Input" => Option Bool × Unit

private def world : StatefulOracle unifSpec envSpec := .ofStateless ⟨fun q => q.elim⟩

private abbrev bit : OracleInterface Bool where
  Query := Unit
  spec := Unit →ₒ Bool
  answer b _ := b

private abbrev p : OracleProtocolSpec := .oracle Bool bit .done

private def V : OracleVerifier p (Option Bool) Bool .empty .empty where
  verify x v := match v with
    | ⟨(), ⟨⟩⟩ =>
      let spec := (pathBundle .empty p ⟨(), ⟨⟩⟩).spec
      OptionT.mk do
        let b ← (liftM (spec.query (.inr (.inl ()))) : OracleComp spec Bool)
        return if x = some b then some b else none
  outputMap _ _ := OracleMap.toEmpty _

private def source : OracleReduction p (Option Bool) .empty Bool Bool .empty Bool where
  prover _ _ b := pure ⟨b, pure ((b, ()), !b)⟩
  verifier := V

private abbrev eqs : Comparisons p :=
  (inferInstanceAs (DecidableEq Unit), fun _ => inferInstanceAs (DecidableEq Bool), ())
private abbrev s : Schemes envSpec p := clearSchemes envSpec eqs
private abbrev q := protocol s
local instance (u : bit.Query) : DecidableEq (bit.spec u) := inferInstanceAs (DecidableEq Bool)
private abbrev fc := clear (ambient := envSpec) bit
private abbrev bitScheme := oracleScheme s (.inl ())

/-- Charge the single query even though the clear verifier never calls the world. -/
private def budgets : Budgets s
  | .inl _ => ⟨⟨fun _ cm _ => cm⟩, 1, 0⟩
  | .inr i => nomatch i

/-- The only commitment has one game with zero error at every budget. -/
private def games : ExtractionGames s budgets where
  J := Unit
  eqJ := inferInstance
  label _ := ()
  unique := by rintro ⟨⟨⟩, ⟨⟩⟩; exact List.nodup_singleton ()
  game _ := bitScheme
  budget _ := budgets (.inl ())
  same := by
    rintro (⟨⟩ | i)
    · rfl
    · exact i.elim
  rate _ _ _ _ := 0

private theorem batch_done (qs : List Unit) :
    fc.sequentialBatch.openProtocolSpec qs = ProtocolSpec.done := by
  induction qs with
  | nil => rfl
  | cons _ _ ih => exact ih

local instance sourceSampleable (c : ChallengeNode oracleRoles p) : SampleableType
    (challengeSpec oracleRoles p c) := by
  rcases c with ⟨_ | ⟨_, i⟩, h⟩
  · contradiction
  · exact i.elim

/-- No choice of claims introduces a challenge in the opening phase for clear commitments. -/
example (c : ChallengeNode plainRoles q) : False := by
  rcases c with ⟨_ | ⟨_, _ | ⟨⟨⟨qs, _⟩, _⟩, i⟩⟩, h⟩
  · contradiction
  · contradiction
  · change Node ((fc.sequentialBatch.openProtocolSpec qs).append fun _ => ProtocolSpec.done) at i
    rw [batch_done] at i
    exact i.elim

local instance (c : ChallengeNode plainRoles q) : SampleableType
    (challengeSpec plainRoles q c) :=
  protocolSampleable s sourceSampleable (fun
    | .inl _ => fun _ i => i.val.elim
    | .inr i => nomatch i) c

private theorem extractable : OnlineExtractable s budgets world games := by
  intro j
  have free : CheckBound (games.game j) 0 := by
    intro query pp cm ans tr
    exact isQueryBoundP_pure _ _ _
  refine ⟨rfl, stable_of_queryFree world free, free, ?_⟩
  have inst : ∀ qs c, SampleableType
      (challengeSpec plainRoles (fc.sequentialBatch.openProtocolSpec qs) c) :=
    batchSampleable fc (fun _ i => i.val.elim)
  exact ⟨inst, clear_batch_extractable world bit (ChallengeSampler.uniform _)⟩

/-- Even an inconsistent reply gives a log with exactly one read. -/
private theorem readBound : ReadBound s budgets V := by
  rintro x ⟨⟨⟩, ⟨⟩⟩ result log h
  simp only [V, OptionT.run_mk, withQueryLog_bind, withQueryLog_query, withQueryLog_pure,
    mem_support_bind_iff, mem_support_pure_iff, LawfulApplicative.map_pure] at h
  obtain ⟨_, ⟨b, _, rfl⟩, h⟩ := h
  have eq := congrArg Prod.snd h
  dsimp at eq
  subst log
  exact ⟨le_rfl, trivial⟩

private def language : Set Input := {x | x.1.isSome}
private def relation : Set (Input × Bool) := {z | z.1.1 = some z.2}
private def output : Set (Bool × Bool) := {z | z.2 = !z.1}
private abbrev O (_ : Transcript q) := Bool × Bool

private def decoder (_ : Input) : Extractor.OutputDecoder (roles := plainRoles)
    (ProverOut := O) Bool Bool where
  claim _ out := some out.1
  witness := Extractor.OutputReader.ofPair (Claim := fun _ => Bool)

/-- Read the bit directly from the source transcript. -/
private def extract : Extractor.OracleStraightLine p Input Bool Bool :=
  fun _ tr _ => pure tr.1

/-- The verifier rejects the false input regardless of the sent bit. -/
private theorem sourceSound :
    V.nonAdaptiveSoundness language {y | y.1 ∈ ({true} : Set Bool)} 0 := by
  refine (V.nonAdaptiveSoundness_iff (.fresh _) _ _ _).mpr ?_
  rintro O' ⟨_ | b, u⟩ hx prover
  · let : MeasurableSpace (Outcome oracleRoles p O' (Bool × Unit)) := ⊤
    refine le_of_eq (evalDist.apply_eq_zero_of_disjoint_support _
      MeasurableSpace.measurableSet_top ?_)
    rintro z hz ⟨y, hy, _⟩
    have h := StatefulOracle.support_experiment_subset _ _ hz
    rw [OracleVerifier.run_eq, mem_support_bind_iff] at h
    obtain ⟨⟨⟨b, ⟨⟩⟩, out, _⟩, _, h⟩ := h
    rw [mem_support_pure_iff] at h
    subst z
    cases b <;> contradiction
  · exact (hx rfl).elim

/-- Acceptance forces the sent bit to be the witness for the input statement. -/
private theorem sourceKnowledge : V.nonAdaptiveKnowledgeSoundnessWithExtractor relation
    {z | (z.1.1, z.2) ∈ output} (sourceDecoder p decoder) extract 0 := by
  unfold OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractorUsing
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff]
  simp only [OracleVerifier.nonAdaptiveStraightLine, OracleVerifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  intro x prover
  refine ⟨V.nonAdaptiveStraightLine_marginal Bool (.fresh _) _ extract x prover, le_rfl, ?_⟩
  let : MeasurableSpace (Outcome oracleRoles p (fun _ => Record Input q O) (Bool × Unit) ×
    Option Bool) := ⊤
  refine le_of_eq (evalDist.apply_eq_zero_of_disjoint_support _
    MeasurableSpace.measurableSet_top ?_)
  rintro z hz ⟨⟨y, hy, _⟩, hbad⟩
  have h := StatefulOracle.support_experiment_subset _ _ hz
  rw [OracleVerifier.extractionGame, mem_support_bind_iff] at h
  obtain ⟨⟨tr, out, dec⟩, hrun, h⟩ := h
  rw [_root_.support_map] at h
  obtain ⟨w, hw, rfl⟩ := h
  change dec = some y at hy
  subst dec
  change w ∈ support (pure (some tr.1) :
    OracleComp (unifSpec + challengeSpec oracleRoles p) (Option Bool)) at hw
  rw [mem_support_pure_iff] at hw
  subst w
  apply hbad tr.1 rfl
  rw [OracleVerifier.run_eq, mem_support_bind_iff] at hrun
  obtain ⟨⟨t, o, _⟩, _, h⟩ := hrun
  rw [mem_support_pure_iff] at h
  have ht := congrArg Sigma.fst h
  change tr = t at ht
  subst t
  have hdec := congrArg (fun z => z.2.2) h
  obtain ⟨b, ⟨⟩⟩ := tr
  change some y = (if x.1 = some b then some b else none).map (fun a => (a, ())) at hdec
  by_cases hb : x.1 = some b
  · exact hb
  · simp [hb] at hdec

private abbrev compiled := compile s source

private abbrev argExtract := bcsExtractor s (clearExtractors envSpec eqs) extract

private theorem error_zero (t : ℕ) : games.error t = 0 := by
  unfold ExtractionGames.error
  exact tsum_zero

/-- `bcs_boundedSoundness` applies with one label, one read and zero verification queries. -/
example (t : ℕ) : compiled.verifier.boundedSoundness world (fun _ => True) language
    {true} t 0 := by
  have h := bcs_boundedSoundness world V language {true} 0 t s budgets games sourceSound
    readBound extractable
  rw [error_zero, add_zero] at h
  exact h

/-- The clear specialization needs neither extraction games nor a read bound. -/
example (t : ℕ) : compiled.verifier.boundedSoundness world (fun _ => True) language
    {true} t 0 :=
  bcs_boundedSoundness_clear world V language {true} 0 t eqs sourceSound

/-- `bcs_boundedKnowledgeSoundness` uses the extractor from the same extraction game. -/
example (t : ℕ) : compiled.verifier.boundedKnowledgeSoundnessWithExtractor world
    (fun _ => True) relation output t decoder (bcsExtractor s budgets.extractors extract) 0 := by
  have h := bcs_boundedKnowledgeSoundness world V relation output 0 t extract s budgets games
    decoder sourceKnowledge readBound extractable
  rw [error_zero, add_zero] at h
  exact h

/-- Clear extraction of the bit preserves the zero source error. -/
example (t : ℕ) : compiled.verifier.boundedKnowledgeSoundnessWithExtractor world
    (fun _ => True) relation output t decoder argExtract 0 :=
  bcs_boundedKnowledgeSoundness_clear world V relation output 0 t extract eqs decoder
    sourceKnowledge

private abbrev Obs := Outcome plainRoles q O Bool
private abbrev Result := Input × Obs × Option Bool

private def honest (x : Option Bool) (b : Bool) : AdaptiveProver envSpec Input q O :=
  .ofProverStrategy ⟨(x, ()), compiled.prover (x, ()) b⟩

private def oracle := world.prod (.fresh (challengeSpec plainRoles q))

private def experiment (x : Option Bool) (b : Bool)
    (D : Input → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) Bool Bool)
    (E : Extractor.StraightLine envSpec q Input Bool Bool) : ProbComp Result :=
  oracle.experiment (compiled.verifier.adaptiveExtractionGame
    (fun input => (D input).witness) E (honest x b))

/-- Reject a run if it unexpectedly asks for coins. -/
private def asPure {X : Type} : ProbComp X → Option X
  | .pure x => some x
  | .liftBind _ _ => none

private def summary (x : Option Bool) (b : Bool) :
    Option ((Bool × Bool) × Option Bool × Option Bool) :=
  (asPure (experiment x b decoder argExtract)).map fun z =>
    (z.2.1.2.1, z.2.1.2.2, z.2.2)

/--
info: [some ((false, true), some false, some false), some ((true, false), some true, some true),
  some ((true, false), none, none), some ((true, false), none, none)]
-/
#guard_msgs (whitespace := lax) in
#eval [summary (some false) false, summary (some true) true, summary none true,
  summary (some false) true]

/-- Both accepting records contain the statement, its complement, the matching verdict
and the bit that the extractor recovered from the commitment. -/
example (b : Bool) : summary (some b) b = some ((b, !b), some b, some b) := by
  cases b <;> rfl

/-- A false input fails verification. A swapped input witness also causes rejection. -/
example (b : Bool) : summary none b = some ((b, !b), none, none) ∧
    summary (some (!b)) b = some ((b, !b), none, none) := by
  cases b <;> exact ⟨rfl, rfl⟩

private def badExtractor : Extractor.OracleStraightLine p Input Bool Bool :=
  fun _ _ _ => OptionT.mk (pure none)

private abbrev badCompiled := bcsExtractor s (clearExtractors envSpec eqs) badExtractor

private def never (x : Input) := { decoder x with witness := fun _ _ _ => (none : Option Bool) }

private def failure (D : Input → Extractor.OutputDecoder (roles := plainRoles)
    (ProverOut := O) Bool Bool) (z : Result) : Prop :=
  (D z.1).judgement.valid output z.2.1 ∧ ∀ w ∈ z.2.2, (z.1, w) ∉ relation

private def obs (b : Bool) : Obs :=
  ⟨⟨b, ⟨(⟨[()], fun _ => b⟩, ()), ⟨⟩⟩⟩, (b, !b), some b⟩

/-- The accepted record satisfies the decoder's output relation. -/
example (b : Bool) : (decoder (some b, ())).judgement.valid output (obs b) :=
  ⟨b, rfl, !b, rfl, rfl⟩

/-- Replacing the decoded witness by the other bit breaks the output relation. -/
example (b : Bool) :
    ¬ (decoder (some b, ())).judgement.valid output ⟨(obs b).1, (b, b), some b⟩ := by
  rintro ⟨y, h, w, hw, hr⟩
  change some b = some y at h
  change some b = some w at hw
  cases h
  cases hw
  cases b <;> contradiction

local instance : MeasurableSpace Result := ⊤

/-- Extraction fails with probability one when the source extractor returns nothing. -/
example (b : Bool) :
    𝒟[experiment (some b) b decoder badCompiled] {z | failure decoder z} = 1 := by
  have h : experiment (some b) b decoder badCompiled = pure ((some b, ()), obs b, none) := by
    cases b <;> rfl
  rw [h, evalDist_pure]
  exact Measure.dirac_apply_of_mem ⟨⟨b, rfl, !b, rfl, rfl⟩, by simp⟩

/-- The same extractor escapes the failure event vacuously when no output is decoded. -/
example (b : Bool) :
    𝒟[experiment (some b) b never badCompiled] {z | failure never z} = 0 := by
  have empty : {z | failure never z} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨⟨y, hy, w, hw, _⟩, _⟩
    change (none : Option Bool) = some w at hw
    contradiction
  rw [empty, measure_empty]

end Interactive.BCS.SecurityTests
