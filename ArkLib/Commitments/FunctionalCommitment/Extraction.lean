/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.JointBinding
public import VCVio.EvalDist.IndepProduct

/-!
# Online extraction for functional commitments

The interactive BCS reduction needs data as soon as the prover sends a commitment. A
straight-line knowledge extractor can instead see the prover's entire query log. This game
bounds the probability of a wrong answer to an accepted opening or a change in the extracted
data, even for an unopened commitment.

* `OnlineExtractor` is a deterministic function of the public parameters, commitment and
  cumulative world log. It can neither sample coins nor query the world.
* `onlineExtractionGame` runs a program that publishes commitments through a separate oracle.
  The program chooses when to stop publishing. It returns one prover for a chain of openings,
  so a later claim can depend on earlier challenges. The verifier checks each claim separately
  after the chain. Its queries never enter the extractor's log.
* `OnlineExtractability` bounds the probability of `Wins` by `κ queries verification commitments`.
  The first two budgets count world queries by the adversary and the verifier separately, as in
  VCVio's `rom_bound_closed`. The third counts publications. Setup and private coins are free.

## Relation to Merkle extraction

Chiesa and Yogev [ChiesaYogev2024, §18.5] accumulate log segments at commitment time.
Here the extractor reads the corresponding prefix directly. This works for VCVio's Merkle
extractor because it reconstructs its state from the query history. The log alone cannot tell
how many commitments the adversary published between queries.

For the reduction in Lemma 24.3.2 we need the answers to agree, without recovering
authentication paths. As in VCVio's
`MerkleTreeMultiExtractability.extractabilityInner`, we retain every checkpoint and stop logging
before honest verification. We allow a variable number of publications and interactive claims
against indices in one list. The terminal log includes all opening interactions. Equality of
online extractions for equal commitments follows from the absence of `ExtractionDrift`, since
both can be evaluated on that same terminal log.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* VCVio PR #1670, `MerkleTree/MultiExtractability/Game.lean` and `MoveBound.lean`.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction
open scoped ENNReal

namespace FunctionalCommitment

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} {I : OracleInterface Data}
variable (FC : FunctionalCommitment ambient Data I)

/-- A deterministic extractor reads the world log available at publication or at the end of
the adversary's run. This interface fits extractors that can reconstruct the state they need
from the query history, such as VCVio's Merkle extractor. -/
structure OnlineExtractor where
  /-- Recover the committed data without making any further queries. -/
  extract : FC.PP → FC.Cm → QueryLog ambient → Data

/-- The adversary fixes the targets before interaction, but sends the claims during the chain. -/
structure OnlineOpenings where
  /-- Number of openings, possibly zero. -/
  L : ℕ
  /-- Zero-based publication index for each opening. Indices may repeat. -/
  target : Fin L → ℕ
  /-- One strategy for the entire chain, including its terminal action. -/
  prover : ProverStrategy (unifSpec + ambient) (FC.chainProtocolSpec L) (fun _ => PUnit)

/-- A query to the last slot publishes a commitment and returns the unique acknowledgement. -/
abbrev OnlineAdversary :=
  FC.PP → OracleComp (unifSpec + ambient + (FC.Cm →ₒ Unit)) FC.OnlineOpenings

/-- The public commitment and the adversary's cumulative world log when it was published. -/
structure OnlineCheckpoint where
  /-- Commitment sent through the publication oracle. -/
  cm : FC.Cm
  /-- World queries and replies preceding this publication, in order. -/
  log : QueryLog ambient

/-- The observable parts of one opening after the honest verifier has decided. -/
structure OnlineAttempt (I : OracleInterface Data) where
  /-- Index of the intended commitment in publication order. -/
  target : ℕ
  /-- Query and claimed response, as sent by the prover. -/
  claim : (q : I.Query) × I.spec q
  /-- The verifier's verdict, always false if the index is out of range. -/
  accepted : Bool

/-- One run of the game. The transcript retains enough information to evaluate any extractor
after the run, without giving the adversary access to its outputs. -/
structure OnlineExtractionTranscript where
  /-- Public parameters sampled before logging begins. -/
  pp : FC.PP
  /-- All publications, including repetitions, in chronological order. -/
  checkpoints : List FC.OnlineCheckpoint
  /-- The adversary's world log through the end of the opening chain. -/
  finalLog : QueryLog ambient
  /-- Opening claims with individual verdicts in chain order. -/
  openings : List (OnlineAttempt I)

namespace OnlineAdversary

/-- The claims and interaction transcripts available before any verification. -/
structure Claims where
  /-- Length of the completed chain. -/
  L : ℕ
  /-- The original target of each claim. -/
  target : Fin L → ℕ
  /-- The opening prover's claims and the corresponding transcripts. -/
  opening : Fin L → JointBinding.Opening FC

/-- Run both adversarial phases. The opening prover and sampler have no access to the
publication slot. The sampler uses only private coins. -/
def play (chal : FC.ChallengeSampler) (A : FC.OnlineAdversary) (pp : FC.PP) :
    OracleComp (unifSpec + ambient + (FC.Cm →ₒ Unit)) (Claims FC) := do
  let plan ← A pp
  let openings ← liftCompLeft (JointBinding.collect FC chal plan.L plan.prover)
  return ⟨plan.L, plan.target, openings⟩

/-- Forward private and world queries unchanged and acknowledge every publication.
Logging the source program retains the publication positions even though the handler makes
no query for a publication. -/
def publishImpl :
    QueryImpl (unifSpec + ambient + (FC.Cm →ₒ Unit)) (OracleComp (unifSpec + ambient)) where
  toFun
  | .inl q => liftM ((unifSpec + ambient).query q)
  | .inr _ => pure ()

/-- Scan the chronological log, accumulating world entries in reverse order. At a publication
the reversed accumulator gives the exact chronological prefix for that commitment. -/
def checkpoints : QueryLog ambient → QueryLog (unifSpec + ambient + (FC.Cm →ₒ Unit)) →
    List FC.OnlineCheckpoint
  | _, [] => []
  | seen, ⟨.inl (.inl _), _⟩ :: rest => checkpoints seen rest
  | seen, ⟨.inl (.inr q), reply⟩ :: rest => checkpoints (⟨q, reply⟩ :: seen) rest
  | seen, ⟨.inr cm, _⟩ :: rest => ⟨cm, seen.reverse⟩ :: checkpoints seen rest

/-- Every checkpoint records an initial segment of the complete world log. -/
theorem checkpoint_prefix (seen : QueryLog ambient)
    (log : QueryLog (unifSpec + ambient + (FC.Cm →ₒ Unit))) (point : FC.OnlineCheckpoint)
    (h : point ∈ checkpoints FC seen log) :
    List.IsPrefix point.log (seen.reverse ++ log.fst.snd) := by
  induction log generalizing seen with
  | nil => simp [checkpoints] at h
  | cons entry rest ih =>
    rcases entry with ⟨(coin | world) | cm, reply⟩
    · exact ih seen h
    · have htail := ih (⟨world, reply⟩ :: seen) h
      rw [List.reverse_cons, List.append_assoc] at htail
      exact htail
    · rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨_, rfl⟩
      · exact ih seen htail

/-- Running the adversary with a publication handler and then logging the world gives exactly
the same claims and world log as projecting the game's source log. A reduction can therefore
log its own run of `play` without retaining publication or private-coin entries. -/
theorem play_worldLog (chal : FC.ChallengeSampler) (A : FC.OnlineAdversary) (pp : FC.PP) :
    (fun z => (z.1, z.2.snd)) <$>
        (simulateQ (publishImpl FC) (play FC chal A pp)).withQueryLog =
      (fun z => (z.1, z.2.fst.snd)) <$>
        simulateQ (publishImpl FC) (play FC chal A pp).withQueryLog := by
  rw [← simulateQ_map]
  apply withQueryLog_simulateQ_project (publishImpl FC) (fun log => log.fst.snd)
    QueryLog.snd rfl rfl (by intros; simp) QueryLog.snd_append
  intro query
  rcases query with (coin | world) | cm <;>
    simp [publishImpl, withQueryLog_query, QueryLog.fst, QueryLog.snd]

/-- Decide one claim against its indexed commitment. A missing commitment gives a rejection
without running any verifier. -/
def check (pp : FC.PP) (points : List FC.OnlineCheckpoint) (claims : Claims FC)
    (i : Fin claims.L) : OracleComp (unifSpec + ambient) Bool :=
  match points[claims.target i]? with
  | none => pure false
  | some point => JointBinding.decision FC pp point.cm (claims.opening i)

/-- Attach each computed verdict to the claim and target at the same position. -/
def attempts (claims : Claims FC) (verdicts : Fin claims.L → Bool) : List (OnlineAttempt I) :=
  List.ofFn fun i => ⟨claims.target i, (claims.opening i).1, verdicts i⟩

/-- Run the adversary and the verifier in the same world after setup. Logging ends before
the first decision, where the verifier's separate query budget starts. -/
def afterSetup (chal : FC.ChallengeSampler) (A : FC.OnlineAdversary) (pp : FC.PP) :
    OracleComp (unifSpec + ambient) FC.OnlineExtractionTranscript := do
  let result ← simulateQ (publishImpl FC) (play FC chal A pp).withQueryLog
  let points := checkpoints FC [] result.2
  let verdicts ← Fin.mOfFn result.1.L (check FC pp points result.1)
  return ⟨pp, points, result.2.fst.snd, attempts FC result.1 verdicts⟩

variable {FC}

/-- For every public parameter, bound the adversary's world queries through the opening
chain, the verifier's world queries on every supported run, and the number of publications.
The verifier checks precisely the claims and checkpoints from that run. Private coins are free. -/
def Bounded (chal : FC.ChallengeSampler) (A : FC.OnlineAdversary)
    (queries verification commitments : ℕ) : Prop :=
  ∀ pp, IsQueryBoundP (simulateQ (publishImpl FC) (play FC chal A pp))
      (publicQuerySelector (fun _ => True)) queries ∧
    (∀ claims log, (claims, log) ∈ support
        (simulateQ (publishImpl FC) (play FC chal A pp).withQueryLog) →
      IsQueryBoundP (Fin.mOfFn claims.L (check FC pp (checkpoints FC [] log) claims))
        (publicQuerySelector (fun _ => True)) verification) ∧
    IsQueryBoundP (A pp) (publicQuerySelector (fun _ => True)) commitments

/-- The two world-query budgets add to a bound for the whole game after setup. Logging
preserves the adversary's cost, and the checks need a bound only on reachable outputs. -/
theorem Bounded.afterSetup_isQueryBoundP {chal : FC.ChallengeSampler} {A : FC.OnlineAdversary}
    {queries verification commitments : ℕ} (h : Bounded chal A queries verification commitments)
    (pp : FC.PP) :
    IsQueryBoundP (afterSetup FC chal A pp) (publicQuerySelector (fun _ => True))
      (queries + verification) := by
  obtain ⟨hplay, hchecks, -⟩ := h pp
  have hlogged := (isQueryBoundP_iff_of_map_eq (p := publicQuerySelector (fun _ => True))
    (n := queries) (play_worldLog FC chal A pp)).mp
      ((isQueryBoundP_withQueryLog_iff _ _ _).mpr hplay)
  rw [isQueryBoundP_map_iff] at hlogged
  unfold afterSetup
  refine isQueryBoundP_bind hlogged fun ⟨claims, log⟩ hrun => ?_
  exact isQueryBoundP_bind (m := 0) (hchecks claims log hrun) fun _ _ =>
    isQueryBoundP_pure _ _ _

end OnlineAdversary

/-- Sample public parameters, let the adversary publish commitments and interact, then check
all openings. No extractor participates in the experiment. -/
def onlineExtractionGame (chal : FC.ChallengeSampler) (A : FC.OnlineAdversary) :
    OracleComp (unifSpec + ambient) FC.OnlineExtractionTranscript :=
  FC.setup >>= OnlineAdversary.afterSetup FC chal A

section Events

variable {FC}

/-- Some accepted claim against a published commitment differs from the answer obtained by
extracting at publication. An invalid index cannot witness this event. -/
def OpeningDisagreement (E : FC.OnlineExtractor) (z : FC.OnlineExtractionTranscript) : Prop :=
  ∃ attempt ∈ z.openings, attempt.accepted = true ∧
    ∃ point, z.checkpoints[attempt.target]? = some point ∧
      attempt.claim.2 ≠ I.answer (E.extract z.pp point.cm point.log) attempt.claim.1

/-- Reading the final log changes the extracted data for some publication. -/
def ExtractionDrift (E : FC.OnlineExtractor) (z : FC.OnlineExtractionTranscript) : Prop :=
  ∃ point ∈ z.checkpoints, E.extract z.pp point.cm point.log ≠ E.extract z.pp point.cm z.finalLog

/-- The adversary wins by an accepted disagreement or by a change in extracted data. -/
def Wins (E : FC.OnlineExtractor) (z : FC.OnlineExtractionTranscript) : Prop :=
  OpeningDisagreement E z ∨ ExtractionDrift E z

/-- Outside drift, every occurrence of the same commitment extracts to the same data, even
if the intervening world queries changed the log. -/
theorem extract_eq_of_not_extractionDrift {E : FC.OnlineExtractor}
    {z : FC.OnlineExtractionTranscript} (stable : ¬ ExtractionDrift E z)
    {first second : FC.OnlineCheckpoint} (hfirst : first ∈ z.checkpoints)
    (hsecond : second ∈ z.checkpoints) (same : first.cm = second.cm) :
    E.extract z.pp first.cm first.log = E.extract z.pp second.cm second.log := by
  have agrees : ∀ point ∈ z.checkpoints,
      E.extract z.pp point.cm point.log = E.extract z.pp point.cm z.finalLog :=
    fun point h => Classical.byContradiction fun hne => stable ⟨point, h, hne⟩
  rw [agrees first hfirst, agrees second hsecond, same]

end Events

section Support

open OnlineAdversary

variable {FC} {chal : FC.ChallengeSampler} {A : FC.OnlineAdversary}
  {z : FC.OnlineExtractionTranscript}

/-- A supported transcript has a single adversary run that accounts for all checkpoints,
the final world log and all opening claims. Its verdicts come from the subsequent checks. -/
theorem onlineExtractionGame_support (hz : z ∈ support (FC.onlineExtractionGame chal A)) :
    z.pp ∈ support FC.setup ∧
    ∃ claims log, (claims, log) ∈ support
        (simulateQ (publishImpl FC) (play FC chal A z.pp).withQueryLog) ∧
      z.checkpoints = checkpoints FC [] log ∧ z.finalLog = log.fst.snd ∧
      ∃ verdicts ∈ support (Fin.mOfFn claims.L (check FC z.pp z.checkpoints claims)),
        z.openings = attempts FC claims verdicts := by
  simp only [onlineExtractionGame, afterSetup, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨pp, hpp, ⟨claims, log⟩, hplay, verdicts, hchecks, rfl⟩ := hz
  exact ⟨hpp, claims, log, hplay, rfl, rfl, verdicts, hchecks, rfl⟩

/-- Each publication log is a prefix of the final log, which occurs with the same claims
when a reduction logs the handled adversary directly. The witness also identifies the
verdicts that turned those claims into the observed attempts. -/
theorem onlineExtractionGame_logs (hz : z ∈ support (FC.onlineExtractionGame chal A)) :
    (∀ point ∈ z.checkpoints, List.IsPrefix point.log z.finalLog) ∧
    ∃ claims : Claims FC, (claims, z.finalLog) ∈ support
        ((fun out => (out.1, out.2.snd)) <$>
          (simulateQ (publishImpl FC) (play FC chal A z.pp)).withQueryLog) ∧
      ∃ verdicts ∈ support (Fin.mOfFn claims.L (check FC z.pp z.checkpoints claims)),
        z.openings = attempts FC claims verdicts := by
  obtain ⟨-, claims, log, hplay, hpoints, hfinal, hchecks⟩ := onlineExtractionGame_support hz
  refine ⟨?_, claims, ?_, hchecks⟩
  · intro point hpoint
    rw [hpoints] at hpoint
    rw [hfinal]
    exact checkpoint_prefix FC [] log point hpoint
  · rw [play_worldLog, support_map, hfinal]
    exact ⟨(claims, log), hplay, rfl⟩

/-- An opening disagreement in a supported outcome witnesses an actual accepting decision
of the backend on a claim that contradicts the extracted data. -/
theorem exists_accepted_opening_of_mem_support {E : FC.OnlineExtractor}
    (hz : z ∈ support (FC.onlineExtractionGame chal A)) (h : OpeningDisagreement E z) :
    ∃ (cm : FC.Cm) (log : QueryLog ambient) (opening : JointBinding.Opening FC),
      true ∈ support (JointBinding.decision FC z.pp cm opening) ∧
      opening.1.2 ≠ I.answer (E.extract z.pp cm log) opening.1.1 := by
  obtain ⟨-, claims, _, -, -, -, verdicts, hchecks, hattempts⟩ := onlineExtractionGame_support hz
  obtain ⟨attempt, hmem, haccept, point, htarget, hwrong⟩ := h
  rw [hattempts, attempts, List.mem_ofFn] at hmem
  obtain ⟨i, rfl⟩ := hmem
  refine ⟨point.cm, point.log, claims.opening i, ?_, hwrong⟩
  have hi := mem_support_mOfFn claims.L (check FC z.pp z.checkpoints claims) verdicts hchecks i
  change verdicts i = true at haccept
  change z.checkpoints[claims.target i]? = some point at htarget
  rw [check, htarget, haccept] at hi
  exact hi

end Support

variable {σ : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
  (chal : FC.ChallengeSampler) (E : FC.OnlineExtractor)

/-- Probability of an accepted disagreement or extraction drift in the shared stateful world. -/
noncomputable def onlineExtractionAdvantage (A : FC.OnlineAdversary) : ℝ≥0∞ :=
  Pr{let z ← runGame init impl (FC.onlineExtractionGame chal A)}[Wins E z]

/-- For every adversary respecting all three budgets, the probability of `Wins` is at most
`κ queries verification commitments`. The extractor is fixed across all adversaries. -/
def OnlineExtractability (κ : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (queries verification commitments : ℕ) (A : FC.OnlineAdversary),
    OnlineAdversary.Bounded chal A queries verification commitments →
      FC.onlineExtractionAdvantage init impl chal E A ≤ κ queries verification commitments

variable {FC init impl chal E}

/-- Any pointwise upper bound on an extraction error is also a valid error bound. -/
theorem OnlineExtractability.mono {κ κ' : ℕ → ℕ → ℕ → ℝ≥0∞}
    (h : FC.OnlineExtractability init impl chal E κ) (hle : κ ≤ κ') :
    FC.OnlineExtractability init impl chal E κ' :=
  fun queries verification commitments A bounded =>
    (h queries verification commitments A bounded).trans (hle queries verification commitments)

end FunctionalCommitment
