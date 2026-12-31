/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Security
public import ArkLib.Interactive.Composition
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Sequential batch openings for functional commitments

The verifier in interactive BCS asks several queries of one committed message
[ChiesaYogev2024, v1.2, Lemma 24.3.2]. `OracleInterface.batch` keeps the queries in a list and
indexes answers by position. This lets different queries have different response types and
retains repeated positions. A batch is one claim in the online extraction game. Its answer agrees
with the extracted data exactly when every component agrees.

`FunctionalCommitment.sequentialBatch` commits once and opens each query in order. Each prover
uses the original auxiliary state. The verifier waits for the whole interaction, then checks the
components in order until one rejects. The empty batch accepts. A backend can also supply a
specialized batch opening, such as the pruned Merkle proof in VCVio's multi-extractability game.
The sequential construction makes no claim about sharing proof data between queries.

## Correctness

* `FixedOracleCorrectness` requires acceptance on every honest run with the same fixed answers
  throughout setup, commitment, interaction and verification. Private coins remain random.
  This covers both checks that accept for arbitrary oracle replies and Merkle verification,
  which relies on consistent replies to repeated hash queries.
* `FixedOracleCorrectness.sequentialBatch` transfers this property to any list of queries under
  the corresponding `sequentialBatchSampler`.
* `FixedOracleCorrectness.correctness` derives adaptive correctness with zero error under a
  lazy random oracle from any initial cache. VCVio supplies a fixed table for every possible
  run, including the chooser's calls to the same oracle.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* VCVio, `OracleComp.QueryTracking.RandomOracle.Simulation` and
  `CryptoFoundations.MerkleTree.MultiExtractability.Game`.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction PFunctor FreeM

namespace FunctionalCommitment

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} {I : OracleInterface Data}
variable (FC : FunctionalCommitment ambient Data I)

namespace Batch

/-- Append the opening protocols in list order. The verifier already knows the list. -/
def protocol : List I.Query → ProtocolSpec
  | [] => .pure ()
  | query :: rest => (FC.openProtocolSpec query).append fun _ => protocol rest

/-- Run each opening prover with the same commitment, data and auxiliary state. -/
def prover (pp : FC.PP) (cm : FC.Cm) (data : Data) (aux : FC.Aux) :
    (queries : List I.Query) → I.batch.spec queries →
      ProverStrategy (unifSpec + ambient) (protocol FC queries) (fun _ => PUnit)
  | [], _ => pure ⟨⟩
  | query :: rest, answers =>
    Generic.ProverStrategy.append (s₁ := FC.openProtocolSpec query)
      (s₂ := fun _ => protocol FC rest) (Out := fun _ => PUnit)
      (FC.prover query pp cm (answers 0) data aux)
      fun _ _ => pure (prover pp cm data aux rest fun i => answers i.succ)

/-- Fix the batch statement before composing the component verifiers. Each success passes
only a unit value to the next check, and the first rejection ends verification. -/
def verifier (pp : FC.PP) (cm : FC.Cm) :
    (queries : List I.Query) → I.batch.spec queries →
      Verifier ambient (protocol FC queries) PUnit PUnit
  | [], _ => ⟨fun _ _ => pure ⟨⟩⟩
  | query :: rest, answers =>
    Verifier.append (protocol₁ := FC.openProtocolSpec query)
      (protocol₂ := fun _ => protocol FC rest)
      ⟨fun _ => (FC.verifier query).verify (pp, cm, answers 0)⟩
      fun _ => verifier pp cm rest fun i => answers i.succ

/-- Use the sampler for the query whose opening contains the current challenge node. -/
def draw (chal : FC.ChallengeSampler) : (queries : List I.Query) →
    (node : ChallengeNode plainRoles (protocol FC queries)) →
      ProbComp (challengeSpec plainRoles (protocol FC queries) node)
  | [], node => node.val.elim
  | query :: rest, node =>
    combineDraw plainRoles (FC.openProtocolSpec query) (fun _ => protocol FC rest)
      (chal query) (fun _ => draw chal rest) node

end Batch

/-- Open a list by sequential composition, preserving the setup and commitment algorithms.
The verifier accepts exactly when all component checks accept. -/
def sequentialBatch : FunctionalCommitment ambient Data I.batch where
  PP := FC.PP
  Cm := FC.Cm
  Aux := FC.Aux
  setup := FC.setup
  commit := FC.commit
  openProtocolSpec := Batch.protocol FC
  prover queries pp cm answers data aux := Batch.prover FC pp cm data aux queries answers
  verifier queries := ⟨fun stmt =>
    (Batch.verifier FC stmt.1 stmt.2.1 queries stmt.2.2).verify ⟨⟩⟩

/-- The batch sampler uses the single-opening sampler separately for each occurrence,
including repetitions of the same query. -/
def sequentialBatchSampler (chal : FC.ChallengeSampler) : FC.sequentialBatch.ChallengeSampler :=
  fun queries => ⟨Batch.draw FC chal queries⟩

namespace Batch

/-- With the ambient oracle fixed to `table`, every interaction of the given prover with
the challenge sampler leads the verifier to accept. The statement is fixed in the verifier. -/
def Accepts (table : QueryImpl ambient Id) (spec : ProtocolSpec)
    (prover : ProverStrategy (unifSpec + ambient) spec (fun _ => PUnit))
    (draw : (c : ChallengeNode plainRoles spec) → ProbComp (challengeSpec plainRoles spec c))
    (verifier : Verifier ambient spec PUnit PUnit) : Prop :=
  ∀ result ∈ support (simulateQ (unifFwdAnswerImpl table)
      (TwoParty.Lens.run spec prover
        (sampler plainRoles spec fun node => liftComp (draw node) (unifSpec + ambient)))),
    evalWithAnswerFn table (verifier.verify ⟨⟩ result.1).run = some ⟨⟩

private theorem accepts_append (table : QueryImpl ambient Id) (first rest : ProtocolSpec)
    (headProver : ProverStrategy (unifSpec + ambient) first (fun _ => PUnit))
    (tailProver : ProverStrategy (unifSpec + ambient) rest (fun _ => PUnit))
    (headDraw : (c : ChallengeNode plainRoles first) →
      ProbComp (challengeSpec plainRoles first c))
    (tailDraw : (c : ChallengeNode plainRoles rest) → ProbComp (challengeSpec plainRoles rest c))
    (headVerifier : Verifier ambient first PUnit PUnit)
    (tailVerifier : Verifier ambient rest PUnit PUnit)
    (headOK : Accepts table first headProver headDraw headVerifier)
    (tailOK : Accepts table rest tailProver tailDraw tailVerifier) :
    Accepts table (first.append fun _ => rest)
      (Generic.ProverStrategy.append (s₁ := first) (s₂ := fun _ => rest) (Out := fun _ => PUnit)
        headProver fun _ _ => pure tailProver)
      (combineDraw plainRoles first (fun _ => rest) headDraw fun _ => tailDraw)
      (headVerifier.append (protocol₂ := fun _ => rest) fun _ => tailVerifier) := by
  intro result hresult
  let draws := combineDraw plainRoles first (fun _ => rest) headDraw fun _ => tailDraw
  have prefixEq : prefixDraw plainRoles first (fun _ => rest)
      (fun c => liftComp (draws c) (unifSpec + ambient)) =
      fun c => liftComp (headDraw c) (unifSpec + ambient) := by
    funext c
    rw [prefixDraw_comp plainRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftComp x (unifSpec + ambient)) first (fun _ => rest) draws c]
    simp only [draws, prefixDraw_combineDraw]
  have suffixEq : suffixDraw plainRoles first (fun _ => rest)
      (fun c => liftComp (draws c) (unifSpec + ambient)) =
      fun _ c => liftComp (tailDraw c) (unifSpec + ambient) := by
    funext path c
    rw [suffixDraw_comp plainRoles (m := ProbComp) (m' := OracleComp (unifSpec + ambient))
      (fun x => liftComp x (unifSpec + ambient)) first (fun _ => rest) draws path c]
    simp only [draws, suffixDraw_combineDraw]
  rw [plainSampler_append_eq, prefixEq, suffixEq, run_appendSampler] at hresult
  simp only [LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hresult
  obtain ⟨head, hhead, tail, htail, rfl⟩ := hresult
  rw [Verifier.append_verify_transcript, OptionT.run_bind, Option.elimM, evalWithAnswerFn_bind,
    headOK head hhead]
  exact tailOK tail htail

end Batch

/-- For every fixed answer table, every possible setup and honest commitment, and every
query, all honest interactions give accepting transcripts under that same table. -/
def FixedOracleCorrectness (chal : FC.ChallengeSampler) : Prop :=
  ∀ table : QueryImpl ambient Id,
    ∀ pp ∈ support (simulateQ (unifFwdAnswerImpl table) FC.setup), ∀ data : Data,
    ∀ committed ∈ support (simulateQ (unifFwdAnswerImpl table) (FC.commit pp data)),
    ∀ query : I.Query,
      Batch.Accepts table (FC.openProtocolSpec query)
        (FC.prover query pp committed.1 (I.answer data query) data committed.2)
        (chal query)
        ⟨fun _ => (FC.verifier query).verify (pp, committed.1, I.answer data query)⟩

variable {FC} {chal : FC.ChallengeSampler}

/-- Pointwise perfect correctness for single openings implies perfect correctness for every
batch under the same fixed answer table, including empty batches. -/
theorem FixedOracleCorrectness.sequentialBatch (ok : FC.FixedOracleCorrectness chal) :
    FC.sequentialBatch.FixedOracleCorrectness (FC.sequentialBatchSampler chal) := by
  intro table pp hpp data committed hcommitted queries
  change List I.Query at queries
  change Batch.Accepts table (Batch.protocol FC queries)
    (Batch.prover FC pp committed.1 data committed.2 queries (I.batch.answer data queries))
    (Batch.draw FC chal queries)
    (Batch.verifier FC pp committed.1 queries (I.batch.answer data queries))
  induction queries with
  | nil => intro _ _; rfl
  | cons query rest ih =>
    exact Batch.accepts_append table (FC.openProtocolSpec query) (Batch.protocol FC rest)
      (FC.prover query pp committed.1 (I.answer data query) data committed.2)
      (Batch.prover FC pp committed.1 data committed.2 rest (I.batch.answer data rest))
      (chal query) (Batch.draw FC chal rest)
      ⟨fun _ => (FC.verifier query).verify (pp, committed.1, I.answer data query)⟩
      (Batch.verifier FC pp committed.1 rest (I.batch.answer data rest))
      (ok table pp hpp data committed hcommitted query) ih

/-- Fixed-table correctness implies adaptive correctness with zero error for every chooser
class and every initial cache of the lazy random oracle. This applies in particular to
`ok.sequentialBatch` for any single-opening correctness proof `ok`. -/
theorem FixedOracleCorrectness.correctness [DecidableEq ι]
    [∀ query, SampleableType (ambient query)] (ok : FC.FixedOracleCorrectness chal)
    (cache : ambient.QueryCache) (choosers : Set FC.DataChooser) :
    FC.Correctness (pure cache) ambient.randomOracle chal choosers 0 := by
  intro chooser _
  rw [tsub_zero]
  refine le_of_eq (Eq.symm ?_)
  have key := (prEvent_eq_one_simulateQ_romImpl_run_iff
    (FC.correctnessGame chal chooser) cache (fun accepted => accepted = true)).2 ?_
  · simp only [correctnessExperiment, runGame_eq, LawfulMonad.pure_bind, StateT.run'_eq,
      Functor.map_map]
    exact key
  intro table _
  rw [prEvent_eq_one_iff]
  intro accepted haccepted
  have fixed {α : Type} (program : OracleComp ambient α) :
      simulateQ (unifFwdAnswerImpl table) (liftComp program (unifSpec + ambient)) =
        pure (evalWithAnswerFn table program) :=
    (QueryImpl.simulateQ_add_liftComp_right (unifSpec.passthrough : QueryImpl unifSpec ProbComp)
      (table.liftTarget ProbComp) program).trans (simulateQ_liftTarget table program)
  simp only [correctnessGame, interact, bind_map_left, Verifier.run_verify_liftAmbient,
    simulateQ_bind, simulateQ_map, fixed, mem_support_bind_iff, LawfulApplicative.map_pure,
    mem_support_pure_iff] at haccepted
  obtain ⟨pp, hpp, ⟨data, _⟩, -, committed, hcommitted, query, -, result, hresult,
    rfl⟩ := haccepted
  have h := ok table pp hpp data committed hcommitted query result hresult
  exact congrArg Option.isSome h

end FunctionalCommitment
