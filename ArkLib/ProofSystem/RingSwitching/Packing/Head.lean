/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.Head.Basic
public import ArkLib.ProofSystem.RingSwitching.RoundVerifiers
public import ArkLib.OracleReduction.Security.GuardedRoundByRound
public import ArkLib.OracleReduction.LogicStep

/-!
# A scalar claim to a product-sumcheck claim

Let `p = ∑ᵢ βᵢ pᵢ` be the packed source, and let `x(q)` and `λᵢ(q)` describe a scalar query.
The first message decodes to component values `αᵢ`. The verifier checks
`s = ∑ᵢ λᵢ(q) αᵢ`, then samples `c` and uses the batching weights `wᵤ(c)`. It derives the target
`∑ᵤ wᵤ(c) · ∑ᵢ repr_E(αᵢ)ᵤ βᵢ` and the public multiplier whose Boolean values are
`A_c(y) = ∑ᵤ wᵤ(c) · repr_E(eq(x(q), y))ᵤ`.

The transmitted carrier is `M`; an explicit equivalence decodes it to the component family.
DP24 keeps its original tensor carrier through the column equivalence. Canonical consumers use
an identity equivalence. There is one message and one challenge, with no extra slice message.

The output is the initial product-sumcheck statement on `A_c · p`, retaining `(q,c)`, the same
commitment oracle collection and the same packed polynomial. `RingSwitch` appends product sumcheck
directly. Completeness uses only the operational batching rule and scalar reconstruction.
Round-by-round knowledge soundness uses a separation certificate and injective
coefficient transport. Equal component evaluations among compatible polynomials at each fixed query
and oracle statement suffice for the standalone head theorem. Polynomial functionality supplies
that premise as a corollary; full ring-switching security retains functionality through sumcheck.

The check, the output claim, the relations and the collision bounds are in `Packing.Head.Basic`.
-/

@[expose] public section

noncomputable section

namespace RingSwitching.Packing.Head

open OracleSpec OracleComp ProtocolSpec MvPolynomial Probability ProbabilityTheory
  CoordinateWise.ScalarRound
open scoped NNReal ENNReal

variable {B : Type} [CommRing B] (data : PackingData B) (m : ℕ)
  (layout : ClaimLayout data m)
  {C : Type} [CommRing C] [Algebra B C] [Algebra data.P C] [IsScalarTower B data.P C]

variable {M : Type} (messageEquiv : M ≃ (data.ιP → data.E))

section Program
variable (rule : BatchingRule C data.ιE) (pc : PackedCommitment data.P m)

/-- One component-value message followed by one batching challenge. -/
def pSpec : ProtocolSpec 2 := pSpecScalar M rule.Challenge

omit [CommRing C] [Algebra B C] [Algebra data.P C] [IsScalarTower B data.P C] in
/-- The head sends one message and samples one challenge. -/
theorem card_challengeIdx : Fintype.card (pSpec (M := M) data rule).ChallengeIdx = 1 := by
  change Fintype.card (pSpecScalar Unit Unit).ChallengeIdx = 1
  decide

instance : ∀ i, OracleInterface ((pSpec (M := M) data rule).Message i) :=
  letI : OracleInterface M := OracleInterface.instDefault
  inferInstanceAs (∀ i, OracleInterface
    ((pSpecScalar M rule.Challenge).Message i))

instance : ∀ i, SampleableType ((pSpec (M := M) data rule).Challenge i)
  | ⟨0, h⟩ => nomatch h
  | ⟨1, _⟩ => rule.sampleC

/-- The original source before the message, its packed polynomial afterwards, then the challenge. -/
def OracleState {ι : Type} (OStmt : ι → Type) : Fin 3 → Type
  | ⟨0, _⟩ => (Input data m layout × (∀ j, OStmt j)) × layout.Source
  | ⟨1, _⟩ => ((Input data m layout × (∀ j, OStmt j)) × data.P⦃≤ 1⦄[X Fin m]) ×
      (data.ιP → data.E)
  | _ => (((Input data m layout × (∀ j, OStmt j)) × data.P⦃≤ 1⦄[X Fin m]) ×
      (data.ιP → data.E)) × rule.Challenge

/-- The honest round algorithm depends only on the oracle family, independently of compatibility. -/
def proverForOracles {ι : Type} (OStmt : ι → Type) :
    OracleProver []ₒ (Input data m layout) OStmt layout.Source
    (Output data m layout rule) OStmt data.P⦃≤ 1⦄[X Fin m] (pSpec (M := M) data rule) where
  PrvState := OracleState data m layout rule OStmt
  input := id
  sendMessage
    | ⟨0, _⟩ => fun ((stmt, ost), p) => pure
      (messageEquiv.symm (partials data m layout stmt.1 p),
        (((stmt, ost), data.packedMLE (layout.components p)), partials data m layout stmt.1 p))
    | ⟨1, h⟩ => fun _ => nomatch h
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
    | ⟨1, _⟩ => fun st => pure fun c => (st, c)
  output := fun ((((stmt, ost), p), α), c) =>
    pure ((nextStatement data m layout rule stmt α c, ost), p)

/-- The honest state family at a fixed commitment oracle interface. -/
abbrev ProverState := OracleState data m layout rule pc.OStmt

/-- Send component values while retaining the same packed polynomial and oracle collection. -/
def prover := proverForOracles data m layout messageEquiv rule pc.OStmt

open scoped Classical in
/-- Reject a failed reconstruction and otherwise return the derived batched claim. -/
def verifier : OracleVerifier []ₒ (Input data m layout) pc.OStmt
    (Output data m layout rule) pc.OStmt (pSpec (M := M) data rule) :=
  scalarRoundOracleVerifier (oSpec := []ₒ) (OStmt := pc.OStmt)
    (fun stmt z => check data m layout stmt (messageEquiv z))
    (fun stmt z c => nextStatement data m layout rule stmt (messageEquiv z) c)

/--
The reusable scalar-claim reduction, parameterized by both algebras, the message encoding and the
  batching rule.
-/
def reduction : OracleReduction []ₒ (Input data m layout) pc.OStmt layout.Source
    (Output data m layout rule) pc.OStmt data.P⦃≤ 1⦄[X Fin m] (pSpec (M := M) data rule) :=
  ⟨prover data m layout messageEquiv rule pc, verifier data m layout messageEquiv rule pc⟩

open scoped Classical in
/-- The exact guard and accepted output of the verifier. -/
def guardedForm : (verifier data m layout messageEquiv rule pc).toVerifier.GuardedForm :=
  scalarRoundOracleVerifierGuardedForm (oSpec := []ₒ) (OStmt := pc.OStmt)
    (fun stmt z => check data m layout stmt (messageEquiv z))
    (fun stmt z c => nextStatement data m layout rule stmt (messageEquiv z) c)

omit [Algebra B C] [IsScalarTower B data.P C] in
open scoped Classical in
/-- The guard is the scalar reconstruction check on the transmitted message. -/
theorem guardedForm_check (stmt : Input data m layout × (∀ j, pc.OStmt j))
    (tr : FullTranscript (pSpec (M := M) data rule)) :
    (guardedForm data m layout messageEquiv rule pc).check stmt tr =
      decide (check data m layout stmt.1 (messageEquiv (tr.messages ⟨0, rfl⟩))) := rfl

omit [Algebra B C] [IsScalarTower B data.P C] in
/-- The accepted output retains the input commitment oracle verbatim. -/
theorem guardedForm_out (stmt : Input data m layout × (∀ j, pc.OStmt j))
    (tr : FullTranscript (pSpec (M := M) data rule)) :
    (guardedForm data m layout messageEquiv rule pc).out stmt tr =
      (nextStatement data m layout rule stmt.1 (messageEquiv (tr.messages ⟨0, rfl⟩))
        (tr.challenges ⟨1, rfl⟩), stmt.2) := rfl

/-- The prover output contains no oracle queries and can be composed statefully. -/
instance : (prover data m layout messageEquiv rule pc).OutputIsPure where
  output_is_pure := ⟨fun ((((stmt, ost), p), α), c) =>
    ((nextStatement data m layout rule stmt α c, ost), p), fun _ => rfl⟩

omit [Algebra B C] [IsScalarTower B data.P C] in
/-- Exact honest execution of the two-round prover, before materializing its fresh challenge. -/
theorem prover_run (stmt : Input data m layout) (ost : ∀ j, pc.OStmt j) (p : layout.Source) :
    (prover data m layout messageEquiv rule pc).run (stmt, ost) p = (do
      let c ← (liftM (query (spec := [(pSpec (M := M) data rule).Challenge]ₒ) ⟨⟨1, rfl⟩, ()⟩ :
        OracleComp [(pSpec (M := M) data rule).Challenge]ₒ rule.Challenge) :
        OracleComp ([]ₒ + [(pSpec (M := M) data rule).Challenge]ₒ) rule.Challenge)
      pure (FullTranscript.mk2 (pSpec := pSpec (M := M) data rule)
        (messageEquiv.symm (partials data m layout stmt.1 p)) c,
        ((nextStatement data m layout rule stmt (partials data m layout stmt.1 p) c, ost),
          data.packedMLE (layout.components p)))) := by
  have h0 : (pSpec (M := M) data rule).dir 0 = .P_to_V := rfl
  have h1 : (pSpec (M := M) data rule).dir 1 = .V_to_P := rfl
  simp only [Prover.run, Prover.runToRound, Fin.induction_two,
    Prover.processRound_of_dir_eq_P_to_V 0 h0,
    Prover.processRound_of_dir_eq_V_to_P 1 h1]
  simp only [prover, proverForOracles, id_eq, pure_bind, liftM_pure, bind_pure_comp,
    LawfulApplicative.map_pure, getChallenge]
  simp only [liftM, map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro c
  change (pure
    (((default : (pSpec (M := M) data rule).Transcript 0).concat (m := 0)
        (messageEquiv.symm (partials data m layout stmt.1 p))).concat (m := 1) c,
      ((nextStatement data m layout rule stmt (partials data m layout stmt.1 p) c, ost),
        data.packedMLE (layout.components p))) :
    OracleComp ([]ₒ + [(pSpec (M := M) data rule).Challenge]ₒ) _) = _
  congr 1
  exact congrArg (fun tr => (tr,
    ((nextStatement data m layout rule stmt (partials data m layout stmt.1 p) c, ost),
      data.packedMLE (layout.components p))))
    (FullTranscript.mk2_eq_snoc_snoc (pSpec := pSpec (M := M) data rule)
      (messageEquiv.symm (partials data m layout stmt.1 p)) c).symm

/-- Perfect completeness at every initial oracle state, for every challenge sampled by the phase. -/
theorem perfectCompleteness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction data m layout messageEquiv rule pc).perfectCompleteness init impl
      (relIn data m layout pc) (relOut data m layout rule pc) := by
  classical
  let _ : ∀ j, OracleInterface ((pSpec (M := M) data rule).Challenge j) :=
    ProtocolSpec.challengeOracleInterface
  apply Reduction.perfectCompleteness_of_guarded_prover_support _
    (guardedForm data m layout messageEquiv rule pc)
  intro ⟨stmt, ost⟩ p hIn q hq
  change q ∈ support ((prover data m layout messageEquiv rule pc).run (stmt, ost) p) at hq
  rw [prover_run] at hq
  obtain ⟨c, _, hq⟩ := (mem_support_bind_iff _ _ _).mp hq
  have hq := OracleComp.eq_of_mem_support_pure _ hq
  subst q
  refine ⟨?_, ?_, ?_⟩
  · change decide (check data m layout stmt
      (messageEquiv (messageEquiv.symm (partials data m layout stmt.1 p)))) = true
    rw [Equiv.apply_symm_apply]
    exact decide_eq_true (check_partials_of_mem_relIn data m layout pc hIn)
  · change ((nextStatement data m layout rule stmt
      (messageEquiv (messageEquiv.symm (partials data m layout stmt.1 p))) c, ost),
      data.packedMLE (layout.components p)) ∈ relOut data m layout rule pc
    rw [Equiv.apply_symm_apply]
    exact nextStatement_mem_relOut data m layout rule pc hIn c
  · change (nextStatement data m layout rule stmt (partials data m layout stmt.1 p) c, ost) =
      (nextStatement data m layout rule stmt
        (messageEquiv (messageEquiv.symm (partials data m layout stmt.1 p))) c, ost)
    rw [Equiv.apply_symm_apply]

/-- The source witness before the message and the packed polynomial thereafter. -/
def WitMid : Fin 3 → Type
  | ⟨0, _⟩ => layout.Source
  | ⟨1, _⟩ => data.P⦃≤ 1⦄[X Fin m]
  | ⟨2, _⟩ => data.P⦃≤ 1⦄[X Fin m]

/-- Read back the original source through both the packing and layout equivalences. -/
def extractor : Extractor.RoundByRound []ₒ
    (StmtIn := Input data m layout × (∀ j, pc.OStmt j)) (WitIn := layout.Source)
    (WitOut := data.P⦃≤ 1⦄[X Fin m]) (pSpec := pSpec (M := M) data rule)
    (WitMid := WitMid data m layout) where
  extractIn := fun _ w => w
  extractMid i _ _ p := match i with
    | ⟨0, _⟩ => layout.components.symm (data.unpack p)
    | ⟨1, _⟩ => p
  extractOut _ _ p := p

/-- Knowledge states retain the scalar guard, with the committed source at each round. -/
def knowledgeStateFunction {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (verifier data m layout messageEquiv rule pc).KnowledgeStateFunction init impl
      (relIn data m layout pc) (relOut data m layout rule pc) (extractor (M := M) data m layout rule
        pc) where
  toFun
    | ⟨0, _⟩ => fun stmt _ p => (stmt, p) ∈ relIn data m layout pc
    | ⟨1, _⟩ => fun stmt tr p => beforeChallenge data m layout pc stmt.1 stmt.2 (messageEquiv (tr
      0)) p
    | ⟨2, _⟩ => fun stmt tr p => afterChallenge data m layout rule pc stmt.1 stmt.2 (messageEquiv
      (tr 0)) (tr 1) p
  toFun_empty _ _ h := h
  toFun_next
    | ⟨0, _⟩ => fun _ stmt _tr α p h =>
      mem_relIn_of_check_of_openingClaimRel data m layout pc stmt.1 stmt.2 (messageEquiv α) p h.1
        h.2.2 h.2.1
    | ⟨1, _⟩ => fun hdir => nomatch hdir
  toFun_full stmt tr p h := by
    classical
    obtain ⟨hc, hrel⟩ := (guardedForm data m layout messageEquiv rule pc).check_and_of_prEvent_pos h
    exact ⟨of_decide_eq_true hc, hrel⟩

end Program

section Security
variable (bat : BatchingStrategy C data.ιE) (pc : PackedCommitment data.P m)

/-- The single fresh challenge incurs exactly the strategy's separation bound. -/
def rbrError (_i : (pSpec (M := M) data bat.toBatchingRule).ChallengeIdx) : ℝ≥0 := bat.error

/-- Round-by-round knowledge soundness for the head requires only equal
component evaluations among compatible polynomials at each fixed query and oracle statement. -/
theorem rbrKnowledgeSoundnessWith_of_partials_eq
    (hpartials : ∀ (q : layout.Query) (ost : ∀ j, pc.OStmt j)
      (p p' : data.P⦃≤ 1⦄[X Fin m]), pc.commitsTo ost p → pc.commitsTo ost p' → ∀ i,
        aeval (layout.point q) (data.unpack p i).val =
          aeval (layout.point q) (data.unpack p' i).val)
    (hinj : Function.Injective (algebraMap data.P C))
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    Verifier.rbrKnowledgeSoundnessWith init impl
      (relIn data m layout pc) (relOut data m layout bat.toBatchingRule pc) (verifier data m layout
        messageEquiv bat.toBatchingRule pc).toVerifier
      (WitMid data m layout) (extractor (M := M) data m layout bat.toBatchingRule pc)
      (knowledgeStateFunction data m layout messageEquiv bat.toBatchingRule pc init impl) (rbrError
        data bat) := by
  classical
  refine Verifier.rbrKnowledgeSoundnessWith_of_two_message rfl rfl _ _
    fun stmt tr => ?_
  exact bad_event_le_of_partials_eq data m layout bat pc hinj stmt.1 stmt.2
    (messageEquiv (tr ⟨0, by change 0 < 1; decide⟩)) (hpartials stmt.1.1 stmt.2)

/-- Functional compatibility implies round-by-round knowledge soundness for the
concrete extractor and knowledge states. -/
theorem rbrKnowledgeSoundnessWith
    (hfunctional : pc.Functional) (hinj : Function.Injective (algebraMap data.P C))
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    Verifier.rbrKnowledgeSoundnessWith init impl
      (relIn data m layout pc) (relOut data m layout bat.toBatchingRule pc) (verifier data m layout
        messageEquiv bat.toBatchingRule pc).toVerifier
      (WitMid data m layout) (extractor (M := M) data m layout bat.toBatchingRule pc)
      (knowledgeStateFunction data m layout messageEquiv bat.toBatchingRule pc init impl) (rbrError
        data bat) :=
  rbrKnowledgeSoundnessWith_of_partials_eq data m layout messageEquiv bat pc
    (fun _ _ p p' hp hp' _ => by rw [hfunctional hp hp']) hinj init impl

/-- The same concrete knowledge states and extractor support a commitment with a uniformly
bounded finite list of compatible packed polynomials. Each list depends only on the original
oracle statement, so it is fixed before the fresh batching challenge. -/
theorem rbrKnowledgeSoundnessWith_of_fixed_candidates
    (hinj : Function.Injective (algebraMap data.P C))
    (candidates : (∀ j, pc.OStmt j) → Finset data.P⦃≤ 1⦄[X Fin m])
    (hcover : ∀ ost p, pc.commitsTo ost p → p ∈ candidates ost)
    {L : ℕ} (hcard : ∀ ost, (candidates ost).card ≤ L)
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    Verifier.rbrKnowledgeSoundnessWith init impl
      (relIn data m layout pc) (relOut data m layout bat.toBatchingRule pc) (verifier data m layout
        messageEquiv bat.toBatchingRule pc).toVerifier
      (WitMid data m layout) (extractor (M := M) data m layout bat.toBatchingRule pc)
      (knowledgeStateFunction data m layout messageEquiv bat.toBatchingRule pc init impl) (fun _ =>
        L * bat.error) := by
  classical
  refine Verifier.rbrKnowledgeSoundnessWith_of_two_message rfl rfl _ _
    fun stmt tr => ?_
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  exact bad_event_le_of_fixed_candidates data m layout bat pc hinj stmt.1 stmt.2
    (messageEquiv (tr ⟨0, by change 0 < 1; decide⟩)) (candidates stmt.2) (hcover stmt.2) (hcard
      stmt.2)

end Security

end RingSwitching.Packing.Head

end
