/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.OracleReduction.ProtocolSpec.Cast
public import ArkLib.OracleReduction.Security.RoundByRound
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # Casting for structures of oracle reductions

  We define custom dependent casts (registered as `DCast` instances) for the following structures:
  - `(Oracle)Prover`
  - `(Oracle)Verifier`
  - `(Oracle)Reduction`

  Note that casting for `ProtocolSpec`s and related structures are defined in
  `OracleReduction/ProtocolSpec/Cast.lean`.

  We also show that casting preserves execution (up to casting of the transcripts) and thus security
  properties.

  **Verified vs. admitted.** The *execution* lemmas (including the oracle-side
  `OracleVerifier.cast_toVerifier`) and the round-by-round knowledge-soundness
  transfer (`Verifier.cast_rbrKnowledgeSoundness` and its oracle-side corollary) are
  proven. Completeness transfer is proven independently of the challenge sampler implementations.
-/

@[expose] public section

open OracleComp

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {WitIn : Type}
  {StmtOut : Type} {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]
  {WitOut : Type}
  {n₁ n₂ : ℕ} {pSpec₁ : ProtocolSpec n₁} {pSpec₂ : ProtocolSpec n₂}
  (hn : n₁ = n₂) (hSpec : pSpec₁.cast hn = pSpec₂)

open ProtocolSpec

namespace Prover

/-- Casting the prover of a non-oracle reduction across an equality of `ProtocolSpec`s. -/
protected def cast (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec₁) :
    Prover oSpec StmtIn WitIn StmtOut WitOut pSpec₂ where
  PrvState := P.PrvState ∘ Fin.cast (congrArg (· + 1) hn.symm)
  input := P.input
  sendMessage := fun i st => do
    let ⟨msg, newSt⟩ ← P.sendMessage (i.cast hn.symm (cast_symm hSpec)) st
    return ⟨(Message.cast_idx_symm hSpec) ▸ msg, newSt⟩
  receiveChallenge := fun i st => do
    let f ← P.receiveChallenge (i.cast hn.symm (cast_symm hSpec)) st
    return fun chal => f (Challenge.cast_idx hSpec ▸ chal)
  output := P.output ∘ (fun st => _root_.cast (by simp) st)

@[simp]
theorem cast_id :
    Prover.cast rfl rfl = (id : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec₁ → _) := by
  funext
  unfold Prover.cast
  simp only [ProtocolSpec.cast_id, id_eq]
  ext <;> simp only [MessageIdx, Function.comp_apply, Fin.cast_eq_self, Message,
    ChallengeIdx, Challenge, cast_eq, bind_pure_comp, heq_eq_eq]
  · funext _ _
    simp [MessageIdx.cast]
  · apply heq_of_eq
    funext _ _
    simp [ChallengeIdx.cast]
  · rfl

instance instDCast₂ : DCast₂ Nat ProtocolSpec
    (fun _ pSpec => Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) where
  dcast₂ := Prover.cast
  dcast₂_id := Prover.cast_id

end Prover

namespace OracleProver

/-- Casting the oracle prover of a non-oracle reduction across an equality of `ProtocolSpec`s.

Internally invokes the `Prover.cast` function. -/
protected def cast (P : OracleProver oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₁) :
    OracleProver oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₂ :=
  Prover.cast hn hSpec P

omit Oₛᵢ Oₛₒ in
@[simp]
theorem cast_id :
    OracleProver.cast rfl rfl =
      (id : OracleProver oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₁ → _) := by
  exact Prover.cast_id

instance instDCast₂OracleProver : DCast₂ Nat ProtocolSpec
    (fun _ pSpec => OracleProver oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec) where
  dcast₂ := OracleProver.cast
  dcast₂_id := OracleProver.cast_id

end OracleProver

namespace Verifier

/-- Casting the verifier of a non-oracle reduction across an equality of `ProtocolSpec`s.

This boils down to casting the (full) transcript. -/
protected def cast (V : Verifier oSpec StmtIn StmtOut pSpec₁) :
    Verifier oSpec StmtIn StmtOut pSpec₂ where
  verify := fun stmt transcript => V.verify stmt (dcast₂ hn.symm (dcast_symm hn hSpec) transcript)

@[simp]
theorem cast_id : Verifier.cast rfl rfl = (id : Verifier oSpec StmtIn StmtOut pSpec₁ → _) := by
  ext; simp [Verifier.cast]

instance instDCast₂Verifier :
    DCast₂ Nat ProtocolSpec (fun _ pSpec => Verifier oSpec StmtIn StmtOut pSpec) where
  dcast₂ := Verifier.cast
  dcast₂_id := by intros; funext; simp [Verifier.cast]

theorem cast_eq_dcast₂ {V : Verifier oSpec StmtIn StmtOut pSpec₁} :
    V.cast hn hSpec = dcast₂ hn hSpec V := rfl

end Verifier

namespace OracleVerifier

variable [Oₘ₁ : ∀ i, OracleInterface (pSpec₁.Message i)]
  [Oₘ₂ : ∀ i, OracleInterface (pSpec₂.Message i)]

/-- Casting the oracle verifier of a non-oracle reduction across an equality of `ProtocolSpec`s.

TODO: need a cast of the oracle interfaces as well (i.e. the oracle interface instance is not
necessarily unique for every type) -/
protected def cast
    (hOₘ : ∀ i, Oₘ₁ i = dcast (Message.cast_idx hSpec) (Oₘ₂ (i.cast hn hSpec)))
    (V : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec₁) :
    OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec₂ := by
  cases hn
  rw [show pSpec₁.cast rfl = pSpec₁ from rfl] at hSpec
  cases hSpec
  have hs : hSpec = rfl := Subsingleton.elim _ _
  cases hs
  have hInterfaces : Oₘ₁ = Oₘ₂ := by
    funext i
    have hi : i.cast rfl rfl = i := by
      apply Subtype.ext
      rfl
    have h := hOₘ i
    cases hi
    simpa [MessageIdx.cast, Message.cast_idx, ProtocolSpec.cast_Type_idx,
      dcast_eq_root_cast, ProtocolSpec.cast] using h
  subst hInterfaces
  exact V

variable (hOₘ : ∀ i, Oₘ₁ i = dcast (Message.cast_idx hSpec) (Oₘ₂ (i.cast hn hSpec)))

/-- Casting an oracle verifier along reflexive equalities leaves it unchanged. -/
@[simp]
theorem cast_id :
    OracleVerifier.cast (pSpec₂ := pSpec₁) (Oₘ₂ := Oₘ₁) rfl rfl (fun _ => rfl) =
      (id : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec₁ → _) := by
  rfl

@[simp]
theorem cast_toVerifier (V : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec₁) :
    (OracleVerifier.cast hn hSpec hOₘ V).toVerifier = Verifier.cast hn hSpec V.toVerifier := by
  cases hn
  rw [show pSpec₁.cast rfl = pSpec₁ from rfl] at hSpec
  cases hSpec
  have hs : hSpec = rfl := Subsingleton.elim _ _
  cases hs
  have hInterfaces : Oₘ₁ = Oₘ₂ := by
    funext i
    have hi : i.cast rfl rfl = i := by
      apply Subtype.ext
      rfl
    have h := hOₘ i
    cases hi
    simpa [MessageIdx.cast, Message.cast_idx, ProtocolSpec.cast_Type_idx,
      dcast_eq_root_cast, ProtocolSpec.cast] using h
  subst hInterfaces
  rfl

end OracleVerifier

namespace Reduction

/-- Casting the reduction of a non-oracle reduction across an equality of `ProtocolSpec`s, which
  casts the underlying prover and verifier. -/
protected def cast (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec₁) :
    Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec₂ where
  prover := R.prover.cast hn hSpec
  verifier := R.verifier.cast hn hSpec

@[simp]
theorem cast_id :
    Reduction.cast rfl rfl = (id : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec₁ → _) := by
  funext x
  simp only [Reduction.cast, id]
  congr 1
  exact congr_fun (Prover.cast_id (pSpec₁ := pSpec₁)) _

instance instDCast₂Reduction :
    DCast₂ Nat ProtocolSpec (fun _ pSpec => Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) where
  dcast₂ := Reduction.cast
  dcast₂_id := Reduction.cast_id

end Reduction

namespace OracleReduction

variable [Oₘ₁ : ∀ i, OracleInterface (pSpec₁.Message i)]
  [Oₘ₂ : ∀ i, OracleInterface (pSpec₂.Message i)]
  (hOₘ : ∀ i, Oₘ₁ i = dcast (Message.cast_idx hSpec) (Oₘ₂ (i.cast hn hSpec)))

/-- Casting the oracle reduction across an equality of `ProtocolSpec`s, which casts the underlying
  prover and verifier. -/
protected def cast (R : OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₁) :
    OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₂ where
  prover := R.prover.cast hn hSpec
  verifier := R.verifier.cast hn hSpec hOₘ

/-- Casting an oracle reduction along reflexive equalities leaves it unchanged. -/
@[simp]
theorem cast_id :
    OracleReduction.cast (pSpec₂ := pSpec₁) (Oₘ₂ := Oₘ₁) rfl rfl (fun _ => rfl) =
      (id : OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₁ → _) := by
  funext R
  simp only [OracleReduction.cast]
  congr 1
  exact congr_fun (OracleProver.cast_id (pSpec₁ := pSpec₁)) _

@[simp]
theorem cast_toReduction
    (R : OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₁) :
    (R.cast hn hSpec hOₘ).toReduction = Reduction.cast hn hSpec R.toReduction := by
  simp [OracleReduction.cast, Reduction.cast, OracleReduction.toReduction, OracleProver.cast]

end OracleReduction

section Execution

-- TODO: show that the execution of everything is the same, modulo casting of transcripts
variable {pSpec₁ : ProtocolSpec n₁} {pSpec₂ : ProtocolSpec n₂} (hSpec : pSpec₁.cast hn = pSpec₂)

namespace Prover

-- TODO: need to cast [pSpec₁.Challenge]ₒ to [pSpec₂.Challenge]ₒ, where they have the default
-- `challengeOracleInterface`

theorem cast_processRound (j : Fin n₁)
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec₁)
    (currentResult : OracleComp (oSpec + [pSpec₁.Challenge]ₒ)
      (Transcript j.castSucc pSpec₁ × P.PrvState j.castSucc)) :
    P.processRound j currentResult =
      cast (by subst_vars; simp [Prover.cast]; rfl)
        ((P.cast hn hSpec).processRound (Fin.cast hn j)
          (cast (by subst_vars; simp [Prover.cast]; rfl) currentResult)) := by
  subst hn; subst hSpec; congr 1
  unfold Prover.cast
  ext <;> simp only [MessageIdx, Function.comp_apply, Fin.cast_eq_self, Message,
    ChallengeIdx, Challenge, cast_eq, bind_pure_comp, heq_eq_eq]
  · apply heq_of_eq
    funext _ _
    simp [MessageIdx.cast]
  · apply heq_of_eq
    funext _ _
    simp [ChallengeIdx.cast]
  · rfl

theorem cast_runToRound (j : Fin (n₁ + 1)) (stmt : StmtIn) (wit : WitIn)
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec₁) :
    P.runToRound j stmt wit =
      cast (by subst_vars; simp [Prover.cast]; rfl)
        ((P.cast hn hSpec).runToRound (Fin.cast (congrArg (· + 1) hn) j) stmt wit) := by
  subst hn; subst hSpec; congr 1
  unfold Prover.cast
  ext <;> simp only [MessageIdx, Function.comp_apply, Fin.cast_eq_self, Message,
    ChallengeIdx, Challenge, cast_eq, bind_pure_comp, heq_eq_eq]
  · apply heq_of_eq
    funext _ _
    simp [MessageIdx.cast]
  · apply heq_of_eq
    funext _ _
    simp [ChallengeIdx.cast]
  · rfl

theorem cast_run (stmt : StmtIn) (wit : WitIn)
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec₁) :
    P.run stmt wit =
      cast (by subst_vars; simp; rfl) ((P.cast hn hSpec).run stmt wit) := by
  subst hn; subst hSpec; simp only [Prover.cast_id, id_eq]; rfl

end Prover

namespace Verifier

variable (V : Verifier oSpec StmtIn StmtOut pSpec₁)

/-- The casted verifier produces the same output as the original verifier. -/
@[simp]
theorem cast_run (stmt : StmtIn) (transcript : FullTranscript pSpec₁) :
    V.run stmt transcript = (V.cast hn hSpec).run stmt (transcript.cast hn hSpec) := by
  cases hn
  cases hSpec
  rfl

end Verifier

namespace Reduction

variable (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec₁)

theorem cast_run (stmt : StmtIn) (wit : WitIn) :
    R.run stmt wit =
      cast (by subst_vars; simp; rfl) ((R.cast hn hSpec).run stmt wit) := by
  subst hn; subst hSpec; simp only [Reduction.cast_id, id_eq]; rfl

end Reduction

end Execution

section Security

open NNReal

variable {σ : Type} {init : ProbComp σ} {impl : QueryImpl oSpec (StateT σ ProbComp)}
  [inst₁ : ∀ i, SampleableType (pSpec₁.Challenge i)]
  [inst₂ : ∀ i, SampleableType (pSpec₂.Challenge i)]

section Protocol

variable {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}

namespace Reduction

variable (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec₁)

/-- Completeness is preserved by protocol casts, independently of the challenge sampler
implementations. -/
theorem cast_completeness (ε : ℝ≥0) (hComplete : R.completeness init impl relIn relOut ε) :
    (R.cast hn hSpec).completeness init impl relIn relOut ε := by
  subst hn
  simp only [ProtocolSpec.cast_id, id_eq] at hSpec
  subst hSpec
  change (R.cast (pSpec₂ := pSpec₁) rfl rfl).completeness init impl relIn relOut ε
  apply (congrArg
    (fun R' : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec₁ =>
      R'.completeness init impl relIn relOut ε)
    (congr_fun (Reduction.cast_id (pSpec₁ := pSpec₁)) R)).mpr
  have hstep : ∀ operation state,
      ((QueryImpl.addLift impl (@challengeQueryImpl _ pSpec₁ inst₁) :
        QueryImpl _ (StateT σ ProbComp)) operation).run state =ᵈ
      ((QueryImpl.addLift impl (@challengeQueryImpl _ pSpec₁ inst₂) :
        QueryImpl _ (StateT σ ProbComp)) operation).run state := by
    intro operation state
    cases operation with
    | inl operation => exact EvalDistEq.rfl
    | inr operation =>
      let : MeasurableSpace (pSpec₁.Challenge operation.1) := ⊤
      have hs := EvalDistEq.of_evalDist_eq
        (SampleableType.evalDist_uniformSample_inst_irrel
          (inst₁ operation.1) (inst₂ operation.1))
      change (do let challenge ← @uniformSample _ (inst₁ operation.1)
                 pure (challenge, state)) =ᵈ
        (do let challenge ← @uniformSample _ (inst₂ operation.1)
            pure (challenge, state))
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using
        hs.map (fun challenge => (challenge, state))
  intro stmt wit hmem
  have hrun := EvalDistEq.bind_right init fun state =>
    (evalDistEq_simulateQ_run _ _ hstep (R.run stmt wit).run state).map Prod.fst
  have hevent := hrun.prEvent_eq
    (fun result => result.elim False fun ⟨⟨_, (prvStmt, witOut)⟩, stmtOut⟩ =>
      (stmtOut, witOut) ∈ relOut ∧ prvStmt = stmtOut)
  unfold completeness at hComplete
  specialize hComplete stmt wit hmem
  change Pr{let result ← OptionT.mk _}[_] ≥ _
  rw [OptionT.prEvent_eq_run]
  dsimp only at hComplete
  rw [OptionT.prEvent_eq_run] at hComplete
  exact hevent ▸ hComplete

/-- Perfect completeness is preserved by protocol casts. -/
theorem cast_perfectCompleteness (hComplete : R.perfectCompleteness init impl relIn relOut) :
    (R.cast hn hSpec).perfectCompleteness init impl relIn relOut :=
  cast_completeness hn hSpec R 0 hComplete

end Reduction

namespace Verifier

variable (V : Verifier oSpec StmtIn StmtOut pSpec₁)

/-- Round-by-round knowledge soundness transfers across a `ProtocolSpec` cast.
This is the base case that `OracleVerifier.cast_rbrKnowledgeSoundness` reduces to. -/
@[simp]
theorem cast_rbrKnowledgeSoundness (ε : pSpec₁.ChallengeIdx → ℝ≥0)
    (hRbrKs : V.rbrKnowledgeSoundness init impl relIn relOut ε) :
    (V.cast hn hSpec).rbrKnowledgeSoundness init impl relIn relOut
      (ε ∘ (ChallengeIdx.cast hn.symm (cast_symm hSpec))) := by
  -- Sampler implementations may differ after the cast, but their native measures agree.
  subst hn
  simp only [ProtocolSpec.cast_id, id_eq] at hSpec
  subst hSpec
  change @rbrKnowledgeSoundness ι oSpec StmtIn WitIn StmtOut WitOut n₁ pSpec₁ inst₂ σ
    init impl relIn relOut V ε
  obtain ⟨WitMid, extractor, kSF, hbound⟩ := hRbrKs
  refine ⟨WitMid, extractor, kSF, ?_⟩
  intro stmtIn i transcript
  have heq := SampleableType.prEvent_uniformSample_inst_irrel (inst₂ i) (inst₁ i)
    (fun challenge => ∃ witMid,
      ¬ kSF.toFun i.val.castSucc stmtIn transcript
        (extractor.extractMid i.val stmtIn (transcript.concat challenge) witMid) ∧
      kSF.toFun i.val.succ stmtIn (transcript.concat challenge) witMid)
  exact heq.le.trans (hbound stmtIn i transcript)

end Verifier

end Protocol

section OracleProtocol

variable [Oₘ₁ : ∀ i, OracleInterface (pSpec₁.Message i)]
  [Oₘ₂ : ∀ i, OracleInterface (pSpec₂.Message i)]
  (hOₘ : ∀ i, Oₘ₁ i = dcast (Message.cast_idx hSpec) (Oₘ₂ (i.cast hn hSpec)))
  {relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn)}
  {relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)}

namespace OracleReduction

variable (R : OracleReduction oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec₁)

/-- Oracle-reduction completeness is preserved by compatible protocol casts. -/
theorem cast_completeness (ε : ℝ≥0) (hComplete : R.completeness init impl relIn relOut ε) :
    (R.cast hn hSpec hOₘ).completeness init impl relIn relOut ε := by
  unfold completeness
  rw [cast_toReduction]
  exact Reduction.cast_completeness hn hSpec R.toReduction ε hComplete

/-- Oracle-reduction perfect completeness is preserved by compatible casts. -/
theorem cast_perfectCompleteness (hComplete : R.perfectCompleteness init impl relIn relOut) :
    (R.cast hn hSpec hOₘ).perfectCompleteness init impl relIn relOut :=
  cast_completeness hn hSpec hOₘ R 0 hComplete

end OracleReduction

namespace OracleVerifier

variable (V : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec₁)

/-- Round-by-round knowledge soundness transfers across a `ProtocolSpec` cast, on
the oracle side; reduces to `Verifier.cast_rbrKnowledgeSoundness`. -/
@[simp]
theorem cast_rbrKnowledgeSoundness (ε : pSpec₁.ChallengeIdx → ℝ≥0)
    (hRbrKs : V.rbrKnowledgeSoundness init impl relIn relOut ε) :
    (V.cast hn hSpec hOₘ).rbrKnowledgeSoundness init impl relIn relOut
      (ε ∘ (ChallengeIdx.cast hn.symm (cast_symm hSpec))) := by
  unfold rbrKnowledgeSoundness
  rw [cast_toVerifier]
  exact Verifier.cast_rbrKnowledgeSoundness hn hSpec V.toVerifier ε hRbrKs

end OracleVerifier

end OracleProtocol

end Security
