/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Constrained
public import ArkLib.ProofSystem.Fri.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.General
public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.Lenses.Statement
public import ArkLib.ProofSystem.Whir.Spec.Lenses.OracleStatement
public import ArkLib.ProofSystem.Whir.Spec.Lenses.Witness

public import Mathlib.Tactic

@[expose]
public section

namespace Whir

namespace Spec



section ProtocolSpec

namespace pSpec

-- Composing single rounds because the composition in
-- general specifies num variables = num rounds
def sumCheck
    (F : Type) [Field F] [DecidableEq F]
    (num_sumcheck_rounds : ℕ)
: ProtocolSpec (2*num_sumcheck_rounds) := cast
  (by aesop (add simp Fin.vsum_eq_univ_sum) (add safe (by grind)))
  (
    ProtocolSpec.seqCompose (fun (_ : Fin num_sumcheck_rounds) =>
      Sumcheck.Spec.SingleRound.pSpec
        (R := F)
        (deg := 1)
    )
  )

def sendFoldedFunction
    {F : Type} [Field F] [DecidableEq F]
    {n : ℕ}
    (domain : Domain.SmoothCosetFftDomain n F)
    (k : ℕ)
: ProtocolSpec 1 :=
    ⟨
        !v[.P_to_V],
        !v[domain.subdomain k → F]
    ⟩

def outOfDomainSample (F : Type)
: ProtocolSpec 1 :=
    ⟨
        !v[.V_to_P],
        !v[F]
    ⟩

def outOfDomainAnswer (F : Type)
: ProtocolSpec 1 :=
    ⟨
        !v[.P_to_V],
        !v[F]
    ⟩

def shiftQueriesAndCombinationRandomness
    {F : Type} [Field F] [DecidableEq F]
    (num_sumcheck_rounds : ℕ)
    (num_queries : ℕ) --t
    {n}
    (domain : Domain.SmoothCosetFftDomain n F) -- L
: ProtocolSpec 1 :=
    let Zs := (Fin num_queries → (domain.subdomain num_sumcheck_rounds).toFinset)
⟨
    !v[.V_to_P],
    !v[Zs × F]
⟩

end pSpec

open pSpec in
def pspec
    {F : Type} [Field F] [DecidableEq F]
    (num_sumcheck_rounds : ℕ)
    (num_queries : ℕ)
    {log_order : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
: ProtocolSpec (2*num_sumcheck_rounds + 4) := cast (by grind) (
  (sumCheck F num_sumcheck_rounds) ++ₚ
  (sendFoldedFunction domain num_sumcheck_rounds) ++ₚ
  (outOfDomainSample F) ++ₚ
  (outOfDomainAnswer F) ++ₚ
  (shiftQueriesAndCombinationRandomness num_sumcheck_rounds num_queries domain)
)

end ProtocolSpec


section Composition

--αs in sumcheck output statement, no need for messages
--hk in oracle statement
--start by constructing trivial versions of missing parts

universe v in
/-- Heterogeneous congruence for applying heterogeneously equal functions to proof arguments.
Both arguments are proofs, so they are automatically heterogeneously equal. -/
theorem heq_app_prop {p q : Prop} {γ δ : Sort v} (hγδ : γ = δ)
    {f : p → γ} {g : q → δ} (hf : HEq f g) (hp : p) (hq : q) : HEq (f hp) (g hq) := by
  subst hγδ
  have hpq : p = q := propext ⟨fun _ => hq, fun _ => hp⟩
  subst hpq
  have hfg : f = g := eq_of_heq hf
  subst hfg
  exact heq_of_eq (congrArg f (proof_irrel hp hq))

/-- The final sum-check round, as an index into the `num_sumcheck_rounds` rounds. -/
def lastSumcheckRound
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: Fin num_sumcheck_rounds.val :=
  ⟨num_sumcheck_rounds.val - 1, by have := Fin.lt_def.mp h_num_sumcheck_rounds; omega⟩

/-- The prover message carrying `h_k`, the response polynomial of the final sum-check round.
Since each sum-check round contributes one prover message followed by one challenge, this sits
at flat index `2 * (num_sumcheck_rounds - 1)` of the composed sum-check protocol. -/
def sumcheckResultIdx
  (F : Type) [Field F]
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: (Sumcheck.Spec.pSpec F (deg := 2) num_sumcheck_rounds).MessageIdx :=
  ProtocolSpec.sigmaMessageIdxToSeqCompose
    (lastSumcheckRound num_sumcheck_rounds h_num_sumcheck_rounds)
    (⟨0, rfl⟩ : (Sumcheck.Spec.SingleRound.pSpec F 2).MessageIdx)

section

universe u v w in
theorem _root_.Fin.fflatten₂_eq_splitSum
  {A : Sort u} {B : Sort v}
  {F : A → B → Sort w}
  {m : ℕ} {n : Fin m → ℕ}
  {α : (i : Fin m) → (j : Fin (n i)) → A}
  {β : (i : Fin m) → (j : Fin (n i)) → B}
  {v : (i : Fin m) → (j : Fin (n i)) → F (α i j) (β i j)}
  {k : Fin (Fin.vsum n)}
:
  Fin.fflatten₂ v k =
  cast (by {
    congr
    all_goals {
      conv_rhs=>rw! (castMode := .all) [←Fin.embedSum_splitSum k]
      rw [Fin.vflatten_embedSum]
    }
  }) (v k.splitSum.fst k.splitSum.snd)
:= by
  conv_lhs =>
    rw! (castMode := .all) [←Fin.embedSum_splitSum k]
  rw [Fin.fflatten₂_embedSum]
  grind

universe u v w in
theorem _root_.Fin.fflatten₂_heq_splitSum
  {A : Sort u} {B : Sort v}
  {F : A → B → Sort w}
  {m : ℕ} {n : Fin m → ℕ}
  {α : (i : Fin m) → (j : Fin (n i)) → A}
  {β : (i : Fin m) → (j : Fin (n i)) → B}
  {v : (i : Fin m) → (j : Fin (n i)) → F (α i j) (β i j)}
  {k : Fin (Fin.vsum n)}
:
  Fin.fflatten₂ v k ≍
  (v k.splitSum.fst k.splitSum.snd)
:= by
  simp [Fin.fflatten₂_eq_splitSum]

end

theorem _root_.ProtocolSpec.seqCompose_message_eq
  {m : ℕ}
  {n : Fin m → ℕ}
  {pSpec : ∀ i, ProtocolSpec (n i)}
  (i : (ProtocolSpec.seqCompose pSpec).MessageIdx)
:
  (ProtocolSpec.seqCompose pSpec).Message i =
  (pSpec (ProtocolSpec.seqComposeMessageIdxToSigma i).1).Message
    (ProtocolSpec.seqComposeMessageIdxToSigma i).2 := by
  unfold ProtocolSpec.Message ProtocolSpec.seqComposeMessageIdxToSigma
  simp only [ProtocolSpec.seqCompose_type]
  conv_lhs => rw [← Fin.embedSum_splitSum i.1]
  rw [Fin.vflatten_embedSum]

lemma app_cast_fun
  {A B C D}
  {f : A → B}
  {h_fun : (A → B) = (C → D)}
  {arg : C}
  (h_arg : C = A)
  (h_result : B = D)
:
  (cast h_fun f) arg =
  (cast h_result (f (cast h_arg arg)))
:= by
  aesop

lemma christina
  {F} [CommSemiring F]
  {num_sumcheck_rounds : ℕ}
  (idx : Fin (Fin.vsum fun (_ : Fin num_sumcheck_rounds) ↦ 2))
  {h_idx}
:
  (
    (fun h' ↦ Sumcheck.Spec.SingleRound.instOracleInterfaceMessagePSpec F 2 ⟨idx.splitSum.snd, h'⟩)
    h_idx
  ).1 = F
:= by
  set x := idx.splitSum.snd with x_eq
  obtain ⟨idx_val, h_idx_val⟩ := x
  rw! [←x_eq]
  by_cases h_x : idx_val = 0
  · subst h_x
    rfl
  · have : idx_val = 1 := by grind
    rw! [this] at h_idx
    simp only [
      Nat.reduceAdd, Nat.add_zero,
      Fin.vcons_fin_zero, Fin.vappend_zero, Fin.mk_one,
      Fin.isValue
    ] at h_idx
    rewrite [Fin.vappend_right_of_not_lt] at h_idx
    · simp at h_idx
    · grind

section EqualByParts

variable
  {m : ℕ}
  {n : Fin m → ℕ}
  {pSpec : ∀ i, ProtocolSpec (n i)}
  [inst : ∀ i j, OracleInterface ((pSpec i).Message j)]
  {i : Fin m}
  {j : (pSpec i).MessageIdx}

open ProtocolSpec

/-
A few notes:
The `heq_apply` bit is just `dcongr_heq` in Mathlib (it also has a redundant `hα` hypothesis, ehh)

The trick is to talk about the instance in isolation `seqCompose_message_inst`, and handwave
the definitional type mismatch with `heq` at an abstract level, then immediately prove it in
`seqCompose_message_type`. The `heq` proofs don't make you want to strangle baby seals
if they're in a small abstract context without any detail.
-/

/--
Composition preserves oracle interfaces of messages.
-/
@[simp, grind =]
theorem seqCompose_message_inst
:
  ProtocolSpec.instOracleInterfaceMessageSeqCompose (sigmaMessageIdxToSeqCompose i j) ≍
  inst i j
:= by
  cbv
  simp only [Fin.fflatten₂_embedSum]
  exact dcongr_heq (by simp) (by simp) (fun _ _ => cast_heq _ _)

omit inst in
/--
Composition preserves types of messages.
-/
@[simp, grind =]
theorem seqCompose_message_type
:
  (seqCompose pSpec).Message (sigmaMessageIdxToSeqCompose i j) = (pSpec i).Message j
:= by
  simp [sigmaMessageIdxToSeqCompose]

open ProtocolSpec in
/--
Composition preserves types of queries.
-/
@[simp]
theorem seqCompose_query_eq
:
  OracleInterface.Query ((seqCompose pSpec).Message (sigmaMessageIdxToSeqCompose i j)) =
  OracleInterface.Query ((pSpec i).Message j)
:= by
  grind

end EqualByParts

lemma sumcheckResultMessageType
  (F) [Field F]
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
:
  OracleInterface.Query
    ((Sumcheck.Spec.pSpec F 2 ↑num_sumcheck_rounds).Message
      (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds)) =
  F
:=
  seqCompose_query_eq

noncomputable def sumcheckLens
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: OracleContext.ExecutableLens
    (OuterStmtIn := Statement F num_vars)
    (InnerStmtIn := (Sumcheck.Spec.StatementRound F num_vars 0))
    (InnerStmtOut := (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds))
    (OuterStmtOut :=
      (Statement F num_vars) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OuterOStmtIn := OracleStatementPre domain)
    (InnerOStmtIn := Sumcheck.Spec.OracleStatementRound F num_vars (deg := 2) 0)
    (InnerOStmtOut := Sumcheck.Spec.OracleStatementRound F num_vars (deg := 2) num_sumcheck_rounds)
    (OuterOStmtOut := OracleStatementMid domain)
    (OuterWitIn := WitnessPreSumcheck F num_vars)
    (InnerWitIn := Sumcheck.Spec.WitnessPoly F num_vars 2)
    (InnerWitOut := Sumcheck.Spec.WitnessPoly F num_vars 2)
    (OuterWitOut := WitnessPreSumcheck F num_vars)
where
  stmt := OracleStatement.sumcheckExecutableLens
    domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  wit := Witness.sumcheckLens
    domain num_vars num_sumcheck_rounds

def sumcheckChallengeIdx
  (F : Type) [CommSemiring F]
  (num_sumcheck_rounds : ℕ)
:
  Fin num_sumcheck_rounds → (Sumcheck.Spec.pSpec F 2 num_sumcheck_rounds).ChallengeIdx
:= fun round =>
  ProtocolSpec.sigmaChallengeIdxToSeqCompose round ⟨1, rfl⟩

def sumcheckChallenge
  {F : Type} [CommSemiring F]
  {num_sumcheck_rounds : ℕ}
  (round : Fin num_sumcheck_rounds)
  (challenges : (Sumcheck.Spec.pSpec F 2 num_sumcheck_rounds).Challenges)
:
  F
:=
  cast (by {
    aesop (add simp [sumcheckChallengeIdx, ProtocolSpec.sigmaChallengeIdxToSeqCompose])
  }) (challenges (sumcheckChallengeIdx F num_sumcheck_rounds round))

lemma snd_heq_inr
  {pSpecLength1 pSpecLength2}
  {pSpec1 : ProtocolSpec pSpecLength1}
  {pSpec2 : ProtocolSpec pSpecLength2}
  (challenges : (pSpec1 ++ₚ pSpec2).Challenges)
  (idx)
:
  challenges.snd idx ≍
  challenges (ProtocolSpec.ChallengeIdx.inr idx)
:= by
  apply heq_of_eq_cast
  rfl

lemma snd_eq_cast_inr
  {pSpecLength1 pSpecLength2}
  {pSpec1 : ProtocolSpec pSpecLength1}
  {pSpec2 : ProtocolSpec pSpecLength2}
  (challenges : (pSpec1 ++ₚ pSpec2).Challenges)
  (idx)
:
  challenges.snd idx =
  cast (ProtocolSpec.challenge_append_inr idx) (challenges (ProtocolSpec.ChallengeIdx.inr idx))
:= by
  rfl


lemma sumcheckChallenge_succ
  {F : Type} [CommSemiring F]
  {num_sumcheck_rounds : ℕ}
  (round : Fin (num_sumcheck_rounds + 1))
  (challenges :
    (Sumcheck.Spec.SingleRound.pSpec F 2 ++ₚ
     Sumcheck.Spec.pSpec F 2 num_sumcheck_rounds).Challenges)
:
  sumcheckChallenge round challenges =
  letI chal : F := challenges.fst ⟨1, rfl⟩
  ((fun (_ : Fin 1) ↦ chal) ++ᵛ (sumcheckChallenge · challenges.snd)) (round.cast (by grind))
:= by
  obtain _ | round := round
  · rewrite [Fin.vappend_left_of_lt]
    · rfl
    · grind
  · rewrite [Fin.vappend_right_of_not_lt]
    · simp only [
        sumcheckChallenge, Fin.vsum_succ, sumcheckChallengeIdx, Nat.reduceAdd, Nat.add_zero,
        Fin.vcons_fin_zero, Nat.cast_ofNat, Fin.vappend_zero, Fin.isValue, ProtocolSpec.Challenge,
        Fin.cast_mk, Nat.add_one_sub_one
      ]
      rewrite [snd_eq_cast_inr]
      apply cast_eq_iff_heq.mpr
      · symm
        apply (cast_heq_iff_heq _ _ _).mpr
        · apply (cast_heq_iff_heq _ _ _).mpr
          · congr
          · grind


section ByPartsAgain

/-
A few notes:

Once again, don't deal with `heq` 'concretely', wrap in lemmas a'la the old `heq_apply` but not bad.

I still dislike 'this' indentation, just so you know.
-/

variable {α β : Type}
         {Oracle₁ : OracleInterface α} {Oracle₂ : OracleInterface β}
         {query₁ : Oracle₁.Query} {query₂ : Oracle₂.Query}
         {message₁ : α} {message₂ : β}

/--
Response congruence.
-/
@[grind .]
theorem responose_congr (h₁ : α = β) (h₂ : Oracle₁ ≍ Oracle₂) (h₃ : query₁ ≍ query₂)
:
  Oracle₁.Response query₁ = Oracle₂.Response query₂
:= by grind

/--
Answer congruence.
-/
@[grind .]
theorem answer_congr (h₁ : α = β) (h₂ : Oracle₁ ≍ Oracle₂)
                     (h₃ : message₁ ≍ message₂) (h₄ : query₁ ≍ query₂)
:
  Oracle₁.answer message₁ query₁ ≍ Oracle₂.answer message₂ query₂
:= by grind

end ByPartsAgain

lemma answer_cast
  (F : Type) [Field F] [DecidableEq F]
  (log_order : ℕ)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (messages : (i : (Sumcheck.Spec.pSpec F 2 ↑num_sumcheck_rounds).MessageIdx) →
    (Sumcheck.Spec.pSpec F 2 ↑num_sumcheck_rounds).Message i)
  (queryData : F)
  (h : (Sumcheck.Spec.pSpec F 2 ↑num_sumcheck_rounds).Message
      (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds) =
    OracleStatementMid domain OracleIdxMid.SumcheckResult)
:
  @OracleInterface.answer
    (OracleStatementMid domain OracleIdxMid.SumcheckResult)
    (OracleStatement.oracleInterfaceMid domain OracleIdxMid.SumcheckResult)
    (cast h (messages (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds)))
    queryData =
  cast
    (by exact responose_congr h seqCompose_message_inst (cast_heq _ _)) -- `by exact` is on purpose
    (@OracleInterface.answer
    ((Sumcheck.Spec.pSpec F 2 ↑num_sumcheck_rounds).Message
      (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds))
    _
    (messages (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds))
    (cast (by {
      symm
      convert sumcheckResultMessageType _ _ _
    }) queryData)
  )
:= by
  rewrite [←heq_iff_eq, heq_cast_iff_heq]
  exact (answer_congr h seqCompose_message_inst (by grind) (by grind)).symm

universe u v in
lemma pure_cast
  (A B)
  (a : A)
  (h : A = B)
  {monad : Type u → Type v}
  [inst : Pure monad]
:
  @pure monad inst B (cast h a) =
  cast (by rw [h]) (@pure monad inst A a)
:= by
  grind only

@[simp, grind =]
lemma OracleVerifier.append_materializeOutput
  {OSpecIdx1}
  {oSpec1 : OracleSpec OSpecIdx1}
  {StmtIn1 : Type}
  {OStmtInIdx1 : Type}
  {OStmtIn1 : OStmtInIdx1 → Type}
  {StmtOut1 : Type}
  {OStmtOutIdx1 : Type}
  {OStmtOut1 : OStmtOutIdx1 → Type}
  {pSpecLength1}
  {pSpec1 : ProtocolSpec pSpecLength1}
  [(i : OStmtInIdx1) → OracleInterface (OStmtIn1 i)]
  [(i : OStmtOutIdx1) → OracleInterface (OStmtOut1 i)]
  [(i : pSpec1.MessageIdx) → OracleInterface (pSpec1.Message i)]
  {StmtOut2 : Type}
  {OStmtOutIdx2 : Type}
  {OStmtOut2 : OStmtOutIdx2 → Type}
  {pSpecLength2}
  {pSpec2 : ProtocolSpec pSpecLength2}
  [(i : OStmtOutIdx2) → OracleInterface (OStmtOut2 i)]
  [(i : pSpec2.MessageIdx) → OracleInterface (pSpec2.Message i)]
  (verifier1 : OracleVerifier oSpec1 StmtIn1 OStmtIn1 StmtOut1 OStmtOut1 pSpec1)
  (verifier2 : OracleVerifier oSpec1 StmtOut1 OStmtOut1 StmtOut2 OStmtOut2 pSpec2)
  {challenges oStmt messages i}
:
  (OracleVerifier.append verifier1 verifier2).materializeOutput challenges oStmt messages i =
  verifier2.materializeOutput
    challenges.snd
    (verifier1.materializeOutput challenges.fst oStmt messages.fst)
    messages.snd
    i
:= rfl

lemma materializeOutput_append
  {OSpecIdx : Type} {oSpec : OracleSpec OSpecIdx}
  {m : ℕ}
  {Stmt : Fin (m + 2) → Type}
  {ιₛ : Fin (m + 2) → Type} {OStmt : (i : Fin (m + 2)) → ιₛ i → Type}
  (Oₛ : ∀ i, ∀ j, OracleInterface (OStmt i j))
  {arity : Fin (m + 1) → ℕ} {pSpec : ∀ i, ProtocolSpec (arity i)}
  (Oₘ : ∀ i, ∀ j, OracleInterface ((pSpec i).Message j))
  (V : (i : Fin (m + 1)) → OracleVerifier oSpec (Stmt i.castSucc) (OStmt i.castSucc)
    (Stmt i.succ) (OStmt i.succ) (pSpec i))
  (challenges : (pSpec 0 ++ₚ ProtocolSpec.seqCompose (fun i => pSpec i.succ)).Challenges)
  (oStmt : ∀ j, OStmt 0 j)
  (messages : (pSpec 0 ++ₚ ProtocolSpec.seqCompose (fun i => pSpec i.succ)).Messages)
:
  (OracleVerifier.append
    (V 0)
    (OracleVerifier.seqCompose
      (Stmt ∘ Fin.succ)
      (fun i => OStmt (Fin.succ i))
      (Oₛ := fun i => Oₛ (Fin.succ i))
      (Oₘ := fun i => Oₘ (Fin.succ i))
      (fun i => V (Fin.succ i))
    )
  ).materializeOutput
    challenges
    oStmt
    messages =
  (OracleVerifier.seqCompose
    (Oₛ := fun i => Oₛ i.succ)
    (Oₘ := fun i => Oₘ i.succ)
    (Stmt ∘ Fin.succ)
    (fun i => OStmt i.succ)
    (fun i => V i.succ)
  ).materializeOutput
    challenges.snd
    ((V 0).materializeOutput (Oₛᵢ := Oₛ 0) (Oₘ := Oₘ 0) (Oₛₒ := Oₛ 1)
      challenges.fst oStmt messages.fst)
  messages.snd
:= rfl

lemma materializeOutput_append_fixed
  {OSpecIdx : Type} {oSpec : OracleSpec OSpecIdx}
  {num_rounds : ℕ}
  {Stmt : Fin (num_rounds + 2) → Type}
  {OStmtIdx : Fin (num_rounds + 2) → Type}
  {OStmt : (round : Fin (num_rounds + 2)) → OStmtIdx round → Type}
  (OStmtInterface : ∀ round, ∀ idx, OracleInterface (OStmt round idx))
  {pSpecLength : ℕ}
  {pSpec : ProtocolSpec pSpecLength}
  (msgInterface : ∀ j, OracleInterface (pSpec.Message j))
  (V :
    (round : Fin (num_rounds + 1)) →
    OracleVerifier
      oSpec
      (Stmt round.castSucc)
      (OStmt round.castSucc)
      (Stmt round.succ)
      (OStmt round.succ)
      pSpec)
  (challenges : (pSpec ++ₚ ProtocolSpec.seqCompose (fun _ => pSpec)).Challenges)
  (oStmt : ∀ idx, OStmt 0 idx)
  (messages : (pSpec ++ₚ ProtocolSpec.seqCompose (fun _ => pSpec)).Messages)
:
  (OracleVerifier.append
    (V 0)
    (OracleVerifier.seqCompose
      (Stmt ∘ Fin.succ)
      (fun i => OStmt (Fin.succ i))
      (Oₛ := fun i => OStmtInterface (Fin.succ i))
      (Oₘ := fun _ => msgInterface)
      (fun i => V (Fin.succ i))
    )
  ).materializeOutput
    challenges
    oStmt
    messages =
  (OracleVerifier.seqCompose
    (Oₛ := fun i => OStmtInterface i.succ)
    (Oₘ := fun _ => msgInterface)
    (Stmt ∘ Fin.succ)
    (fun i => OStmt i.succ)
    (fun i => V i.succ)
  ).materializeOutput
    challenges.snd
    ((V 0).materializeOutput (Oₛᵢ := OStmtInterface 0) (Oₘ := msgInterface)
        (Oₛₒ := OStmtInterface 1)
      challenges.fst oStmt messages.fst)
  messages.snd
:= rfl


/-
Questions:
- Why is the degree fixed to 2?
-/

section

open Sumcheck.Spec

/-
`k` is the number of remaining rounds
`n` is the number of rounds already done

structure MultiRoundData (F : Type) [CommSemiring F] (n k : ℕ) where
  oracleState : ∀ (round : Fin (n + 1)) j, OracleStatementRound F n 2 round j
  challenges  : (Sumcheck.Spec.pSpec F 2 k).Challenges
  messages    : (Sumcheck.Spec.pSpec F 2 k).Messages

Maybe restate this.
-/

structure MultiRoundData (F : Type) [CommSemiring F] (n k : ℕ) (round : Fin (n + 1)) where
  oracleState : ∀ j, OracleStatementRound F n 2 round j
  challenges  : (Sumcheck.Spec.pSpec F 2 k).Challenges
  messages    : (Sumcheck.Spec.pSpec F 2 k).Messages

abbrev SingleRoundData (F : Type) [CommSemiring F] (n : ℕ) (round : Fin (n + 1)) :=
  MultiRoundData F n 1 round

variable {F : Type} [CommSemiring F]
         {m n : ℕ} {i : Fin n} {data : SingleRoundData F n i.castSucc}
         {D : Fin m ↪ F}
         {ι : Type} {oSpec : OracleSpec ι}
         {StmtIn StmtOut : Type}
         {roundIn roundOut : Fin (n + 1)}
         {round : Fin (n + 1)}
         {data : MultiRoundData F n m round}
         {dataSingle : SingleRoundData F n i.castSucc}

abbrev SumcheckVerifier
  (oSpec : OracleSpec ι)
  (F : Type) [CommSemiring F]
  (n : ℕ)
  (StmtIn : Type)
  (roundIn : Fin (n + 1)) (StmtOut : Type) (roundOut : Fin (n + 1))
:=
  OracleVerifier
    oSpec
    StmtIn
    (OracleStatementRound F n 2 roundIn)
    StmtOut
    (OracleStatementRound F n 2 roundOut)
    (SingleRound.pSpec F 2)

abbrev SumcheckVerifiers
  (oSpec : OracleSpec ι)
  (F : Type) [CommSemiring F]
  (n : ℕ)
  (Stmt : Fin (m + 1) → Type)
  (round : Fin (m + 1) → Fin (n + 1))
:=
  ∀ i : Fin m,
    SumcheckVerifier oSpec F n (Stmt i.castSucc) (round i.castSucc) (Stmt i.succ) (round i.succ)

def MultiRoundData.appendedChallenges
  (data : MultiRoundData F n m round) : Fin (round.val + m) → F
:= data.oracleState .challenges ++ᵛ (sumcheckChallenge · data.challenges)

@[simp low, grind =]
lemma MultiRoundData.appendedChallenges_castAdd {r : Fin round.val}
:
  data.appendedChallenges (.castAdd m r) = data.oracleState .challenges r
:= Fin.vappend_left _ _ r

@[simp low, grind =]
lemma MultiRoundData.appendedChallenges_natAdd {r : Fin m}
:
  data.appendedChallenges (.natAdd round.val r) = sumcheckChallenge r data.challenges
:= Fin.vappend_right _ _ r

@[grind =]
lemma MultiRoundData.appendedChallenges_left {r : Fin (round.val + m)}
  (h : r.val < round.val)
:
  data.appendedChallenges r = data.oracleState .challenges ⟨r.val, h⟩
:= Fin.vappend_left_of_lt _ _ r h

@[grind =]
lemma MultiRoundData.appendedChallenges_right {r : Fin (round + m)}
  (h : round.val ≤ r.val)
:
  data.appendedChallenges r = sumcheckChallenge ⟨↑r - ↑round, by grind⟩ data.challenges
:= by
  unfold appendedChallenges
  rw [Fin.vappend_right_of_not_lt]
  grind

@[grind =]
lemma SingleRoundData.appendedChallenges_eq_snoc :
  dataSingle.appendedChallenges =
  Fin.snoc
    (α := fun _ ↦ F)
    (dataSingle.oracleState OracleIdx.challenges)
    (sumcheckChallenge 0 dataSingle.challenges)
:= Fin.vconcat_eq_snoc _ _

noncomputable def _root_.OracleVerifier.materializeChallenges
  (verifier :
    OracleVerifier oSpec
      StmtIn (OracleStatementRound F n 2 roundIn)
      StmtOut (OracleStatementRound F n 2 roundOut)
      (Sumcheck.Spec.pSpec F 2 m))
  (data : MultiRoundData F n m roundIn)
:
  Fin roundOut.val → F
:=
  verifier.materializeOutput
    data.challenges data.oracleState data.messages OracleIdx.challenges

@[grind =]
def _root_.OracleVerifier.AppendsChallengesSingleRound
  (verifier : SumcheckVerifier oSpec F n StmtIn roundIn StmtOut roundOut)
:
  Prop
:=
  ∃ h : roundOut.val = roundIn.val + 1, -- This is just a funny looking 'dependent' `∧`
    ∀ data : SingleRoundData F n roundIn,
      verifier.materializeChallenges data = data.appendedChallenges ∘ Fin.cast h

def MultiRoundData.head (data : MultiRoundData F n (m + 1) round) : SingleRoundData F n round :=
  ⟨
    data.oracleState,
    ProtocolSpec.Challenges.fst (pSpec₂ := Sumcheck.Spec.pSpec ..) data.challenges,
    ProtocolSpec.Messages.fst (pSpec₂ := Sumcheck.Spec.pSpec ..) data.messages
  ⟩

section

variable {mid : Fin (n + 1)} {StmtMid : Type} {data : MultiRoundData F n (m + 1) roundIn}

noncomputable def MultiRoundData.tail
  (data : MultiRoundData F n (m + 1) roundIn)
  (head : SumcheckVerifier oSpec F n StmtIn roundIn StmtMid mid)
:
  MultiRoundData F n m mid
:=
  ⟨
    head.materializeOutput data.head.challenges data.head.oracleState data.head.messages,
    ProtocolSpec.Challenges.snd (pSpec₂ := Sumcheck.Spec.pSpec ..) data.challenges,
    ProtocolSpec.Messages.snd (pSpec₂ := Sumcheck.Spec.pSpec ..) data.messages
  ⟩

@[simp, grind =]
lemma materializeChallenges_append
  {head : SumcheckVerifier oSpec F n StmtIn roundIn StmtMid mid}
  {tail : OracleVerifier (StmtOut := StmtOut) (OStmtOut := OracleStatementRound F n 2 roundOut) ..}
  {data}
:
  OracleVerifier.materializeChallenges (m := m + 1) (head.append tail) data =
  tail.materializeChallenges (data.tail head)
:= rfl

end

@[grind =]
lemma materializeChallenges_left
  {verifier : SumcheckVerifier oSpec F n StmtIn roundIn StmtOut roundOut}
  (h₁ : verifier.AppendsChallengesSingleRound)
  {data : SingleRoundData _ _ roundIn}
  {r : Fin roundOut.val}
  (h₂ : r.val < roundIn.val)
:
  verifier.materializeChallenges data r = data.oracleState .challenges ⟨r.val, h₂⟩
:= by
  rcases h₁ with ⟨_, head⟩; specialize head data
  rw [head]
  grind

-- I don't want to look at it (spelling is hard)

variable [DecidableEq F] [SampleableType F]

@[grind =]
private lemma materializeChallenges_oracleVerifier_eq_snoc :
  (SingleRound.oracleVerifier F n 2 D oSpec i).materializeChallenges dataSingle =
  Fin.snoc
    (α := fun _ ↦ F)
    (dataSingle.oracleState OracleIdx.challenges)
    (sumcheckChallenge 0 dataSingle.challenges) := rfl

attribute [local grind =]
  Vector.get_mk Fin.snoc_last Fin.vappend_right_of_not_lt Fin.vappend_left_of_lt Fin.snoc_castSucc

@[simp, grind =]
lemma materializeChallenges_oracleVerifier :
  (SingleRound.oracleVerifier F n 2 D oSpec i).materializeChallenges dataSingle =
  dataSingle.appendedChallenges := by grind

@[simp, grind! .]
lemma singleRound_appendsChallenge :
  (SingleRound.oracleVerifier F n 2 D oSpec i).AppendsChallengesSingleRound :=
  ⟨rfl, fun _ ↦ materializeChallenges_oracleVerifier⟩

section

omit [DecidableEq F] [SampleableType F]

variable {round : Fin (m + 1) → Fin (n + 1)} {Stmt : Fin (m + 1) → Type}
         {verifiers : SumcheckVerifiers oSpec F n Stmt round}

lemma sizeAgrees
  (h : ∀ i : Fin m, (verifiers i).AppendsChallengesSingleRound)
:
  (round (Fin.last m)).val = (round 0).val + m
:= by
  have h {i : Fin (m + 1)} : (round i).val = (round 0).val + i.val := by
    induction i using Fin.induction <;> grind
  grind

/--
Note:
  - round's _type_ is also generalised
-/
lemma materializeChallenges_seqCompose
  {data : MultiRoundData F n m (round 0)}
  (h : ∀ i : Fin m, (verifiers i).AppendsChallengesSingleRound)
:
  (OracleVerifier.seqCompose
    Stmt
    (fun i j ↦ OracleStatementRound F n 2 (round i) j) verifiers).materializeChallenges data =
  data.appendedChallenges ∘ Fin.cast (sizeAgrees h)
:= by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext r
    let lhsLength := (round 0).val -- The ones already in end here
    by_cases eq : r.val < lhsLength
    · simp only [OracleVerifier.seqCompose_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one]
      rw [MultiRoundData.appendedChallenges_left (by grind)]
      erw [materializeChallenges_append, ih (by grind)]
      simp only [Fin.succ_last, Nat.succ_eq_add_one, Fin.succ_zero_eq_one, Function.comp_apply,
          Fin.val_cast]
      rw [MultiRoundData.appendedChallenges_left (by
        have := (h 0).1
        simp at *
        grind)]
      apply materializeChallenges_left (h 0)
    · simp only [OracleVerifier.seqCompose_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one]
      rw [MultiRoundData.appendedChallenges_right (by grind)]
      erw [materializeChallenges_append, ih (by grind)]
      simp only [Fin.succ_last, Nat.succ_eq_add_one, Fin.succ_zero_eq_one, Function.comp_apply,
          Fin.val_cast]
      -- unfold MultiRoundData.tail MultiRoundData.appendedChallenges
      by_cases eq': r.val = lhsLength
      · subst lhsLength
        simp only [eq', tsub_self, Fin.zero_eta]
        rw [MultiRoundData.appendedChallenges_left (by {
          obtain ⟨a,b⟩ := h 0
          simp at a
          grind
        })]
        simp only [MultiRoundData.tail]
        obtain ⟨a,b⟩ := h 0
        specialize b data.head
        simp only [Fin.succ_zero_eq_one, OracleVerifier.materializeChallenges, Fin.castSucc_zero,
            Fin.vsum_succ, Nat.reduceAdd, Fin.vsum_zero, Nat.add_zero] at b
        apply congrFun at b
        erw [b]
        unfold MultiRoundData.appendedChallenges
        simp only [MultiRoundData.head, Fin.vsum_succ, Nat.reduceAdd, Fin.vsum_zero, Nat.add_zero,
            Function.comp_apply]
        set previous := data.oracleState OracleIdx.challenges
        unfold OracleStatementRound at previous
        simp at previous
        rewrite [Fin.vappend_right_of_not_lt]
        · have : ∀ x : Fin 1, x = 1337 := by grind
          simp_rw [this]
          unfold sumcheckChallenge ProtocolSpec.Challenges.fst
          simp
          congr
        · simp [←eq', Fin.cast]
      · rw [MultiRoundData.appendedChallenges_right (by {
          obtain ⟨a,b⟩ := h 0
          simp at a
          grind
        })]
        obtain ⟨a,b⟩ := h 0
        simp at a
        simp only [a]
        unfold MultiRoundData.tail
        simp only
        erw [sumcheckChallenge_succ]
        rw [Fin.vappend_right_of_not_lt]
        swap
        · grind
        rfl

end

end

def output
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: OracleVerifier.LiftContextOutput
  (sumcheckLens domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds).stmt
  (
    Sumcheck.Spec.partialOracleVerifier
      (R := F)
      (deg := 2)
      (m := 2)
      (booleanDomain F)
      (n := num_vars)
      oSpec
      num_sumcheck_rounds
  )
where
  outputOracle := Sum.inr {
    materializeOutput challenges oracleStatement messages oracleIdx := match oracleIdx with
      | .CodeWord => oracleStatement .CodeWord
      | .SumcheckResult =>
        cast (by {
          -- TODO encapsulate
          aesop (add simp [sumcheckResultIdx, ProtocolSpec.sigmaMessageIdxToSeqCompose])
        }) (messages (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds))
    simulateOutputQuery challenges query :=
      let ⟨queryIdx, queryData⟩ := query
      match queryIdx with
        | .CodeWord => OracleComp.queryBind (Sum.inr (Sum.inl ⟨.CodeWord, queryData⟩)) (pure ·)
        | .SumcheckResult => OracleComp.queryBind (Sum.inr (Sum.inr
            ⟨sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds, cast (by {
              rewrite [sumcheckResultMessageType]
              rfl
            }) queryData⟩
          )) (fun data => do return (cast (by {
            simp only [ProtocolSpec.MessageIdx, ProtocolSpec.Message, OracleSpec.add_apply_inr,
                OracleInterface.toOracleSpec]
            have :
                (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds).val.splitSum.snd
                  = 0 := by
              obtain ⟨idx, h_idx⟩ := sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds
              by_contra
              have h_one : idx.splitSum.snd = 1 := by grind
              simp only [ProtocolSpec.seqCompose_dir, Nat.reduceAdd, Nat.add_zero,
                  Fin.vcons_fin_zero, Fin.vappend_zero] at h_idx
              rewrite [←idx.embedSum_splitSum, Fin.vflatten_embedSum, h_one] at h_idx
              reduce at h_idx
              simp at h_idx
            congr
            · simp only [ProtocolSpec.seqCompose_type, Nat.reduceAdd, Nat.add_zero, Nat.cast_ofNat,
                  Fin.vcons_fin_zero, Fin.vappend_zero, OracleStatementMid]
              rewrite [
                ←Fin.embedSum_splitSum
                  (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds).val,
                this,
                Fin.vflatten_embedSum
              ]
              rfl
            · simp only [ProtocolSpec.instOracleInterfaceMessageSeqCompose, Nat.reduceAdd,
                  Nat.add_zero, Fin.vcons_fin_zero, Nat.cast_ofNat, Fin.vappend_zero,
                  Fin.fflatten₂_eq_splitSum]
              rw! [this]
              simp only [Fin.isValue, Sumcheck.Spec.SingleRound.instOracleInterfaceMessagePSpec,
                  ProtocolSpec.instOracleInterfaceMessageAppend, Nat.reduceAdd, Nat.add_zero,
                  Fin.vcons_fin_zero, Nat.cast_ofNat, Fin.vappend_zero,
                  Sumcheck.Spec.SingleRound.instOI₂, Sumcheck.Spec.SingleRound.instOI₁,
                  ProtocolSpec.instOracleInterfaceMessageMkVconsDirectionP_to_VVempty,
                  ProtocolSpec.MessageIdx, ProtocolSpec.Message,
                  OracleInterface.instPolynomialDegreeLE, bind_pure_comp, Fin.fappend₂_zero,
                  Fin.fappend₂_succ, Fin.fconcat₂, Fin.reduceLast, Fin.fcons₂_zero, cast_eq]
              have {Y Z} (y : Y) (z : Z) : (fun x => y) z = y := rfl
              rewrite [←this (OracleStatement.oracleInterfaceMid _ _)
                (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds).2]
              clear this
              set lhs_fun := fun h' ↦ {
                Query := F
                toOC := _
                : OracleInterface _
              }
              set lhs_fun_cast := cast _ lhs_fun
              set rhs_fun := fun x ↦ OracleStatement.oracleInterfaceMid domain _
              apply heq_apply
              · rfl
              · congr
                simp only [ProtocolSpec.seqCompose_type, Nat.reduceAdd, Nat.add_zero,
                    Nat.cast_ofNat, Fin.vcons_fin_zero, Fin.vappend_zero]
                rewrite [←Fin.embedSum_splitSum (sumcheckResultIdx _ _ _).val,
                  Fin.vflatten_embedSum]
                rewrite [this]
                reduce
                rfl
              · subst lhs_fun_cast
                apply (cast_heq_iff_heq _ _ _).mpr
                subst lhs_fun
                subst rhs_fun
                apply heq_funext
                · simp only [Fin.isValue, ProtocolSpec.seqCompose_dir, Nat.reduceAdd, Nat.add_zero,
                    Fin.vcons_fin_zero, Fin.vappend_zero, eq_iff_iff]
                  rewrite [←Fin.embedSum_splitSum (sumcheckResultIdx _ _ _).val,
                    Fin.vflatten_embedSum]
                  simp [this]
                · rfl
                · intro h h' heq
                  rfl
              · rfl
            · apply (cast_heq_iff_heq (a := queryData) _ _).mpr
              rfl
          }) data))
    simulateOutputQuery_eq challenges oStmt messages q := by
      obtain ⟨queryIdx, queryData⟩ := q
      fin_cases queryIdx
      · rfl
      · simp only [Fin.reduceFinMk, Fin.isValue, ProtocolSpec.MessageIdx, ProtocolSpec.Message,
          OracleSpec.add_apply_inr, PFunctor.FreeM.liftBind_eq, OracleSpec.ofPFunctor_toPFunctor,
          PFunctor.FreeM.bind_eq_bind, bind_pure_comp, simulateQ_map]
        rewrite [answer_cast, pure_cast]
        cbv
        simp only [Fin.isValue, Nat.reduceAdd, Nat.add_zero, Fin.vcons_fin_zero, Nat.cast_ofNat,
            Fin.vappend_zero, PFunctor.FreeM.pure_eq_pure]
        convert pure_cast _ _ _ _
        · simp [cast]
          rfl
  }

  materialize_eq := by
    intro _outerStatement challenges outerOracleStatement messages
    funext idx
    fin_cases idx
    · rfl
    · have := Sumcheck.Spec.partialOracleVerifier_materializeOutput_responsePoly_last
      apply eq_of_heq
      apply HEq.trans _ (this _ _ _ _ _ _ _ _ _ _).symm
      · grind
      · simp [OracleVerifier.materializeOutputOracle]
        rfl

#check Sumcheck.Spec.oracleVerifier
noncomputable def sumcheckReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: OracleReduction
    oSpec
    (StmtIn := Statement F num_vars)
    (OStmtIn := OracleStatementPre domain)
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := (Statement F num_vars) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OStmtOut := OracleStatementMid domain)
    (WitOut := WitnessPreSumcheck F num_vars)
    (Sumcheck.Spec.pSpec F (deg := 2) num_sumcheck_rounds)
:= (
  /-
  (Establish: presumcheck verify does nothing, then this guy, then the rest verifier)

  5.1. (Decision phase)
  1. Check initial sumcheck:
  a) Check that Σ_{b∈{0,1}} h_hat_{{0, 1}}(b) = σ₀.
  b) Check that Σ_{b∈{0,1}} h_hat_{{0, ℓ}}(b) = h_hat_{{0, ℓ - 1}}(α₀, ℓ-1) for ℓ ∈ {2, ..., k₀}

  Trace:
    1. `Sumcheck.Spec.partialOracleReduction`
    2. `oracleReduction_verifier_eq_oracleVerifier`
    3. `Sumcheck.Spec.oracleVerifier`
    4. `Sumcheck.Spec.partialOracleVerifier`
    5. `SingleRound.oracleVerifier`
    6. `Simple.oracleVerifier`

  I am not checking how the sumcheck check is implemented, but we're probably calling it wrong.

  `Sumcheck.Spec.SingleRound.Simple.oracleVerifier :`
  `(R : Type) = F`
  `[CommSemiring R]`
  `(deg : ℕ) = 2` -- TODO(probably not a bug) - is this ok because we multiply a (multi)linear poly with (multi)linear weight?
  `{m : ℕ} = 2^log_order` -- TODO(bug?), the paper says `b∈{0,1}`
  `(D : Fin m ↪ R) = ↑domain` -- TODO(bug?), and I guess not the smooth Cosette domain, but just
                              -- something silly like x : Fun m ↦ match x with | 0 ↦ (0 : R) | 1 → 1
  `{ι : Type}`
  `(oSpec : OracleSpec ι) [DecidableEq R]`
  -/
  Sumcheck.Spec.partialOracleReduction
    (R := F)
    (deg := 2)
    (m := 2)
    (booleanDomain F)
    (n := num_vars)
    oSpec
    num_sumcheck_rounds
  ).liftContext (
    sumcheckLens
      domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  ) (
    output
      oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  )

def restPSpec
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
: ProtocolSpec 4 :=
  (pSpec.sendFoldedFunction domain num_sumcheck_rounds) ++ₚ
  (pSpec.outOfDomainSample F) ++ₚ
  (pSpec.outOfDomainAnswer F) ++ₚ
  (pSpec.shiftQueriesAndCombinationRandomness num_sumcheck_rounds num_queries domain)

def restPSpec.foldedFunction
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).MessageIdx := ⟨0, rfl⟩
def restPSpec.outOfDomainSample
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).ChallengeIdx := ⟨1, rfl⟩
def restPSpec.outOfDomainAnswer
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).MessageIdx := ⟨2, rfl⟩
def restPSpec.shiftQueriesAndCombinationRandomness
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ}
: (restPSpec domain num_sumcheck_rounds num_queries).ChallengeIdx := ⟨3, rfl⟩


instance restPSpecInstance
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
  (idx : (restPSpec domain num_sumcheck_rounds num_queries).MessageIdx)
: OracleInterface ((restPSpec domain num_sumcheck_rounds num_queries).Message idx)
where
  Query := match idx with
    | ⟨0, _⟩ =>  domain.subdomain num_sumcheck_rounds.1
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => Unit
    | ⟨3, h⟩ => nomatch h
  toOC.spec := match idx with
    | ⟨0, _⟩ =>  fun _ => F
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun _ => F
    | ⟨3, h⟩ => nomatch h
  toOC.impl := match idx with
    | ⟨0, _⟩ => fun point => do
      let folded_function ← read
      return (folded_function point)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun _ => do
      let answer ← read
      return answer
    | ⟨3, h⟩ => nomatch h

open Polynomial MvPolynomial in
structure ProverStateRound0
  {F : Type} [Field F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]

open Polynomial MvPolynomial in
structure ProverStateRound1
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  h_hat_k : F⦃≤ 2⦄[X]

open Polynomial MvPolynomial in
structure ProverStateRound2
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  z0 : Fin (num_vars - num_sumcheck_rounds) → F

open Polynomial MvPolynomial in
structure ProverStateRound3
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  y : F
  z0 : Fin (num_vars - num_sumcheck_rounds) → F

open Polynomial MvPolynomial in
structure ProverStateRound4
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (num_queries : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : (domain.subdomain num_sumcheck_rounds) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  γ : F
  h_hat_k : F⦃≤ 2⦄[X]
  ω_hat : F⦃≤ 1⦄[X Fin (num_vars + 1)]
  y : F
  zs : Fin (num_queries + 1) → Fin (num_vars - num_sumcheck_rounds) → F


section WeightPolynomialDegree

open MvPolynomial

/-- A product of polynomials of degree at most one in `v`, at most one of which involves `v`,
has degree at most one in `v`. -/
private theorem degreeOf_prod_le_one_of_unique {σ ι F : Type} [CommRing F]
    (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ F)
    (hf : ∀ i ∈ s, degreeOf v (f i) ≤ 1)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, degreeOf v (f i) ≠ 0 → degreeOf v (f j) ≠ 0 → i = j) :
    degreeOf v (∏ i ∈ s, f i) ≤ 1 := by
  refine (degreeOf_prod_le v s f).trans ?_
  by_cases h : ∃ i ∈ s, degreeOf v (f i) ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra hj'
      exact hji (huniq j hj i hi hj' hne)]
    exact hf i hi
  · push Not at h
    simp [Finset.sum_eq_zero h]

/-- Substituting polynomials of degree at most one in each variable, no two of which share a
variable, into a polynomial of degree at most one in each variable gives a polynomial of degree
at most one in each variable. -/
theorem eval₂_C_mem_restrictDegree_one {σ τ F : Type} [CommRing F]
    (p : MvPolynomial σ F) (hp : p ∈ restrictDegree σ F 1)
    (φ : σ → MvPolynomial τ F)
    (hφ : ∀ i v, degreeOf v (φ i) ≤ 1)
    (huniq : ∀ v i j, degreeOf v (φ i) ≠ 0 → degreeOf v (φ j) ≠ 0 → i = j) :
    eval₂ C φ p ∈ restrictDegree τ F 1 := by
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro v
  rw [eval₂_eq]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hd1 : ∀ i, d i ≤ 1 := (mem_restrictDegree _ _ _).mp hp d hd
  have hpow : ∀ i, degreeOf v (φ i ^ d i) ≤ d i * degreeOf v (φ i) :=
    fun i => degreeOf_pow_le v (φ i) (d i)
  refine degreeOf_prod_le_one_of_unique v _ _ (fun i _ => ?_) (fun i _ j _ hi hj => ?_)
  · exact (hpow i).trans (by nlinarith [hd1 i, hφ i v])
  · refine huniq v i j (fun h => hi ?_) (fun h => hj ?_)
    · exact Nat.le_zero.mp (by simpa [h] using hpow i)
    · exact Nat.le_zero.mp (by simpa [h] using hpow j)

private theorem degreeOf_eqFactor_le {n : ℕ} {F : Type} [Field F]
    (b : F) (a v : Fin n) :
    degreeOf v (C b * X a + (1 - C b) * (1 - X a) : MvPolynomial (Fin n) F) ≤
      if v = a then 1 else 0 := by
  have : (C b * X a + (1 - C b) * (1 - X a) : MvPolynomial (Fin n) F) =
      C (2 * b - 1) * X a + C (1 - b) := by
    simp only [map_sub, map_mul, map_one, map_ofNat]
    ring
  rw [this]
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v _).trans ?_
  rw [degreeOf_X]

/-- The weight polynomial produced by the WHIR prover,
`ŵ(Z, α, X) + Z · ∑ᵢ γ^(i+1) · eq(zᵢ, X)`, is multilinear. -/
theorem whirWeightPolynomial_mem_restrictDegree_one {F : Type} [Field F]
    {n k q : ℕ}
    (ω : MvPolynomial (Fin (n + 1)) F) (hω : ω ∈ restrictDegree (Fin (n + 1)) F 1)
    (α : Fin k → F) (zs : Fin (q + 1) → Fin (n - k) → F) (γ : F) :
    eval₂ C
        (Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
          then C (α ⟨x.val, h⟩)
          else X (Fin.mk (x.val - k + 1) (by omega))) :
          Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) ω +
      X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ))
      ∈ restrictDegree (Fin (n - k + 1)) F 1 := by
  refine Submodule.add_mem _ ?_ ?_
  · refine eval₂_C_mem_restrictDegree_one ω hω _ ?_ ?_
    · intro i v
      refine Fin.cases ?_ (fun x => ?_) i
      · simp only [Fin.cases_zero, degreeOf_X]; split <;> omega
      · simp only [Fin.cases_succ]
        split
        · simp [degreeOf_C]
        · rw [degreeOf_X]; split <;> omega
    · -- A variable `v` occurs in the `i`-th substituted polynomial only if `v = i - k`, and
      -- then `i = 0` or `k < i`; this pins down `i`.
      have key : ∀ (i : Fin (n + 1)) (v : Fin (n - k + 1)),
          degreeOf v ((Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
            then C (α ⟨x.val, h⟩)
            else X (Fin.mk (x.val - k + 1) (by omega))) :
            Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) i) ≠ 0 →
          v.val = i.val - k ∧ (i.val = 0 ∨ k < i.val) := by
        intro i v
        refine Fin.cases ?_ (fun x => ?_) i
        · simp only [Fin.cases_zero, degreeOf_X]
          split_ifs with h <;> simp [h]
        · simp only [Fin.cases_succ]
          split_ifs with h
          · simp [degreeOf_C]
          · rw [degreeOf_X]
            split_ifs with h''
            · intro; subst h''; simp; omega
            · simp
      intro v i j hi hj
      obtain ⟨hi1, hi2⟩ := key i v hi
      obtain ⟨hj1, hj2⟩ := key j v hj
      ext; omega
  · rw [mem_restrictDegree_iff_degreeOf_le]
    intro v
    -- Each `eq` term has degree at most one in every variable, and does not involve `Z = X 0`.
    have heq : ∀ i, degreeOf v (∏ j : Fin (n - k),
        (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ) :
          MvPolynomial (Fin (n - k + 1)) F)) ≤ if v = 0 then 0 else 1 := by
      intro i
      split_ifs with hv
      · refine (degreeOf_prod_le v _ _).trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_))
        have := degreeOf_eqFactor_le (zs i j) j.succ v
        have hne : v ≠ j.succ := by rw [hv]; exact (Fin.succ_ne_zero j).symm
        simp only [hne, ↓reduceIte] at this
        omega
      · refine degreeOf_prod_le_one_of_unique v _ _ (fun j _ => ?_) (fun j _ j' _ h h' => ?_)
        · exact (degreeOf_eqFactor_le _ _ v).trans (by split <;> omega)
        · have a := degreeOf_eqFactor_le (zs i j) j.succ v
          have b := degreeOf_eqFactor_le (zs i j') j'.succ v
          split_ifs at a b with ha hb <;> try omega
          exact Fin.succ_injective _ (ha.symm.trans hb)
    have hsum : degreeOf v (∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ) :
          MvPolynomial (Fin (n - k + 1)) F)) ≤ if v = 0 then 0 else 1 := by
      refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
      rw [← C_pow]
      exact (degreeOf_C_mul_le _ v _).trans (heq i)
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_X]
    split_ifs at hsum ⊢ <;> omega

end WeightPolynomialDegree

open MvPolynomial in
noncomputable def restProver
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ)
:
  OracleProver
    oSpec
    (Statement F num_vars × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementMid domain)
    (WitnessPreSumcheck F num_vars)
    (Statement F (num_vars - num_sumcheck_rounds))
    (OracleStatementPre (Domain.CosetFftDomain.subdomain domain num_sumcheck_rounds.1))
    (WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (restPSpec domain num_sumcheck_rounds num_queries)
where
  PrvState (round : Fin 5) := match round with
    | 0 => ProverStateRound0 domain num_sumcheck_rounds num_vars
    | 1 => ProverStateRound1 domain num_sumcheck_rounds num_vars
    | 2 => ProverStateRound2 domain num_sumcheck_rounds num_vars
    | 3 => ProverStateRound3 domain num_sumcheck_rounds num_vars
    | 4 => ProverStateRound4 domain num_sumcheck_rounds num_vars num_queries

  input ins :=
    let whir_statement := ins.1.1.1
    let sumcheck_statement := ins.1.1.2
    let oracle_statement := ins.1.2
    let witness := ins.2
    {
      α := sumcheck_statement.challenges
      f_hat := witness.f_hat
      h_hat_k := oracle_statement .SumcheckResult
      ω_hat := whir_statement.weightPolynomial
    }

  sendMessage msgIdx state := match msgIdx with
    | ⟨0, h⟩ => do -- send folded function
      let alpha := state.α -- Fin num_sumcheck_rounds → F
                         -- challenges from sumcheck
      let f_hat := state.f_hat
      let g_hat_val : F[X Fin (num_vars - ↑num_sumcheck_rounds)] :=
        MvPolynomial.eval₂
          MvPolynomial.C
          (fun v ↦
            if h : v.val < num_sumcheck_rounds.val
            then MvPolynomial.C (alpha ⟨v.val, h⟩)
            else MvPolynomial.X ⟨v.val - num_sumcheck_rounds, by grind⟩
          )
          f_hat.1
      let g_hat  :=
        ⟨
          g_hat_val,
          by
            rw [MvPolynomial.mem_restrictDegree_iff_degreeOf_le]
            dsimp [g_hat_val]
            intros i
            have h := f_hat.2
            unfold MvPolynomial.eval₂
            rw [MvPolynomial.degreeOf_le_iff]
            simp only [dite_pow, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_finsuppSum,
              Finsupp.sum_apply, coeff_C_mul, ne_eq]
            intros m h'
            rw [sum_def] at h'
            rcases Finset.exists_ne_zero_of_sum_ne_zero h' with ⟨m', m'_in, h'⟩
            simp only [ne_eq, mul_eq_zero, not_or] at h'
            obtain ⟨m'_is_f_hat_coeff, h'⟩ := h'
            simp only [Finsupp.prod] at h'
            have :
              (∏ x ∈ m'.support,
                if h : ↑x < num_sumcheck_rounds.1
                then C (alpha ⟨↑x, h⟩) ^ m' x
                else
                  (X (⟨x.1 - num_sumcheck_rounds.1, by grind⟩ :
                    Fin (num_vars - num_sumcheck_rounds.1)) :
                    F[X Fin (num_vars - num_sumcheck_rounds.1)]) ^ m' x) =
                  MvPolynomial.monomial
                    (∑ x ∈ m'.support,
                      if h : ↑x < num_sumcheck_rounds.1 then 0
                      else Finsupp.single
                        (⟨x.1 - num_sumcheck_rounds.1, by grind⟩ :
                          Fin (num_vars - num_sumcheck_rounds.1)) (m' x))
                    (∏ x ∈ m'.support,
                      if h : ↑x < num_sumcheck_rounds.1 then alpha ⟨↑x, h⟩ ^ m' x else 1) := by
              rw [monomial_sum_prod]
              refine Finset.prod_congr rfl fun x _ => ?_
              split_ifs
              · rw [← C_pow, C_apply]
              · rw [MvPolynomial.X_pow_eq_monomial]
            rw [this, coeff_monomial] at h'
            split_ifs at h' with h''
            · rw [← h'', Finsupp.finsetSum_apply]
              rw [Finset.sum_eq_single ⟨i.1 + num_sumcheck_rounds.1, by omega⟩]
              · simp only [add_lt_iff_neg_right, not_lt_zero, ↓reduceDIte, add_tsub_cancel_right,
                Fin.eta, Finsupp.single_eq_same, ge_iff_le]
                apply (mem_restrictDegree _ _ _).mp h m' m'_in
              · intro x _ h''
                split
                · rfl
                · rw [Finsupp.single_apply]
                  split_ifs with hi
                  · exfalso
                    apply h''
                    ext
                    simp only [Fin.ext_iff] at hi
                    simp only
                    omega
                  · rfl
              · intro h''
                rw [Finsupp.notMem_support_iff.mp h'']
                simp
            · simp at h'
        ⟩
      let g : domain.subdomain num_sumcheck_rounds.1 → F := fun x =>
        MvPolynomial.eval (fun i ↦ (x : F) ^ (2 ^ i.1)) g_hat.1
      let msg := g
      let newState := {
        α := state.α
        f_hat := f_hat
        g := g
        g_hat := g_hat
        h_hat_k := state.h_hat_k
        ω_hat := state.ω_hat
      }
      return (msg, newState)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, h⟩ => do -- out of domain answer
      let g_hat := state.g_hat
      let z0 := state.z0
      let y0 : F := MvPolynomial.eval z0 g_hat
      let newState := {
        α := state.α
        f_hat := state.f_hat
        g := state.g
        g_hat := state.g_hat
        h_hat_k := state.h_hat_k
        ω_hat := state.ω_hat
        y := y0
        z0 := state.z0
      }
      return (y0, newState)
    | ⟨3, h⟩ => nomatch h

  receiveChallenge msgIdx state := match msgIdx with
    | ⟨0, h⟩ => nomatch h
    | ⟨1, h⟩ => do -- receive out of domain sample
      return fun challenge => (
        let z0 : F := challenge
        let z0 : Fin (num_vars - ↑num_sumcheck_rounds) → F :=
          fun i ↦ z0 ^ (2 ^ i.1)
        let newState := {
          α := state.α
          f_hat := state.f_hat
          g := state.g
          g_hat := state.g_hat
          h_hat_k := state.h_hat_k
          ω_hat := state.ω_hat
          z0 := z0
        }
        newState
      )
    | ⟨2, h⟩ => nomatch h
    | ⟨3, h⟩ => do
      return fun challenge => (
        let zs := challenge.1
        let zs := Fin.cases state.z0 (fun i e ↦ (zs i) ^ (2 ^ e.1))
        let γ := challenge.2
        let newState := {
          α := state.α
          γ := γ
          f_hat := state.f_hat
          g := state.g
          g_hat := state.g_hat
          h_hat_k := state.h_hat_k
          ω_hat := state.ω_hat
          y := state.y
          zs := zs
        }
        newState -- set up for next round
      )

  output state := do
    -- Fold(f, α)(z) = ĝ(pow(z, m - k)), see
    -- `ProximityGap.iteratedFoldWord_eq_evalOnPoints_powAlgHom` (Claim 4.15 of [ACFY24])
    let ys : Vector F (num_queries + 1) := Vector.cast (by grind) (
      #v[state.y] ++
      Vector.ofFn (fun j : Fin num_queries => MvPolynomial.eval (state.zs j.succ) state.g_hat.val)
    )
    let γ : F := state.γ
    let α_k : F := state.α ⟨num_sumcheck_rounds.val - 1, by grind⟩
    let h_hat_k := state.h_hat_k.val
    let sum := (ys.mapIdx (fun idx y =>
      let pow := (List.replicate (idx + 1) γ).prod
      pow * y
    )).sum
    let newTarget := Polynomial.eval α_k h_hat_k + sum
    let zs := state.zs
    let αs_poly : Fin num_sumcheck_rounds → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      fun i => MvPolynomial.C (state.α i)
    let w_hat_vars : Fin (num_vars + 1) → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      Fin.cases
        (MvPolynomial.X 0)
        (fun (x : Fin num_vars) => if h : x.val < num_sumcheck_rounds
          then αs_poly ⟨x.val, h⟩
          else MvPolynomial.X (Fin.mk (x.val - num_sumcheck_rounds + 1) (by grind))
        )
    let specialisedWeightPolynomial : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      MvPolynomial.eval₂ MvPolynomial.C w_hat_vars state.ω_hat.val
    let γ_poly : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := MvPolynomial.C γ
    let eq : Fin (num_queries + 1) → F[X Fin (num_vars - num_sumcheck_rounds + 1)] := fun i =>
      ∏ (j : Fin (num_vars - num_sumcheck_rounds)), (
        let b := MvPolynomial.C (zs i j)
        let z := MvPolynomial.X j.succ
        b * z + (1 - b) * (1 - z)
      )
    let sum : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      MvPolynomial.X 0 * ∑ (i : Fin (num_queries + 1)), γ_poly ^ (i.val + 1) * eq i
    let newWeightPolynomial : F⦃≤1⦄[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
      ⟨specialisedWeightPolynomial + sum,
        whirWeightPolynomial_mem_restrictDegree_one _ state.ω_hat.2 state.α zs γ⟩
    let newCodeWord := state.g
    let newCodeWordPolynomial := state.g_hat
    let statement := {
      target := newTarget
      weightPolynomial := newWeightPolynomial
    }
    let oracleStatement := fun idx => match idx with
      | .CodeWord => newCodeWord
    let witness := {
      f_hat := state.g_hat
    }
    return ((statement, oracleStatement), witness)

section WeightPolynomialEval

open MvPolynomial

/-- Evaluating the WHIR weight polynomial `ŵ(Z, α, X) + Z · ∑ᵢ γ^(i+1) · eq(zᵢ, X)` at a point
`(Z, X)` agrees with evaluating `ŵ` at `(Z, α, X)` and the `eq` terms at `X` separately. -/
theorem whirWeightPolynomial_eval {F : Type} [Field F] {n k q : ℕ} (hk : k ≤ n)
    (ω : MvPolynomial (Fin (n + 1)) F) (α : Fin k → F) (zs : Fin (q + 1) → Fin (n - k) → F)
    (γ : F) (args : Fin (n - k + 1) → F) :
    eval args
      (eval₂ C
        (Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
          then C (α ⟨x.val, h⟩)
          else X (Fin.mk (x.val - k + 1) (by omega))) :
          Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) ω +
      X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ))) =
    eval (fun i => Fin.cases (args 0)
        (fun idx => Fin.append α (fun j => args j.succ) (Fin.cast (by omega) idx)) i) ω +
      args 0 * ∑ i : Fin (q + 1), γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (zs i j * args j.succ + (1 - zs i j) * (1 - args j.succ)) := by
  have heval : ∀ (φ : Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) (p : MvPolynomial _ F),
      eval args (eval₂ C φ p) = eval (fun i => eval args (φ i)) p := by
    intro φ p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [eval_add, heval]
  congr 2
  · congr 1
    funext i
    refine Fin.cases ?_ (fun x => ?_) i
    · simp
    · simp only [Fin.cases_succ]
      split_ifs with h
      · rw [eval_C]
        exact (Fin.append_left α _ ⟨x.val, h⟩).symm
      · rw [eval_X]
        have := Fin.append_right α (fun j => args j.succ) ⟨x.val - k, by omega⟩
        rw [show (Fin.cast (by omega) x : Fin (k + (n - k))) = Fin.natAdd k ⟨x.val - k, by omega⟩
          from Fin.ext (by simp; omega), this]
        rfl
  · simp

end WeightPolynomialEval

section SimOracle2

open OracleSpec OracleComp

variable {ι : Type} {oSpec : OracleSpec ι}
  {ι₁ : Type} {T₁ : ι₁ → Type} [∀ i, OracleInterface (T₁ i)]
  {ι₂ : Type} {T₂ : ι₂ → Type} [∀ i, OracleInterface (T₂ i)]

/-- Simulating a query to a statement oracle with `simOracle2` answers it from that oracle. -/
theorem simulateQ_simOracle2_queryBind_stmt (t₁ : ∀ i, T₁ i) (t₂ : ∀ i, T₂ i) {α : Type}
    (i : ι₁) (q : OracleInterface.Query (T₁ i))
    (k : _ → OracleComp (oSpec + ([T₁]ₒ + [T₂]ₒ)) α) :
    simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (OracleComp.queryBind (Sum.inr (Sum.inl ⟨i, q⟩)) k) =
      simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (k (OracleInterface.answer (t₁ i) q)) := by
  rw [show OracleComp.queryBind (Sum.inr (Sum.inl ⟨i, q⟩)) k =
      liftM ((oSpec + ([T₁]ₒ + [T₂]ₒ)).query (Sum.inr (Sum.inl ⟨i, q⟩))) >>= k from rfl,
    simulateQ_bind, simulateQ_spec_query]
  simp only [OracleInterface.simOracle2, QueryImpl.addLift_def, QueryImpl.add_apply_inr,
    QueryImpl.liftTarget_apply]
  exact pure_bind _ _

/-- Simulating a query to a message oracle with `simOracle2` answers it from that message. -/
theorem simulateQ_simOracle2_queryBind_msg (t₁ : ∀ i, T₁ i) (t₂ : ∀ i, T₂ i) {α : Type}
    (i : ι₂) (q : OracleInterface.Query (T₂ i))
    (k : _ → OracleComp (oSpec + ([T₁]ₒ + [T₂]ₒ)) α) :
    simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (OracleComp.queryBind (Sum.inr (Sum.inr ⟨i, q⟩)) k) =
      simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (k (OracleInterface.answer (t₂ i) q)) := by
  rw [show OracleComp.queryBind (Sum.inr (Sum.inr ⟨i, q⟩)) k =
      liftM ((oSpec + ([T₁]ₒ + [T₂]ₒ)).query (Sum.inr (Sum.inr ⟨i, q⟩))) >>= k from rfl,
    simulateQ_bind, simulateQ_spec_query]
  simp only [OracleInterface.simOracle2, QueryImpl.addLift_def, QueryImpl.add_apply_inr,
    QueryImpl.liftTarget_apply]
  exact pure_bind _ _

end SimOracle2

/-- `simulateQ` of a `Vector.mapM` whose every step simulates to a pure value is pure. -/
theorem simulateQ_vector_mapM_of_pure {ι : Type} {spec : OracleSpec ι} {r : Type → Type}
    [Monad r] [LawfulMonad r] (impl : QueryImpl spec r) {α β : Type} {n : ℕ}
    (f : α → OracleComp spec β) (g : α → β) (hf : ∀ a, simulateQ impl (f a) = pure (g a))
    (xs : Vector α n) :
    simulateQ impl (xs.mapM f) = pure (xs.map g) := by
  apply Vector.map_toArray_inj.mp
  rw [← simulateQ_map, Vector.toArray_mapM, Array.mapM_eq_mapM_toList, simulateQ_map,
    simulateQ_list_mapM]
  simp only [hf, List.mapM_pure, map_pure, Vector.toArray_map]
  exact congrArg pure (Array.ext' (by simp))

section SubdomainSqrt

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} [NeZero log_order]
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {m : Type → Type} [Monad m]

@[grind =]
theorem mem_subdomain_one_iff_exists_sq {x : F} :
  x ∈ (domain.subdomain 1).toFinset ↔ ∃ y : domain, y.1 * y.1 = x := by
  open Domain CosetFftDomainClass in
  rw [CosetFftDomain.mem_toFinset_iff_mem]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      root_exists (ω := domain) (i := 0) (j := 1) NeZero.one_le (by simpa using hx)
    exact ⟨⟨y, CosetFftDomain.mem_toFinset_iff_mem.2 (mem_subdomain_0_iff_mem.1 hy)⟩, by ring⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    simpa [← pow_two] using pow_mem_subdomain_of_mem_subdomain_0 (ω := domain) (i := 1)
      NeZero.one_le (mem_subdomain_0_iff_mem.2 (CosetFftDomain.mem_toFinset_iff_mem.1 hy))

noncomputable def subdomainSqrt
  (z : domain.subdomain 1) : domain := (mem_subdomain_one_iff_exists_sq.1 z.2).choose

namespace IKnowWhatIamDoing

scoped prefix:max "√" => subdomainSqrt

scoped instance (priority := low) instNegDomain : Neg domain where
  neg x :=
    ⟨
      -x.1,
      Domain.CosetFftDomain.mem_toFinset_iff_mem.2
        (Domain.CosetFftDomainClass.neg_mem_domain_of_mem
          (Domain.CosetFftDomain.mem_toFinset_iff_mem.1 x.2))
    ⟩

@[simp, grind _=_]
lemma neg_domain_val {x : domain} : (-x).1 = -x.1 := rfl

end IKnowWhatIamDoing

open IKnowWhatIamDoing in
omit [NeZero log_order] in
/--
Paper's `Fold`.
The `domain` has a square root of `z`, so I noncomputably choose the one I want,
because I am evil 😈.

Junk value `0` when `log_order = 0`, where `domain` has a single point and no square roots.
-/
noncomputable def foldAtPoint
  (f : domain → m F) -- codeword
  (α : F) -- challenge
  (z : domain.subdomain 1) -- evaluation_point
  : m F :=
  if h : log_order = 0 then pure 0 else
  haveI : NeZero log_order := ⟨h⟩
  do
  let x   : domain := √z
  let fx  : F      ← f x
  let fy  : F      ← f (-x)
  let lhs : F      := (fx + fy) / 2
  let rhs : F      := α * ((fx - fy) / (2 * x))
  return lhs + rhs

omit [NeZero log_order] in
/--
Paper's hidden recursive `Fold`. Who's evil 😈 now...

> For k ≤ m and α=(α1,...,αk) ∈ Fk we define Fold(f,α): L(2k) → F to equal Fold(f,α) := fk
> where fk is defined recursively as follows: f0 := f, and fi := Fold(fi−1,αi).
> For a set S ⊆ FL we sometimes denote Fold(S,α) := {Fold(f,α) | f ∈ S}.
-/
noncomputable def foldAtPointRec
  (f : domain → m F) -- codeword
  (k : ℕ) -- folding_factor
  (α : Fin k → F) -- challenges
  (z : domain.subdomain k) -- evaluation_point
  : m F :=
  match k with
  | 0 => f ⟨z.1, by simpa using z.2⟩
  | k + 1 =>
    foldAtPoint
      (foldAtPointRec f k (Fin.init α))
      (α (Fin.last k))
      ⟨z.1, by simp⟩

end SubdomainSqrt

section Accessors

variable {OSpecIdx : Type} {oSpec : OracleSpec OSpecIdx}
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ} {num_sumcheck_rounds : Fin (num_vars + 1)} {num_queries : ℕ}

abbrev Oracle
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :=
  OracleComp (
    oSpec +
    ([OracleStatementMid domain]ₒ +
    [(restPSpec domain num_sumcheck_rounds num_queries).Message]ₒ)
  )

namespace Oracle

/-- `fᵢ₋₁(x)` -/
def codeWord (x : domain) : Oracle oSpec domain num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inl ⟨.CodeWord, x⟩)) pure

/-- `hᵢ₋₁,ₖᵢ₋₁(x)` -/
def sumcheckResult (x : F) : Oracle oSpec domain num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inl ⟨.SumcheckResult, x⟩)) pure

/-- `yᵢ,₀` -/
def outOfDomainAnswer : Oracle oSpec domain num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inr ⟨restPSpec.outOfDomainAnswer, ()⟩)) pure

end Oracle

namespace Challenges

def shiftQueries (challenges : (restPSpec domain num_sumcheck_rounds num_queries).Challenges) :
  Fin num_queries → domain.subdomain num_sumcheck_rounds :=
  (challenges restPSpec.shiftQueriesAndCombinationRandomness).1

def combinationRandomness
  (challenges : (restPSpec domain num_sumcheck_rounds num_queries).Challenges) : F :=
  (challenges restPSpec.shiftQueriesAndCombinationRandomness).2

end Challenges

end Accessors

open Polynomial MvPolynomial in
noncomputable def restVerifier
  {OSpecIdx : Type} (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ)
:
  OracleVerifier
    oSpec
    (Statement F num_vars × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementMid domain)
    (Statement F (num_vars - num_sumcheck_rounds))
    (OracleStatementPre (Domain.CosetFftDomain.subdomain domain num_sumcheck_rounds.1))
    (restPSpec domain num_sumcheck_rounds num_queries) :=
    letI Pythia := Oracle oSpec domain num_sumcheck_rounds num_queries
    {
      verify statement challenges := do
        /-
          2. Check main loop: For i = 1, ..., M - 1:
        -/
        /-
          top level function params:
          domain - `L` with `2^log_order` points
          num_vars - `m`, the number of variables of `f_hat`
          num_sumcheck_rounds - `k`, the folding factor
          num_queries - `t` (look into this)

          this function params:
          statement = whirStuff × sumcheckStuff
          whirStuff = `σ` (target value) and `w_hat` (the weights)
          sumcheckStuff = `α` - challenges, and the 'new' target `h_hatₖ(αₖ)`

          challenges
            - 0 - foldedFunction
            - 1 - outOfDomainSample
            - 2 - outOfDomainAnswer
            - 3 - shiftQueriesAndCombinationRandomness
                - `Fin num_queries → ↥(Domain.CosetFftDomain.toFinset (Domain.CosetFftDomain.subdomain domain ↑num_sumcheck_rounds))`
                - ???? (of type `F`) - combination randomness?

          from monad:
            Query :=
            - not sure yet
            | ⟨0, _⟩ => domain.subdomain 1 → F
            - a unit?
            | ⟨2, _⟩ => Unit → F

          - `f`
          `| .CodeWord => OracleStatement domain num_vars .CodeWord`
          - `f_hat`
          `| .CodeWordPolynomial => OracleStatement domain num_vars .CodeWordPolynomial`
          - `h_k`
          `| .SumcheckResult => F⦃≤ 2⦄[X]`
          - is this `α` from challenges?
          `| .SumcheckChallenges => Fin num_sumcheck_rounds → F`

        -/
        let (whirStatement, sumcheckStatement) := statement
        let f_sub_i_sub_one : domain → Pythia _ := Oracle.codeWord

        /-
          a) Let gᵢ₋₁ := Fold(fᵢ₋₁, αᵢ₋₁).
        -/
        let g :=
          foldAtPointRec
            f_sub_i_sub_one -- fᵢ₋₁
            num_sumcheck_rounds -- k
            sumcheckStatement.challenges -- αᵢ₋₁

        /-
          b) ... appropriate locations.
          NB: Technically, the appropriate locations are `fx ← f x` and `f (-x)` in `foldAtPoint`.
        -/
        let shiftPoints := Challenges.shiftQueries challenges

        /-
          Compute the points {gᵢ₋₁(zᵢ,ⱼ)}ⱼ∈[tᵢ₋₁] by querying fᵢ₋₁
        -/
        let gMapShiftpoints ← (Vector.finRange num_queries).mapM fun j ↦ g (shiftPoints j)

        /-
          c) Check that
          `∑_{b ∈ {0,1}} ĥᵢ,₁(b) =` ???????????????????? (is the guard somewhere down the line,
          and we just set target to be the new round which then gets checked?)
          `ĥᵢ₋₁,ₖᵢ₋₁(αᵢ₋₁,ₖᵢ₋₁) + γᵢ · yᵢ,₀ + ∑_{j=1}^{tᵢ₋₁} γᵢ^{j+1} · gᵢ₋₁(zᵢ,ⱼ)`
        -/

        /-
          `ĥᵢ₋₁,ₖᵢ₋₁(αᵢ₋₁,ₖᵢ₋₁)`

          Is this the same as getting the challenges, projecting the last challenge `αᵢ₋₁,ₖᵢ₋₁`
          and then querying `Oracle.sumcheckResult` - `ĥᵢ₋₁,ₖᵢ₋₁`?
        -/
        let firstSummand := sumcheckStatement.target

        /-
          `γᵢ · yᵢ,₀`
        -/
        let γᵢ : F := Challenges.combinationRandomness challenges
        let yᵢ₀ : F ← (Oracle.outOfDomainAnswer : Pythia _)
        let secondSummand := γᵢ * yᵢ₀

        /-
          `∑_{j=1}^{tᵢ₋₁} γᵢ^{j+1} · gᵢ₋₁(zᵢ,ⱼ)`
        -/
        let thirdSummand : F :=
          ∑ j : Fin num_queries, γᵢ ^ (j.1 + 1) * gMapShiftpoints.get j

        return {
          /-
            Where's the guard? I am just doing a Lobachevsky on the `newTarget` from the old code.
            I have no confidence this is right.
          -/
          target := firstSummand + secondSummand + thirdSummand
          weightPolynomial := _
        }

        -- let sumcheck_statement := statement.2
        -- let alpha_k : F := sumcheck_statement.challenges ⟨num_sumcheck_rounds - 1, by grind⟩
        -- let h_hat_k_of_alpha_k : F ← OracleComp.queryBind
        --   (Sum.inr (Sum.inl (Sigma.mk OracleIdxMid.SumcheckResult alpha_k)))
        --   (fun x => do return (.some x))

        -- let γ : F := (challenges ⟨3, rfl⟩).2

        -- let y0 : F ← OracleComp.queryBind
        --   (Sum.inr (Sum.inr (Sigma.mk ⟨2, rfl⟩ ())))
        --   (fun x => do return (.some x))

        -- -- at the appropriate locations.


        -- let f_i_sub_1 : domain → F := sorry

        -- let y_one_plus : Vector F num_queries ←
        --   (Vector.finRange num_queries).mapM (fun j => do
        --     let z := (challenges ⟨3, rfl⟩).1 j
        --     let y : F ← OracleComp.queryBind
        --       (Sum.inr (Sum.inr ⟨⟨0, by rfl⟩, z⟩))
        --       (fun x => do return (.some x))
        --     return y)
        -- let y_one_plus : Fin num_queries → F := y_one_plus.get

        -- let ys : Fin (num_queries + 1) → F := Fin.cases y0 y_one_plus
        -- let gamma_y_sum : F := ∑ i, γ^(i.val+1) * (ys i)
        -- let newTarget : F := h_hat_k_of_alpha_k + gamma_y_sum
        -- let αs : Fin num_sumcheck_rounds → F := sumcheck_statement.challenges
        -- let αs_poly : Fin num_sumcheck_rounds → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
        --   fun i => MvPolynomial.C (αs i)
        -- let w_hat_vars : Fin (num_vars + 1) → _ := Fin.cases
        --   (MvPolynomial.X 0)
        --   (fun (x : Fin num_vars) => if h: x.val < num_sumcheck_rounds
        --     then αs_poly ⟨x.val, h⟩
        --     else  MvPolynomial.X (Fin.mk (x.val - num_sumcheck_rounds + 1) (by grind))
        --   )
        -- let w_hat : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
        --   MvPolynomial.eval₂ MvPolynomial.C w_hat_vars statement.1.weightPolynomial.val
        -- let z0 := challenges restPSpec.outOfDomainSample
        -- let zs : Fin (num_queries + 1) → F :=
        --   Fin.cases z0 ((challenges restPSpec.shiftQueriesAndCombinationRandomness).1 ·)
        -- let γ_poly : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := MvPolynomial.C γ

        -- let eq
        --   : Fin (num_queries + 1 ) → F[X Fin (num_vars - num_sumcheck_rounds + 1)]
        -- := fun i =>
        --   ∏ (j : Fin (num_vars - num_sumcheck_rounds)), (
        --     let b := (MvPolynomial.C ((zs i)^(2^j.val)))
        --     let z := (MvPolynomial.X j.succ)
        --     b*z + (1 - b) * (1 - z)
        --   )

        -- let sum : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
        --   ∑ (i: Fin (num_queries + 1)), γ_poly^(i.val + 1) * eq i
        -- let w_hat' : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := w_hat + MvPolynomial.X 0 * sum
        -- return {
        --   target := newTarget
        --   weightPolynomial := ⟨
        --     w_hat',
        --     whirWeightPolynomial_mem_restrictDegree_one _ statement.1.weightPolynomial.2 αs
        --       (fun i j => zs i ^ 2 ^ j.val) γ
        --   ⟩
        -- }
      outputOracle := Sum.inr {
        materializeOutput challenges oracles messages oracleIdx := match oracleIdx with
          | .CodeWord => messages ⟨0, rfl⟩
        simulateOutputQuery challenges query := match query with
          | ⟨.CodeWord, x⟩ => OracleComp.queryBind
            (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, x⟩))
            (fun result => do return result)
        simulateOutputQuery_eq := by
          intro challenges oStmt messages q
          rcases q with ⟨⟨_ | n, hn⟩, args⟩
          · exact (simulateQ_simOracle2_queryBind_msg _ _ _ _ _).trans (simulateQ_pure _ _)
          · omega
      }
    }

noncomputable def restReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ)
: OracleReduction
    oSpec
    (StmtIn := (Statement F num_vars) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OStmtIn := (OracleStatementMid domain))
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := (Statement F (num_vars - num_sumcheck_rounds)))
    (OStmtOut := (OracleStatementPre (domain.subdomain num_sumcheck_rounds)))
    (WitOut := WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (pSpec := restPSpec domain num_sumcheck_rounds num_queries)
where
  prover := restProver oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds num_queries
  verifier :=
    restVerifier oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds num_queries

-- TODO why does this need declaring manually?
instance
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
  (i :
    (Sumcheck.Spec.pSpec F 2 ↑num_sumcheck_rounds ++ₚ
      restPSpec domain num_sumcheck_rounds num_queries).MessageIdx)
: OracleInterface
    ((Sumcheck.Spec.pSpec F 2 ↑num_sumcheck_rounds ++ₚ
      restPSpec domain num_sumcheck_rounds num_queries).Message
    i)
:= ProtocolSpec.instOracleInterfaceMessageAppend i


noncomputable def oracleReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ)
: OracleReduction
    oSpec
    (StmtIn := Statement F num_vars)
    (OStmtIn := OracleStatementPre domain)
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := Statement F (num_vars - num_sumcheck_rounds))
    (OStmtOut := OracleStatementPre (domain.subdomain num_sumcheck_rounds))
    (WitOut := WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (pSpec :=
      Sumcheck.Spec.pSpec F (deg := 2) num_sumcheck_rounds ++ₚ
      restPSpec domain num_sumcheck_rounds num_queries
    )
:= OracleReduction.append
  (sumcheckReduction oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds)
  (restReduction oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds num_queries)


end Composition



end Spec

end Whir

end
