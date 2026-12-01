/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Constrained
public import ArkLib.ProofSystem.Fri.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.General
public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.Lenses.OracleContext

public import Mathlib.Tactic

@[expose]
public section

namespace Whir

namespace Spec

section Composition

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
    ⟨num_sumcheck_rounds.val - 1, by grind⟩
    (⟨0, rfl⟩ : (Sumcheck.Spec.SingleRound.pSpec F 2).MessageIdx)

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
  Utils.seqCompose_query_eq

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
      rewrite [Utils.snd_eq_cast_inr]
      apply cast_eq_iff_heq.mpr
      · symm
        apply (cast_heq_iff_heq _ _ _).mpr
        · apply (cast_heq_iff_heq _ _ _).mpr
          · rfl
          · grind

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
    (oracleInterfaceMid domain OracleIdxMid.SumcheckResult)
    (cast h (messages (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds)))
    queryData =
  cast
    -- `by exact` is on purpose
    (by exact Utils.response_congr h Utils.seqCompose_message_inst (cast_heq _ _))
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
  exact (Utils.answer_congr h Utils.seqCompose_message_inst (by grind) (by grind)).symm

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
  (OracleContext.sumcheckLens domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds).stmt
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
              rewrite [←this (oracleInterfaceMid _ _)
                (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds).2]
              clear this
              set lhs_fun := fun h' ↦ {
                Query := F
                toOC := _
                : OracleInterface _
              }
              set lhs_fun_cast := cast _ lhs_fun
              set rhs_fun := fun x ↦ oracleInterfaceMid domain _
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
  Sumcheck.Spec.partialOracleReduction
    (R := F)
    (deg := 2)
    (m := 2)
    (booleanDomain F)
    (n := num_vars)
    oSpec
    num_sumcheck_rounds
  ).liftContext (
    OracleContext.sumcheckLens
      domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  ) (
    output
      oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  )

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

end Composition

end Spec

end Whir

end
