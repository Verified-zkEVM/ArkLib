/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Interactive.BCS.Transform
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Replay and query bounds for the interactive BCS transform

The compiled verifier of `ArkLib.Interactive.BCS.Transform` replays the source decision on the
answers of the terminal message. This file relates the replay to the source decision in both
directions, shows that honest openings pass every check, and bounds the hash queries of the
compiled verifier.

The two replay directions hold for any program over a query interface whose answers are partial
(`QueryImpl E Option`):

* If the partial answers contain every query of the run with total answers, the replay returns
  the result of that run (`simulateQ_eq_some_of_log`). Completeness uses this direction.
* If the replay returns a result, every total answer function that extends the partial answers
  gives the same result, including on adaptive reads (`simulateQ_eq_of_simulateQ_eq_some`).
  Soundness uses this direction.

For an arbitrary transcript, `isTotalQueryBound_verify_maxOpeningsCost` charges the full
length of every slot. On an honest run the tighter `readsCost` charges only the distinct
positions read by the source decision.

## Main statements

* `BCS.replay_honestOpenings`: with the honest terminal message for the decision's logged reads,
  the replay returns `some` of the source decision `OracleVerifier.verifyWith`.
* `BCS.verifyWith_eq_of_replay_eq_some`: if the replay on a terminal message returns `some r`,
  the source decision returns `r` on every oracle data that agrees with the opened answers.
* `BCS.evalWithAnswerFn_checkOpenings_honestOpenings`: honest openings pass every check
  for any list of reads under a fixed hash function at which the commitments are honest.
* `BCS.verify_honest`: under a fixed hash function, the compiled verifier on an honest transcript
  returns the source decision.
* `BCS.isTotalQueryBound_verify`: the compiled verifier makes at most `openingsCost` hash queries,
  the sum over the slots of the check cost at the number of answered positions.
* `BCS.openingsCost_honestOpenings`: on the honest terminal message, that budget is the sum of
  the check costs at the numbers of distinct positions read (`readsCost`).

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

namespace BCS

open DuplexSponge

/-! ### Replay with partial answers -/

section Replay

variable {κ : Type} {E : OracleSpec.{0, 0} κ} {α : Type}

/-- If partial answers `g` replay the program `oa` to the result `r`, then every total answer
function `f` that extends `g` runs `oa` to `r`. The program may choose each query from earlier
answers. -/
theorem simulateQ_eq_of_simulateQ_eq_some (g : QueryImpl E Option) (f : QueryImpl E Id)
    (hfg : ∀ q u, g q = some u → f q = u) (oa : OracleComp E α) :
    ∀ r, simulateQ g oa = some r → (simulateQ f oa : Id α) = r := fun _ h =>
  QueryCache.evalWithAnswerFn_eq_of_agreesWithFn (cache := QueryCache.ofFn fun q => g q)
    (fun q u hq => hfg q u hq) oa h

/-- If the partial answers `g` agree with the total answers `f` on every query of the run of `oa`
under `f`, then `g` replays `oa` to the result of that run. -/
theorem simulateQ_eq_some_of_log (g : QueryImpl E Option) (f : QueryImpl E Id)
    (oa : OracleComp E α) :
    (∀ e ∈ ((simulateQ f.withLogging oa).run : α × QueryLog E).2, g e.1 = some (f e.1)) →
    simulateQ g oa = some (simulateQ f oa : Id α) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _; rfl
  | query_bind t k ih =>
      intro h
      have hrun : ((simulateQ f.withLogging (liftM (E.query t) >>= k)).run : α × QueryLog E) =
          (((simulateQ f.withLogging (k (f t))).run : α × QueryLog E).1,
            ⟨t, f t⟩ :: ((simulateQ f.withLogging (k (f t))).run : α × QueryLog E).2) := by
        simp [simulateQ_bind, QueryImpl.withLogging]
        rfl
      rw [hrun] at h
      have h0 := h ⟨t, f t⟩ (by simp)
      have hk := ih (f t) (fun e he => h e (by simp [he]))
      simp only [simulateQ_bind, simulateQ_spec_query, Option.bind_eq_bind]
      dsimp only at h0
      rw [h0]
      exact hk

end Replay

variable {X Y : Type}

/-! ### Transcripts -/

/-- Splitting a joined transcript returns its parts. -/
theorem splitTranscript_joinTranscript {T : Type} : (s : Schedule) → (B : Schemes X Y s) →
    (v : ViewTranscript s.toOracle) → (cm : Commitments s B) → (t : T) →
    splitTranscript s B (joinTranscript s B v cm t) = (v, cm, t)
  | .done, _, ⟨⟩, _, _ => rfl
  | .message _ tail, B, ⟨x, v⟩, cm, t => by
      simp only [joinTranscript, splitTranscript]
      rw [splitTranscript_joinTranscript tail B v cm t]
  | .oracle _ _ tail, B, ⟨_, v⟩, cm, t => by
      simp only [joinTranscript, splitTranscript]
      rw [splitTranscript_joinTranscript tail B.2 v cm.2 t]
      rfl
  | .challenge _ tail, B, ⟨c, v⟩, cm, t => by
      simp only [joinTranscript, splitTranscript]
      rw [splitTranscript_joinTranscript tail B v cm t]

/-! ### Honest openings -/

/-- The honest terminal message answers every read in the list, with the entry of the oracle
message. -/
theorem openedAnswers_honestOpenings : (s : Schedule) → (B : Schemes X Y s) →
    (v : ViewTranscript s.toOracle) → (d : (oracleMessageBundle s.toOracle v.path).Data) →
    (td : Trapdoors s B) → (qs : List (oracleMessageBundle s.toOracle v.path).Query) →
    ∀ q ∈ qs, openedAnswers s B v (honestOpenings s B v d td qs) q =
      some ((oracleMessageBundle s.toOracle v.path).answer d q)
  | .done, _, _, _, _, _, q, _ => q.elim
  | .message _ tail, B, ⟨_, v⟩, d, td, qs, q, h =>
      openedAnswers_honestOpenings tail B v d td qs q h
  | .oracle len _ tail, B, ⟨_, v⟩, d, td, qs, .inl i, h => by
      let j : Fin len := i
      have hi : j ∈ slotReads (len := len) qs :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨Sum.inl j, h, rfl⟩)
      exact (PartialVec.restrict_apply d.1 _ j).trans (ite_eq_left hi)
  | .oracle _ _ tail, B, ⟨_, v⟩, d, td, qs, .inr q, h =>
      openedAnswers_honestOpenings tail B.2 v d.2 td.2 (qs.filterMap Sum.getRight?) q
        (List.mem_filterMap.mpr ⟨.inr q, h, rfl⟩)
  | .challenge _ tail, B, ⟨_, v⟩, d, td, qs, q, h =>
      openedAnswers_honestOpenings tail B v d td qs q h

/-- The commitments and trapdoors are honest for the oracle messages `d` under the hash function
`H`. In each slot, they are a possible result of committing to the slot's message when `H`
answers every hash query. -/
def Honest (H : X → Y) : (s : Schedule) → (B : Schemes X Y s) →
    (v : ViewTranscript s.toOracle) → (oracleMessageBundle s.toOracle v.path).Data →
    Commitments s B → Trapdoors s B → Prop
  | .done, _, _, _, _, _ => True
  | .message _ tail, B, ⟨_, v⟩, d, cm, td => Honest H tail B v d cm td
  | .oracle _ _ tail, B, ⟨_, v⟩, d, cm, td =>
      (cm.1, td.1) ∈ support (simulateQ (VectorCommitment.fixedOracleImpl H) (B.1.vc.commit d.1)) ∧
        Honest H tail B.2 v d.2 cm.2 td.2
  | .challenge _ tail, B, ⟨_, v⟩, d, cm, td => Honest H tail B v d cm td

/-- Honest openings pass every check under the hash function `H`, for every list of reads, when
every scheme is perfectly complete and the commitments are honest under `H`. -/
theorem evalWithAnswerFn_checkOpenings_honestOpenings (H : X → Y) :
    (s : Schedule) → (B : Schemes X Y s) →
    Schemes.PerfectlyComplete s B →
    (v : ViewTranscript s.toOracle) → (d : (oracleMessageBundle s.toOracle v.path).Data) →
    (cm : Commitments s B) → (td : Trapdoors s B) → Honest H s B v d cm td →
    (qs : List (oracleMessageBundle s.toOracle v.path).Query) →
    evalWithAnswerFn (QueryImpl.ofFn H) (checkOpenings s B cm (honestOpenings s B v d td qs)) =
      true
  | .done, _, _, _, _, _, _, _, _ => rfl
  | .message _ tail, B, hB, ⟨_, v⟩, d, cm, td, h, qs =>
      evalWithAnswerFn_checkOpenings_honestOpenings H tail B hB v d cm td h qs
  | .oracle _ _ tail, B, hB, ⟨_, v⟩, d, cm, td, h, qs => by
      have h1 := hB.1 H d.1 (slotReads qs) _ h.1
      have h2 := evalWithAnswerFn_checkOpenings_honestOpenings H tail B.2 hB.2 v d.2 cm.2 td.2 h.2
        (qs.filterMap Sum.getRight?)
      simp only [checkOpenings, honestOpenings, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [Bool.and_eq_true]
      exact ⟨h1, h2⟩
  | .challenge _ tail, B, hB, ⟨_, v⟩, d, cm, td, h, qs =>
      evalWithAnswerFn_checkOpenings_honestOpenings H tail B hB v d cm td h qs

/-! ### Replay of the source decision -/

section Transform

variable {StmtIn StmtOut : Type} {inputOracles : OracleBundle}

/-- **Honest replay.** On the honest terminal message for the decision's logged reads, the replay
returns `some` of the source decision on the honest data. Repeated and adaptive reads are
answered from the one entry opened at each position. -/
theorem replay_honestOpenings (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty) (stmt : StmtIn)
    (data : inputOracles.Data) (v : ViewTranscript s.toOracle)
    (d : (oracleMessageBundle s.toOracle v.path).Data) (td : Trapdoors s B) :
    replay s B V stmt data v
        (honestOpenings s B v d td (messageReads (V.verifyWithLog stmt v (data, d)).2)) =
      some (V.verifyWith stmt v (data, d)) := by
  refine simulateQ_eq_some_of_log _ _ _ ?_
  rintro ⟨q | q, u⟩ he
  · rfl
  · exact openedAnswers_honestOpenings s B v d td _ q
      (List.mem_filterMap.mpr ⟨.inr q, List.mem_map.mpr ⟨_, he, rfl⟩, rfl⟩)

/-- The honest terminal message of `honestTerminal` replays to the source decision. -/
theorem replay_honestTerminal (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty) (stmt : StmtIn)
    (data : inputOracles.Data) (tr : OracleTranscript s.toOracle) (td : Trapdoors s B) :
    replay s B V stmt data (toView s.toOracle tr) (honestTerminal s B V stmt data tr td) =
      some (V.verifyWith stmt (toView s.toOracle tr) (data, viewMessages s.toOracle tr)) :=
  replay_honestOpenings s B V stmt data _ _ td

/-- **Replay soundness.** If the replay on the terminal message `t` returns `some r`, then the
source decision returns `r` on every oracle data `d` that agrees with the answers of `t`. The
decision may choose its reads adaptively. -/
theorem verifyWith_eq_of_replay_eq_some (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty) (stmt : StmtIn)
    (data : inputOracles.Data) (v : ViewTranscript s.toOracle)
    (d : (oracleMessageBundle s.toOracle v.path).Data) (t : Openings s B)
    (hagree : ∀ q u, openedAnswers s B v t q = some u →
      (oracleMessageBundle s.toOracle v.path).answer d q = u) (r : Option StmtOut)
    (h : replay s B V stmt data v t = some r) :
    V.verifyWith stmt v (data, d) = r := by
  refine simulateQ_eq_of_simulateQ_eq_some _ _ ?_ _ r h
  rintro (q | q) u hq
  · exact Option.some.inj hq
  · exact hagree q u hq

/-- The compiled verifier under the fixed hash function `H`: the conjunction of the batch checks,
then the replay. -/
theorem evalWithAnswerFn_verify (H : X → Y) (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty)
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript (targetProtocol s B))
    (v : ViewTranscript s.toOracle) (cm : Commitments s B) (t : Openings s B)
    (hs : splitTranscript s B tr = (v, cm, t)) :
    evalWithAnswerFn (QueryImpl.ofFn H) ((verifier s B V).verify stmt tr).run =
      if evalWithAnswerFn (QueryImpl.ofFn H) (checkOpenings s B cm t) then
        (replay s B V stmt.1 stmt.2 v t).join else none := by
  simp only [verifier, OptionT.run_mk]
  generalize splitTranscript s B tr = p at hs
  subst hs
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- **Honest verification.** Fix the hash function `H`. Assume that the schemes are perfectly
complete and that the commitments are honest under `H`. Then the compiled verifier accepts the
honest transcript exactly when the source decision accepts, with the same output. -/
theorem verify_honest (H : X → Y) (s : Schedule) (B : Schemes X Y s)
    (hB : Schemes.PerfectlyComplete s B)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty)
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript s.toOracle) (cm : Commitments s B)
    (td : Trapdoors s B)
    (hH : Honest H s B (toView s.toOracle tr) (viewMessages s.toOracle tr) cm td) :
    evalWithAnswerFn (QueryImpl.ofFn H) ((verifier s B V).verify stmt
        (joinTranscript s B (toView s.toOracle tr) cm
          (honestTerminal s B V stmt.1 stmt.2 tr td))).run =
      V.verifyWith stmt.1 (toView s.toOracle tr) (stmt.2, viewMessages s.toOracle tr) := by
  rw [evalWithAnswerFn_verify H s B V stmt _ _ cm _ (splitTranscript_joinTranscript s B _ cm _),
    honestTerminal, evalWithAnswerFn_checkOpenings_honestOpenings H s B hB _ _ cm td hH,
    ite_eq_left rfl]
  exact congrArg Option.join (replay_honestOpenings s B V stmt.1 stmt.2 _ _ td)

end Transform

/-! ### Hash query bounds -/

/-- `checkOpenings` makes at most `openingsCost` hash queries. -/
theorem isTotalQueryBound_checkOpenings : (s : Schedule) → (B : Schemes X Y s) →
    (cm : Commitments s B) → (t : Openings s B) →
    IsTotalQueryBound (checkOpenings s B cm t) (openingsCost s B t)
  | .done, _, _, _ => trivial
  | .message _ tail, B, cm, t => isTotalQueryBound_checkOpenings tail B cm t
  | .oracle _ _ tail, B, cm, t => by
      have h := isTotalQueryBound_bind (B.1.isTotalQueryBound_check cm.1 t.1.1 t.1.2)
        fun b => isTotalQueryBound_bind (isTotalQueryBound_checkOpenings tail B.2 cm.2 t.2)
          fun b' => isQueryBound_pure (spec := X →ₒ Y) (b && b') 0 _ _
      simpa only [checkOpenings, openingsCost, Nat.add_zero] using h
  | .challenge _ tail, B, cm, t => isTotalQueryBound_checkOpenings tail B cm t

/-- The compiled verifier makes at most `openingsCost` hash queries on the terminal message of the
transcript. The replay makes no hash query. -/
theorem isTotalQueryBound_verify {StmtIn StmtOut : Type} {inputOracles : OracleBundle}
    (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty)
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript (targetProtocol s B)) :
    IsTotalQueryBound ((verifier s B V).verify stmt tr).run
      (openingsCost s B (splitTranscript s B tr).2.2) := by
  have h := isTotalQueryBound_bind
    (isTotalQueryBound_checkOpenings s B (splitTranscript s B tr).2.1
      (splitTranscript s B tr).2.2)
    fun ok => isQueryBound_pure (spec := X →ₒ Y) (if ok then
      (replay s B V stmt.1 stmt.2 (splitTranscript s B tr).1
        (splitTranscript s B tr).2.2).join else none) 0 _ _
  simpa only [verifier, OptionT.run_mk, Nat.add_zero] using h

/-- A uniform budget for `checkOpenings`. Charge each slot for opening the entire vector,
including any positions that the source decision never reads. -/
def maxOpeningsCost : (s : Schedule) → Schemes X Y s → ℕ
  | .done, _ => 0
  | .message _ tail, B => maxOpeningsCost tail B
  | .oracle len _ tail, B => B.1.checkCost len + maxOpeningsCost tail B.2
  | .challenge _ tail, B => maxOpeningsCost tail B

/-- The budget of every terminal message is at most `maxOpeningsCost`. -/
theorem openingsCost_le_maxOpeningsCost : (s : Schedule) → (B : Schemes X Y s) →
    (t : Openings s B) → openingsCost s B t ≤ maxOpeningsCost s B
  | .done, _, _ => le_rfl
  | .message _ tail, B, t => openingsCost_le_maxOpeningsCost tail B t
  | .oracle len _ tail, B, t => by
      refine Nat.add_le_add (B.1.checkCost_mono ?_)
        (openingsCost_le_maxOpeningsCost tail B.2 t.2)
      simpa using Finset.card_le_univ t.1.1.dom
  | .challenge _ tail, B, t => openingsCost_le_maxOpeningsCost tail B t

/-- The compiled verifier makes at most `maxOpeningsCost` hash queries on every transcript. -/
theorem isTotalQueryBound_verify_maxOpeningsCost {StmtIn StmtOut : Type}
    {inputOracles : OracleBundle} (s : Schedule) (B : Schemes X Y s)
    (V : OracleVerifier s.toOracle StmtIn StmtOut inputOracles .empty)
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript (targetProtocol s B)) :
    IsTotalQueryBound ((verifier s B V).verify stmt tr).run (maxOpeningsCost s B) :=
  (isTotalQueryBound_verify s B V stmt tr).mono
    (openingsCost_le_maxOpeningsCost s B (splitTranscript s B tr).2.2)

/-- On the honest terminal message, the hash query budget `openingsCost` is `readsCost`: in each
slot, the check cost at the number of distinct positions read. -/
theorem openingsCost_honestOpenings : (s : Schedule) → (B : Schemes X Y s) →
    (v : ViewTranscript s.toOracle) → (d : (oracleMessageBundle s.toOracle v.path).Data) →
    (td : Trapdoors s B) → (qs : List (oracleMessageBundle s.toOracle v.path).Query) →
    openingsCost s B (honestOpenings s B v d td qs) = readsCost s B v qs
  | .done, _, _, _, _, _ => rfl
  | .message _ tail, B, ⟨_, v⟩, d, td, qs => openingsCost_honestOpenings tail B v d td qs
  | .oracle _ _ tail, B, ⟨_, v⟩, d, td, qs => by
      simp only [honestOpenings, openingsCost, readsCost, PartialVec.dom_restrict]
      rw [openingsCost_honestOpenings tail B.2 v d.2 td.2]
  | .challenge _ tail, B, ⟨_, v⟩, d, td, qs => openingsCost_honestOpenings tail B v d td qs

end BCS

end Interactive
