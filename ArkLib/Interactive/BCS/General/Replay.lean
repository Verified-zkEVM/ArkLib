/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.CommitPlan
public import ArkLib.Interactive.BCS.Execution

/-!
# Replaying the source verifier on claimed answers

The compiled verifier cannot query a committed oracle message. It runs the source verifier and
answers the queries to committed messages from the claims of the prover. It forwards the queries to
kept oracle messages and to the input oracles to the real oracles. So the replay is not a value, as
it is in `OracleVerifier.checkedReplay`, but a computation that queries the input oracles and the
commitment oracles.

The replay also checks that the claims list exactly the queries that the source verifier makes to
committed messages, each once and in the order of their first occurrence. This is the check of
[ChiesaYogev2024, Construction 24.1.1], applied to the committed messages only.

## Main definitions

* `claimedAnswers s r commitments c`: answers to the queries to the source oracle messages, from
  the claims `c` if the message is committed and from the message itself if it is kept.
* `exactDomains s r c queries`: the claims `c` list exactly the distinct queries in `queries` to the
  committed messages.
* `checkedReplay s V stmt v commitments c`: the replay of the decision of `V` on the source view
  `v`.
* `claimsFor s r messages queries`: the claims of the honest prover.
* `CommittedMessages s r`: data for the committed messages along the source path `r`.
* `sourceMessages s r commitments oracles committed`: data for all source oracle messages, from the
  real oracles for the kept messages and from `committed` for the committed messages.
* `ClaimsAgree s r c committed`: every claimed answer is the answer of the message in `committed`.

## Main statements

* `simulateQ_checkedReplay`: with its queries answered from data, the replay is
  `OracleVerifier.checkedReplay` with the answers that the claims and the kept messages give.
* `verifyWith_eq_of_checkedReplay_eq_some`: if the replay accepts and the claims agree with the
  messages in `committed`, then the source verifier accepts with the same output on the kept
  messages and `committed`.
* `checkedReplay_claimsFor`: on the honest claims the replay returns the decision of the source
  verifier, also if the source verifier rejects.

## Implementation notes

`CommittedMessages` is indexed by a source path and contains one message of the source type for each
committed message. In a soundness proof these are the messages that an extractor finds. In a
completeness proof they are the messages that the honest prover committed to.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

/-- Answer the queries of `oa` by computations that may fail, and then answer the queries of these
computations by `f`. This is answering the queries of `oa` by the composed partial answers. -/
theorem OracleComp.simulateQ_run_simulateQ_optionT {κ κ' α : Type} {E : OracleSpec.{0, 0} κ}
    {E' : OracleSpec.{0, 0} κ'} (f : QueryImpl E' Id)
    (g : QueryImpl E (OptionT (OracleComp E'))) (oa : OracleComp E α) :
    (simulateQ f (simulateQ g oa).run : Id (Option α)) =
      simulateQ (⟨fun q => (simulateQ f (g q).run : Id (Option (E q)))⟩ : QueryImpl E Option)
        oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query,
      OptionT.run_bind, Option.elimM, simulateQ_bind]
    change (simulateQ f (Option.elim (simulateQ f (g q).run : Id (Option (E q))) (pure none)
      fun a => (simulateQ g (k a)).run) : Id (Option α)) =
      (simulateQ f (g q).run : Id (Option (E q))).bind fun a => simulateQ _ (k a)
    cases (simulateQ f (g q).run : Id (Option (E q))) with
    | none => rfl
    | some a => exact ih a

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}
  {p : OracleProtocolSpec} {S T : Type} {B : OracleBundle}

/-! ### One oracle message -/

namespace CommitChoice

/-- Answer a query to one source oracle message. A query to a kept message goes to the message
itself. A query to a committed message is looked up in the claims, and it fails if the claims do not
list it. -/
def claimedAnswers : (choice : CommitChoice ambient I) → (commitment : choice.Commitment) →
    choice.Claim →
      QueryImpl I.spec (OptionT (OracleComp (choice.commitmentOracles commitment).spec))
  | .keep, _, _ => ⟨fun q =>
      OptionT.lift (liftM (I.spec.query q) : OracleComp I.spec (I.spec q))⟩
  | .commit _ queryEq, _, c => ⟨fun q => OptionT.mk (pure (BCS.lookup queryEq q c.1 c.2))⟩

/-- The claims about one oracle message list exactly the distinct queries to it, in the order of
their first occurrence. The queries are the left summands in `queries`. There is no condition on a
kept message. -/
def exactDomain {D : Type} : (choice : CommitChoice ambient I) → choice.Claim →
    List (I.Query ⊕ D) → Bool
  | .keep, _, _ => true
  | .commit _ queryEq, c, queries =>
    letI : DecidableEq I.Query := queryEq
    decide (c.1 = BCS.distinct queryEq queries)

/-- The true answers of the message `x` to the distinct queries in the left summands of `queries`.
There are no claims about a kept message. -/
def claimFor {D : Type} : (choice : CommitChoice ambient I) → X → List (I.Query ⊕ D) → choice.Claim
  | .keep, _, _ => ⟨⟩
  | .commit _ queryEq, x, queries =>
    ⟨BCS.distinct queryEq queries, I.batch.answer x (BCS.distinct queryEq queries)⟩

/-- Data for one source oracle message if it is committed, and nothing if it is kept. -/
@[implicit_reducible]
def CommittedMessage : CommitChoice ambient I → Type
  | .keep => PUnit
  | .commit _ _ => X

/-- The message that stands for one source oracle message: the real oracle message if it is kept,
and `committed` if it is committed. -/
def sourceMessage : (choice : CommitChoice ambient I) → (commitment : choice.Commitment) →
    (choice.commitmentOracles commitment).Data → choice.CommittedMessage → X
  | .keep, _, x, _ => x
  | .commit _ _, _, _, x => x

/-- Each claimed answer is the answer of the message `committed`. This holds trivially for a kept
message, which has no claims. -/
def ClaimAgrees : (choice : CommitChoice ambient I) → choice.Claim → choice.CommittedMessage → Prop
  | .keep, _, _ => True
  | .commit _ _, c, x => c.2 = I.batch.answer x c.1

end CommitChoice

/-- A query that the lookup finds in a table of true answers gets its true answer. -/
theorem lookup_answer_eq (queryEq : DecidableEq I.Query) (x : X) (q : I.Query) (a : I.spec q) :
    (queries : List I.Query) →
      BCS.lookup (I := I) queryEq q queries (I.batch.answer x queries) = some a → I.answer x q = a
  | [], h => nomatch h
  | q' :: queries, h => by
    rw [BCS.lookup] at h
    split at h
    · subst q'
      exact Option.some.inj h
    · exact lookup_answer_eq queryEq x q a queries h

/-! ### The oracle messages along a source path -/

/-- Answer the queries to the source oracle messages along `r`. A query to a kept message goes to
the message itself, and a query to a committed message is looked up in the claims
(`CommitChoice.claimedAnswers`). -/
def claimedAnswers : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    (commitments : Commitments s r) → Claims s r →
      QueryImpl (oracleMessageBundle p r).spec
        (OptionT (OracleComp (commitmentOracles s r commitments).spec))
  | .pure _, _, _, _, _ => ⟨fun q => nomatch q⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, c =>
    claimedAnswers (p := next x) (s x) r commitments c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, c =>
    claimedAnswers (p := next ()) s r commitments c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, commitments, c =>
    ⟨fun
      | .inl q => OptionT.mk (liftCompLeft (s.1.claimedAnswers commitments.1 c.1 q).run)
      | .inr q => OptionT.mk
          (liftCompRight (claimedAnswers (p := next ()) s.2 r commitments.2 c.2 q).run)⟩

/-- The claims list exactly the distinct queries in `queries` to the committed oracle messages along
`r`. The queries to each message appear in the order of their first occurrence. There is no
condition on the queries to kept messages. -/
def exactDomains : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    Claims s r → List (oracleMessageBundle p r).Query → Bool
  | .pure _, _, _, _, _ => true
  | .liftBind (.message _) next, s, ⟨x, r⟩, c, queries =>
    exactDomains (p := next x) (s x) r c queries
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c, queries =>
    exactDomains (p := next ()) s r c queries
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c, queries =>
    s.1.exactDomain c.1 queries &&
      exactDomains (p := next ()) s.2 r c.2 (queries.filterMap Sum.getRight?)

/-- The claims of the honest prover: the true answers of the committed messages to the distinct
queries in `queries`. -/
def claimsFor : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    (oracleMessageBundle p r).Data → List (oracleMessageBundle p r).Query → Claims s r
  | .pure _, _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, messages, queries =>
    claimsFor (p := next x) (s x) r messages queries
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, messages, queries =>
    claimsFor (p := next ()) s r messages queries
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, messages, queries =>
    (s.1.claimFor messages.1 queries,
      claimsFor (p := next ()) s.2 r messages.2 (queries.filterMap Sum.getRight?))

/-- Data for the committed oracle messages along the source path `r`. -/
abbrev CommittedMessages (s : CommitPlan ambient p) (r : Path p) : Type :=
  PerOracle CommitChoice.CommittedMessage s r

/-- Data for all source oracle messages along `r`. A kept message is read from `oracles`, the data
of the commitment oracles, and a committed message from `committed`. -/
def sourceMessages : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    (commitments : Commitments s r) → (commitmentOracles s r commitments).Data →
      CommittedMessages s r → (oracleMessageBundle p r).Data
  | .pure _, _, _, _, _, _ => ()
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, oracles, committed =>
    sourceMessages (p := next x) (s x) r commitments oracles committed
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, oracles, committed =>
    sourceMessages (p := next ()) s r commitments oracles committed
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, commitments, oracles, committed =>
    (s.1.sourceMessage commitments.1 oracles.1 committed.1,
      sourceMessages (p := next ()) s.2 r commitments.2 oracles.2 committed.2)

/-- Every claimed answer along `r` is the answer of the message in `committed`. -/
def ClaimsAgree : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    Claims s r → CommittedMessages s r → Prop
  | .pure _, _, _, _, _ => True
  | .liftBind (.message _) next, s, ⟨x, r⟩, c, committed =>
    ClaimsAgree (p := next x) (s x) r c committed
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c, committed =>
    ClaimsAgree (p := next ()) s r c committed
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c, committed =>
    s.1.ClaimAgrees c.1 committed.1 ∧ ClaimsAgree (p := next ()) s.2 r c.2 committed.2

/-- The answers that the claims and the kept messages give, as a partial function: `claimedAnswers`
with its queries to the commitment oracles answered from `oracles`. -/
def claimedAnswersWith (s : CommitPlan ambient p) (r : Path p) (commitments : Commitments s r)
    (oracles : (commitmentOracles s r commitments).Data) (c : Claims s r) :
    QueryImpl (oracleMessageBundle p r).spec Option :=
  ⟨fun q => (simulateQ ((commitmentOracles s r commitments).answer oracles)
    (claimedAnswers s r commitments c q).run : Id (Option _))⟩

/-- The first oracle message on a source path that starts with one: its answers come from its own
commit choice. -/
theorem claimedAnswersWith_oracle_inl (s : CommitPlan ambient (.oracle X I p)) (r : Path p)
    (commitments : Commitments (p := .oracle X I p) s ⟨(), r⟩)
    (oracles : (commitmentOracles (p := .oracle X I p) s ⟨(), r⟩ commitments).Data)
    (c : Claims (p := .oracle X I p) s ⟨(), r⟩) (q : I.Query) :
    claimedAnswersWith (p := .oracle X I p) s ⟨(), r⟩ commitments oracles c (.inl q) =
      (simulateQ ((s.1.commitmentOracles commitments.1).answer oracles.1)
        (s.1.claimedAnswers commitments.1 c.1 q).run : Id (Option _)) :=
  QueryImpl.simulateQ_add_liftComp_left _ _ _

/-- The later oracle messages on a source path that starts with one: their answers do not depend on
the first message. -/
theorem claimedAnswersWith_oracle_inr (s : CommitPlan ambient (.oracle X I p)) (r : Path p)
    (commitments : Commitments (p := .oracle X I p) s ⟨(), r⟩)
    (oracles : (commitmentOracles (p := .oracle X I p) s ⟨(), r⟩ commitments).Data)
    (c : Claims (p := .oracle X I p) s ⟨(), r⟩) (q : (oracleMessageBundle p r).Query) :
    claimedAnswersWith (p := .oracle X I p) s ⟨(), r⟩ commitments oracles c (.inr q) =
      claimedAnswersWith s.2 r commitments.2 oracles.2 c.2 q :=
  QueryImpl.simulateQ_add_liftComp_right _ _ _

/-- If the claims agree with the messages in `committed`, then every answer that the claims and the
kept messages give is the answer of `sourceMessages`. -/
theorem answer_sourceMessages_eq : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (r : Path p) → (commitments : Commitments s r) →
    (oracles : (commitmentOracles s r commitments).Data) → (c : Claims s r) →
    (committed : CommittedMessages s r) → ClaimsAgree s r c committed →
    ∀ q a, claimedAnswersWith s r commitments oracles c q = some a →
      (oracleMessageBundle p r).answer (sourceMessages s r commitments oracles committed) q = a
  | .pure _, _, _, _, _, _, _, _ => fun q => nomatch q
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, oracles, c, committed, h =>
    answer_sourceMessages_eq (p := next x) (s x) r commitments oracles c committed h
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, oracles, c, committed, h =>
    answer_sourceMessages_eq (p := next ()) s r commitments oracles c committed h
  | .liftBind (.oracle X I) next, s, ⟨_, r⟩, commitments, oracles, c, committed, h => by
    rintro (q | q) a ha
    · have ha := (claimedAnswersWith_oracle_inl (p := next ()) s r commitments oracles c q
        ).symm.trans ha
      obtain ⟨h, -⟩ := h
      obtain ⟨choice, s⟩ := s
      obtain ⟨commitment, commitments⟩ := commitments
      obtain ⟨oracle, oracles⟩ := oracles
      obtain ⟨c, cs⟩ := c
      obtain ⟨x, committed⟩ := committed
      cases choice with
      | keep => exact Option.some.inj ha
      | commit F queryEq =>
        obtain ⟨queries, answers⟩ := c
        obtain rfl : answers = I.batch.answer x queries := h
        exact lookup_answer_eq queryEq x q a queries ha
    · exact answer_sourceMessages_eq (p := next ()) s.2 r commitments.2 oracles.2 c.2 committed.2
        h.2 q a
          ((claimedAnswersWith_oracle_inr (p := next ()) s r commitments oracles c q).symm.trans ha)

/-- The honest claims list exactly the queries in `queries` to the committed messages. -/
theorem exactDomains_claimsFor : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (r : Path p) → (messages : (oracleMessageBundle p r).Data) →
    (queries : List (oracleMessageBundle p r).Query) →
    exactDomains s r (claimsFor s r messages queries) queries = true
  | .pure _, _, _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, messages, queries =>
    exactDomains_claimsFor (p := next x) (s x) r messages queries
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, messages, queries =>
    exactDomains_claimsFor (p := next ()) s r messages queries
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, messages, queries => by
    refine (Bool.and_eq_true _ _).mpr ⟨?_, exactDomains_claimsFor (p := next ()) s.2 r messages.2 _⟩
    obtain ⟨choice, s⟩ := s
    cases choice with
    | keep => rfl
    | commit F queryEq => exact decide_eq_true rfl

/-- The honest claims answer every query in `queries` to a committed message, and the kept messages
answer all other queries. The answers are those of the source messages. -/
theorem claimedAnswersWith_claimsFor : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (r : Path p) → (commitments : Commitments s r) →
    (oracles : (commitmentOracles s r commitments).Data) → (committed : CommittedMessages s r) →
    (queries : List (oracleMessageBundle p r).Query) →
    ∀ q ∈ queries, claimedAnswersWith s r commitments oracles
      (claimsFor s r (sourceMessages s r commitments oracles committed) queries) q =
        some ((oracleMessageBundle p r).answer
          (sourceMessages s r commitments oracles committed) q)
  | .pure _, _, _, _, _, _, _ => fun q => nomatch q
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, oracles, committed, queries =>
    claimedAnswersWith_claimsFor (p := next x) (s x) r commitments oracles committed queries
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, oracles, committed, queries =>
    claimedAnswersWith_claimsFor (p := next ()) s r commitments oracles committed queries
  | .liftBind (.oracle X I) next, s, ⟨_, r⟩, commitments, oracles, committed, queries => by
    rintro (q | q) hq
    · refine (claimedAnswersWith_oracle_inl (p := next ()) s r commitments oracles _ q).trans ?_
      obtain ⟨choice, s⟩ := s
      obtain ⟨commitment, commitments⟩ := commitments
      obtain ⟨oracle, oracles⟩ := oracles
      obtain ⟨x, committed⟩ := committed
      cases choice with
      | keep => rfl
      | commit F queryEq =>
        let := queryEq
        exact BCS.lookup_answer (I := I) queryEq x q (BCS.distinct queryEq queries)
          (List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hq, rfl⟩))
    · exact (claimedAnswersWith_oracle_inr (p := next ()) s r commitments oracles _ q).trans
        (claimedAnswersWith_claimsFor (p := next ()) s.2 r commitments.2 oracles.2 committed.2 _ q
          (List.mem_filterMap.mpr ⟨_, hq, rfl⟩))

/-! ### The replay -/

variable {output : OracleBundle}

/-- Answer the queries of the source verifier in the replay. A query to an input oracle goes to the
input oracle. `claimedAnswers` answers a query to a source oracle message. -/
def replayAnswers (s : CommitPlan ambient p) (r : Path p) (commitments : Commitments s r)
    (c : Claims s r) :
    QueryImpl (pathBundle B p r).spec
      (OptionT (OracleComp (B.sum (commitmentOracles s r commitments)).spec)) :=
  ⟨fun
    | .inl q => liftM ((B.sum (commitmentOracles s r commitments)).spec.query (.inl q))
    | .inr q => OptionT.mk (liftCompRight (claimedAnswers s r commitments c q).run)⟩

/-- Replay the decision of the source verifier `V` on the source view `v`. The claims answer the
queries to committed oracle messages, and the real oracles answer all other queries. The replay
accepts with the output of `V` if `V` accepts and the claims list exactly the queries that `V` made
to committed messages (`exactDomains`). It rejects if a claimed answer is missing. -/
def checkedReplay (s : CommitPlan ambient p) (V : OracleVerifier p S T B output) (stmt : S)
    (v : ViewTranscript p) (commitments : Commitments s v.path) (c : Claims s v.path) :
    OptionT (OracleComp (B.sum (commitmentOracles s v.path commitments)).spec) T := do
  let (verdict, log) ← simulateQ (replayAnswers s v.path commitments c)
    (V.verify stmt v).run.withQueryLog
  if exactDomains s v.path c (OracleVerifier.messageReads (inputOracles := B) log) then
    OptionT.mk (pure verdict)
  else failure

variable (s : CommitPlan ambient p) (V : OracleVerifier p S T B output) (stmt : S)
  (v : ViewTranscript p) (commitments : Commitments s v.path) (c : Claims s v.path)
  (data : B.Data) (oracles : (commitmentOracles s v.path commitments).Data)

/-- With its queries to the input oracles and the commitment oracles answered from data, the replay
is the replay of `OracleVerifier.checkedReplay` with the answers that the claims and the kept
messages give. -/
theorem simulateQ_checkedReplay :
    (simulateQ ((B.sum (commitmentOracles s v.path commitments)).answer (data, oracles))
      (checkedReplay s V stmt v commitments c).run : Id (Option T)) =
      V.checkedReplay stmt v data (claimedAnswersWith s v.path commitments oracles c)
        (exactDomains s v.path c) := by
  have hanswers : (⟨fun q => (simulateQ
      ((B.sum (commitmentOracles s v.path commitments)).answer (data, oracles))
        (replayAnswers s v.path commitments c q).run : Id (Option _))⟩ :
          QueryImpl (pathBundle B p v.path).spec Option) =
      OracleVerifier.replayAnswers data (claimedAnswersWith s v.path commitments oracles c) := by
    ext1 q
    rcases q with q | q
    · rfl
    · exact QueryImpl.simulateQ_add_liftComp_right _ _ _
  have hlog := OracleComp.simulateQ_run_simulateQ_optionT
    ((B.sum (commitmentOracles s v.path commitments)).answer (data, oracles))
    (replayAnswers s v.path commitments c) (V.verify stmt v).run.withQueryLog
  rw [hanswers] at hlog
  rw [checkedReplay, OptionT.run_bind, Option.elimM, simulateQ_bind]
  erw [hlog]
  rw [OracleVerifier.checkedReplay, OracleComp.checkedReplay]
  cases simulateQ (OracleVerifier.replayAnswers data
      (claimedAnswersWith s v.path commitments oracles c))
      (V.verify stmt v).run.withQueryLog with
  | none => rfl
  | some result =>
    obtain ⟨verdict, log⟩ := result
    change (simulateQ _ (if exactDomains s v.path c (OracleVerifier.messageReads log) then
      OptionT.mk (pure verdict) else failure).run : Id (Option T)) =
        Option.join (if exactDomains s v.path c (OracleVerifier.messageReads log) then
          some verdict else none)
    split <;> rfl

/-- **Replay lemma for commit plans that keep some oracle messages.** Suppose the replay accepts
with the output `out`, and every claimed answer is the answer of the message in `committed`. Then
the source verifier accepts with the output `out` on the same view, the same input oracles, the kept
oracle messages and the messages in `committed`. -/
theorem verifyWith_eq_of_checkedReplay_eq_some (committed : CommittedMessages s v.path) {out : T}
    (hreplay : (simulateQ
      ((B.sum (commitmentOracles s v.path commitments)).answer (data, oracles))
      (checkedReplay s V stmt v commitments c).run : Id (Option T)) = some out)
    (hagree : ClaimsAgree s v.path c committed) :
    V.verifyWith stmt v (data, sourceMessages s v.path commitments oracles committed) =
      some out :=
  V.verifyWith_eq_of_checkedReplay_eq_some stmt v data _ _ _
    ((simulateQ_checkedReplay s V stmt v commitments c data oracles).symm.trans hreplay)
    (answer_sourceMessages_eq s v.path commitments oracles c committed hagree)

/-- On the honest claims the replay returns the decision of the source verifier on the source
messages, also if the source verifier rejects. -/
theorem checkedReplay_claimsFor (committed : CommittedMessages s v.path) :
    let messages := sourceMessages s v.path commitments oracles committed
    (simulateQ ((B.sum (commitmentOracles s v.path commitments)).answer (data, oracles))
      (checkedReplay s V stmt v commitments (claimsFor s v.path messages
        (OracleVerifier.messageReads (V.verifyWithLog stmt v (data, messages)).2))).run :
          Id (Option T)) = V.verifyWith stmt v (data, messages) :=
  (simulateQ_checkedReplay s V stmt v commitments _ data oracles).trans
    (V.checkedReplay_eq_verifyWith stmt v data _ _ _
      (claimedAnswersWith_claimsFor s v.path commitments oracles committed _)
      (exactDomains_claimsFor s v.path _ _))

end Interactive.BCS.General
