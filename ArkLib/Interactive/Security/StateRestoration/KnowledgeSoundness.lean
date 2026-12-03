/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Game
public import ArkLib.Interactive.Security.RoundByRound.Extraction

/-!
# Knowledge soundness in the state-restoration experiment

The theorem: take a knowledge state function `F` whose bad-challenge probability is at most
`error` at every round under uniform challenges, that is, round-by-round knowledge soundness
(`LocallyBoundedOfNodes`). In the state-restoration experiment (`StateRestoration/Game.lean`), an
adversary with at most `Q` queries then selects an admissible input with a valid output on which
extraction along `F` fails with probability at most `(Q + rounds.length) * error`.

## The proof

Extraction walks backwards along the completed transcript from the adversary's output witness.
If it fails, some key of the completed transcript had a bad challenge
(`exists_badChallenge_of_extraction_failure`). Each key is answered by one fresh oracle query:
one of the adversary's `Q` queries or one of the `rounds.length` queries of completion. A fresh
answer at a key is bad with probability at most the round error (`badKey_resample_bound`).

## The results

* `restoredExecution_knowledge_soundness` states the bound for the restored execution.
* `stateRestoration_knowledge_soundness` and `stateRestoration_oracle_knowledge_soundness` state
  it for the verification games. The `_privateCoins` forms average it over the adversary's
  private coins.
* `StateRestoration/Budget.lean` refines the bound to one error per round.
-/

@[expose] public section

namespace Interactive.StateRestoration

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle

variable {Input Salt W : Type}

/-! ### Knowledge soundness -/

section Knowledge

variable {StmtIn W : Type} {WitIn : StmtIn → Type} {admissible : StmtIn → Prop}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}

/-- A completion key whose challenge fails preservation on the witness extracted from the
actual remaining transcript and the supplied output witness. Later keys restrict the same state
function below the earlier recorded moves, preserving the suffix extraction. -/
def BadChallengeOnCompletion {Salt : Type} :
    {rounds : List Round} → {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type} →
    {WitIn : StmtIn → Type} → {admissible : StmtIn → Prop} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) →
      WitOut stmt tr → Prop} →
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput) →
    (z : StmtIn) → (messages : Messages Salt rounds) → (table : Table StmtIn Salt rounds) →
    WitOut z (completedPath rounds z messages table) → Key StmtIn Salt rounds → Prop
  | [], _, _, _, _, _, _, _, _, _, _, key => key.elim
  | _ :: rounds, WitOut, _, _, _, _, F, z, (message, salt, messages), table, w, .inl data =>
    data = (z, message, salt) ∧
      let challenge := table (Key.here z message salt)
      let rest := completedPath rounds z messages (fun q => table (Key.later message salt q))
      let G := F.child message
      let after := (G.child challenge).extractFrom z (.root _) ⟨⟩ rest
        (cast (congrArg (fun tr => WitOut z ⟨message, ⟨challenge, tr⟩⟩)
          (PartialTranscriptAt.completeWith_root oracleRoles rest).symm) w)
      ¬ G.toFun z (.root _) ⟨⟩ (G.extractStep z (.root _) ⟨⟩ challenge after) ∧
        (G.child challenge).toFun z (.root _) ⟨⟩ after
  | _ :: _, _, _, _, _, _, F, z, (message, salt, messages), table, w, .inr (m, s, key) =>
    m = message ∧ s = salt ∧
      BadChallengeOnCompletion ((F.child message).child (table (Key.here z message salt))) z
        messages (fun q => table (Key.later message salt q)) w key

/-- A witness-preserving bad transition on a completed transcript belongs to one of the actual
completion keys. This only locates the generic bad transition; it does not repeat extraction. -/
theorem badChallengeAlong_completion {Salt : Type} :
    {rounds : List Round} → {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type} →
    {WitIn : StmtIn → Type} → {admissible : StmtIn → Prop} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) →
      WitOut stmt tr → Prop} →
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput) →
    (z : StmtIn) → (messages : Messages Salt rounds) → (table : Table StmtIn Salt rounds) →
    (w : WitOut z (completedPath rounds z messages table)) →
    F.BadChallengeAlong z (completedPath rounds z messages table) w →
    ∃ key ∈ completionKeys rounds z messages, BadChallengeOnCompletion F z messages table w key
  | [], _, _, _, _, _, _, _, _, _, _, bad => bad.elim
  | _ :: rounds, _, _, _, _, _, F, z, (message, salt, messages), table, w, bad => by
    rcases (F.badChallengeAlong_liftBind z message _ w).mp bad with bad | bad
    · cases bad.1
    rcases ((F.child message).badChallengeAlong_liftBind z
      (table (Key.here z message salt)) _ w).mp bad with bad | bad
    · exact ⟨Key.here z message salt, List.mem_cons_self, rfl, bad.2⟩
    · obtain ⟨key, hkey, hb⟩ := badChallengeAlong_completion
        ((F.child message).child (table (Key.here z message salt))) z messages
        (fun q => table (Key.later message salt q)) w bad
      exact ⟨Key.later message salt key,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨key, hkey, rfl⟩), rfl, rfl, hb⟩

/-- Extraction failure on a valid completed transcript identifies a completion key together with
the failing transition on the actual suffix-extracted witness.
`KnowledgeStateFunction.extraction_failure_implies_badChallengeAlong` states the corresponding
result for any protocol. -/
theorem exists_badChallenge_of_extraction_failure {Salt : Type} {rounds : List Round}
    {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type}
    {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) →
      WitOut stmt tr → Prop}
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput)
    (z : StmtIn) (messages : Messages Salt rounds) (table : Table StmtIn Salt rounds)
    (w : WitOut z (completedPath rounds z messages table))
    (valid : validOutput z (completedPath rounds z messages table) w)
    (failure : ¬ F.toFun z (.root _) ⟨⟩
      (F.extractFrom z (.root _) ⟨⟩ (completedPath rounds z messages table)
        (cast (congrArg (WitOut z)
          (PartialTranscriptAt.completeWith_root oracleRoles
            (completedPath rounds z messages table)).symm)
          w))) :
    ∃ key ∈ completionKeys rounds z messages, BadChallengeOnCompletion F z messages table w key :=
  badChallengeAlong_completion F z messages table w
    (F.extraction_failure_implies_badChallengeAlong_of_root z _ w valid failure)

/-- The answer at a bad completion key lies in `F.badChallenge` at the key's spine and history,
the event that `F.LocallyBoundedOfNodes` bounds. The statement forgets the suffix witness that
`BadChallengeOnCompletion` names. -/
theorem BadChallengeOnCompletion.mem_badChallenge {Salt : Type} :
    {rounds : List Round} → {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type} →
    {WitIn : StmtIn → Type} → {admissible : StmtIn → Prop} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) →
      WitOut stmt tr → Prop} →
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput) →
    (z : StmtIn) → (messages : Messages Salt rounds) → (table : Table StmtIn Salt rounds) →
    (w : WitOut z (completedPath rounds z messages table)) → (key : Key StmtIn Salt rounds) →
    key ∈ completionKeys rounds z messages → BadChallengeOnCompletion F z messages table w key →
    table key ∈ F.badChallenge (keySpine key) (keyHistory key table) z
  | [], _, _, _, _, _, _, _, _, _, _, key, _, _ => key.elim
  | _ :: _, _, _, _, _, _, _, _, (_, _, _), _, _, .inl _, _, ⟨rfl, hb⟩ =>
    ⟨_, hb.1, hb.2⟩
  | _ :: rounds, _, _, _, _, _, F, z, (message, salt, messages), table, w,
      .inr (_, _, key), hkey, ⟨rfl, rfl, hb⟩ => by
    have hk : key ∈ completionKeys rounds z messages := by
      simpa [completionKeys, Key.here, Key.later] using hkey
    have ih := BadChallengeOnCompletion.mem_badChallenge
      ((F.child message).child (table (Key.here z message salt))) z messages
      (fun q => table (Key.later message salt q)) w key hk hb
    have hz := completionKeys_input rounds z messages key hk
    change table (Key.later message salt key) ∈ F.badChallenge
      (.down ⟨⟩ (.down ⟨⟩ (keySpine key)))
      ⟨⟨message, rfl⟩, ⟨⟨table (Key.here key.input message salt), rfl⟩,
        keyHistory key (fun q => table (Key.later message salt q))⟩⟩ z
    rw [hz]
    exact ih

variable {Salt : Type} {rounds : List Round}
  {WitOut : StmtIn → Transcript oracleRoles (protocol rounds) → Type}
  {validOutput : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds)) →
    WitOut stmt tr → Prop}

/-- An admissible key whose answer is a bad challenge at the key's prefix. -/
def badKey
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput)
    (key : Key StmtIn Salt rounds) (table : Table StmtIn Salt rounds) : Prop :=
  admissible key.input ∧ table key ∈ F.badChallenge (keySpine key) (keyHistory key table) key.input

/-- Resampling the answer at a key makes it bad with probability at most the error of the key's
challenge node, for every background table. -/
theorem badKey_resample_bound [DecidableEq (Key StmtIn Salt rounds)]
    {F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput}
    {ε : ChallengeNode oracleRoles (protocol rounds) → ENNReal}
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) ε)
    (key : Key StmtIn Salt rounds) (table : Table StmtIn Salt rounds) :
    Pr{let u ← $ᵗ key.Challenge}[badKey F key (Function.update table key u)] ≤
      ε (keyNode key) := by
  have event : ∀ u, badKey F key (Function.update table key u) ↔
      admissible key.input ∧
        u ∈ F.badChallenge (keySpine key) (keyHistory key table) key.input := by
    intro u
    unfold badKey
    rw [keyHistory_update, Function.update_self]
  simp_rw [event]
  by_cases hz : admissible key.input
  · simp only [hz, true_and]
    let : MeasurableSpace key.Challenge := ⊤
    rw [prEvent_eq_evalDist_of_discrete]
    let : MeasurableSpace (Move oracleRoles (.challenge key.Challenge)) := ⊤
    have h := bounded key.input hz _ _ (keySpine key) rfl (keyHistory key table)
    change 𝒟[(sampleAt oracleRoles (uniformDraw rounds) (keySpine key) rfl : ProbComp
      key.Challenge)]
      (F.badChallenge (keySpine key) (keyHistory key table) key.input) ≤ ε (keyNode key) at h
    rw [sampleAt_keySpine] at h
    exact h
  · simp [hz]

/-- On every answer table, a run of the restored execution whose output is valid and whose
extraction fails queries a bad key. The adversary's witness is read at the completed transcript by
`readWitness`. -/
theorem restored_bad_trace
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput)
    (readWitness : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds))
      → W → WitOut stmt tr)
    (adversary : OracleComp (oracleSpec StmtIn Salt rounds) (StmtIn × Messages Salt rounds × W))
    (table : Table StmtIn Salt rounds)
    (bad : let result :=
        evalWithAnswerFn (QueryImpl.ofFn table) (restoredExecution rounds adversary)
      admissible result.1 ∧
        validOutput result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2) ∧
        ¬ relIn result.1
          (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2))) :
    ∃ q ∈ tableQueryLog (restoredExecution rounds adversary) table, badKey F q.1 table := by
  let result := evalWithAnswerFn (QueryImpl.ofFn table) adversary
  rcases hresult : result with ⟨z, messages, w⟩
  have heval : evalWithAnswerFn (QueryImpl.ofFn table) (restoredExecution rounds adversary) =
      (z, completedPath rounds z messages table, w) := by
    rw [restoredExecution_eval]
    change (result.1, completedPath rounds result.1 result.2.1 table, result.2.2) = _
    rw [hresult]
  dsimp only at bad
  rw [heval] at bad
  obtain ⟨hadm, hvalid, hfail⟩ := bad
  obtain ⟨key, hkey, hb⟩ := exists_badChallenge_of_extraction_failure F z messages table
    (readWitness z _ w) hvalid (fun holds => hfail (F.emptyTranscript z hadm _ holds))
  have hb := BadChallengeOnCompletion.mem_badChallenge F z messages table (readWitness z _ w)
    key hkey hb
  have hz := completionKeys_input rounds z messages key hkey
  have hmem : key ∈ (tableQueryLog (complete rounds z messages) table).map Sigma.fst := by
    rwa [complete_log_keys]
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  refine ⟨q, ?_, ?_⟩
  · simp only [restoredExecution, tableQueryLog_bind]
    apply List.mem_append_right
    change q ∈ tableQueryLog (complete rounds result.1 result.2.1) table ++ _
    rw [hresult]
    exact List.mem_append_left _ hq
  · rw [heq]
    refine ⟨hz ▸ hadm, ?_⟩
    rw [hz]
    exact hb

/-- Knowledge soundness of the restored execution: for every adversary with at most `Q` queries,
the probability that the selected input is admissible, the output read at the completed transcript
is valid and extraction fails is at most `(Q + rounds.length) * error`. -/
theorem restoredExecution_knowledge_soundness [DecidableEq (Key StmtIn Salt rounds)]
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
      StmtIn WitOut WitIn admissible relIn validOutput)
    (error : ENNReal)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds error))
    (readWitness : (stmt : StmtIn) → (tr : Transcript oracleRoles (protocol rounds))
      → W → WitOut stmt tr)
    (adversary : OracleComp (oracleSpec StmtIn Salt rounds) (StmtIn × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (restoredExecution rounds adversary).liftCompRight)}[
      admissible result.1 ∧
        validOutput result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2) ∧
        ¬ relIn result.1
          (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2))] ≤
      (Q + rounds.length) * error := by
  rw [liftCompRight, StatefulOracle.experiment_liftComp, ← Nat.cast_add]
  exact prEvent_randomOracle_le_of_bad_queries _ (Q + rounds.length)
    (restoredExecution_queryBound rounds adversary Q queryBound) _ (badKey F) error
    (badKey_resample_bound bounded) (restored_bad_trace F readWitness adversary)

end Knowledge

/-! ### Knowledge soundness of the verification games -/

section Games

variable {rounds : List Round} {I StmtIn Salt W : Type} {A : I → Type}
  {StmtOut : Path (protocol rounds) → Type} {WitIn : StmtIn × (∀ i, A i) → Type}
  {Oᵢ : ∀ i, OracleInterface (A i)}
  {outputOracles : Path (protocol rounds) → OracleBundle}
  {admissible : StmtIn × (∀ i, A i) → Prop} {relIn : (stmt : StmtIn × (∀ i, A i)) → WitIn stmt →
    Prop}
  {WitOut : (StmtIn × (∀ i, A i)) → Transcript oracleRoles (protocol rounds) → Type}
  {validOutput : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds)) →
    WitOut stmt tr → Prop}

/-- State-restoration knowledge soundness of a verifier. The knowledge state function's output
witnesses are indexed by the transcript, and `readWitness` reads the adversary's witness at the
completed transcript. The output relation may read the transcript; every accepted statement it
relates to a witness is a valid output of the knowledge state function at the read witness. For
every adversary with at most `Q` queries, the probability that the selected input is admissible,
the verifier accepts a statement related to the output witness, and backward extraction fails, is
at most `(Q + rounds.length) * error`. -/
theorem stateRestoration_knowledge_soundness [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      StmtOut tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
    (StmtIn × (∀ i, A i)) WitOut WitIn admissible
      relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr t w, verdict V stmt tr = some t → relOut stmt tr t w →
      validOutput stmt tr (readWitness stmt tr w))
    (error : ENNReal)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds error))
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (verificationGame V adversary).liftCompRight)}[
      admissible result.1 ∧
      (∃ t, result.2.2.1 = some t ∧ relOut result.1 result.2.1 t result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      (Q + rounds.length) * error := by
  rw [verificationGame_eq, liftCompRight, liftComp_map, StatefulOracle.experiment_map, prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_)
    (restoredExecution_knowledge_soundness F error bounded readWitness adversary Q queryBound)
  rintro ⟨stmt, tr, w⟩ ⟨hadm, ⟨t, ht, hrel⟩, hfail⟩
  exact ⟨hadm, fullTranscript stmt tr t w ht hrel, hfail⟩

/-- State-restoration knowledge soundness with the accepted statement's output oracle data. The
output relation reads the closed claim: the accepted statement together with the data of its
output oracles, computed from the same transcript. The bound is `(Q + rounds.length) * error`, as
in `stateRestoration_knowledge_soundness`. -/
theorem stateRestoration_oracle_knowledge_soundness
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
    (StmtIn × (∀ i, A i)) WitOut WitIn admissible
      relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr claim w, closedVerdict V stmt tr = some claim →
      relOut stmt tr claim w → validOutput stmt tr (readWitness stmt tr w))
    (error : ENNReal)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds error))
    (adversary : OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← ((StatefulOracle.cached _).experiment
      (closedVerificationGame V adversary).liftCompRight)}[
      admissible result.1 ∧
      (∃ claim, result.2.2.1 = some claim ∧ relOut result.1 result.2.1 claim result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      (Q + rounds.length) * error := by
  rw [closedVerificationGame_eq, liftCompRight, liftComp_map,
    StatefulOracle.experiment_map, prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_)
    (restoredExecution_knowledge_soundness F error bounded readWitness adversary Q queryBound)
  rintro ⟨stmt, tr, w⟩ ⟨hadm, ⟨claim, hc, hrel⟩, hfail⟩
  exact ⟨hadm, fullTranscript stmt tr claim w hc hrel, hfail⟩

/-- State-restoration knowledge soundness averaged over the adversary's private coins, which may
fail. Every fixed-coin adversary has the same query bound `Q` and may adapt to all oracle answers.
The bound is `(Q + rounds.length) * error`, as in `stateRestoration_knowledge_soundness`. -/
theorem stateRestoration_knowledge_soundness_privateCoins
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      StmtOut tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
    (StmtIn × (∀ i, A i)) WitOut WitIn admissible
      relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr t w, verdict V stmt tr = some t → relOut stmt tr t w →
      validOutput stmt tr (readWitness stmt tr w))
    (error : ENNReal)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds error))
    {Coins : Type} (coins : OptionT ProbComp Coins)
    (adversary : Coins → OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : ∀ c, IsTotalQueryBound (adversary c) Q) :
    Pr{let result ← (coins >>= fun c => OptionT.lift
        ((StatefulOracle.cached _).experiment (verificationGame V (adversary c)).liftCompRight))}[
      admissible result.1 ∧
      (∃ t, result.2.2.1 = some t ∧ relOut result.1 result.2.1 t result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      (Q + rounds.length) * error := by
  apply prEvent_bind_le_of_forall_le
  intro c
  rw [OptionT.prEvent_lift]
  exact stateRestoration_knowledge_soundness V relOut F readWitness fullTranscript error bounded
    (adversary c) Q (queryBound c)

/-- The private-coins form of `stateRestoration_oracle_knowledge_soundness`. Coin failure
contributes missing mass. -/
theorem stateRestoration_oracle_knowledge_soundness_privateCoins
    [DecidableEq (Key (StmtIn × (∀ i, A i)) Salt rounds)]
    (V : OracleVerifier []ₒ (protocol rounds) StmtIn StmtOut (.ofIndexed A Oᵢ) outputOracles)
    (relOut : StmtIn × (∀ i, A i) → (tr : Transcript oracleRoles (protocol rounds)) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W → Prop)
    (F : KnowledgeStateFunction oracleRoles (protocol rounds)
    (StmtIn × (∀ i, A i)) WitOut WitIn admissible
      relIn validOutput)
    (readWitness : (stmt : StmtIn × (∀ i, A i)) → (tr : Transcript oracleRoles (protocol rounds))
      → W →
      WitOut stmt tr)
    (fullTranscript : ∀ stmt tr claim w, closedVerdict V stmt tr = some claim →
      relOut stmt tr claim w → validOutput stmt tr (readWitness stmt tr w))
    (error : ENNReal)
    (bounded : F.LocallyBoundedOfNodes (uniformDraw rounds) (uniformEps rounds error))
    {Coins : Type} (coins : OptionT ProbComp Coins)
    (adversary : Coins → OracleComp (oracleSpec (StmtIn × (∀ i, A i)) Salt rounds)
      ((StmtIn × (∀ i, A i)) × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : ∀ c, IsTotalQueryBound (adversary c) Q) :
    Pr{let result ← (coins >>= fun c => OptionT.lift
        ((StatefulOracle.cached _).experiment
          (closedVerificationGame V (adversary c)).liftCompRight))}[
      admissible result.1 ∧
      (∃ claim, result.2.2.1 = some claim ∧ relOut result.1 result.2.1 claim result.2.2.2) ∧
      ¬ relIn result.1
        (F.extractAlong result.1 result.2.1 (readWitness result.1 result.2.1 result.2.2.2))] ≤
      (Q + rounds.length) * error := by
  apply prEvent_bind_le_of_forall_le
  intro c
  rw [OptionT.prEvent_lift]
  exact stateRestoration_oracle_knowledge_soundness V relOut F readWitness fullTranscript error
    bounded (adversary c) Q (queryBound c)

end Games

end Interactive.StateRestoration
