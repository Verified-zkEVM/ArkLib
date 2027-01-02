/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.Protocol
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.VerifierCorrectness

/-!
# Round-by-round knowledge certificates for the Binius64 opening schedule

The tree carries a fixed witness type through the schedule. The local obligations distinguish
prover messages and oracle commitments, field challenges shared by sumcheck and FRI, and the
final challenge that samples all query indices. The single-oracle specialization carries the
packed Boolean table.

## Main definitions

* `Payload`
* `SuffixPrefix`
* `SuffixPrefix.empty`
* `SuffixPrefix.push`
* `SuffixPrefix.ReachableFrom`

## Main statements

* `SuffixPrefix.Reachable.root`
* `SuffixPrefix.Reachable.sumcheck_shape`
* `SuffixPrefix.Reachable.field_count`
* `SuffixPrefix.Reachable.field_sizes`
* `rbrKnowledgeSoundness_of_scheduledSuffixRules`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Binius.Binius64.Opening

open Interactive Interaction OracleSpec OracleComp
open PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

/-- The typed payload sent or sampled at a scheduled move. -/
def Payload (F : Type) : Move → Type
  | .polynomial => CompressedSumcheck.RoundMessage F
  | .word n => Word F n
  | .fieldChallenge => F
  | .queryChallenge n q => Fin q → Fin (2 ^ n)

/-- Public messages, field challenges, and committed words before the query tuple. -/
structure SuffixPrefix (F : Type) where
  rounds : Array (CompressedSumcheck.RoundMessage F)
  challenges : Array F
  words : Array (Σ n, Word F n)

/-- The empty opening prefix. -/
def SuffixPrefix.empty (F : Type) : SuffixPrefix F := ⟨#[], #[], #[]⟩

/-- Add the next move's data to the prefix. The query tuple is handled at the leaf. -/
def SuffixPrefix.push {F : Type} (p : SuffixPrefix F) :
    (move : Move) → Payload F move → SuffixPrefix F
  | .polynomial, message => { p with rounds := p.rounds.push message }
  | .word n, word => { p with words := p.words.push ⟨n, word⟩ }
  | .fieldChallenge, challenge => { p with challenges := p.challenges.push challenge }
  | .queryChallenge _ _, _ => p

/-- The histories of a pre-query schedule, from an empty prefix. Moves carry arbitrary
values of their prescribed types. -/
inductive SuffixPrefix.ReachableFrom (F : Type) (initial : List Move) :
    List Move → SuffixPrefix F → Prop where
  | root : ReachableFrom F initial initial (.empty F)
  | step {p : SuffixPrefix F} {move : Move} {rest : List Move} :
      ReachableFrom F initial (move :: rest) p → (value : Payload F move) →
        ReachableFrom F initial rest (p.push move value)

/-- Reachability for the single-oracle schedule. -/
abbrev SuffixPrefix.Reachable (F : Type) (config : AdditiveFri.Config) :=
  ReachableFrom F (preQuerySchedule config)

/-- The empty pre-query state at the start of the single-oracle schedule. -/
theorem SuffixPrefix.Reachable.root {F : Type} {config : AdditiveFri.Config} :
    Reachable F config (preQuerySchedule config) (.empty F) :=
  ReachableFrom.root

/-- The opening carries the original packed Boolean table, not a new witness per round. -/
abbrev SuffixWitness (F : Type) (config : AdditiveFri.Config) :=
  (Fin config.challengeCount → Fin 2) → F

/-- An opening prefix has a pending sumcheck message exactly when the corresponding
field challenge has not yet been drawn. Oracle messages do not change that status. -/
inductive SumcheckSchedule : Bool → List Move → Prop
  | done : SumcheckSchedule false []
  | polynomial {rest : List Move} : SumcheckSchedule true rest →
      SumcheckSchedule false (.polynomial :: rest)
  | field {rest : List Move} : SumcheckSchedule false rest →
      SumcheckSchedule true (.fieldChallenge :: rest)
  | word {rest : List Move} {pending : Bool} (n : ℕ) : SumcheckSchedule pending rest →
      SumcheckSchedule pending (.word n :: rest)

private theorem SumcheckSchedule.prepend_words {moves rest : List Move} {pending : Bool}
    (hWords : ∀ move ∈ moves, ∃ n, move = .word n) (h : SumcheckSchedule pending rest) :
    SumcheckSchedule pending (moves ++ rest) := by
  induction moves with
  | nil => exact h
  | cons move moves ih =>
    obtain ⟨n, rfl⟩ := hWords move (by simp)
    exact .word n (ih fun m hm => hWords m (List.mem_cons_of_mem _ hm))

private theorem preQuerySchedule_sumcheckSchedule (config : AdditiveFri.Config) :
    SumcheckSchedule false (preQuerySchedule config) := by
  unfold preQuerySchedule
  generalize List.range config.challengeCount = rounds
  induction rounds with
  | nil =>
    simpa using SumcheckSchedule.prepend_words (moves := wordMovesAt config config.challengeCount)
      (rest := []) (fun _ hm => wordMovesAt_is_word config config.challengeCount _ hm) .done
  | cons i rounds ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
    exact .polynomial (SumcheckSchedule.prepend_words (moves := wordMovesAt config i)
      (fun _ hm => wordMovesAt_is_word config i _ hm) (.field ih))

/-- At a reachable prefix, the verifier has either a complete sequence of sumcheck
rounds or one extra message waiting for its field challenge. -/
theorem SuffixPrefix.Reachable.sumcheck_shape {F : Type} {config : AdditiveFri.Config}
    {rest : List Move} {p : SuffixPrefix F} (h : Reachable F config rest p) :
    ∃ pending, SumcheckSchedule pending rest ∧
      p.rounds.size = p.challenges.size + (if pending then 1 else 0) := by
  induction h with
  | root => exact ⟨false, preQuerySchedule_sumcheckSchedule config, rfl⟩
  | @step p move rest hp value ih =>
    obtain ⟨pending, hShape, hSize⟩ := ih
    cases hShape with
    | polynomial next =>
      refine ⟨true, next, ?_⟩
      change (p.rounds.push (show CompressedSumcheck.RoundMessage F from value)).size =
        p.challenges.size + 1
      erw [Array.size_push]
      simp at hSize
      simp [hSize]
    | field next =>
      refine ⟨false, next, ?_⟩
      change p.rounds.size = (p.challenges.push (show F from value)).size
      erw [Array.size_push]
      simpa using hSize
    | word n next =>
      exact ⟨pending, next, hSize⟩

/-- The number of sampled field challenges plus the number still scheduled is fixed. -/
theorem SuffixPrefix.Reachable.field_count {F : Type} {config : AdditiveFri.Config}
    {rest : List Move} {p : SuffixPrefix F} (h : Reachable F config rest p) :
    p.challenges.size + rest.countP Move.isFieldChallenge = config.challengeCount := by
  induction h with
  | root => simpa [SuffixPrefix.empty] using preQuerySchedule_fieldCount config
  | @step p move rest hp value ih =>
    cases move with
    | fieldChallenge =>
      change (p.challenges.push (show F from value)).size + _ = _
      erw [Array.size_push]
      simp [Move.isFieldChallenge, List.countP_cons] at ih
      omega
    | polynomial => simpa [SuffixPrefix.push, Move.isFieldChallenge, List.countP_cons] using ih
    | word _ => simpa [SuffixPrefix.push, Move.isFieldChallenge, List.countP_cons] using ih
    | queryChallenge _ _ =>
      simpa [SuffixPrefix.push, Move.isFieldChallenge, List.countP_cons] using ih

/-- Shape and challenge index at a field draw; the last received polynomial is pending. -/
theorem SuffixPrefix.Reachable.field_sizes {F : Type} {config : AdditiveFri.Config}
    {rest : List Move} {p : SuffixPrefix F} (h : Reachable F config (.fieldChallenge :: rest) p) :
    p.rounds.size = p.challenges.size + 1 ∧ p.challenges.size < config.challengeCount := by
  obtain ⟨pending, hShape, hSize⟩ := h.sumcheck_shape
  cases hShape
  have hc := h.field_count
  simp [Move.isFieldChallenge, List.countP_cons] at hc
  exact ⟨hSize, by omega⟩

/-- Restrict the opening's uniform sampler to any remaining list of moves. -/
def suffixDraw (F : Type) [SampleableType F] (moves : List Move) :
    QueryImpl (challengeSpec oracleRoles (protocolSpecOf F moves)) ProbComp :=
  @challengeQueryImpl _ oracleRoles (protocolSpecOf F moves) (sampleableChallenge moves)

/-- Node-local errors, with field errors indexed by the number of later field challenges. -/
noncomputable def suffixErrors (F : Type) (fieldError : ℕ → ℝ≥0∞)
    (queryError : ℝ≥0∞) :
    (moves : List Move) → ChallengeNode oracleRoles (protocolSpecOf F moves) → ℝ≥0∞
  | [], ⟨node, _⟩ => node.elim
  | .polynomial :: _, ⟨.inl _, h⟩ => nomatch h
  | .word _ :: _, ⟨.inl _, h⟩ => nomatch h
  | .fieldChallenge :: rest, ⟨.inl _, _⟩ => fieldError (rest.countP Move.isFieldChallenge)
  | .queryChallenge _ _ :: _, ⟨.inl _, _⟩ => queryError
  | .polynomial :: rest, ⟨.inr ⟨_, node⟩, h⟩ =>
    suffixErrors F fieldError queryError rest ⟨node, h⟩
  | .word _ :: rest, ⟨.inr ⟨_, node⟩, h⟩ =>
    suffixErrors F fieldError queryError rest ⟨node, h⟩
  | .fieldChallenge :: rest, ⟨.inr ⟨_, node⟩, h⟩ =>
    suffixErrors F fieldError queryError rest ⟨node, h⟩
  | .queryChallenge _ _ :: rest, ⟨.inr ⟨_, node⟩, h⟩ =>
    suffixErrors F fieldError queryError rest ⟨node, h⟩

/-- Interpret a completed suffix transcript with its preceding moves already collected. -/
def SuffixPrefix.complete {F : Type} (config : AdditiveFri.Config) :
    (moves : List Move) → SuffixPrefix F →
      OracleTranscript (protocolSpecOf F (moves ++ [queryMove config])) →
      SuffixPrefix F × QueryTuple config
  | [], p, ⟨queries, _⟩ => (p, queries)
  | move :: moves, p, tr =>
    match move with
    | .polynomial => complete config moves (p.push .polynomial tr.1) tr.2
    | .word n => complete config moves (p.push (.word n) tr.1) tr.2
    | .fieldChallenge => complete config moves (p.push .fieldChallenge tr.1) tr.2
    | .queryChallenge _ _ => complete config moves p tr.2

/-- Local rules for the sumcheck/FRI suffix of a proof. The final challenge uses a candidate
extracted before the query tuple is sampled. -/
structure ScheduledSuffixRules (F : Type) [SampleableType F] (config : AdditiveFri.Config)
    (initial : List Move) (Witness : Type) (fieldError : ℕ → ℝ≥0∞) (queryError : ℝ≥0∞) where
  good : List Move → SuffixPrefix F → Witness → Prop
  accepts : SuffixPrefix F → QueryTuple config → Prop
  extract : SuffixPrefix F → Witness
  polynomialBack : ∀ rest p, SuffixPrefix.ReachableFrom F initial (.polynomial :: rest) p →
    ∀ msg w, good rest (p.push .polynomial msg) w → good (.polynomial :: rest) p w
  wordBack : ∀ n rest p, SuffixPrefix.ReachableFrom F initial (.word n :: rest) p →
    ∀ word w, good rest (p.push (.word n) word) w → good (.word n :: rest) p w
  fieldBound : ∀ rest p, SuffixPrefix.ReachableFrom F initial (.fieldChallenge :: rest) p →
    Pr{let c ← $ᵗ F}[∃ w, ¬ good (.fieldChallenge :: rest) p w ∧
      good rest (p.push .fieldChallenge c) w] ≤ fieldError (rest.countP Move.isFieldChallenge)
  queryBound : ∀ p, SuffixPrefix.ReachableFrom F initial [] p →
    Pr{let qs ← $ᵗ (QueryTuple config)}[¬ good [] p (extract p) ∧ accepts p qs] ≤
      queryError

private theorem noQuery_cons {head : Move} {rest : List Move}
    (h : ∀ n q, .queryChallenge n q ∉ head :: rest) :
    ∀ n q, .queryChallenge n q ∉ rest :=
  fun n q hm => h n q (List.mem_cons_of_mem _ hm)

variable {F : Type} [SampleableType F] {config : AdditiveFri.Config}
  {initial : List Move} {Witness : Type}
  {fieldError : ℕ → ℝ≥0∞} {queryError : ℝ≥0∞}

/-- Build ArkLib's knowledge tree on the actual scheduled opening. -/
@[no_expose]
noncomputable def ScheduledSuffixRules.tree (rules : ScheduledSuffixRules F config initial Witness
      fieldError queryError) :
    (moves : List Move) → (p : SuffixPrefix F) →
    SuffixPrefix.ReachableFrom F initial moves p → (∀ n q, .queryChallenge n q ∉ moves) →
    RBRKnowledgeTree oracleRoles (protocolSpecOf F (moves ++ [queryMove config]))
      (Witness) (rules.good moves p) (fun _ => Unit)
      (fun tr _ => let result := SuffixPrefix.complete config moves p tr
        rules.accepts result.1 result.2)
      (suffixDraw F (moves ++ [queryMove config]))
      (suffixErrors F fieldError queryError
        (moves ++ [queryMove config]))
  | [], p, hp, _ => by
    refine .oracleChallenge (fun _ => Witness)
      (fun qs w => rules.accepts p qs ∧ w = rules.extract p) (fun _ => id) ?_ ?_
    · refine (prEvent_mono _ _ _ ?_).trans (rules.queryBound p hp)
      rintro qs ⟨w, hFalse, hAccept, rfl⟩
      exact ⟨hFalse, hAccept⟩
    · exact fun qs => .done (fun _ => rules.extract p) (fun _ h => ⟨h, rfl⟩)
  | .polynomial :: moves, p, hp, hq => by
    refine .message (fun _ => Witness)
      (fun msg => rules.good moves (p.push .polynomial msg)) (fun _ => id)
      (rules.polynomialBack moves p hp) ?_
    exact fun msg => rules.tree moves _ (.step hp msg) (noQuery_cons hq)
  | .word n :: moves, p, hp, hq => by
    refine .oracle (fun _ => Witness)
      (fun word => rules.good moves (p.push (.word n) word)) (fun _ => id)
      (rules.wordBack n moves p hp) ?_
    exact fun word => rules.tree moves _ (.step hp word) (noQuery_cons hq)
  | .fieldChallenge :: moves, p, hp, hq => by
    refine .oracleChallenge (fun _ => Witness)
      (fun c => rules.good moves (p.push .fieldChallenge c)) (fun _ => id) ?_ ?_
    · change Pr{let c ← $ᵗ F}[∃ w, ¬ rules.good (.fieldChallenge :: moves) p w ∧
        rules.good moves (p.push .fieldChallenge c) w] ≤
        fieldError ((moves ++ [queryMove config]).countP
          Move.isFieldChallenge)
      simpa [Move.isFieldChallenge] using rules.fieldBound moves p hp
    · exact fun c => rules.tree moves _ (.step hp c) (noQuery_cons hq)
  | .queryChallenge n q :: _, _, _, hq => (hq n q (by simp)).elim

/-! ### Scheduled suffix knowledge certificate -/
/-- The scheduled certificate, with the root and terminal implications supplied by the caller. -/
noncomputable def ScheduledSuffixRules.certificate
    (rules : ScheduledSuffixRules F config initial Witness fieldError queryError)
    (hq : ∀ n q, .queryChallenge n q ∉ initial)
    (relIn : Witness → Prop)
    (validOut : OracleTranscript (protocolSpecOf F (initial ++ [queryMove config])) → Unit → Prop)
    (hRoot : ∀ w, rules.good initial (.empty F) w → relIn w)
    (hAccept : ∀ tr, validOut tr () →
      let result := SuffixPrefix.complete config initial (.empty F) tr
      rules.accepts result.1 result.2) :
    RBRKnowledgeCert oracleRoles (protocolSpecOf F (initial ++ [queryMove config])) Witness relIn
      (fun _ => Unit) validOut (suffixDraw F (initial ++ [queryMove config]))
      (suffixErrors F fieldError queryError (initial ++ [queryMove config])) := by
  apply RBRKnowledgeCert.ofTree
  exact (rules.tree initial (.empty F) .root hq).weaken hRoot (fun tr w => by
    cases w
    exact hAccept tr)

/-- Apply the common certificate to an oracle verifier on this schedule. -/
theorem rbrKnowledgeSoundness_of_scheduledSuffixRules
    {StmtIn StmtOut : Type} {Is Os : OracleBundle}
    (V : OracleVerifier (protocolSpecOf F (initial ++ [queryMove config])) StmtIn StmtOut Is Os)
    (hq : ∀ n q, .queryChallenge n q ∉ initial)
    (inputRelation : Set ((StmtIn × Is.Data) × Witness))
    (rules : ∀ _ : StmtIn × Is.Data,
      ScheduledSuffixRules F config initial Witness fieldError queryError)
    (hRoot : ∀ claim w, (rules claim).good initial (.empty F) w → (claim, w) ∈ inputRelation)
    (hAccept : ∀ claim tr, V.validAcceptance claim tr Set.univ →
      let result := SuffixPrefix.complete config initial (.empty F) tr
      (rules claim).accepts result.1 result.2) :
    V.rbrKnowledgeSoundnessUsing (suffixDraw F (initial ++ [queryMove config]))
      inputRelation (Set.univ : Set (OracleVerifier.Output StmtOut Os × Unit))
      (suffixErrors F fieldError queryError (initial ++ [queryMove config])) := by
  apply RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing
  intro claim
  simpa only [Set.mem_univ, Set.ofPred_true] using
    (rules claim).certificate hq (fun w => (claim, w) ∈ inputRelation) (fun tr _ =>
      V.validAcceptance claim tr Set.univ) (hRoot claim) (hAccept claim)

/-- Apply the scheduled rules to an equal list of moves while keeping the oracle verifier's
types and its challenge sampler. -/
theorem rbrKnowledgeSoundness_of_equalSchedule {StmtIn StmtOut : Type}
    {actual : List Move} {Is Os : OracleBundle}
    (moves : actual = initial ++ [queryMove config])
    (V : OracleVerifier (protocolSpecOf F actual) StmtIn StmtOut Is Os)
    (noQuery : ∀ n q, .queryChallenge n q ∉ initial)
    (inputRelation : Set ((StmtIn × Is.Data) × Witness))
    (rules : ∀ _ : StmtIn × Is.Data,
      ScheduledSuffixRules F config initial Witness fieldError queryError)
    (hRoot : ∀ claim w, (rules claim).good initial (.empty F) w → (claim, w) ∈ inputRelation)
    (hAccept : ∀ claim tr, V.validAcceptance claim tr Set.univ →
      let tr' := cast (congrArg (fun rest => OracleTranscript (protocolSpecOf F rest)) moves) tr
      let result := SuffixPrefix.complete config initial (.empty F) tr'
      (rules claim).accepts result.1 result.2) :
    V.rbrKnowledgeSoundnessUsing (suffixDraw F actual)
      inputRelation (Set.univ : Set (OracleVerifier.Output StmtOut Os × Unit))
      (suffixErrors F fieldError queryError actual) := by
  subst actual
  exact rbrKnowledgeSoundness_of_scheduledSuffixRules V noQuery inputRelation rules hRoot hAccept

/-- The shared suffix rules specialized to the single-oracle opening. -/
abbrev SuffixRules (F : Type) [SampleableType F] (config : AdditiveFri.Config)
    (fieldError : ℕ → ℝ≥0∞) (queryError : ℝ≥0∞) :=
  ScheduledSuffixRules F config (preQuerySchedule config) (SuffixWitness F config)
    fieldError queryError

/-- The common certificate on the single-oracle schedule with its uniform sampler. -/
noncomputable def SuffixRules.certificate (rules : SuffixRules F config fieldError queryError)
    (relIn : SuffixWitness F config → Prop)
    (validOut : OracleTranscript (protocolSpec F config) → Unit → Prop)
    (hRoot : ∀ w, rules.good (preQuerySchedule config) (.empty F) w → relIn w)
    (hAccept : ∀ tr, validOut tr () →
      let result := SuffixPrefix.complete config (preQuerySchedule config) (.empty F) tr
      rules.accepts result.1 result.2) :
    RBRKnowledgeCert oracleRoles (protocolSpec F config) (SuffixWitness F config)
      relIn (fun _ => Unit) validOut (uniformDraw F config)
      (suffixErrors F fieldError queryError (schedule config)) :=
  ScheduledSuffixRules.certificate rules (not_query_in_preQuerySchedule config)
    relIn validOut hRoot hAccept

/-- The oracle verifier is round-by-round knowledge-sound when its schedule-local
obligations, root relation, and terminal implication hold for every input. -/
theorem rbrKnowledgeSoundness_of_suffixRules [CommRing F] [DecidableEq F]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (inputRelation : Set ((Opening.Statement F config.challengeCount ×
      Word F config.logInputLength) × SuffixWitness F config))
    (rules : ∀ _ : Opening.Statement F config.challengeCount × Word F config.logInputLength,
      SuffixRules F config fieldError queryError)
    (hRoot : ∀ claim w,
      (rules claim).good (preQuerySchedule config) (.empty F) w → (claim, w) ∈ inputRelation)
    (hAccept : ∀ claim tr, (verifier config twiddle).validAcceptance claim tr Set.univ →
      let result := SuffixPrefix.complete config (preQuerySchedule config) (.empty F) tr
      (rules claim).accepts result.1 result.2) :
    (verifier config twiddle).rbrKnowledgeSoundnessUsing (uniformDraw F config)
      inputRelation (Set.univ : Set (OracleVerifier.Output Unit OracleBundle.empty × Unit))
      (suffixErrors F fieldError queryError (schedule config)) := by
  apply RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing
  intro claim
  simpa only [Set.mem_univ, Set.ofPred_true] using
    (rules claim).certificate (fun w => (claim, w) ∈ inputRelation) (fun tr _ =>
      (verifier config twiddle).validAcceptance claim tr Set.univ) (hRoot claim) (hAccept claim)

/-- Read the input word and each committed word by their verification indices. -/
def SuffixPrefix.reader (p : SuffixPrefix F) (input : Word F config.logInputLength)
    (round index : ℕ) : Option F :=
  ((Array.ofFn input :: p.words.toList.map (fun word => Array.ofFn word.2))[round]?).bind
    (fun word => word[index]?)

/-- Execute the pure opening verifier on the collected messages and committed words. -/
def SuffixPrefix.verify [CommRing F] [DecidableEq F] (p : SuffixPrefix F)
    (twiddle : ℕ → ℕ → F) (stmt : Opening.Statement F config.challengeCount)
    (input : Word F config.logInputLength) (qs : QueryTuple config) : Option F :=
  Opening.verifyQueries config twiddle stmt.target
    (fun (cs : Array F) => stmt.evaluateMultiplier fun i => cs[i.val]?.getD 0)
    (p.reader input) p.rounds p.challenges (Array.ofFn fun j => (qs j).val)

omit [SampleableType F] in
private theorem toView_polynomial (moves : List Move) (msg : CompressedSumcheck.RoundMessage F)
    (tail : OracleTranscript (protocolSpecOf F moves)) :
    toView (protocolSpecOf F (.polynomial :: moves)) ⟨msg, tail⟩ =
      ⟨msg, toView (protocolSpecOf F moves) tail⟩ := rfl

omit [SampleableType F] in
private theorem toView_word (moves : List Move) {n : ℕ} (word : Word F n)
    (tail : OracleTranscript (protocolSpecOf F moves)) :
    toView (protocolSpecOf F (.word n :: moves)) ⟨word, tail⟩ =
      ⟨(), toView (protocolSpecOf F moves) tail⟩ := rfl

omit [SampleableType F] in
private theorem toView_field (moves : List Move) (c : F)
    (tail : OracleTranscript (protocolSpecOf F moves)) :
    toView (protocolSpecOf F (.fieldChallenge :: moves)) ⟨c, tail⟩ =
      ⟨c, toView (protocolSpecOf F moves) tail⟩ := rfl

omit [SampleableType F] in
private theorem toView_queries (config : AdditiveFri.Config) (qs : QueryTuple config)
    (tail : OracleTranscript (protocolSpecOf F [])) :
    toView (protocolSpecOf F [queryMove config]) ⟨qs, tail⟩ =
      ⟨qs, toView (protocolSpecOf F []) tail⟩ := rfl

omit [SampleableType F] in
/-- Extract transcript data and words from `SuffixPrefix.complete`. -/
theorem complete_data (config : AdditiveFri.Config) (moves : List Move) (p : SuffixPrefix F)
    (tr : OracleTranscript (protocolSpecOf F (moves ++ [queryMove config])))
    (hq : ∀ n q, .queryChallenge n q ∉ moves) :
    let all := moves ++ [queryMove config]
    let data := viewData all (toView (protocolSpecOf F all) tr)
    let result := p.complete config moves tr
    result.1.rounds.toList = p.rounds.toList ++ data.rounds ∧
      result.1.challenges.toList = p.challenges.toList ++ data.challenges ∧
      result.1.words.toList.map (fun word => Array.ofFn word.2) =
        p.words.toList.map (fun word => Array.ofFn word.2) ++ committedWords all tr ∧
      List.ofFn (fun j => (result.2 j).val) = data.queries := by
  induction moves generalizing p with
  | nil =>
    obtain ⟨queries, tail⟩ := tr
    simp [SuffixPrefix.complete, toView_queries, viewData, committedWords]
  | cons move moves ih =>
    have hq' : ∀ n q, .queryChallenge n q ∉ moves := noQuery_cons hq
    cases move with
    | polynomial =>
      obtain ⟨msg, tail⟩ := tr
      simpa [SuffixPrefix.complete, SuffixPrefix.push, toView_polynomial, viewData,
        committedWords, List.append_assoc]
        using ih (p.push .polynomial msg) tail hq'
    | word n =>
      obtain ⟨word, tail⟩ := tr
      simpa [SuffixPrefix.complete, SuffixPrefix.push, toView_word, viewData,
        committedWords, List.append_assoc]
        using ih (p.push (.word n) word) tail hq'
    | fieldChallenge =>
      obtain ⟨c, tail⟩ := tr
      simpa [SuffixPrefix.complete, SuffixPrefix.push, toView_field, viewData,
        committedWords, List.append_assoc]
        using ih (p.push .fieldChallenge c) tail hq'
    | queryChallenge n q => exact (hq n q (by simp)).elim

omit [SampleableType F] in
/-- The complete-prefix evaluator is exactly the oracle verifier decision on that
transcript, with the successful evaluation mapped to its acceptance marker. -/
theorem verifyWith_eq_suffixPrefix_verify [CommRing F] [DecidableEq F] (config : AdditiveFri.Config)
    (twiddle : ℕ → ℕ → F) (stmt : Opening.Statement F config.challengeCount)
    (input : Word F config.logInputLength) (tr : OracleTranscript (protocolSpec F config)) :
    let result := SuffixPrefix.complete config (preQuerySchedule config) (.empty F) tr
    (verifier config twiddle).verifyWith stmt (toView (protocolSpec F config) tr)
      (input, viewMessages (protocolSpec F config) tr) =
      (result.1.verify twiddle stmt input result.2).map (fun _ => ()) := by
  let result := SuffixPrefix.complete config (preQuerySchedule config) (.empty F) tr
  let data := viewData (schedule config) (toView (protocolSpec F config) tr)
  obtain ⟨hr, hc, hw, hq⟩ := complete_data config (preQuerySchedule config) (.empty F) tr
    (not_query_in_preQuerySchedule config)
  have hRounds : result.1.rounds = data.rounds.toArray := Array.toList_inj.mp <| by
    simpa [result, data, SuffixPrefix.empty, protocolSpec, schedule, preQuerySchedule] using hr
  have hChallenges : result.1.challenges = data.challenges.toArray := Array.toList_inj.mp <| by
    simpa [result, data, SuffixPrefix.empty, protocolSpec, schedule, preQuerySchedule] using hc
  have hReader : result.1.reader input = transcriptReader config input tr := by
    funext round index
    simp only [SuffixPrefix.reader, transcriptReader]
    have hWords : result.1.words.toList.map (fun word => Array.ofFn word.2) =
        committedWords (schedule config) tr := by
      simpa [result, SuffixPrefix.empty, schedule, preQuerySchedule] using hw
    rw [hWords]
  have hQueries : (Array.ofFn fun j => (result.2 j).val) = data.queries.toArray :=
    Array.toList_inj.mp <| by
      simpa [result, data, protocolSpec, schedule, preQuerySchedule] using hq
  rw [verifyWith_eq_verifyQueries]
  change _ = (result.1.verify twiddle stmt input result.2).map _
  rw [SuffixPrefix.verify, hRounds, hChallenges, hReader, hQueries]

/-- Instantiate the terminal implication with executable acceptance on the collected
prefix and the sampled query tuple. -/
theorem rbrKnowledgeSoundness_of_executableRules [CommRing F] [DecidableEq F]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (inputRelation : Set ((Opening.Statement F config.challengeCount ×
      Word F config.logInputLength) × SuffixWitness F config))
    (rules : ∀ _ : Opening.Statement F config.challengeCount × Word F config.logInputLength,
      SuffixRules F config fieldError queryError)
    (hRoot : ∀ claim w,
      (rules claim).good (preQuerySchedule config) (.empty F) w → (claim, w) ∈ inputRelation)
    (hAccept : ∀ claim p qs, (p.verify twiddle claim.1 claim.2 qs).isSome →
      (rules claim).accepts p qs) :
    (verifier config twiddle).rbrKnowledgeSoundnessUsing (uniformDraw F config)
      inputRelation (Set.univ : Set (OracleVerifier.Output Unit OracleBundle.empty × Unit))
      (suffixErrors F fieldError queryError (schedule config)) := by
  apply rbrKnowledgeSoundness_of_suffixRules config twiddle inputRelation rules hRoot
  intro claim tr hValid
  obtain ⟨_, hVerify, _⟩ := (OracleVerifier.validAcceptance_iff_verifyWith ..).mp hValid
  rw [verifyWith_eq_suffixPrefix_verify] at hVerify
  have hSuccess := congrArg Option.isSome hVerify
  rw [Option.isSome_map] at hSuccess
  exact hAccept claim _ _ hSuccess

end Binius.Binius64.LiftedMultiOpening.Suffix
