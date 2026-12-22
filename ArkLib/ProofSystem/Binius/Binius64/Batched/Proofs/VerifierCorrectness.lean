/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Schedule
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.VerifierCorrectness

/-!
# Interpreting the Binius64 batched opening verifier

The original input words and the folded words in a complete transcript supply the two
executable readers. The terminal read returns the last folded word in full. Thus the oracle-layer
decision agrees with the array verifier on the same words, messages, and challenges.

## Main definitions

* `explicitVerifyOn`

## Main statements

* `simulate_readInput`
* `suffix_verifyWith_eq_verifyQueries`
* `input_sizes`
* `terminal_of_foldedWordsMatch`
* `suffix_verifyWith_eq_verify`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched Interactive Interaction OracleComp OracleSpec
open Binius.Binius64.Opening (Move committedWords readFoldedSymbol)
open Binius.Binius64.Opening
  (simulate_readFoldedSymbol simulateOpt simulateOpt_hom simulateOpt_mk
    simulateOpt_mapM simulateOpt_readBlockM simulateOpt_reduceCommittedQueriesM
    simulateOpt_verifyTerminalM)

/-- Interpret a oracle query to one of the original input words as a local array lookup. -/
theorem simulate_readInput {F : Type} {p : OracleProtocolSpec} (config : Config)
    (input : InputWords F config) (tr : OracleTranscript p) (oracle index : ℕ) :
    let view := toView p tr
    let impl := (pathBundle (inputOracle F config) p view.path).answer
      (input, viewMessages p tr)
    simulateQ impl (readInput config view oracle index).run =
      (Array.ofFn (fun i : Fin config.oracles.size => Array.ofFn (input i)))[oracle]?.bind
        (·[index]?) := by
  dsimp only
  by_cases ho : oracle < config.oracles.size
  · rw [getElem?_pos _ _ (by simpa only [Array.size_ofFn] using ho), Array.getElem_ofFn]
    simp only [readInput, dite_eq_left ho]
    let word := Array.ofFn (input ⟨oracle, ho⟩)
    change _ = word[index]?
    by_cases hi : index < config.inputLength config.oracles[oracle]
    · have hWord : index < word.size := by
        simpa only [word, Array.size_ofFn, Fin.getElem_fin] using hi
      erw [dite_eq_left hi, getElem?_pos word _ hWord]
      simp only [word, Array.getElem_ofFn]
      rfl
    · have hWord : ¬index < word.size := by
        simpa only [word, Array.size_ofFn, Fin.getElem_fin] using hi
      erw [dite_eq_right hi, getElem?_neg word _ hWord]
      rfl
  · rw [getElem?_neg _ _ (by simpa only [Array.size_ofFn] using ho)]
    simp only [readInput, dite_eq_right ho]
    rfl

section Simulation

variable {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec Id)

private theorem simulateOpt_forInList {α β : Type} (xs : List α) (initial : β)
    (step : α → β → OptionT (OracleComp spec) (ForInStep β)) :
    simulateOpt impl (forIn xs initial step) =
      forIn xs initial (fun x b => simulateOpt impl (step x b)) := by
  induction xs generalizing initial with
  | nil => exact (simulateOpt_hom impl).map_pure _
  | cons x xs ih =>
    simp only [List.forIn_cons, (simulateOpt_hom impl).map_bind]
    congr 1
    funext step
    cases step with
    | done b => exact (simulateOpt_hom impl).map_pure b
    | yield b => exact ih b

private theorem simulateOpt_forInArray {α β : Type} (xs : Array α) (initial : β)
    (step : α → β → OptionT (OracleComp spec) (ForInStep β)) :
    simulateOpt impl (forIn xs initial step) =
      forIn xs initial (fun x b => simulateOpt impl (step x b)) := by
  simpa only [Array.forIn_toList] using simulateOpt_forInList impl xs.toList initial step

variable {F : Type} [CommRing F]

private theorem simulateOpt_firstClaimsM (config : Config)
    (read : ℕ → ℕ → OptionT (OracleComp spec) F) (challenges : Array F) (queries : Array ℕ) :
    simulateOpt impl (AdditiveFri.Batch.firstClaimsM config read challenges queries) =
      AdditiveFri.Batch.firstClaimsM config (fun r i => simulateOpt impl (read r i))
        challenges queries := by
  unfold AdditiveFri.Batch.firstClaimsM
  split
  · exact simulateOpt_mk impl none
  · simp only [(simulateOpt_hom impl).map_bind, (simulateOpt_hom impl).map_pure,
      simulateOpt_forInArray, AdditiveFri.Batch.addOracleClaimsM, simulateOpt_mapM,
        simulateOpt_readBlockM]

variable [DecidableEq F]

private theorem simulateOpt_verifyBatchFri (config : Config) (twiddle : ℕ → ℕ → F)
    (readInput readFolded : ℕ → ℕ → OptionT (OracleComp spec) F)
    (terminal : OptionT (OracleComp spec) (Array F)) (challenges : Array F)
    (queries : Array ℕ) :
    simulateOpt impl
      (AdditiveFri.Batch.verifyQueriesM config twiddle readInput readFolded terminal challenges
        queries) =
    AdditiveFri.Batch.verifyQueriesM config twiddle (fun r i => simulateOpt impl (readInput r i))
      (fun r i => simulateOpt impl (readFolded r i)) (simulateOpt impl terminal) challenges
      queries := by
  unfold AdditiveFri.Batch.verifyQueriesM
  dsimp only
  split
  · exact simulateOpt_mk impl none
  · simp only [AdditiveFri.verifyFoldedQueriesM, (simulateOpt_hom impl).map_bind,
    simulateOpt_firstClaimsM,
      simulateOpt_reduceCommittedQueriesM, simulateOpt_verifyTerminalM]

private theorem simulateOpt_verifyBatchOpening (config : Config) (twiddle : ℕ → ℕ → F)
    (claim : F) (evaluate : Array F → Array F → F)
    (readInput readFolded : ℕ → ℕ → OptionT (OracleComp spec) F)
    (terminal : OptionT (OracleComp spec) (Array F)) (gamma maskClaim : Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (challenges : Array F)
    (queries : Array ℕ) :
    simulateOpt impl (Batched.verifyQueriesM config twiddle claim evaluate
      readInput readFolded terminal gamma maskClaim rounds challenges queries) =
    Batched.verifyQueriesM config twiddle claim evaluate
      (fun r i => simulateOpt impl (readInput r i)) (fun r i => simulateOpt impl (readFolded r i))
      (simulateOpt impl terminal) gamma maskClaim rounds challenges queries := by
  unfold Batched.verifyQueriesM Batched.verifyWithFri
  split
  · exact simulateOpt_mk impl none
  · simp only [(simulateOpt_hom impl).map_bind, simulateOpt_mk, Opening.verifyWithFri,
      simulateOpt_verifyBatchFri]

end Simulation

/-- The protocol suffix decision agrees with the array verifier with explicit input and
folded-word readers. It reads the terminal word by querying its entire symbol range. -/
theorem suffix_verifyWith_eq_verifyQueries {F : Type} [CommRing F] [DecidableEq F]
    (config : Config) (twiddle : ℕ → ℕ → F) (stmt : SuffixStatement F config)
    (input : InputWords F config)
    (tr : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config))) :
    let view := toView (Opening.protocolSpecOf F (suffixSchedule config)) tr
    let data := Opening.viewData (suffixSchedule config) view
    let inputs := Array.ofFn (fun i : Fin config.oracles.size => Array.ofFn (input i))
    let words := (committedWords (suffixSchedule config) tr).toArray
    let readInput := fun r i => OptionT.mk (m := Id) (inputs[r]?.bind (·[i]?))
    let readFolded := fun r i => OptionT.mk (m := Id) (words[r]?.bind (·[i]?))
    let terminal := AdditiveFri.readBlockM readFolded config.foldArities.length 0
      (2 ^ config.toFri.logTerminalLength)
    (suffixVerifier config twiddle).verifyWith stmt view (input, viewMessages _ tr) =
      (Batched.verifyQueriesM config twiddle stmt.relation.claim
        (evaluateMultiplier config (combinedTransparents stmt.relation)) readInput readFolded
        terminal (stmt.mask.map Prod.snd) (stmt.mask.map Prod.fst) data.rounds.toArray
        data.challenges.toArray data.queries.toArray).run.map (fun _ => ()) := by
  let moves := suffixSchedule config
  let p := Opening.protocolSpecOf F moves
  let view := toView p tr
  let data := Opening.viewData moves view
  let impl := (pathBundle (inputOracle F config) p view.path).answer (input, viewMessages p tr)
  let inputReader := readInput (F := F) config view
  let foldedReader := readFoldedSymbol (inputOracle F config) view
  let terminal := AdditiveFri.readBlockM foldedReader config.foldArities.length 0
    (2 ^ config.toFri.logTerminalLength)
  let opening := Batched.verifyQueriesM config twiddle stmt.relation.claim
    (evaluateMultiplier config (combinedTransparents stmt.relation)) inputReader foldedReader
    terminal (stmt.mask.map Prod.snd) (stmt.mask.map Prod.fst) data.rounds.toArray
    data.challenges.toArray data.queries.toArray
  change (simulateOpt impl (opening >>= fun _ => pure ())).run = _
  rw [(simulateOpt_hom impl).map_bind]
  unfold opening terminal
  rw [simulateOpt_verifyBatchOpening, simulateOpt_readBlockM]
  have hInput : (fun r i => simulateOpt impl (inputReader r i)) =
      (fun r i => OptionT.mk (m := Id)
        ((Array.ofFn (fun j : Fin config.oracles.size => Array.ofFn (input j)))[r]?.bind
          (·[i]?))) := by
    funext r i
    exact OptionT.ext (simulate_readInput config input tr r i)
  have hFolded : (fun r i => simulateOpt impl (foldedReader r i)) =
      (fun r i => OptionT.mk (m := Id) (((committedWords moves tr).toArray)[r]?.bind
        (·[i]?))) := by
    funext r i
    apply OptionT.ext
    change simulateQ impl (foldedReader r i).run =
      (committedWords moves tr).toArray[r]?.bind (·[i]?)
    simpa only [List.getElem?_toArray] using
      simulate_readFoldedSymbol (inputOracle F config) input moves tr r i
  rw [hInput, hFolded]
  have hTerm := congrArg (fun read =>
    AdditiveFri.readBlockM read config.foldArities.length 0 (2 ^ config.toFri.logTerminalLength))
      hFolded
  change AdditiveFri.readBlockM (Opening.simulatedReader impl foldedReader)
    config.foldArities.length 0
    (2 ^ config.toFri.logTerminalLength) = _ at hTerm
  rw [hTerm]
  simp only [(simulateOpt_hom impl).map_pure, OptionT.run_bind, OptionT.run_pure]
  let inputs := Array.ofFn fun j : Fin config.oracles.size => Array.ofFn (input j)
  let words := (committedWords moves tr).toArray
  let readIn : ℕ → ℕ → OptionT Id F := fun r i => OptionT.mk (inputs[r]?.bind (·[i]?))
  let readFold : ℕ → ℕ → OptionT Id F := fun r i => OptionT.mk (words[r]?.bind (·[i]?))
  let readEnd := AdditiveFri.readBlockM readFold config.foldArities.length 0
    (2 ^ config.toFri.logTerminalLength)
  let answer := (Batched.verifyQueriesM config twiddle stmt.relation.claim
    (evaluateMultiplier config (combinedTransparents stmt.relation)) readIn readFold readEnd
    (stmt.mask.map Prod.snd) (stmt.mask.map Prod.fst) data.rounds.toArray
    data.challenges.toArray data.queries.toArray).run
  change Option.elimM (m := Id) answer (pure none) (fun _ => pure (some ())) =
    answer.map (fun _ => ())
  cases answer <;> rfl

/-! ### Input sizes and reader agreement -/
/-- Input words match the configured batch oracle sizes. -/
theorem input_sizes (config : Config) {F : Type}
    (input : InputWords F config) :
    AdditiveFri.Batch.inputSizesMatch config (Array.ofFn fun i => Array.ofFn (input i)) = true := by
  simp only [AdditiveFri.Batch.inputSizesMatch, Array.size_ofFn, beq_self_eq_true, Bool.true_and]
  apply Array.all_eq_true_iff_forall_mem.mpr
  rintro slot hs
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hs
  simp only [Array.getElem_zip, Array.getElem_ofFn, Array.size_ofFn, Fin.getElem_fin,
    beq_self_eq_true]

/-- Reading the terminal word in full agrees with the last word of a matching folded array. -/
theorem terminal_of_foldedWordsMatch {F : Type} [CommRing F]
    (config : AdditiveFri.Config) (words : Array (Array F))
    (hWords : config.foldedWordsMatch words = true) :
    ∃ terminal, words.back? = some terminal ∧
      AdditiveFri.readBlockM (m := Id) (fun r i => OptionT.mk (words[r]?.bind (·[i]?)))
        config.foldArities.length 0 (2 ^ config.logTerminalLength) = pure terminal := by
  have hSizes : words.map Array.size = (config.foldedLogLengths.map (2 ^ ·)).toArray :=
    beq_iff_eq.mp hWords
  have hLen : words.size = config.foldArities.length + 1 := by
    simpa using congrArg Array.size hSizes
  have hBound : config.foldArities.length < words.size := by omega
  let terminal := words[config.foldArities.length]'hBound
  have hLastIdx : words[config.foldArities.length]? = some terminal :=
    getElem?_pos words config.foldArities.length hBound
  have hLast : words.back? = some terminal := by
    rw [Array.back?_eq_getElem?, hLen, Nat.add_sub_cancel]
    exact hLastIdx
  have hTerminalSize : terminal.size = 2 ^ config.logTerminalLength := by
    simpa [Array.back?_map, List.back?_toArray, List.getLast?_map, hLast] using
      congrArg Array.back? hSizes
  refine ⟨terminal, hLast, ?_⟩
  rw [AdditiveFri.read_blockM_eq_extract _ _ _ _ terminal (by simp [hTerminalSize])]
  · rw [Nat.zero_add, ← hTerminalSize, Array.extract_size]
  · intro i
    change OptionT.mk (m := Id) (words[config.foldArities.length]?.bind
      fun word => word[i]?) = _
    rw [hLastIdx]
    rfl

/-- When the folded words have the scheduled lengths, the protocol suffix decision agrees with
the array verifier on the materialized words and public transcript. -/
theorem suffix_verifyWith_eq_verify {F : Type} [CommRing F] [DecidableEq F]
    (config : Config) (twiddle : ℕ → ℕ → F) (stmt : SuffixStatement F config)
    (input : InputWords F config)
    (tr : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config)))
    (hWords : config.toFri.foldedWordsMatch (committedWords (suffixSchedule config) tr).toArray =
      true) :
    let view := toView (Opening.protocolSpecOf F (suffixSchedule config)) tr
    let data := Opening.viewData (suffixSchedule config) view
    let inputs := Array.ofFn fun i : Fin config.oracles.size => Array.ofFn (input i)
    let words := (committedWords (suffixSchedule config) tr).toArray
    (suffixVerifier config twiddle).verifyWith stmt view (input, viewMessages _ tr) =
      (Batched.verify config twiddle stmt.relation.claim
        (evaluateMultiplier config (combinedTransparents stmt.relation)) inputs
        (stmt.mask.map Prod.snd) data.challenges.toArray
        ⟨stmt.mask.map Prod.fst, ⟨data.rounds.toArray, words⟩⟩ data.queries.toArray).map
        (fun _ => ()) := by
  dsimp only
  rw [suffix_verifyWith_eq_verifyQueries]
  let words := (committedWords (suffixSchedule config) tr).toArray
  obtain ⟨terminal, hLast, hRead⟩ := terminal_of_foldedWordsMatch config.toFri words hWords
  unfold Batched.verify Batched.verifyQueriesM
  congr 2
  congr 1
  funext challenges
  unfold AdditiveFri.Batch.verify
  dsimp only
  rw [input_sizes config input, hWords]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  erw [hLast, hRead]
  rfl

/-- Verify the combined statement using the arrays materialized from a full oracle transcript. -/
def explicitVerifyOn {F : Type} [CommRing F] [DecidableEq F]
    (config : Config) (twiddle : ℕ → ℕ → F)
    (relations : List (LiteralRelation F config)) (input : InputWords F config)
    (tr : OracleTranscript (protocolSpec F config)) : Option Unit :=
  let pre := headProtocolSpec F (isMasked config)
  let moves := suffixSchedule config
  let post := Opening.protocolSpecOf F moves
  let parts := Generic.Transcript.split pre (fun _ => post) tr
  let stmt := prefixStatement config relations (toView pre parts.1)
  let data := Opening.viewData moves (toView post parts.2)
  let inputs := Array.ofFn fun i : Fin config.oracles.size => Array.ofFn (input i)
  let proof := (⟨stmt.mask.map Prod.fst,
    ⟨data.rounds.toArray, (committedWords moves parts.2).toArray⟩⟩ : Batched.Proof F)
  (Batched.verify config twiddle stmt.relation.claim
    (evaluateMultiplier config (combinedTransparents stmt.relation)) inputs
    (stmt.mask.map Prod.snd) data.challenges.toArray proof data.queries.toArray).map (fun _ => ())

/-- Every oracle-layer verdict agrees with the array verifier on the original input words
and the messages and challenges from that transcript. -/
theorem verifyOn_eq_explicit {F : Type} [CommRing F] [DecidableEq F]
    (config : Config) (twiddle : ℕ → ℕ → F)
    (relations : List (LiteralRelation F config)) (input : InputWords F config)
    (hConfig : config.toFri.isValid = true) (tr : OracleTranscript (protocolSpec F config)) :
    (verifier config twiddle).verifyOn relations input tr =
      explicitVerifyOn config twiddle relations input tr := by
  let pre := headProtocolSpec F (isMasked config)
  let moves := suffixSchedule config
  let post := Opening.protocolSpecOf F moves
  let parts := Generic.Transcript.split pre (fun _ => post) tr
  calc
    _ = (verifier config twiddle).verifyOn relations input
        (Generic.Transcript.append pre (fun _ => post) parts.1 parts.2) :=
      congrArg ((verifier config twiddle).verifyOn relations input)
        (Generic.Transcript.append_split pre (fun _ => post) tr).symm
    _ = (suffixVerifier config twiddle).verifyOn
        (prefixStatement config relations (toView pre parts.1)) input parts.2 :=
      verifier_verifyOn_append config twiddle relations input parts.1 parts.2
    _ = _ := suffix_verifyWith_eq_verify config twiddle _ input parts.2
      (suffix_foldedWordsMatch config hConfig parts.2)

/-- The honest run has the same transcript-verdict distribution when the verdict is
recomputed with the array verifier. The equality holds before interpreting the draws. -/
theorem runOutcome_map_explicitVerdict {F : Type} [CommRing F] [DecidableEq F] [BEq F]
    [LawfulBEq F]
    (config : Config) (twiddle : ℕ → ℕ → F)
    (relations : List (LiteralRelation F config)) (input : InputWords F config)
    (witness : RoundWitness F config) (hConfig : config.toFri.isValid = true) :
    let run := (oracleProof config twiddle).runOutcome relations input witness
    (fun obs => (obs.1, obs.2.2)) <$> run = (fun obs =>
      (obs.1, (explicitVerifyOn config twiddle relations input obs.1).map (fun v => (v, ()))))
      <$> run := by
  dsimp only [OracleReduction.runOutcome]
  erw [OracleVerifier.run_eq_verifyOn]
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  apply bind_congr
  rintro ⟨tr, out, state⟩
  simp only [oracleProof_verifier, verifyOn_eq_explicit config twiddle relations input hConfig]

end Binius.Binius64.Batched
