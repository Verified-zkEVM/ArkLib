/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness
import VCVio.OracleComp.SimSemantics.OptionT.Basic

/-!
# The Binius64 opening verifier and transcript replay

The oracle verifier reads the same symbols as the pure query verifier on the input
word and the sent oracle words. On an honest FRI trace, reading the terminal oracle
in full also agrees with passing its explicit word to the array verifier.

## Main definitions

* `transcriptReader`
* `simulateOpt`
* `simulatedReader`

## Main statements

* `simulate_readFoldedSymbol`
* `simulate_readSymbol`
* `simulateOpt_hom`
* `simulateOpt_mapM`
* `simulateOpt_mk`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Binius.Binius64.Opening

open Interactive Interaction OracleComp OracleSpec

/-- Read from the input word at round zero or the corresponding sent word at a later round. -/
def transcriptReader {F : Type} (config : AdditiveFri.Config) (input : Word F config.logInputLength)
    (tr : OracleTranscript (protocolSpec F config)) (round index : ℕ) : Option F :=
  ((Array.ofFn input :: committedWords (schedule config) tr)[round]?).bind
    (fun word => word[index]?)

private def readMessage {F : Type} (moves : List Move)
    (tr : OracleTranscript (protocolSpecOf F moves)) (round index : ℕ) : Option F :=
  (messageQuery moves (toView (protocolSpecOf F moves) tr) round index).map
    fun ⟨q, decode⟩ => decode (viewMessageImpl (protocolSpecOf F moves) tr q)

private theorem readMessage_eq {F : Type} (moves : List Move)
    (tr : OracleTranscript (protocolSpecOf F moves)) (round index : ℕ) :
    readMessage moves tr round index =
      (committedWords moves tr)[round]?.bind (fun word => word[index]?) := by
  induction moves generalizing round with
  | nil => simp [readMessage, committedWords, messageQuery]
  | cons move moves ih =>
    cases move <;> rcases tr with ⟨msg, tr⟩
    · exact ih tr round
    · rename_i n
      change Word F n at msg
      change OracleTranscript (protocolSpecOf F moves) at tr
      let view : ViewTranscript (protocolSpecOf F (.word n :: moves)) :=
        ⟨(), toView (protocolSpecOf F moves) tr⟩
      cases round with
      | zero =>
        change Option.map _ (if h : index < 2 ^ n then
            some (⟨.inl ⟨index, h⟩, id⟩ : MessageQuery F (.word n :: moves) view)
          else none) =
          (Array.ofFn msg)[index]?
        by_cases h : index < 2 ^ n
        · have hArr : index < (Array.ofFn msg).size := by simpa
          rw [dite_eq_left h, getElem?_pos (Array.ofFn msg) index hArr, Array.getElem_ofFn]
          rfl
        · have hArr : ¬index < (Array.ofFn msg).size := by simpa only [Array.size_ofFn] using h
          rw [dite_eq_right h, getElem?_neg (Array.ofFn msg) index hArr]
          rfl
      | succ round =>
        change readMessage (.word n :: moves) ⟨msg, tr⟩ (round + 1) index =
          (committedWords moves tr)[round]?.bind (fun word => word[index]?)
        erw [← ih tr round, readMessage, readMessage]
        change Option.map _ ((messageQuery moves (toView _ tr) round index).map _) =
          Option.map _ (messageQuery moves (toView _ tr) round index)
        erw [Option.map_map]
        rfl
    · exact ih tr round
    · exact ih tr round

/-- Interpret a folded-word query using the corresponding oracle message in the transcript,
independently of the verifier's input oracle bundle. -/
theorem simulate_readFoldedSymbol {F : Type} (bundle : OracleBundle) (input : bundle.Data)
    (moves : List Move) (tr : OracleTranscript (protocolSpecOf F moves)) (round index : ℕ) :
    let p := protocolSpecOf F moves
    let view := toView p tr
    let impl := (pathBundle bundle p view.path).answer (input, viewMessages p tr)
    simulateQ impl (readFoldedSymbol bundle view round index).run =
      (committedWords moves tr)[round]?.bind (·[index]?) := by
  dsimp only
  erw [← readMessage_eq moves tr round index, readMessage, readFoldedSymbol]
  split
  · rename_i h
    erw [h]
    rfl
  · rename_i h
    erw [h]
    rfl

/-- Interpreting a verifier read on a full transcript gives the corresponding array entry.
Round zero reads the input word; later rounds read the transmitted oracle words. -/
theorem simulate_readSymbol {F : Type} (config : AdditiveFri.Config)
    (input : Word F config.logInputLength) (tr : OracleTranscript (protocolSpec F config))
    (round index : ℕ) :
    let view := toView (protocolSpec F config) tr
    simulateQ ((pathBundle (inputOracle F config) (protocolSpec F config) view.path).answer
      (input, viewMessages (protocolSpec F config) tr)) (readSymbol config view round index).run =
      transcriptReader config input tr round index := by
  dsimp only [transcriptReader]
  cases round with
  | zero =>
    change _ = (Array.ofFn input)[index]?
    by_cases h : index < 2 ^ config.logInputLength
    · have hArr : index < (Array.ofFn input).size := by simpa
      rw [getElem?_pos (Array.ofFn input) index hArr, Array.getElem_ofFn]
      simp only [readSymbol, dite_eq_left h, OptionT.run_lift]
      rfl
    · have hArr : ¬index < (Array.ofFn input).size := by simpa only [Array.size_ofFn] using h
      rw [getElem?_neg (Array.ofFn input) index hArr]
      simp only [readSymbol, dite_eq_right h]
      rfl
  | succ round =>
    exact simulate_readFoldedSymbol (inputOracle F config) input (schedule config) tr round index

section Simulation

variable {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec Id)

/-- Run an `OptionT` oracle computation inside a deterministic query implementation. -/
abbrev simulateOpt {α : Type} (x : OptionT (OracleComp spec) α) : OptionT Id α :=
  OptionT.mk (simulateQ impl x.run)

/-- `simulateOpt` is a monad homomorphism from `OptionT (OracleComp spec)` to `OptionT Id`. -/
theorem simulateOpt_hom :
    Cslib.IsMonadHom (OptionT (OracleComp spec)) (OptionT Id) (simulateOpt impl) :=
  Cslib.IsMonadHom.mk' (simulateQ_optionT_pure impl) (simulateQ_optionT_bind impl)

/-- Mapping `OptionT` actions across an array commutes with `simulateOpt`. -/
theorem simulateOpt_mapM {α β : Type} (f : α → OptionT (OracleComp spec) β)
    (xs : Array α) :
    simulateOpt impl (xs.mapM f) = xs.mapM (fun a => simulateOpt impl (f a)) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
    (simulateOpt_hom impl).toIsApplicativeHom.map_map, (simulateOpt_hom impl).map_listMapM]
  rfl

/-- Simulating a pure `Option` leaves it unchanged. -/
theorem simulateOpt_mk {α : Type} (result : Option α) :
    simulateOpt impl (OptionT.mk (pure result)) = OptionT.mk (pure result) :=
  simulateQ_pure impl result

variable {F : Type} [CommRing F] [DecidableEq F]
variable (read : ℕ → ℕ → OptionT (OracleComp spec) F)

/-- Simulated deterministic oracle reader induced by `impl`. -/
abbrev simulatedReader (r i : ℕ) := simulateOpt impl (read r i)

omit [DecidableEq F] [CommRing F] in
/-- `simulateOpt` commutes with `AdditiveFri.readBlockM`. -/
theorem simulateOpt_readBlockM (r start len : ℕ) :
    simulateOpt impl (AdditiveFri.readBlockM read r start len) =
      AdditiveFri.readBlockM (simulatedReader impl read) r start len :=
  simulateOpt_mapM impl (read r) (Array.range' start len)

omit [DecidableEq F] in
private theorem simulateOpt_initialClaimM (n : ℕ) (batch : Array F) (i : ℕ) :
    simulateOpt impl (AdditiveFri.initialClaimM read n batch i) =
      AdditiveFri.initialClaimM (simulatedReader impl read) n batch i := by
  unfold AdditiveFri.initialClaimM
  split
  · exact simulateOpt_mk impl none
  · simp only [(simulateOpt_hom impl).map_bind, (simulateOpt_hom impl).map_pure,
      simulateOpt_readBlockM]

private theorem simulateOpt_reduceClaimM (twiddle : ℕ → ℕ → F) (r n : ℕ)
    (challenges : Array F) (claim : ℕ × F) :
    simulateOpt impl (AdditiveFri.reduceClaimM twiddle read r n challenges claim) =
      AdditiveFri.reduceClaimM twiddle (simulatedReader impl read) r n challenges claim := by
  rcases claim with ⟨i, value⟩
  simp only [AdditiveFri.reduceClaimM, (simulateOpt_hom impl).map_bind, simulateOpt_readBlockM,
    simulateOpt_mk]
  congr 1
  funext symbols
  congr 1
  funext opened
  split
  · exact simulateOpt_mk impl none
  · exact (simulateOpt_hom impl).map_pure _

/-! ### Oracle simulation and verifier agreement -/
/-- `simulateOpt` commutes with `AdditiveFri.reduceCommittedQueriesM`. -/
theorem simulateOpt_reduceCommittedQueriesM (arities : List ℕ)
    (twiddle : ℕ → ℕ → F) (challenges : Array F) (r consumed n : ℕ)
    (claims : Array (ℕ × F)) :
    simulateOpt impl (AdditiveFri.reduceCommittedQueriesM arities twiddle read challenges r consumed
      n claims) = AdditiveFri.reduceCommittedQueriesM arities twiddle (simulatedReader impl read)
        challenges r consumed n claims := by
  induction arities generalizing r consumed n claims with
  | nil => exact (simulateOpt_hom impl).map_pure _
  | cons arity arities ih =>
    simp only [AdditiveFri.reduceCommittedQueriesM, (simulateOpt_hom impl).map_bind,
      simulateOpt_mapM,
      simulateOpt_reduceClaimM, ih]

/-- `simulateOpt` commutes with `AdditiveFri.verifyTerminalM`. -/
theorem simulateOpt_verifyTerminalM (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (terminal : OptionT (OracleComp spec) (Array F)) (challenges : Array F)
    (claims : Array (ℕ × F)) :
    simulateOpt impl (AdditiveFri.verifyTerminalM config twiddle terminal challenges claims) =
      AdditiveFri.verifyTerminalM config twiddle (simulateOpt impl terminal) challenges claims := by
  simp only [AdditiveFri.verifyTerminalM, (simulateOpt_hom impl).map_bind]
  congr 1
  funext symbols
  split <;> exact simulateOpt_mk impl _

private theorem simulateOpt_verifyQueriesM (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (terminal : OptionT (OracleComp spec) (Array F)) (challenges : Array F)
    (queries : Array ℕ) :
    simulateOpt impl (AdditiveFri.verifyQueriesM config twiddle read terminal challenges queries) =
      AdditiveFri.verifyQueriesM config twiddle (simulatedReader impl read) (simulateOpt impl
        terminal)
        challenges queries := by
  unfold AdditiveFri.verifyQueriesM
  split
  · exact simulateOpt_mk impl none
  · simp only [AdditiveFri.verifyFoldedQueriesM, (simulateOpt_hom impl).map_bind, simulateOpt_mapM,
      simulateOpt_initialClaimM, simulateOpt_reduceCommittedQueriesM, simulateOpt_verifyTerminalM]

private theorem simulateOpt_opening (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (target : F)
    (evaluateMultiplier : Array F → F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (queries : Array ℕ) :
    simulateOpt impl
        (Opening.verifyQueriesM config twiddle target evaluateMultiplier read rounds
          challenges queries) =
      Opening.verifyQueriesM config twiddle target evaluateMultiplier (simulatedReader impl read)
        rounds challenges queries := by
  unfold Opening.verifyQueriesM
  split
  · exact simulateOpt_mk impl none
  · simp only [Opening.verifyWithFri, (simulateOpt_hom impl).map_bind, simulateOpt_mk,
      simulateOpt_verifyQueriesM, simulateOpt_readBlockM]

end Simulation

/-- The verifier decision agrees with the pure query verifier reading the input word and
the prover's oracle messages from the full transcript. -/
theorem verifyWith_eq_verifyQueries {F : Type} [CommRing F] [DecidableEq F]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (stmt : Opening.Statement F config.challengeCount)
    (input : Word F config.logInputLength) (tr : OracleTranscript (protocolSpec F config)) :
    let view := toView (protocolSpec F config) tr
    let data := viewData (schedule config) view
    let read := transcriptReader config input tr
    let evaluate := fun challenges : Array F =>
      stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
    (verifier config twiddle).verifyWith stmt view
      (input, viewMessages (protocolSpec F config) tr) =
      (Opening.verifyQueries config twiddle stmt.target evaluate read data.rounds.toArray
        data.challenges.toArray data.queries.toArray).map (fun _ => ()) := by
  let view := toView (protocolSpec F config) tr
  let data := viewData (schedule config) view
  let impl := (pathBundle (inputOracle F config) (protocolSpec F config) view.path).answer
    (input, viewMessages (protocolSpec F config) tr)
  let read := transcriptReader config input tr
  let evaluate := fun challenges : Array F =>
    stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
  change (simulateOpt impl (Opening.verifyQueriesM config twiddle stmt.target evaluate
    (readSymbol config view) data.rounds.toArray data.challenges.toArray data.queries.toArray >>=
      fun _ => pure ())).run = _
  rw [(simulateOpt_hom impl).map_bind, simulateOpt_opening]
  have hRead : simulatedReader impl (readSymbol config view) =
      fun r i => OptionT.mk (read r i) := by
    funext r i
    exact OptionT.ext (simulate_readSymbol config input tr r i)
  rw [hRead]
  simp only [(simulateOpt_hom impl).map_pure, OptionT.run_bind, OptionT.run_pure]
  change Option.elimM (m := Id) (Opening.verifyQueries config twiddle stmt.target evaluate read
    data.rounds.toArray data.challenges.toArray data.queries.toArray)
    (pure none) (fun _ => pure (some ())) =
      (Opening.verifyQueries config twiddle stmt.target evaluate read data.rounds.toArray
        data.challenges.toArray data.queries.toArray).map (fun _ => ())
  cases Opening.verifyQueries config twiddle stmt.target evaluate read data.rounds.toArray
    data.challenges.toArray data.queries.toArray <;> rfl

private theorem terminal_of_honest_words {F : Type} [CommRing F]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (input : Word F config.logInputLength)
    (tr : OracleTranscript (protocolSpec F config)) (challenges : Array F)
    (hConfig : config.isValid = true) (hChallenges : challenges.size = config.challengeCount)
    (hWords : committedWords (schedule config) tr = AdditiveFri.honestTrace config twiddle
      (Array.ofFn input) challenges) :
    config.foldedWordsMatch (committedWords (schedule config) tr).toArray = true ∧
      ∃ terminal, (committedWords (schedule config) tr).getLast? = some terminal ∧
        AdditiveFri.readBlockM (m :=
          Id) (fun r i => OptionT.mk (transcriptReader config input tr r i))
          (config.foldArities.length + 1) 0 (2 ^ config.logTerminalLength) = pure terminal := by
  let words := committedWords (schedule config) tr
  have hShape : config.foldedWordsMatch words.toArray = true := by
    change config.foldedWordsMatch (committedWords (schedule config) tr).toArray = true
    rw [hWords]
    exact AdditiveFri.foldedWordsMatch_honestTrace config twiddle _ _ hConfig hChallenges
  have hSizes : words.map Array.size = config.foldedLogLengths.map (2 ^ ·) := by
    have h := beq_iff_eq.mp hShape
    simpa only [List.map_toArray, List.toList_toArray] using congrArg Array.toList h
  have hLen : words.length = config.foldArities.length + 1 := by
    simpa using congrArg List.length hSizes
  have hBound : config.foldArities.length < words.length := by omega
  let terminal := words[config.foldArities.length]'hBound
  have hLastIdx : words[config.foldArities.length]? = some terminal :=
    getElem?_pos words config.foldArities.length hBound
  have hLast : words.getLast? = some terminal := by
    rw [List.getLast?_eq_getElem?, hLen]
    simpa using hLastIdx
  have hTerminalSize : terminal.size = 2 ^ config.logTerminalLength := by
    simpa [List.getLast?_map, hLast] using congrArg List.getLast? hSizes
  refine ⟨hShape, terminal, hLast, ?_⟩
  rw [AdditiveFri.read_blockM_eq_extract _ _ _ _ terminal (by simp [hTerminalSize])]
  · rw [Nat.zero_add, ← hTerminalSize, Array.extract_size]
  · intro i
    change OptionT.mk (m := Id) (words[config.foldArities.length]?.bind fun word => word[i]?) = _
    rw [hLastIdx]
    rfl

/-- If the oracle messages are the scheduled honest FRI folds, the oracle-verifier decision agrees
with the array verifier on those explicit words. -/
theorem verifyWith_eq_verify_of_honest_words {F : Type} [CommRing F] [DecidableEq F]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (stmt : Opening.Statement F config.challengeCount) (input : Word F config.logInputLength)
    (tr : OracleTranscript (protocolSpec F config)) (hConfig : config.isValid = true)
    (hChallenges :
      (viewData (schedule config) (toView (protocolSpec F config) tr)).challenges.length =
        config.challengeCount)
    (hWords : committedWords (schedule config) tr = AdditiveFri.honestTrace config twiddle
      (Array.ofFn input)
      (viewData (schedule config) (toView (protocolSpec F config) tr)).challenges.toArray) :
    let view := toView (protocolSpec F config) tr
    let data := viewData (schedule config) view
    let evaluate := fun challenges : Array F =>
      stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
    (verifier config twiddle).verifyWith stmt view
      (input, viewMessages (protocolSpec F config) tr) =
      (Opening.verify config twiddle stmt.target evaluate (Array.ofFn input) data.challenges.toArray
        ⟨data.rounds.toArray, (committedWords (schedule config) tr).toArray⟩
        data.queries.toArray).map (fun _ => ()) := by
  refine (verifyWith_eq_verifyQueries config twiddle stmt input tr).trans ?_
  let data := viewData (schedule config) (toView (protocolSpec F config) tr)
  let evaluate := fun challenges : Array F =>
    stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
  let words := committedWords (schedule config) tr
  let read := transcriptReader config input tr
  let readArray (round i : ℕ) : Option F := do
    if round = 0 then (Array.ofFn input)[i]? else
      let word ← words.toArray[round - 1]?
      word[i]?
  change (Opening.verifyQueries config twiddle stmt.target evaluate read data.rounds.toArray
    data.challenges.toArray data.queries.toArray).map (fun _ => ()) =
    (Opening.verify config twiddle stmt.target evaluate (Array.ofFn input) data.challenges.toArray
      ⟨data.rounds.toArray, words.toArray⟩ data.queries.toArray).map (fun _ => ())
  apply congrArg (Option.map (fun _ => ()))
  obtain ⟨hShape, terminal, hLast, hReadTerminal⟩ :=
    terminal_of_honest_words config twiddle input tr data.challenges.toArray hConfig
      (by simpa using hChallenges) hWords
  change config.foldedWordsMatch words.toArray = true at hShape
  have hRead : read = readArray := by
    funext round i
    cases round
    · rfl
    · simp only [read, readArray, words, transcriptReader, List.getElem?_cons_succ,
        List.getElem?_toArray,
        Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      rfl
  have hLast' : words.toArray.back? = some terminal := by
    simpa only [List.back?_toArray] using hLast
  unfold Opening.verifyQueries Opening.verifyQueriesM Opening.verify AdditiveFri.verify
  simp only [hConfig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.size_ofFn,
    bne_self_eq_false, hShape, Bool.or_self, hLast']
  have hComp :
      AdditiveFri.verifyQueriesM (m := Id) config twiddle read
        (AdditiveFri.readBlockM read (config.foldArities.length +
          1) 0 (2 ^ config.logTerminalLength))
        data.challenges.toArray data.queries.toArray =
      AdditiveFri.verifyQueriesM (m := Id) config twiddle readArray (pure terminal)
        data.challenges.toArray data.queries.toArray := by
    rw [show AdditiveFri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength) = pure terminal from hReadTerminal, hRead]
  rw [hComp]
  rfl

end Binius.Binius64.LiftedMultiOpening.Suffix
