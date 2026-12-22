/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Oracle.Accepts
public import ArkLib.Interactive.Composition.Reduction
public import ArkLib.ProofSystem.Binius.Binius64.Batched.RelationBatching
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding

/-!
# The Binius64 batched opening as an oracle proof

The verifier draws the relation-batching challenge before the optional mask claim and mask
challenge. The prover then sends the product-sumcheck polynomials and the scheduled folding
oracles. It has already sent the terminal word when the verifier draws the query tuple.
The verifier reads the input words from their original oracles and the terminal word in full.

## Main definitions

* `isMasked`
* `suffixSchedule`
* `headProtocolSpec`
* `protocolSpec`
* `InputWords`

## Main statements

* `isMasked_eq_any`
* `headVerifier_verifyWith`
* `headVerifier_output_input`
* `uniformDraw_eq_challengeQueryImpl`
* `unmasked_suffixSchedule`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched
open Binius.Binius64.Opening (Move)
open Interactive Interaction OracleComp OracleSpec
open Interaction.TwoParty.Lens
open PFunctor FreeM

/-- The supported masked profile has one early lane challenge. -/
def isMasked (config : Config) : Bool := config.maxEarly == 1

/-- Under the supported profile, the prefix takes the mask branch exactly when at least
one input has a mask lane. -/
theorem isMasked_eq_any (config : Config) (hProfile : hasOpeningProfile config = true) :
    isMasked config = config.oracles.any (fun layout => layout.logEarlyBatchSize == 1) := by
  have hEarly (i : Fin config.oracles.size) : config.oracles[i].logEarlyBatchSize ≤ 1 := by
    simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile
    have h := Array.all_eq_true_iff_forall_mem.mp hProfile.1.2 _ (Array.getElem_mem i.isLt)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact h.elim (fun h => h.1 ▸ by decide) (fun h => h.1 ▸ le_rfl)
  unfold isMasked
  cases hAny : config.oracles.any (fun layout => layout.logEarlyBatchSize == 1) with
  | false =>
    have hZero : config.maxEarly = 0 := by
      unfold AdditiveFri.Batch.Config.maxEarly
      apply Array.foldl_induction (motive := fun _ acc => acc = 0)
      · rfl
      · intro i acc hAcc
        have hi := hEarly i
        have hn : config.oracles[i].logEarlyBatchSize ≠ 1 := fun h =>
          Array.any_eq_false.mp hAny i.val i.isLt (beq_iff_eq.mpr h)
        have hz : config.oracles[i].logEarlyBatchSize = 0 := by omega
        simp only [hAcc, hz, max_self]
    simp [hZero]
  | true =>
    have hMax : config.maxEarly ≤ 1 := by
      unfold AdditiveFri.Batch.Config.maxEarly
      apply Array.foldl_induction (motive := fun _ acc => acc ≤ 1)
      · decide
      · intro i acc hAcc
        exact max_le hAcc (hEarly i)
    obtain ⟨i, hi, hOne⟩ := Array.any_eq_true.mp hAny
    have hLower := config.logEarlyBatchSize_le_maxEarly ⟨i, hi⟩
    simp [hMax.antisymm (beq_iff_eq.mp hOne ▸ hLower)]

/-- The part of the shared schedule after batching and the optional mask fold. -/
def suffixSchedule (config : Config) : List Move :=
  if isMasked config then (Opening.schedule config.toFri).drop 2
  else Opening.schedule config.toFri

/-- Draw the relation-batching scalar, then send the mask claim and draw its challenge if masked. -/
def headProtocolSpec (F : Type) : Bool → OracleProtocolSpec
  | false => .challenge F .done
  | true => .challenge F (.message F fun _ => .challenge F .done)

/-- The batched prefix followed by the shared product-sumcheck and FRI schedule. -/
def protocolSpec (F : Type) (config : Config) : OracleProtocolSpec :=
  (headProtocolSpec F (isMasked config)).append fun _ =>
    Opening.protocolSpecOf F (suffixSchedule config)

/-- The input words at the original lengths specified by their respective layouts. -/
abbrev InputWords (F : Type) (config : Config) :=
  (i : Fin config.oracles.size) → Fin (config.inputLength config.oracles[i]) → F

/-- Query a word by its oracle index and a symbol position in that word. -/
def inputOracle (F : Type) (config : Config) : OracleBundle where
  Query := (i : Fin config.oracles.size) × Fin (config.inputLength config.oracles[i])
  Data := InputWords F config
  spec := fun _ => F
  answer word := ⟨fun q => word q.1 q.2⟩

/-- Read the relation-batching scalar and the optional mask claim and challenge. -/
def prefixData {F : Type} : (masked : Bool) →
    ViewTranscript (headProtocolSpec F masked) → F × Option (F × F)
  | false, ⟨μ, _⟩ => (μ, none)
  | true, ⟨μ, maskClaim, γ, _⟩ => (μ, some (maskClaim, γ))

/-- The public data that the prefix passes to the sumcheck/FRI opening. -/
structure SuffixStatement (F : Type) (config : Config) where
  /-- The combined product-sum claim and its multiplier on each input oracle. -/
  relation : LiteralRelation F config
  /-- The optional mask claim and the challenge drawn after that claim. -/
  mask : Option (F × F)

/-- Form the public suffix statement from the fixed relations and the prefix transcript. -/
def prefixStatement {F : Type} [CommRing F] (config : Config)
    (relations : List (LiteralRelation F config))
    (view : ViewTranscript (headProtocolSpec F (isMasked config))) : SuffixStatement F config :=
  let data := prefixData (isMasked config) view
  ⟨combineRelations relations data.1, data.2⟩

/-- Compute the batched statement and forward the original input oracles without queries. -/
def headVerifier {F : Type} [CommRing F] (config : Config) :
    OracleVerifier (headProtocolSpec F (isMasked config)) (List (LiteralRelation F config))
      (SuffixStatement F config) (inputOracle F config) (inputOracle F config) where
  verify relations view := pure (prefixStatement config relations view)
  outputMap _ _ := OracleMap.fst _ _

/-- The head always accepts with the combined statement. Its decision uses no oracle data. -/
theorem headVerifier_verifyWith {F : Type} [CommRing F] (config : Config)
    (relations : List (LiteralRelation F config)) (input : InputWords F config)
    (view : ViewTranscript (headProtocolSpec F (isMasked config)))
    (msg : (oracleMessageBundle _ view.path).Data) :
    (headVerifier config).verifyWith relations view (input, msg) =
      some (prefixStatement config relations view) := by
  simp [OracleVerifier.verifyWith, headVerifier]
  rfl

/-- The output oracle data is the original family of input words. -/
theorem headVerifier_output_input {F : Type} [CommRing F] (config : Config)
    (relations : List (LiteralRelation F config)) (input : InputWords F config)
    (view : ViewTranscript (headProtocolSpec F (isMasked config)))
    (msg : (oracleMessageBundle _ view.path).Data) :
    ((headVerifier config).outputMap relations view).f (input, msg) = input := rfl

/-- The prefix can compute its accepted statement without running the suffix verifier. -/
def headAccepts {F : Type} [CommRing F] (config : Config) :
    (headVerifier (F := F) config).Accepts where
  out relations view _ := prefixStatement config relations view
  outQ relations view := pure (prefixStatement config relations view)
  simulateQ_outQ := by intros; rfl
  accepted := by
    rintro relations view ⟨input, msg⟩ out h
    exact Option.some.inj (h.symm.trans (headVerifier_verifyWith config relations input view msg))

/-- Draw each scalar in the prefix independently and uniformly. -/
def headUniformDraw (F : Type) [SampleableType F] (masked : Bool) :
    QueryImpl (challengeSpec oracleRoles (headProtocolSpec F masked)) ProbComp :=
  ⟨match masked with
    | false => fun
      | ⟨.inl _, _⟩ => $ᵗ F
      | ⟨.inr ⟨_, impossible⟩, _⟩ => impossible.elim
    | true => fun
      | ⟨.inl _, _⟩ => $ᵗ F
      | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
      | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => $ᵗ F
      | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, impossible⟩⟩⟩, _⟩ => impossible.elim⟩

/-- Draw challenges from the prefix and shared-schedule distributions. -/
def uniformDraw (F : Type) [SampleableType F] (config : Config) :
    QueryImpl (challengeSpec oracleRoles (protocolSpec F config)) ProbComp :=
  ⟨combineDraw oracleRoles (headProtocolSpec F (isMasked config))
    (fun _ => Opening.protocolSpecOf F (suffixSchedule config))
    (headUniformDraw F (isMasked config))
    (fun _ => @challengeQueryImpl _ oracleRoles _
      (Opening.sampleableChallenge (suffixSchedule config)))⟩

/-- Uniform challenge sampler synthesis for `headProtocolSpec`. -/
instance instHasUniformChallengesHeadProtocolSpec (F : Type) [SampleableType F] :
    (masked : Bool) → Choreo.HasUniformChallenges (headProtocolSpec F masked)
  | false => Choreo.HasUniformChallenges.challenge _ _
  | true => Choreo.HasUniformChallenges.challenge _ _

/-- Uniform challenge sampler synthesis for `Batched.protocolSpec`. -/
instance instHasUniformChallengesProtocolSpec (F : Type) [SampleableType F] (config : Config) :
    Choreo.HasUniformChallenges (protocolSpec F config) := by
  unfold protocolSpec
  infer_instance

/-- `Batched.uniformDraw` agrees with `challengeQueryImpl` for the synthesized instances. -/
theorem uniformDraw_eq_challengeQueryImpl (F : Type) [SampleableType F] (config : Config) :
    uniformDraw F config = challengeQueryImpl oracleRoles (protocolSpec F config) := by
  have hHead : ∀ (masked : Bool),
      headUniformDraw F masked =
        challengeQueryImpl oracleRoles (headProtocolSpec F masked) := by
    intro masked
    ext node
    rcases node with ⟨val, h⟩
    cases masked with
    | false =>
      rcases val with _ | ⟨_, imp⟩
      · rfl
      · exact imp.elim
    | true =>
      rcases val with _ | ⟨_, val'⟩
      · rfl
      · rcases val' with _ | ⟨_, val''⟩
        · exact nomatch h
        · rcases val'' with _ | ⟨_, imp⟩
          · rfl
          · exact imp.elim
  have hSuf : @challengeQueryImpl _ oracleRoles
      (Opening.protocolSpecOf F (suffixSchedule config))
      (Opening.sampleableChallenge (suffixSchedule config)) =
      challengeQueryImpl oracleRoles (Opening.protocolSpecOf F (suffixSchedule config)) := by
    ext node
    exact congrArg (fun inst => @uniformSample _ inst)
      (Opening.sampleableChallenge_eq_uniform (suffixSchedule config) node)
  have hAppend := Choreo.uniformDraw_append (headProtocolSpec F (isMasked config))
    (fun _ => Opening.protocolSpecOf F (suffixSchedule config))
  unfold uniformDraw
  rw [Choreo.challengeQueryImpl_eq_uniformDraw (protocolSpec F config)]
  change QueryImpl.mk _ = QueryImpl.mk (Choreo.uniformDraw
    ((headProtocolSpec F (isMasked config)).append fun _ =>
      Opening.protocolSpecOf F (suffixSchedule config)))
  rw [hAppend]
  congr 1
  exact congrArg₂ (combineDraw oracleRoles (headProtocolSpec F (isMasked config))
    (fun _ => Opening.protocolSpecOf F (suffixSchedule config)))
    (congrArg QueryImpl.toFun (hHead (isMasked config)))
    (funext fun _ => congrArg QueryImpl.toFun hSuf)

private theorem masked_suffixSchedule (config : Config) (h : isMasked config = true) :
    suffixSchedule config = (Opening.schedule config.toFri).drop 2 := by
  simp [suffixSchedule, h]

/-- An unmasked opening uses the entire shared schedule after relation batching. -/
theorem unmasked_suffixSchedule (config : Config) (h : isMasked config = false) :
    suffixSchedule config = Opening.schedule config.toFri := by
  simp [suffixSchedule, h]

private theorem le_of_mem_scanl_add (start : ℕ) (ns : List ℕ) (n : ℕ)
    (hn : n ∈ ns.scanl (· + ·) start) : start ≤ n := by
  induction ns generalizing start with
  | nil =>
    have h : n = start := by simpa using hn
    omega
  | cons head tail ih =>
    simp only [List.scanl_cons, List.mem_cons] at hn
    exact hn.elim (fun h => h ▸ le_rfl) (fun h => (Nat.le_add_right _ _).trans (ih _ h))

private theorem no_zero_commit (config : AdditiveFri.Config) (h : 0 < config.logBatchSize) :
    Opening.wordMovesAt config 0 = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro n hn
  have hN : config.logBatchSize ≤ n := le_of_mem_scanl_add _ _ _ hn
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

/-- For a masked opening, the prefix takes the initial field challenge's place. The
shared suffix excludes that challenge and its sumcheck polynomial. -/
theorem masked_schedule (config : Config) (h : isMasked config = true) :
    Opening.schedule config.toFri =
      .polynomial :: .fieldChallenge :: suffixSchedule config := by
  have hEarly : config.maxEarly = 1 := by simpa [isMasked] using h
  have hBatch : 0 < config.toFri.logBatchSize := by
    simp only [AdditiveFri.Batch.Config.toFri, AdditiveFri.Batch.Config.firstChallengeCount, hEarly]
    omega
  have hCount : 0 < config.toFri.challengeCount := by
    unfold AdditiveFri.Config.challengeCount
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hCount)
  rw [masked_suffixSchedule config h]
  unfold Opening.schedule Opening.preQuerySchedule
  rw [hn, List.range_succ_eq_map]
  simp [no_zero_commit _ hBatch]

/-- Query a symbol of the original input word for the given oracle index. -/
def readInput {F : Type} {p : OracleProtocolSpec} (config : Config)
    (view : ViewTranscript p)
    (oracle index : ℕ) :
    OptionT (OracleComp (pathBundle (inputOracle F config) p view.path).spec) F := do
  let bundle := pathBundle (inputOracle F config) p view.path
  if hi : oracle < config.oracles.size then
    if hj : index < config.inputLength config.oracles[oracle] then
      OptionT.lift (bundle.spec.query (.inl ⟨⟨oracle, hi⟩, ⟨index, hj⟩⟩))
    else failure
  else failure

/-- Run the executable batched opening verifier on the shared schedule. -/
def suffixVerifier {F : Type} [CommRing F] [DecidableEq F] (config : Config)
    (twiddle : ℕ → ℕ → F) :
    OracleVerifier (Opening.protocolSpecOf F (suffixSchedule config)) (SuffixStatement F config)
      Unit
      (inputOracle F config) OracleBundle.empty where
  verify stmt view := do
    let data := Opening.viewData (suffixSchedule config) view
    let read := Opening.readFoldedSymbol (inputOracle F config) view
    let terminal := AdditiveFri.readBlockM read config.foldArities.length 0
      (2 ^ config.toFri.logTerminalLength)
    let _ ← verifyQueriesM config twiddle stmt.relation.claim
      (evaluateMultiplier config (combinedTransparents stmt.relation)) (readInput config view) read
      terminal (stmt.mask.map Prod.snd) (stmt.mask.map Prod.fst) data.rounds.toArray
      data.challenges.toArray data.queries.toArray
    return ()
  outputMap _ _ := OracleMap.toEmpty _

/-- Compose the batch prefix and the sumcheck/FRI verifier. -/
def verifier {F : Type} [CommRing F] [DecidableEq F] (config : Config)
    (twiddle : ℕ → ℕ → F) :
    OracleVerifier (protocolSpec F config) (List (LiteralRelation F config)) Unit
      (inputOracle F config) OracleBundle.empty :=
  (headVerifier config).append (fun _ => suffixVerifier config twiddle)
    {outputMap := fun _ _ => OracleMap.toEmpty _, agrees := fun _ _ _ _ _ => rfl}

/-- On an appended transcript, the verifier runs the suffix on the combined statement
and the original input oracles. -/
theorem verifier_verifyOn_append {F : Type} [CommRing F] [DecidableEq F] (config : Config)
    (twiddle : ℕ → ℕ → F) (relations : List (LiteralRelation F config))
    (input : InputWords F config)
    (tr₁ : OracleTranscript (headProtocolSpec F (isMasked config)))
    (tr₂ : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config))) :
    (verifier config twiddle).verifyOn relations input
      (Generic.Transcript.append _ (fun _ => Opening.protocolSpecOf F (suffixSchedule config))
        tr₁ tr₂) =
      (suffixVerifier config twiddle).verifyOn
        (prefixStatement config relations (toView _ tr₁)) input tr₂ := by
  unfold verifier protocolSpec
  erw [OracleVerifier.append_verifyOn_append]
  unfold OracleVerifier.appendVerifyOn OracleVerifier.verifyOn OracleVerifier.outputOn
  rw [headVerifier_verifyWith]
  rfl

/-- Honest prover strategy for the relation-batching and mask prefix. -/
def headStrategy {m : Type → Type} [Pure m] {F : Type}
    [CommRing F] (config : Config) :
    (masked : Bool) → List (LiteralRelation F config) → InputWords F config →
    RoundWitness F config → Focal oracleRoles m (headProtocolSpec F masked)
      (fun _ => (SuffixStatement F config × InputWords F config) × RoundWitness F config)
  | false, relations, input, witness =>
    pure fun μ => pure ((⟨combineRelations relations μ, none⟩, input), witness)
  | true, relations, input, witness => pure fun μ =>
    let relation := combineRelations relations μ
    let maskClaim := honestMaskClaim (prepareRoundOracles witness relation)
    pure ⟨maskClaim, pure fun γ =>
      pure ((⟨relation, some (maskClaim, γ)⟩, input), witness)⟩

/-- The prefix sends the honest mask claim, when needed, and passes the same witness and input
oracles to the suffix with the combined public statement. -/
def head {F : Type} [CommRing F] (config : Config) :
    OracleReduction (headProtocolSpec F (isMasked config)) (List (LiteralRelation F config))
      (inputOracle F config) (RoundWitness F config)
      (SuffixStatement F config) (inputOracle F config) (RoundWitness F config) where
  prover := headStrategy config (isMasked config)
  verifier := headVerifier config

/-- Materialize the typed input oracle family into concrete field arrays. -/
def prepareInputs {F : Type} {config : Config}
    (input : InputWords F config) : Array (Array F) :=
  Array.ofFn fun i => Array.ofFn (input i)

/-- Compute the prover's next word for the batched suffix schedule. -/
def nextWord {F : Type} [CommRing F] (config : Config)
    (twiddle : ℕ → ℕ → F) (input : Array (Array F)) (γ : Option F)
    (state : Opening.ProverState F) :
    Array F :=
  match state.previous with
  | none => (AdditiveFri.Batch.firstWord config input
      ((γ.toArray ++ state.challenges).extract 0 config.firstChallengeCount)).getD #[]
  | some (word, consumed, logLength) =>
    AdditiveFri.foldWord twiddle logLength word (state.challenges.extract consumed
      state.challenges.size)

/-- Honest suffix prover strategy for the batched opening schedule. -/
def honestStrategy {F : Type} [CommRing F] [BEq F] [LawfulBEq F]
    (config : Config) (twiddle : ℕ → ℕ → F) (input : Array (Array F)) (γ : Option F)
    (multiplier witness : (Fin (sumcheckChallengeCount config) → Fin 2) → F) :=
  Opening.honestStrategyWith (Opening.sumcheckRoundMessage multiplier witness)
    (nextWord config twiddle input γ)

/-- The honest suffix computes each message from the witness and the previous challenges. -/
def suffixProof {F : Type} [CommRing F] [DecidableEq F] [BEq F] [LawfulBEq F]
    (config : Config) (twiddle : ℕ → ℕ → F) :
    OracleProof (Opening.protocolSpecOf F (suffixSchedule config)) (SuffixStatement F config)
      (inputOracle F config) (RoundWitness F config) where
  prover stmt input witness :=
    let prepared := prepareRoundOracles witness stmt.relation
    let γ := stmt.mask.map Prod.snd
    honestStrategy config twiddle (prepareInputs input) γ
      (multiplierTable config (combinedTransparents stmt.relation))
      (witnessTable config prepared γ) (suffixSchedule config) ⟨#[], none⟩
  verifier := suffixVerifier config twiddle

/-- The Binius64 batched opening, with mask challenges and all folding words on its
interactive schedule. -/
def oracleProof {F : Type} [CommRing F] [DecidableEq F] [BEq F] [LawfulBEq F]
    (config : Config) (twiddle : ℕ → ℕ → F) :
    OracleProof (protocolSpec F config) (List (LiteralRelation F config))
      (inputOracle F config) (RoundWitness F config) :=
  OracleProof.append (head config) (fun _ => suffixProof config twiddle)
    {outputMap := fun _ _ => OracleMap.toEmpty _, agrees := fun _ _ _ _ _ => rfl}

/-- The prover is attached to the same verifier used for the prefix and suffix composition. -/
theorem oracleProof_verifier {F : Type} [CommRing F] [DecidableEq F] [BEq F] [LawfulBEq F]
    (config : Config) (twiddle : ℕ → ℕ → F) :
    (oracleProof config twiddle).verifier = verifier config twiddle := by
  unfold oracleProof head suffixProof verifier
  rfl

end Binius.Binius64.Batched

end

/-! ### Exact input relation for the Binius64 batched opening

The input words encode the message and mask tables, independently of the public multipliers.
Reweighting the multipliers at the batching challenge therefore leaves the input encoding
unchanged.
-/

section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched

/-- Encoding `prepareRoundOracles` is independent of the public multiplier relation. -/
theorem encode_prepareRoundOracles_eq {config : Config}
    (witness : RoundWitness Ghash config)
    (left right : LiteralRelation Ghash config)
    (hMask : ∀ i : Fin config.oracles.size, config.oracles[i].logEarlyBatchSize =
      if (witness.mask i).isSome then 1 else 0) :
    encode config (prepareRoundOracles witness left) =
      encode config (prepareRoundOracles witness right) := by
  by_cases hProfile : hasOpeningProfile config = true
  · rw [encode_eq_mapM _ _ hProfile (prepareRoundOracles_inputsMatch witness left hMask),
      encode_eq_mapM _ _ hProfile (prepareRoundOracles_inputsMatch witness right hMask)]
    let buffers := fun (r : LiteralRelation Ghash config) =>
      (config.oracles.zip (prepareRoundOracles witness r)).map fun slot =>
        (slot.1, slot.2.encodeBuffer)
    let encodeBuffer := fun (slot : AdditiveFri.Batch.OracleLayout × Array Ghash) =>
      Encoding.encodeInterleaved (config.logDimension - slot.1.logLift)
        config.logInvRate slot.1.logBatchSize slot.2
    have congrBuffers (r : LiteralRelation Ghash config) :
        (config.oracles.zip (prepareRoundOracles witness r)).mapM (encodeSlot config) =
        (buffers r).mapM encodeBuffer := by
      simp only [buffers, Array.mapM_map]
      rfl
    rw [congrBuffers left, congrBuffers right]
    congr 1
    apply Array.ext
    · simp only [buffers, Array.size_map, Array.size_zip, prepareRoundOracles, Array.size_ofFn]
    · intro i hiLeft hiRight
      simp only [buffers, Array.getElem_map, Array.getElem_zip, prepareRoundOracles,
        Array.getElem_ofFn, RoundOracle.encodeBuffer]
  · have hFalse : hasOpeningProfile config = false := Bool.eq_false_iff.mpr hProfile
    simp only [encode, hFalse, Bool.not_false, Bool.true_or, ite_true]
    rfl

/-- Changing the public multiplier relation preserves a successful batched encoding. -/
theorem encode_prepareRoundOracles_of_eq {config : Config}
    (witness : RoundWitness Ghash config)
    (left right : LiteralRelation Ghash config) {words : Array (Array Ghash)}
    (hEncode : encode config (prepareRoundOracles witness left) = some words) :
    encode config (prepareRoundOracles witness right) = some words := by
  have hInputs := (encode_conditions config _ hEncode).2
  have hMask (i : Fin config.oracles.size) : config.oracles[i].logEarlyBatchSize =
      if (witness.mask i).isSome then 1 else 0 := by
    have hi : i.val < (prepareRoundOracles witness left).size := by
      simpa only [prepareRoundOracles, Array.size_ofFn] using i.isLt
    let oracle := (prepareRoundOracles witness left)[i.val]
    have h := inputsMatch_mask_arity config (prepareRoundOracles witness left) hInputs i
      oracle (getElem?_pos (prepareRoundOracles witness left) i.val hi)
    simpa [oracle, prepareRoundOracles] using h
  rw [← encode_prepareRoundOracles_eq witness left right hMask]
  exact hEncode

/-- The public relations and the original heterogeneous input words. -/
abbrev Claim (config : Config) :=
  List (LiteralRelation Ghash config) × InputWords Ghash config

/-- Every public claim holds on the witness's message tables, and the input words are the
exact encodings of the witness's message and mask tables. -/
def exactEncodingRelation (config : Config) : Set (Claim config × RoundWitness Ghash config) :=
  {p | let ⟨⟨relations, input⟩, witness⟩ := p
       (∀ relation ∈ relations, relation.holds witness) ∧
         encode config (prepareRoundOracles witness ⟨0, fun _ _ => 0⟩) =
           some (Array.ofFn fun i => Array.ofFn (input i))}

/-- A successful encoding in the exact input relation also succeeds with the multiplier
of any public relation, in particular the relation chosen by the batching challenge. -/
theorem encode_of_exactEncodingRelation {config : Config} {claim : Claim config}
    {witness : RoundWitness Ghash config} (h : (claim, witness) ∈ exactEncodingRelation config)
    (relation : LiteralRelation Ghash config) :
    encode config (prepareRoundOracles witness relation) =
      some (Array.ofFn fun i => Array.ofFn (claim.2 i)) :=
  encode_prepareRoundOracles_of_eq witness _ relation h.2

end Binius.Binius64.Batched

end
