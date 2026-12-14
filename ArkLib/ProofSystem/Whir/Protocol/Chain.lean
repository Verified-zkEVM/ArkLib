/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Overflow

/-!
# The generic multi-level WHIR protocol

This module chains levels (`ArkLib.ProofSystem.Whir.Protocol.Level`) into the generic WHIR
protocol. A protocol is a telescope of `M` levels, each with its own domain, codes and folding
round, followed by the closing stage. The telescope `Levels` allows `M = 0`.

The closing stage folds the last word, sends the folded message in the clear, reads the last word
at sampled positions, checks the read claims on the message directly or batched, and ends with the
terminal stage in the direct or the deferred mode.

All scripts are in the `protocol` notation. The script of `M` levels is defined by recursion on
the telescope, and `whir` runs the levels and then the closing stage.

## Main definitions

* `Whir.FinDomain`: a finite domain with decidable equality, bundled, so that the instances of
  each domain of a telescope are canonical.
* `Whir.TailBridge`, `Whir.TailMode`, `Whir.closeEnd`: the optional Sum-check and terminal check.
* `Whir.CheckMode`, `Whir.CloseSpec`, `Whir.closeCheck`, `Whir.closeSpec`, `Whir.closeStage`: the
  closing stage.
* `Whir.Levels`, `Whir.whirLevelsSpec`, `Whir.whirLevels`: the telescope of levels and its script.
* `Whir.WhirSpec`, `Whir.whirSpec`, `Whir.whir`: the full protocol.
* `Whir.CloseComplete`, `Whir.Levels.Complete`, `Whir.WhirComplete`: the hypotheses of perfect
  completeness.

## Main statements

* `Whir.closeStage_perfectlyComplete`, `Whir.whirLevels_perfectlyComplete`,
  `Whir.whir_perfectlyComplete`: perfect completeness of the closing stage, of the levels and of
  the full protocol.

## Implementation notes

The generic script follows [ACFY24], Construction 5.1. Ordinary levels can sample out of
domain, request replies and choose fixed or count-indexed batching. A split level sends the
supported high coefficients, samples the low message and checks corrected columns. The
closing stage supports direct and batched checks and an optional Sum-check tail.

## References

* [ACFY24] Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, and Eylon Yogev. *WHIR: Reed–Solomon
  Proximity Testing with Super-Fast Verification*.
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation

/-! ## Domains -/

/-- **A finite domain with decidable equality.** The telescope of levels is indexed by bundled
domains, so the `Fintype` and `DecidableEq` instances of a domain are the same at the level that
commits a word on it and at the level that reads the word. -/
structure FinDomain : Type 1 where
  /-- The positions of the domain. -/
  carrier : Type
  /-- The positions form a finite type. -/
  [fintype : Fintype carrier]
  /-- Equality of positions is decidable. -/
  [decEq : DecidableEq carrier]

attribute [instance] FinDomain.fintype FinDomain.decEq

/-! ## The closing stage -/

/-- How the closing stage checks the read claims on the message. -/
inductive CheckMode : Type
  /-- Every claim on its own (`finalCheck`). -/
  | direct
  /-- One combined claim with a seed of a schedule (`finalCheckBatchedOfList`). The verifier
  checks that the claims are at most the arity of the schedule. -/
  | batched
  deriving DecidableEq

section Close

variable {F : Type} [Field F] [DecidableEq F] {c : ℕ}

/-- **The protocol spec of the closing check** in the mode `mode`, with seeds of type `C`. -/
def closeCheckSpec (C : Type) : CheckMode → OracleProtocolSpec
  | .direct => finalCheckSpec
  | .batched => batchSeedSpec C

/-- The closing check has uniform challenges in every mode, if its seeds are sampleable. -/
instance closeCheckSpec.hasUniformChallenges (C : Type) [SampleableType C] :
    (mode : CheckMode) → HasUniformChallenges (closeCheckSpec C mode)
  | .direct => HasUniformChallenges.done
  | .batched => inferInstanceAs (HasUniformChallenges (batchSeedSpec C))

/-- **The closing check.** In the mode `direct`, the verifier checks every read claim on the
message. In the mode `batched`, it checks that the claims are at most the arity `t` of the
schedule `B`, and checks the combined claim of a seed. The output is the message. -/
def closeCheck {O : OracleBundle} {C : Type} {t : ℕ} (B : BatchSchedule F C t) :
    (mode : CheckMode) →
      Choreo.OracleScript (List (LinearClaim F c) × (Fin (2 ^ c) → F)) O (Fin (2 ^ c) → F) O
        (closeCheckSpec C mode) (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .direct =>
    protocol
      input _x
      run finalCheck
  | .batched =>
    protocol
      input (cls, msg)
      verifier checks "final arity" : cls.length ≤ t
      run fun _ => finalCheckBatchedOfList B (⟨cls.take t, List.length_take_le _ _⟩, msg)

open Sumcheck

/-- A bridge between the folded claim on a public message and a Sum-check instance. -/
structure TailBridge (F : Type) [Field F] [DecidableEq F] (n : ℕ) : Type 1 where
  /-- A uniform sampler for field challenges. -/
  sample : SampleableType F
  /-- Number of variables in the sum. -/
  rounds : ℕ
  /-- Individual degree bound. -/
  degree : ℕ
  /-- Number of points on each axis. -/
  width : ℕ
  /-- The summand of the sum. -/
  S : Summand F degree
  /-- The evaluation grid. -/
  grid : Fin width → F
  /-- Representation of each univariate round message. -/
  codec : Codec F degree
  /-- The codec recovers honest messages on this grid. -/
  lawful : codec.Lawful (Rule.grid grid)
  /-- The claim and the public message determine the whole summand, including its oracle data. -/
  start : LinearClaim F n → (Fin (2 ^ n) → F) → (F × S.Stmt rounds) × (S.Oracle rounds).Data
  /-- The initial sum equals its target exactly when the folded claim holds. -/
  start_iff : ∀ cl msg, start cl msg ∈ S.language grid rounds ↔ cl.Holds msg
  /-- The terminal linear claim on the sent message. -/
  finish : (Fin (2 ^ n) → F) → (F × S.Stmt 0) × (S.Oracle 0).Data → LinearClaim F n
  /-- The terminal linear claim holds exactly when the last Sum-check claim holds. -/
  finish_iff : ∀ msg x, (finish msg x).Holds msg ↔ x ∈ S.language grid 0

/-- The sent message is public, so the summand data can travel in the public statement.
The original WHIR word stays in the oracle bundle throughout. -/
def TailBridge.publicSummand (T : TailBridge F c) (O : OracleBundle) : Summand F T.degree where
  Stmt i := T.S.Stmt i × (T.S.Oracle i).Data
  Oracle _ := O
  poly x _ := T.S.poly x.1 x.2
  fixStmt r x := (T.S.fixStmt r x.1, (T.S.fixOracle r).f x.2)
  fixOracle _ := OracleMap.id _
  poly_fix r x _ := T.S.poly_fix r x.1 x.2

/-- The initial Sum-check statement in the WHIR oracle context. -/
def TailBridge.input (T : TailBridge F c) (O : OracleBundle) (cl : LinearClaim F c)
    (m : Fin (2 ^ c) → F) : F × (T.publicSummand O).Stmt T.rounds :=
  let x := T.start cl m
  (x.1.1, x.1.2, x.2)

/-- The optional reduction between the read checks and the terminal stage. -/
inductive TailMode (F : Type) [Field F] (n : ℕ) : Type 1
  /-- Pass the folded claim directly to the terminal stage. -/
  | none
  /-- Reduce the folded claim by Sum-check before the terminal stage. -/
  | sumcheck {dec : DecidableEq F} (bridge : TailBridge F n)

/-- The optional Sum-check rounds followed by the terminal stage. -/
def tailSpec : TailMode F c → OracleProtocolSpec
  | .none => finalCheckSpec
  | .sumcheck T => FreeM.append (T.codec.sumcheckProtocolSpec T.rounds) fun _ => finalCheckSpec

/-- Each tail challenge is sampled uniformly from the field. -/
instance tailSpec.hasUniformChallenges :
    (mode : TailMode F c) → HasUniformChallenges (tailSpec mode)
  | .none => HasUniformChallenges.done
  | .sumcheck T =>
    letI := T.sample
    inferInstanceAs (HasUniformChallenges (FreeM.append _ _))

/-- With a tail, the terminal check receives the claim represented by the final Sum-check target.
Without a tail, it receives the folded claim unchanged. -/
def closeEnd {O : OracleBundle} (mode : TerminalMode) : (t : TailMode F c) →
    Choreo.OracleScript (LinearClaim F c × (Fin (2 ^ c) → F)) O
      (LinearClaim F c × (Fin (2 ^ c) → F)) O (tailSpec t) (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .none =>
    protocol
      input _x
      run terminal mode
  | .sumcheck T =>
    protocol
      input (cl, m)
      run out ← fun _ => tail (T.publicSummand O) T.grid T.codec T.rounds
        (Fin (2 ^ c) → F) (T.input O cl m)
      run fun y => terminal mode (T.finish m ((y.1, y.2.1), y.2.2), m)

/-- **The parameters of the closing stage.** The last word has `k` row bits and the code `C` on
`n` bits over the domain `ι`. The stage folds the `k` row bits with the folding round `R`, sends
the folded message, reads the last word at the positions of the sampler, checks the read claims in
the mode `checkMode`, runs the optional tail and ends in the terminal mode `terminalMode`. -/
structure CloseSpec (F : Type) [Field F] {ι : Type} (k : ℕ) {n : ℕ} (C : EvaluableCode F n ι) :
    Type 1 where
  /-- The folding round of the closing stage. -/
  R : FoldingRound F ι n
  /-- The field value of each position, used to fold columns. -/
  dom : ι → F
  /-- The challenge type of the position sampler. -/
  PosChal : Type
  /-- The position sampler on the last domain. -/
  sampler : PositionSampler ι PosChal
  /-- The order in which the verifier reads the positions. -/
  order : PositionOrder sampler
  /-- How the read claims are checked. -/
  checkMode : CheckMode
  /-- The seed type of the batched check. -/
  CheckChal : Type
  /-- The arity of the schedule of the batched check. -/
  checkArity : ℕ
  /-- The schedule of the batched check. -/
  checkBatch : BatchSchedule F CheckChal checkArity
  /-- Optional Sum-check reduction of the folded claim on the public message. -/
  tailMode : TailMode F n := .none
  /-- The terminal mode. -/
  terminalMode : TerminalMode
  /-- The position challenges form a finite type. -/
  [fintypePosChal : Fintype PosChal]
  /-- The seeds of the batched check form a finite type. -/
  [fintypeCheckChal : Fintype CheckChal]

attribute [instance] CloseSpec.fintypePosChal CloseSpec.fintypeCheckChal

variable {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}

/-- **The protocol spec of the closing stage**: the folding loop, the final message, the
positions, the read, the closing check, the optional Sum-check rounds and the terminal stage. -/
abbrev closeSpec (S : CloseSpec F k C) : OracleProtocolSpec :=
  FreeM.append (foldLoopSpec S.R k) fun _ =>
  FreeM.append (finalMessageSpec F n) fun _ =>
  FreeM.append (positionsSpec S.PosChal) fun _ =>
  FreeM.append readSpec fun _ =>
  FreeM.append (closeCheckSpec S.CheckChal S.checkMode) fun _ =>
  tailSpec S.tailMode

/-- **The closing stage has uniform challenges** if the challenges of its folding round, its
positions and its check seeds are sampleable. The instance appends the stages one at a time, so
that each search stays small. -/
instance closeSpec.hasUniformChallenges (S : CloseSpec F k C)
    [SampleableType S.R.PreChal] [SampleableType S.R.Chal] [SampleableType S.PosChal]
    [SampleableType S.CheckChal] : HasUniformChallenges (closeSpec S) :=
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- **The closing stage of WHIR**. The input is a claim
on the last message with the last word as the oracle. The stage folds the `k` row bits, the prover
sends the folded message, the verifier reads and folds the columns of the last word at the
sampled positions and checks the read claims on the message. The optional Sum-check tail reduces
the folded claim before the terminal stage. The output consists of the terminal claim, the sent
message and the original word. -/
def closeStage (S : CloseSpec F k C) :
    Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F ι k).bundle
      (LinearClaim F n × (Fin (2 ^ n) → F)) (wordSlot F ι k).bundle (closeSpec S)
      (Fin (2 ^ (k + n)) → F) (Fin (2 ^ n) → F) :=
  protocol
    input cl
    run fs ← fun cl => foldLoop S.R k ⟨cl, []⟩
    run fm ← finalMessage
    run sp ← positions S.order
    run rs ← fun sp => readColumnsWord S.R S.dom C k ⟨sp.1.1.history, sp.2, none, []⟩
    run msg ← fun rs => closeCheck S.checkBatch S.checkMode (rs.claims, fm.2)
    run fun msg => closeEnd S.terminalMode S.tailMode (fm.1.claim, msg)

end Close

/-! ## The telescope of levels -/

/-- **A telescope of levels.** `Levels F D k C Df kf Cf` runs from a word with `k` row bits and
the code `C` over the domain `D` to a word with `kf` row bits and the code `Cf` over the domain
`Df`. The telescope `nil` has no level. Both `cons` and `overflow` run one level before the suffix.
A split level can use more working coefficients than the committed row contains. -/
inductive Levels (F : Type) [Field F] : (D : FinDomain) → (k : ℕ) → {n : ℕ} →
    EvaluableCode F n D.carrier → (Df : FinDomain) → (kf : ℕ) → {nf : ℕ} →
    EvaluableCode F nf Df.carrier → Type 1
  /-- No level: the word stays. -/
  | nil {D : FinDomain} {k n : ℕ} (C : EvaluableCode F n D.carrier) : Levels F D k C D k C
  /-- The level `L`, then the levels `rest` from the new word of `L`. -/
  | cons {D D' Df : FinDomain} {k k' c' kf nf : ℕ} {C₀ : EvaluableCode F (k' + c') D.carrier}
      {C' : EvaluableCode F c' D'.carrier} {Cf : EvaluableCode F nf Df.carrier}
      (L : LevelSpec F k k' C₀ C') (rest : Levels F D' k' C' Df kf Cf) : Levels F D k C₀ Df kf Cf
  /-- Fold to a larger buffer and commit its low part before continuing from the new word. -/
  | overflow {D D' Df : FinDomain} {k k' ℓ n c' kf nf : ℕ} {C₀ : EvaluableCode F n D.carrier}
      {C' : EvaluableCode F c' D'.carrier} {Cf : EvaluableCode F nf Df.carrier}
      (L : OverflowSpec F k k' ℓ C₀ C') (rest : Levels F D' k' C' Df kf Cf) :
      Levels F D k C₀ Df kf Cf

section Levels

variable {F : Type} [Field F] [DecidableEq F]

/-- **The protocol spec of a telescope**: the specs of its levels, appended in order. -/
def whirLevelsSpec {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → OracleProtocolSpec
  | .nil _ => OracleProtocolSpec.done
  | .cons L rest => FreeM.append (levelSpec L) fun _ => whirLevelsSpec rest
  | .overflow L rest => FreeM.append (overflowSpec L) fun _ => whirLevelsSpec rest

/-- **The levels of WHIR**: the levels of the telescope, one after the other. The input is a claim
on the first message with the first word as the oracle, and the output is the claim on the last
message with the last word as the oracle. -/
def whirLevels {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) →
      Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F D.carrier k).bundle
        (LinearClaim F (kf + nf)) (wordSlot F Df.carrier kf).bundle (whirLevelsSpec Ls)
        (Fin (2 ^ (k + n)) → F) (Fin (2 ^ (kf + nf)) → F)
  | .nil _ =>
    protocol
      input cl, oracles f
      output cl, oracles f
  | .cons L rest =>
    protocol
      input cl
      run cl ← levelStep L
      run whirLevels rest
  | .overflow L rest =>
    protocol
      input cl
      run cl ← overflowStep L
      run whirLevels rest

end Levels

/-! ## The protocol -/

/-- **The parameters of WHIR**, from a word with `k` row bits and the code `C` over the domain
`D`: the telescope of levels to the last word and the closing stage on it. -/
structure WhirSpec (F : Type) [Field F] (D : FinDomain) (k : ℕ) {n : ℕ}
    (C : EvaluableCode F n D.carrier) : Type 1 where
  /-- The domain of the last word. -/
  Df : FinDomain
  /-- The row bits of the last word. -/
  kf : ℕ
  /-- The message bits of the code of the last word. -/
  nf : ℕ
  /-- The code of the last word. -/
  Cf : EvaluableCode F nf Df.carrier
  /-- The levels. -/
  levels : Levels F D k C Df kf Cf
  /-- The closing stage. -/
  close : CloseSpec F kf Cf

section Whir

variable {F : Type} [Field F] [DecidableEq F] {D : FinDomain} {k n : ℕ}
  {C : EvaluableCode F n D.carrier}

/-- **The protocol spec of WHIR**: the specs of the levels, then the spec of the closing stage. -/
abbrev whirSpec (W : WhirSpec F D k C) : OracleProtocolSpec :=
  FreeM.append (whirLevelsSpec W.levels) fun _ => closeSpec W.close

/-- **The generic WHIR protocol** runs the levels of the telescope, then
the closing stage. The input is a claim on the message with its committed word as the oracle and
the message as the prover's state. The output is the final claim and the message that the prover
sent in the clear, with the last word as the oracle. -/
def whir (W : WhirSpec F D k C) :
    Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F D.carrier k).bundle
      (LinearClaim F W.nf × (Fin (2 ^ W.nf) → F)) (wordSlot F W.Df.carrier W.kf).bundle
      (whirSpec W) (Fin (2 ^ (k + n)) → F) (Fin (2 ^ W.nf) → F) :=
  protocol
    input cl
    run cl ← whirLevels W.levels
    run closeStage W.close

end Whir

/-! ## Perfect completeness -/

section Completeness

variable {F : Type} [Field F] [DecidableEq F]

/-- **The honest output relation of the closing stage**: the final claim holds on the sent
message, and the prover's state is that message. -/
def closeHonestOut {ι : Type} {k n : ℕ} :
    Set (((LinearClaim F n × (Fin (2 ^ n) → F)) × (wordSlot F ι k).bundle.Data) ×
      (Fin (2 ^ n) → F)) :=
  {x | x.1.1.1.Holds x.1.1.2 ∧ x.1.1.2 = x.2}

/-- **The hypotheses of perfect completeness of the closing stage**, for messages whose rows are
supported below `D`. The code is a product encoding with the field values of the stage, the
folding round is complete for it, the rows leave room for `k` rounds of growth, and in the batched
mode the positions are at most the arity of the schedule. -/
structure CloseComplete {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι} (S : CloseSpec F k C)
    (D : ℕ) : Prop where
  /-- The code is a product encoding with the field values of the stage, and every round of the
  folding round is complete for it. -/
  encoding : ∃ E : ProductEncoding F n ι, E.toEvaluableCode = C ∧ ⇑E.dom = S.dom ∧
    ∀ j, S.R.Complete E j
  /-- The rows leave room for `k` rounds of growth. -/
  headroom : D + k * S.R.growth ≤ 2 ^ n
  /-- In the batched mode, the read claims are at most the arity of the schedule. -/
  arity : S.checkMode = .batched → ∀ ch, (S.order.order ch).length ≤ S.checkArity

/-- The closing check accepts true claims when the batch has room for all of them. -/
private theorem closeCheck_honest {O : OracleBundle} {n t : ℕ} {Ch : Type}
    (B : BatchSchedule F Ch t) (mode : CheckMode) (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (closeCheck (O := O) (c := n) B mode)
      {x | AllHold x.1.1.1 x.1.1.2 ∧ x.1.1.2 = m ∧ x.2 = m ∧
        (mode = .batched → x.1.1.1.length ≤ t)}
      {x | x.1.1 = m ∧ x.2 = m} := by
  rintro ⟨⟨cls, msg⟩, o⟩ w ⟨hcls, hm, hw, hlen⟩
  cases mode with
  | direct =>
    exact finalCheck_perfectlyComplete (B := O) (fun y _ v => y = m ∧ v = m)
      ((cls, msg), o) w ⟨hcls, hm, hw⟩
  | batched =>
    have h : cls.length ≤ t := hlen rfl
    simp only [closeCheckSpec, closeCheck, jointRun, jointRunAux_check, decide_eq_true h,
      Bool.and_true]
    exact finalCheckBatchedOfList_perfectlyComplete (O := O) B (fun y _ v => y = m ∧ v = m)
      ((⟨cls.take t, List.length_take_le _ _⟩, msg), o) w
      ⟨by dsimp only; rw [List.take_of_length_le h]; exact hcls, hm, hw⟩

/-- A true folded claim reduces to a true terminal claim on the same message. -/
theorem closeEnd_perfectlyComplete {O : OracleBundle} {n : ℕ} (mode : TerminalMode)
    (t : TailMode F n) :
    PerfectlyComplete (closeEnd (O := O) mode t)
      {x | x.1.1.1.Holds x.1.1.2 ∧ x.1.1.2 = x.2}
      {x | x.1.1.1.Holds x.1.1.2 ∧ x.1.1.2 = x.2} := by
  rintro ⟨⟨cl, m⟩, o⟩ w ⟨hc, he⟩
  change m = w at he
  subst w
  cases t with
  | none =>
    exact terminal_perfectlyComplete (B := O) mode (fun _ y _ v => y = v)
      ((cl, m), o) m ⟨hc, rfl⟩
  | sumcheck T =>
    refine complete_after (tail_perfectlyComplete (T.publicSummand O) T.grid T.codec T.lawful
      T.rounds (W := Fin (2 ^ n) → F) (fun _ _ _ w => w = m) (fun _ _ _ _ h => h))
      (x := T.input O cl m) ⟨(T.start_iff cl m).mpr hc, rfl⟩ ?_
    rintro ⟨t, s, a⟩ d v ⟨h, hv⟩
    change v = m at hv
    subst v
    exact terminal_perfectlyComplete (B := O) mode (fun _ y _ w => y = w)
      ((T.finish m ((t, s), a), m), d) m ⟨(T.finish_iff m _).mpr h, rfl⟩

/-- **Perfect completeness of the closing stage.** An honest prover whose message satisfies the
claim and is committed under the code ends with the final claim satisfied by the message it
sent. -/
theorem closeStage_perfectlyComplete {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) {D : ℕ} (h : CloseComplete S D) :
    Choreo.PerfectlyComplete (closeStage S) (honestRel C k D) closeHonestOut := by
  obtain ⟨E, hE, hdom, hcomp⟩ := h.encoding
  rintro ⟨cl, o⟩ m ⟨hc, hr, ho⟩
  refine complete_after (foldLoop_consistent_perfectlyComplete (B := (wordSlot F ι k).bundle)
    S.R E hcomp k D h.headroom id (fun _ => True)) (x := ⟨cl, []⟩)
    ⟨hc, hr, rfl, by rw [hE]; exact ho, trivial⟩ ?_
  rintro fs f w ⟨hcl, -, -, hf, -⟩
  rw [hE, hdom] at hf
  refine complete_after (finalMessage_perfectlyComplete (B := (wordSlot F ι k).bundle)
    (fun x d v => x = fs ∧ d = f ∧ v = w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨fs', msg⟩ d v ⟨⟨hs, hd, hv⟩, hm⟩
  dsimp only at hs hd hv hm
  subst fs' d v msg
  refine complete_after (positions_perfectlyComplete (B := (wordSlot F ι k).bundle) S.order
    (fun x d v => x = (fs, w) ∧ d = f ∧ v = w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨fm, pos⟩ d v ⟨⟨hs, hd, hv⟩, ch, hpos, -⟩
  dsimp only at hs hd hv hpos
  subst fm d v pos
  refine complete_after (readColumns_counted S.R S.dom C k (OracleMap.id _)
    ⟨fs.history, S.order.order ch, none, []⟩ f w)
    ⟨rfl, hf, by simp [AllHold], by simp⟩ ?_
  rintro rs d v ⟨hcls, hcount, hd, hv⟩
  dsimp only at hd hv hcount
  subst d v
  refine complete_after (closeCheck_honest (O := (wordSlot F ι k).bundle)
    S.checkBatch S.checkMode w) (x := (rs.claims, w)) ⟨hcls, rfl, rfl, ?_⟩ ?_
  · intro hb
    simpa only [hcount, List.length_nil, Nat.zero_add] using h.arity hb ch
  rintro msg d v ⟨hm, hv⟩
  dsimp only at hm hv
  subst msg v
  exact closeEnd_perfectlyComplete (O := (wordSlot F ι k).bundle) S.terminalMode S.tailMode
    ((fs.claim, w), d) w ⟨hcl, rfl⟩

/-- **The hypotheses of perfect completeness of a telescope**, from rows below `D` to rows below
`Df`: each level is complete from the bound of its input to the bound of the next level. -/
def Levels.Complete {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → ℕ → ℕ → Prop
  | .nil _, Din, Dout => Dout = Din
  | .cons L rest, Din, Dout => ∃ D', LevelComplete L Din D' ∧ rest.Complete D' Dout
  | .overflow L rest, Din, Dout => ∃ D', OverflowComplete L Din D' ∧ rest.Complete D' Dout

/-- **Perfect completeness of the levels.** Every level maps the honest relation of its input word
to the honest relation of its new word, so the telescope maps the honest relation of the first
word to that of the last word. -/
theorem whirLevels_perfectlyComplete {D Df : FinDomain} {k kf n nf : ℕ}
    {C : EvaluableCode F n D.carrier} {Cf : EvaluableCode F nf Df.carrier}
    (Ls : Levels F D k C Df kf Cf) {Din Dout : ℕ} (h : Ls.Complete Din Dout) :
    Choreo.PerfectlyComplete (whirLevels Ls) (honestRel C k Din) (honestRel Cf kf Dout) := by
  induction Ls generalizing Din with
  | nil C =>
    change Dout = Din at h
    subst Dout
    simp only [whirLevels, whirLevelsSpec]
    intro x w hx a ha
    simp only [jointRun, withInputOracles,
      jointRunAux_finish] at ha
    obtain rfl := (mem_support_pure_iff _ _).mp ha
    exact ⟨rfl, hx⟩
  | cons L rest ih =>
    obtain ⟨D', hL, hr⟩ := h
    exact PerfectlyComplete.bind (levelStep_perfectlyComplete L hL) (ih hr)
  | overflow L rest ih =>
    obtain ⟨D', hL, hr⟩ := h
    exact PerfectlyComplete.bind (overflowStep_perfectlyComplete L hL) (ih hr)

/-- **The hypotheses of perfect completeness of WHIR**, for a first message with rows below `D`:
the levels are complete to a bound `Df`, and the closing stage is complete from `Df`. -/
def WhirComplete {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (Din : ℕ) : Prop :=
  ∃ Dout, W.levels.Complete Din Dout ∧ CloseComplete W.close Dout

/-- **Perfect completeness of WHIR.** An honest prover whose message satisfies the claim and is
committed under the first code ends with the final claim satisfied by the message that it sent in
the clear. -/
theorem whir_perfectlyComplete {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) {Din : ℕ} (h : WhirComplete W Din) :
    Choreo.PerfectlyComplete (whir W) (honestRel C k Din) closeHonestOut := by
  obtain ⟨Dout, hls, hc⟩ := h
  exact PerfectlyComplete.bind (whirLevels_perfectlyComplete W.levels hls)
    (closeStage_perfectlyComplete W.close hc)

end Completeness

end Whir
