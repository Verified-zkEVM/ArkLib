/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Overflow

/-!
# Closing the WHIR folding chain

The prover sends the supported coefficients after the last folding round. The verifier checks
sampled word positions against the whole polynomial and passes the low part to the optional
Sum-check and terminal check. In batched mode, `finalCheckBatchedOfList` checks the number of
read claims before checking their combination.

No instance uses the Sum-check tail or extra coefficients (`ℓ > 0`) yet: the ACFY24 and
binary-affine instances close with `TailMode.none` and `ℓ = 0`.

## Main definitions

* `Whir.CheckMode`, `Whir.closeCheck`: the direct or batched check of the read claims.
* `Whir.CheckMode.Seed` and `Whir.CheckMode.Fits` specify the sampler and the arity condition.
* `Whir.TailBridge`, `Whir.TailMode`, `Whir.closeEnd`: the optional Sum-check and terminal check.
* `Whir.CloseSpec` describes the folding rounds, coefficient counts and terminal modes.
* `Whir.closeSpec`, `Whir.closeStage` run these rounds, the reads and the closing checks.
* `Whir.CloseComplete`: the hypotheses of perfect completeness of the closing stage.

## Main statements

* `Whir.CloseSpec.correct_rejoin` relates full-width correction to the transmitted high entries.
* `Whir.closeLow_perfectlyComplete`: a true claim on the restored message gives a true
  corrected claim on the low coefficients.
* `Whir.closeEnd_perfectlyComplete`, `Whir.closeStage_perfectlyComplete` prove that honest
  messages pass every check.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation

/-! ## The closing stage -/

/-- How the closing stage checks the read claims on the message. -/
inductive CheckMode (F : Type) [Field F] : Type 1
  /-- Check each claim separately, without drawing a seed. -/
  | direct
  /-- Combine the claims with a seed of the schedule after checking its arity. -/
  | batched {Ch : Type} {t : ℕ} [Fintype Ch] (B : BatchSchedule F Ch t)

section Close

variable {F : Type} [Field F] [DecidableEq F] {c : ℕ}

/-- The seed type for the batched check. Direct checks require no randomness. -/
abbrev CheckMode.Seed : CheckMode F → Type
  | .direct => PUnit
  | @CheckMode.batched _ _ Ch _ _ _ => Ch

/-- A direct check accepts any number of claims. A batch must fit its schedule. -/
def CheckMode.Fits : CheckMode F → ℕ → Prop
  | .direct, _ => True
  | @CheckMode.batched _ _ _ t _ _, len => len ≤ t

/-- The verifier draws a seed only in batched mode. -/
def closeCheckSpec : CheckMode F → OracleProtocolSpec
  | .direct => finalCheckSpec
  | @CheckMode.batched _ _ Ch _ _ _ => batchSeedSpec Ch

/-- The closing check has uniform challenges when the seed type is sampleable. -/
instance closeCheckSpec.hasUniformChallenges (mode : CheckMode F)
    [sample : SampleableType mode.Seed] : HasUniformChallenges (closeCheckSpec mode) := by
  cases mode with
  | direct => exact HasUniformChallenges.done
  | @batched Ch t inst B =>
    letI : SampleableType Ch := sample
    exact inferInstanceAs (HasUniformChallenges (batchSeedSpec Ch))

/-- **The closing check.** In the mode `direct`, the verifier checks every read claim on the
message. In the mode `batched`, `finalCheckBatchedOfList` checks the arity and the combined
claim on the same list. The output is the message. -/
def closeCheck {O : OracleBundle} : (mode : CheckMode F) →
    Choreo.OracleScript (List (LinearClaim F c) × (Fin (2 ^ c) → F)) O (Fin (2 ^ c) → F) O
      (closeCheckSpec mode) (Fin (2 ^ c) → F) (Fin (2 ^ c) → F)
  | .direct =>
    protocol
      input _x
      run finalCheck
  | @CheckMode.batched _ _ _ _ _ B => finalCheckBatchedOfList B

open Sumcheck

/-- A bridge between the folded claim on a public message and a Sum-check instance. -/
structure TailBridge (F : Type) [Field F] [DecidableEq F] (n : ℕ) : Type 1 where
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
inductive TailMode (F : Type) [Field F] [DecidableEq F] (n : ℕ) : Type 1
  /-- Pass the folded claim directly to the terminal stage. -/
  | none
  /-- Reduce the folded claim by Sum-check before the terminal stage. -/
  | sumcheck [SampleableType F] (bridge : TailBridge F n)

/-- The optional Sum-check rounds followed by the terminal stage. -/
def tailSpec : TailMode F c → OracleProtocolSpec
  | .none => finalCheckSpec
  | @TailMode.sumcheck _ _ _ _ _ T =>
    FreeM.append (T.codec.sumcheckProtocolSpec T.rounds) fun _ => finalCheckSpec

/-- Each tail challenge is sampled uniformly from the field. -/
instance tailSpec.hasUniformChallenges :
    (mode : TailMode F c) → HasUniformChallenges (tailSpec mode)
  | .none => HasUniformChallenges.done
  | @TailMode.sumcheck _ _ _ _ sample _ =>
    letI := sample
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
  | @TailMode.sumcheck _ _ _ _ _ T =>
    protocol
      input (cl, m)
      run out ← fun _ => tail (T.publicSummand O) T.grid T.codec T.rounds
        (Fin (2 ^ c) → F) (T.input O cl m)
      run fun y => terminal mode (T.finish m ((y.1, y.2.1), y.2.2), m)

omit [DecidableEq F] in
/-- Zero extension to the original width leaves the encoding unchanged. -/
theorem encoding_extend_self {ι : Type} (C : EvaluableCode F c ι) (u : Fin (2 ^ c) → F) :
    C.enc (extendZero u) = C.enc u := by
  congr 1
  funext i
  exact extendZero_castLE (le_refl _) _ _

/-- **The parameters of the closing stage.** The last word has `k` row bits and the code `C` on
`n` bits over the domain `ι`. The stage folds the `k` row bits with the folding round `R`, sends
the folded message, reads the last word at the positions of the sampler, checks the read claims in
the mode `checkMode`, runs the optional tail and ends in the terminal mode `terminalMode`. -/
structure CloseSpec (F : Type) [Field F] [DecidableEq F] {ι : Type} (k : ℕ) {n : ℕ}
    (C : EvaluableCode F n ι) : Type 1 where
  /-- Number of bits indexing the coefficients of a working row. -/
  p : ℕ := n
  /-- Working rows include the low coefficients of the committed word. -/
  width : n ≤ p := by exact le_rfl
  /-- Number of extra coefficients transmitted with the low coefficients. With `ℓ > 0` the
  verifier does not check that the folded rows stay within the committed support, and
  `CloseSecurity.lift` asks for `SupportedLift` at partial width. The affine folds can fail it:
  `not_supportedLift` in `ArkLibTest.ProofSystem.Whir.Protocol.Close` proves the failure for a
  six-point stage with `k = 1` and `ℓ = 1`. In that test the word `badWord` agrees with no
  codeword on three of the six points (`few_agreements`), and the direct check accepts it for
  every fold challenge and every constant position draw. No security theorem covers such a stage
  with an affine fold. -/
  ℓ : ℕ := 0
  /-- All transmitted coefficients fit in the working row. -/
  size : 2 ^ n + ℓ ≤ 2 ^ p := by exact le_rfl
  /-- The folding round on working rows. -/
  R : FoldingRound F ι p
  /-- No more than the growth of the rounds is sent beyond the low part. -/
  excess : ℓ ≤ k * R.growth := by exact Nat.zero_le _
  /-- The working code used to check column reads on the full polynomial. -/
  work : EvaluableCode F p ι
  /-- Adding trailing zeros preserves the commitment. -/
  compatible : ∀ u, work.enc (extendZero u) = C.enc u :=
    by exact encoding_extend_self _
  /-- The field value of each position, used to fold columns. -/
  dom : ι → F
  /-- The challenge type of the position sampler. -/
  PosChal : Type
  /-- The position sampler on the last domain. -/
  sampler : PositionSampler ι PosChal
  /-- The order in which the verifier reads the positions. -/
  order : PositionOrder sampler
  /-- How the read claims are checked. -/
  checkMode : CheckMode F
  /-- Optional Sum-check reduction of the folded claim on the public message. -/
  tailMode : TailMode F n := .none
  /-- The terminal mode. -/
  terminalMode : TerminalMode
  /-- The position challenges form a finite type. -/
  [fintypePosChal : Fintype PosChal]

attribute [instance] CloseSpec.fintypePosChal

variable {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}

variable (S : CloseSpec F k C)

/-- The input table with trailing zeros in each row. -/
def CloseSpec.pad (m : Fin (2 ^ (k + n)) → F) : Fin (2 ^ (k + S.p)) → F :=
  extendZero m

/-- Restriction of an extracted working message to the committed coefficients. -/
def CloseSpec.trim (m : Fin (2 ^ (k + S.p)) → F) : Fin (2 ^ (k + n)) → F :=
  m ∘ Fin.castLE (width_le_of_le k S.width)

/-- Preserve the input claim and its evaluator at equal widths. Wider rows require a
zero extension of the committed weight. -/
def CloseSpec.initial (cl : LinearClaim F (k + n)) : LinearClaim F (k + S.p) :=
  if h : n = S.p then cl.cast (congrArg (k + ·) h)
  else ⟨cl.weight.zeroExtend (Nat.add_le_add_left S.width k), cl.value⟩

/-- Only the committed coefficients contribute to the initial inner product. -/
theorem CloseSpec.initial_iff (cl : LinearClaim F (k + n)) (m : Fin (2 ^ (k + S.p)) → F) :
    (S.initial cl).Holds m ↔ cl.Holds (S.trim m) := by
  unfold initial
  split
  · next h => exact LinearClaim.holds_cast (congrArg (k + ·) h) cl (S.trim m)
  simp only [LinearClaim.Holds, EvaluableWeight.inner, EvaluableWeight.zeroExtend, trim,
    Function.comp_apply, mul_comm _ (m _), extendZero_sum (width_le_of_le k S.width)]

/-- Support of working rows when `j` folds remain. -/
def CloseSpec.support (j : ℕ) : ℕ := 2 ^ n + (S.ℓ - j * S.R.growth)

/-- Restore untransmitted zero coefficients at the end of the working polynomial. -/
def CloseSpec.rejoin (v : Fin (2 ^ n + S.ℓ) → F) : Fin (2 ^ S.p) → F :=
  extendZero v

/-- The low coefficients passed to the optional Sum-check and terminal check. -/
def CloseSpec.low (v : Fin (2 ^ S.p) → F) : Fin (2 ^ n) → F :=
  v ∘ Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two S.width)

/-- Preserve the folded claim at equal widths. Otherwise, subtract only the high
coefficients' contribution and leave the low weight unevaluated. -/
def CloseSpec.correct (v : Fin (2 ^ S.p) → F) (cl : LinearClaim F S.p) : LinearClaim F n :=
  if h : n = S.p then cl.cast h.symm
  else
    let h := Nat.add_sub_of_le (Nat.pow_le_pow_right Nat.zero_lt_two S.width)
    cl.correct h.le (fun i => v (Fin.cast h (Fin.natAdd (2 ^ n) i)))

/-- On a transcript, correcting the restored row subtracts only the sent high entries. -/
theorem CloseSpec.correct_rejoin (v : Fin (2 ^ n + S.ℓ) → F) (cl : LinearClaim F S.p) :
    S.correct (S.rejoin v) cl = cl.correct S.size (highPart v) := by
  have h := Nat.add_sub_of_le (Nat.pow_le_pow_right Nat.zero_lt_two S.width)
  have hl : S.ℓ ≤ 2 ^ S.p - 2 ^ n := by have := S.size; omega
  by_cases hne : n = S.p
  · rw [correct, dite_eq_left hne]
    suffices ∀ p (e : n = p) (sz : 2 ^ n + S.ℓ ≤ 2 ^ p) (c : LinearClaim F p),
        c.cast e.symm = c.correct sz (highPart v) from this _ hne _ cl
    rintro _ rfl sz c
    exact (c.correct_self sz _).symm
  rw [correct, dite_eq_right hne, ← LinearClaim.correct_extend h.le hl]
  apply congrArg (fun high => cl.correct h.le high)
  funext i
  simp only [rejoin, extendZero, Fin.val_cast, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  split <;> rfl

/-- The low claim on the sent message holds precisely when the full claim holds. -/
theorem CloseSpec.correct_iff (v : Fin (2 ^ S.p) → F) (cl : LinearClaim F S.p) :
    (S.correct v cl).Holds (S.low v) ↔ cl.Holds v := by
  unfold correct
  split
  · next h => exact LinearClaim.holds_cast h.symm cl v
  simp only [LinearClaim.correct, LinearClaim.Holds, EvaluableWeight.inner,
    EvaluableWeight.restrictLow, Function.comp_apply, cl.weight.eval_eq, tableEval_bitsOf,
    eq_sub_iff_add_eq]
  let e := finCongr (Nat.add_sub_of_le (Nat.pow_le_pow_right Nat.zero_lt_two S.width))
  have hs := Fintype.sum_equiv e (fun i => cl.weight.table (e i) * v (e i))
    (fun j => cl.weight.table j * v j) (fun _ => rfl)
  rw [← hs, Fin.sum_univ_add]
  rfl

/-- The prover widens the witness without adding a challenge. -/
def closePad : OracleScript (LinearClaim F (k + n)) (wordSlot F ι k).bundle
    (LinearClaim F (k + S.p)) (wordSlot F ι k).bundle OracleProtocolSpec.done
    (Fin (2 ^ (k + n)) → F) (Fin (2 ^ (k + S.p)) → F) :=
  protocol
    input cl, oracles o, witness m
    output S.initial cl, oracles o, witness S.pad m

/-- One message contains both the low part and exactly the supported excess. -/
abbrev closeMessageSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin (2 ^ n + S.ℓ) → F) fun _ => OracleProtocolSpec.done

/-- The prover sends the first `2 ^ n + ℓ` coefficients of the working message. The output
keeps them as sent, so the final correction reads only the transmitted high coefficients. -/
def closeMessage : OracleScript (FoldStmt S.R S.p) (wordSlot F ι k).bundle
    (FoldStmt S.R S.p × (Fin (2 ^ n + S.ℓ) → F)) (wordSlot F ι k).bundle (closeMessageSpec S)
    (Fin (2 ^ S.p) → F) (Fin (2 ^ S.p) → F) :=
  protocol
    input fs, oracles o, witness w
    prover sends msg : Fin (2 ^ n + S.ℓ) → F := w ∘ Fin.castLE S.size
    output (fs, msg), oracles o

/-- Subtract the contribution of the `ℓ` transmitted high coefficients from the claim and keep
the low coefficients. The weight is never evaluated on the zero padding. -/
def closeLow : OracleScript (LinearClaim F S.p × (Fin (2 ^ n + S.ℓ) → F))
    (wordSlot F ι k).bundle
    (LinearClaim F n × (Fin (2 ^ n) → F)) (wordSlot F ι k).bundle OracleProtocolSpec.done
    (Fin (2 ^ S.p) → F) (Fin (2 ^ n) → F) :=
  protocol
    input (cl, m), oracles o, witness w
    output (cl.correct S.size (highPart m), S.low (S.rejoin m)), oracles o, witness S.low w

/-- **The protocol spec of the closing stage**: the folding loop, the final message, the
positions, the read, the closing check, the optional Sum-check rounds and the terminal stage. -/
abbrev closeSpec (S : CloseSpec F k C) : OracleProtocolSpec :=
  FreeM.append OracleProtocolSpec.done fun _ =>
  FreeM.append (foldLoopSpec S.R k) fun _ =>
  FreeM.append (closeMessageSpec S) fun _ =>
  FreeM.append (positionsSpec S.PosChal) fun _ =>
  FreeM.append readSpec fun _ =>
  FreeM.append (closeCheckSpec S.checkMode) fun _ =>
  FreeM.append OracleProtocolSpec.done fun _ =>
  tailSpec S.tailMode

/-- **The closing stage has uniform challenges** if the challenges of its folding round, its
positions and its check seeds are sampleable. The instance appends the stages one at a time, so
that each search stays small. -/
instance closeSpec.hasUniformChallenges (S : CloseSpec F k C)
    [SampleableType S.R.PreChal] [SampleableType S.R.Chal] [SampleableType S.PosChal]
    [SampleableType S.checkMode.Seed] : HasUniformChallenges (closeSpec S) :=
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ =>
  @HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- **The closing stage of WHIR**. The input is a claim
on the last message with the last word as the oracle. The stage folds the `k` row bits, the prover
sends the folded message, the verifier reads and folds the columns of the last word at the
sampled positions and checks the read claims on the message. The optional Sum-check tail reduces
the corrected low claim before the terminal stage. The output consists of the terminal claim,
the low message and the original word. -/
def closeStage (S : CloseSpec F k C) :
    Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F ι k).bundle
      (LinearClaim F n × (Fin (2 ^ n) → F)) (wordSlot F ι k).bundle (closeSpec S)
      (Fin (2 ^ (k + n)) → F) (Fin (2 ^ n) → F) :=
  protocol
    input cl
    run cl ← closePad S
    run fs ← fun cl => foldLoop S.R k ⟨cl, []⟩
    run fm ← closeMessage S
    run sp ← positions S.order
    run rs ← fun sp => readColumnsWord S.R S.dom S.work k ⟨sp.1.1.history, sp.2, none, []⟩
    run _checked ← fun rs => closeCheck S.checkMode (rs.claims, S.rejoin fm.2)
    run low ← fun _ => closeLow S (fm.1.claim, fm.2)
    run closeEnd S.terminalMode S.tailMode

end Close

/-! ## Perfect completeness -/

section Completeness

variable {F : Type} [Field F] [DecidableEq F]

/-- **The honest output relation of the closing stage**: the final claim holds on the low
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
  encoding : ∃ E : ProductEncoding F S.p ι, E.toEvaluableCode = S.work ∧ ⇑E.dom = S.dom ∧
    ∀ j, S.R.Complete E j
  /-- The rows leave room for `k` rounds of growth. -/
  headroom : D + k * S.R.growth ≤ 2 ^ n + S.ℓ
  /-- In the batched mode, the read claims are at most the arity of the schedule. -/
  arity : ∀ ch, S.checkMode.Fits (S.order.order ch).length

/-- The closing check accepts true claims when the batch has room for all of them. -/
private theorem closeCheck_honest {O : OracleBundle} {n : ℕ}
    (mode : CheckMode F) (m : Fin (2 ^ n) → F) :
    PerfectlyComplete (closeCheck (O := O) (c := n) mode)
      {x | AllHold x.1.1.1 x.1.1.2 ∧ x.1.1.2 = m ∧ x.2 = m ∧
        mode.Fits x.1.1.1.length}
      {x | x.1.1 = m ∧ x.2 = m} := by
  rintro ⟨⟨cls, msg⟩, o⟩ w ⟨hcls, hm, hw, hlen⟩
  cases mode with
  | direct =>
    simpa only [exists_const] using! finalCheck_perfectlyComplete (B := O)
      (fun y _ v => y.2 = m ∧ v = m)
      ((cls, msg), o) w ⟨hcls, hm, hw⟩
  | batched B =>
    simpa only [exists_const] using! finalCheckBatchedOfList_perfectlyComplete (O := O) B
      (fun y _ v => y.2 = m ∧ v = m)
      ((cls, msg), o) w ⟨hlen, hcls, hm, hw⟩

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
  | @sumcheck _ T =>
    refine PerfectlyComplete.bind_at
        (tail_perfectlyComplete (T.publicSummand O) T.grid T.codec T.lawful
      T.rounds (W := Fin (2 ^ n) → F) (fun _ _ _ w => w = m) (fun _ _ _ _ h => h))
      (x := T.input O cl m) ⟨(T.start_iff cl m).mpr hc, rfl⟩ ?_
    rintro ⟨t, s, a⟩ d v ⟨h, hv⟩
    change v = m at hv
    subst v
    exact terminal_perfectlyComplete (B := O) mode (fun _ y _ w => y = w)
      ((T.finish m ((t, s), a), m), d) m ⟨(T.finish_iff m _).mpr h, rfl⟩

/-- An honest prover pads all the committed rows before folding. -/
private theorem closePad_honest {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) (cl : LinearClaim F (k + n)) (f : (wordSlot F ι k).bundle.Data)
    (m : Fin (2 ^ (k + n)) → F) :
    PerfectlyComplete (closePad S) {x | x = ((cl, f), m)}
      {x | x = ((S.initial cl, f), S.pad m)} := by
  rintro ⟨s, o⟩ w h a ha
  cases h
  simp only [jointRun, closePad, withInputOracles, jointRunAux_proverUpdate,
    liftUnif_pure, pure_bind, jointRunAux_finish, mem_support_pure_iff] at ha
  subst a
  exact ⟨rfl, rfl⟩

/-- The honest prover sends the prefix specified by the closing width. -/
private theorem closeMessage_honest {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) (fs : FoldStmt S.R S.p) (f : (wordSlot F ι k).bundle.Data)
    (m : Fin (2 ^ S.p) → F) :
    PerfectlyComplete (closeMessage S) {x | x = ((fs, f), m)}
      {x | x = (((fs, m ∘ Fin.castLE S.size), f), m)} := by
  rintro ⟨s, o⟩ w h a ha
  cases h
  simp only [jointRun, closeMessage, withInputOracles, jointRunAux_send, liftUnif_pure,
    pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_pure_iff] at ha
  subst a
  exact ⟨rfl, rfl⟩

/-- A true claim on the restored message gives a true claim on the low coefficients. -/
theorem closeLow_perfectlyComplete {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) (cl : LinearClaim F S.p) (f : (wordSlot F ι k).bundle.Data)
    (wire : Fin (2 ^ n + S.ℓ) → F) (m : Fin (2 ^ S.p) → F)
    (hre : S.rejoin wire = m) (hm : cl.Holds m) :
    PerfectlyComplete (closeLow S) {x | x = (((cl, wire), f), m)}
      {x | x.1.1.1.Holds x.1.1.2 ∧ x.1.1.2 = x.2} := by
  rintro ⟨s, o⟩ w h a ha
  cases h
  simp only [jointRun, closeLow, withInputOracles, jointRunAux_proverUpdate,
    liftUnif_pure, pure_bind, jointRunAux_finish, mem_support_pure_iff] at ha
  subst a
  rw [← S.correct_rejoin, hre]
  exact ⟨rfl, (S.correct_iff _ _).mpr hm, rfl⟩

/-- **Perfect completeness of the closing stage.** If the committed message satisfies the
input claim and each row is supported below `D`, the honest prover passes every check.
The terminal claim holds on the returned low coefficients. -/
theorem closeStage_perfectlyComplete {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) {D : ℕ} (h : CloseComplete S D) :
    Choreo.PerfectlyComplete (closeStage S) (honestRel C k D) closeHonestOut := by
  obtain ⟨E, hE, hdom, hcomp⟩ := h.encoding
  rintro ⟨cl, o⟩ m ⟨hc, hr, ho⟩
  refine PerfectlyComplete.bind_at (closePad_honest S cl o m) rfl ?_
  rintro s a u he
  cases he
  have htrim : S.trim (S.pad m) = m := by
    funext i
    exact extendZero_castLE _ _ _
  refine PerfectlyComplete.bind_at
      (foldLoop_consistent_perfectlyComplete (B := (wordSlot F ι k).bundle)
    S.R E hcomp k D (h.headroom.trans S.size) id (fun _ _ _ => True)) (x := ⟨S.initial cl, []⟩)
    ⟨(S.initial_iff cl (S.pad m)).mpr (by rw [htrim]; exact hc), extendZero_support m hr,
      rfl, ?_, trivial⟩ ?_
  · rw [hE]
    exact ho.trans (extendZero_interleavedWord _ _ S.compatible k m).symm
  rintro fs f w ⟨hcl, hw, hlen₀, hf, -⟩
  rw [hE, hdom] at hf
  have hre : S.rejoin (w ∘ Fin.castLE S.size) = w :=
    extendZero_restrict _ _ (fun i hi => support_zero_rows w hw i (h.headroom.trans hi))
  refine PerfectlyComplete.bind_at (closeMessage_honest S fs f w) rfl ?_
  rintro s a v he
  cases he
  refine PerfectlyComplete.bind_at
      (positions_perfectlyComplete (B := (wordSlot F ι k).bundle) S.order
    (fun x d v => x = (fs, w ∘ Fin.castLE S.size) ∧ d = f ∧ v = w)) ⟨rfl, rfl, rfl⟩ ?_
  rintro ⟨fm, pos⟩ d v ⟨⟨hs, hd, hv⟩, ch, hpos⟩
  dsimp only at hs hd hv hpos
  subst fm d v pos
  refine PerfectlyComplete.bind_at (readColumnsWord_perfectlyComplete S.R S.dom S.work k
    (fun st d v => st.claims = [] ∧ st.positions = S.order.order ch ∧ d = f ∧ v = w))
    (x := ⟨fs.history, S.order.order ch, none, []⟩)
    ⟨⟨hlen₀, hf, by simp [AllHold], by simp⟩, rfl, rfl, rfl, rfl⟩ ?_
  rintro rs d v ⟨hcls, st, ⟨hc₀, hp, hd, hv⟩, hcount, -⟩
  dsimp only at hd hv hcount
  subst d v
  rw [hc₀, hp] at hcount
  refine PerfectlyComplete.bind_at (closeCheck_honest (O := (wordSlot F ι k).bundle)
    S.checkMode w) (x := (rs.claims, S.rejoin (w ∘ Fin.castLE S.size)))
    ⟨by rw [hre]; exact hcls, hre, rfl, ?_⟩ ?_
  · simpa only [hcount, List.length_nil, Nat.zero_add] using h.arity ch
  rintro msg d v ⟨hm, hv⟩
  dsimp only at hm hv
  subst msg v
  refine PerfectlyComplete.bind_at
    (closeLow_perfectlyComplete S fs.claim d _ w hre hcl) rfl ?_
  exact fun a b c ha => closeEnd_perfectlyComplete (O := (wordSlot F ι k).bundle)
    S.terminalMode S.tailMode (a, b) c ha

end Completeness

end Whir
