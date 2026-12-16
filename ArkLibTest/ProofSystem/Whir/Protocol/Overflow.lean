/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol
import ArkLib.ProofSystem.Whir.FoldingRound.Affine

/-!
# Successive affine folds and direct overflow

Tests of `ArkLib.ProofSystem.Whir.Protocol.Overflow` and `ArkLib.ProofSystem.Whir.Protocol.Chain`.
The first level folds four committed coefficients per row into five coefficients. The second
level folds two coefficients per row into three. Each level sends exactly one high coefficient,
samples the low part and checks an announced reply at a sampled position. These parameters
exercise completeness and rejection. The small domain gives no subunit security bound.

The direct transition starts with the zero weight and the committed rows `X` and `0`.
The first challenge pair is `(0, 1)`, giving the polynomial `X²`. The high coefficient is
essential for recovering the input. This example tests honest recovery only. Its direct
fold cannot meet `SupportedLift` at thresholds eight and nine. An even row zero and an odd
row `X²` fold to `X²` for every challenge, but a two-coefficient odd row agrees on at most
two points. The usual affine exceptional predicate allows the quadratic witness. The
six-point regression in `ArkLibTest.ProofSystem.Whir.Protocol.Close` proves the analogous
failure at thresholds five and six.

## References

* `ArkLib.ProofSystem.Whir.FoldingRound.Affine` supplies the affine folding rule.
-/

namespace WhirProtocolTest.AffineOverflow

open Whir Interactive Interactive.Choreo Interaction OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Nine code positions leave seven nonzero field elements for the sample challenges. -/
abbrev D : FinDomain := ⟨Fin 9⟩

/-- The code domain is the set of field elements from 8 through 16. -/
def dom : Fin 9 ↪ F17 := ⟨fun i => (i.val : F17) + 8, by decide⟩

/-- The monomial code at the committed width. -/
abbrev code (n : ℕ) : EvaluableCode F17 n D.carrier :=
  (ProductEncoding.monomial dom n).toEvaluableCode

/-- The sample evaluates the low message at a point from 1 through 7. -/
def sample (n : ℕ) : OutOfDomainSample F17 n (Fin 7) Unit where
  weights z := (OutOfDomainSample.monomial dom n).weights (z.val + 1)
  maxCollisions := 2 ^ n - 1

/-- A single position sampled after the commitment. -/
def order : PositionOrder (PositionSampler.iid (Fin 9) 1) :=
  ⟨fun ch => List.ofFn ch, fun _ => rfl⟩

/-- Fold two rows of length four in an eight-entry buffer, then commit four coefficients. -/
abbrev first : OverflowSpec F17 1 1 1 (code 2) (code 1) where
  p := 3
  width := by decide
  size := by decide
  R := FoldingRound.affine F17 (Fin 9) 3 (MulX.monomial F17 3)
  E := ProductEncoding.monomial dom 3
  lowR := FoldingRound.scalar F17 (Fin 9) 2
  OodChal := Fin 7
  OodIdx := Unit
  ood := sample 2
  oodIdx := [()]
  oodMode := .block 1
  PosChal := Fin 1 → Fin 9
  sampler := PositionSampler.iid (Fin 9) 1
  order := order
  replyMode := .announce
  arity := 3
  BatchChal := F17
  batch := BatchSchedule.power F17 3

/-- Fold the new rows of length two in a four-entry buffer, then commit two coefficients. -/
abbrev second : OverflowSpec F17 1 0 1 (code 1) (code 1) where
  p := 2
  width := by decide
  size := by decide
  R := FoldingRound.affine F17 (Fin 9) 2 (MulX.monomial F17 2)
  E := ProductEncoding.monomial dom 2
  lowR := FoldingRound.scalar F17 (Fin 9) 1
  OodChal := Fin 7
  OodIdx := Unit
  ood := sample 1
  oodIdx := [()]
  oodMode := .block 1
  PosChal := Fin 1 → Fin 9
  sampler := PositionSampler.iid (Fin 9) 1
  order := order
  replyMode := .announce
  arity := 3
  BatchChal := F17
  batch := BatchSchedule.power F17 3

/-- The last word has one row. Its two coefficients are sent directly. -/
abbrev close : CloseSpec F17 0 (code 1) where
  work := code 1
  R := FoldingRound.scalar F17 (Fin 9) 1
  dom := dom
  PosChal := Fin 1 → Fin 9
  sampler := PositionSampler.iid (Fin 9) 1
  order := order
  checkMode := .direct
  CheckChal := F17
  checkArity := 1
  checkBatch := BatchSchedule.power F17 1
  terminalMode := .direct

/-- Both transitions increase the support bound by one and send the excess coefficient. -/
abbrev config : WhirSpec F17 D 1 (code 2) where
  Df := D
  kf := 0
  nf := 1
  Cf := code 1
  levels := .overflow first (.overflow second (.nil (code 1)))
  close := close

/-- The first fold produces five coefficients, of which the last is public. -/
theorem first_complete : OverflowComplete first 4 2 where
  encoding := extendZero_monomial first.width dom
  complete := FoldingRound.affine_complete _ _ (MulX.monomial_spec dom)
  headroom := by decide
  rows _ _ _ w hw := (Nat.not_le_of_lt w.isLt hw).elim
  arity _ := le_rfl

/-- The second fold produces three coefficients, of which the last is public. -/
theorem second_complete : OverflowComplete second 2 2 where
  encoding := extendZero_monomial second.width dom
  complete := FoldingRound.affine_complete _ _ (MulX.monomial_spec dom)
  headroom := by decide
  rows _ _ _ w hw := (Nat.not_le_of_lt w.isLt hw).elim
  arity _ := le_rfl

/-- The completeness hypotheses hold across both changes of row width. -/
theorem complete : WhirComplete config 4 :=
  ⟨2, ⟨2, first_complete, 2, second_complete, rfl⟩,
    ⟨⟨ProductEncoding.monomial dom 1, rfl, rfl, FoldingRound.scalar_complete _⟩,
      le_rfl, by intro h; cases h⟩⟩

/-- Both affine rounds have uniform challenge pairs. -/
instance : HasUniformChallenges (whirLevelsSpec config.levels) := by
  let : SampleableType first.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType first.R.Chal := inferInstanceAs (SampleableType (F17 × F17))
  let : SampleableType second.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType second.R.Chal := inferInstanceAs (SampleableType (F17 × F17))
  exact inferInstanceAs (HasUniformChallenges (PFunctor.FreeM.append (overflowSpec first)
    fun _ => PFunctor.FreeM.append (overflowSpec second) fun _ => OracleProtocolSpec.done))

/-- The two interleaved rows both have nonzero top coefficients. -/
def message : Fin (2 ^ (1 + 2)) → F17 := ![1, 2, 3, 4, 5, 6, 7, 8]

/-- The input word uses four coefficients per row. -/
def word : (wordSlot F17 D.carrier 1).bundle.Data := (code 2).interleavedWord 1 message

/-- A true claim with all three variables fixed. -/
def claim : LinearClaim F17 (1 + 2) :=
  ⟨EvaluableWeight.eq ![2, 3, 5], (EvaluableWeight.eq ![2, 3, 5]).inner message⟩

/-- Vary the two sample indices and keep all field challenges equal to one. -/
def coins (i : ℕ) : QueryImpl unifSpec Id where
  toFun n := pure ⟨min (if n = 16 then 1 else i) n, Nat.lt_succ_of_le (Nat.min_le_right _ n)⟩

/-- The honest execution with the selected draws. -/
def transcript (i : ℕ) : OracleTranscript (whirSpec config) :=
  letI : SampleableType close.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  letI : SampleableType close.R.Chal := inferInstanceAs (SampleableType F17)
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec config)) Id :=
    ⟨fun c => simulateQ (coins i) (uniformDraw (whirSpec config) c)⟩
  (simulateQ (coins17 + draw)
    ((Choreo.oracleReduction (whir config)).runOutcome claim word message)).1

/-- The verifier's verdict on a complete transcript. -/
def accepts (t : OracleTranscript (whirSpec config)) : Bool :=
  ((whir config claim).eval word t).1.all (·.holds)

/-- Change only the first public high coefficient. Keep the reply and both commitments fixed. -/
def tamper (t : OracleTranscript (whirSpec config)) : OracleTranscript (whirSpec config) :=
  let ⟨seed, pre, msg, r, low, high, rest⟩ := t
  ⟨seed, pre, msg, r, low, (fun i => high i + 1), rest⟩

-- Both honest runs commit the same low word and send the same high coefficient. The first
-- sample changes from evaluation at 1 to evaluation at 2, and the queried column changes too.
/-- info: (true, true, [(0, 11, 0), (1, 14, 1)]) -/
#guard_msgs in
#eval
  let a := (transcript 0).2.2.2.2
  let b := (transcript 1).2.2.2.2
  (decide (∀ i : Fin 9, ∀ j : Fin 2, (a.1 i j : F17) = b.1 i j),
    decide ((a.2.1 0 : F17) = b.2.1 0),
    [(a.2.2.1 0, a.2.2.2.1 0 0, a.2.2.2.2.1 0),
     (b.2.2.1 0, b.2.2.2.1 0 0, b.2.2.2.2.1 0)])

-- The two folds produce the public coefficients 7 and 14. The announced symbol detects any
-- change to the first high coefficient at either of the sampled nonzero positions.
/-- info: [(7, 14, true, false), (7, 14, true, false)] -/
#guard_msgs in
#eval
  [0, 1].map fun i =>
    let t := transcript i
    let firstCommit := t.2.2.2.2
    let levelTwo := firstCommit.2.2.2.2.2.2.2
    (firstCommit.2.1 0, levelTwo.2.2.2.2.2.1 0, accepts t, accepts (tamper t))

/--
info: 'WhirProtocolTest.AffineOverflow.first_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_complete

/--
info: 'WhirProtocolTest.AffineOverflow.second_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms second_complete

/--
info: 'WhirProtocolTest.AffineOverflow.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete

/-! ## Direct overflow with no padding draw -/

namespace Direct

/-- Start the two-coefficient fold immediately, without a random padding seed. -/
abbrev level : OverflowSpec F17 1 0 1 (code 1) (code 1) :=
  { second with padding := .direct }

/-- One direct transition followed by the ordinary closing check. -/
abbrev spec : WhirSpec F17 D 1 (code 1) where
  Df := D
  kf := 0
  nf := 1
  Cf := code 1
  levels := .overflow level (.nil (code 1))
  close := close

/-- A linear even row fills its two committed slots before the affine fold. -/
theorem complete : WhirComplete spec 2 :=
  ⟨2, ⟨2, ⟨second_complete.encoding, second_complete.complete, second_complete.headroom,
      second_complete.rows, second_complete.arity⟩, rfl⟩,
    ⟨⟨ProductEncoding.monomial dom 1, rfl, rfl, FoldingRound.scalar_complete _⟩,
      le_rfl, by intro h; cases h⟩⟩

/-- The first draw of the direct level is the fold's singleton pre-challenge. -/
instance : HasUniformChallenges (whirLevelsSpec spec.levels) := by
  let : SampleableType level.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType level.R.Chal := inferInstanceAs (SampleableType (F17 × F17))
  exact inferInstanceAs (HasUniformChallenges (PFunctor.FreeM.append (overflowSpec level)
    fun _ => OracleProtocolSpec.done))

/-- The even row is `X`, the odd row is zero. -/
def m : Fin (2 ^ (1 + 1)) → F17 := ![0, 0, 1, 0]

/-- The commitment contains only the two coefficients per row. -/
def f : (wordSlot F17 D.carrier 1).bundle.Data := (code 1).interleavedWord 1 m

/-- The zero weight makes the honest first message identically zero. -/
def cl : LinearClaim F17 (1 + 1) := ⟨.dense 0, 0⟩

/-- Select the first two coordinates of a uniform pair as zero and one. -/
def pairCoins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := modifyGet fun i => (⟨min i n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, i + 1)

/-- A full honest execution with the affine fold challenge `(0, 1)`. -/
def run : OracleTranscript (whirSpec spec) :=
  letI : SampleableType close.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  letI : SampleableType close.R.Chal := inferInstanceAs (SampleableType F17)
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec spec)) Id :=
    ⟨fun c => (simulateQ pairCoins (uniformDraw (whirSpec spec) c)).run' 0⟩
  (simulateQ (coins17 + draw) ((Choreo.oracleReduction (whir spec)).runOutcome cl f m)).1

/-- The verifier reads the high coefficient immediately after the low commitment. -/
def tampered : OracleTranscript (whirSpec spec) :=
  let ⟨pre, msg, r, low, _, rest⟩ := run
  ⟨pre, msg, r, low, (fun _ => 0), rest⟩

/-- Replay every check on the committed word. -/
def verify (t : OracleTranscript (whirSpec spec)) : Bool :=
  ((whir spec cl).eval f t).1.all (·.holds)

-- The typed projections check that no field seed precedes the first affine message.
/-- info: ([0, 0, 0, 0], (0, 1), 1, true, false) -/
#guard_msgs in
#eval
  let _pre : PUnit := run.1
  let msg : AffineMsg F17 := run.2.1
  let r : F17 × F17 := run.2.2.1
  ([msg.u₀, msg.w, msg.c₀, msg.c₁], r, run.2.2.2.2.1 0, verify run, verify tampered)

/-- The search compares each candidate with all nine old columns and requires at least eight
matches. -/
def bounds : WhirBounds spec 8 where
  levels := ⟨9, ⟨⟨3, 1, fun _ => 1, 1⟩⟩, ()⟩
  close := ⟨ProductEncoding.monomial dom 1, ⟨1, fun _ => 1⟩⟩

-- The input and all folded coefficients are bits. Dropping the high entry loses the input.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let recovers t := decide (whirExtract spec bounds (cl, f) t () = m)
  (recovers run, recovers tampered)

/--
info: 'WhirProtocolTest.AffineOverflow.Direct.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete

end Direct

end WhirProtocolTest.AffineOverflow

/-! ## Working-width correspondence and security -/

/--
info: 'Whir.extendZero_restrict' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_restrict

/--
info: 'Whir.rows_extendZero' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.rows_extendZero

/--
info: 'Whir.extendZero_support' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_support

/--
info: 'Whir.support_zero_rows' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.support_zero_rows

/--
info: 'Whir.extendZero_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_sum

/--
info: 'Whir.extendZero_interleavedWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_interleavedWord

/--
info: 'Whir.extendZero_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_monomial

/--
info: 'Whir.OverflowSpec.padClaims_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OverflowSpec.padClaims_iff

/--
info: 'Whir.OverflowSpec.value_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OverflowSpec.value_iff

/--
info: 'Whir.overflow_trim_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflow_trim_word

/--
info: 'Whir.overflowSuffixKnowledgeStateFunction_boundedAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowSuffixKnowledgeStateFunction_boundedAt
