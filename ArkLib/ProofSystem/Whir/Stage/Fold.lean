/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Whir.Stage.State

/-!
# The folding stages of WHIR

`foldRound R j` runs one round of the folding rule `R` in `protocol` notation. It folds `j + 1`
row bits of the message into `j` row bits: the verifier draws the pre-challenge, the prover sends
the round message, and the verifier draws the challenge. The statement is the running claim with
the challenges so far (`FoldStmt`), the oracles pass through, and the prover's state is the
message, which folds with the challenges.

`foldLoop R k` runs the rounds `k - 1, …, 0` with `repeat downward` and leaves a claim and a
message with no row bits.

Every round has the pre-challenge node, also when the folding rule has none. Only the
equal-degree affine fold draws a real pre-challenge (its `θ`). The scalar fold and the affine
fold have `PreChal = PUnit`, so their rounds have one more verifier move than Construction 5.1 of
[ACFY24] or leanVM, which send the message first. The node has error `0`, and it does not change
any bound. It stays because the round shape comes from `FoldingRound`, merged in #1817, and
because one `LevelSpec` of the binary-affine instance mixes rounds with `PUnit` and `F`
pre-challenges. A `FoldingRound` with an optional pre-challenge, which would drop the node, is
planned as a separate change.

## Main definitions

* `Whir.foldRoundSpec R`: the protocol spec of one round.
* `Whir.foldRound R j`: one folding round, from `j + c + 1` bits to `j + c` bits.
* `Whir.foldRoundOf R j hn`: the same round for a claim whose bit count is `n = j + c + 1`
  by a hypothesis. A loop that counts the row bits in front needs this form.
* `Whir.foldLoop R k`: `k` folding rounds.
* `Whir.foldLoopEval R k`: the output statement of the loop on a transcript.

## Main statements

* `Whir.eval_foldRound`: a round makes no check, appends the challenges to the history, and
  outputs the updated claim.
* `Whir.eval_foldLoop`: the loop makes no check and outputs `foldLoopEval` on every transcript.
* `Whir.foldRound_perfectlyComplete`: a round is perfectly complete for a folding round that
  satisfies `FoldingRound.Complete`, when the row bound leaves room for the growth.
* `Whir.foldLoop_perfectlyComplete`: the loop is perfectly complete when the row bound leaves
  room for `k` rounds of growth.
* `Whir.foldLoop_consistent_perfectlyComplete`: after the loop, the old interleaved word is
  consistent with the folded message.
* `Whir.FoldingRound.consistent_interleavedWord`: folding the columns of the interleaved word
  gives the encoding of the folded message.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-- **The protocol spec of one folding round.** The verifier draws the pre-challenge, the prover
sends the round message, and the verifier draws the challenge. -/
abbrev foldRoundSpec (R : FoldingRound F ι c) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge R.PreChal
    (OracleProtocolSpec.message R.Msg fun _ =>
      OracleProtocolSpec.challenge R.Chal OracleProtocolSpec.done)

/-- **One folding round**, for a claim and a message whose bit count `n` equals `j + c + 1` by
`hn`. The verifier draws `pre`, the prover sends the honest round message for the claim weight and
the message, and the verifier draws `ch`. The output claim is the update of the claim, the
challenges join the history, and the prover's message folds. The oracles pass through. -/
def foldRoundOf {B : OracleBundle} (R : FoldingRound F ι c) (j : ℕ) {n : ℕ}
    (hn : n = j + c + 1) :
    Choreo.OracleScript (FoldStmt R n) B (FoldStmt R (j + c)) B (foldRoundSpec R)
      (Fin (2 ^ n) → F) (Fin (2 ^ (j + c)) → F) :=
  protocol
    input s, oracles o, witness m
    verifier sends challenge pre : R.PreChal
    prover sends msg : R.Msg := R.honestMsg pre (s.claim.cast hn).weight (castMsg hn m)
    verifier sends challenge ch : R.Chal
    output ⟨R.updateClaim pre ch msg (s.claim.cast hn), s.history ++ [(pre, ch)]⟩, oracles o,
      witness R.foldMessage pre ch (castMsg hn m)

/-- **One folding round** from `j + c + 1` bits to `j + c` bits, the round of `foldRoundOf` with
no cast. In the notation:

```
protocol
  input s, oracles o, witness m
  verifier sends challenge pre : R.PreChal
  prover sends msg : R.Msg := R.honestMsg pre s.claim.weight m
  verifier sends challenge ch : R.Chal
  output ⟨R.updateClaim pre ch msg s.claim, s.history ++ [(pre, ch)]⟩, oracles o,
    witness R.foldMessage pre ch m
```
-/
abbrev foldRound {B : OracleBundle} (R : FoldingRound F ι c) (j : ℕ) :
    Choreo.OracleScript (FoldStmt R (j + c + 1)) B (FoldStmt R (j + c)) B (foldRoundSpec R)
      (Fin (2 ^ (j + c + 1)) → F) (Fin (2 ^ (j + c)) → F) :=
  foldRoundOf R j rfl

/-- **The protocol spec of the folding loop**: `k` copies of `foldRoundSpec R`. -/
abbrev foldLoopSpec (R : FoldingRound F ι c) (k : ℕ) : OracleProtocolSpec :=
  Choreo.repeatDownProtocolSpec (fun _ => foldRoundSpec R) k OracleProtocolSpec.done

/-- **The folding loop**: `k` folding rounds `foldRound R (k - 1), …, foldRound R 0`, from a claim
on `k + c` bits to a claim on `c` bits, with the challenges of all rounds in the history. Each
round starts from a statement on `j + 1 + c` bits, which the loop casts to `j + c + 1` bits. -/
def foldLoop {B : OracleBundle} (R : FoldingRound F ι c) (k : ℕ) :
    Choreo.OracleScript (FoldStmt R (k + c)) B (FoldStmt R c) B (foldLoopSpec R k)
      (Fin (2 ^ (k + c)) → F) (Fin (2 ^ c) → F) :=
  protocol
    input s, witness m
    repeat downward j < k from s, statement FoldStmt R (j + c), oracles B,
        witness (Fin (2 ^ (j + c)) → F), protocol foldRoundSpec R
      run foldRoundOf R j (Nat.add_right_comm j 1 c)
    input s, oracles o, witness m
    output s.cast (Nat.zero_add c), oracles o, witness castMsg (Nat.zero_add c) m

/-! ### The transcript -/

/-- On the transcript `(pre, msg, ch)`, a folding round makes no check, updates the claim with the
challenges and the round message, appends the challenges to the history, and passes the oracle
data on. -/
@[simp]
theorem eval_foldRound {B : OracleBundle} (R : FoldingRound F ι c) (j : ℕ)
    (s : FoldStmt R (j + c + 1)) (o : B.Data) (pre : R.PreChal) (msg : R.Msg) (ch : R.Chal) :
    (foldRound (B := B) R j s).eval o ⟨pre, ⟨msg, ⟨ch, ⟨⟩⟩⟩⟩ =
      ([], ⟨R.updateClaim pre ch msg s.claim, s.history ++ [(pre, ch)]⟩, o) :=
  rfl

/-- The output statement of the folding loop on a transcript, from the start statement `s`. Each
round updates the claim with its challenges and message and appends the challenges to the
history, and the loop ends with the cast to no row bits. -/
def foldLoopEval (R : FoldingRound F ι c) :
    (k : ℕ) → FoldStmt R (k + c) → OracleTranscript (foldLoopSpec R k) → FoldStmt R c
  | 0, s, _ => s.cast (Nat.zero_add c)
  | k + 1, s, tr =>
      let pre : R.PreChal := tr.1
      let msg : R.Msg := tr.2.1
      let ch : R.Chal := tr.2.2.1
      foldLoopEval R k
        ⟨R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm k 1 c)),
          s.history ++ [(pre, ch)]⟩ tr.2.2.2

/-- A loop of no rounds outputs the start statement, cast to no row bits. -/
@[simp]
theorem foldLoopEval_zero (R : FoldingRound F ι c) (s : FoldStmt R (0 + c))
    (tr : OracleTranscript (foldLoopSpec R 0)) :
    foldLoopEval R 0 s tr = s.cast (Nat.zero_add c) :=
  rfl

/-- A loop of `k + 1` rounds updates the statement with the first round, then runs the loop of the
other `k` rounds. -/
theorem foldLoopEval_succ (R : FoldingRound F ι c) (k : ℕ) (s : FoldStmt R (k + 1 + c))
    (pre : R.PreChal) (msg : R.Msg) (ch : R.Chal) (rest : OracleTranscript (foldLoopSpec R k)) :
    foldLoopEval R (k + 1) s ⟨pre, msg, ch, rest⟩ =
      foldLoopEval R k ⟨R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm k 1 c)),
        s.history ++ [(pre, ch)]⟩ rest :=
  rfl

/-- **The folding loop on a transcript.** On every transcript, the loop makes no check, outputs
`foldLoopEval`, and passes the oracle data on. -/
theorem eval_foldLoop {B : OracleBundle} (R : FoldingRound F ι c) (k : ℕ)
    (s : FoldStmt R (k + c)) (o : B.Data) (tr : OracleTranscript (foldLoopSpec R k)) :
    (foldLoop (B := B) R k s).eval o tr = ([], foldLoopEval R k s tr, o) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨pre, msg, ch, rest⟩ := tr
    change R.PreChal at pre
    change R.Chal at ch
    refine (Choreo.eval_bind (foldRoundOf (B := B) R k (Nat.add_right_comm k 1 c) s)
      (foldLoop R k) o ⟨pre, msg, ch, ⟨⟩⟩ rest).trans ?_
    exact ih ⟨R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm k 1 c)),
      s.history ++ [(pre, ch)]⟩ rest

/-- The folding rounds of a list of challenges applied to a message with `k` row bits, oldest
round first. The result is the message with no row bits. A list that is longer or shorter than
`k` gives junk. An honest transcript has `k` challenges. -/
def FoldingRound.foldMsgs (R : FoldingRound F ι c) :
    List (R.PreChal × R.Chal) → {k : ℕ} → (Fin (2 ^ (k + c)) → F) → Fin (2 ^ c) → F
  | [], k, m => fun w =>
      m ⟨w.val, w.2.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c k))⟩
  | _ :: _, 0, m => fun w =>
      m ⟨w.val, w.2.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c 0))⟩
  | p :: hs, k + 1, m =>
      FoldingRound.foldMsgs R hs
        (R.foldMessage p.1 p.2 (castMsg (Nat.add_right_comm k 1 c) m))

/-- **The folded word reads as the encoding of the folded message.** Take `k` row bits, a message
`m` whose rows are below `D`, and the row bound with room for `k` rounds of growth. Folding the
columns of the honest level word by `k` challenges gives the encoding of the message folded by the
same challenges, at every position. This is the relation that the read phase assumes between the
old word and the output of the folding loop (`foldLoop`). -/
theorem FoldingRound.consistent_interleavedWord (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (hC : ∀ j, R.Complete E j) (hist : List (R.PreChal × R.Chal)) (k D : ℕ)
    (hlen : hist.length = k) (hD : D + k * R.growth ≤ 2 ^ c) (m : Fin (2 ^ (k + c)) → F)
    (hm : RowsSupportLT k D m) :
    R.Consistent E.dom E.toEvaluableCode hist (E.toEvaluableCode.interleavedWord k m)
      (R.foldMsgs hist m) := by
  induction hist generalizing k D with
  | nil =>
    subst k
    intro x
    rw [FoldingRound.foldList, EvaluableCode.interleavedWord]
    have hrow : rows 0 m ⟨0, Nat.two_pow_pos 0⟩ = R.foldMsgs [] m := by
      funext w
      simp [rows, FoldingRound.foldMsgs]
    exact congrArg (fun v => E.toEvaluableCode.enc v x) hrow
  | cons p hist ih =>
    cases k with
    | zero => simp at hlen
    | succ j =>
      have hrest : D + R.growth + j * R.growth ≤ 2 ^ c := by
        rw [Nat.succ_mul] at hD
        omega
      have hstep : D + R.growth ≤ 2 ^ c := by omega
      let m' := castMsg (Nat.add_right_comm j 1 c) m
      have hcol := (hC j).column p.1 p.2 m' D hstep hm
      have hrows := (hC j).headroom p.1 p.2 m' D hstep hm
      intro x
      rw [FoldingRound.foldList, FoldingRound.foldMsgs]
      exact (congrArg (R.foldList (E.dom x) hist) (hcol x)).trans
        (ih j _ (by simpa using hlen) hrest _ hrows x)

/-! ### Completeness -/

/-- An honest round accepts and acts on the history, claim and message by its two challenges. -/
private theorem foldRoundOf_outcome {B : OracleBundle} (R : FoldingRound F ι c)
    (j : ℕ) {n : ℕ} (hn : n = j + c + 1) (s : FoldStmt R n) (o : B.Data)
    (m : Fin (2 ^ n) → F) :
    ∀ obs ∈ support (jointRun (foldRoundOf (B := B) R j hn) s o m),
      obs.2.2 = some obs.2.1.1 ∧ ∃ pre ch,
        obs.2.1 = ((⟨R.updateClaim pre ch
          (R.honestMsg pre (s.claim.cast hn).weight (castMsg hn m)) (s.claim.cast hn),
          s.history ++ [(pre, ch)]⟩, o), R.foldMessage pre ch (castMsg hn m)) := by
  intro obs hobs
  simp only [jointRun, foldRoundOf, withInputOracles, jointRunAux_challenge, jointRunAux_send,
    jointRunAux_proverUpdate, liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure,
    mem_support_bind_iff, support_simulateQ_liftChalChallenge,
    support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
  obtain ⟨pre, -, _, ⟨_, ⟨ch, -, rfl⟩, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, pre, ch, rfl⟩

/-- **Perfect completeness of one folding round**, for a folding round that satisfies the
completeness identity at `j`. If the claim holds on the message and the rows of the message are
below `D` with room for the growth of the round, then the updated claim holds on the folded
message, whose rows are below `D + growth`. The invariant `inv` on the oracle data passes through,
so the stage composes with the others. -/
theorem foldRound_perfectlyComplete {B : OracleBundle} (R : FoldingRound F ι c)
    (E : ProductEncoding F c ι) (j D : ℕ) (hC : R.Complete E j) (hD : D + R.growth ≤ 2 ^ c)
    (inv : B.Data → Prop) :
    Choreo.PerfectlyComplete (foldRound (B := B) R j)
      {x | x.1.1.claim.Holds x.2 ∧ RowsSupportLT (j + 1) D (castMessageBits j x.2) ∧ inv x.1.2}
      {x | x.1.1.claim.Holds x.2 ∧ RowsSupportLT j (D + R.growth) x.2 ∧ inv x.1.2} := by
  rintro ⟨s, o⟩ m ⟨hcl, hm, hi⟩ obs hobs
  obtain ⟨hok, pre, ch, hout⟩ := foldRoundOf_outcome (B := B) R j rfl s o m obs hobs
  refine ⟨hok, ?_⟩
  rw [hout]
  exact ⟨hC.claim pre ch s.claim m hcl, hC.headroom pre ch m D hD hm, hi⟩

/-- **Perfect completeness of the folding loop**, for a folding round that satisfies the
completeness identity at every round. The loop starts with an empty history. If the claim holds
on the message and the rows are below `D`, with room for `k` rounds of growth, then the final claim
holds on the folded message, whose only row is below `D + k * growth`. The history has `k`
challenges, and the folded message is the original message `m₀` folded by them. The invariant
`inv` on the oracle data and the original message passes through. -/
theorem foldLoop_perfectlyComplete {B : OracleBundle} (R : FoldingRound F ι c)
    (E : ProductEncoding F c ι) (hC : ∀ j, R.Complete E j) (k D : ℕ)
    (hD : D + k * R.growth ≤ 2 ^ c) (inv : B.Data → (Fin (2 ^ (k + c)) → F) → Prop) :
    Choreo.PerfectlyComplete (foldLoop (B := B) R k)
      {x | x.1.1.claim.Holds x.2 ∧ RowsSupportLT k D x.2 ∧ x.1.1.history = [] ∧ inv x.1.2 x.2}
      {x | x.1.1.claim.Holds x.2 ∧
        RowsSupportLT 0 (D + k * R.growth) (castMsg (Nat.zero_add c).symm x.2) ∧
        x.1.1.history.length = k ∧
        ∃ m₀, inv x.1.2 m₀ ∧ RowsSupportLT k D m₀ ∧ x.2 = R.foldMsgs x.1.1.history m₀} := by
  -- Any remaining challenges fold the current message as the full history folds the original.
  let rel (j : ℕ) : Set ((FoldStmt R (j + c) × B.Data) × (Fin (2 ^ (j + c)) → F)) :=
    {x | x.1.1.claim.Holds x.2 ∧
      RowsSupportLT j (D + x.1.1.history.length * R.growth) x.2 ∧
      x.1.1.history.length + j = k ∧
      ∃ m₀, inv x.1.2 m₀ ∧ RowsSupportLT k D m₀ ∧
        ∀ rest, R.foldMsgs (x.1.1.history ++ rest) m₀ = R.foldMsgs rest x.2}
  have hloop : PerfectlyComplete (foldLoop (B := B) R k) (rel k)
      {x | x.1.1.claim.Holds x.2 ∧
        RowsSupportLT 0 (D + k * R.growth) (castMsg (Nat.zero_add c).symm x.2) ∧
        x.1.1.history.length = k ∧
        ∃ m₀, inv x.1.2 m₀ ∧ RowsSupportLT k D m₀ ∧ x.2 = R.foldMsgs x.1.1.history m₀} := by
    unfold foldLoop
    refine PerfectlyComplete.repeatDown (m := .oracle) (T := fun j => FoldStmt R (j + c))
      (B := fun _ => B) (W := fun j => Fin (2 ^ (j + c)) → F)
      (p := fun _ => foldRoundSpec R) k rel ?_ ?_
    · rintro j ⟨s, o⟩ m ⟨hcl, hm, hlen, m₀, hi, hm₀, hfold⟩ obs hobs
      change s.history.length + (j.val + 1) = k at hlen
      have hn := Nat.add_right_comm j.val 1 c
      obtain ⟨hok, pre, ch, hout⟩ := foldRoundOf_outcome (B := B) R j hn s o m obs hobs
      have hstep : D + s.history.length * R.growth + R.growth ≤ 2 ^ c := by
        rw [Nat.add_assoc, ← Nat.succ_mul]
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hD
      refine ⟨hok, ?_⟩
      rw [hout]
      simp only [rel, Set.mem_ofPred_eq, List.length_append, List.length_singleton,
        Nat.succ_mul, ← Nat.add_assoc]
      refine ⟨(hC j).claim pre ch _ _ ((LinearClaim.holds_cast hn s.claim m).mpr hcl),
        (hC j).headroom pre ch (castMsg hn m) _ hstep hm, by omega, m₀, hi, hm₀, ?_⟩
      intro rest
      rw [List.append_assoc, hfold]
      rfl
    · rintro ⟨s, o⟩ m ⟨hcl, hm, hlen, m₀, hi, hm₀, hfold⟩ obs hobs
      simp only [jointRun, withInputOracles, jointRunAux_proverUpdate, liftUnif_pure,
        pure_bind, jointRunAux_finish, mem_support_pure_iff] at hobs
      subst obs
      have hlen' : s.history.length = k := hlen
      refine ⟨rfl, (LinearClaim.holds_cast (Nat.zero_add c) s.claim m).mpr hcl,
        ?_, hlen', m₀, hi, hm₀, ?_⟩
      · rw [← hlen']
        exact hm
      · have heq := hfold []
        rw [List.append_nil, FoldingRound.foldMsgs] at heq
        exact heq.symm
  rintro ⟨s, o⟩ m ⟨hcl, hm, he, hi⟩
  dsimp only at he hm
  apply hloop (s, o) m
  refine ⟨hcl, ?_, ?_, m, hi, hm, ?_⟩ <;> simp [he, hm]

/-- **Perfect completeness of the folding loop with the old word.** The oracle data holds a word
`word` that is the interleaved word of the message, as the previous level committed it. After the
loop, the old word is consistent with the folded message under the challenges of the history. This
is the relation that the read phase assumes. The invariant `inv` on the oracle data passes
through. -/
theorem foldLoop_consistent_perfectlyComplete {B : OracleBundle} (R : FoldingRound F ι c)
    (E : ProductEncoding F c ι) (hC : ∀ j, R.Complete E j) (k D : ℕ)
    (hD : D + k * R.growth ≤ 2 ^ c) (word : B.Data → ι → Fin (2 ^ k) → F) (inv : B.Data → Prop) :
    Choreo.PerfectlyComplete (foldLoop (B := B) R k)
      {x | x.1.1.claim.Holds x.2 ∧ RowsSupportLT k D x.2 ∧ x.1.1.history = [] ∧
        word x.1.2 = E.toEvaluableCode.interleavedWord k x.2 ∧ inv x.1.2}
      {x | x.1.1.claim.Holds x.2 ∧
        RowsSupportLT 0 (D + k * R.growth) (castMsg (Nat.zero_add c).symm x.2) ∧
        x.1.1.history.length = k ∧
        R.Consistent E.dom E.toEvaluableCode x.1.1.history (word x.1.2) x.2 ∧ inv x.1.2} := by
  rintro ⟨s, o⟩ m ⟨hcl, hm, he, hw, hi⟩ obs hobs
  obtain ⟨hok, hclaim, hrows, hlen, m₀, ⟨hword, hinv⟩, hm₀, hfold⟩ :=
    foldLoop_perfectlyComplete (B := B) R E hC k D hD
      (fun d m' => word d = E.toEvaluableCode.interleavedWord k m' ∧ inv d)
      (s, o) m ⟨hcl, hm, he, hw, hi⟩ obs hobs
  refine ⟨hok, hclaim, hrows, hlen, ?_, hinv⟩
  rw [hword, hfold]
  exact R.consistent_interleavedWord E hC _ k D hlen hD m₀ hm₀

end Whir
