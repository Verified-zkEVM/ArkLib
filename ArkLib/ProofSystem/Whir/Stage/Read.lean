/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Whir.Stage.State

/-!
# The read stages of WHIR

After a folding loop, the verifier reads columns of the old word and turns them into claims on the
folded message. The old word is the interleaved word with `k` row bits that the previous level
committed. A column read at the position `x` holds the `2 ^ k` row values at `x`. If the folding
round is complete at every level (`FoldingRound.Complete`), the history has `k` challenges, the
rows of the message are supported below `D`, and the headroom `D + k * growth ≤ 2 ^ c` holds,
then folding the column by the challenges of the loop gives the value at `x` of the encoding of
the folded message (`FoldingRound.consistent_interleavedWord`). The folded column is then the value
of the claim whose weight is the column weight of the code at `x`. Without these conditions the
two folds can disagree, as for an affine round on a message with rows above the bound.

* `reply C` lets the prover announce these values, the expected symbols, before the verifier
  reads. A system such as Ligerito announces them and checks them against the old word.
* `readColumns R dom C k M` checks that the statement has one challenge per row bit of the old
  word, queries the word that the map `M` selects from the input oracles at the positions, folds
  each column by the challenges, adds a claim for each, and checks the announced symbols if there
  are any. It passes every input oracle through, so the word that the
  previous stage committed stays available. `readColumnsWord R dom C k` is the case where the old
  word is the only oracle.

The positions are on the domain `ι` of the old word, the query domain. The next commitment has its
own domain, which these stages never mention.

## Main definitions

* `Whir.replySpec`, `Whir.reply C`: the prover announces the values of its message at the
  positions.
* `Whir.readSpec`, `Whir.readColumns R dom C k M`, `Whir.readColumnsWord R dom C k`: the verifier
  reads and folds the columns of the old word, with all input oracles kept.
* `Whir.readValues`, `Whir.readClaims`: the folded values and their claims.
* `Whir.AnnouncedOk`: the announced symbols, if any, are the folded values.
* `Whir.ReadOk`: the honest read relation. The old word is consistent with the message, the
  pending claims hold, and the announced symbols, if any, are the encodings of the message.
* `Whir.checkAnnounced`, `Whir.announcedChecks`: the check of the announced symbols, which the
  verifier makes only if the prover announced symbols.

## Main statements

* `Whir.eval_reply`, `Whir.eval_readColumns`: the checks and outputs of the stages.
* `Whir.eval_checkAnnounced`, `Whir.announcedChecks_all_holds`: the check of the announced symbols
  logs `announcedChecks`, which pass exactly when `AnnouncedOk` holds.
* `Whir.reply_perfectlyComplete`: the announced symbols are the encodings of the message.
* `Whir.readColumns_perfectlyComplete`: if the old word folds to the encoding of the message, the
  read checks pass and the new claims hold on the message. The position map and the evaluable code
  are arbitrary, so the theorem covers linear codes that are not product encodings.
  `Whir.readColumnsWord_perfectlyComplete` is the case of one oracle.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Novakovic, A. and Angeris, G., *Ligerito: A Small and Concretely Fast Polynomial Commitment
    Scheme*][Ligerito]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-! ## The announced symbols -/

/-- **The protocol spec of `reply`**: the prover sends the list of expected symbols. -/
abbrev replySpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message (List F) fun _ => OracleProtocolSpec.done

/-- **The reply stage.** For the positions `pos`, the prover announces the value of the encoding of
its message at each position, in order. The positions pass through, and the announced symbols join
them in the output. The prover's message stays its state. -/
def reply {B : OracleBundle} (C : EvaluableCode F c ι) :
    Choreo.OracleScript (List ι) B (List ι × List F) B (replySpec F)
      (Fin (2 ^ c) → F) (Fin (2 ^ c) → F) :=
  protocol
    input pos, oracles o, witness m
    prover sends syms : List F := pos.map (C.enc m)
    output (pos, syms), oracles o

/-- On the symbols `syms`, `reply` makes no check and outputs the positions with the symbols. -/
@[simp]
theorem eval_reply {B : OracleBundle} (C : EvaluableCode F c ι) (pos : List ι) (o : B.Data)
    (syms : List F) :
    (reply (B := B) C pos).eval o ⟨syms, ⟨⟩⟩ = ([], (pos, syms), o) :=
  rfl

/-- **Perfect completeness of `reply`.** The announced symbols are the encodings of the message at
the positions. -/
theorem reply_perfectlyComplete {B : OracleBundle} (C : EvaluableCode F c ι)
    (inv : List ι → B.Data → (Fin (2 ^ c) → F) → Prop) :
    Choreo.PerfectlyComplete (reply (B := B) C) {x | inv x.1.1 x.1.2 x.2}
      {x | inv x.1.1.1 x.1.2 x.2 ∧ x.1.1.2 = x.1.1.1.map (C.enc x.2)} := by
  rintro ⟨pos, o⟩ m hin obs hobs
  simp only [jointRun, reply, withInputOracles, jointRunAux_send, liftUnif_pure,
    pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_pure_iff] at hobs
  subst obs
  exact ⟨rfl, hin, rfl⟩

/-! ## Reading the old word -/

/-- The values of the folded message that the columns `col` give: each column is folded by the
challenges of the statement, at the field value `dom x` of its position `x`. -/
def readValues {R : FoldingRound F ι c} (dom : ι → F) {k : ℕ} (st : ReadStmt R)
    (col : Fin st.positions.length → Fin (2 ^ k) → F) : List F :=
  List.ofFn fun i => R.foldList (dom (st.positions.get i)) st.history (col i)

/-- The claims that the folded columns give: at the position `x` the claim has the weight of the
column at `x` and the folded value. -/
def readClaims {R : FoldingRound F ι c} (C : EvaluableCode F c ι) (st : ReadStmt R)
    (vals : List F) : List (LinearClaim F c) :=
  (st.positions.zip vals).map fun p => ⟨C.colWeight p.1, p.2⟩

/-- **The announced symbols match the folded values.** If the prover announced nothing (`none`),
there is nothing to match. If it announced `syms`, they must be the folded values `vals`. -/
def AnnouncedOk {F : Type} (expected : Option (List F)) (vals : List F) : Prop :=
  match expected with
  | none => True
  | some syms => syms = vals

/-- Whether the announced symbols match the folded values is decidable. -/
instance {F : Type} [DecidableEq F] (expected : Option (List F)) (vals : List F) :
    Decidable (AnnouncedOk expected vals) := by
  unfold AnnouncedOk
  split <;> infer_instance

/-- **The check of the announced symbols.** If the prover announced nothing (`none`), the verifier
makes no check. If it announced `syms`, the verifier checks that they are the folded values
`vals`. -/
def checkAnnounced {F : Type} [DecidableEq F] {s : OracleScope} (expected : Option (List F))
    (vals : List F) : VerifierComp s Unit :=
  match expected with
  | none => pure ()
  | some syms => VerifierComp.check "expected symbols" (decide (syms = vals))

/-- The checks that `checkAnnounced` logs: none if the prover announced nothing, and otherwise the
check "expected symbols" that the announced symbols are the folded values `vals`. -/
def announcedChecks {F : Type} [DecidableEq F] (expected : Option (List F)) (vals : List F) :
    List VerifierCheck :=
  match expected with
  | none => []
  | some syms => [⟨"expected symbols", decide (syms = vals)⟩]

/-- `checkAnnounced` logs the checks `announcedChecks` and returns `()`. -/
@[simp]
theorem eval_checkAnnounced {F : Type} [DecidableEq F] {s : OracleScope} (d : s.bundle.Data)
    (expected : Option (List F)) (vals : List F) :
    (checkAnnounced (s := s) expected vals).eval d = (announcedChecks expected vals, ()) := by
  cases expected <;> rfl

/-- **The checks of the announced symbols pass exactly when the symbols match the folded
values.** -/
theorem announcedChecks_all_holds {F : Type} [DecidableEq F] (expected : Option (List F))
    (vals : List F) :
    (announcedChecks expected vals).all VerifierCheck.holds =
      decide (AnnouncedOk expected vals) := by
  cases expected <;> simp [announcedChecks, AnnouncedOk]

/-- **The protocol spec of `readColumns`**: the verifier only queries, so nothing is sent. -/
abbrev readSpec : OracleProtocolSpec :=
  OracleProtocolSpec.done

/-- **The read stage.** The verifier first checks that the statement has `k` challenges, one for
each of the `k` row bits of the old word: with another number, folding a column gives a junk value
(`FoldingRound.foldList`). It then queries the old word at every position of the statement, in
order. The old word is the oracle that the map `M` selects from the input
oracles `B`. It folds each column by the challenges of the folding loop, with `dom x` as the field
value of the position `x`. If the prover announced symbols, the verifier checks that they equal the
folded values (`checkAnnounced`). If it announced none, there is no such check. The
folded values give one claim each, with the column weight of the code at the position, and the
claims join the pending claims. All input oracles pass through, so a later stage can query the
other oracles of `B`, such as the word that the previous stage committed. -/
def readColumns [DecidableEq F] {B : OracleBundle} {W : Type} (R : FoldingRound F ι c)
    (dom : ι → F) (C : EvaluableCode F c ι) (k : ℕ)
    (M : OracleMap B (wordSlot F ι k).bundle) :
    Choreo.OracleScript (ReadStmt R) B (ReadStmt R) B readSpec W W :=
  protocol
    input st, oracles f
    verifier checks "history length" : st.history.length = k
    verifier runs col := VerifierComp.ofFn st.positions.length fun i =>
      VerifierComp.query (M.comp f) (st.positions.get i)
    verifier runs _ := checkAnnounced st.expected (readValues dom st col)
    output ⟨st.history, st.positions, st.expected,
      st.claims ++ readClaims C st (readValues dom st col)⟩, oracles f

/-- **The read stage on one word.** The input oracle is the old word itself, and `readColumns` has
the identity map. -/
abbrev readColumnsWord [DecidableEq F] {W : Type} (R : FoldingRound F ι c) (dom : ι → F)
    (C : EvaluableCode F c ι) (k : ℕ) :
    Choreo.OracleScript (ReadStmt R) (wordSlot F ι k).bundle (ReadStmt R)
      (wordSlot F ι k).bundle readSpec W W :=
  readColumns R dom C k (OracleMap.id _)

/-- On the answers of the old word that `M` selects from the oracle data `o`, `readColumns` makes
the check of the history length and the checks `announcedChecks` of the announced symbols, and
outputs the statement with the claims of the folded columns. It forwards the oracle data. -/
@[simp]
theorem eval_readColumns [DecidableEq F] {B : OracleBundle} {W : Type} (R : FoldingRound F ι c)
    (dom : ι → F) (C : EvaluableCode F c ι) (k : ℕ) (M : OracleMap B (wordSlot F ι k).bundle)
    (st : ReadStmt R) (o : B.Data) :
    (readColumns (W := W) R dom C k M st).eval o ⟨⟩ =
      (⟨"history length", decide (st.history.length = k)⟩ ::
        announcedChecks st.expected (readValues dom st fun i => M.f o (st.positions.get i)),
        ⟨st.history, st.positions, st.expected, st.claims ++
          readClaims C st (readValues dom st fun i => M.f o (st.positions.get i))⟩, o) := by
  simp only [readColumns, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl]
  simp only [VerifierComp.eval_check, VerifierComp.eval_query, VerifierComp.eval_monadPure,
    eval_checkAnnounced, List.nil_append, List.append_nil]
  rfl

/-- **The honest read relation.** The statement has one challenge for each of the `k` row bits, the
old word `f` has the columns that fold to the encoding of the message `m` under these challenges
(`FoldingRound.Consistent`), the pending claims hold on `m`, and the announced symbols, if any,
are the encodings of `m` at the positions. -/
def ReadOk (R : FoldingRound F ι c) (dom : ι → F) (C : EvaluableCode F c ι) {k : ℕ}
    (st : ReadStmt R) (f : ι → Fin (2 ^ k) → F) (m : Fin (2 ^ c) → F) : Prop :=
  st.history.length = k ∧ R.Consistent dom C st.history f m ∧ AllHold st.claims m ∧
    ∀ syms, st.expected = some syms → syms = st.positions.map (C.enc m)

/-- **Perfect completeness of `readColumns`.** If the old word that `M` selects is consistent with
the message and the pending claims and announced symbols are the honest ones, then every check
passes and the extended list of claims holds on the message. The history, positions and
announced symbols stay fixed. Each position contributes one claim. -/
theorem readColumns_perfectlyComplete [DecidableEq F] {B : OracleBundle} (R : FoldingRound F ι c)
    (dom : ι → F) (C : EvaluableCode F c ι) (k : ℕ) (M : OracleMap B (wordSlot F ι k).bundle)
    (inv : ReadStmt R → B.Data → (Fin (2 ^ c) → F) → Prop) :
    Choreo.PerfectlyComplete
      (readColumns (W := Fin (2 ^ c) → F) R dom C k M)
      {x | ReadOk R dom C x.1.1 (M.f x.1.2) x.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | AllHold x.1.1.claims x.2 ∧ ∃ st, inv st x.1.2 x.2 ∧
        x.1.1.claims.length = st.claims.length + st.positions.length ∧
        x.1.1.history = st.history ∧ x.1.1.positions = st.positions ∧
        x.1.1.expected = st.expected} := by
  rintro ⟨st, o⟩ m ⟨⟨hlen, hfold, hcls, hann⟩, hi⟩ obs hobs
  have hvals : readValues dom st (fun i => M.f o (st.positions.get i)) =
      st.positions.map (C.enc m) := by
    unfold readValues
    simp_rw [show ∀ x, R.foldList (dom x) st.history (M.f o x) = C.enc m x
      from hfold]
    exact List.ofFn_getElem_eq_map _ _
  have hok : AnnouncedOk st.expected (st.positions.map (C.enc m)) := by
    cases he : st.expected with
    | none => trivial
    | some syms => exact hann syms he
  have hall : (announcedChecks st.expected (st.positions.map (C.enc m))).all
      VerifierCheck.holds = true := by
    rw [announcedChecks_all_holds, decide_eq_true hok]
  have heval := eval_readColumns (W := Fin (2 ^ c) → F) R dom C k M st o
  rw [hvals, decide_eq_true hlen] at heval
  simp only [readColumns, withInputOracles, Choreo.eval, Prod.mk.injEq] at heval
  obtain ⟨hchecks, hout, -⟩ := heval
  simp only [jointRun, readColumns, withInputOracles, jointRunAux_finish,
    mem_support_pure_iff] at hobs
  subst obs
  rw [hchecks, hout]
  refine ⟨?_, (allHold_append _ _ _).mpr ⟨hcls, ?_⟩, st, hi, ?_, rfl, rfl, rfl⟩
  · rw [List.all_cons, hall]
    rfl
  · unfold readClaims
    rw [← List.map_prod_left_eq_zip, List.map_map]
    intro cl hcl
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hcl
    rfl
  · simp [readClaims]

/-- **Perfect completeness of `readColumnsWord`**: `readColumns_perfectlyComplete` with the identity
map, for an invariant `inv` on the input statement, old word and message. -/
theorem readColumnsWord_perfectlyComplete [DecidableEq F] (R : FoldingRound F ι c)
    (dom : ι → F) (C : EvaluableCode F c ι) (k : ℕ)
    (inv : ReadStmt R → (ι → Fin (2 ^ k) → F) → (Fin (2 ^ c) → F) → Prop) :
    Choreo.PerfectlyComplete
      (readColumnsWord (W := Fin (2 ^ c) → F) R dom C k)
      {x | ReadOk R dom C x.1.1 x.1.2 x.2 ∧ inv x.1.1 x.1.2 x.2}
      {x | AllHold x.1.1.claims x.2 ∧ ∃ st, inv st x.1.2 x.2 ∧
        x.1.1.claims.length = st.claims.length + st.positions.length ∧
        x.1.1.history = st.history ∧ x.1.1.positions = st.positions ∧
        x.1.1.expected = st.expected} :=
  readColumns_perfectlyComplete R dom C k (OracleMap.id _) inv

end Whir
