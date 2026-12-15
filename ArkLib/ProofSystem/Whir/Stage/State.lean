/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Whir.FoldingRound

/-!
# Statements, oracles and relations shared by the WHIR stages

The WHIR stages (`ArkLib/ProofSystem/Whir/Stage/`) are small scripts that compose with `run` and
`repeat`. This file holds the data they share. It holds no stage and no protocol.

A committed word of one level has `k` row bits. It is a function `ι → Fin (2 ^ k) → F`, and a
query at a position `x : ι` returns the whole column at `x`, the `2 ^ k` row values there. This is
the shape of `EvaluableCode.interleavedWord`. A stage that reads the word queries one column per
position.

A folding round pairs the claim with the challenges drawn so far, since reading a column of the
old word later needs them. Folding the column of the honest word by the same challenges gives the
value of the folded message at that position when the folding round is complete at every level
(`FoldingRound.Complete`), the history has `k` challenges, the rows of the message are supported
below `D`, and the headroom `D + k * growth ≤ 2 ^ c` holds
(`FoldingRound.consistent_interleavedWord`). Without these conditions the column fold and the
message fold can disagree, as for an affine round on a message with rows above the bound. The
statement of a read stage keeps the challenges, the sampled positions, the symbols the prover
announced and the pending claims.

## Main definitions

* `Whir.wordInterface`, `Whir.wordSlot`: the oracle interface and slot of a word with `k` row
  bits, queried one column at a time.
* `Whir.LinearClaim.cast`, `Whir.castMsg`: the same claim and message with another count of bits.
* `Whir.AllHold`: every claim of a list holds on a message.
* `Whir.FoldStmt R n`: the statement of a folding round and loop, a claim on `n` bits with the
  challenges drawn so far.
* `Whir.FoldingRound.foldList`: a column folded by a list of challenges.
* `Whir.ReadStmt R`: the statement of the read phase of a level.
* `Whir.FoldingRound.Consistent`: a word whose columns fold to the encoding of a message.

## Main statements

* `Whir.LinearClaim.holds_cast`: casting a claim and a message together keeps the claim.
* `Whir.allHold_append`: the claims of two lists that hold together hold as one list.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp

universe u

/-! ## Word oracles -/

/-- The query interface of a word with `k` row bits over the positions `ι`. A query is a position
`x`, and the answer is the column at `x`, the `2 ^ k` row values there. -/
@[reducible]
def wordInterface (F : Type) (ι : Type) (k : ℕ) : OracleInterface (ι → Fin (2 ^ k) → F) :=
  OracleInterface.instFunction

/-- The oracle slot of a word with `k` row bits over the positions `ι`, queried one column at a
time through `wordInterface`. -/
@[reducible]
def wordSlot (F : Type) (ι : Type) (k : ℕ) : OracleSlot :=
  ⟨ι → Fin (2 ^ k) → F, wordInterface F ι k⟩

/-! ## Casting between equal bit counts -/

section Cast

variable {F : Type} {n n' : ℕ}

/-- The same message as a table on `2 ^ n'` entries, for `n = n'`. -/
def castMsg (h : n = n') (m : Fin (2 ^ n) → F) : Fin (2 ^ n') → F :=
  fun i => m (Fin.cast (by rw [h]) i)

/-- Casting along `rfl` changes nothing. -/
@[simp]
theorem castMsg_rfl (m : Fin (2 ^ n) → F) : castMsg rfl m = m := rfl

variable [Field F]

omit [Field F] in
/-- The cast `Whir.castMessageBits` of the data layer is the case
`j + c + 1 = (j + 1) + c` of `castMsg`. -/
omit [Field F] in
theorem castMessageBits_eq_castMsg {c : ℕ} (j : ℕ) (m : Fin (2 ^ (j + c + 1)) → F) :
    castMessageBits j m = castMsg (Nat.add_right_comm j c 1) m := rfl

/-- The same claim on `n'` bits, for `n = n'`. -/
def LinearClaim.cast (h : n = n') (cl : LinearClaim F n) : LinearClaim F n' :=
  h ▸ cl

/-- Casting along `rfl` changes nothing. -/
@[simp]
theorem LinearClaim.cast_rfl (cl : LinearClaim F n) : cl.cast rfl = cl := rfl

/-- A claim holds on a message exactly when its cast holds on the cast message. -/
theorem LinearClaim.holds_cast (h : n = n') (cl : LinearClaim F n) (m : Fin (2 ^ n) → F) :
    (cl.cast h).Holds (castMsg h m) ↔ cl.Holds m := by
  subst h
  exact Iff.rfl

end Cast

/-! ## Lists of claims -/

section Claims

variable {F : Type} [Field F] {n : ℕ}

/-- Every claim of the list holds on the message `m`. -/
def AllHold (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) : Prop :=
  ∀ cl ∈ cls, cl.Holds m

/-- A list of claims that all hold is decidable when equality in `F` is. -/
instance [DecidableEq F] (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) :
    Decidable (AllHold cls m) :=
  inferInstanceAs (Decidable (∀ cl ∈ cls, cl.Holds m))

/-- The claims of two lists hold together exactly when they hold in each list. This is
`List.forall_mem_append`, stated for `AllHold`, which does not unfold under `rw`. -/
theorem allHold_append (cls cls' : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) :
    AllHold (cls ++ cls') m ↔ AllHold cls m ∧ AllHold cls' m :=
  List.forall_mem_append

/-- The claim of weight zero and value zero, which holds on every message. -/
def LinearClaim.zero : LinearClaim F n :=
  ⟨0, 0⟩

/-- The zero claim holds on every message. -/
theorem LinearClaim.zero_holds (m : Fin (2 ^ n) → F) :
    (LinearClaim.zero : LinearClaim F n).Holds m := by
  simp [LinearClaim.zero, LinearClaim.Holds]

/-- The claim at position `i` of a list, or the zero claim past its end. -/
def LinearClaim.nth (cls : List (LinearClaim F n)) (i : ℕ) : LinearClaim F n :=
  cls.getD i LinearClaim.zero

end Claims

/-! ## The statement of a folding round -/

section Fold

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-- The statement of a folding round and of a folding loop: the running claim on `n` bits and the
pairs (pre-challenge, challenge) of the rounds so far, oldest first. The challenges are public.
A stage that reads the old word folds its columns by them. -/
structure FoldStmt (R : FoldingRound F ι c) (n : ℕ) where
  /-- The running claim on the folded message. -/
  claim : LinearClaim F n
  /-- The challenges of the rounds so far, oldest first. -/
  history : List (R.PreChal × R.Chal)

/-- The same statement on `n'` bits, for `n = n'`. -/
def FoldStmt.cast {R : FoldingRound F ι c} {n n' : ℕ} (h : n = n') (s : FoldStmt R n) :
    FoldStmt R n' :=
  ⟨s.claim.cast h, s.history⟩

namespace FoldingRound

variable (R : FoldingRound F ι c)

/-- A column of row values folded by the challenges of a list, oldest first, at the position with
field value `z`. Each challenge folds one row bit, and the result is the value of the one row
left. If the list is longer or shorter than the row bits, the result is junk. An honest transcript
has as many challenges as row bits. -/
def foldList (z : F) : List (R.PreChal × R.Chal) → {n : ℕ} → (Fin (2 ^ n) → F) → F
  | [], n, col => col ⟨0, Nat.two_pow_pos n⟩
  | _ :: _, 0, col => col ⟨0, Nat.two_pow_pos 0⟩
  | p :: hs, _ + 1, col => foldList z hs (R.foldColumn p.1 p.2 z col)

/-- The word `f` is consistent with the message `m` under the challenges `hist`: folding the column
of `f` at every position `x` by `hist`, with `dom x` as the field value of `x`, gives the encoding
of `m` under the evaluable code `C` at `x`. This is the relation between the old word and the
folded message after a folding loop. The code need not be a product encoding. -/
def Consistent (dom : ι → F) (C : EvaluableCode F c ι) (hist : List (R.PreChal × R.Chal))
    {k : ℕ} (f : ι → Fin (2 ^ k) → F) (m : Fin (2 ^ c) → F) : Prop :=
  ∀ x, R.foldList (dom x) hist (f x) = C.enc m x

end FoldingRound

end Fold

/-! ## The statement of the read phase -/

section Read

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-- The statement of the read phase of a level, after the folding loop of the level. It holds the
challenges of the loop, the positions of the old word that the verifier reads, the symbols the
prover announced for them (`none` in systems where the prover announces none) and the pending
claims on the folded message. -/
structure ReadStmt (R : FoldingRound F ι c) where
  /-- The challenges of the folding loop, oldest first. -/
  history : List (R.PreChal × R.Chal)
  /-- The positions of the old word that the verifier reads. -/
  positions : List ι
  /-- The values the prover announced for the folded message at the positions, in order, or `none`
  if the prover announced nothing. -/
  expected : Option (List F)
  /-- The pending claims on the folded message. -/
  claims : List (LinearClaim F c)

end Read

end Whir
