/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Impl.Representation

/-!
# Nodes, rules and codecs for Sum-check rounds

In a round of Sum-check the prover sends a univariate polynomial `g` of degree at most `deg`, and
the verifier checks a linear identity on `g` against the claimed value `t`. Production systems vary
two things in this exchange, and this file names both.

* The *rule* is the identity the verifier checks: a weighted sum of values of `g` at *nodes*,
  `∑ i, weight i * g(node i) = t`. A node is a point of `R` or `∞`, where `g` takes its
  coefficient of `X ^ deg` (`evalNode`). The plain round over the grid `D` checks
  `∑ i, g(D i) = t`, which is `Rule.grid D`.
* The *codec* is how `g` travels. The honest prover sends `C.encode g`. The verifier reads a
  polynomial back with `C.decode ρ t msg`, which may use the rule `ρ` and the claim `t`. The plain
  codec sends `g` itself. A compressed codec omits one coefficient, and the verifier recovers it
  from the claim.

A codec is `Lawful` for a rule when it recovers every polynomial from its honest message and its
true claim. This law suffices for perfect completeness of a round, whose proof applies it only to
honest round polynomials. It is not necessary: a decoder may change a polynomial in a way that
keeps its values at the grid and at every challenge. A codec `Determines` a rule when every
decoded polynomial satisfies the rule at the claim. Then the verifier's check always passes, and a
verifier that skips it accepts the same transcripts. Soundness needs neither law.

The rule is linear in the polynomial. `Rule.apply_eq_sum_coeff` writes it as the sum of the
coefficients against the rule's weights on them (`Rule.coeffWeight`).

`Codec.omitCoeff j` sends every coefficient except the coefficient `cⱼ` of `X ^ j` and recovers
`cⱼ := t − ∑ k ≠ j, c_k w_k`, where `w_k` is the rule's weight on `c_k`. It is lawful, and it
determines the rule, exactly when the rule puts weight `1` on `cⱼ` (`Codec.omitCoeff_lawful_iff`,
`Codec.omitCoeff_determines_iff`). Over the Boolean grid `{0, 1}` this holds for every `j ≥ 1`:
Jolt and WHIR omit `c₁`, and Binius64 omits `c_deg`. The weight on `c₀` is `2`.

The design and the plan of later codecs and rules are in
`docs/design/interaction-rebuild/D21-sumcheck-codecs.md`.

## Main definitions

* `Sumcheck.Relative.Node`: a point of `R`, or `∞`.
* `Sumcheck.Relative.evalNode`: the value of a polynomial at a node.
* `Sumcheck.Relative.Rule`: a weighted sum of values at nodes, with `Rule.apply`, `Rule.grid`
  and `Rule.coeffWeight`.
* `Sumcheck.Relative.Rule.gruen`: Gruen's rule `(1 − α) g(0) + α g(1) = t`.
* `Sumcheck.Relative.Codec`: the message type of a round with its encoder and decoder, and the
  laws `Codec.Lawful` and `Codec.Determines`.
* `Sumcheck.Relative.Codec.plain`: the codec that sends the polynomial itself.
* `Sumcheck.Relative.Codec.omitCoeff`: the codec that omits the coefficient of `X ^ j`.

## Main results

* `Sumcheck.Relative.Rule.apply_grid`: the rule of the grid `D` sums the values at `D`.
* `Sumcheck.Relative.Rule.apply_eq_sum_coeff`: a rule is linear in the coefficients.
* `Sumcheck.Relative.Codec.plain_lawful`: the plain codec is lawful for every rule.
* `Sumcheck.Relative.Rule.coeffWeight_boolean_zero` and
  `Sumcheck.Relative.Rule.coeffWeight_boolean_of_ne_zero`: the Boolean rule's weights.
* `Sumcheck.Relative.Rule.coeffWeight_gruen_zero` and
  `Sumcheck.Relative.Rule.coeffWeight_gruen_of_ne_zero`: Gruen's rule puts weight `1` on `c₀` and
  `α` on `cⱼ` for `j ≥ 1`.
* `Sumcheck.Relative.Codec.omitCoeff_decode`: the coefficient that `omitCoeff j` recovers.
* `Sumcheck.Relative.Codec.omitCoeff_lawful_iff` and
  `Sumcheck.Relative.Codec.omitCoeff_determines_iff`: both laws hold exactly when the rule's
  weight on the omitted coefficient is `1`.
* `Sumcheck.Relative.Codec.omitCoeff_zero_lawful_gruen`,
  `Sumcheck.Relative.Codec.omitCoeff_zero_determines_gruen` and
  `Sumcheck.Relative.Codec.omitCoeff_zero_decode_gruen_coeff_zero`: `omitCoeff 0` is lawful for
  Gruen's rule and determines it, and the verifier recovers `c₀ = t − α (c₁ + ⋯ + c_deg)`.
-/

@[expose] public section

namespace Sumcheck.Relative

open Sumcheck.Impl.Representation (Message evaluate evaluate_ofFn evaluate_monomial)

/-- **A node of a round rule**: a point `x` of `R`, where a polynomial takes its value `g(x)`, or
`∞`, where a polynomial of degree at most `deg` takes its coefficient of `X ^ deg` (`evalNode`).
The constructor is `infty`, since `inf` names the lattice operation in Mathlib. -/
inductive Node (R : Type) where
  /-- The point `x` of `R`. -/
  | pt (x : R)
  /-- The point at infinity. -/
  | infty
  deriving DecidableEq

section Semiring

variable {R : Type} [CommSemiring R] {deg : ℕ}

/-- **The value of `g` at a node**: `g(x)` at the point `x`, and the coefficient of `X ^ deg` at
`∞`. The value at `∞` depends on the degree bound `deg`, not only on the polynomial. -/
def evalNode (g : Message R deg) : Node R → R
  | .pt x => evaluate R deg g x
  | .infty => g.val.coeff deg

/-- At the point `x`, a polynomial takes its value `g(x)`. -/
@[simp]
theorem evalNode_pt (g : Message R deg) (x : R) : evalNode g (.pt x) = evaluate R deg g x :=
  rfl

/-- At `∞`, a polynomial of degree at most `deg` takes its coefficient of `X ^ deg`. -/
@[simp]
theorem evalNode_infty (g : Message R deg) : evalNode g .infty = g.val.coeff deg :=
  rfl

/-- **The value at a node is linear in the coefficients**: the value at `n` of the polynomial with
coefficients `c` is the sum of the coefficients against the values of the monomials at `n`. -/
theorem evalNode_ofFn [DecidableEq R] (c : Fin (deg + 1) → R) (n : Node R) :
    evalNode (Message.ofFn c) n = ∑ j, c j * evalNode (Message.monomial j) n := by
  cases n with
  | pt x => simp [evaluate_ofFn, evaluate_monomial]
  | infty =>
    have hlast (c' : Fin (deg + 1) → R) : (Message.ofFn c').val.coeff deg = c' (Fin.last deg) := by
      rw [Message.coeff_ofFn, dite_eq_left (Nat.lt_succ_self deg)]
      rfl
    simp only [evalNode_infty, Message.monomial, hlast, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Semiring

/-- **A round rule with `m` terms**: the linear identity `∑ i, weight i * g(node i) = t` that the
verifier checks on the round polynomial `g` against the claim `t` (`Rule.apply`). -/
structure Rule (R : Type) (m : ℕ) where
  /-- The node of each term. -/
  node : Fin m → Node R
  /-- The weight of each term. -/
  weight : Fin m → R

namespace Rule

variable {R : Type} [CommSemiring R] {deg m d : ℕ}

/-- **The left side of the rule's identity** at the polynomial `g`:
`∑ i, weight i * g(node i)`. -/
def apply (ρ : Rule R m) (g : Message R deg) : R :=
  ∑ i, ρ.weight i * evalNode g (ρ.node i)

/-- **The rule of the plain round over the grid `D`**: one term for each point `D i`, with
weight `1`. Its identity is `∑ i, g(D i) = t` (`Rule.apply_grid`). -/
def grid (D : Fin d → R) : Rule R d :=
  ⟨fun i => .pt (D i), fun _ => 1⟩

/-- The rule of the grid `D` sums the values of `g` at the points of `D`. -/
@[simp]
theorem apply_grid (D : Fin d → R) (g : Message R deg) :
    (grid D).apply g = ∑ i, evaluate R deg g (D i) := by
  simp [apply, grid]

variable [DecidableEq R]

/-- **The weight the rule puts on the coefficient of `X ^ j`**: the left side of the rule at the
monomial `X ^ j`. The rule is the sum of the coefficients against these weights
(`Rule.apply_eq_sum_coeff`). -/
def coeffWeight (ρ : Rule R m) (j : Fin (deg + 1)) : R :=
  ρ.apply (Message.monomial j)

/-- The weight of the grid rule on the coefficient of `X ^ j` is `∑ i, D i ^ j`, with
`0 ^ 0 = 1`. -/
theorem coeffWeight_grid (D : Fin d → R) (j : Fin (deg + 1)) :
    (grid D).coeffWeight j = ∑ i, D i ^ (j : ℕ) := by
  simp [coeffWeight, evaluate_monomial]

/-- **The weight of the Boolean rule on the constant coefficient is `2`.** The Boolean rule is the
rule of the grid `{0, 1}`, and `0 ^ 0 + 1 ^ 0 = 2`. In characteristic 2 this weight is `0`. -/
theorem coeffWeight_boolean_zero :
    (grid ![(0 : R), 1]).coeffWeight (0 : Fin (deg + 1)) = 2 := by
  rw [coeffWeight_grid]
  simp

/-- **The weight of the Boolean rule on the coefficient of `X ^ j` is `1` for `j ≠ 0`**, since
`0 ^ j + 1 ^ j = 1`. Every codec `omitCoeff j` with `j ≠ 0` is therefore lawful for the Boolean
rule and determines it (`Codec.omitCoeff_lawful_iff`, `Codec.omitCoeff_determines_iff`). -/
theorem coeffWeight_boolean_of_ne_zero {j : Fin (deg + 1)} (hj : j ≠ 0) :
    (grid ![(0 : R), 1]).coeffWeight j = 1 := by
  rw [coeffWeight_grid]
  have hj' : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hj
  simp [zero_pow hj']

/-- **The rule at the polynomial with coefficients `c`** is `∑ j, c j * ρ.coeffWeight j`. -/
theorem apply_ofFn (ρ : Rule R m) (c : Fin (deg + 1) → R) :
    ρ.apply (Message.ofFn c) = ∑ j, c j * ρ.coeffWeight j := by
  simp only [apply, coeffWeight, evalNode_ofFn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **A rule is linear in the coefficients**: at the polynomial `g` with coefficients `c_j`, the
left side of the rule is `∑ j, c_j * ρ.coeffWeight j`, where `j` runs over `0, …, deg`. -/
theorem apply_eq_sum_coeff (ρ : Rule R m) (g : Message R deg) :
    ρ.apply g = ∑ j : Fin (deg + 1), g.val.coeff j * ρ.coeffWeight j := by
  conv_lhs => rw [← Message.ofFn_coeff g]
  exact ρ.apply_ofFn _

/-- **The rule at a polynomial with one coefficient singled out.** At the polynomial whose
coefficient of `X ^ j` is `a` and whose other coefficients are `c`, the left side of the rule is
`a * ρ.coeffWeight j` plus the other coefficients against their weights. -/
theorem apply_ofFn_insertNth (ρ : Rule R m) (j : Fin (deg + 1)) (a : R) (c : Fin deg → R) :
    ρ.apply (Message.ofFn (Fin.insertNth j a c)) =
      a * ρ.coeffWeight j + ∑ i, c i * ρ.coeffWeight (j.succAbove i) := by
  rw [apply_ofFn, Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

end Rule

/-! ### Gruen's rule -/

namespace Rule

variable {R : Type} [CommRing R] {deg : ℕ}

/-- **Gruen's rule at `α`**: the identity `(1 − α) g(0) + α g(1) = t`, with the nodes `0` and `1`
and the weights `1 − α` and `α`. It is the rule of a round of the Gruen summand
`Summand.eqFactored`, where `α` is the round's coordinate of the `eq` point. -/
def gruen (α : R) : Rule R 2 :=
  ⟨![.pt 0, .pt 1], ![1 - α, α]⟩

/-- Gruen's rule at `α` weighs the value at `0` by `1 − α` and the value at `1` by `α`. -/
theorem apply_gruen (α : R) (g : Message R deg) :
    (gruen α).apply g = (1 - α) * evaluate R deg g 0 + α * evaluate R deg g 1 := by
  simp [apply, gruen, Fin.sum_univ_two]

variable [DecidableEq R]

/-- **Gruen's rule puts weight `1` on the constant coefficient**, since
`(1 − α) · 0 ^ 0 + α · 1 ^ 0 = 1`. The codec `Codec.omitCoeff 0` is therefore lawful for Gruen's
rule and determines it (`Codec.omitCoeff_lawful_iff`, `Codec.omitCoeff_determines_iff`). -/
theorem coeffWeight_gruen_zero (α : R) : (gruen α).coeffWeight (0 : Fin (deg + 1)) = 1 := by
  simp [coeffWeight, apply_gruen, evaluate_monomial]

/-- **Gruen's rule puts weight `α` on the coefficient of `X ^ j` for `j ≠ 0`**, since
`(1 − α) · 0 ^ j + α · 1 ^ j = α`. -/
theorem coeffWeight_gruen_of_ne_zero (α : R) {j : Fin (deg + 1)} (hj : j ≠ 0) :
    (gruen α).coeffWeight j = α := by
  have hj' : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hj
  simp [coeffWeight, apply_gruen, evaluate_monomial, zero_pow hj']

end Rule

/-- **A codec for round polynomials of degree at most `deg`**: the type `Msg` of round messages,
the message `encode g` that the honest prover sends for the round polynomial `g`, and the
polynomial `decode ρ t msg` that the verifier reads from the message `msg`. The decoder may use
the rule `ρ` that the verifier checks and the claim `t`. A compressed codec needs both to recover
the coefficient it omits. -/
structure Codec (R : Type) [CommSemiring R] (deg : ℕ) where
  /-- The type of round messages. -/
  Msg : Type
  /-- The honest message for the round polynomial. -/
  encode : Message R deg → Msg
  /-- The polynomial that the verifier reads from a message, given the rule and the claim. -/
  decode {m : ℕ} : Rule R m → R → Msg → Message R deg

namespace Codec

section Semiring

variable {R : Type} [CommSemiring R] {deg m : ℕ}

/-- **The codec is lawful for the rule `ρ`**: it recovers every polynomial `g` from its honest
message and its true claim `ρ.apply g`. This law suffices for perfect completeness of a round
(`Summand.roundWith_perfectlyComplete`), whose proof applies it only to honest round polynomials.
It is not necessary for completeness. -/
def Lawful (C : Codec R deg) (ρ : Rule R m) : Prop :=
  ∀ g, C.decode ρ (ρ.apply g) (C.encode g) = g

/-- **The codec determines the rule `ρ`**: every message decodes, at every claim `t`, to a
polynomial that satisfies the rule at `t`. The verifier's check against `ρ` then always passes,
and a verifier that skips it accepts the same transcripts. -/
def Determines (C : Codec R deg) (ρ : Rule R m) : Prop :=
  ∀ t msg, ρ.apply (C.decode ρ t msg) = t

/-- **The plain codec**: the prover sends the round polynomial itself, and the verifier reads it
back unchanged. The round with this codec is today's round (`Summand.roundWith_plain`). It is
reducible, so that its message type unfolds to `Message R deg` during elaboration and instance
search. -/
abbrev plain : Codec R deg where
  Msg := Message R deg
  encode g := g
  decode _ _ msg := msg

/-- The plain codec sends the round polynomial itself. -/
@[simp]
theorem plain_encode (g : Message R deg) : (plain : Codec R deg).encode g = g :=
  rfl

/-- The plain codec reads the message back as the polynomial, whatever the rule and the claim. -/
@[simp]
theorem plain_decode (ρ : Rule R m) (t : R) (msg : Message R deg) :
    (plain : Codec R deg).decode ρ t msg = msg :=
  rfl

/-- The plain codec is lawful for every rule. -/
theorem plain_lawful (ρ : Rule R m) : (plain : Codec R deg).Lawful ρ :=
  fun _ => rfl

end Semiring

section OmitCoeff

variable {R : Type} [CommRing R] [DecidableEq R] {deg m : ℕ}

/-- **The codec that omits the coefficient of `X ^ j`.** The prover sends the other `deg`
coefficients, in order. The verifier recovers the omitted coefficient from the claim `t` and the
rule `ρ` as `t` minus the other coefficients against their weights (`omitCoeff_decode`). This is
correct when the rule's weight on the omitted coefficient is `1` (`omitCoeff_lawful_iff`). Jolt
and WHIR send Boolean rounds with `omitCoeff 1`, and Binius64 with `omitCoeff deg`. It is
reducible, so that its message type unfolds to `Fin deg → R`. -/
abbrev omitCoeff (j : Fin (deg + 1)) : Codec R deg where
  Msg := Fin deg → R
  encode g := Fin.removeNth j fun k => g.val.coeff k
  decode ρ t msg :=
    Message.ofFn (Fin.insertNth j (t - ρ.apply (Message.ofFn (Fin.insertNth j 0 msg))) msg)

/-- The message of `omitCoeff j` lists the coefficients of `g` other than that of `X ^ j`. -/
@[simp]
theorem omitCoeff_encode (j : Fin (deg + 1)) (g : Message R deg) (i : Fin deg) :
    (omitCoeff j).encode g i = g.val.coeff (j.succAbove i) :=
  rfl

/-- **The coefficient that `omitCoeff j` recovers.** The decoded polynomial has the sent
coefficients in the other positions, and `t − ∑ i, msg i * ρ.coeffWeight (j.succAbove i)` at
`X ^ j`. -/
theorem omitCoeff_decode (j : Fin (deg + 1)) (ρ : Rule R m) (t : R) (msg : Fin deg → R) :
    (omitCoeff j).decode ρ t msg =
      Message.ofFn (Fin.insertNth j (t - ∑ i, msg i * ρ.coeffWeight (j.succAbove i)) msg) := by
  simp only [Rule.apply_ofFn_insertNth, zero_mul, zero_add]

/-- **`omitCoeff j` keeps the sent coefficients**: the decoded polynomial has the coefficient
`msg i` at `X ^ (j.succAbove i)`, whatever the rule and the claim. -/
theorem omitCoeff_decode_coeff_succAbove (j : Fin (deg + 1)) (ρ : Rule R m) (t : R)
    (msg : Fin deg → R) (i : Fin deg) :
    ((omitCoeff j).decode ρ t msg).val.coeff (j.succAbove i) = msg i := by
  rw [omitCoeff_decode, Message.coeff_ofFn_fin, Fin.insertNth_apply_succAbove]

/-- **The coefficient that `omitCoeff j` recovers**, at `X ^ j`: the claim minus the sent
coefficients against the rule's weights on them. -/
theorem omitCoeff_decode_coeff_self (j : Fin (deg + 1)) (ρ : Rule R m) (t : R)
    (msg : Fin deg → R) :
    ((omitCoeff j).decode ρ t msg).val.coeff j =
      t - ∑ i, msg i * ρ.coeffWeight (j.succAbove i) := by
  rw [omitCoeff_decode, Message.coeff_ofFn_fin, Fin.insertNth_apply_same]

/-- **The rule at a polynomial that `omitCoeff j` decodes.** With `S` the sent coefficients
against their weights, the left side of the rule is `(t − S) * w + S`, where `w` is the rule's
weight on the omitted coefficient. -/
theorem apply_omitCoeff_decode (j : Fin (deg + 1)) (ρ : Rule R m) (t : R) (msg : Fin deg → R) :
    ρ.apply ((omitCoeff j).decode ρ t msg) =
      (t - ∑ i, msg i * ρ.coeffWeight (j.succAbove i)) * ρ.coeffWeight j +
        ∑ i, msg i * ρ.coeffWeight (j.succAbove i) := by
  rw [omitCoeff_decode, Rule.apply_ofFn_insertNth]

/-- **`omitCoeff j` determines the rule exactly when the rule's weight on the coefficient of
`X ^ j` is `1`.** Then every decoded polynomial satisfies the rule at the claim. Conversely, the
message `0` at the claim `1` decodes to `X ^ j`, at which the rule is `w`. -/
theorem omitCoeff_determines_iff (j : Fin (deg + 1)) (ρ : Rule R m) :
    (omitCoeff j).Determines ρ ↔ ρ.coeffWeight j = 1 := by
  constructor
  · intro h
    have h1 := h 1 (0 : Fin deg → R)
    rw [apply_omitCoeff_decode] at h1
    simpa using h1
  · intro hw t (msg : Fin deg → R)
    rw [apply_omitCoeff_decode, hw]
    ring

/-- **What `omitCoeff j` decodes from an honest message.** At its true claim, the honest message
of `g` decodes to `g` with its coefficient `cⱼ` of `X ^ j` replaced by `cⱼ * w`, where `w` is the
rule's weight on that coefficient. -/
theorem omitCoeff_decode_encode (j : Fin (deg + 1)) (ρ : Rule R m) (g : Message R deg) :
    (omitCoeff j).decode ρ (ρ.apply g) ((omitCoeff j).encode g) =
      Message.ofFn (Fin.insertNth j (g.val.coeff j * ρ.coeffWeight j)
        (Fin.removeNth j fun k => g.val.coeff k)) := by
  rw [omitCoeff_decode, Rule.apply_eq_sum_coeff, Fin.sum_univ_succAbove _ j]
  simp only [Fin.removeNth_apply, add_sub_cancel_right]

/-- **`omitCoeff j` is lawful exactly when the rule's weight on the coefficient of `X ^ j` is
`1`.** By `omitCoeff_decode_encode`, the honest message of `g` decodes to `g` with its coefficient
`cⱼ` of `X ^ j` replaced by `cⱼ * w`, where `w` is that weight. At the monomial `X ^ j` this gives
`w = 1`. -/
theorem omitCoeff_lawful_iff (j : Fin (deg + 1)) (ρ : Rule R m) :
    (omitCoeff j).Lawful ρ ↔ ρ.coeffWeight j = 1 := by
  constructor
  · intro h
    have hj := congrArg (fun g : Message R deg => g.val.coeff j)
      ((omitCoeff_decode_encode j ρ _).symm.trans (h (Message.monomial j)))
    simpa only [Message.coeff_ofFn_fin, Fin.insertNth_apply_same, Message.coeff_monomial,
      Pi.single_eq_same, one_mul] using hj
  · intro hw g
    rw [omitCoeff_decode_encode, hw, mul_one]
    conv_rhs => rw [← Message.ofFn_coeff g]
    exact congrArg Message.ofFn
      (Fin.insertNth_self_removeNth j fun k : Fin (deg + 1) => g.val.coeff k)

/-- **`omitCoeff 0` is lawful for Gruen's rule**: the rule puts weight `1` on the constant
coefficient (`Rule.coeffWeight_gruen_zero`, `omitCoeff_lawful_iff`). -/
theorem omitCoeff_zero_lawful_gruen (α : R) : (omitCoeff 0 : Codec R deg).Lawful (Rule.gruen α) :=
  (omitCoeff_lawful_iff 0 _).mpr (Rule.coeffWeight_gruen_zero α)

/-- **`omitCoeff 0` determines Gruen's rule**: every decoded polynomial satisfies the rule at the
claim, and a verifier that skips the round's check accepts the same transcripts
(`omitCoeff_determines_iff`). -/
theorem omitCoeff_zero_determines_gruen (α : R) :
    (omitCoeff 0 : Codec R deg).Determines (Rule.gruen α) :=
  (omitCoeff_determines_iff 0 _).mpr (Rule.coeffWeight_gruen_zero α)

/-- **The constant coefficient that `omitCoeff 0` recovers under Gruen's rule**: from the claim
`t` and the sent coefficients `c₁, …, c_deg`, it is `c₀ = t − α (c₁ + ⋯ + c_deg)`. -/
theorem omitCoeff_zero_decode_gruen_coeff_zero (α t : R) (msg : Fin deg → R) :
    ((omitCoeff 0 : Codec R deg).decode (Rule.gruen α) t msg).val.coeff 0 =
      t - α * ∑ i, msg i := by
  have h := omitCoeff_decode_coeff_self (0 : Fin (deg + 1)) (Rule.gruen α) t msg
  rw [Fin.val_zero] at h
  rw [h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.succAbove_zero, Rule.coeffWeight_gruen_of_ne_zero α (Fin.succ_ne_zero i), mul_comm]

end OmitCoeff

end Codec

end Sumcheck.Relative
