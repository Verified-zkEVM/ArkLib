/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: the omitted coefficient is a `Codec` over a field, decoded by division by the
weight of any `Rule`, with the round trip, the zero-weight case and the rounds stated for it
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Sumcheck.lean
-/
module

public import ArkLib.ProofSystem.Sumcheck.InvariantRound
public import ArkLib.ProofSystem.Sumcheck.WeightedRound

/-!
# A codec that omits one coefficient, over a field

`Codec.omitCoeff j` (`Sumcheck/Codec.lean`) sends every coefficient of the round polynomial but
`cⱼ`, and recovers `cⱼ = t − ∑ k ≠ j, c_k w_k` from the claim `t`, where `w_k` is the weight that
the round's rule puts on `c_k`. It is lawful, and it determines the rule, exactly when the weight
`wⱼ` on the omitted coefficient is `1`. Over the Boolean grid `{0, 1}` the weight of `c₀` is `2`,
which is `0` in characteristic two, and no codec of that form can omit `c₀` there.

`Codec.divCoeff j` removes the restriction `wⱼ = 1` over a field. The prover sends the same
`deg` coefficients, and the verifier recovers `cⱼ = (t − ∑ k ≠ j, c_k w_k) / wⱼ`. The codec is
lawful, and it determines the rule, exactly when `wⱼ ≠ 0`
(`Codec.divCoeff_lawful_iff`, `Codec.divCoeff_determines_iff`). So the weight may be any nonzero
field element: `2` on `c₀` of the Boolean rule in characteristic other than two, `α` on `cⱼ` for
`j ≥ 1` under Gruen's rule at `α`, or the weight `∑ (x, w) ∈ dom, w * x ^ j` of any weighted domain
(`Codec.divCoeff_lawful_toRule_iff`). At `wⱼ = 1` the decoded polynomial is that of `omitCoeff j`
(`Codec.divCoeff_decode_eq_omitCoeff`).

At `wⱼ = 0` the field's `x / 0 = 0` keeps the decoder total, and the decoded polynomial has
coefficient `0` at `X ^ j`. Its weighted sum is then `∑ k ≠ j, c_k w_k`, whatever the claim, so
the codec determines the rule at no message that sums to a different claim
(`Codec.divCoeff_not_determines_of_eq_zero`). Completeness fails at every claim and polynomial
whose omitted coefficient is nonzero (`Codec.divCoeff_not_lawful_of_eq_zero`).

Soundness of a round needs nothing of the codec, as long as the round keeps its check. A round with
`divCoeff j` is round-by-round sound at every weight, including the weight zero
(`Summand.roundWith_divCoeff_rbrSoundness`, `WeightedSummand.roundWith_divCoeff_rbrSoundness`,
`InvariantFamily.round_divCoeff_rbrKnowledgeSoundness`). At weight zero the check rejects a claim
that differs from the sent coefficients against their weights
(`Summand.check_roundWith_divCoeff_of_eq_zero`). A claim equal to that weighted sum still passes,
since the decoder drops the omitted coefficient and cannot tell the claims apart. A verifier that
skips the check, as production verifiers do when the codec determines the rule, accepts what the
decoder produces, and at weight zero that can be a polynomial that does not satisfy the rule.

The round with an invariant also transports along the wire. Any knowledge state function of the
round with the literal wire `Codec.coeffs`, between any relations and at any error, gives one for
the round with `divCoeff j`, with the same error and the original extractor read on the decoded
message (`InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport`). It needs no hypothesis
on the weight. It specializes `InvariantFamily.round_rbrKnowledgeSoundness_transport`, which is the
transport of leanVM's `Sumcheck.Wire.transport`.

## Main definitions

* `Sumcheck.Codec.divCoeff`: the codec that omits the coefficient of `X ^ j` and recovers it by
  division by the rule's weight on it.
* `Sumcheck.WeightedDomain.coeffWeight`: the weight of `X ^ j` in the sum over a weighted domain.

## Main statements

* `Sumcheck.Codec.divCoeff_decode_coeff_self`: the coefficient that `divCoeff j` recovers.
* `Sumcheck.Codec.divCoeff_decode_encode`: the round trip, at a nonzero weight.
* `Sumcheck.Codec.divCoeff_lawful_iff`, `Sumcheck.Codec.divCoeff_determines_iff`: both laws hold
  exactly when the weight on the omitted coefficient is nonzero.
* `Sumcheck.Codec.divCoeff_lawful_boolean_iff`, `Sumcheck.Codec.divCoeff_lawful_gruen_iff`: the
  Boolean rule and Gruen's rule.
* `Sumcheck.Summand.roundWith_divCoeff_perfectlyComplete`,
  `Sumcheck.Summand.roundWith_divCoeff_rbrSoundness`,
  `Sumcheck.WeightedSummand.roundWith_divCoeff_perfectlyComplete`,
  `Sumcheck.WeightedSummand.roundWith_divCoeff_rbrSoundness`,
  `Sumcheck.InvariantFamily.round_divCoeff_perfectlyComplete`,
  `Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness`,
  `Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport`: the rounds with
  `divCoeff`.

## References

* The leanVM Sum-check, the source of the decoder that derives the omitted coefficient from the
  running claim.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal
open CPoly CompPoly Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate)

namespace WeightedDomain

variable {F : Type} [CommSemiring F]

/-- **The weight of the coefficient of `X ^ i` in the sum over a domain**:
`∑ (x, w) ∈ dom, w * x ^ i`. -/
def coeffWeight (dom : WeightedDomain F) (i : ℕ) : F :=
  (dom.map fun p => p.2 * p.1 ^ i).sum

/-- The weight of `X ^ j` in the rule of a domain is its weight in the sum over the domain. -/
theorem toRule_coeffWeight [DecidableEq F] {deg : ℕ} (dom : WeightedDomain F)
    (j : Fin (deg + 1)) : dom.toRule.coeffWeight j = dom.coeffWeight j := by
  rw [Rule.coeffWeight, apply_toRule]
  simp only [sum, Impl.Representation.evaluate_monomial, coeffWeight]

end WeightedDomain

namespace Codec

section DivCoeff

variable {F : Type} [Field F] [DecidableEq F] {deg m : ℕ}

/-- **The codec that omits the coefficient of `X ^ j` and recovers it by division.** The prover
sends the other `deg` coefficients, in order. The verifier recovers the omitted coefficient from
the claim `t` and the rule `ρ` as `t` minus the other coefficients against their weights, divided
by the rule's weight on the omitted coefficient (`divCoeff_decode_coeff_self`). This is correct
when that weight is nonzero (`divCoeff_lawful_iff`). At weight `1` it is `omitCoeff j`
(`divCoeff_decode_eq_omitCoeff`). It is reducible, so that its message type unfolds to
`Fin deg → F`. -/
abbrev divCoeff (j : Fin (deg + 1)) : Codec F deg where
  Msg := Fin deg → F
  encode g := Fin.removeNth j fun k => g.val.coeff k
  decode ρ t msg :=
    Message.ofFn (Fin.insertNth j
      ((t - ρ.apply (Message.ofFn (Fin.insertNth j 0 msg))) / ρ.coeffWeight j) msg)

/-- The message of `divCoeff j` lists the coefficients of `g` other than that of `X ^ j`. -/
@[simp]
theorem divCoeff_encode (j : Fin (deg + 1)) (g : Message F deg) (i : Fin deg) :
    (divCoeff j).encode g i = g.val.coeff (j.succAbove i) := by
  rfl

/-- **The coefficient that `divCoeff j` recovers.** The decoded polynomial has the sent
coefficients in the other positions, and `(t − ∑ i, msg i * ρ.coeffWeight (j.succAbove i)) / w`
at `X ^ j`, where `w` is the rule's weight on `X ^ j`. -/
theorem divCoeff_decode (j : Fin (deg + 1)) (ρ : Rule F m) (t : F) (msg : Fin deg → F) :
    (divCoeff j).decode ρ t msg =
      Message.ofFn (Fin.insertNth j
        ((t - ∑ i, msg i * ρ.coeffWeight (j.succAbove i)) / ρ.coeffWeight j) msg) := by
  simp only [Rule.apply_ofFn_insertNth, zero_mul, zero_add]

/-- **`divCoeff j` keeps the sent coefficients**: the decoded polynomial has the coefficient
`msg i` at `X ^ (j.succAbove i)`, whatever the rule and the claim. -/
theorem divCoeff_decode_coeff_succAbove (j : Fin (deg + 1)) (ρ : Rule F m) (t : F)
    (msg : Fin deg → F) (i : Fin deg) :
    ((divCoeff j).decode ρ t msg).val.coeff (j.succAbove i) = msg i := by
  rw [divCoeff_decode, Message.coeff_ofFn_fin, Fin.insertNth_apply_succAbove]

/-- **The coefficient that `divCoeff j` recovers**, at `X ^ j`: the claim minus the sent
coefficients against the rule's weights on them, divided by the rule's weight on `X ^ j`. -/
theorem divCoeff_decode_coeff_self (j : Fin (deg + 1)) (ρ : Rule F m) (t : F)
    (msg : Fin deg → F) :
    ((divCoeff j).decode ρ t msg).val.coeff j =
      (t - ∑ i, msg i * ρ.coeffWeight (j.succAbove i)) / ρ.coeffWeight j := by
  rw [divCoeff_decode, Message.coeff_ofFn_fin, Fin.insertNth_apply_same]

/-- **The rule at a polynomial that `divCoeff j` decodes**, at a nonzero weight, is the claim:
the omitted coefficient makes up the difference. -/
theorem apply_divCoeff_decode_of_ne_zero (j : Fin (deg + 1)) (ρ : Rule F m) (t : F)
    (msg : Fin deg → F) (hw : ρ.coeffWeight j ≠ 0) :
    ρ.apply ((divCoeff j).decode ρ t msg) = t := by
  rw [divCoeff_decode, Rule.apply_ofFn_insertNth, div_mul_cancel₀ _ hw, sub_add_cancel]

/-- **The rule at a polynomial that `divCoeff j` decodes**, at weight zero, is the sum of the
sent coefficients against their weights, whatever the claim: the decoded polynomial has
coefficient `0` at `X ^ j`. -/
theorem apply_divCoeff_decode_of_eq_zero (j : Fin (deg + 1)) (ρ : Rule F m) (t : F)
    (msg : Fin deg → F) (hw : ρ.coeffWeight j = 0) :
    ρ.apply ((divCoeff j).decode ρ t msg) = ∑ i, msg i * ρ.coeffWeight (j.succAbove i) := by
  rw [divCoeff_decode, Rule.apply_ofFn_insertNth, hw, mul_zero, zero_add]

/-- **What `divCoeff j` decodes from an honest message.** At its true claim, the honest message of
`g` decodes to `g` with its coefficient `cⱼ` of `X ^ j` replaced by `cⱼ * w / w`, where `w` is the
rule's weight on that coefficient. At a nonzero weight this is `cⱼ`, the round trip. -/
theorem divCoeff_decode_encode_coeff_self (j : Fin (deg + 1)) (ρ : Rule F m) (g : Message F deg) :
    ((divCoeff j).decode ρ (ρ.apply g) ((divCoeff j).encode g)).val.coeff j =
      g.val.coeff j * ρ.coeffWeight j / ρ.coeffWeight j := by
  rw [divCoeff_decode_coeff_self, Rule.apply_eq_sum_coeff, Fin.sum_univ_succAbove _ j]
  simp only [Fin.removeNth_apply, add_sub_cancel_right]

/-- **The round trip**: at a nonzero weight on `X ^ j`, the honest message of `g` decodes to `g` at
the true claim `ρ.apply g`. -/
theorem divCoeff_decode_encode (j : Fin (deg + 1)) (ρ : Rule F m) (g : Message F deg)
    (hw : ρ.coeffWeight j ≠ 0) :
    (divCoeff j).decode ρ (ρ.apply g) ((divCoeff j).encode g) = g := by
  apply Message.ext_coeff
  rw [Fin.forall_iff_succAbove j]
  constructor
  · rw [divCoeff_decode_encode_coeff_self, mul_div_cancel_right₀ _ hw]
  · intro i
    rw [divCoeff_decode_coeff_succAbove, divCoeff_encode]

/-- **`divCoeff j` is lawful exactly when the rule's weight on the coefficient of `X ^ j` is
nonzero.** The round trip holds at a nonzero weight (`divCoeff_decode_encode`). At weight zero the
honest message of the monomial `X ^ j` decodes to `0`. -/
theorem divCoeff_lawful_iff (j : Fin (deg + 1)) (ρ : Rule F m) :
    (divCoeff j).Lawful ρ ↔ ρ.coeffWeight j ≠ 0 := by
  constructor
  · intro h hw
    have hj := divCoeff_decode_encode_coeff_self j ρ (Message.monomial j)
    rw [h (Message.monomial j), Message.coeff_monomial, Pi.single_eq_same, hw, mul_zero,
      div_zero] at hj
    exact one_ne_zero hj
  · exact fun hw g => divCoeff_decode_encode j ρ g hw

/-- **`divCoeff j` determines the rule exactly when the rule's weight on the coefficient of `X ^ j`
is nonzero.** At a nonzero weight every decoded polynomial satisfies the rule at the claim
(`apply_divCoeff_decode_of_ne_zero`). At weight zero the message `0` at the claim `1` decodes to a
polynomial at which the rule is `0`. -/
theorem divCoeff_determines_iff (j : Fin (deg + 1)) (ρ : Rule F m) :
    (divCoeff j).Determines ρ ↔ ρ.coeffWeight j ≠ 0 := by
  constructor
  · intro h hw
    have h1 := h 1 (0 : Fin deg → F)
    rw [apply_divCoeff_decode_of_eq_zero j ρ _ _ hw] at h1
    simp at h1
  · exact fun hw t msg => apply_divCoeff_decode_of_ne_zero j ρ t msg hw

/-- **At weight zero the codec determines no rule**: some message at some claim decodes to a
polynomial at which the rule is not the claim. A verifier that skips the check accepts it. -/
theorem divCoeff_not_determines_of_eq_zero (j : Fin (deg + 1)) (ρ : Rule F m)
    (hw : ρ.coeffWeight j = 0) : ¬ (divCoeff j).Determines ρ := by
  exact fun h => (divCoeff_determines_iff j ρ).mp h hw

/-- **At weight zero the codec is not lawful**: the honest message of the monomial `X ^ j` decodes
to `0` at its true claim. -/
theorem divCoeff_not_lawful_of_eq_zero (j : Fin (deg + 1)) (ρ : Rule F m)
    (hw : ρ.coeffWeight j = 0) : ¬ (divCoeff j).Lawful ρ := by
  exact fun h => (divCoeff_lawful_iff j ρ).mp h hw

/-- **At weight `1`, `divCoeff j` decodes as `omitCoeff j`**: the division is by `1`. -/
theorem divCoeff_decode_eq_omitCoeff (j : Fin (deg + 1)) (ρ : Rule F m) (t : F)
    (msg : Fin deg → F) (hw : ρ.coeffWeight j = 1) :
    (divCoeff j).decode ρ t msg = (omitCoeff j).decode ρ t msg := by
  rw [divCoeff_decode, hw, div_one, omitCoeff_decode]

/-- **The weight of the Boolean rule on `X ^ j` decides the codec.** The codec `divCoeff j` is
lawful for the Boolean rule, the grid `{0, 1}`, for every `j ≠ 0`, and for `j = 0` exactly when
`2 ≠ 0`, that is, outside characteristic two. -/
theorem divCoeff_lawful_boolean_iff (j : Fin (deg + 1)) :
    (divCoeff j : Codec F deg).Lawful (Rule.grid ![(0 : F), 1]) ↔ j ≠ 0 ∨ (2 : F) ≠ 0 := by
  rw [divCoeff_lawful_iff]
  by_cases hj : j = 0
  · simp [hj, Rule.coeffWeight_boolean_zero]
  · simp [hj, Rule.coeffWeight_boolean_of_ne_zero hj]

/-- **Gruen's rule at `α`**: `divCoeff j` is lawful for it exactly when `j = 0` or `α ≠ 0`. The rule
puts weight `1` on `c₀` and `α` on `cⱼ` for `j ≥ 1`
(`Rule.coeffWeight_gruen_zero`, `Rule.coeffWeight_gruen_of_ne_zero`). -/
theorem divCoeff_lawful_gruen_iff (α : F) (j : Fin (deg + 1)) :
    (divCoeff j : Codec F deg).Lawful (Rule.gruen α) ↔ j = 0 ∨ α ≠ 0 := by
  rw [divCoeff_lawful_iff]
  by_cases hj : j = 0
  · simp [hj, Rule.coeffWeight_gruen_zero]
  · simp [hj, Rule.coeffWeight_gruen_of_ne_zero α hj]

/-- **A weighted domain**: `divCoeff j` is lawful for the rule of the domain exactly when the
weight `∑ (x, w) ∈ dom, w * x ^ j` of `X ^ j` is nonzero. -/
theorem divCoeff_lawful_toRule_iff (dom : WeightedDomain F) (j : Fin (deg + 1)) :
    (divCoeff j : Codec F deg).Lawful dom.toRule ↔ dom.coeffWeight j ≠ 0 := by
  rw [divCoeff_lawful_iff, WeightedDomain.toRule_coeffWeight]

end DivCoeff

end Codec

/-! ### Rounds with `divCoeff` -/

section Rounds

variable {F : Type} [Field F] [DecidableEq F] {deg d : ℕ}

/-- **Perfect completeness of one round with `divCoeff j`**, when the grid rule's weight on the
coefficient of `X ^ j` is nonzero (`Codec.divCoeff_lawful_iff`). -/
theorem Summand.roundWith_divCoeff_perfectlyComplete (S : Summand F deg) (D : Fin d → F)
    (j : Fin (deg + 1)) (hw : (Rule.grid D).coeffWeight j ≠ 0) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.roundWith D (Codec.divCoeff j) k W) (S.relation D inv (k + 1))
      (S.relation D inv k) := by
  exact S.roundWith_perfectlyComplete D (Codec.divCoeff j)
    ((Codec.divCoeff_lawful_iff j _).mpr hw) k inv hinv

/-- **Round-by-round soundness of one round with `divCoeff j`**, at error `deg / |F|`, at every
weight of the rule on `X ^ j`, zero included: the check stays in the round, and soundness needs
nothing of the codec (`Summand.roundWith_rbrSoundness`). -/
theorem Summand.roundWith_divCoeff_rbrSoundness [Fintype F] [SampleableType F] (S : Summand F deg)
    (D : Fin d → F) (j : Fin (deg + 1)) (k : ℕ) :
    (Choreo.oracleVerifier (S.roundWith D (Codec.divCoeff j) k)).rbrSoundness
      (S.language D (k + 1)) (S.language D k)
      ⟨Choreo.uniformDraw (Codec.divCoeff j : Codec F deg).roundProtocolSpec⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact S.roundWith_rbrSoundness D (Codec.divCoeff j) k

/-- **At weight zero the check of a round with `divCoeff j` rejects a claim that the message does
not sum to.** Suppose that the rule's weight on `X ^ j` is `0` and that the sent coefficients
against their weights do not sum to the claim `t`. The decoded polynomial then sums to that other
value (`Codec.apply_divCoeff_decode_of_eq_zero`), and the round's one check is `false` on every
transcript. A verifier that skips the check would accept such a message. When the sent
coefficients do sum to `t`, the check passes whatever the omitted coefficient was, so the check
does not detect a wrong claim in that case. -/
theorem Summand.check_roundWith_divCoeff_of_eq_zero (S : Summand F deg) (D : Fin d → F)
    (j : Fin (deg + 1)) (hw : (Rule.grid D).coeffWeight j = 0) (k : ℕ) (W : Type) (t : F)
    (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) (msg : Fin deg → F) (r : F)
    (ht : ∑ i, msg i * (Rule.grid D).coeffWeight (j.succAbove i) ≠ t) :
    ((S.roundWith D (Codec.divCoeff j) k W (t, x)).eval o ⟨msg, r, ⟨⟩⟩).1 =
      [⟨"sum", false⟩] := by
  have h := Codec.apply_divCoeff_decode_of_eq_zero j (Rule.grid D) t msg hw
  rw [Rule.apply_grid] at h
  rw [eval_roundWith, eval_round, h, decide_eq_false ht]

/-- **Perfect completeness of one weighted round with `divCoeff j`**, when the rule of every
statement puts a nonzero weight on the coefficient of `X ^ j`. -/
theorem WeightedSummand.roundWith_divCoeff_perfectlyComplete (S : WeightedSummand F deg d)
    (j : Fin (deg + 1)) (k : ℕ) (hw : ∀ x : S.Stmt (k + 1), (S.rule x).coeffWeight j ≠ 0)
    {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop)
    (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.roundWith (Codec.divCoeff j) k W) (S.relation inv (k + 1))
      (S.relation inv k) := by
  exact S.roundWith_perfectlyComplete (Codec.divCoeff j) k
    (fun x => (Codec.divCoeff_lawful_iff j _).mpr (hw x)) inv hinv

/-- **Round-by-round soundness of one weighted round with `divCoeff j`**, at error `deg / |F|`, at
every weight of the rule on `X ^ j`, zero included (`WeightedSummand.roundWith_rbrSoundness`). -/
theorem WeightedSummand.roundWith_divCoeff_rbrSoundness [Fintype F] [SampleableType F]
    (S : WeightedSummand F deg d) (j : Fin (deg + 1)) (k : ℕ) :
    (Choreo.oracleVerifier (S.roundWith (Codec.divCoeff j) k)).rbrSoundness
      (S.language (k + 1)) (S.language k)
      ⟨Choreo.uniformDraw (Codec.divCoeff j : Codec F deg).roundProtocolSpec⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact S.roundWith_rbrSoundness (Codec.divCoeff j) k

/-- **Perfect completeness of a round with an invariant and `divCoeff j`**, when the family is
honest and every domain puts a nonzero weight on the coefficient of `X ^ j`. -/
theorem InvariantFamily.round_divCoeff_perfectlyComplete {Stmt : ℕ → Type} {In : OracleBundle}
    {W : Type} (Φ : InvariantFamily F Stmt In W deg) (j : Fin (deg + 1)) {n k : ℕ} (hk : k < n)
    (H : Φ.Honest n) (hw : ∀ x, (Φ.domain k x).coeffWeight j ≠ 0) :
    Choreo.PerfectlyComplete (Φ.round (Codec.divCoeff j) k) (Φ.rel (k + 1)) (Φ.rel k) := by
  exact Φ.round_perfectlyComplete (Codec.divCoeff j) k hk H
    (fun x => (Codec.divCoeff_lawful_toRule_iff _ j).mpr (hw x))

/-- **Round-by-round knowledge soundness of a round with an invariant and `divCoeff j`**, at error
`deg / |F|`, at every weight of the domains on `X ^ j`, zero included: the check stays in the round
(`InvariantFamily.round_rbrKnowledgeSoundness`). -/
theorem InvariantFamily.round_divCoeff_rbrKnowledgeSoundness [Fintype F] [SampleableType F]
    {Stmt : ℕ → Type} {In : OracleBundle} {W : Type} [Subsingleton W]
    (Φ : InvariantFamily F Stmt In W deg) (j : Fin (deg + 1)) {n k : ℕ} (hk : k < n)
    (H : Φ.Consistent n) (S : Φ.Sound n) :
    (Choreo.oracleVerifier (Φ.round (Codec.divCoeff j) k)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ Φ.rel (k + 1)) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel k)
      ⟨Choreo.uniformDraw (Codec.divCoeff j : Codec F deg).roundProtocolSpec⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact Φ.round_rbrKnowledgeSoundness (Codec.divCoeff j) k hk H S

/-- **Transport of knowledge soundness from the literal wire to `divCoeff j`.** If the round with
`Codec.coeffs` is round-by-round knowledge sound between any relations at the error `e` for its
challenge, then so is the round with `divCoeff j`, at the same error and between the same
relations. It needs no hypothesis on the weight of `X ^ j`, on the family or on the prover state,
and its extractor reads the original one on the decoded message
(`InvariantFamily.roundTransportKnowledgeStateFunction_extractAlong`). This is leanVM's
`Sumcheck.Wire.transport`, at the decoder `divCoeff j`. -/
theorem InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport [SampleableType F]
    {Stmt : ℕ → Type} {In : OracleBundle} {W : Type} (Φ : InvariantFamily F Stmt In W deg)
    (j : Fin (deg + 1)) (k : ℕ) {Wit WitOut : Type}
    {relIn : (F × Stmt (k + 1)) × In.Data → Wit → Prop}
    {relOut : OracleVerifier.Output (F × Stmt k) In → WitOut → Prop} {e : ℝ≥0∞}
    (h : (Choreo.oracleVerifier (Φ.round Codec.coeffs k)).rbrKnowledgeSoundnessOfNodes
      relIn (fun _ _ => relOut)
      ⟨Choreo.uniformDraw (Codec.coeffs : Codec F deg).roundProtocolSpec⟩ (fun _ => e)) :
    (Choreo.oracleVerifier (Φ.round (Codec.divCoeff j) k)).rbrKnowledgeSoundnessOfNodes
      relIn (fun _ _ => relOut)
      ⟨Choreo.uniformDraw (Codec.divCoeff j : Codec F deg).roundProtocolSpec⟩ (fun _ => e) := by
  exact Φ.round_rbrKnowledgeSoundness_transport (Codec.divCoeff j) k h

end Rounds

end Sumcheck
