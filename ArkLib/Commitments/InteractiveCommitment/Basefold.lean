/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.ClaimByClaimOpening
public import ArkLib.Interactive.BCS.General.CommitFirstOracle
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Completeness
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge

/-!
# Binary Basefold as an interactive commitment

This file turns the evaluation IOP of Binary Basefold ([DP24], Construction 4.12) into an
interactive commitment to multilinear polynomials, read through evaluation queries. The committer
sends the codeword `encode β t` of the witness `t` as one oracle message, with no challenge. To
open claims `t(r₁) = a₁, …, t(rₙ) = aₙ`, the prover and the verifier run `basefold` once for each
claim, in order, on the committed word. An empty list of claims still runs `basefold` once, on the
true value at the point `0`, so that even an empty batch requires a proof of proximity to a
codeword, with the usual opening error.

The commitment relation says that the word is close to the encoding of `t` (`CloseToCommitment`).
Binding never fails: a word is close to the encoding of at most one polynomial
(`closeToCommitment_unique`). Round-by-round knowledge soundness of `basefold`
(`basefold_rbrKnowledgeSoundness`) makes the commitment round-by-round secure, and perfect
completeness of `basefold` (`basefold_perfectlyComplete`) makes it correct with error zero.

The security theorem states knowledge soundness: an extractor exists. It does not give an efficient
or executable extractor. The extractor that it inherits decodes the committed word with the
noncomputable `decodeCommitment`.

## Main definitions

* `evaluationInterface L ℓ`: multilinear polynomials in `ℓ` variables, queried by evaluation at a
  point of `L^ℓ`. It is the interface of Sum-check's input oracle `Sumcheck.input L 1 ℓ`.
* `basefoldClaimOpening β R γ`: the opening of one claim `t(r) = a`, a run of `basefold β R γ` on
  the input `(a, r)` and the committed word.
* `basefoldCommitment β R γ`: the interactive commitment.
* `basefoldRelation β R γ 𝔽q β' hrate`: the commitment relation. A checkpoint commits to `t` when
  its word is close to `encode β t`.
* `basefoldOpeningError β R γ`: the round-by-round error of the opening. At the challenges of each
  run of `basefold` it is `basefoldKnowledgeError`.

## Main statements

* `basefoldCommitment_rbrSecure`: the commitment is round-by-round secure, with zero binding
  error and the opening error `basefoldOpeningError`.
* `basefoldCommitment_correct`: the commitment is correct with error zero.
* `compileWithBasefold_rbrKnowledgeSoundness`: if a source oracle verifier whose first oracle
  message is a multilinear polynomial read through evaluations is round-by-round knowledge sound,
  so is the verifier that the general BCS compiler produces when it commits that message with
  Basefold.

## Implementation notes

* **Claims one at a time.** `basefold` opens one evaluation claim. `ClaimOpening.toBatchOpening`
  runs it once per claim, and `InteractiveCommitment.ofEncoding` packages the commit phase and the
  opening. Each run reads the committed word, and the verifier keeps it for the next run.
* **The committed word.** The commit phase sends one word `L → L`, as the oracle
  `historySlot L 0` that `basefold` reads. Its data is a family of one word, indexed by `Fin 1`.
* **Hypotheses.** Soundness needs the hypotheses of `basefold_rbrKnowledgeSoundness`: a basis
  `β` that agrees below `d` with a family `β'` that is linearly independent over a field `𝔽q`
  with two elements, `β' 0 = 1`, `ϑ, R ≥ 1` and `ϑ (k + 1) + R < d`. Correctness needs those of
  `basefold_perfectlyComplete`: characteristic `2` and `Wⱼ(βⱼ) ≠ 0` for `j < ϑ (k + 1)`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]
* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.BCS.General OracleComp OracleSpec
open Sumcheck (Input)
open Fri (historySlot)
open scoped ENNReal

variable {L : Type} [Field L] [DecidableEq L]

/-! ### The interface and the commitment -/

variable (L) in
/-- **Multilinear polynomials read through evaluations.** A query to a multilinear polynomial `t`
in `ℓ` variables is a point `r : L^ℓ`, and the answer is `t(r)`. This is the interface of
Sum-check's input oracle `Sumcheck.input L 1 ℓ`, so a source protocol that starts with that oracle
commits it with this interface. -/
@[reducible]
def evaluationInterface (ℓ : ℕ) : OracleInterface (Input L 1 ℓ) :=
  (Sumcheck.input L 1 ℓ).toInterface

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}
variable (β : ℕ → L) {ϑ k : ℕ} (R γ : ℕ)

/-- The oracles that an opening of the Basefold commitment reads: the committed word, as the
oracle `historySlot L 0`. -/
abbrev basefoldOracles (L : Type) : OracleBundle :=
  encodingBundle (historySlot L 0).X (historySlot L 0).I

/-- **The opening of one evaluation claim** `t(r) = a`: a run of `basefold β R γ` on the input
`(a, r)` and the committed word. The honest prover knows `t` and computes the word as
`encode β t`. The verifier passes through no other oracle. -/
def basefoldClaimOpening :
    ClaimOpening ambient (basefoldOracles L) (Input L 1 (ϑ * (k + 1)))
      (evaluationInterface L (ϑ * (k + 1))) where
  spec _ _ := basefoldProtocolSpec L ϑ k R γ
  prover t r a :=
    scriptOpenProver (fun _ : PUnit => basefold β (ϑ := ϑ) (k := k) R γ (a, r))
      (fun _ => encode β t) t
  verifier r a :=
    (scriptOpenVerifier (fun _ : PUnit => basefold β (ϑ := ϑ) (k := k) R γ (a, r))).passThrough
      OracleBundle.empty

/-- **Binary Basefold as an interactive commitment** to multilinear polynomials in `ϑ (k + 1)`
variables. The committer sends the codeword `encode β t` as one oracle message, with no
challenge. The opening runs `basefold β R γ` once for each claim, in order, and once on the value
at the point `0` when there is no claim. -/
def basefoldCommitment :
    InteractiveCommitment ambient (Input L 1 (ϑ * (k + 1)))
      (evaluationInterface L (ϑ * (k + 1))) :=
  InteractiveCommitment.ofEncoding (historySlot L 0).X (historySlot L 0).I
    (fun t _ => encode β t) ((basefoldClaimOpening β R γ).toBatchOpening fun _ => 0)

/-! ### Round-by-round security -/

section Security

variable [Fintype L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] [NeZero ϑ] [NeZero R] (hrate : ϑ * (k + 1) + R < d)

/-- **The commitment relation of Basefold.** A checkpoint commits to the multilinear polynomial
`t` when its committed word is close to the codeword `encode β t` (`CloseToCommitment`). Binding
never fails. -/
def basefoldRelation :
    CommitmentRelation (basefoldCommitment (ambient := []ₒ) β (ϑ := ϑ) (k := k) R γ).Checkpoint
      (Input L 1 (ϑ * (k + 1))) :=
  InteractiveCommitment.encodingRelation (encode := fun t _ => encode β t) _
    fun w t => CloseToCommitment 𝔽q β' hrate β (w 0) t

/-- **The round-by-round error of the Basefold opening.** For the claims `c`, it is the error
`basefoldKnowledgeError L ϑ k R γ` at the challenges of each run of `basefold`: the round error
`2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` at each challenge of block `b`, and
`(1/2 + 1/(2 · 2^R))^γ` at the query points, with `ℓ = ϑ (k + 1)`. -/
noncomputable def basefoldOpeningError
    (c : Interactive.BCS.Claim (evaluationInterface L (ϑ * (k + 1)))) :
    ChallengeNode oracleRoles
      (((basefoldClaimOpening (ambient := []ₒ) β R γ).toBatchOpening fun _ => 0).spec c) →
        ℝ≥0∞ :=
  ClaimOpening.claimsError (basefoldClaimOpening β R γ) (fun _ => 0)
    (fun _ _ => basefoldKnowledgeError L ϑ k R γ) c.1 c.2

/-- **Round-by-round knowledge soundness of one Basefold opening.** At every uniform draw, the
verifier of the claim `t(r) = a` is round-by-round knowledge sound with the error
`basefoldKnowledgeError`, from the relation that asks the committed word to be close to the
codeword of the witness `t` and asks `t(r) = a`. -/
theorem basefoldClaimOpening_rbrKnowledgeSoundnessUsing (hbasis : ∀ j : Fin d, β j = β' j)
    (r : Fin (ϑ * (k + 1)) → L) (a : L)
    (draw : ChallengeDraw (basefoldProtocolSpec L ϑ k R γ)) (hdraw : draw.IsUniform) :
    ((basefoldClaimOpening (ambient := []ₒ) β R γ).verifier r a).toOracleVerifier
      |>.rbrKnowledgeSoundnessUsing draw
        {z | CloseToCommitment 𝔽q β' hrate β (z.1.2.1 0) z.2 ∧ a = z.2.val.eval r}
        (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
        (basefoldKnowledgeError L ϑ k R γ) := by
  have hscript := Choreo.rbrKnowledgeSoundnessUsing_comap (basefold β (ϑ := ϑ) (k := k) R γ)
    (fun _ : PUnit => (a, r))
    (OracleVerifier.rbrKnowledgeSoundnessUsing_of_uniform
      (basefold_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis γ) hdraw)
  have hpass := AmbientOracleVerifier.passThrough_rbrKnowledgeSoundnessUsing
    (scriptOpenVerifier (fun _ : PUnit => basefold β (ϑ := ϑ) (k := k) R γ (a, r)))
    OracleBundle.empty (fun (_ : OracleBundle.empty.Data) (_ : PUnit) => True)
    (scriptOpenVerifier_rbrKnowledgeSoundnessUsing _ hscript)
  refine OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness Prod.fst
    (fun _ _ hw => ?_) hpass
  exact ⟨hw.1.2, hw.1.1⟩

/-- **Round-by-round security of the Basefold commitment.** The commitment is round-by-round
secure for `basefoldRelation`, with zero binding error. Its opening error `basefoldOpeningError`
is, at the challenges of each run of `basefold`, the round error
`2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` at each challenge of block `b` and
`(1/2 + 1/(2 · 2^R))^γ` at the query points, with `ℓ = ϑ (k + 1)`. -/
theorem basefoldCommitment_rbrSecure (hbasis : ∀ j : Fin d, β j = β' j) :
    (basefoldCommitment (ambient := []ₒ) β (ϑ := ϑ) (k := k) R γ).RbrSecure
      (basefoldRelation β R γ 𝔽q β' hrate) 0
      (fun _ c => basefoldOpeningError β R γ c) :=
  InteractiveCommitment.ofEncoding_rbrSecure
    ((basefoldClaimOpening β (ϑ := ϑ) (k := k) R γ).toBatchOpening fun _ => 0)
    (fun (w : (historySlot L 0).X) t => CloseToCommitment 𝔽q β' hrate β (w 0) t)
    (fun _ _ _ ht ht' => closeToCommitment_unique 𝔽q β' hrate hbasis
      (Nat.pos_of_ne_zero (NeZero.ne ϑ)) ht ht') _
    fun c draw hdraw =>
      ClaimOpening.toBatchOpening_rbrKnowledgeSoundnessUsing (basefoldClaimOpening β R γ)
        (fun _ => 0)
        (fun data t => CloseToCommitment 𝔽q β' hrate β (data.1 0) t)
        (fun _ _ _ ht ht' => closeToCommitment_unique 𝔽q β' hrate hbasis
          (Nat.pos_of_ne_zero (NeZero.ne ϑ)) ht ht')
        (fun _ _ => basefoldKnowledgeError L ϑ k R γ)
        (fun r a => basefoldClaimOpening_rbrKnowledgeSoundnessUsing β R γ 𝔽q β' hrate hbasis r a)
        c draw hdraw

include 𝔽q hrate in
/-- **Compiling with Basefold keeps round-by-round knowledge soundness.** Let `V` be an oracle
verifier whose protocol starts with one oracle message, a multilinear polynomial in `ϑ (k + 1)`
variables read through evaluations, and let `V` be round-by-round knowledge sound from `relIn` to
`relOut` with the error `εV` at a uniform draw. The general BCS compiler commits that message with
Basefold, keeps every later oracle message and opens with the sequential opening phase. The
compiled verifier is round-by-round knowledge sound from `relIn` to `relOut` at every uniform
draw. Its error is `εV` at the source challenges, zero at the commit phase, and at the opening
the error `basefoldKnowledgeError` at the challenges of each run of `basefold`. -/
theorem compileWithBasefold_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    {rest : OracleProtocolSpec} {S T WitIn WitOut : Type} {B : OracleBundle}
    (V : OracleVerifier
      (OracleProtocolSpec.oracle (Input L 1 (ϑ * (k + 1))) (evaluationInterface L (ϑ * (k + 1)))
        rest)
      S T B .empty)
    (queryEq : DecidableEq (Fin (ϑ * (k + 1)) → L))
    {relIn : Set ((S × B.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles
      (OracleProtocolSpec.oracle (Input L 1 (ϑ * (k + 1))) (evaluationInterface L (ϑ * (k + 1)))
        rest) → ℝ≥0∞}
    {dV : ChallengeDraw
      (OracleProtocolSpec.oracle (Input L 1 (ϑ * (k + 1))) (evaluationInterface L (ϑ * (k + 1)))
        rest)}
    (hdV : dV.IsUniform) (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {draw : ChallengeDraw (protocolWith
      (CommitPlan.commitFirst (basefoldCommitment β R γ) queryEq rest)
      (sequentialOpeningPhase
        (CommitPlan.commitFirst (basefoldCommitment β R γ) queryEq rest)))}
    (hdraw : draw.IsUniform) :
    (verifier (CommitPlan.commitFirst (basefoldCommitment β R γ) queryEq rest)
      (sequentialOpeningPhase _) V).toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn relOut
        (commitFirstError (basefoldCommitment β R γ) queryEq rest εV 0
          (fun _ c => basefoldOpeningError β R γ c)) :=
  commitFirst_rbrKnowledgeSoundnessUsing V _ queryEq hdV hV
    (basefoldCommitment_rbrSecure β R γ 𝔽q β' hrate hbasis) hdraw

end Security

/-! ### Correctness -/

section Correctness

variable [CharP L 2]

/-- **One honest Basefold opening surely accepts.** On a committed word that is the codeword of
`t`, the honest opening of the true claim `t(r) = t(r)` is accepted at every challenge draw. -/
theorem basefoldClaimOpening_surelyAccepts
    (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0) (table : QueryImpl ambient Id)
    (t : Input L 1 (ϑ * (k + 1))) (r : Fin (ϑ * (k + 1)) → L)
    (oracles : (basefoldOracles L).Data) (ht : oracles.1 = fun _ => encode β t) :
    SurelyAccepts table ((basefoldClaimOpening β R γ).prover t r (t.val.eval r))
      ((basefoldClaimOpening β R γ).verifier r (t.val.eval r)) oracles := by
  obtain ⟨w, ⟨⟩⟩ := oracles
  dsimp only at ht
  subst ht
  exact SurelyAccepts.passThrough (scriptOpening_surelyAccepts _
    (perfectlyComplete_const (basefold_perfectlyComplete hβ R γ) (t.val.eval r, r))
    table (fun _ => encode β t) t ⟨rfl, rfl⟩)

/-- **Correctness of the Basefold commitment.** For every table of ambient answers, an honest
commit phase followed by an honest opening of true evaluation claims is accepted with probability
one: the commitment is correct with error zero. -/
theorem basefoldCommitment_correct
    (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0) (table : QueryImpl ambient Id) :
    (basefoldCommitment (ambient := ambient) β (ϑ := ϑ) (k := k) R γ).Correct table 0 :=
  InteractiveCommitment.ofEncoding_correct _ table fun t queries oracles ht =>
    ClaimOpening.toBatchOpening_surelyAccepts _ (fun _ => 0) t oracles
      (fun r => basefoldClaimOpening_surelyAccepts β R γ hβ table t r oracles ht) queries

end Correctness

end Binius.BinaryBasefold
