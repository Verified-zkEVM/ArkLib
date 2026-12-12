/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Probability.SubsetAgreement
public import ArkLib.ProofSystem.Sumcheck.Relative.CodecRound

/-!
# One round of relative Sum-check with challenges from a subset

`S.roundWithSubset D C ι k W` is the round `S.roundWith D C k W` with its challenge drawn from a
subset of `R`. The subset is the image of an injection `ι : Ch ↪ R`. On the claim `(t, x)` with
oracle data `o`, the honest prover sends `C.encode h`, where `h = roundMessage deg D (S.poly x o)`
is the honest round polynomial. The verifier reads the polynomial `g = C.decode (Rule.grid D) t
msg` from the message `msg`, draws `c : Ch`, accepts when `∑ i, g(D i) = t`, and outputs the claim
`(g(ι c), S.fixStmt (ι c) x)` about the virtual oracles `S.fixOracle (ι c)`. At `Ch = R` and
`ι = Function.Embedding.refl R` this is `S.roundWith D C k W`, by definition
(`roundWithSubset_refl`).

The subset changes only the challenge. On the transcript `⟨msg, c, ⟨⟩⟩` the round checks and
outputs what `S.roundWith D C k W` does on `⟨msg, ι c, ⟨⟩⟩` (`eval_roundWithSubset`). The security
theorems follow the proofs for `roundWith`.

* **Completeness** holds when the codec is lawful for the grid rule
  (`roundWithSubset_perfectlyComplete`), for every challenge type. The prover state may carry an
  invariant that fixing a variable keeps at the points of the image of `ι`
  (`IsFixInvariantOn`). Such an invariant need not be kept at the other points of `R`, for example
  the invariant that every recorded challenge lies in the image.
* **Soundness** needs nothing of the codec, and its error is `deg / |Ch|`
  (`roundWithSubset_rbrSoundness`). On a false claim that passes the check, `g` and the honest
  round polynomial differ at a point of `D`, and they agree at `ι c` for a uniform `c : Ch` with
  probability at most `deg / |Ch|` (`Probability.prob_agreement_embedding_of_sum_ne`). The theorem
  keeps the algebraic assumptions of `roundWith_rbrSoundness` on `R`. It needs only `[Finite R]`
  for finiteness and samples from `Ch`.

The design is in `docs/design/interaction-rebuild/D21-sumcheck-codecs.md`, section 6.1, which
also names the protocols that draw challenges from a subset.

## Main definitions

* `Sumcheck.Relative.Codec.subsetRoundProtocolSpec`: the shape of a round with the codec `C` and
  challenges in `Ch`, one message in `C.Msg` and then one challenge in `Ch`.
* `Sumcheck.Relative.Summand.roundWithSubset`: the round with the codec `C` and challenges
  `ι c` for `c : Ch`, as a `Choreo` script.
* `Sumcheck.Relative.Summand.IsFixInvariantOn`: fixing a variable at a point of the image of `ι`
  keeps an invariant of the prover state.

## Main results

* `Sumcheck.Relative.Summand.roundWithSubset_refl`: at `Ch = R` and the identity, the round is
  `S.roundWith D C k W`.
* `Sumcheck.Relative.Summand.eval_roundWithSubset`: the round checks and outputs what
  `S.roundWith D C k W` does at the challenge `ι c`.
* `Sumcheck.Relative.Summand.check_roundWithSubset_of_determines`: when the codec determines the
  grid rule, the check of the round passes on every transcript.
* `Sumcheck.Relative.Summand.roundWithSubset_perfectlyComplete`,
  `Sumcheck.Relative.Summand.roundWithSubset_completeness`: the round is perfectly complete when
  the codec is lawful for the grid rule.
* `Sumcheck.Relative.Summand.roundWithSubset_rbrSoundness`: the round is round-by-round sound
  with error `deg / |Ch|` for every codec.
* `Sumcheck.Relative.Summand.IsFixInvariant.isFixInvariantOn`: an invariant that fixing a variable
  keeps at every point is kept at the points of the image of `ι`.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq toMessage_val)

variable {R : Type} [CommSemiring R] {deg : ℕ}

/-- **The shape of a round with the codec `C` and challenges in `Ch`**: the prover sends a public
message in `C.Msg`, then the verifier sends a challenge in `Ch`. At `Ch = R` it is
`C.roundProtocolSpec`, by definition (`Codec.subsetRoundProtocolSpec_self`). -/
abbrev Codec.subsetRoundProtocolSpec (C : Codec R deg) (Ch : Type) : OracleProtocolSpec :=
  .liftBind (.message C.Msg) fun _ => .liftBind (.challenge Ch) fun _ => .pure ()

/-- At `Ch = R`, the shape of a round with challenges in `Ch` is `C.roundProtocolSpec`. -/
theorem Codec.subsetRoundProtocolSpec_self (C : Codec R deg) :
    C.subsetRoundProtocolSpec R = C.roundProtocolSpec :=
  rfl

namespace Summand

variable [DecidableEq R] (S : Summand R deg) {d : ℕ} (D : Fin d → R) (C : Codec R deg)
  {Ch : Type} (ι : Ch ↪ R)

/-- **Fixing a variable at a point of the image of `ι` keeps the invariant `inv`.** For every
`c : Ch`, if a statement `x`, oracle data `o` and prover state `w` with `k + 1` variables left
satisfy `inv`, then so do `S.fixStmt (ι c) x`, `(S.fixOracle (ι c)).f o` and the same `w` with `k`
variables left. It is `IsFixInvariant` with the challenges restricted to the image of `ι`, and the
completeness of the rounds with challenges from that image needs exactly this. -/
def IsFixInvariantOn {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) :
    Prop :=
  ∀ {k : ℕ} (c : Ch) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) (w : W),
    inv (k + 1) x o w → inv k (S.fixStmt (ι c) x) ((S.fixOracle (ι c)).f o) w

/-- **An invariant kept at every point is kept on the image of `ι`.** If fixing a variable at
every point of `R` keeps `inv`, then so does fixing it at the points `ι c`. -/
theorem IsFixInvariant.isFixInvariantOn {S : Summand R deg} {W : Type}
    {inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop} (h : S.IsFixInvariant inv) :
    S.IsFixInvariantOn ι inv :=
  fun c => h (ι c)

section Nontrivial

variable [Nontrivial R]

/-- **One round of relative Sum-check over the summand `S` with the codec `C` and challenges from
the image of `ι : Ch ↪ R`**, as a `Choreo` script on the claim `(t, x)` with `k + 1` variables left
and input oracles `o`. The prover sends `C.encode h`, where `h = roundMessage deg D (S.poly x o)`
is the honest round polynomial. The verifier reads the polynomial `g = C.decode (Rule.grid D) t
msg` from the message `msg`, draws `c : Ch`, accepts when `∑ i, g(D i) = t`, and outputs the claim
`(g(ι c), S.fixStmt (ι c) x)` about the virtual oracles `S.fixOracle (ι c)` over `o`. The prover's
private state has type `W`, which defaults to `Unit`, and the prover hands it on unchanged.

At `Ch = R` and `ι = Function.Embedding.refl R` it is `S.roundWith D C k W` by definition
(`roundWithSubset_refl`). -/
def roundWithSubset (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      (C.subsetRoundProtocolSpec Ch) W W :=
  protocol
    input (t, x), oracles o
    prover sends msg : C.Msg := C.encode (roundMessage deg D (S.poly x o))
    verifier checks "sum" : ∑ i, evaluate R deg (C.decode (Rule.grid D) t msg) (D i) = t
    verifier sends challenge c : Ch
    output (evaluate R deg (C.decode (Rule.grid D) t msg) (ι c), S.fixStmt (ι c) x),
      oracles (S.fixOracle (ι c)).comp o

/-- **With challenges from all of `R`, the round is `roundWith`**, by definition. -/
theorem roundWithSubset_refl (k : ℕ) (W : Type) :
    S.roundWithSubset D C (Function.Embedding.refl R) k W = S.roundWith D C k W :=
  rfl

/-- **A subset changes only the challenge.** On the transcript `⟨msg, c, ⟨⟩⟩`, the round with
challenges from the image of `ι` makes the check and outputs the claim and oracle data that
`S.roundWith D C k W` makes on `⟨msg, ι c, ⟨⟩⟩`. With `eval_roundWith`, this is the plain round
on `⟨C.decode (Rule.grid D) t msg, ι c, ⟨⟩⟩`. This holds also on transcripts where the check
fails. Rewrite with it by `rw`: as with `eval_roundWith`, `simp` does not match its left side on
a generic transcript. -/
theorem eval_roundWithSubset (k : ℕ) (W : Type) (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (msg : C.Msg) (c : Ch) :
    (S.roundWithSubset D C ι k W (t, x)).eval o ⟨msg, c, ⟨⟩⟩ =
      (S.roundWith D C k W (t, x)).eval o ⟨msg, ι c, ⟨⟩⟩ :=
  rfl

/-- **The check of a round with a codec that determines the grid rule always passes**, for every
challenge type. If every message decodes to a polynomial whose sum over `D` is the claim, the
round's one check is `true` on every transcript (`check_roundWith_of_determines`). -/
theorem check_roundWithSubset_of_determines (hC : C.Determines (Rule.grid D)) (k : ℕ) (W : Type)
    (t : R) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) (msg : C.Msg) (c : Ch) :
    ((S.roundWithSubset D C ι k W (t, x)).eval o ⟨msg, c, ⟨⟩⟩).1 = [⟨"sum", true⟩] :=
  S.check_roundWith_of_determines D C hC k W t x o msg (ι c)

/-- **The verifier of a round with challenges from a subset does not depend on the prover
state.** The script of `S.roundWithSubset D C ι k W` differs from that of
`S.roundWithSubset D C ι k`, where `W := Unit`, only in the prover's private state, which the
verifier never reads. -/
theorem oracleVerifier_roundWithSubset (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.roundWithSubset D C ι k W) =
      Choreo.oracleVerifier (S.roundWithSubset D C ι k) :=
  rfl

/-- **Perfect completeness of one round with challenges from a subset**, when the codec is lawful
for the grid rule, for every challenge type, every type `W` of prover state and every invariant
`inv` that fixing a variable at the points of the image of `ι` keeps (`IsFixInvariantOn`). The
law decodes the honest message to the honest round polynomial `h`, the check passes, and the output
claim `(h(ι c), S.fixStmt (ι c) x)` is true at every challenge, as in
`roundWith_perfectlyComplete`. -/
theorem roundWithSubset_perfectlyComplete (hC : C.Lawful (Rule.grid D)) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariantOn ι inv) :
    Choreo.PerfectlyComplete (S.roundWithSubset D C ι k W) (S.relation D inv (k + 1))
      (S.relation D inv k) := by
  rintro ⟨⟨t, x⟩, o⟩ w ⟨hrel, hw⟩ obs hobs
  have hsum : ∑ i, evaluate R deg (roundMessage deg D (S.poly x o)) (D i) = t :=
    (sum_evaluate_roundMessage deg D (S.poly x o)).trans hrel
  have hdec : C.decode (Rule.grid D) t (C.encode (roundMessage deg D (S.poly x o))) =
      roundMessage deg D (S.poly x o) := by
    have h := hC (roundMessage deg D (S.poly x o))
    rwa [Rule.apply_grid, hsum] at h
  simp only [Choreo.jointRun, roundWithSubset, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨c, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  simp only [hdec, hsum, decide_true, List.all_nil, Bool.and_true, ite_true]
  refine ⟨trivial, ?_, hinv c x o w hw⟩
  simp [language, sumcheckLang, S.poly_fixStmt_fixOracle, evaluate_roundMessage_eq_sum_fixFirstVar]

/-- **Perfect completeness of one round with challenges from a subset as an oracle reduction**,
when the codec is lawful for the grid rule, for every challenge oracle `oracle`, stateful or
stateless: the reduction is complete with error `0` (`roundWithSubset_perfectlyComplete`). -/
theorem roundWithSubset_completeness (hC : C.Lawful (Rule.grid D)) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariantOn ι inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (C.subsetRoundProtocolSpec Ch))) :
    (Choreo.oracleReduction (S.roundWithSubset D C ι k W)).completeness oracle
      (S.relation D inv (k + 1)) (S.relation D inv k) 0 :=
  (S.roundWithSubset_perfectlyComplete D C ι hC k inv hinv).completeness oracle

end Nontrivial

section Soundness

variable [IsDomain R] [Finite R] [Fintype Ch] [SampleableType Ch]

/-- **Round-by-round soundness of one round with challenges from a subset**, with error
`deg / |Ch|` at its challenge, for every codec `C`, when `R` is a finite commutative semiring
satisfying `IsDomain R` and the challenge `c : Ch` is uniform. On a false claim, either the check
fails, or the decoded polynomial `g = C.decode (Rule.grid D) t msg` and the honest round
polynomial have different sums over `D`. In the second case the output claim is true only if the
two agree at `ι c`, which has probability at most `deg / |Ch|`
(`Probability.prob_agreement_embedding_of_sum_ne`). The theorem assumes nothing of the codec. -/
theorem roundWithSubset_rbrSoundness (k : ℕ) :
    (Choreo.oracleVerifier (S.roundWithSubset D C ι k)).rbrSoundness (S.language D (k + 1))
      (S.language D k) ⟨Choreo.uniformDraw (C.subsetRoundProtocolSpec Ch)⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨⟨t, x⟩, o⟩ hfalse => ?_
  refine .messageKeep fun msg => ?_
  set g := C.decode (Rule.grid D) t msg
  let good (c : Ch) : Prop := (∑ i, evaluate R deg g (D i) = t) ∧
    ((evaluate R deg g (ι c), S.fixStmt (ι c) x), (S.fixOracle (ι c)).f o) ∈ S.language D k
  refine .oracleChallenge good (fun _ => ?_) fun c => .done fun hbad hacc => hbad ?_
  · change Pr{let c ← $ᵗ Ch}[good c] ≤ (((deg : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞)
    by_cases hsum : ∑ i, evaluate R deg g (D i) = t
    · obtain ⟨a, ha⟩ : ∃ a, evaluate R deg (roundMessage deg D (S.poly x o)) (D a) ≠
          evaluate R deg g (D a) := by
        by_contra! h
        exact hfalse ((sum_evaluate_roundMessage deg D (S.poly x o)).symm.trans
          ((Finset.sum_congr rfl fun a _ => h a).trans hsum))
      refine (prEvent_mono _ _ _ fun c hc => ?_).trans
        (Probability.prob_agreement_embedding_of_sum_ne ι {D a}
          (toMessage R deg (roundMessage deg D (S.poly x o))) (toMessage R deg g)
          (by simpa [← evaluate_eq] using ha))
      rw [← evaluate_eq, ← evaluate_eq, evaluate_roundMessage_eq_sum_fixFirstVar,
        ← S.poly_fixStmt_fixOracle]
      exact hc.2
    · exact (prEvent_eq_zero_of_forall_not _ _ fun c hc => hsum hc.1).trans_le bot_le
  · rw [Choreo.oracleVerifier_validAcceptance_iff, eval_roundWithSubset, eval_roundWith,
      eval_round] at hacc
    simp only [List.mem_singleton, forall_eq] at hacc
    exact ⟨of_decide_eq_true hacc.1, hacc.2⟩

end Soundness

end Summand

end Sumcheck.Relative
