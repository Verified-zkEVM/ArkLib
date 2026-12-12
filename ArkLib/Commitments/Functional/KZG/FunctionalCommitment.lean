/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.OneMessage
public import ArkLib.Commitments.Functional.KZG.Correctness
public import ArkLib.Commitments.Functional.KZG.Security

/-!
# KZG as a functional commitment

This file presents the KZG polynomial commitment [KZG10] as a functional commitment on the
interaction layer. The data is a coefficient vector `c : Fin (n + 1) → F`, a query is a point
`q : F`, and the answer is the evaluation `evaluate c q` (`KZG.oracleInterface`). Setup samples
a nonzero trapdoor `τ` and returns the committer key `committerKey g₁ τ n` and the verifier key
`verifierKey g₂ τ`. Commit and the opening proof are deterministic, and the verifier runs
`verifyOpening`. Since KZG uses no shared oracle, the ambient oracle is the empty specification
`emptySpec0`.

## Executable scheme and trapdoor samplers

`KZG.functionalCommitmentOfSampler e g₁ g₂ n sampleTrapdoor` builds the scheme with
`FunctionalCommitment.oneMessage` from a sampler `sampleTrapdoor : ProbComp {x : F // x ≠ 0}`
of nonzero trapdoors. It is executable when the sampler is. `KZG.trapdoorSampler F` is an
executable sampler for a field with a `FinEnum` enumeration, such as `ZMod p`: it draws a
uniform index into the enumeration of the nonzero elements. Mathlib builds that enumeration by
filtering the whole field. This is fine for small test fields and impractical for cryptographic
ones. For a large field, pass an efficient sampler to `functionalCommitmentOfSampler` and prove
that its law is uniform on the nonzero elements, as `trapdoorSampler_evalDistEq` does here.

`KZG.functionalCommitment` is the specialization to `KZG.sdhTrapdoorSampler F`, the sampler of
VCVio's `SDH.sampleTrapdoor`. It is noncomputable because that sampler uses VCVio's
noncomputable `SampleableType.subtype`. The binding bounds are stated for
`KZG.functionalCommitment` because the hardness experiments `KZG.functionBindingExperiment` and
`ARSDH.experiment` sample with `SDH.sampleTrapdoor`. Samplers with the same output distribution
give the same advantage. The bounds therefore hold for every sampler with the distribution of
`SDH.sampleTrapdoor`, the uniform distribution on the nonzero field elements. `trapdoorSampler`
is one of them (`KZG.map_val_trapdoorSampler_evalDistEq`, from VCVio's
`SampleableType.prEvent_uniformSample_inst_irrel`).

The schemes and games are executable. Running them needs executable inputs, including the
trapdoor sampler. `KZG.trapdoorSampler` provides one for fields with a `FinEnum` enumeration.
The winning event, the advantages and the security predicates are mathematical.

## Main statements

* `KZG.correctness_functionalCommitmentOfSampler` gives adaptive correctness with error `0`
  for every trapdoor sampler. `KZG.correctness_functionalCommitment` is its specialization.
* `KZG.fixedClaimBindingAdvantage_congr_sampler`: samplers with the same output distribution
  give the same fixed-claim binding advantage against every adversary.
* `KZG.fixedClaimBindingAdvantage_ofSampler_eq`: for a sampler with the distribution of
  `SDH.sampleTrapdoor`, the advantage equals the advantage against `KZG.functionalCommitment`.
* `KZG.fixedClaimBindingAdvantage_eq` equates the fixed-claim binding advantage of `A`
  with the probability that `toKZGAdversary A` wins `KZG.functionBindingExperiment`.
* `KZG.fixedClaimBindingAdvantage_le_arsdh` bounds the fixed-claim binding advantage of `A`
  by the ARSDH advantage of `functionBindingAdversary pts (toKZGAdversary A)` when
  `e g₁ g₂ ≠ 0`, `g₁` generates `G₁`, and `pts` lists `n + 2` distinct field elements.
  `KZG.fixedClaimBindingAdvantage_le_arsdh_ofSampler` states it for every sampler with the
  distribution of `SDH.sampleTrapdoor`.

## Relation to the papers

KZG has no shared oracle, and correctness holds with error `0` for every class of choosers.
Applied to the class of all constant choosers, it gives the evaluation clause of correctness in
[KZG10] Definition 5 for every honest output. For the same paper parameters, the same trapdoor
and a true answer, setup, commit, the honest proof and the check agree with the construction of
KZG as a functional commitment in [CGKY25] Construction 9.5. Agreement in distribution also
needs a sampler with the distribution of `SDH.sampleTrapdoor`, the uniform distribution on
nonzero field elements. When `|F| > 2`, a sampler that always returns `1` gives the same
algorithms with a different setup distribution. Over a field with two elements the only nonzero
trapdoor is `1`, and that sampler is uniform.

The data `c : Fin (n + 1) → F` are the coefficients of `X⁰` through `Xⁿ`, and `evaluate c q`
includes the constant term. This follows the algorithms of [CGKY25] §9.1, which commit to a
polynomial of degree at most `D` with `D + 1` coefficients. The displayed query class of
[CGKY25] Eq. (3), which Construction 9.5 names, uses the powers `1` through `ℓ` instead. Under
Eq. (3) every vector answers `0` at the point `0`, while the constant polynomial `1` answers `1`.
The agreement with Construction 9.5 above and with the event below holds under the §9.1
convention.

KZG openings have one message and no challenges. The adversary fixes all claims and provers
before any opening runs. Under the §9.1 convention, the winning event of the fixed-claim game is
the event of function binding in [CGKY25] Definition 3.17. The binding bounds hold for each
adversary at fixed parameters. They give no running-time estimate for the reduction, unlike
[CGKY25] Lemma 9.1.
The quantification of [CGKY25] over size-bounded circuits and auxiliary input is not formalized.
`ArkLib.Commitments.FunctionalCommitment.Security` lists the differences between the games and
the paper definitions, and the paper pages `docs/kb/papers/KZG10.md` and
`docs/kb/papers/CGKY25.md` record them for each declaration. The
`ArkLib.Commitments.Functional.KZG.FunctionalCommitmentBounds` module transfers the algebraic and
generic group model bounds to this interface.

## References

* [Kate, A., Zaverucha, G. M., and Goldberg, I.,
  *Constant-Size Commitments to Polynomials and Their Applications*][KZG10]
* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction FunctionalCommitment
open scoped ENNReal

namespace KZG

variable {F : Type} [Field F]
variable {G₁ G₂ Gₜ : Type} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
variable {n : ℕ}

/-- The evaluation interface of a coefficient vector: a query is a point, and the answer is the
value of the polynomial at that point. The entry `c i` is the coefficient of `X ^ i` for
`i = 0, …, n`. The answer therefore includes the constant term `c 0`. -/
@[reducible]
def oracleInterface (F : Type) [Field F] [DecidableEq F] (n : ℕ) :
    OracleInterface (Fin (n + 1) → F) where
  Query := F
  spec := F →ₒ F
  answer c q := evaluate c q

/-! ### Trapdoor samplers -/

section Samplers

/-- Key generation with the trapdoor sampler `sampleTrapdoor`: draw a nonzero trapdoor `τ` and
return the committer key `committerKey g₁ τ n` and the verifier key `verifierKey g₂ τ`. -/
def keygenOfSampler (sampleTrapdoor : ProbComp {x : F // x ≠ 0})
    (g₁ : G₁) (g₂ : G₂) (n : ℕ) : ProbComp ((Fin (n + 1) → G₁) × (Fin 2 → G₂)) := do
  let τ ← sampleTrapdoor
  return (committerKey g₁ τ.val n, verifierKey g₂ τ.val)

/-- Key generation with a trapdoor sampler maps the trapdoor values to the two keys. -/
theorem keygenOfSampler_eq_map (sampleTrapdoor : ProbComp {x : F // x ≠ 0}) (g₁ : G₁) (g₂ : G₂)
    (n : ℕ) :
    keygenOfSampler sampleTrapdoor g₁ g₂ n =
      (fun τ => (committerKey g₁ τ n, verifierKey g₂ τ)) <$> (Subtype.val <$> sampleTrapdoor) := by
  rw [Functor.map_map, map_eq_bind_pure_comp]
  rfl

/-- If the trapdoor values of two samplers have the same distribution, key generation with them
has the same output distribution. -/
theorem keygenOfSampler_evalDistEq {s₁ s₂ : ProbComp {x : F // x ≠ 0}} (g₁ : G₁) (g₂ : G₂)
    (h : Subtype.val <$> s₁ =ᵈ Subtype.val <$> s₂) :
    keygenOfSampler s₁ g₁ g₂ n =ᵈ keygenOfSampler s₂ g₁ g₂ n := by
  rw [keygenOfSampler_eq_map, keygenOfSampler_eq_map]
  exact h.map _

variable [Fintype F] [DecidableEq F]

variable (F) in
/-- The uniform nonzero trapdoor of VCVio's `SDH.sampleTrapdoor`, as an element of the subtype.
It is noncomputable because it uses VCVio's noncomputable `SampleableType.subtype`. -/
noncomputable def sdhTrapdoorSampler : ProbComp {x : F // x ≠ 0} :=
  letI : Nonempty {x : F // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  letI := SampleableType.subtype F (· ≠ 0)
  $ᵗ {x : F // x ≠ 0}

variable (F) in
/-- The values of `sdhTrapdoorSampler F` are the draws of `SDH.sampleTrapdoor F`. -/
theorem map_val_sdhTrapdoorSampler :
    Subtype.val <$> sdhTrapdoorSampler F = SDH.sampleTrapdoor F :=
  rfl

/-- Key generation with `sdhTrapdoorSampler` is `keygen`. -/
theorem keygenOfSampler_sdhTrapdoorSampler (g₁ : G₁) (g₂ : G₂) (n : ℕ) :
    keygenOfSampler (sdhTrapdoorSampler F) g₁ g₂ n = keygen (F := F) g₁ g₂ n := by
  rw [keygen, ← map_val_sdhTrapdoorSampler, bind_map_left]
  rfl

/-- An executable uniform sampler of nonzero elements of a field with a `FinEnum` enumeration.
It draws a uniform index into the enumeration of the nonzero elements with one `unifSpec`
query (`FinEnum.SampleableType`). -/
def trapdoorSampler (F : Type) [Field F] [DecidableEq F] [FinEnum F] :
    ProbComp {x : F // x ≠ 0} :=
  letI : Nonempty {x : F // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  letI := FinEnum.SampleableType {x : F // x ≠ 0}
  $ᵗ {x : F // x ≠ 0}

/-- `trapdoorSampler F` has the distribution of `sdhTrapdoorSampler F`: both are uniform on the
nonzero elements. -/
theorem trapdoorSampler_evalDistEq [FinEnum F] :
    trapdoorSampler F =ᵈ sdhTrapdoorSampler F :=
  EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel _ _ p

/-- The values of `trapdoorSampler F` have the distribution of `SDH.sampleTrapdoor F`. -/
theorem map_val_trapdoorSampler_evalDistEq [FinEnum F] :
    Subtype.val <$> trapdoorSampler F =ᵈ SDH.sampleTrapdoor F :=
  trapdoorSampler_evalDistEq.map Subtype.val

end Samplers

variable [DecidableEq F]

/-! ### The scheme -/

/-- KZG as a functional commitment with the trapdoor sampler `sampleTrapdoor`. The public
parameters are the committer key and the verifier key, the commitment is a group element, and
the opening proof at `q` is the group element `generateOpening ck c q`. The scheme is executable
when `sampleTrapdoor` is. It is reducible so that lemmas about `oneMessage` apply to it. -/
abbrev functionalCommitmentOfSampler (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (n : ℕ)
    (sampleTrapdoor : ProbComp {x : F // x ≠ 0}) :
    FunctionalCommitment emptySpec0 (Fin (n + 1) → F) (oracleInterface F n) :=
  oneMessage (PP := (Fin (n + 1) → G₁) × (Fin 2 → G₂)) (Cm := G₁) (Aux := PUnit)
    (Proof := fun _ => G₁)
    (liftComp (keygenOfSampler sampleTrapdoor g₁ g₂ n) (unifSpec + emptySpec0))
    (fun pp (c : Fin (n + 1) → F) => pure (commit pp.1 c, ⟨⟩))
    (fun pp _ (c : Fin (n + 1) → F) _ (q : F) => pure (generateOpening pp.1 c q))
    (fun pp cm (q : F) (r : F) π => pure (verifyOpening e g₁ pp.2 cm q r π))

variable [Fintype F] in
/-- KZG as a functional commitment with the trapdoor sampler `sdhTrapdoorSampler F` of VCVio's
`SDH.sampleTrapdoor`, which the hardness experiments use. It is noncomputable only because that
sampler is. `functionalCommitmentOfSampler` with `trapdoorSampler` is an executable scheme with
the same binding advantages. It is reducible so that lemmas about `oneMessage` apply to it. -/
noncomputable abbrev functionalCommitment (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (n : ℕ) : FunctionalCommitment emptySpec0 (Fin (n + 1) → F) (oracleInterface F n) :=
  functionalCommitmentOfSampler e g₁ g₂ n (sdhTrapdoorSampler F)

variable (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)

/-! ### Correctness -/

/-- KZG with any trapdoor sampler satisfies adaptive correctness with error `0` for every initial
state computation, ambient implementation, challenge sampler and set of data choosers. -/
theorem correctness_functionalCommitmentOfSampler (sampleTrapdoor : ProbComp {x : F // x ≠ 0})
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitmentOfSampler e g₁ g₂ n sampleTrapdoor).ChallengeSampler)
    (Adv : Set (functionalCommitmentOfSampler e g₁ g₂ n sampleTrapdoor).DataChooser) :
    (functionalCommitmentOfSampler e g₁ g₂ n sampleTrapdoor).Correctness init impl chal Adv 0 := by
  refine correctness_oneMessage _ _ _ _ ?_ init impl chal Adv
  intro pp hpp d ca hca q π hπ b hb
  simp only [keygenOfSampler, support_liftComp, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hpp hca hπ hb
  obtain ⟨τ, -, rfl⟩ := hpp
  subst hca hπ hb
  exact verifyOpening_generateOpening e g₁ g₂ τ.val d q

variable [Fintype F] in
/-- KZG satisfies adaptive correctness with error `0` for every initial state computation,
ambient implementation, challenge sampler and set of data choosers. -/
theorem correctness_functionalCommitment {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitment e g₁ g₂ n).ChallengeSampler)
    (Adv : Set (functionalCommitment e g₁ g₂ n).DataChooser) :
    (functionalCommitment e g₁ g₂ n).Correctness init impl chal Adv 0 :=
  correctness_functionalCommitmentOfSampler e g₁ g₂ _ init impl chal Adv

/-! ### Binding -/

/-- If the trapdoor values of two samplers have the same distribution, the fixed-claim binding
experiments with the two samplers have the same output distribution against every adversary. -/
theorem fixedClaimBindingExperiment_evalDistEq_of_map_val
    {s₁ s₂ : ProbComp {x : F // x ≠ 0}} (h : Subtype.val <$> s₁ =ᵈ Subtype.val <$> s₂)
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitmentOfSampler e g₁ g₂ n s₁).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitmentOfSampler e g₁ g₂ n s₁).FixedClaimAdversary L) :
    (functionalCommitmentOfSampler e g₁ g₂ n s₁).fixedClaimBindingExperiment init impl chal L A =ᵈ
      (functionalCommitmentOfSampler e g₁ g₂ n s₂).fixedClaimBindingExperiment init impl chal L
        A := by
  simp only [fixedClaimBindingExperiment, fixedClaimBindingGame_oneMessage, runGame_emptySpec0,
    plainFixedClaimBindingGame, simulateQ_bind, coinsImpl, QueryImpl.simulateQ_add_liftComp_left,
    simulateQ_ofLift_eq_self]
  exact EvalDistEq.bind_right _ fun _ => (keygenOfSampler_evalDistEq g₁ g₂ h).bind_left _

/-- Samplers with the same output distribution give fixed-claim binding experiments with the
same output distribution against every adversary. -/
theorem fixedClaimBindingExperiment_congr_sampler {s₁ s₂ : ProbComp {x : F // x ≠ 0}}
    (h : s₁ =ᵈ s₂) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitmentOfSampler e g₁ g₂ n s₁).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitmentOfSampler e g₁ g₂ n s₁).FixedClaimAdversary L) :
    (functionalCommitmentOfSampler e g₁ g₂ n s₁).fixedClaimBindingExperiment init impl chal L A =ᵈ
      (functionalCommitmentOfSampler e g₁ g₂ n s₂).fixedClaimBindingExperiment init impl chal L
        A :=
  fixedClaimBindingExperiment_evalDistEq_of_map_val e g₁ g₂ (h.map Subtype.val) init impl chal
    L A

/-- Samplers with the same output distribution give the same fixed-claim binding advantage
against every adversary. -/
theorem fixedClaimBindingAdvantage_congr_sampler {s₁ s₂ : ProbComp {x : F // x ≠ 0}}
    (h : s₁ =ᵈ s₂) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitmentOfSampler e g₁ g₂ n s₁).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitmentOfSampler e g₁ g₂ n s₁).FixedClaimAdversary L) :
    (functionalCommitmentOfSampler e g₁ g₂ n s₁).fixedClaimBindingAdvantage init impl chal L A =
      (functionalCommitmentOfSampler e g₁ g₂ n s₂).fixedClaimBindingAdvantage init impl chal L
        A :=
  (fixedClaimBindingExperiment_congr_sampler e g₁ g₂ h init impl chal L A).prEvent_eq _

variable [Fintype F]

/-- For a sampler whose trapdoor values have the distribution of `SDH.sampleTrapdoor`, the
fixed-claim binding advantage of every adversary equals its advantage against
`functionalCommitment`. Every binding bound for `functionalCommitment` therefore holds for
the scheme with this sampler. -/
theorem fixedClaimBindingAdvantage_ofSampler_eq {s : ProbComp {x : F // x ≠ 0}}
    (hs : Subtype.val <$> s =ᵈ SDH.sampleTrapdoor F) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitmentOfSampler e g₁ g₂ n s).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitmentOfSampler e g₁ g₂ n s).FixedClaimAdversary L) :
    (functionalCommitmentOfSampler e g₁ g₂ n s).fixedClaimBindingAdvantage init impl chal L A =
      (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L A :=
  (fixedClaimBindingExperiment_evalDistEq_of_map_val e g₁ g₂
    (s₂ := sdhTrapdoorSampler F) hs init impl chal L A).prEvent_eq _

/-- The projected KZG adversary runs `toPlainAdversary A` on the keys and returns the commitment
and the claims as a list of openings. -/
def toKZGAdversary {L : ℕ}
    (A : OneMessageAdversary emptySpec0 ((Fin (n + 1) → G₁) × (Fin 2 → G₂)) G₁
      (I := oracleInterface F n) (fun _ => G₁) L) :
    (Fin (n + 1) → G₁) → (Fin 2 → G₂) → ProbComp (G₁ × List (FunctionBinding.Opening F G₁)) :=
  fun ck vk =>
    (fun out => (out.1, List.ofFn fun i => ((out.2 i).1, (out.2 i).2.1, (out.2 i).2.2))) <$>
      simulateQ coinsImpl (toPlainAdversary A (ck, vk))

/-- The fixed-claim binding advantage of `A` against the functional commitment equals the
probability that `toKZGAdversary A` wins `KZG.functionBindingExperiment`. -/
theorem fixedClaimBindingAdvantage_eq {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitment e g₁ g₂ n).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitment e g₁ g₂ n).FixedClaimAdversary L) :
    (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L A =
      Pr{let b ← functionBindingExperiment e g₁ g₂ (toKZGAdversary A)}[b = true] := by
  rw [fixedClaimBindingAdvantage_oneMessage, plainFixedClaimBindingAdvantage,
    runGame_emptySpec0, _root_.map_bind, OracleComp.prEvent_bind_const, functionBindingExperiment,
    ← map_val_sdhTrapdoorSampler]
  congr 1
  simp only [plainFixedClaimBindingGame, toKZGAdversary, keygenOfSampler,
    liftComp_pure, Fin.mOfFn_pure, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure,
    coinsImpl, QueryImpl.simulateQ_add_liftComp_left, simulateQ_ofLift_eq_self, bind_assoc,
    bind_map_left, liftComp_bind, _root_.map_bind, map_pure]
  refine bind_congr fun τ => bind_congr fun out => congrArg pure (propext ?_)
  simp only [BindingOutcome.Wins, ConsistentData, functionBindingWins, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.forall_mem_ofFn_iff]
  rfl

/-- If `e g₁ g₂ ≠ 0` and `g₁` generates `G₁`, the fixed-claim binding advantage of every
adversary `A` against KZG is at most the ARSDH advantage of
`functionBindingAdversary pts (toKZGAdversary A)`. The bound holds for every ambient
implementation, challenge sampler and choice of `n + 2` distinct points `pts`. -/
theorem fixedClaimBindingAdvantage_le_arsdh [DecidableEq G₁] [DecidableEq G₂] (he : e g₁ g₂ ≠ 0)
    (hg₁ : Function.Surjective (· • g₁ : F → G₁)) (pts : Fin (n + 2) ↪ F) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitment e g₁ g₂ n).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitment e g₁ g₂ n).FixedClaimAdversary L) :
    (functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L A ≤
      Pr{let b ← ARSDH.experiment g₁ g₂ (functionBindingAdversary pts (toKZGAdversary A))}[
        b = true] := by
  rw [fixedClaimBindingAdvantage_eq]
  exact functionBinding_le_arsdh he hg₁ pts _

/-- The ARSDH bound `fixedClaimBindingAdvantage_le_arsdh` for the scheme with any trapdoor
sampler whose values have the distribution of `SDH.sampleTrapdoor`, such as `trapdoorSampler`. -/
theorem fixedClaimBindingAdvantage_le_arsdh_ofSampler [DecidableEq G₁] [DecidableEq G₂]
    {s : ProbComp {x : F // x ≠ 0}} (hs : Subtype.val <$> s =ᵈ SDH.sampleTrapdoor F)
    (he : e g₁ g₂ ≠ 0) (hg₁ : Function.Surjective (· • g₁ : F → G₁)) (pts : Fin (n + 2) ↪ F)
    {σ : Type} (init : ProbComp σ) (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitmentOfSampler e g₁ g₂ n s).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitmentOfSampler e g₁ g₂ n s).FixedClaimAdversary L) :
    (functionalCommitmentOfSampler e g₁ g₂ n s).fixedClaimBindingAdvantage init impl chal L A ≤
      Pr{let b ← ARSDH.experiment g₁ g₂ (functionBindingAdversary pts (toKZGAdversary A))}[
        b = true] := by
  rw [fixedClaimBindingAdvantage_ofSampler_eq e g₁ g₂ hs]
  exact fixedClaimBindingAdvantage_le_arsdh e g₁ g₂ he hg₁ pts init impl chal L A

end KZG
