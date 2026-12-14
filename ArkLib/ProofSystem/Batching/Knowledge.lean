/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
Modified for ArkLib: generalized batching to any generator and named the identity extractor.
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Typed/Batch.lean
-/
module

public import ArkLib.Interactive.Choreo.CheckedSteps
public import ArkLib.ProofSystem.Batching.Claims
import ArkLib.Data.Polynomial.CoefficientAgreement

/-!
# Knowledge soundness of generator batching

`Batching.combineClaims G W` draws a seed `σ`, and it outputs the combination of the claimed
targets with the weights `G σ` of a generator `G`. Here the prover's private state has any type
`W`, and the input and output relations `relIn` and `relOut` are sets of pairs of a claim and a
state.

```
-- Batching.combineClaims G W
protocol
  input c, oracles o
  verifier sends challenge σ : S
  output (G σ ⬝ᵥ (fun i => (c i).1), G σ, fun i => (c i).2), oracles o
```

A pair of a state `w` and a seed `σ` is *bad* for the claim `(c, o)` when `w` is outside the input
relation at `(c, o)` and the combined claim is in the output relation at `w`. The step has a
*reference vector* when each claim `(c, o)` has a vector `a : ℓ → F`, fixed before the state and the
seed, such that every bad pair makes `a` differ from the claimed targets and makes the two
combinations `G σ ⬝ᵥ (claimed targets)` and `G σ ⬝ᵥ a` equal. If a bad pair exists, the claimed
targets minus `a` form a nonzero vector, and every bad seed has weights orthogonal to that same
vector. Otherwise the bad-seed event is empty. The fixed vector is what makes this statement work
with a general state. The conversion from soundness to knowledge soundness with the state `Unit`
(`Choreo.rbrKnowledgeSoundness_of_rbrSoundness`) does not give it.

The knowledge state function `Batching.combineClaimsKnowledgeStateFunction` keeps the state: the
extractor returns the output state as the input state (`Batching.combineClaims_extractAlong`).
Round-by-round knowledge soundness with an error `ε` at the seed follows when the weights of a
uniform seed are orthogonal to each fixed nonzero vector with probability at most `ε`
(`Batching.combineClaims_rbrKnowledgeSoundness`). For the powers generator
(`CoreDefinitions.powerBatchGenerator F k`), the error is `(k - 1) / |F|`, and at most `k - 1`
seeds are bad (`Batching.card_badSeed_combineByPowers_le`).

## Main definitions

* `Batching.combinedClaim G c σ`: the combined claim that `combineClaims G` outputs at the seed
  `σ`.
* `Batching.BadSeed G relIn relOut c o σ`: some state outside the input relation at `(c, o)` puts
  the combined claim at `σ` in the output relation.
* `Batching.HasReferenceVector G relIn relOut`: each claim has a vector fixed before the state and
  seed. For every bad pair, this vector differs from the targets but has the same weighted sum.
* `Batching.combineClaimsKnowledgeStateFunction G relIn relOut`: the knowledge state function of
  `combineClaims G W`, whose extractor keeps the state.
* `Batching.combineByPowers F k W`: `combineClaims` with the powers generator of `k` weights.
* `Batching.batch B F k value out W`: batching by powers with any statement, claimed values
  `value s` and output map `out s ρ t`, as a checked challenge (`Choreo.sampleChallenge`).
* `Batching.HasReferenceVectorAt relIn relOut value out s o`: the claim `(s, o)` of `batch` has a
  vector fixed before the state and the seed.
* `Batching.batchKnowledgeStateFunction`: the knowledge state function of `batch`, whose extractor
  keeps the state.

## Main statements

* `Batching.combineClaims_perfectlyComplete_of_forall`: the step is perfectly complete when the
  input relation is carried into the output relation at every seed.
* `Batching.hasReferenceVector_claimsLanguage`: the true values of `claimsLanguage` and
  `combinedLanguage` are a reference vector, at every prover state.
* `Batching.exists_orthogonal_of_badSeed`: with a reference vector, every bad seed has weights
  orthogonal to the same nonzero vector.
* `Batching.prEvent_badSeed_le`: with a reference vector, the uniform seed is bad with probability
  at most the error `ε` of the generator.
* `Batching.combineClaimsKnowledgeStateFunction_locallyBounded`,
  `Batching.combineClaims_extractAlong`, `Batching.combineClaims_rbrKnowledgeSoundness`,
  `Batching.combineClaims_rbrKnowledgeSoundness_of_isZeroEvading`: the knowledge state function is
  locally bounded at `ε`, its extractor is the identity on the state, and the step is round-by-round
  knowledge sound.
* `Batching.combineByPowers_perfectlyComplete`, `Batching.card_badSeed_combineByPowers_le`,
  `Batching.combineByPowers_rbrKnowledgeSoundness`: the powers generator is complete, has at most
  `k - 1` bad seeds and is knowledge sound at `(k - 1) / |F|`.
* `Batching.card_badSeed_combineByPowers_le_of_exists`: the count at one claim needs a reference
  vector for that claim only.
* `Batching.batch_perfectlyComplete`, `Batching.batch_extractAlong`, `Batching.card_badBatch_le`,
  `Batching.batchKnowledgeStateFunction_locallyBounded`, `Batching.batch_rbrKnowledgeSoundness`:
  completeness, read-back, the count of at most `k - 1` bad seeds at one claim, the local bound and
  knowledge soundness at `(k - 1) / |F|` of `batch`.
* `Batching.combineByPowers_rbrKnowledgeSoundness_claimsLanguage`: batching by powers is knowledge
  sound at `(k - 1) / |F|` from `claimsLanguage` to `combinedLanguage`, at every prover state.

## Implementation notes

* **The same step as `combineClaims`.** The step is `Batching.combineClaims`, so the languages and
  the soundness theorems of `Batching/Claims.lean` apply to it. The relations of this file need not
  come from `claimsLanguage` and `combinedLanguage`.
* **No check, an unbounded draw.** The state function is built like the one of
  `Choreo.sampleChallenge`, but `combineClaims` makes no check. Its tree uses the uniform draw
  and the error `⊤`, so the definition does not depend on a bound. The theorems read the same tree
  at the error `ε`.
* **Two steps.** `combineByPowers` returns the combined target, the weights and all public
  statements. `batch` records one always-passing check and calls `out s ρ t` with the original
  statement, the seed and the combined target. This lets `out` use the seed even when the weights
  do not determine it, as happens for a single claim. A knowledge soundness statement for `batch`
  needs a reference vector at each claim, and the count of bad seeds at one claim needs it at that
  claim only.
* **The state does not enter the error.** The error `ε` bounds the seeds that are bad for some
  state, which is a bound on the union over `w`. A reference vector makes this bound the same as the
  one for a single state.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Section 8.3.
-/

@[expose] public section

namespace Batching

open scoped ENNReal ProbabilityTheory
open Interactive Interactive.Choreo Interaction OracleComp CoreDefinitions ProbabilityTheory

variable {S ℓ F W : Type} {Stmt : ℓ → Type} {B : OracleBundle}

/-! ### Bad seeds and the reference vector -/

section BadSeeds

variable [Fintype ℓ] [Semiring F]

/-- **The combined claim at a seed.** The claim `combineClaims G` outputs on the claims `c` at the
seed `σ`: the combined target `G σ ⬝ᵥ ((c i).1)ᵢ`, the weights `G σ` and the statements. -/
def combinedClaim (G : Generator S ℓ F) (c : (i : ℓ) → F × Stmt i) (σ : S) :
    F × (ℓ → F) × ((i : ℓ) → Stmt i) :=
  (G σ ⬝ᵥ (fun i => (c i).1), G σ, fun i => (c i).2)

/-- **A bad seed.** The seed `σ` is bad at the claim `(c, o)` when some state `w` is outside the
input relation at `(c, o)`, and the combined claim at `σ` is in the output relation at `w`. -/
def BadSeed (G : Generator S ℓ F) (relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W))
    (relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W))
    (c : (i : ℓ) → F × Stmt i) (o : B.Data) (σ : S) : Prop :=
  sampleBadChallenge relIn relOut (combinedClaim G) c o σ

/-- **The reference vector of a batching step.** Each claim `(c, o)` has a vector `a : ℓ → F`, fixed
before the state `w` and the seed `σ`. Every bad pair `(w, σ)` makes `a` differ from the claimed
targets `((c i).1)ᵢ` and makes the two combinations equal: `G σ ⬝ᵥ ((c i).1)ᵢ = G σ ⬝ᵥ a`. -/
def HasReferenceVector (G : Generator S ℓ F)
    (relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W))
    (relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W)) : Prop :=
  ∀ (c : (i : ℓ) → F × Stmt i) (o : B.Data), ∃ a : ℓ → F, ∀ (w : W) (σ : S),
    ((c, o), w) ∉ relIn → ((combinedClaim G c σ, o), w) ∈ relOut →
      a ≠ (fun i => (c i).1) ∧ G σ ⬝ᵥ (fun i => (c i).1) = G σ ⬝ᵥ a

/-- With `combineClaims G`, the output at the seed `σ` is the combined claim at `σ`. -/
theorem eval_combineClaims_eq_combinedClaim (G : Generator S ℓ F) (W : Type)
    (c : (i : ℓ) → F × Stmt i) (o : B.Data) (σ : S) :
    ((combineClaims G W c).eval o ⟨σ, ⟨⟩⟩).2 = (combinedClaim G c σ, o) :=
  rfl

end BadSeeds

/-! ### Completeness -/

section Completeness

variable [Fintype ℓ] [Semiring F]

/-- **Completeness of `combineClaims` for any relations.** Suppose that every claim `(c, o)` in
the input relation at the state `w` has its combined claim at every seed in the output relation at
the same state. Then `combineClaims G W` is perfectly complete. -/
theorem combineClaims_perfectlyComplete_of_forall (G : Generator S ℓ F) (W : Type)
    {relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W)}
    {relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W)}
    (h : ∀ c o w, ((c, o), w) ∈ relIn → ∀ σ, ((combinedClaim G c σ, o), w) ∈ relOut) :
    PerfectlyComplete (combineClaims (Stmt := Stmt) (B := B) G W) relIn relOut := by
  rintro ⟨c, o⟩ w hc obs hobs
  simp only [Choreo.jointRun, combineClaims, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, pure_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨σ, -, rfl⟩ := hobs
  exact ⟨rfl, h c o w hc σ⟩

end Completeness

/-! ### The languages of `Claims.lean` -/

section Languages

variable [Fintype ℓ] [Semiring F] (value : (i : ℓ) → Stmt i → B.Data → F)
  (G : Generator S ℓ F)

/-- **The claim languages have a reference vector.** Take the input relation of the families of true
claims (`claimsLanguage`) and the output relation of the true combined claims
(`combinedLanguage`), each at every state `w : W`. The true values `(value i (c i).2 o)ᵢ` are a
reference vector, fixed before the state and the seed. -/
theorem hasReferenceVector_claimsLanguage :
    HasReferenceVector (W := W) G {q | q.1 ∈ claimsLanguage value}
      {q | q.1 ∈ combinedLanguage value} := by
  intro c o
  refine ⟨fun i => value i (c i).2 o, ?_⟩
  intro w σ hin hout
  exact ⟨fun heq => hin fun i => congrFun heq.symm i, hout⟩

end Languages

/-! ### The bad seeds of a step with a reference vector -/

section Orthogonal

variable [Fintype ℓ] [Ring F] {G : Generator S ℓ F}
  {relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W)}
  {relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W)}

/-- **Every bad seed annihilates the same nonzero vector.** Suppose that the step has a true
vector and that some seed is bad at the claim `(c, o)`. Then there is one nonzero vector `v`, the
claimed targets minus the reference vector, such that every bad seed has weights `G σ` orthogonal to
`v`. The vector does not depend on the state that makes the seed bad. -/
theorem exists_orthogonal_of_badSeed (h : HasReferenceVector G relIn relOut)
    (c : (i : ℓ) → F × Stmt i) (o : B.Data) (hbad : ∃ σ, BadSeed G relIn relOut c o σ) :
    ∃ v : ℓ → F, v ≠ 0 ∧ ∀ σ, BadSeed G relIn relOut c o σ → G σ ⬝ᵥ v = 0 := by
  obtain ⟨a, ha⟩ := h c o
  obtain ⟨σ₀, w₀, hin₀, hout₀⟩ := hbad
  refine ⟨(fun i => (c i).1) - a, sub_ne_zero.mpr (ha w₀ σ₀ hin₀ hout₀).1.symm, ?_⟩
  rintro σ ⟨w, hin, hout⟩
  rw [dotProduct_sub, (ha w σ hin hout).2, sub_self]

/-- **The bad seeds are a bounded event.** Suppose that the step has a reference vector, and that
the weights of a uniform seed are orthogonal to each fixed nonzero vector with probability at most
`ε`. Then a uniform seed is bad at each claim `(c, o)` with probability at most `ε`. Without a
bad pair, no seed is bad. Otherwise the bad seeds are in the event of a single nonzero vector. -/
theorem prEvent_badSeed_le [SampleableType S] (h : HasReferenceVector G relIn relOut) {ε : ℝ≥0∞}
    (hG : ∀ v : ℓ → F, v ≠ 0 → Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε)
    (c : (i : ℓ) → F × Stmt i) (o : B.Data) :
    Pr{let σ ← $ᵗ S}[BadSeed G relIn relOut c o σ] ≤ ε := by
  by_cases hbad : ∃ σ, BadSeed G relIn relOut c o σ
  · obtain ⟨v, hv, horth⟩ := exists_orthogonal_of_badSeed h c o hbad
    exact (prEvent_mono _ _ _ horth).trans (hG v hv)
  · exact (prEvent_eq_zero_of_forall_not _ _ (not_exists.mp hbad)).trans_le bot_le

end Orthogonal

/-! ### The knowledge state function -/

section KnowledgeStateFunction

variable [Fintype ℓ] [Semiring F] [SampleableType S]
  (G : Generator S ℓ F) (relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W))
  (relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W))

/-- **The knowledge tree of `combineClaims`** at the claim `(c, o)`, for the node draw `draw` and
the node errors `ε`. The state before the seed is the input relation. The state after the seed
`σ` at the state `w` is that the combined claim `(combinedClaim G c σ, o)` is in the output
relation at `w`. Every extraction map keeps the state. The hypothesis `hbound` bounds by the error
at the seed the probability that the drawn seed is bad (`Batching.BadSeed`). -/
def combineClaimsTree
    (draw : QueryImpl (challengeSpec oracleRoles (combineClaimsProtocolSpec S)) ProbComp)
    (ε : ChallengeNode oracleRoles (combineClaimsProtocolSpec S) → ℝ≥0∞)
    (c : (i : ℓ) → F × Stmt i) (o : B.Data)
    (hbound : Pr{let σ ← @id (ProbComp S) (draw ⟨.inl ⟨⟩, rfl⟩)}[BadSeed G relIn relOut c o σ] ≤
      ε ⟨.inl ⟨⟩, rfl⟩) :
    RBRKnowledgeTree oracleRoles (combineClaimsProtocolSpec S) W
      (fun w => ((c, o), w) ∈ relIn) (fun _ => W)
      (fun tr w => (oracleVerifier (combineClaims (Stmt := Stmt) (B := B) G W)).validAcceptance
        (c, o) tr {o' | (o', w) ∈ relOut}) draw ε :=
  .oracleChallenge (fun _ => W) (fun σ w => ((combinedClaim G c σ, o), w) ∈ relOut)
    (fun _ => id) hbound fun σ => .done id fun w hv => by
      have ha := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hv
      exact ha.2

/-- **The knowledge state function of `combineClaims`.** At the claim `(c, o)`, it is the
knowledge tree `combineClaimsTree`, with the uniform draw and the error `⊤`. The state before the
seed is the input relation. The state after the seed `σ` at the state `w` is that the combined
claim at `σ` is in the output relation at `w`. Every extraction map keeps the state, so its
extractor is the identity (`Batching.combineClaims_extractAlong`). -/
def combineClaimsKnowledgeStateFunction :
    (oracleVerifier (combineClaims (Stmt := Stmt) (B := B) G W)).KnowledgeStateFunction
      (fun x w => (x, w) ∈ relIn) (fun _ _ o (w : W) => (o, w) ∈ relOut) :=
  RBRKnowledgeCert.toKnowledgeStateFunction _ _ fun stmt =>
    .ofTree <| combineClaimsTree G relIn relOut ⟨uniformDraw _⟩ (fun _ => ⊤) stmt.1 stmt.2
      le_top

end KnowledgeStateFunction

/-! ### The extractor -/

section Extractor

variable [Fintype ℓ] [Semiring F] [SampleableType S] {G : Generator S ℓ F}
  {relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W)}
  {relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W)}

/-- **The extractor of `combineClaims` keeps the state.** Along every transcript, the knowledge
state function extracts the output state `w` as the input state `w`. This is the read-back
theorem of the extractor: it is the identity on `W`, whatever the generator and the relations. -/
theorem combineClaims_extractAlong (stmt : ((i : ℓ) → F × Stmt i) × B.Data)
    (tr : OracleTranscript (combineClaimsProtocolSpec S)) (w : W) :
    (combineClaimsKnowledgeStateFunction G relIn relOut).extractAlong stmt tr w = some w := by
  obtain ⟨_, ⟨⟩⟩ := tr
  rfl

end Extractor

/-! ### Knowledge soundness -/

section Soundness

variable [Fintype ℓ] [Ring F] [SampleableType S] {G : Generator S ℓ F}
  {relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W)}
  {relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W)}

/-- **The local bound of `combineClaims`.** Suppose that the step has a reference vector, and that
the weights of a uniform seed are orthogonal to each fixed nonzero vector with probability at most
`ε`. Then the knowledge state function of `combineClaims` is locally bounded with the error `ε`
at its seed. -/
theorem combineClaimsKnowledgeStateFunction_locallyBounded
    (h : HasReferenceVector G relIn relOut) {ε : ℝ≥0∞}
    (hG : ∀ v : ℓ → F, v ≠ 0 → Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (combineClaimsKnowledgeStateFunction G relIn relOut).LocallyBoundedOfNodes
      ⟨uniformDraw (combineClaimsProtocolSpec S)⟩ (fun _ => ε) := by
  rintro ⟨c, o⟩ _ _ pathPrefix hr history
  cases pathPrefix with
  | root =>
    let T := combineClaimsTree G relIn relOut ⟨uniformDraw (combineClaimsProtocolSpec S)⟩
      (fun _ => ε) c o (prEvent_badSeed_le h hG c o)
    exact T.stateAt_challengeBound (.root _) hr history
  | down _ tail => cases tail

/-- **Round-by-round knowledge soundness of `combineClaims`**, with error `ε` at the seed, for
every type `W` of prover state. Suppose that the step has a reference vector, and that the weights
of a uniform seed are orthogonal to each fixed nonzero vector with probability at most `ε`. Then the
oracle verifier of `combineClaims G W` is round-by-round knowledge sound with the error `ε` at its
seed, with the knowledge state function `combineClaimsKnowledgeStateFunction`, whose extractor
keeps the state. -/
theorem combineClaims_rbrKnowledgeSoundness
    (h : HasReferenceVector G relIn relOut) {ε : ℝ≥0∞}
    (hG : ∀ v : ℓ → F, v ≠ 0 → Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (oracleVerifier (combineClaims (Stmt := Stmt) (B := B) G W)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut)
      ⟨uniformDraw (combineClaimsProtocolSpec S)⟩ (fun _ => ε) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded _ _ _ _ _).mpr
    ⟨_, combineClaimsKnowledgeStateFunction_locallyBounded h hG⟩

/-- **Round-by-round knowledge soundness of `combineClaims` with a zero-evading generator**, over
a field: the error at the seed is the zero-evasion error `ε` of `G`
(`CoreDefinitions.IsZeroEvadingGenerator.prob_le`). -/
theorem combineClaims_rbrKnowledgeSoundness_of_isZeroEvading {F : Type} [Field F]
    {G : Generator S ℓ F}
    {relIn : Set (((((i : ℓ) → F × Stmt i)) × B.Data) × W)}
    {relOut : Set ((((F × (ℓ → F) × ((i : ℓ) → Stmt i))) × B.Data) × W)}
    (h : HasReferenceVector G relIn relOut) {ε : unitInterval} (hG : IsZeroEvadingGenerator G ε) :
    (oracleVerifier (combineClaims (Stmt := Stmt) (B := B) G W)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut)
      ⟨uniformDraw (combineClaimsProtocolSpec S)⟩ (fun _ => ENNReal.ofReal ε) := by
  exact combineClaims_rbrKnowledgeSoundness h hG.prob_le

end Soundness

/-! ### Batching by powers with any output map -/

section Batch

open Interactive.Choreo (sampleChallenge sampleBadChallenge)

variable [Field F] {k : ℕ} {StmtIn StmtOut : Type}
  {value : StmtIn → Fin k → F} {out : StmtIn → F → F → StmtOut}
  {relIn : Set ((StmtIn × B.Data) × W)} {relOut : Set ((StmtOut × B.Data) × W)}

/-- **Batching by powers with any output map.** The statement `s` claims the values
`value s : Fin k → F`. The verifier draws one field element `ρ`, and the output statement is
`out s ρ t`, where `t = (1, ρ, …, ρ^(k-1)) ⬝ᵥ value s` is the combination of the claimed values
with the weights of `CoreDefinitions.powerBatchGenerator F k`. The oracles pass through unchanged,
and the prover's private state has type `W`. `combineByPowers` returns the combined target, the
weights and all public statements. `batch` records one always-passing check and calls `out s ρ t`
with the original statement, the seed and the combined target. This lets `out` use the seed even
when the weights do not determine it, as happens for a single claim. It is
`Choreo.sampleChallenge` with the check that always passes. -/
def batch (B : OracleBundle) (F : Type) [Field F] (k : ℕ) {StmtIn StmtOut : Type}
    (value : StmtIn → Fin k → F) (out : StmtIn → F → F → StmtOut) (W : Type := Unit) :
    Choreo.OracleScript StmtIn B StmtOut B
      (OracleProtocolSpec.challenge F OracleProtocolSpec.done) W W :=
  sampleChallenge F (fun _ => true) fun s ρ => out s ρ (powerBatchGenerator F k ρ ⬝ᵥ value s)

variable (relIn relOut) in
/-- **The reference vector of a batching step at one claim.** The claim `(s, o)` has a vector
`a : Fin k → F`, fixed before the state `w` and the seed `ρ`. Every pair `(w, ρ)` with `w` outside
the input relation at `(s, o)` and the output of `batch` at `ρ` in the output relation at `w`
makes `a` differ from the claimed values `value s`, and makes the two combinations
`(1, ρ, …, ρ^(k-1)) ⬝ᵥ value s` and `(1, ρ, …, ρ^(k-1)) ⬝ᵥ a` equal. -/
def HasReferenceVectorAt (value : StmtIn → Fin k → F) (out : StmtIn → F → F → StmtOut)
    (s : StmtIn) (o : B.Data) : Prop :=
  ∃ a : Fin k → F, ∀ (w : W) (ρ : F), ((s, o), w) ∉ relIn →
    ((out s ρ (powerBatchGenerator F k ρ ⬝ᵥ value s), o), w) ∈ relOut →
      a ≠ value s ∧ powerBatchGenerator F k ρ ⬝ᵥ value s = powerBatchGenerator F k ρ ⬝ᵥ a

/-- **Completeness of batching by powers with any output map.** Suppose that every claim `(s, o)`
in the input relation at the state `w` has its output at every seed in the output relation at the
same state. Then `batch` is perfectly complete. -/
theorem batch_perfectlyComplete
    (h : ∀ s o w, ((s, o), w) ∈ relIn →
      ∀ ρ, ((out s ρ (powerBatchGenerator F k ρ ⬝ᵥ value s), o), w) ∈ relOut) :
    PerfectlyComplete (batch B F k value out W) relIn relOut := by
  apply sampleChallenge_perfectlyComplete
  exact fun s o w hin => ⟨rfl, h s o w hin⟩

variable (relIn relOut) in
/-- **The knowledge state function of `batch`.** It is the one of the checked challenge
`Choreo.sampleChallengeKnowledgeStateFunction`. The state before the seed is the input relation.
The state after the seed `ρ` at the state `w` is that the output `out s ρ t` is in the output
relation at `w`. Every extraction map keeps the state, so its extractor is the identity
(`Batching.batch_extractAlong`). -/
def batchKnowledgeStateFunction (value : StmtIn → Fin k → F)
    (out : StmtIn → F → F → StmtOut) [SampleableType F] :
    (oracleVerifier (batch B F k value out W)).KnowledgeStateFunction
      (fun x w => (x, w) ∈ relIn) (fun _ _ o (w : W) => (o, w) ∈ relOut) :=
  sampleChallengeKnowledgeStateFunction (C := F) (check := fun _ => true)
    (f := fun s ρ => out s ρ (powerBatchGenerator F k ρ ⬝ᵥ value s))

/-- **The extractor of `batch` keeps the state.** Along every transcript, the knowledge state
function of `batch` extracts the output state `w` as the input state `w`. -/
theorem batch_extractAlong [SampleableType F] (stmt : StmtIn × B.Data)
    (tr : OracleTranscript (OracleProtocolSpec.challenge F OracleProtocolSpec.done)) (w : W) :
    (batchKnowledgeStateFunction relIn relOut value out).extractAlong stmt tr w = some w := by
  exact sampleChallengeKnowledgeStateFunction_extractAlong stmt tr w

/-- **At most `k - 1` seeds are bad at one claim**, for any output map. Suppose that the claim
`(s, o)` has a reference vector (`Batching.HasReferenceVectorAt`). Then at most `k - 1` seeds `ρ`
are bad at `(s, o)`, that is, `Choreo.sampleBadChallenge` holds for at most `k - 1` seeds. If some
seed is bad, every bad seed is a root of the same nonzero polynomial of degree less than `k`.
Otherwise no seed is bad. The other claims need no reference vector. -/
theorem card_badBatch_le [Finite F] (s : StmtIn) (o : B.Data)
    (h : HasReferenceVectorAt relIn relOut value out s o) :
    Nat.card {ρ : F // sampleBadChallenge relIn relOut
      (fun s ρ => out s ρ (powerBatchGenerator F k ρ ⬝ᵥ value s)) s o ρ} ≤ k - 1 := by
  classical
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨a, ha⟩ := h
  by_cases heq : a = value s
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ρ _ ⟨w, hin, hout⟩
    exact (ha w ρ hin hout).1 heq
  · have hne : value s - a ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    refine (Finset.card_le_card ?_).trans
      (Polynomial.card_powerBatch_eq_zero_le _ (Function.ne_iff.mp hne))
    intro ρ hρ
    obtain ⟨w, hin, hout⟩ := (Finset.mem_filter.mp hρ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (value s - a) ⬝ᵥ powerBatchGenerator F k ρ = 0
    rw [dotProduct_comm, dotProduct_sub, (ha w ρ hin hout).2, sub_self]

/-- **The local bound of `batch`.** Suppose that every claim `(s, o)` has a reference vector. Then
the knowledge state function of `batch` is locally bounded with the error `(k - 1) / |F|` at its
seed. -/
theorem batchKnowledgeStateFunction_locallyBounded [SampleableType F]
    (h : ∀ s o, HasReferenceVectorAt relIn relOut value out s o) :
    (batchKnowledgeStateFunction relIn relOut value out (B := B) (W := W)).LocallyBoundedOfNodes
      ⟨uniformDraw (OracleProtocolSpec.challenge F OracleProtocolSpec.done)⟩
      (fun _ => ((k - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) := by
  apply sampleChallengeKnowledgeStateFunction_locallyBounded (k - 1)
  exact fun s o _ => card_badBatch_le s o (h s o)

/-- **Round-by-round knowledge soundness of batching by powers with any output map**, at the error
`(k - 1) / |F|`, for every type `W` of prover state. Suppose that every claim `(s, o)` has a true
vector. Then the oracle verifier of `batch` is round-by-round knowledge sound with the error
`(k - 1) / |F|` at its seed, with the knowledge state function `batchKnowledgeStateFunction`,
whose extractor keeps the state. -/
theorem batch_rbrKnowledgeSoundness [SampleableType F]
    (h : ∀ s o, HasReferenceVectorAt relIn relOut value out s o) :
    (oracleVerifier (batch B F k value out W)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut)
      ⟨uniformDraw (OracleProtocolSpec.challenge F OracleProtocolSpec.done)⟩
      (fun _ => ((k - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) := by
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded _ _ _ _ _).mpr
    ⟨_, batchKnowledgeStateFunction_locallyBounded h⟩

end Batch

/-! ### Batching by powers -/

section Powers

variable [Field F] {k : ℕ} {Stmt : Fin k → Type}

/-- **Batching by powers.** The verifier draws one field element `σ`, and it combines `k` claims
with the weights `(1, σ, …, σ^(k-1))`. It is `combineClaims` with the powers generator
`CoreDefinitions.powerBatchGenerator F k`, and the prover's private state has type `W`. -/
abbrev combineByPowers (F : Type) [Field F] (k : ℕ) {Stmt : Fin k → Type} {B : OracleBundle}
    (W : Type := Unit) :
    Choreo.OracleScript ((i : Fin k) → F × Stmt i) B
      (F × (Fin k → F) × ((i : Fin k) → Stmt i)) B (combineClaimsProtocolSpec F) W W :=
  combineClaims (powerBatchGenerator F k) W

variable {relIn : Set (((((i : Fin k) → F × Stmt i)) × B.Data) × W)}
  {relOut : Set ((((F × (Fin k → F) × ((i : Fin k) → Stmt i))) × B.Data) × W)}

/-- **Completeness of batching by powers.** Suppose that every claim in the input relation at the
state `w` has its combined claim at every seed in the output relation at the same state. Then
batching by powers is perfectly complete. -/
theorem combineByPowers_perfectlyComplete
    (h : ∀ c o w, ((c, o), w) ∈ relIn →
      ∀ σ, ((combinedClaim (powerBatchGenerator F k) c σ, o), w) ∈ relOut) :
    PerfectlyComplete (combineByPowers (Stmt := Stmt) (B := B) F k W) relIn relOut :=
  combineClaims_perfectlyComplete_of_forall _ W h

/-- **At most `k - 1` seeds are bad at one claim.** Take a claim `(c, o)` and suppose that it has
a reference vector `a`, fixed before the state `w` and the seed `σ`: every bad pair makes `a` differ
from the claimed targets and makes the two combinations equal. Then at most `k - 1` seeds are bad
at `(c, o)`. The other claims need no reference vector. If some seed is bad, every bad seed is a
root of the same nonzero polynomial of degree less than `k`, given by the difference of the claimed
targets and `a`. Otherwise no seed is bad. -/
theorem card_badSeed_combineByPowers_le_of_exists [Finite F]
    (c : (i : Fin k) → F × Stmt i) (o : B.Data)
    (h : ∃ a : Fin k → F, ∀ (w : W) (σ : F), ((c, o), w) ∉ relIn →
      ((combinedClaim (powerBatchGenerator F k) c σ, o), w) ∈ relOut →
        a ≠ (fun i => (c i).1) ∧
          powerBatchGenerator F k σ ⬝ᵥ (fun i => (c i).1) = powerBatchGenerator F k σ ⬝ᵥ a) :
    Nat.card {σ : F // BadSeed (powerBatchGenerator F k) relIn relOut c o σ} ≤ k - 1 := by
  exact card_badBatch_le (StmtIn := (i : Fin k) → F × Stmt i) (k := k)
    (relIn := relIn) (relOut := relOut)
    (value := fun c i => (c i).1)
    (out := fun c σ t => (t, powerBatchGenerator F k σ, fun i => (c i).2)) c o h

/-- **At most `k - 1` seeds are bad.** Suppose that the batching by powers has a reference vector.
Then at most `k - 1` seeds `σ` are bad at each claim `(c, o)`. If some seed is bad, every bad seed
is a root of the same nonzero polynomial of degree less than `k`, given by the difference of the
claimed targets and the reference vector. Otherwise no seed is bad. -/
theorem card_badSeed_combineByPowers_le [Finite F]
    (h : HasReferenceVector (powerBatchGenerator F k) relIn relOut)
    (c : (i : Fin k) → F × Stmt i) (o : B.Data) :
    Nat.card {σ : F // BadSeed (powerBatchGenerator F k) relIn relOut c o σ} ≤ k - 1 := by
  exact card_badSeed_combineByPowers_le_of_exists c o (h c o)

/-- **Round-by-round knowledge soundness of batching by powers**, at the error `(k - 1) / |F|`,
for every type `W` of prover state. Suppose that the step has a reference vector. Then the oracle
verifier of `combineByPowers F k W` is round-by-round knowledge sound with the error
`(k - 1) / |F|` at its seed, and its extractor is the identity on `W`. -/
theorem combineByPowers_rbrKnowledgeSoundness [SampleableType F]
    (h : HasReferenceVector (powerBatchGenerator F k) relIn relOut) :
    (oracleVerifier (combineByPowers (Stmt := Stmt) (B := B) F k W)).rbrKnowledgeSoundnessOfNodes
      (fun x w => (x, w) ∈ relIn) (fun _ _ o w => (o, w) ∈ relOut)
      ⟨uniformDraw (combineClaimsProtocolSpec F)⟩
      (fun _ => ((k - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) := by
  let := Fintype.ofFinite F
  apply combineClaims_rbrKnowledgeSoundness h
  rw [Nat.card_eq_fintype_card]
  exact prob_dotProduct_powerBatchGenerator_eq_zero_le

/-- **Knowledge soundness of batching by powers for the claim languages.** Take the families of
true claims (`claimsLanguage`) as the input relation and the true combined claims
(`combinedLanguage`) as the output relation, each at every state `w : W`. Then batching by powers
is round-by-round knowledge sound at `(k - 1) / |F|`, whatever the type `W` of the prover's
state. -/
theorem combineByPowers_rbrKnowledgeSoundness_claimsLanguage [SampleableType F]
    (value : (i : Fin k) → Stmt i → B.Data → F) :
    (oracleVerifier (combineByPowers (Stmt := Stmt) (B := B) F k W)).rbrKnowledgeSoundnessOfNodes
      (fun x (_ : W) => x ∈ claimsLanguage value)
      (fun _ _ o (_ : W) => o ∈ combinedLanguage value)
      ⟨uniformDraw (combineClaimsProtocolSpec F)⟩
      (fun _ => ((k - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) := by
  exact combineByPowers_rbrKnowledgeSoundness (hasReferenceVector_claimsLanguage value _)

end Powers

end Batching
