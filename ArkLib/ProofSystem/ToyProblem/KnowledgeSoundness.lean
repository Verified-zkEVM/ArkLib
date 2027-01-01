/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.ProofSystem.ToyProblem.RoundByRound

/-!
# Knowledge soundness of the toy problem

This file proves knowledge soundness of Constructions 6.2 and 6.9 of [ABF26] on the interaction
layer, with named straight-line extractors. Each extractor applies a *transition*, a map from the
input, the challenge `γ` and a message `g` to a pair of messages, and draws no coins.

For Construction 6.9 the knowledge error equals the round-by-round error at `γ`, so the generic
implication from round-by-round knowledge soundness applies
(`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing_le`).

For Construction 6.2 that implication gives the sum `gammaError + (1 - δ)^t` of the two node errors.
The legacy theorem has the sharper error `(1 - δ)^t + gammaError * (1 - (1 - δ)^t)`: a run passes
either through the bad event at `γ`, or avoids it and then meets the bad event at `xs`, whose
probability is at most `(1 - δ)^t` given the first stage. This file proves the general form of
that bound, for any oracle protocol that starts with a challenge
(`ToyProblem.nonAdaptiveKnowledgeSoundnessWithExtractor_challengeFirst`).

The theorems for Construction 6.2 are the knowledge soundness of [ABF26] Lemma 6.6, and those
for Construction 6.9 are the knowledge soundness of [ABF26] Lemma 6.10. They bound probabilities
only. The paper's lemmas also state that the extractor runs in time `O(enc_C + ecor_C)`; no
theorem here makes a claim about extraction time.

## Main definitions

* `ToyProblem.Spec.transitionStraightlineExtractor`: the straight-line extractor of
  Construction 6.2 that applies a transition to the input, `γ` and the prover's message `g`.
* `ToyProblem.Spec.choiceStraightlineExtractor`: the same extractor with the noncomputable choice
  transition `Spec.choiceTransition`.
* `ToyProblem.SimplifiedIOR.transitionStraightlineExtractor`: the straight-line extractor of
  Construction 6.9 that applies a transition to the input, `γ` and the output witness.

## Main statements

* `ToyProblem.prEvent_run_le_receiverRoot`,
  `ToyProblem.oracleVerifier_prEvent_run_le_challengeFirst`: the two-stage bound
  `e₂ + e₁ * (1 - e₂)` on an escaping run whose first move is a challenge.
* `ToyProblem.nonAdaptiveKnowledgeSoundnessWithExtractor_challengeFirst`: the same bound on the
  knowledge error of the extractor of a locally bounded knowledge state function.
* `ToyProblem.Spec.oracleVerifier_knowledgeSoundnessWith_of_transition_failure_prob_le`:
  knowledge soundness of Construction 6.2 with a transition that fails at `γ` with probability at
  most `gammaError`, with error `(1 - δ)^t + gammaError * (1 - (1 - δ)^t)`.
* `ToyProblem.Spec.oracleVerifier_knowledgeSoundnessWith_choiceStraightlineExtractor`,
  `ToyProblem.Spec.oracleVerifier_knowledgeSoundness_winningSetUpperBound`: the same with the
  choice transition, with error `winningSetUpperBound encode δ t`.
* `ToyProblem.SimplifiedIOR.knowledgeSoundnessWith_of_transition_failure_prob_le`: knowledge
  soundness of Construction 6.9 with error `gammaError`.
* `ToyProblem.Spec.simplifiedOracleVerifier_knowledgeSoundnessWith_choiceTransition`,
  `ToyProblem.SimplifiedIOR.verifier_knowledgeSoundness`: the same with the choice transition,
  with errors `winningSetDensity encode δ` and `certifiedGammaError C δ`.

## Implementation notes

* **Where the two-stage bound lives.** The two-stage bound is a general statement about oracle
  verifiers and belongs next to `OracleVerifier.prEvent_run_le_of_escape`. It is stated here
  because this port may change only the toy-problem files.
* **Uniform challenges.** The knowledge-soundness statements use the uniform draw
  (`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor`) and hold for every output decoder.

## Verified reduction and numeric bounds

What is verified here is the **reduction**, with a **symbolic** error. The headline declarations
of `ProofSystem/ToyProblem/` (completeness, the plain and round-by-round knowledge-soundness
theorems, the named-extractor contracts, the attack lower bounds, and the actual-vs-certified
bridges) depend only on `propext`, `Classical.choice`, and `Quot.sound`. The knowledge error of
the interleaved Reed–Solomon instance, `(1-δ)^t + (ε_mca(C,δ) + |Λ(C^{≡2},δ)|/|F|)·(1 - (1-δ)^t)`,
keeps the bracket **opaque**: `ε_mca` and `Λ` are the definitions of `ProximityGap/Errors.lean`
and `Code.Lambda`, not numerals. Nothing in this directory evaluates them.

Numeric values for the bracket come from the MCA and CA capacity bounds under
`Data/CodingTheory/ProximityGap/CapacityBounds`. Several of those are proved, including the
Johnson-range MCA input `rs_mcaError_le_in_johnson_range`, proved via [DKT26] with the printed
constant from [BCHKS25] Theorem 4.6. Other catalogue entries remain external assumptions. That
subtree is deliberately outside this directory's import cone, so no toy-problem theorem can
silently acquire a numeric claim. The theorems therefore apply at production parameter sizes,
since they are parametric in `C`, `δ` and `t`, but no numeric error value is proved in-tree at any
production shape. For the interleaved Reed–Solomon profile, `Impl/IRS.lean` spells out the
remaining composition of proved inputs.

## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
  Agreement*][ABF26], Constructions 6.2 and 6.9, Lemmas 6.6 and 6.10.
* [BCHKS25] Theorem 4.6 (Johnson-range printed constant).
* [DKT26] (proof of the Johnson-range MCA bound).
-/

@[expose] public section

universe uA v

namespace ToyProblem

open Interactive Interaction OracleComp OracleSpec MeasureTheory
open PFunctor FreeM Interaction.TwoParty.Lens
open scoped NNReal ENNReal

section TwoStage

/-- The arithmetic of the two-stage bound: if an event has probability `P` at most `e₁`, its
complement has probability `Q`, and the continuation after the complement has probability at most
`e₂ ≤ 1`, the total `P + e₂ * Q` is at most `e₂ + e₁ * (1 - e₂)`. -/
private theorem add_mul_le_convex {P Q e₁ e₂ : ℝ≥0∞} (hPQ : P + Q ≤ 1) (hP : P ≤ e₁)
    (he₂ : e₂ ≤ 1) : P + e₂ * Q ≤ e₂ + e₁ * (1 - e₂) := by
  have hP1 : P ≤ 1 := le_trans le_self_add hPQ
  have hQ : Q ≤ 1 - P := ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top hP1)
    hPQ
  refine (add_le_add le_rfl (mul_le_mul_right hQ e₂)).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_left hP (1 - e₂)))
  lift P to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hP1
  lift e₂ to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top he₂
  have hP1' : P ≤ 1 := by exact_mod_cast hP1
  have he₂' : e₂ ≤ 1 := by exact_mod_cast he₂
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_mul,
    ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add]
  congr 1
  apply NNReal.eq
  push_cast [NNReal.coe_sub hP1', NNReal.coe_sub he₂']
  ring

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}

/-- **The two-stage run bound.** Consider a run whose first move `a` is a challenge, interpreted
statelessly by `H`, with the same hypotheses as `prEvent_run_le`. Suppose that the root node error
is at most `e₁`, and that on every path below the root the summed node errors are at most
`e₂ ≤ 1`. Then the event `ev` has probability at most `e₂ + e₁ * (1 - e₂)`. The proof splits on
the flip at the root: it has probability at most `e₁`, and when it does not happen the run below
the root gives `ev` probability at most `e₂` (`prEvent_run_le`). -/
theorem prEvent_run_le_receiverRoot {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {ι β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec m) (ev : β → Prop) {a : P.A} {next : P.B a → FreeM P PUnit}
    (hown : owner roles a = .receiver)
    {ProverOut : Generic.Transcript roles (.liftBind a next) → Type}
    (G : ∀ {t' : FreeM P PUnit}, (pathPrefix : Cursor.Spine (.liftBind a next) t') →
      PartialTranscriptAt roles pathPrefix → Prop)
    (draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp)
    (ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞)
    (d : (c : ChallengeNode roles (.liftBind a next)) →
      OracleComp spec (challengeSpec roles (.liftBind a next) c))
    (k : (tr : Generic.Transcript roles (.liftBind a next)) → ProverOut tr → OracleComp spec β)
    (hd : ∀ c (event : challengeSpec roles (.liftBind a next) c → Prop),
      Pr{let x ← simulateQ H (d c)}[event x] = Pr{let x ← draw c}[event x])
    (hlocal : ∀ (a' : P.A) (next' : P.B a' → FreeM P PUnit)
      (pathPrefix : Cursor.Spine (.liftBind a next) (.liftBind a' next'))
      (h : owner roles a' = .receiver) (history : PartialTranscriptAt roles pathPrefix),
      Pr{let x ← sampleAt roles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (roles.toFunB a' x) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history x)] ≤ ε (spineChallenge roles
            pathPrefix h))
    (hk : ∀ tr out, ¬ EscapeAlong roles (.liftBind a next) G tr →
      Pr{let y ← simulateQ H (k tr out)}[ev y] = 0)
    {e₁ e₂ : ℝ≥0∞} (he₁ : ε ⟨.inl ⟨⟩, hown⟩ ≤ e₁)
    (he₂ : ∀ b (path : Path (next b)),
      ∑ c ∈ challengeNodesOn roles (next b) path, ε ⟨.inr ⟨b, c.val⟩, c.property⟩ ≤ e₂)
    (he₂_le : e₂ ≤ 1)
    (p : Focal roles (OracleComp spec) (.liftBind a next) ProverOut) :
    Pr{let y ← simulateQ H (Interaction.TwoParty.Lens.run (.liftBind a next) p
      (sampler roles _ d) >>= fun r => k r.1 r.2.1)}[ev y] ≤ e₂ + e₁ * (1 - e₂) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : OracleComp spec ((x : Move roles a) →
      Focal roles (OracleComp spec) (next (roles.toFunB a x)) (fun tr => ProverOut ⟨x, tr⟩)),
      cast (congrArg (fun r => OracleComp spec (Choice .focal r (Move roles a)
        (fun x => Focal roles (OracleComp spec) (next (roles.toFunB a x))
          (fun tr => ProverOut ⟨x, tr⟩)))) hown) p = q := ⟨_, rfl⟩
  rw [run_sampler_receiver hown, hq, simulateQ_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun f => ?_
  rw [simulateQ_bind]
  let flip : Move roles a → Prop := fun x =>
    ¬ G (.root _) ⟨⟩ ∧ G (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩
  refine (prEvent_bind_le_prEvent_add_mul_prEvent_not _ _ flip ev (ε := e₂)
    fun x hx => ?_).trans ?_
  · refine (prEvent_run_le H ev (next (roles.toFunB a x))
      (fun pathPrefix history => G (.down (roles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩, history⟩)
      ⟨fun c => draw ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩⟩
      (fun c => ε ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩)
      (fun c : ChallengeNode roles (next (roles.toFunB a x)) =>
        d ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩) (fun tr out => k ⟨x, tr⟩ out)
      (fun c event => hd ⟨.inr ⟨roles.toFunB a x, c.val⟩, c.property⟩ event)
      (fun a' next' pathPrefix h history =>
        hlocal a' next' (.down _ pathPrefix) h ⟨⟨x, rfl⟩, history⟩)
      (fun tr out hne => hk ⟨x, tr⟩ out fun hesc =>
        hesc.elim (fun h => hx ⟨h.2.1, h.2.2⟩) hne) (f x)).trans (iSup_le (he₂ _))
  · have hroot : sampleAt roles draw (.root _) hown = (draw ⟨.inl ⟨⟩, hown⟩ : ProbComp
        (Move roles a)) := LawfulFunctor.id_map _
    have hflip := hlocal a next (.root _) hown ⟨⟩
    rw [hroot] at hflip
    have hP : Pr{let x ← simulateQ H (d ⟨.inl ⟨⟩, hown⟩)}[flip x] ≤ e₁ :=
      (hd ⟨.inl ⟨⟩, hown⟩ flip).le.trans (hflip.trans he₁)
    refine add_mul_le_convex ?_ hP he₂_le
    exact (prEvent_add_prEvent_not_eq_prEvent_true _ _).le.trans (prEvent_le_one _)

/-- The extraction game of the straight-line extractor of a knowledge state function `F` runs the
verifier and then extracts from its outcome (`KnowledgeStateFunction.extractOutcome`). -/
theorem extractionGame_oracleStraightLineExtractor {protocol : OracleProtocolSpec}
    {StmtIn StmtOut WitIn DecodedWit : Type} {inputOracles outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit)}
    (F : V.KnowledgeStateFunction inputRelation outputRelation)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (stmt : StmtIn × inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    V.extractionGame D.witness F.oracleStraightLineExtractor stmt prover =
      (fun obs => (obs, F.extractOutcome D stmt obs)) <$> V.run stmt.1 stmt.2 prover := by
  rw [map_eq_bind_pure_comp]
  unfold OracleVerifier.extractionGame
  refine bind_congr fun obs => ?_
  rcases obs with ⟨tr, out, _ | t⟩
  · simp [KnowledgeStateFunction.extractOutcome]
  · cases hw : D.witness ⟨tr, out, some t⟩ t rfl <;>
      simp [KnowledgeStateFunction.extractOutcome, hw,
        KnowledgeStateFunction.oracleStraightLineExtractor]

variable {C : Type} {rest : OracleProtocolSpec} {StmtIn StmtOut : Type}
  {inputOracles outputOracles : OracleBundle}

/-- **The two-stage run bound for an oracle verifier.** Let `V` be an oracle verifier of a protocol
whose first move is a challenge of type `C`, and let every challenge be drawn fresh from `draw`.
Assume the hypotheses of `OracleVerifier.prEvent_run_le_of_escape`, that the error at the first
challenge is at most `e₁`, and that the summed node errors on every path after it are at most
`e₂ ≤ 1`. Then the event has probability at most `e₂ + e₁ * (1 - e₂)`. -/
theorem oracleVerifier_prEvent_run_le_challengeFirst
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.challenge C rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C rest) → ℝ≥0∞}
    {ProverOut : OracleTranscript (OracleProtocolSpec.challenge C rest) → Type}
    (V : OracleVerifier (OracleProtocolSpec.challenge C rest) StmtIn StmtOut inputOracles
      outputOracles)
    (G : ∀ {t : OracleProtocolSpec},
      (pathPrefix : Cursor.Spine (OracleProtocolSpec.challenge C rest) t) →
      PartialTranscriptAt oracleRoles pathPrefix → Prop)
    (localBound : ∀ a next
      (pathPrefix : Cursor.Spine (OracleProtocolSpec.challenge C rest) (.liftBind a next))
      (h : owner oracleRoles a = .receiver) (history : PartialTranscriptAt oracleRoles pathPrefix),
      Pr{let x ← sampleAt oracleRoles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (oracleRoles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc oracleRoles pathPrefix history x)] ≤
        ε (spineChallenge oracleRoles pathPrefix h))
    (stmt : StmtIn × inputOracles.Data)
    (event : Outcome oracleRoles (OracleProtocolSpec.challenge C rest) ProverOut
      (OracleVerifier.Output StmtOut outputOracles) → Prop)
    (escape : ∀ tr out, event ⟨tr, out, V.decisionOn stmt tr⟩ →
      EscapeAlong oracleRoles (OracleProtocolSpec.challenge C rest) G tr)
    {e₁ e₂ : ℝ≥0∞} (he₁ : ε ⟨.inl ⟨⟩, rfl⟩ ≤ e₁)
    (he₂ : ∀ b (path : Path rest),
      ∑ c ∈ challengeNodesOn oracleRoles rest path, ε ⟨.inr ⟨b, c.val⟩, c.property⟩ ≤ e₂)
    (he₂_le : e₂ ≤ 1)
    (prover : OracleProverStrategy unifSpec (OracleProtocolSpec.challenge C rest) ProverOut) :
    Pr{let obs ← (StatefulOracle.ofStateless draw).experiment (V.run stmt.1 stmt.2 prover)}[
      event obs] ≤ e₂ + e₁ * (1 - e₂) := by
  let spec := unifSpec + challengeSpec oracleRoles (OracleProtocolSpec.challenge C rest)
  let k : (tr : OracleTranscript (OracleProtocolSpec.challenge C rest)) → ProverOut tr →
      OracleComp spec (Outcome oracleRoles (OracleProtocolSpec.challenge C rest) ProverOut
        (OracleVerifier.Output StmtOut outputOracles)) :=
    fun tr out => pure ⟨tr, out, V.decisionOn stmt tr⟩
  have hrun : V.run stmt.1 stmt.2 prover =
      TwoParty.Lens.run (OracleProtocolSpec.challenge C rest)
        (prover.simulate ⟨fun q => liftM (spec.query (.inl q))⟩)
        (sampler oracleRoles (OracleProtocolSpec.challenge C rest)
          fun c => liftM (spec.query (.inr c))) >>=
        fun r => k r.1 r.2.1 := by
    rw [OracleVerifier.run_eq]
    rfl
  rw [experiment_ofStateless, hrun]
  refine prEvent_run_le_receiverRoot (QueryImpl.id' unifSpec + draw) event rfl G draw ε
    (fun c => liftM (spec.query (.inr c))) k ?_ localBound ?_ he₁ he₂ he₂_le _
  · intro c event
    rw [simulateQ_spec_query]
    rfl
  · intro tr out hne
    classical
    simp only [k, simulateQ_pure, LawfulApplicative.map_pure, prEvent_pure_prop]
    exact ite_eq_right fun accepts => (hne (escape tr out accepts)).elim

variable {WitIn DecodedWit : Type}
  {ProverOut : OracleTranscript (OracleProtocolSpec.challenge C rest) → Type}
  {V : OracleVerifier (OracleProtocolSpec.challenge C rest) StmtIn StmtOut inputOracles
    outputOracles}
  {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit)}
  {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.challenge C rest)) ProbComp}
  {ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C rest) → ℝ≥0∞}

/-- **Two-stage knowledge soundness.** Let `F` be a locally bounded knowledge state function of an
oracle verifier `V` whose protocol starts with a challenge. If the error at the first challenge is
at most `e₁` and the summed node errors on every later path are at most `e₂ ≤ 1`, then for every
output decoder `D` the straight-line extractor of `F` makes `V` non-adaptively knowledge sound with
error `e₂ + e₁ * (1 - e₂)`. This sharpens the sum `e₁ + e₂` of
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing`. -/
theorem nonAdaptiveKnowledgeSoundnessWithExtractor_challengeFirst
    (F : V.KnowledgeStateFunction inputRelation outputRelation) (bounded : F.LocallyBounded draw ε)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    {e₁ e₂ : ℝ≥0∞} (he₁ : ε ⟨.inl ⟨⟩, rfl⟩ ≤ e₁)
    (he₂ : ∀ b (path : Path rest),
      ∑ c ∈ challengeNodesOn oracleRoles rest path, ε ⟨.inr ⟨b, c.val⟩, c.property⟩ ≤ e₂)
    (he₂_le : e₂ ≤ 1) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractorUsing draw inputRelation outputRelation D
      F.oracleStraightLineExtractor (e₂ + e₁ * (1 - e₂)) := by
  unfold OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractorUsing
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff]
  simp only [OracleVerifier.nonAdaptiveStraightLine, OracleVerifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  intro stmt prover
  have marginal := OracleVerifier.nonAdaptiveStraightLine_marginal WitIn V (.ofStateless draw)
    D.witness F.oracleStraightLineExtractor stmt prover
  refine ⟨?_, le_rfl, ?_⟩
  · exact marginal
  let : MeasurableSpace (Outcome oracleRoles (OracleProtocolSpec.challenge C rest) ProverOut
    (OracleVerifier.Output StmtOut outputOracles) × Option WitIn) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete, extractionGame_oracleStraightLineExtractor,
    StatefulOracle.experiment_map, prEvent_map]
  refine oracleVerifier_prEvent_run_le_challengeFirst V
    (fun pathPrefix history => F.BadSeen stmt pathPrefix history)
    (fun a next pathPrefix h history =>
      F.prEvent_badSeen_flip_le (bounded stmt) a next pathPrefix h history) stmt _
    (fun tr out event => ?_) he₁ he₂ he₂_le prover
  exact F.escapeAlong_of_extractOutcome D stmt tr out (V.decisionOn stmt tr)
    (fun t _ ht _ related => ⟨t, ht, related⟩) event.1 event.2

end TwoStage

namespace Spec

open Interactive.Choreo Code InterleavedCode ProximityGap

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A]
  [DecidableEq F] [DecidableEq A] {k t : ℕ}

/-- **The transition extractor of Construction 6.2.** On the input `x` and the transcript
`(γ, g, xs)`, it returns `transition x γ g`. It ignores the output witness and draws no coins. -/
def transitionStraightlineExtractor
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k) :
    Extractor.OracleStraightLine (toyProtocolSpec ι F k t)
      (Statement (F := F) k × (∀ i, OracleStatement ι A i)) (Witness (F := F) k) OutputWitness :=
  fun x tr _ => OptionT.mk (pure (some (transition x tr.1 tr.2.1)))

/-- The straight-line extractor of the state function `rbrKnowledgeStateFunction` is the
transition extractor. -/
theorem oracleStraightLineExtractor_rbrKnowledgeStateFunction
    (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k) :
    (rbrKnowledgeStateFunction (t := t) encode δ transition).oracleStraightLineExtractor =
      transitionStraightlineExtractor transition := by
  funext x tr w
  obtain ⟨γ, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩ := tr
  simp only [KnowledgeStateFunction.oracleStraightLineExtractor]
  rw [rbrKnowledgeStateFunction_extractAlong]
  rfl

variable [SampleableType F] [SampleableType ι]

/-- **Knowledge soundness of Construction 6.2 with a transition**, from the
relaxed two-word relation `outputRelationFor encode δ` to the trivial output relation, with
uniform challenges. If the transition fails at `γ` with probability at most `gammaError`, then
for every output decoder the transition extractor has error
`(1 - δ)^t + gammaError * (1 - (1 - δ)^t)`. -/
theorem oracleVerifier_knowledgeSoundnessWith_of_transition_failure_prob_le
    (δ gammaError : ℝ≥0) (encode : (Fin k → F) → (ι → A))
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉ outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞))
    {ProverOut : OracleTranscript (toyProtocolSpec ι F k t) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output OutputStatement OracleBundle.empty) OutputWitness) :
    (oracleVerifier k t encode).nonAdaptiveKnowledgeSoundnessWithExtractor
      (outputRelationFor k encode δ) Set.univ D (transitionStraightlineExtractor transition)
      (((1 - δ) ^ t + gammaError * (1 - (1 - δ) ^ t) : ℝ≥0) : ℝ≥0∞) := by
  rw [← oracleStraightLineExtractor_rbrKnowledgeStateFunction encode δ transition,
    ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_one]
  refine nonAdaptiveKnowledgeSoundnessWithExtractor_challengeFirst _
    (locallyBounded_rbrKnowledgeStateFunction encode δ gammaError transition hgamma) D le_rfl
    ?_ ?_
  · rintro _ ⟨g, ⟨xs, ⟨⟩⟩⟩
    rw [sum_challengeNodesOn_sender rfl, sum_challengeNodesOn_receiver rfl]
    simp [knowledgeError]
  · exact ENNReal.coe_le_one_iff.2 (pow_le_one₀ zero_le tsub_le_self)

/-- **The choice extractor of Construction 6.2**: the transition extractor of the noncomputable
choice transition `choiceTransition encode δ`, which picks a witness of the relaxed two-word
relation by classical choice whenever one exists. The executable instance for interleaved
Reed–Solomon codes is `Impl.IRS.straightlineExtractor`. -/
noncomputable def choiceStraightlineExtractor [Fintype F] (encode : (Fin k → F) → (ι → A))
    (δ : ℝ≥0) :
    Extractor.OracleStraightLine (toyProtocolSpec ι F k t)
      (Statement (F := F) k × (∀ i, OracleStatement ι A i)) (Witness (F := F) k) OutputWitness :=
  transitionStraightlineExtractor (choiceTransition encode δ)

/-- **Knowledge soundness of Construction 6.2 with the choice extractor**, with uniform
challenges and error `winningSetUpperBound encode δ t`, for every output decoder. -/
theorem oracleVerifier_knowledgeSoundnessWith_choiceStraightlineExtractor [Fintype F]
    (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    {ProverOut : OracleTranscript (toyProtocolSpec ι F k t) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output OutputStatement OracleBundle.empty) OutputWitness) :
    (oracleVerifier k t (encode : (Fin k → F) → (ι → A))).nonAdaptiveKnowledgeSoundnessWithExtractor
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ) Set.univ D
      (choiceStraightlineExtractor (encode : (Fin k → F) → (ι → A)) δ)
      (winningSetUpperBound encode δ t) :=
  oracleVerifier_knowledgeSoundnessWith_of_transition_failure_prob_le δ
    (winningSetDensity encode δ) _ _ (choiceTransition_failure_sample_le encode δ) D

/-- **Knowledge soundness of Construction 6.2**: some straight-line extractor
achieves error `winningSetUpperBound encode δ t` with uniform challenges, for every output
decoder. It is `oracleVerifier_knowledgeSoundnessWith_choiceStraightlineExtractor` with the
extractor forgotten. -/
theorem oracleVerifier_knowledgeSoundness_winningSetUpperBound [Fintype F]
    (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    {ProverOut : OracleTranscript (toyProtocolSpec ι F k t) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output OutputStatement OracleBundle.empty) OutputWitness) :
    (oracleVerifier k t (encode : (Fin k → F) → (ι → A))).nonAdaptiveKnowledgeSoundness
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ) Set.univ D
      (winningSetUpperBound encode δ t) :=
  (OracleVerifier.nonAdaptiveKnowledgeSoundness_iff _ _ _ _ D _).mpr
    ⟨_, (OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff _ _ _ _ D _ _).mp
      (oracleVerifier_knowledgeSoundnessWith_choiceStraightlineExtractor encode δ D)⟩

end Spec

namespace SimplifiedIOR

open Interactive.Choreo Code InterleavedCode ProximityGap
open ToyProblem.Spec (Statement OracleStatement Witness GammaState)

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A]

variable (k : ℕ) in
/-- **The transition extractor of Construction 6.9.** On the input `x`, the transcript `γ` and the
output witness `g`, it returns `transition x γ g`. It draws no coins. -/
def transitionStraightlineExtractor
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k) :
    Extractor.OracleStraightLine (combinationProtocolSpec F)
      (Statement (F := F) k × (∀ i, OracleStatement ι A i)) (Witness (F := F) k)
      (OutputWitness (F := F) k) :=
  fun x tr w => OptionT.mk (pure (some (transition x tr.1 w)))

/-- The straight-line extractor of the state function `rbrKnowledgeStateFunction` is the
transition extractor. -/
theorem oracleStraightLineExtractor_rbrKnowledgeStateFunction {k : ℕ}
    (encode : (Fin k → F) → (ι → A)) (δ : ℝ≥0)
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k) :
    (rbrKnowledgeStateFunction encode δ transition).oracleStraightLineExtractor =
      transitionStraightlineExtractor k transition := by
  funext x tr w
  obtain ⟨γ, ⟨⟩⟩ := tr
  simp only [KnowledgeStateFunction.oracleStraightLineExtractor]
  rw [rbrKnowledgeStateFunction_extractAlong]
  rfl

variable [SampleableType F] {k : ℕ}

/-- **Knowledge soundness of Construction 6.9 with a transition**, from the
relaxed two-word relation to the relaxed one-word relation, with uniform challenges. If the
transition fails at `γ` with probability at most `gammaError`, then for every output decoder the
transition extractor has error `gammaError`. -/
theorem knowledgeSoundnessWith_of_transition_failure_prob_le
    (δ gammaError : ℝ≥0) (encode : (Fin k → F) → (ι → A))
    (transition : (Statement (F := F) k × (∀ i, OracleStatement ι A i)) →
      F → (Fin k → F) → Witness (F := F) k)
    (hgamma : ∀ x, Pr{let γ ← $ᵗ F}[∃ g, (x, transition x γ g) ∉
      Spec.outputRelationFor k encode δ ∧
      GammaState k encode δ x.1.1 x.1.2.1 x.1.2.2 (x.2 0) (x.2 1) γ g] ≤ (gammaError : ℝ≥0∞))
    {ProverOut : OracleTranscript (combinationProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (OutputStatement (F := F) k) (combinedSlot ι A).bundle)
      (OutputWitness (F := F) k)) :
    (oracleVerifier (ι := ι) (F := F) (A := A) k).nonAdaptiveKnowledgeSoundnessWithExtractor
      (Spec.outputRelationFor k encode δ) (outputRelationFor k encode δ) D
      (transitionStraightlineExtractor k transition) gammaError := by
  rw [← oracleStraightLineExtractor_rbrKnowledgeStateFunction encode δ transition]
  refine OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing_le
    _ (locallyBounded_rbrKnowledgeStateFunction encode δ gammaError transition hgamma) D ?_
  rintro ⟨γ, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver rfl]
  simp

end SimplifiedIOR

namespace Spec

open Interactive.Choreo Code InterleavedCode ProximityGap

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A] [SampleableType F]
  {k : ℕ}

/-- **Knowledge soundness of Construction 6.9 with the choice transition**, with uniform
challenges and error `winningSetDensity encode δ`, for every output decoder. -/
theorem simplifiedOracleVerifier_knowledgeSoundnessWith_choiceTransition [Fintype F]
    (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    {ProverOut : OracleTranscript (SimplifiedIOR.combinationProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (SimplifiedIOR.OutputStatement (F := F) k)
        (SimplifiedIOR.combinedSlot ι A).bundle) (SimplifiedIOR.OutputWitness (F := F) k)) :
    (SimplifiedIOR.oracleVerifier (ι := ι) (F := F) (A := A)
      k).nonAdaptiveKnowledgeSoundnessWithExtractor
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
      (SimplifiedIOR.outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ) D
      (SimplifiedIOR.transitionStraightlineExtractor k
        (choiceTransition (encode : (Fin k → F) → (ι → A)) δ))
      (winningSetDensity encode δ) :=
  SimplifiedIOR.knowledgeSoundnessWith_of_transition_failure_prob_le δ _ _ _
    (choiceTransition_failure_sample_le encode δ) D

end Spec

namespace SimplifiedIOR

open Interactive.Choreo Code InterleavedCode ProximityGap

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A] [SampleableType F]
  {k : ℕ}

/-- **Knowledge soundness of Construction 6.9**: if `encode` is an injective
linear map onto the code `C` and `δ` is below the minimum relative distance of `C`, some
straight-line extractor achieves error `certifiedGammaError C δ` with uniform challenges, for
every output decoder. The extractor is the choice extractor; the executable one for interleaved
Reed–Solomon codes is `Impl.IRS.simplifiedStraightlineExtractor`. -/
theorem verifier_knowledgeSoundness [DecidableEq A] [Fintype F] [Finite A]
    (C : ModuleCode ι F A) (δ : ℝ≥0) (encode : (Fin k → F) →ₗ[F] (ι → A))
    (hinj : Function.Injective encode) (hC : Set.range encode = (C : Set (ι → A)))
    (hδ_lt_min : δ < (minRelHammingDistCode (C : Set (ι → A)) : ℝ≥0))
    {ProverOut : OracleTranscript (combinationProtocolSpec F) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output (OutputStatement (F := F) k) (combinedSlot ι A).bundle)
      (OutputWitness (F := F) k)) :
    (oracleVerifier (ι := ι) (F := F) (A := A) k).nonAdaptiveKnowledgeSoundness
      (Spec.outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ) D
      (certifiedGammaError C δ) := by
  classical
  let _ := Fintype.ofFinite A
  exact (OracleVerifier.nonAdaptiveKnowledgeSoundness_iff _ _ _ _ D _).mpr
    ⟨_, (OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff _ _ _ _ D _ _).mp
      (knowledgeSoundnessWith_of_transition_failure_prob_le δ _ _ (Spec.choiceTransition _ δ)
        (Spec.gamma_round_game_bound k C δ encode hinj hC hδ_lt_min) D)⟩

end SimplifiedIOR

end ToyProblem
