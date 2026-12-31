/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.Security.Composition.Experiment
import ArkLib.Interactive.Security.ZeroKnowledge
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Honest-verifier view distributions

The examples compare a private bit with a disclosed witness and simulate an XOR reply to a
fresh challenge. The verifiers reject after the public view is complete.
-/

open PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal ProbabilityTheory

namespace Interactive.ZeroKnowledgeTests

/-- A protocol where the prover sends one bit and the interaction ends. -/
abbrev tree : ProtocolSpec := .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- The relation accepts either Boolean witness for the sole input statement. -/
abbrev input : Set (Unit × Bool) := Set.univ

/-- The one-message protocol has no challenge nodes. -/
instance (c : ChallengeNode plainRoles tree) : SampleableType (challengeSpec plainRoles tree c) :=
  nomatch c

/-- A probabilistic handler for the empty ambient oracle spec. -/
def emptyHandler : QueryImpl emptySpec ProbComp := ⟨fun q => nomatch q⟩

/-- The stateless world with no ambient oracle queries. -/
def world : StatefulOracle unifSpec emptySpec := .ofStateless emptyHandler

/-- A verifier that rejects after receiving the prover's bit. -/
def rejecting : Verifier emptySpec tree Unit Unit where
  verify _ _ := failure

/-- The prover executes `draw` and sends the resulting bit. The verifier rejects. -/
def sendBit (draw : OracleComp (unifSpec + emptySpec) Bool) :
    Proof emptySpec tree Unit Bool where
  prover _ _ := do
    let bit ← draw
    pure ⟨bit, pure ((), ())⟩
  verifier := rejecting

/-- The prover sends a uniform private bit. The verifier rejects. -/
def coinProof := sendBit (samplePrivateUniform Bool)

/-- The prover sends its witness bit. The verifier rejects. -/
def revealingProof : Proof emptySpec tree Unit Bool where
  prover _ bit := pure ⟨bit, pure ((), ())⟩
  verifier := rejecting

/-- The honest-verifier view whose sole message is `bit`. -/
def messageView (bit : Bool) : HonestVerifierView emptySpec tree :=
  ⟨⟨bit, ⟨⟩⟩, ⟨⟨bit, ⟨⟩⟩, rfl⟩, []⟩

private abbrev handler (protocol : ProtocolSpec) [∀ c, SampleableType (challengeSpec plainRoles
    protocol c)] :=
  QueryImpl.id' unifSpec + (emptyHandler + uniformSampleImpl (spec := challengeSpec plainRoles
    protocol))

private abbrev proverHandler (protocol : ProtocolSpec)
    [∀ c, SampleableType (challengeSpec plainRoles
    protocol c)] :
    QueryImpl (unifSpec + emptySpec) ProbComp :=
  ⟨fun q => simulateQ (handler protocol) (QueryImpl.proverWithCoins q)⟩

private theorem simulateQ_samplePrivateUniform_evalDist_eq (protocol : ProtocolSpec) [∀ c,
    SampleableType
    (challengeSpec plainRoles protocol c)] :
    simulateQ (proverHandler protocol) (samplePrivateUniform Bool) =ᵈ ($ᵗ Bool) := by
  unfold samplePrivateUniform
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' unifSpec), simulateQ_id']
  intro q
  change simulateQ (proverHandler protocol) (liftM ((unifSpec + emptySpec).query (.inl q))) = _
  rw [simulateQ_spec_query]
  exact simulateQ_spec_query (handler protocol) (.inl q)

/-- With the empty world, the honest-verifier experiment is direct simulation of the
view program with `handler s`. -/
private theorem honestVerifierView_eq_simulateQ {protocol : ProtocolSpec} [∀ c, SampleableType
    (challengeSpec
    plainRoles protocol c)]
    (P : Proof emptySpec protocol Unit Bool) (stmt : Unit) (w : Bool) :
    P.honestVerifierView world stmt w =
      simulateQ (handler protocol) (P.viewProgram stmt w) := by
  unfold Reduction.honestVerifierView world StatefulOracle.fresh
  erw [StatefulOracle.experiment_stateless_withImports (pure (PUnit.unit : PUnit)) _ _,
    LawfulMonad.pure_bind]

/-- A prover draw with a uniform bit distribution gives zero-error simulation by sampling the
message uniformly. -/
private theorem sendBit_hvzkWithSimulator (draw : OracleComp (unifSpec + emptySpec) Bool)
    (hdraw : simulateQ (proverHandler tree) draw =ᵈ ($ᵗ Bool)) :
    (sendBit draw).hvzkWithSimulator world input
    (fun _ => (some ∘ messageView) <$> ($ᵗ Bool)) (fun _ => 0) := by
  intro stmt w _
  suffices h : (sendBit draw).honestVerifierView world stmt w =ᵈ messageView <$> ($ᵗ Bool) by
    apply le_of_eq
    change ENNReal.ofReal (discreteTVDist (some <$> (sendBit draw).honestVerifierView world stmt w)
      ((some ∘ messageView) <$> ($ᵗ Bool))) = 0
    have hsim : (some ∘ messageView) <$> ($ᵗ Bool) = some <$> (messageView <$> ($ᵗ Bool)) := by
      simp only [Functor.map_map, Function.comp_def]
    rw [hsim, discreteTVDist.eq_zero_of_evalDistEq (h.map some), ENNReal.ofReal_zero]
  rw [honestVerifierView_eq_simulateQ, Reduction.viewProgram_eq_bind, simulateQ_bind,
    simulateQ_run_simulate_sampler]
  rw [run_node, sampler_message]
  simp only [tree, sendBit, Generic.ProverStrategy.simulate, simulateQ_bind, simulateQ_pure,
    run_pure, owner, plainRoles, step, Schedule.seq, Choice.map,
    bind_assoc, LawfulMonad.pure_bind, _root_.map_bind, LawfulApplicative.map_pure]
  change (simulateQ (proverHandler tree) draw >>= fun b =>
    (pure () : ProbComp Unit) >>= fun _ => pure (messageView b)) =ᵈ _
  simpa only [LawfulMonad.pure_bind, map_eq_bind_pure_comp, Function.comp_def] using
    hdraw.map messageView

/-- Sampling a uniform bit simulates the private-coin prover's view with zero error. -/
example : coinProof.hvzkWithSimulator world input
    (fun _ => (some ∘ messageView) <$> ($ᵗ Bool)) (fun _ => 0) :=
  sendBit_hvzkWithSimulator _ (simulateQ_samplePrivateUniform_evalDist_eq tree)

/-- A simulator that always sends false needs error at least one on the true witness. -/
example (ε : Unit → ℝ≥0∞) (h : revealingProof.hvzkWithSimulator world input
    (fun _ => pure (some (messageView false))) ε) : 1 ≤ ε () := by
  have bound := h () true trivial
  change ENNReal.ofReal (discreteTVDist (pure (some (messageView true)) : ProbComp _)
    (pure (some (messageView false)))) ≤ ε () at bound
  rwa [discreteTVDist.pure_pure_of_ne (by intro heq; cases heq), ENNReal.ofReal_one] at bound

/-- One simulator for both witnesses must incur error at least one half. -/
example (ε : Unit → ℝ≥0∞) (h : revealingProof.hvzk world input ε) :
    1 / 2 ≤ ε () := by
  obtain ⟨sim, hs⟩ := h
  let v (b : Bool) : ProbComp (Option (HonestVerifierView emptySpec tree)) :=
    pure (some (messageView b))
  have bound (b : Bool) : ENNReal.ofReal (discreteTVDist (v b) (sim ())) ≤ ε () :=
    hs () b trivial
  have ht := discreteTVDist.triangle (v false) (sim ()) (v true)
  rw [discreteTVDist.comm (sim ()) (v true),
    discreteTVDist.pure_pure_of_ne (by intro heq; cases heq)] at ht
  have he := ENNReal.ofReal_le_ofReal ht
  rw [ENNReal.ofReal_one, ENNReal.ofReal_add (discreteTVDist.nonneg _ _)
    (discreteTVDist.nonneg _ _)] at he
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    (by simpa only [mul_two] using he.trans (add_le_add (bound false) (bound true)))

/-- The statement `true` has one witness and `false` has an empty witness type. -/
abbrev DependentWitness (b : Bool) : Type := if b then Unit else Empty

/-- Every witness for a statement is related to it. A witness is tagged with the statement it is
for, and the relation asks that the tag is the statement. -/
def dependentInput : Set (Bool × ((b : Bool) × DependentWitness b)) := {x | x.2.1 = x.1}

/-- Every proof whose witness is tagged with its statement has a simulator with zero error. -/
example (P : Proof emptySpec tree Bool ((b : Bool) × DependentWitness b)) :
    P.hvzk world dependentInput (fun _ => 0) := by
  apply Reduction.hvzk_of_uniqueWitness (fun _ => pure (some (messageView false)))
  rintro b ⟨c, u⟩ ⟨d, v⟩ (hu : c = b) (hv : d = b)
  subst hv
  subst hu
  cases c
  · exact (show Empty from u).elim
  · exact congrArg (Sigma.mk true) (Subsingleton.elim (α := Unit) u v)

/-- A bit message, a bit challenge, and a final bit message. -/
abbrev xorTree : ProtocolSpec := .liftBind (.message Bool) fun _ =>
  .liftBind (.challenge Bool) fun _ => .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- The sole challenge in `xorTree` can be sampled as a Boolean. -/
instance (c : ChallengeNode plainRoles xorTree) : SampleableType (challengeSpec plainRoles xorTree
    c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType Bool)

/-- The prover sends a private uniform bit and replies with its XOR with the challenge.
The verifier rejects after the reply. -/
def xorProof : Proof emptySpec xorTree Unit Bool where
  prover _ _ := do
    let r ← samplePrivateUniform Bool
    pure ⟨r, pure (fun c => pure ⟨r ^^ c, pure ((), ())⟩)⟩
  verifier.verify _ _ := failure

/-- The honest-verifier view with first message `r`, challenge `c`, and reply `r ^^ c`. -/
def xorView (r c : Bool) : HonestVerifierView emptySpec xorTree :=
  let tr : Transcript xorTree := ⟨r, c, r ^^ c, ⟨⟩⟩
  ⟨tr.path, ⟨tr, rfl⟩, []⟩

/-- Two independent uniform bits simulate the private bit, fresh challenge and XOR reply. -/
example : xorProof.hvzkWithSimulator world input
    (fun _ => do let r ← $ᵗ Bool; let c ← $ᵗ Bool; pure (some (xorView r c))) (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq _, ENNReal.ofReal_zero]
  rw [honestVerifierView_eq_simulateQ, Reduction.viewProgram_eq_bind, simulateQ_bind,
    simulateQ_run_simulate_sampler]
  rw [run_node, sampler_message]
  simp only [↓run_node (l := plainRoles) (.challenge Bool), ↓run_node (l := plainRoles)
    (.message Bool),
    ↓run_pure]
  simp only [xorProof, Generic.ProverStrategy.simulate, simulateQ_bind, simulateQ_pure, owner,
    plainRoles, step, Schedule.seq, Choice.map, bind_assoc, LawfulMonad.pure_bind, _root_.map_bind,
    LawfulApplicative.map_pure]
  apply EvalDistEq.bind (simulateQ_samplePrivateUniform_evalDist_eq xorTree)
  intro r
  exact .refl _

private abbrev bitSpec : OracleSpec Unit := fun _ => Bool

private def bitWorld : StatefulOracle unifSpec bitSpec where
  State := Bool
  init := $ᵗ Bool
  impl := ⟨fun _ bit => pure (bit, bit)⟩

private def maskedProof : Proof bitSpec tree Unit Bool where
  prover _ wit := do
    let bit ← liftM ((unifSpec + bitSpec).query (.inr ()))
    pure ⟨wit ^^ bit, pure ((), ())⟩
  verifier.verify _ _ := do
    let _ ← liftM (bitSpec.query ())
    pure ()

private def maskedView (wit bit : Bool) : HonestVerifierView bitSpec tree :=
  let tr : Transcript tree := ⟨wit ^^ bit, ⟨⟩⟩
  ⟨tr.path, ⟨tr, rfl⟩, [⟨(), bit⟩]⟩

private theorem maskedProof_view (wit : Bool) :
    maskedProof.honestVerifierView bitWorld () wit = maskedView wit <$> ($ᵗ Bool) := by
  rfl

/-- The logged world answer allows the verifier to recover the witness, so no simulator has
error zero. The old view kept only the uniform masked message and could be simulated exactly. -/
theorem maskedProof_not_zeroError_hvzk :
    ¬ maskedProof.hvzk bitWorld input (fun _ => 0) := by
  rintro ⟨sim, hs⟩
  have heq (wit : Bool) : (some <$> maskedProof.honestVerifierView bitWorld () wit) =ᵈ
      sim () := by
    let : MeasurableSpace (Option (HonestVerifierView bitSpec tree)) := ⊤
    apply EvalDistEq.of_evalDist_eq
    have bound := hs () wit trivial
    rw [ofReal_discreteTVDist_eq] at bound
    exact (measureETVDist_eq_zero_iff _ _).mp (nonpos_iff_eq_zero.mp bound)
  have h := (heq false).trans (heq true).symm
  simp only [maskedProof_view, Functor.map_map] at h
  let read (v : HonestVerifierView bitSpec tree) : Bool :=
    v.1.1 ^^ ((v.2.2.head?).map (fun query => query.2)).getD false
  have read_mask (wit bit : Bool) : read (maskedView wit bit) = wit := by
    cases wit <;> cases bit <;> rfl
  have he := h.map (fun v => (v.map read).getD false)
  simp only [Functor.map_map, Option.map_some, Option.getD_some, read_mask] at he
  have event := he.prEvent_eq (· = true)
  simp at event

end Interactive.ZeroKnowledgeTests
