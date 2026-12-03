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
abbrev tree : Protocol := .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- The relation accepts either Boolean witness for the sole input statement. -/
abbrev input := Oracle.PromiseRelation.ofRel (fun (_ : Unit) (_ : Bool) => True)

/-- The one-message protocol has no challenge nodes. -/
instance (c : ChallengeNode plainRoles tree) : SampleableType (challengeSpec plainRoles tree c) :=
  nomatch c

/-- A probabilistic handler for the empty ambient oracle spec. -/
def emptyHandler : QueryImpl emptySpec ProbComp := ⟨fun q => nomatch q⟩

/-- The stateless world with no ambient oracle queries. -/
def world : StatefulOracle unifSpec emptySpec := .ofStateless emptyHandler

/-- A verifier that rejects after receiving the prover's bit. -/
def rejecting : Verifier emptySpec tree Unit (fun _ => Unit) where
  decide _ _ _ := failure

/-- The prover executes `draw` and sends the resulting bit. The verifier rejects. -/
def sendBit (draw : OracleComp (unifSpec + emptySpec) Bool) :
    Proof emptySpec tree Unit (fun _ => Bool) where
  prover _ _ := do
    let bit ← draw
    pure ⟨bit, pure ()⟩
  verifier := rejecting

/-- The prover sends a uniform private bit. The verifier rejects. -/
def coinProof := sendBit (samplePrivateUniform Bool)

/-- The prover sends its witness bit. The verifier rejects. -/
def revealingProof : Proof emptySpec tree Unit (fun _ => Bool) where
  prover _ bit := pure ⟨bit, pure ()⟩
  verifier := rejecting

/-- The honest-verifier view whose sole message is `bit`. -/
def messageView (bit : Bool) : HonestVerifierView tree :=
  ⟨⟨bit, ⟨⟩⟩, toPlainView tree ⟨bit, ⟨⟩⟩⟩

private abbrev handler (protocol : Protocol) [∀ c, SampleableType (challengeSpec plainRoles
    protocol c)] :=
  QueryImpl.id' unifSpec + (emptyHandler + uniformSampleImpl (spec := challengeSpec plainRoles
    protocol))

private abbrev proverHandler (protocol : Protocol) [∀ c, SampleableType (challengeSpec plainRoles
    protocol c)] :
    QueryImpl (unifSpec + emptySpec) ProbComp :=
  ⟨fun q => simulateQ (handler protocol) (QueryImpl.proverWithCoins q)⟩

private theorem simulateQ_samplePrivateUniform_evalDist_eq (protocol : Protocol) [∀ c,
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
private theorem honestVerifierView_eq_simulateQ {protocol : Protocol} [∀ c, SampleableType
    (challengeSpec
    plainRoles protocol c)]
    (P : Proof emptySpec protocol Unit (fun _ => Bool)) (stmt : Unit) (w : Bool) :
    P.honestVerifierView world stmt w =
      simulateQ (handler protocol) (P.viewProgram stmt w) := by
  unfold Reduction.honestVerifierView world StatefulOracle.fresh
  erw [StatefulOracle.experiment_stateless_withImports (pure (PUnit.unit : PUnit)) _ _,
    LawfulMonad.pure_bind]

/-- A prover draw with a uniform bit distribution gives zero-error simulation by sampling the
message uniformly. -/
private theorem sendBit_hvzkWith (draw : OracleComp (unifSpec + emptySpec) Bool)
    (hdraw : simulateQ (proverHandler tree) draw =ᵈ ($ᵗ Bool)) :
    (sendBit draw).hvzkWith world input (fun _ w => w)
    (fun _ => messageView <$> ($ᵗ Bool)) (fun _ => 0) := by
  intro stmt w _
  suffices h : (sendBit draw).honestVerifierView world stmt w =ᵈ messageView <$> ($ᵗ Bool) by
    rw [discreteTVDist.eq_zero_of_evalDistEq h, ENNReal.ofReal_zero]
  rw [honestVerifierView_eq_simulateQ, Reduction.viewProgram, simulateQ_map,
    simulateQ_run_simulate_sampler]
  rw [run_node, sampler_message]
  simp only [tree, sendBit, Prover.simulate, simulateQ_bind, simulateQ_pure,
    run_pure, owner, plainRoles, step, Schedule.seq, Choice.map,
    bind_assoc, LawfulMonad.pure_bind, _root_.map_bind, LawfulApplicative.map_pure]
  change (simulateQ (proverHandler tree) draw >>= fun b =>
    (pure () : ProbComp Unit) >>= fun _ => pure (messageView b)) =ᵈ _
  simpa only [LawfulMonad.pure_bind, map_eq_bind_pure_comp, Function.comp_def] using
    hdraw.map messageView

/-- Sampling a uniform bit simulates the private-coin prover's view with zero error. -/
example : coinProof.hvzkWith world input (fun _ w => w)
    (fun _ => messageView <$> ($ᵗ Bool)) (fun _ => 0) :=
  sendBit_hvzkWith _ (simulateQ_samplePrivateUniform_evalDist_eq tree)

/-- A simulator that always sends false needs error at least one on the true witness. -/
example (ε : Unit → ℝ≥0∞) (h : revealingProof.hvzkWith world input (fun _ w => w)
    (fun _ => pure (messageView false)) ε) : 1 ≤ ε () := by
  have bound := h () true trivial
  change ENNReal.ofReal (discreteTVDist (pure (messageView true) : ProbComp _)
    (pure (messageView false))) ≤ ε () at bound
  rwa [discreteTVDist.pure_pure_of_ne (by intro heq; cases heq), ENNReal.ofReal_one] at bound

/-- One simulator for both witnesses must incur error at least one half. -/
example (ε : Unit → ℝ≥0∞) (h : revealingProof.hvzk world input (fun _ w => w) ε) :
    1 / 2 ≤ ε () := by
  obtain ⟨sim, hs⟩ := h
  let v (b : Bool) : ProbComp (HonestVerifierView tree) := pure (messageView b)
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

/-- The statement `true` has one related witness and `false` has an empty witness type. -/
def dependentInput : Oracle.PromiseRelation Bool where
  Witness b := if b then Unit else Empty
  rel _ _ := True

/-- Every proof with this dependent witness family has a simulator with zero error. -/
example (P : Proof emptySpec tree Bool dependentInput.Witness) :
    P.hvzk world dependentInput (fun _ w => w) (fun _ => 0) := by
  apply Reduction.hvzk_of_uniqueWitness (fun _ => pure (messageView false))
  intro b u v _ _
  cases b
  · exact Subsingleton.elim (α := Empty) u v
  · exact Subsingleton.elim (α := Unit) u v

/-- A bit message, a bit challenge, and a final bit message. -/
abbrev xorTree : Protocol := .liftBind (.message Bool) fun _ =>
  .liftBind (.challenge Bool) fun _ => .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- The sole challenge in `xorTree` can be sampled as a Boolean. -/
instance (c : ChallengeNode plainRoles xorTree) : SampleableType (challengeSpec plainRoles xorTree
    c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType Bool)

/-- The prover sends a private uniform bit and replies with its XOR with the challenge.
The verifier rejects after the reply. -/
def xorProof : Proof emptySpec xorTree Unit (fun _ => Bool) where
  prover _ _ := do
    let r ← samplePrivateUniform Bool
    pure ⟨r, pure (fun c => pure ⟨r ^^ c, pure ()⟩)⟩
  verifier.decide _ _ _ := failure

/-- The honest-verifier view with first message `r`, challenge `c`, and reply `r ^^ c`. -/
def xorView (r c : Bool) : HonestVerifierView xorTree :=
  let tr : Transcript plainRoles xorTree := ⟨r, c, r ^^ c, ⟨⟩⟩
  ⟨tr.path, toPlainView xorTree tr⟩

/-- Two independent uniform bits simulate the private bit, fresh challenge and XOR reply. -/
example : xorProof.hvzkWith world input (fun _ w => w)
    (fun _ => do let r ← $ᵗ Bool; let c ← $ᵗ Bool; pure (xorView r c)) (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq _, ENNReal.ofReal_zero]
  rw [honestVerifierView_eq_simulateQ, Reduction.viewProgram, simulateQ_map,
    simulateQ_run_simulate_sampler]
  rw [run_node, sampler_message]
  simp only [↓run_node (l := plainRoles) (.challenge Bool), ↓run_node (l := plainRoles)
    (.message Bool),
    ↓run_pure]
  simp only [xorProof, Prover.simulate, simulateQ_bind, simulateQ_pure, owner, plainRoles, step,
    Schedule.seq, Choice.map, bind_assoc, LawfulMonad.pure_bind, _root_.map_bind,
    LawfulApplicative.map_pure]
  apply EvalDistEq.bind (simulateQ_samplePrivateUniform_evalDist_eq xorTree)
  intro r
  exact .refl _

end Interactive.ZeroKnowledgeTests
