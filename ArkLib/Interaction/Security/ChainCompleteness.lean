/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interaction.CertifiedChain
public import ArkLib.Interaction.Security.Completeness

/-!
# Completeness of certified stage chains

This file proves perfect completeness of a stage chain from the completeness of each stage, by
induction on the chain.

Each stage is complete in a support form with no probability (`OracleVerifier.ReachComplete`):
from every related input, every outcome that the honest prover can reach is accepted by every
result of the decision, and the claim on the transcript is in the output relation.
`Prover.Reach` lists the reachable outcomes, and `OracleVerifier.reach_of_mem_support_run` shows
that every outcome of a run is reachable. `ReachComplete.perfectCompleteness` turns the support
form into perfect completeness in the classical model, for every challenge sampler.

`StageChain.Provers` carries, parallel to the stages of a chain, what each stage's verifier accepts,
its claims and its honest prover. `Provers.complete` is chain completeness: if every stage is
complete and each stage's output relation implies the next stage's input relation, every outcome
of the chain prover is accepted. `Provers.ofFinThen` and `Provers.iterate` build provers for
iterated chains, and `Provers.ofLift` for a lifted chain, whose completeness transfers in the
support form (`ReachComplete.liftContext`).

The claims of one stage are `OracleVerifier.StageClaims`: an input problem and an output problem,
each with its own witness type and admissibility promise. Completeness uses the adapter
`OracleVerifier.RelClaims`, two relations with constant witness types and every claim admissible.
-/

@[expose] public section

namespace Interaction
open PFunctor FreeM TwoParty.Lens OracleComp Oracle

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-! ### Reachable outcomes of a prover -/

/-- The outcomes, a transcript with the prover's output, that a prover can reach. A message or an
oracle message is a value the prover's computation can return; a challenge is any value. -/
def Prover.Reach : (s : OracleProtocol) → {Out : Transcript oracleSig s → Type} →
    Prover oracleSig ambient s Out → ((tr : Transcript oracleSig s) × Out tr) → Prop
  | .pure _, _, P, r => r.2 ∈ support P
  | .liftBind (.message _) next, _, P, r =>
    ∃ v ∈ support P, ∃ r', Reach (next v.1) v.2 r' ∧ r = ⟨⟨v.1, r'.1⟩, r'.2⟩
  | .liftBind (.challenge _) next, _, P, r =>
    ∃ f ∈ support P, ∃ c r', Reach (next ⟨⟩) (f c) r' ∧ r = ⟨⟨c, r'.1⟩, r'.2⟩
  | .liftBind (.oracle _ _) next, _, P, r =>
    ∃ v ∈ support P, ∃ r', Reach (next ⟨⟩) v.2 r' ∧ r = ⟨⟨v.1, r'.1⟩, r'.2⟩

/-- **Every outcome of a run is reachable by the prover**, for any interpretation `impl` of the
prover's ambient queries and any challenge draws `d`. -/
theorem Prover.reach_of_mem_support_run {κ : Type} {spec : OracleSpec.{0, 0} κ}
    (impl : QueryImpl ambient (OracleComp spec)) :
    (s : OracleProtocol) → {Out : Transcript oracleSig s → Type} →
    (P : Prover oracleSig ambient s Out) →
    (d : (c : ChallengeNode oracleSig s) → OracleComp spec (challengeSpec oracleSig s c)) →
    ∀ obs ∈ support (TwoParty.Lens.run s (P.simulate impl) (sampler oracleSig s d)),
      Reach s P ⟨obs.1, obs.2.1⟩
  | .pure ⟨⟩, Out, P, d, obs, hobs => by
    erw [run_done] at hobs
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨a, ha, hobs⟩ := hobs
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨b, -, hobs⟩ := hobs
    rw [_root_.support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact support_simulateQ_subset impl P ha
  | .liftBind (.message X) next, Out, P, d, obs, hobs => by
    have h := run_sampler_sender (l := oracleSig) (h := rfl) (P.simulate impl) d pure
    rw [_root_.bind_pure] at h
    rw [h] at hobs
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨v, hv, hobs⟩ := hobs
    have hv' : v ∈ support (Choice.map .focal .sender (fun _ next => Prover.simulate impl next) <$>
        simulateQ impl P) := hv
    rw [_root_.support_map] at hv'
    obtain ⟨v0, hv0, rfl⟩ := hv'
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨r, hr, hobs⟩ := hobs
    rw [_root_.support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨v0, support_simulateQ_subset impl P hv0, ⟨r.1, r.2.1⟩,
      reach_of_mem_support_run impl _ v0.2 _ r hr, rfl⟩
  | .liftBind (.challenge C) next, Out, P, d, obs, hobs => by
    have h := run_sampler_receiver (l := oracleSig) (h := rfl) (P.simulate impl) d pure
    rw [_root_.bind_pure] at h
    rw [h] at hobs
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨f, hf, hobs⟩ := hobs
    have hf' : f ∈ support (Choice.map .focal .receiver
        (fun _ next => Prover.simulate impl next) <$> simulateQ impl P) := hf
    rw [_root_.support_map] at hf'
    obtain ⟨f0, hf0, rfl⟩ := hf'
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨c, -, hobs⟩ := hobs
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨r, hr, hobs⟩ := hobs
    rw [_root_.support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨f0, support_simulateQ_subset impl P hf0, c, ⟨r.1, r.2.1⟩,
      reach_of_mem_support_run impl _ (f0 c) _ r hr, rfl⟩
  | .liftBind (.oracle X I) next, Out, P, d, obs, hobs => by
    have h := run_sampler_sender (l := oracleSig) (h := rfl) (P.simulate impl) d pure
    rw [_root_.bind_pure] at h
    rw [h] at hobs
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨v, hv, hobs⟩ := hobs
    have hv' : v ∈ support (Choice.map .focal .sender (fun _ next => Prover.simulate impl next) <$>
        simulateQ impl P) := hv
    rw [_root_.support_map] at hv'
    obtain ⟨v0, hv0, rfl⟩ := hv'
    rw [_root_.mem_support_bind_iff] at hobs
    obtain ⟨r, hr, hobs⟩ := hobs
    rw [_root_.support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨v0, support_simulateQ_subset impl P hv0, ⟨r.1, r.2.1⟩,
      reach_of_mem_support_run impl _ v0.2 _ r hr, rfl⟩

/-- An outcome of a prover whose first move is joined with a construction action is an outcome of
one of the provers that the action can return. -/
theorem Prover.reach_joinSlot : (s : OracleProtocol) → {Out : Transcript oracleSig s → Type} →
    (x : OracleComp ambient (Prover oracleSig ambient s Out)) →
    (r : (tr : Transcript oracleSig s) × Out tr) →
    Reach s (Strategy.joinSlot x) r → ∃ Q ∈ support x, Reach s Q r
  | .pure _, _, x, r, h => by
    change r.2 ∈ support (x >>= id) at h
    rw [_root_.mem_support_bind_iff] at h
    obtain ⟨Q, hQ, h⟩ := h
    exact ⟨Q, hQ, h⟩
  | .liftBind (.message _) _, _, x, r, h => by
    obtain ⟨v, hv, r', hr, rfl⟩ := h
    change v ∈ support (x >>= id) at hv
    rw [_root_.mem_support_bind_iff] at hv
    obtain ⟨Q, hQ, hv⟩ := hv
    exact ⟨Q, hQ, v, hv, r', hr, rfl⟩
  | .liftBind (.challenge _) _, _, x, r, h => by
    obtain ⟨v, hv, c, r', hr, rfl⟩ := h
    change v ∈ support (x >>= id) at hv
    rw [_root_.mem_support_bind_iff] at hv
    obtain ⟨Q, hQ, hv⟩ := hv
    exact ⟨Q, hQ, v, hv, c, r', hr, rfl⟩
  | .liftBind (.oracle _ _) _, _, x, r, h => by
    obtain ⟨v, hv, r', hr, rfl⟩ := h
    change v ∈ support (x >>= id) at hv
    rw [_root_.mem_support_bind_iff] at hv
    obtain ⟨Q, hQ, hv⟩ := hv
    exact ⟨Q, hQ, v, hv, r', hr, rfl⟩

/-- **Reach of an appended prover.** Every outcome of `Prover.append P f` splits into an outcome
of `P`, a suffix prover that `f` can build from it, and an outcome of that suffix prover. -/
theorem Prover.reach_append : (s₁ : OracleProtocol) → (s₂ : Path s₁ → OracleProtocol) →
    {Mid : Transcript oracleSig s₁ → Type} →
    {Out : Transcript oracleSig (s₁.append s₂) → Type} →
    (P : Prover oracleSig ambient s₁ Mid) →
    (f : (tr : Transcript oracleSig s₁) → Mid tr →
      OracleComp ambient (Prover oracleSig ambient (s₂ tr.path)
        (fun tail => Out (Transcript.append s₁ s₂ tr tail)))) →
    (r : (tr : Transcript oracleSig (s₁.append s₂)) × Out tr) →
    Reach (s₁.append s₂) (Prover.append P f) r →
    ∃ r₁ : (tr : Transcript oracleSig s₁) × Mid tr, Reach s₁ P r₁ ∧
      ∃ Q ∈ support (f r₁.1 r₁.2),
        ∃ r₂ : (tr : Transcript oracleSig (s₂ r₁.1.path)) ×
            Out (Transcript.append s₁ s₂ r₁.1 tr),
          Reach (s₂ r₁.1.path) Q r₂ ∧ r = ⟨Transcript.append s₁ s₂ r₁.1 r₂.1, r₂.2⟩
  | .pure _, s₂, _, _, P, f, r, h => by
    obtain ⟨Q, hQ, h⟩ := reach_joinSlot (s₂ ⟨⟩) _ r h
    obtain ⟨m, hm, hQ⟩ := (_root_.mem_support_bind_iff _ _ _).mp hQ
    exact ⟨⟨⟨⟩, m⟩, hm, Q, hQ, r, h, rfl⟩
  | .liftBind (.message _) next, s₂, _, _, P, f, r, h => by
    obtain ⟨v, hv, r', hr, rfl⟩ := h
    rw [Prover.append, Focal.compFlat, PureEnd.graft, _root_.support_map] at hv
    obtain ⟨v0, hv0, rfl⟩ := hv
    obtain ⟨r₁, h₁, Q, hQ, r₂, h₂, rfl⟩ := reach_append (next v0.1) _ v0.2 _ r' hr
    exact ⟨⟨⟨v0.1, r₁.1⟩, r₁.2⟩, ⟨v0, hv0, r₁, h₁, rfl⟩, Q, hQ, r₂, h₂, rfl⟩
  | .liftBind (.challenge _) next, s₂, _, _, P, f, r, h => by
    obtain ⟨g, hg, c, r', hr, rfl⟩ := h
    rw [Prover.append, Focal.compFlat, PureEnd.graft, _root_.support_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    obtain ⟨r₁, h₁, Q, hQ, r₂, h₂, rfl⟩ := reach_append (next ⟨⟩) _ (g0 c) _ r' hr
    exact ⟨⟨⟨c, r₁.1⟩, r₁.2⟩, ⟨g0, hg0, c, r₁, h₁, rfl⟩, Q, hQ, r₂, h₂, rfl⟩
  | .liftBind (.oracle _ _) next, s₂, _, _, P, f, r, h => by
    obtain ⟨v, hv, r', hr, rfl⟩ := h
    rw [Prover.append, Focal.compFlat, PureEnd.graft, _root_.support_map] at hv
    obtain ⟨v0, hv0, rfl⟩ := hv
    obtain ⟨r₁, h₁, Q, hQ, r₂, h₂, rfl⟩ := reach_append (next ⟨⟩) _ v0.2 _ r' hr
    exact ⟨⟨⟨v0.1, r₁.1⟩, r₁.2⟩, ⟨v0, hv0, r₁, h₁, rfl⟩, Q, hQ, r₂, h₂, rfl⟩

namespace OracleVerifier

/-- **Run lemma for an oracle verifier.** Every outcome of a run is reachable by the prover, and
its verdict is a result of the decision on the run's transcript, paired with the output data. -/
theorem reach_of_mem_support_run {s : OracleProtocol} {S : Type}
    {T : Path s → Type} {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (P : Prover oracleSig ambient s Out) (obs) (h : obs ∈ support (V.run stmt data P)) :
    Prover.Reach s P ⟨obs.1, obs.2.1⟩ ∧ ∃ o ∈ support (V.decideOn stmt data obs.1),
      obs.2.2 = o.map fun t => (t, V.outputOn stmt data obs.1) := by
  rw [run_eq_decideWith, _root_.mem_support_bind_iff] at h
  obtain ⟨⟨tr, out, u⟩, hrun, h⟩ := h
  rw [_root_.mem_support_bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  rw [_root_.support_pure, Set.mem_singleton_iff] at h
  subst h
  exact ⟨Prover.reach_of_mem_support_run _ _ P _ _ hrun, o, support_simulateQ_subset _ _ ho, rfl⟩

/-! ### Claims and per-stage completeness -/

/-- **The claims of one stage, as full problems.** The input problem judges the input statement
with its oracle data; the output problem judges the output claim at each path. Each problem has
its own witness type, which may depend on the claim, and its own admissibility promise. The claims
are kept apart from the stage, so one stage may carry several. -/
structure StageClaims {s : OracleProtocol} {S : Type} {T : Path s → Type} {B : OracleBundle}
    {outs : Path s → OracleBundle} (_V : OracleVerifier ambient s S T B outs) : Type 1 where
  /-- The input problem. -/
  input : StatementProblem (S × B.Data)
  /-- The output problem at each path. -/
  output : PathProblem s (Output T outs)

/-- **Two relations with constant witness types `Win` and `Wout`.** `toClaims` reads them as
`StageClaims` with every claim admissible. -/
structure RelClaims {s : OracleProtocol} {S : Type} {T : Path s → Type} {B : OracleBundle}
    {outs : Path s → OracleBundle} (_V : OracleVerifier ambient s S T B outs)
    (Win Wout : Type) where
  /-- The input relation. -/
  relIn : S × B.Data → Win → Prop
  /-- The output relation at each path. -/
  relOut : (p : Path s) → Output T outs p → Wout → Prop

namespace RelClaims

variable {s : OracleProtocol} {S : Type} {T : Path s → Type} {B : OracleBundle}
  {outs : Path s → OracleBundle} {V : OracleVerifier ambient s S T B outs} {Win Wout : Type}

/-- The two relations as full problems: constant witness types, every claim admissible. -/
def toClaims (c : RelClaims V Win Wout) : StageClaims V where
  input :=
    { Witness _ _ := Win
      admissible _ _ := True
      rel _ x w := c.relIn x w
      rel_admissible _ _ _ _ := trivial }
  output :=
    { Witness _ _ := Wout
      admissible _ _ := True
      rel p t w := c.relOut p t w
      rel_admissible _ _ _ _ := trivial }

/-- The input relation as a statement problem. -/
abbrev input (c : RelClaims V Win Wout) : StatementProblem (S × B.Data) := c.toClaims.input

/-- The output relation as a path problem. -/
abbrev output (c : RelClaims V Win Wout) : PathProblem s (Output T outs) := c.toClaims.output

end RelClaims

/-- **Per-stage completeness, with no probability.** From every related input, every outcome that
the honest prover `P` can reach is accepted by every result of the decision, and the claim on the
transcript, with the prover's output witness, is in the output relation. -/
def ReachComplete {s : OracleProtocol} {S : Type} {T : Path s → Type} {B : OracleBundle}
    {outs : Path s → OracleBundle} {V : OracleVerifier ambient s S T B outs} (acc : Accepts V)
    {Win Wout : Type} (claims : RelClaims V Win Wout)
    (P : S × B.Data → Win → Prover oracleSig ambient s (fun _ => Wout)) : Prop :=
  ∀ x w, claims.relIn x w → ∀ r, Prover.Reach s (P x w) r →
    (∀ o ∈ support (V.decideOn x.1 x.2 r.1), o.isSome) ∧
      claims.relOut r.1.path (acc.claim x r.1) r.2

/-- The full prover of a stage: the honest prover `P`, with the claim from `acc` added to its
output. -/
def Accepts.prover {s : OracleProtocol} {S : Type} {T : Path s → Type} {B : OracleBundle}
    {outs : Path s → OracleBundle} {V : OracleVerifier ambient s S T B outs} (acc : Accepts V)
    {Win Wout : Type} (P : S × B.Data → Win → Prover oracleSig ambient s (fun _ => Wout))
    (x : S × B.Data) (w : Win) :
    Prover oracleSig ambient s (fun tr => Output T outs tr.path × Wout) :=
  Strategy.mapOutput (fun tr w' => (acc.claim x tr, w')) (P x w)

/-- If every outcome of every honest run is honest, the oracle verifier is perfectly complete in
the classical model. -/
theorem perfectCompleteness_of_support {S σ : Type} {s : OracleProtocol}
    {T : Path s → Type} {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp)
    (input : StatementProblem (S × inputs.Data))
    (output : PathProblem s (Output T outputs))
    (readStatement : ∀ tr, Out tr → Output T outputs tr.path)
    (readWitness : ∀ obs : Outcome oracleSig s Out (Output T outputs), ∀ t,
      obs.2.2 = some t → output.Witness (Transcript.path obs.1) t)
    (honest : ∀ stmt, input.Witness () stmt → Prover oracleSig ambient s Out)
    (h : ∀ stmt wit, input.rel () stmt wit →
      ∀ obs ∈ support (V.run stmt.1 stmt.2 (honest stmt wit)),
      (OutputJudgement.ofOutcome output readStatement readWitness).honest obs) :
    letI : MeasurableSpace (Outcome oracleSig s Out (Output T outputs)) := ⊤
    Interaction.completeness (V.classicalModel init impl challenges) input output
      (OutputJudgement.ofOutcome output readStatement readWitness) honest 0 := by
  let : MeasurableSpace (Outcome oracleSig s Out (Output T outputs)) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun stmt wit hrel => ?_⟩
  change 1 - 0 ≤ 𝒟[experiment init impl challenges (V.run stmt.1 stmt.2 (honest stmt wit))] _
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · exact fun obs hobs => h stmt wit hrel obs (support_experiment_subset _ _ _ _ hobs)

/-- **Perfect completeness from the support form.** For a verifier with an `Accepts` record,
`ReachComplete` gives perfect completeness in the classical model of the prover that adds the
claim to its output, for every challenge sampler. -/
theorem ReachComplete.perfectCompleteness {s : OracleProtocol} {S σ : Type} {T : Path s → Type}
    {B : OracleBundle} {outs : Path s → OracleBundle} {V : OracleVerifier ambient s S T B outs}
    {acc : Accepts V} {Win Wout : Type} {claims : RelClaims V Win Wout}
    {P : S × B.Data → Win → Prover oracleSig ambient s (fun _ => Wout)}
    (h : ReachComplete acc claims P) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp) :
    letI : MeasurableSpace (Outcome oracleSig s
      (fun tr => Output T outs tr.path × Wout) (Output T outs)) := ⊤
    Interaction.completeness (V.classicalModel init impl challenges) claims.input claims.output
      (OutputJudgement.ofOutcome claims.output (fun _ o => o.1) (fun obs _ _ => obs.2.1.2))
      (fun x w => acc.prover P x w) 0 := by
  refine perfectCompleteness_of_support _ _ _ _ _ _ _ _ _ fun x w hw obs hobs => ?_
  dsimp only [Accepts.prover] at hobs
  rw [run_mapOutput, _root_.support_map] at hobs
  obtain ⟨obs0, hobs0, rfl⟩ := hobs
  obtain ⟨hr, o, ho, heq⟩ := reach_of_mem_support_run V x.1 x.2 _ obs0 hobs0
  obtain ⟨hacc, hrel⟩ := h x w hw _ hr
  obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp (hacc _ ho)
  have ht := acc.eq_claim x obs0.1 t ho
  refine ⟨acc.claim x obs0.1, ?_, rfl, hrel⟩
  change obs0.2.2 = _
  rw [heq, ht]
  rfl

/-- **Support-form lifting.** A stage that is complete in the support form stays complete after
`liftContext`, for outer claims whose input relation projects to the inner one and whose output
relation holds at the lens's lift of every inner output that is in the inner relation and that the
inner verifier can produce (`V.Compatible`, as in `OracleVerifier.liftContext_completeness`).
Deriving `V.Compatible` from acceptance needs every ambient query to have an answer. -/
theorem ReachComplete.liftContext [∀ t, Nonempty (ambient.Range t)] {s : OracleProtocol}
    {S Si : Type} {Ti : Path s → Type} {Bo Bi : OracleBundle} {outsI : Path s → OracleBundle}
    {V : OracleVerifier ambient s Si Ti Bi outsI} {accI : Accepts V} {Win Wout : Type}
    {claimsI : RelClaims V Win Wout}
    {P : Si × Bi.Data → Win → Prover oracleSig ambient s (fun _ => Wout)}
    (h : ReachComplete accI claimsI P) {To : Path s → Type} {outsO : Path s → OracleBundle}
    (lens : OracleStatementLens s S Si To Ti Bo Bi outsO outsI)
    (claimsO : RelClaims (V.liftContext lens) Win Wout)
    (hin : ∀ x w, claimsO.relIn x w → claimsI.relIn (lens.toStatementLens.proj x) w)
    (hout : ∀ x w p ti w', claimsO.relIn x w →
      V.Compatible (lens.toStatementLens.proj x) p ti → claimsI.relOut p ti w' →
      claimsO.relOut p (lens.toStatementLens.lift x p ti) w') :
    ReachComplete (accI.lift lens) claimsO fun x w => P (lens.toStatementLens.proj x) w := by
  intro x w hw r hr
  obtain ⟨hacc, hrel⟩ := h _ w (hin x w hw) r hr
  have hdec : (V.liftContext lens).decideOn x.1 x.2 r.1 =
      Option.map (lens.stmt.lift x.1 r.1.path) <$>
        V.decideOn (lens.stmt.proj x.1) ((lens.projOracle x.1).f x.2) r.1 :=
    liftContext_decideWith lens V _ _ _ _
  have hcompat : V.Compatible (lens.toStatementLens.proj x) r.1.path
      (accI.claim (lens.toStatementLens.proj x) r.1) := by
    obtain ⟨o, ho⟩ := OracleComp.support_nonempty
      (V.decideOn (lens.stmt.proj x.1) ((lens.projOracle x.1).f x.2) r.1)
    cases o with
    | none => exact absurd (hacc none ho) (by simp)
    | some t =>
      have ht := accI.accepted _ _ _ _ t ho
      subst ht
      exact ⟨toView s r.1, oracleMessages s r.1, ho, rfl⟩
  refine ⟨fun o ho => ?_, hout x w r.1.path _ r.2 hw hcompat hrel⟩
  rw [hdec, _root_.support_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rw [Option.isSome_map]
  exact hacc o' ho'

end OracleVerifier

/-! ### Chain completeness by induction -/

open OracleVerifier in
/-- **Provers for a stage chain**, parallel to its stages. Each stage carries what its verifier
accepts, its claims and an honest prover; the empty chain carries the final relation. The final
witness type `Wfin` is the same at every path. -/
inductive StageChain.Provers :
    {S : Type} → {B : OracleBundle} → StageChain ambient S B → Type → Type → Type 1
  | nil {S : Type} {B : OracleBundle} {W : Type} (rel : S × B.Data → W → Prop) :
      Provers (StageChain.nil (S := S) B) W W
  | cons {S : Type} {B : OracleBundle} {s : OracleProtocol} {T : Path s → Type}
      {middle : Path s → OracleBundle} {V : OracleVerifier ambient s S T B middle}
      {draw : (c : ChallengeNode oracleSig s) → OracleComp ambient (challengeSpec oracleSig s c)}
      {rest : (p : Path s) → StageChain ambient (T p) (middle p)} {Win Wmid Wfin : Type}
      (acc : Accepts V) (claims : RelClaims V Win Wmid)
      (P : S × B.Data → Win → Prover oracleSig ambient s (fun _ => Wmid))
      (next : (p : Path s) → Provers (rest p) Wmid Wfin) :
      Provers (.cons s V draw rest) Win Wfin

namespace StageChain.Provers

open OracleVerifier

/-- The input relation of the chain: the first stage's, or the final relation for no stages. -/
def relIn : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} → {Win Wfin : Type} →
    Provers c Win Wfin → S × B.Data → Win → Prop
  | _, _, _, _, _, .nil rel => rel
  | _, _, _, _, _, .cons _ claims _ _ => claims.relIn

/-- The final relation at a path of the chain: the empty chain's relation, reached by splitting
the path at each stage. -/
def relFin : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} → {Win Wfin : Type} →
    Provers c Win Wfin → (p : Path c.protocol) → Output c.Out c.outputs p → Wfin → Prop
  | _, _, _, _, _, .nil rel => fun _ t w => rel t w
  | _, _, .cons s _ _ rest, _, _, .cons _ _ _ next => fun p t w =>
    (next (Path.split s (fun p => (rest p).protocol) p).1).relFin
      (Path.split s (fun p => (rest p).protocol) p).2 t w

/-- The chain's prover: each stage's prover, then the rest's prover started from the stage's claim
on its transcript (`Accepts.claim`). -/
def prover : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} → {Win Wfin : Type} →
    Provers c Win Wfin → S × B.Data → Win → Prover oracleSig ambient c.protocol (fun _ => Wfin)
  | _, _, _, _, _, .nil _, _, w => show OracleComp ambient _ from pure w
  | _, _, .cons s _ _ rest, _, _, .cons acc _ P next, x, w =>
    Prover.append (s₂ := fun p => (rest p).protocol) (P x w) fun (tr : Transcript oracleSig s) w' =>
      pure ((next tr.path).prover (acc.claim x tr) w')

/-- Each stage is complete in the support form, and its output relation implies the next stage's
input relation at every path. -/
def Complete : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} →
    {Win Wfin : Type} → Provers c Win Wfin → Prop
  | _, _, _, _, _, .nil _ => True
  | _, _, _, _, _, .cons acc claims P next => ReachComplete acc claims P ∧
    ∀ p, (∀ t w, claims.relOut p t w → (next p).relIn t w) ∧ (next p).Complete

/-- **Chain completeness by induction.** If every stage is complete and the relations match at
every boundary, then from a related input every outcome that the chain prover can reach is
accepted by every result of the composed decision, and the accepted output with the final witness
is in the final relation. -/
theorem complete : {S : Type} → {B : OracleBundle} → {c : StageChain ambient S B} →
    {Win Wfin : Type} → (Ps : Provers c Win Wfin) → (e : c.Compatibility) → Ps.Complete →
    ∀ x w, Ps.relIn x w → ∀ r, Prover.Reach c.protocol (Ps.prover x w) r →
      ∀ o ∈ support ((c.verifier e).decideOn x.1 x.2 r.1),
        ∃ t, o = some t ∧ Ps.relFin r.1.path (t, (c.verifier e).outputOn x.1 x.2 r.1) r.2
  | _, _, _, _, _, .nil rel, e, _, x, w, hw, r, hr, o, ho => by
    have hr' : r.2 ∈ support (pure w : OracleComp ambient _) := hr
    rw [_root_.support_pure, Set.mem_singleton_iff] at hr'
    rw [OracleVerifier.decideOn, StageChain.decideWith_nil] at ho
    obtain rfl := eq_of_mem_support_pure _ ho
    refine ⟨x.1, rfl, ?_⟩
    change rel (x.1, x.2) r.2
    rw [hr']
    exact hw
  | _, _, .cons s V draw rest, _, _, .cons acc claims P next, e, hc, x, w, hw, r, hr, o, ho => by
    obtain ⟨e, ce⟩ := e
    obtain ⟨hP, hnext⟩ := hc
    obtain ⟨r₁, hr₁, Q, hQ, r₂, hr₂, rfl⟩ :=
      Prover.reach_append s (fun p => (rest p).protocol) (P x w) _ r hr
    rw [_root_.support_pure, Set.mem_singleton_iff] at hQ
    subst hQ
    obtain ⟨hacc, hrel⟩ := hP x w hw r₁ hr₁
    have key := OracleVerifier.append_decideOn_bind (Y := fun _ _ => Unit)
      (Z := fun _ _ _ => Prop) V (fun p => (rest p).verifier (e p)) ce
      (fun p₁ p₂ _ out d => pure (some ((next p₁).relFin p₂ (out, d) r₂.2)))
      x.1 x.2 r₁.1 r₂.1 ⟨⟩ ⟨⟩ HEq.rfl
    have key' := eq_of_heq (Sigma.mk.inj_iff.mp key).2
    have transfer : ∀ {α : Type} {x y : OracleComp ambient α}, x = y → ∀ {Φ : α → Prop},
        (∀ q ∈ support y, Φ q) → ∀ q ∈ support x, Φ q := fun h _ hy => h ▸ hy
    have hL := transfer key' (Φ := fun q => ∃ P : Prop, q = some P ∧ P) ?_
    · cases o with
      | none =>
        obtain ⟨_, h, -⟩ := hL none ((_root_.mem_support_bind_iff _ _ _).2
          ⟨none, ho, (_root_.mem_support_pure_iff _ _).2 rfl⟩)
        cases h
      | some t =>
        refine ⟨t, rfl, ?_⟩
        obtain ⟨_, h, hP'⟩ := hL _ ((_root_.mem_support_bind_iff _ _ _).2
          ⟨some t, ho, (_root_.mem_support_pure_iff _ _).2 rfl⟩)
        cases h
        exact hP'
    · intro q hq
      rw [_root_.mem_support_bind_iff] at hq
      obtain ⟨o₁, ho₁, hq⟩ := hq
      obtain ⟨mid, rfl⟩ := Option.isSome_iff_exists.mp (hacc o₁ ho₁)
      have hmid := acc.eq_claim x r₁.1 mid ho₁
      subst hmid
      dsimp only at hq
      rw [_root_.mem_support_bind_iff] at hq
      obtain ⟨o₂, ho₂, hq⟩ := hq
      obtain ⟨hb, hc⟩ := hnext r₁.1.path
      obtain ⟨t, rfl, ht⟩ := complete (next r₁.1.path) (e r₁.1.path) hc (acc.claim x r₁.1) r₁.2
        (hb _ _ hrel) r₂ hr₂ o₂ ho₂
      dsimp only at hq
      rw [_root_.support_pure, Set.mem_singleton_iff] at hq
      exact ⟨_, hq, ht⟩

/-- The run form of `complete`: every run of the composed verifier against the chain prover
accepts. -/
theorem run_accepts {S : Type} {B : OracleBundle} {c : StageChain ambient S B} {Win Wfin : Type}
    (Ps : Provers c Win Wfin) (e : c.Compatibility) (hc : Ps.Complete) (x : S × B.Data) (w : Win)
    (hw : Ps.relIn x w) :
    ∀ obs ∈ support ((c.verifier e).run x.1 x.2 (Ps.prover x w)), obs.2.2.isSome := by
  intro obs hobs
  obtain ⟨hr, o, ho, heq⟩ := OracleVerifier.reach_of_mem_support_run _ x.1 x.2 _ obs hobs
  obtain ⟨t, rfl, -⟩ := Ps.complete e hc x w hw _ hr o ho
  rw [heq]
  rfl

/-! ### Provers for certified chains -/

/-- **A chain read as one stage.** A complete chain of provers is complete in the support form for
the chain's own `Accepts`, with the chain's input and final relations as claims. This needs every
ambient query to have an answer, so that the decision has a result. -/
theorem reachComplete [∀ t, Nonempty (ambient.Range t)] {S : Type} {B : OracleBundle}
    (c : CertifiedChain ambient S B) {Win Wfin : Type} (Ps : Provers c.chain Win Wfin)
    (hc : Ps.Complete) : ReachComplete c.accepts ⟨Ps.relIn, Ps.relFin⟩ Ps.prover := by
  intro x w hw r hr
  have hall := Ps.complete c.compatibility hc x w hw r hr
  refine ⟨fun o ho => ?_, ?_⟩
  · obtain ⟨t, rfl, -⟩ := hall o ho
    rfl
  · obtain ⟨o, ho⟩ := OracleComp.support_nonempty (c.verifier.decideOn x.1 x.2 r.1)
    obtain ⟨t, rfl, ht⟩ := hall o ho
    obtain rfl := c.accepts.eq_claim x r.1 t ho
    exact ht

/-- **Chain perfect completeness in the classical model.** A complete chain of provers, with the
claim from the chain's `Accepts` added to its output, is perfectly complete for the chain's input
and final relations, for every challenge sampler. -/
theorem perfectCompleteness [∀ t, Nonempty (ambient.Range t)] {S σ : Type} {B : OracleBundle}
    (c : CertifiedChain ambient S B) {Win Wfin : Type} (Ps : Provers c.chain Win Wfin)
    (hc : Ps.Complete) (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig c.chain.protocol) ProbComp) :
    letI : MeasurableSpace (Outcome oracleSig c.chain.protocol
      (fun tr => Output c.chain.Out c.chain.outputs tr.path × Wfin)
      (Output c.chain.Out c.chain.outputs)) := ⊤
    Interaction.completeness (c.verifier.classicalModel init impl challenges)
      (RelClaims.input (V := c.verifier) ⟨Ps.relIn, Ps.relFin⟩)
      (RelClaims.output (V := c.verifier) ⟨Ps.relIn, Ps.relFin⟩)
      (OutputJudgement.ofOutcome (RelClaims.output (V := c.verifier) ⟨Ps.relIn, Ps.relFin⟩)
        (fun _ o => o.1) (fun obs _ _ => obs.2.1.2))
      (fun x w => c.accepts.prover Ps.prover x w) 0 :=
  (reachComplete c Ps hc).perfectCompleteness init impl challenges

/-- **Provers for `CertifiedChain.ofFinThen`**, by recursion on `n`. The witness type `W j` may
change at each boundary `j`: stage `i`'s prover takes a witness in `W i.castSucc` and returns one
in `W i.succ`, and the tail's provers start from `W (Fin.last n)`. The boundary relations `rel j`
give each stage its claims, so the relations match at every boundary by construction. -/
def ofFinThen {Wfin : Type} : (n : ℕ) → {S : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} → {W : Fin (n + 1) → Type} →
    (st : (i : Fin n) → UniformStage ambient S B i) →
    (tail : CertifiedChain ambient (S (Fin.last n)) (B (Fin.last n))) →
    (rel : (j : Fin (n + 1)) → S j × (B j).Data → W j → Prop) →
    (P : (i : Fin n) → S i.castSucc × (B i.castSucc).Data → W i.castSucc →
      Prover oracleSig ambient (st i).protocol (fun _ => W i.succ)) →
    Provers tail.chain (W (Fin.last n)) Wfin →
    Provers (CertifiedChain.ofFinThen n st tail).chain (W 0) Wfin
  | 0, _, _, _, _, _, _, _, tp => tp
  | n + 1, _, _, W, st, tail, rel, P, tp =>
    .cons (st 0).accepts ⟨rel (0 : Fin (n + 1)).castSucc, fun _ => rel (0 : Fin (n + 1)).succ⟩
      (P 0) fun _ => ofFinThen n (W := W ∘ Fin.succ) (fun i => (st i.succ).shift) tail
        (fun j => rel j.succ) (fun i => P i.succ) tp

/-- The provers of `Provers.ofFinThen` are complete when each stage is complete for its boundary
relations, the last boundary relation implies the tail's input relation, and the tail's provers
are complete. Their input relation is then implied by the first boundary relation. -/
theorem ofFinThen_complete {Wfin : Type} : (n : ℕ) → {S : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} → {W : Fin (n + 1) → Type} →
    (st : (i : Fin n) → UniformStage ambient S B i) →
    (tail : CertifiedChain ambient (S (Fin.last n)) (B (Fin.last n))) →
    (rel : (j : Fin (n + 1)) → S j × (B j).Data → W j → Prop) →
    (P : (i : Fin n) → S i.castSucc × (B i.castSucc).Data → W i.castSucc →
      Prover oracleSig ambient (st i).protocol (fun _ => W i.succ)) →
    (tp : Provers tail.chain (W (Fin.last n)) Wfin) →
    (∀ i, ReachComplete (st i).accepts ⟨rel i.castSucc, fun _ => rel i.succ⟩ (P i)) →
    (∀ x w, rel (Fin.last n) x w → tp.relIn x w) → tp.Complete →
    (ofFinThen n st tail rel P tp).Complete ∧
      ∀ x w, rel 0 x w → (ofFinThen n st tail rel P tp).relIn x w
  | 0, _, _, _, _, _, _, _, _, _, htail, htp => ⟨htp, htail⟩
  | n + 1, _, _, W, st, tail, rel, P, tp, hst, htail, htp => by
    obtain ⟨hc, hin⟩ := ofFinThen_complete n (W := W ∘ Fin.succ)
      (fun i => (st i.succ).shift) tail (fun j => rel j.succ) (fun i => P i.succ) tp
      (fun i => hst i.succ) htail htp
    exact ⟨⟨hst 0, fun _ => ⟨hin, hc⟩⟩, fun _ _ h => h⟩

/-- **Provers for `CertifiedChain.iterate`**, by recursion on `n`, from a prover builder `pseg`
for each segment. A segment may be a chain of several stages, and the witness type `W j` may
change at each boundary. -/
def iterate : (n : ℕ) → {S : Fin (n + 1) → Type} → {B : Fin (n + 1) → OracleBundle} →
    {W : Fin (n + 1) → Type} → {Wfin : Type} →
    (seg : (i : Fin n) → CertifiedChain ambient (S i.succ) (B i.succ) →
      CertifiedChain ambient (S i.castSucc) (B i.castSucc)) →
    (pseg : (i : Fin n) → (t : CertifiedChain ambient (S i.succ) (B i.succ)) →
      Provers t.chain (W i.succ) Wfin → Provers (seg i t).chain (W i.castSucc) Wfin) →
    (tail : CertifiedChain ambient (S (Fin.last n)) (B (Fin.last n))) →
    Provers tail.chain (W (Fin.last n)) Wfin →
    Provers (CertifiedChain.iterate n seg tail).chain (W 0) Wfin
  | 0, _, _, _, _, _, _, _, ptail => ptail
  | n + 1, S, B, W, _, seg, pseg, tail, ptail =>
    pseg 0 _ (iterate n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ) (W := W ∘ Fin.succ)
      (fun i => seg i.succ) (fun i => pseg i.succ) tail ptail)

/-- The provers of `Provers.iterate` are complete when each segment's prover builder gives
complete provers whose input relation is implied by the boundary relation `rel i.castSucc`,
from complete provers whose input relation is implied by `rel i.succ`, and the tail's provers are
complete with their input relation implied by `rel (Fin.last n)`. The boundary relations are what
let a segment end in a check that only some tails satisfy. -/
theorem iterate_complete : (n : ℕ) → {S : Fin (n + 1) → Type} →
    {B : Fin (n + 1) → OracleBundle} → {W : Fin (n + 1) → Type} → {Wfin : Type} →
    (seg : (i : Fin n) → CertifiedChain ambient (S i.succ) (B i.succ) →
      CertifiedChain ambient (S i.castSucc) (B i.castSucc)) →
    (pseg : (i : Fin n) → (t : CertifiedChain ambient (S i.succ) (B i.succ)) →
      Provers t.chain (W i.succ) Wfin → Provers (seg i t).chain (W i.castSucc) Wfin) →
    (rel : (j : Fin (n + 1)) → S j × (B j).Data → W j → Prop) →
    (∀ i t (pt : Provers t.chain (W i.succ) Wfin), pt.Complete →
      (∀ x w, rel i.succ x w → pt.relIn x w) →
      (pseg i t pt).Complete ∧ ∀ x w, rel i.castSucc x w → (pseg i t pt).relIn x w) →
    (tail : CertifiedChain ambient (S (Fin.last n)) (B (Fin.last n))) →
    (ptail : Provers tail.chain (W (Fin.last n)) Wfin) → ptail.Complete →
    (∀ x w, rel (Fin.last n) x w → ptail.relIn x w) →
    (iterate n seg pseg tail ptail).Complete ∧
      ∀ x w, rel 0 x w → (iterate n seg pseg tail ptail).relIn x w
  | 0, _, _, _, _, _, _, _, _, _, _, htail, hin => ⟨htail, hin⟩
  | n + 1, S, B, W, _, seg, pseg, rel, hseg, tail, ptail, htail, hin =>
    let ih := iterate_complete n (S := S ∘ Fin.succ) (B := B ∘ Fin.succ) (W := W ∘ Fin.succ)
      (fun i => seg i.succ) (fun i => pseg i.succ) (fun j => rel j.succ) (fun i => hseg i.succ)
      tail ptail htail hin
    hseg 0 _ _ ih.1 ih.2

/-- Provers for `CertifiedChain.lift inner lens rest`: the inner chain's provers run on the
projected input, outer claims for the lifted stage, then provers for the rest. -/
abbrev ofLift {S Si : Type} {Bo Bi : OracleBundle} (inner : CertifiedChain ambient Si Bi)
    {OuterOut : Path inner.chain.protocol → Type}
    {outputsO : Path inner.chain.protocol → OracleBundle}
    (lens : OracleStatementLens inner.chain.protocol S Si OuterOut inner.chain.Out Bo Bi outputsO
      inner.chain.outputs)
    {rest : (p : Path inner.chain.protocol) → CertifiedChain ambient (OuterOut p) (outputsO p)}
    {Win Wmid Wfin : Type} (Ps : Provers inner.chain Win Wmid)
    (claimsO : RelClaims (inner.verifier.liftContext lens) Win Wmid)
    (next : (p : Path inner.chain.protocol) → Provers (rest p).chain Wmid Wfin) :
    Provers (CertifiedChain.lift inner lens rest).chain Win Wfin :=
  .cons (inner.accepts.lift lens) claimsO (fun x w => Ps.prover (lens.toStatementLens.proj x) w)
    next

/-- **Completeness of a lifted stage.** The lifted stage of `Provers.ofLift` is complete when the
inner chain's provers are complete and the outer claims match the inner chain's input and final
relations through the lens. With `Provers.complete` this covers chains that contain
`CertifiedChain.lift`. -/
theorem ofLift_reachComplete [∀ t, Nonempty (ambient.Range t)] {S Si : Type}
    {Bo Bi : OracleBundle} (inner : CertifiedChain ambient Si Bi)
    {OuterOut : Path inner.chain.protocol → Type}
    {outputsO : Path inner.chain.protocol → OracleBundle}
    (lens : OracleStatementLens inner.chain.protocol S Si OuterOut inner.chain.Out Bo Bi outputsO
      inner.chain.outputs)
    {Win Wmid : Type} (Ps : Provers inner.chain Win Wmid) (hc : Ps.Complete)
    (claimsO : RelClaims (inner.verifier.liftContext lens) Win Wmid)
    (hin : ∀ x w, claimsO.relIn x w → Ps.relIn (lens.toStatementLens.proj x) w)
    (hout : ∀ x w p ti w', claimsO.relIn x w →
      inner.verifier.Compatible (lens.toStatementLens.proj x) p ti → Ps.relFin p ti w' →
      claimsO.relOut p (lens.toStatementLens.lift x p ti) w') :
    ReachComplete (inner.accepts.lift lens) claimsO
      fun x w => Ps.prover (lens.toStatementLens.proj x) w :=
  (reachComplete inner Ps hc).liftContext lens claimsO hin hout

end StageChain.Provers

end Interaction
