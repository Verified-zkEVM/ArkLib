/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Security.PrivateCoins
public import ArkLib.Interactive.Reduction
public import VCVio.EvalDist.ProbabilityNotation
public import VCVio.OracleComp.EvalDist
public import VCVio.OracleComp.Coercions.SubSpec.Routing
public import ToMathlib.Control.StateT
public import PolyFun.Interaction.TwoParty.Lens.Compose

/-!
# Plain execution

In the papers, a reduction runs on `(x, w)` as follows. The prover `P(x, w)` and the verifier `V(x)`
exchange messages, and the verifier's messages are fresh random challenges. At the end the verifier
outputs a statement or rejects. Write `⟨P(x, w), V(x)⟩` for the result. This file defines that run.

* **The run.** `Verifier.run V stmt p` runs any prover `p` against `sampler`, which issues each
  challenge query. It then calls `V.verify` on the transcript.
* **The challenges.** The run does not sample. It returns an `OracleComp` whose queries go to
  `ambient + challengeSpec plainRoles protocol`: the ambient oracles (a random oracle, say) and one
  challenge
  query per challenge node of the protocol. `StatefulOracle.experiment` uses the supplied
  stateful oracle to answer both kinds of queries. With `challengeQueryImpl` as the challenge
  handler, the experiment draws each challenge with `$ᵗ`. The security notions are relative to
  the chosen handler.
* **The result.** An `Outcome` is a triple `⟨tr, out, verdict⟩`: the transcript, the prover's
  output `out : ProverOut tr`, and the verdict, `some t` for an output statement `t` or `none` for
  rejection. The transcript and the prover output are kept on rejection.
* **Failure.** An interpretation of the ambient queries may also fail or lose probability mass. A
  failed run has no outcome at all. This is different from rejection, which is the outcome with
  `verdict = none`.

## Main definitions

* `Outcome`: the transcript, the prover's output and the verdict of a run.
* `Verifier.run V stmt p`: the run of the verifier `V` against the prover `p`.
* `Reduction.runOutcome R stmt wit` runs the honest prover with a leading private coin slot.
  `Reduction.run` returns the transcript, prover output and accepted output statement in
  `OptionT`, with rejection as failure.
* `FreshChallenges`, `FreshChallengesAt`: a query handler answers each challenge query with the
  distribution of a given draw, from every state. Security theorems that interpret the queries with
  an arbitrary handler take this as a hypothesis.

## Main statements

* `simulateQ_runWith_sampler`: answering the queries of a run is answering the queries of each
  prover step and each challenge draw.
* `Generic.ProverStrategy.simulate_simulate`, `simulateQ_run_simulate_sampler`: two rounds of query
  answering compose into one.
* `run_mapOutput_focal`: running a prover with a mapped output maps the prover output of the run.
* `splitSlot_simulate`, `splitPrefix_simulate`: answering a prover's queries commutes with splitting
  the prover, as composition needs.
* `Verifier.verdict_mem_support_run`: a possible verdict of a run is a possible verdict of the
  decision on its transcript.

## Implementation notes

The runner is PolyFun's `Interaction.TwoParty.Lens.run`, which at each exchange runs the prover's
step before the sampler's.
-/

@[expose] public section

universe uA v

namespace OracleSpec

/-- The identity inclusion gives a verifier over the world spec its own queries. -/
@[instance_reducible]
def SubSpec.identity {ι : Type} (spec : OracleSpec ι) :
    spec ⊂ₒ spec where
  monadLift q := q
  onQuery := id
  onResponse _ := id
  liftM_eq_lift := by rintro _ ⟨_, _⟩; rfl

/-- The identity inclusion maps the response type of each query bijectively to itself. -/
theorem SubSpec.identity_lawful {ι : Type} (spec : OracleSpec ι) :
    @LawfulSubSpec _ _ spec spec (SubSpec.identity spec) := by
  let := SubSpec.identity spec
  exact ⟨fun _ => Function.bijective_id⟩

end OracleSpec

namespace QueryImpl

open OracleSpec OracleComp

variable {ι κ : Type} {a : OracleSpec ι} {b : OracleSpec κ}
  {ambient : OracleSpec ι} {chal : OracleSpec κ}

/-- Apply a routing to the world queries of a stage, keeping its private coin queries. -/
def routeWithCoins (routing : QueryImpl a (OracleComp b)) :
    QueryImpl (unifSpec + a) (OracleComp (unifSpec + b)) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + b)) +
    routing.liftTarget (OracleComp (unifSpec + b))

/-- Route the prover's private coins and world queries to the first two slots. -/
def proverWithCoins : QueryImpl (unifSpec + ambient)
    (OracleComp (unifSpec + (ambient + chal))) :=
  reassocRight.restrictLeft

/-- Route challenge draws to the third slot. -/
def challengeWithCoins : QueryImpl chal (OracleComp (unifSpec + (ambient + chal))) :=
  reassocRight.restrictRight

/-- Route a verifier's world queries to the second slot. -/
def verifierWithCoins : QueryImpl ambient (OracleComp (unifSpec + (ambient + chal))) :=
  proverWithCoins.restrictRight

end QueryImpl

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- The result of a run: the transcript `tr`, the prover's output `out : ProverOut tr`, and the
verifier's verdict, `some t` for an output statement `t : StmtOut` or `none` for rejection. -/
abbrev Outcome {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (protocol' : FreeM P Unit) (ProverOut : Generic.Transcript roles protocol' → Type)
    (StmtOut : Type) :=
  (tr : Generic.Transcript roles protocol') × ProverOut tr × Option StmtOut

/-- Run the verifier `V` on the input statement `stmt` against the prover `p`.

The prover plays the protocol against the sampler, which answers each challenge with a
challenge query. Then `V.verify` reads the input statement and the transcript and returns the
verdict. The prover's queries go to `ambient` and the challenge draws to
`challengeSpec plainRoles protocol`. -/
def Verifier.run {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (p : ProverStrategy ambient
      protocol ProverOut) :
    OracleComp (ambient + challengeSpec plainRoles protocol) (Outcome plainRoles protocol ProverOut
      StmtOut) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec plainRoles
      protocol))))
    (sampler plainRoles protocol (QueryImpl.ofLift (challengeSpec plainRoles protocol)
      (OracleComp (ambient + challengeSpec plainRoles protocol))))
  let verdict ← OracleComp.liftComp
    (V.verify stmt tr).run
    (ambient + challengeSpec plainRoles protocol)
  pure ⟨tr, out, verdict⟩

/-- `handler` answers every challenge query `c` with the distribution of `draw c`. Since the
semantics of bind is lawful, this holds after every history of earlier queries. Ambient queries may
lose probability mass, but a challenge query has exactly the mass of its draw. -/
def FreshChallenges {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit}
    (handler : QueryImpl (ambient + challengeSpec roles protocol) m)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) : Prop :=
  ∀ c (event : challengeSpec roles protocol c → Prop),
    Pr{let x ← handler (.inr c)}[event x] = Pr{let x ← draw c}[event x]

/-- `FreshChallenges` for a handler with state: from every state, the challenge query `c` has
the distribution of `draw c`. The challenge may change the state. -/
def FreshChallengesAt {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {σ : Type} {ambient : OracleSpec ι}
    {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit}
    (handler : QueryImpl (ambient + challengeSpec roles protocol) (StateT σ m))
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) : Prop :=
  ∀ st c (event : challengeSpec roles protocol c → Prop),
    Pr{let x ← (handler (.inr c)).run' st}[event x] = Pr{let x ← draw c}[event x]

/-- Answering challenges with `draw` and ambient queries with `impl` gives fresh challenges. -/
theorem freshChallengesAt_addLift {ι : Type} {σ : Type}
    {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit}
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) :
    FreshChallengesAt
      (impl.addLift draw : QueryImpl (ambient + challengeSpec roles protocol) (StateT σ ProbComp))
        draw := by
  intro st c event
  simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply,
    StateT.liftM_def, StateT.run'_lift']

/-- Every possible verdict of a run is a possible verdict of the decision on its transcript. -/
theorem Verifier.verdict_mem_support_run {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (p : ProverStrategy ambient
      protocol ProverOut)
    {obs : Outcome plainRoles protocol ProverOut StmtOut} (h : obs ∈ support (V.run stmt p)) :
    obs.2.2 ∈ support (V.verify stmt obs.1).run := by
  simp only [Verifier.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨tr, out, _⟩, -, verdict, hv, rfl⟩ := h
  simpa only [mem_support_liftComp_iff] using hv

/-- Lift a verifier's decision into the world through its declared inclusion. -/
def Verifier.liftWorld {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Verifier ambient protocol StmtIn StmtOut :=
  letI := embedding
  ⟨fun stmt tr => OptionT.mk (liftComp (V.verify stmt tr).run ambient)⟩

/-- The identity inclusion preserves the verifier. -/
@[simp] theorem Verifier.liftWorld_self {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec}
    {StmtIn : Type} {StmtOut : Type} (V : Verifier ambient protocol StmtIn
      StmtOut) :
    V.liftWorld (ambient := ambient) = V := by
  cases V
  unfold Verifier.liftWorld
  congr
  funext stmt tr
  change liftComp _ ambient = _
  exact liftComp_self _

/-- Run a prover with private coins and embed the verifier's decision into the world.
The run orders its slots as coins, world and challenges. -/
def Verifier.runWithCoins {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (stmt : StmtIn) (p : ProverStrategy
      (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) (Outcome plainRoles
      protocol ProverOut StmtOut) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
    (sampler plainRoles protocol QueryImpl.challengeWithCoins)
  let verdict ← simulateQ QueryImpl.verifierWithCoins
    ((V.liftWorld embedding).verify stmt tr).run
  pure ⟨tr, out, verdict⟩

/-- Lifting the verifier before a run uses the same world queries as passing the inclusion to
`runWithCoins`. -/
theorem Verifier.runWithCoins_liftWorld {ι κ : Type}
    {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtIn StmtOut : Type} {ProverOut : Transcript protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (embedding : verifierSpec ⊂ₒ ambient)
    (stmt : StmtIn) (p : ProverStrategy (unifSpec + ambient) protocol ProverOut) :
    (V.liftWorld embedding).runWithCoins stmt p = V.runWithCoins stmt p embedding := by
  simp only [Verifier.runWithCoins, Verifier.liftWorld_self]

/-- Run a reduction on the input statement `stmt` and witness `wit`: the verifier's run
against the honest prover `R.prover stmt wit`. -/
def Reduction.runOutcome {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut) (stmt : StmtIn) (wit : WitIn) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) (Outcome plainRoles
      protocol (fun _ => StmtOut × WitOut) StmtOut) :=
  R.verifier.runWithCoins stmt (R.prover stmt wit)

/-- `Reduction.runOutcome` with rejection as failure of `OptionT`: an accepted run returns the
transcript, the prover's output and the output statement. -/
def Reduction.run {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut) (stmt : StmtIn) (wit : WitIn) :
    OptionT (OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)))
      (Transcript protocol × (StmtOut × WitOut) × StmtOut) :=
  OptionT.mk do
    let ⟨tr, out, verdict⟩ ← R.runOutcome stmt wit
    pure (verdict.map fun t => (tr, out, t))

/-! ### Simulating a run -/

section Simulate

variable {κ κ' : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
  {n : Type → Type} [Monad n] [LawfulMonad n]

/-- Answering the queries of one exchange answers the queries of both parties' steps and of the
continuation. -/
theorem simulateQ_step {X : Type} {A B : X → Type} {R : Type}
    (F : QueryImpl spec n) (role : Interaction.TwoParty.Role) (order : Schedule)
    (p : OracleComp spec (Choice .focal role X A))
    (c : OracleComp spec (Choice .counterpart role X B))
    (k : ∀ x, A x → B x → OracleComp spec R) :
    simulateQ F (step role order p c k) =
      step role order (simulateQ F p) (simulateQ F c)
        (fun x a b => simulateQ F (k x a b)) := by
  cases role <;> cases order <;> simp only [step, Schedule.seq, simulateQ_bind]

/-- Answering the queries of a run against a sampler answers the queries of every prover step and of
every challenge draw. This holds for any role assignment and either order of the two parties, and
assumes
nothing about the distribution of the draws. -/
theorem simulateQ_runWith_sampler {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} (F : QueryImpl spec n) (order : Schedule) :
    (protocol : FreeM P Unit) → {ProverOut : Generic.Transcript roles protocol → Type} →
    (p : Generic.ProverStrategy roles spec protocol ProverOut) →
    (draw : (c : ChallengeNode roles protocol) → OracleComp spec (challengeSpec roles protocol c)) →
    simulateQ F (runWith order protocol p (sampler roles protocol draw)) =
      runWith order protocol (Generic.ProverStrategy.simulate F p)
        (sampler roles protocol (fun c => simulateQ F (draw c)))
  | .pure ⟨⟩, _, p, _ => by
    rw [runWith_pure, runWith_pure]
    cases order <;> simp only [Schedule.seq, simulateQ_bind, simulateQ_pure] <;> rfl
  | .liftBind a rest, _, p, draw => by
    rw [Interaction.TwoParty.Lens.runWith_node, Interaction.TwoParty.Lens.runWith_node]
    simp only [interaction]
    rw [Generic.ProverStrategy.simulate_node, sampler_node, sampler_node]
    rw [simulateQ_step, simulateQ_map, simulateQ_samplerNode, step_map_right, step_map]
    apply congrArg₂ (fun c k => step (owner roles a) order (simulateQ F p) c k)
    · rfl
    · funext x pn cn
      rw [simulateQ_bind, simulateQ_runWith_sampler F order]
      simp only [simulateQ_pure]
      rfl

/-- Running a focal strategy with a mapped output maps the focal output of the run. -/
theorem run_mapOutput_focal.{u, uMove} {P : PFunctor.{uMove, u}}
    {roles : PFunctor.Lens P rolePoly.{u}}
    {m : Type u → Type u} [Monad m] [LawfulMonad m] (protocol : FreeM P PUnit.{u + 1})
    {A B C : PathAlong roles protocol → Type u} (f : ∀ tr, A tr → B tr) (p : Focal roles m protocol
      A)
    (c : Counterpart roles m protocol C) :
    Interaction.TwoParty.Lens.run protocol (Strategy.mapOutput f p) c =
      (fun r => ⟨r.1, f r.1 r.2.1, r.2.2⟩) <$> Interaction.TwoParty.Lens.run protocol p c := by
  have h := run_mapOutput_mapOutput protocol f (fun _ x => x) p c
  rw [Strategy.mapOutput_id] at h
  rw [h, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  obtain ⟨tr, a, b⟩ := r
  rfl

end Simulate

section SplitSimulation

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {ι κ : Type} {ambient : OracleSpec ι} {spec : OracleSpec κ}
  {n : Type → Type}
  [Monad n] [LawfulMonad n]

/-- `simulateQ_runWith_sampler` for `run`, where the prover's queries are first answered by `ιm` and
then by `h`. -/
theorem simulateQ_run_simulate_sampler (h : QueryImpl spec n)
    (ιm : QueryImpl ambient (OracleComp spec)) (protocol : FreeM P Unit)
    {ProverOut : Generic.Transcript roles protocol → Type}
    (k : Generic.ProverStrategy roles ambient protocol ProverOut)
    (draw : (c : ChallengeNode roles protocol) → OracleComp spec (challengeSpec roles protocol c)) :
    simulateQ h (Interaction.TwoParty.Lens.run protocol (k.simulate ιm) (sampler roles protocol
      draw)) =
      Interaction.TwoParty.Lens.run protocol (k.simulate ⟨fun q => simulateQ h (ιm q)⟩)
        (sampler roles protocol fun c => simulateQ h (draw c)) := by
  rw [Interaction.TwoParty.Lens.run, simulateQ_runWith_sampler,
    Generic.ProverStrategy.simulate_simulate]
  rfl

/-- Answering the queries of a prover commutes with `Strategy.splitSlot`, which separates the
computation of the prover's first step from the prover it returns. -/
theorem splitSlot_simulate (ιm : QueryImpl ambient n) :
    (protocol' : FreeM P Unit) → {ProverOut : Generic.Transcript roles protocol' → Type} →
    (prover : Generic.ProverStrategy roles ambient protocol' ProverOut) →
    Strategy.splitSlot (prover.simulate ιm) =
      (fun k => Generic.ProverStrategy.simulate ιm k) <$> simulateQ ιm (Strategy.splitSlot prover)
  | .pure _, _, prover => by
    simp only [Strategy.splitSlot, Generic.ProverStrategy.simulate_done, simulateQ_map,
      Functor.map_map]
    rfl
  | .liftBind a rest, _, prover => by
    simp only [Strategy.splitSlot, Generic.ProverStrategy.simulate_node, simulateQ_map,
      Functor.map_map, simulateQ_pure]
    exact congrArg (· <$> _) (funext fun v => (LawfulApplicative.map_pure _ _).symm)

/-- Answering the queries of a prover on an appended protocol commutes with `Focal.splitPrefix`,
which turns it into a prover on the prefix that returns a prover for the suffix. -/
theorem splitPrefix_simulate (ιm : QueryImpl ambient n) :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    {ProverOut : Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    (prover : Generic.ProverStrategy roles ambient (protocol₁.append protocol₂) ProverOut) →
    Focal.splitPrefix (prover.simulate ιm) =
      Strategy.mapOutput (fun _ k => Generic.ProverStrategy.simulate ιm k)
        (Generic.ProverStrategy.simulate ιm (Focal.splitPrefix prover))
  | .pure ⟨⟩, protocol₂, _, prover => splitSlot_simulate ιm (protocol₂ ⟨⟩) prover
  | .liftBind a next, protocol₂, _, prover => by
    simp only [Focal.splitPrefix, Strategy.mapOutput, PureEnd.mapOutput,
      Generic.ProverStrategy.simulate_node, simulateQ_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) _).symm
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) v).symm
    exact congrArg (fun f => Choice.map .focal (owner roles a) f v)
      (funext fun x => funext fun r => splitPrefix_simulate ιm (next (roles.toFunB a x))
        (fun path => protocol₂ ⟨roles.toFunB a x, path⟩) r)

end SplitSimulation

/-- On an accepted statement, the guarded run is the run. -/
theorem Verifier.onAccept_run_some {ι : Type} {ambient : OracleSpec ι}
    {protocol' : ProtocolSpec} {T U : Type}
    {ProverOut : Transcript protocol' → Type}
    (V : Verifier ambient protocol' T U) (t : T) (prover : ProverStrategy ambient protocol'
      ProverOut) :
    V.onAccept.run (some t) prover = V.run t prover := rfl

/-- On a rejected statement, the guarded run still plays the protocol and then rejects. -/
theorem Verifier.onAccept_run_none {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {T U : Type}
    {ProverOut : Transcript protocol → Type}
    (V : Verifier ambient protocol T U) (prover : ProverStrategy ambient protocol ProverOut) :
    V.onAccept.run none prover =
      (fun r => ⟨r.1, r.2.1, none⟩) <$> Interaction.TwoParty.Lens.run protocol
        (prover.simulate ⟨fun q => liftM ((ambient + challengeSpec plainRoles protocol).query
          (.inl q))⟩)
        (sampler plainRoles protocol (fun c =>
          liftM ((ambient + challengeSpec plainRoles protocol).query (.inr c)))) := by
  simp only [Verifier.run, Verifier.onAccept, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  simp

/-- Running `V.onAccept` with private coins on `some t` equals running `V` with private coins
on `t` and the same prover. -/
theorem Verifier.onAccept_runWithCoins_some {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {T U : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier ambient protocol T U) (t : T) (p : ProverStrategy (unifSpec + ambient)
      protocol ProverOut) :
    V.onAccept.runWithCoins (some t) p = V.runWithCoins t p := by
  simp only [Verifier.runWithCoins, Verifier.liftWorld_self, Verifier.onAccept]

end Interactive
