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
public import ToMathlib.Control.StateT
public import PolyFun.Interaction.TwoParty.Lens.Compose

/-!
# Plain execution

In the papers, a reduction runs on `(x, w)` as follows. The prover `P(x, w)` and the verifier `V(x)`
exchange messages, and the verifier's messages are fresh random challenges. At the end the verifier
outputs a statement or rejects. Write `⟨P(x, w), V(x)⟩` for the result. This file defines that run.

* **The run.** `Verifier.run V stmt p` runs the prover `p` against the sampler
  (`ArkLib.Interactive.Sampler`), which draws each challenge, and then calls `V.decide` on the
  transcript. The prover does not need to be honest: any `Prover` works, which is what the security
  notions quantify over.
* **The challenges.** The run does not sample. It returns an `OracleComp` whose queries go to
  `ambient + challengeSpec plainSig s`: the ambient oracles (a random oracle, say) and one challenge
  query per challenge node of the protocol. `experiment` (`ArkLib.Interactive.Security.Model`)
  answers the challenge queries with a handler that it takes as an argument. With the uniform
  handler `challengeQueryImpl`, which draws each challenge with `$ᵗ`, the run is the paper's
  public-coin run. The security notions hold relative to whatever handler they are given.
* **The result.** An `Outcome` is a triple `⟨tr, out, verdict⟩`: the transcript, the prover's output
  `out : Out tr`, and the verdict, `some t` for an output statement `t` or `none` for rejection. The
  transcript and the prover output are kept on rejection.
* **Failure.** An interpretation of the ambient queries may also fail or lose probability mass. A
  failed run has no outcome at all. This is different from rejection, which is the outcome with
  `verdict = none`.

## Main definitions

* `Outcome`: the transcript, the prover's output and the verdict of a run.
* `Verifier.run V stmt p`: the run of the verifier `V` against the prover `p`.
* `Reduction.runOutcome R stmt wit` runs the honest prover with a leading private coin slot.
  `Reduction.run` keeps only the accepted results.
* `FreshChallenges`, `FreshChallengesAt`: a query handler answers each challenge query with the
  distribution of a given draw, from every state. Security theorems that interpret the queries with
  an arbitrary handler take this as a hypothesis.

## Main statements

* `simulateQ_runWith_sampler`: answering the queries of a run is answering the queries of each
  prover step and each challenge draw.
* `Prover.simulate_simulate`, `simulateQ_run_simulate_sampler`: two rounds of query answering
  compose into one.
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

/-- The identity inclusion preserves the response to each query. -/
theorem SubSpec.identity_lawful {ι : Type} (spec : OracleSpec ι) :
    @LawfulSubSpec _ _ spec spec (SubSpec.identity spec) := by
  let := SubSpec.identity spec
  exact ⟨fun _ => Function.bijective_id⟩

end OracleSpec

namespace QueryImpl

open OracleSpec OracleComp

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Reassociate three oracle slots while preserving each query and its response type. -/
def reassocRight : QueryImpl ((a + b) + c) (OracleComp (a + (b + c))) where
  toFun
  | .inl (.inl q) => liftM ((a + (b + c)).query (.inl q))
  | .inl (.inr q) => liftM ((a + (b + c)).query (.inr (.inl q)))
  | .inr q => liftM ((a + (b + c)).query (.inr (.inr q)))

/-- Reassociating the handlers with the slots preserves the interpreted computation. -/
theorem simulateQ_reassocRight {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (program : OracleComp ((a + b) + c) α) :
    simulateQ (ha + (hb + hc)) (simulateQ reassocRight program) =
      simulateQ ((ha + hb) + hc) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro ((q | q) | q)
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inl q)
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inr (.inl q))
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inr (.inr q))

variable {ambient : OracleSpec ι} {chal : OracleSpec κ}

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

/-- The result of a run: the transcript `tr`, the prover's output `out : Out tr`, and the
verifier's verdict, `some t` for an output statement `t : StmtOut tr.path` or `none` for
rejection. The output statement type may depend on the shape path of the transcript. -/
abbrev Outcome {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)
    (s : FreeM P Unit) (Out : Transcript l s → Type) (StmtOut : Path s → Type) :=
  (tr : Transcript l s) × Out tr × Option (StmtOut tr.path)

/-- Run the verifier `V` on the input statement `stmt` against the prover `p`. This is the
definition to read first.

The prover plays the protocol against the sampler, which answers each challenge with a
challenge query. Then `V.decide` reads the input statement and the transcript and returns the
verdict. The prover's queries go to `ambient` and the challenge draws to
`challengeSpec plainSig s`. -/
def Verifier.run {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier ambient s S T) (stmt : S) (p : Prover plainSig ambient s Out) :
    OracleComp (ambient + challengeSpec plainSig s) (Outcome plainSig s Out T) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run s
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec plainSig s))))
    (sampler plainSig s (QueryImpl.ofLift (challengeSpec plainSig s)
      (OracleComp (ambient + challengeSpec plainSig s))))
  let verdict ← OracleComp.liftComp
    (V.decide stmt (Transcript.path tr) (toPlainView s tr)).run
    (ambient + challengeSpec plainSig s)
  pure ⟨tr, out, verdict⟩

/-- The handler `impl` answers every challenge query `c` with the distribution of `draw c`. Since
the semantics of bind is lawful, this holds after every history of earlier queries. Ambient queries
may lose probability mass, but a challenge query has exactly the mass of its draw. -/
def FreshChallenges {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly} {s : FreeM P PUnit}
    (handler : QueryImpl (ambient + challengeSpec l s) m)
    (draw : QueryImpl (challengeSpec l s) ProbComp) : Prop :=
  ∀ c (event : challengeSpec l s c → Prop),
    Pr{let x ← handler (.inr c)}[event x] = Pr{let x ← draw c}[event x]

/-- `FreshChallenges` for a handler with state: from every state, the challenge query `c` has
the distribution of `draw c`. The challenge may change the state. -/
def FreshChallengesAt {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {σ : Type} {ambient : OracleSpec ι}
    {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly} {s : FreeM P PUnit}
    (handler : QueryImpl (ambient + challengeSpec l s) (StateT σ m))
    (draw : QueryImpl (challengeSpec l s) ProbComp) : Prop :=
  ∀ st c (event : challengeSpec l s c → Prop),
    Pr{let x ← (handler (.inr c)).run' st}[event x] = Pr{let x ← draw c}[event x]

/-- Answering challenges with `draw` and ambient queries with `impl` gives fresh challenges. -/
theorem freshChallengesAt_addLift {ι : Type} {σ : Type}
    {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly} {s : FreeM P PUnit}
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (draw : QueryImpl (challengeSpec l s) ProbComp) :
    FreshChallengesAt
      (impl.addLift draw : QueryImpl (ambient + challengeSpec l s) (StateT σ ProbComp)) draw := by
  intro st c event
  simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply,
    StateT.liftM_def, StateT.run'_lift']

/-- Every possible verdict of a run is a possible verdict of the decision on its transcript. -/
theorem Verifier.verdict_mem_support_run {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier ambient s S T) (stmt : S) (p : Prover plainSig ambient s Out)
    {obs : Outcome plainSig s Out T} (h : obs ∈ support (V.run stmt p)) :
    obs.2.2 ∈ support
      (V.decide stmt (Transcript.path obs.1) (toPlainView s obs.1)).run := by
  simp only [Verifier.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨tr, out, _⟩, -, verdict, hv, rfl⟩ := h
  simpa only [mem_support_liftComp_iff] using hv

/-- Lift a verifier's decision into the world through its declared inclusion. -/
def Verifier.liftWorld {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {s : Protocol} {S : Type} {T : Path s → Type}
    (V : Verifier verifierSpec s S T)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Verifier ambient s S T :=
  letI := embedding
  ⟨fun stmt p view => OptionT.mk (liftComp (V.decide stmt p view).run ambient)⟩

/-- The identity inclusion preserves the verifier. -/
@[simp] theorem Verifier.liftWorld_self {ι : Type} {ambient : OracleSpec ι} {s : Protocol}
    {S : Type} {T : Path s → Type} (V : Verifier ambient s S T) :
    V.liftWorld (ambient := ambient) = V := by
  cases V
  unfold Verifier.liftWorld
  congr
  funext stmt p view
  change liftComp _ ambient = _
  exact liftComp_self _

/-- Run a prover with private coins and embed the verifier's decision into the world.
The run orders its slots as coins, world and challenges. -/
def Verifier.runWithCoins {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (stmt : S) (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) (Outcome plainSig s Out T) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
    (sampler plainSig s QueryImpl.challengeWithCoins)
  let verdict ← simulateQ QueryImpl.verifierWithCoins
    ((V.liftWorld embedding).decide stmt (Transcript.path tr) (toPlainView s tr)).run
  pure ⟨tr, out, verdict⟩

/-- Run a reduction on the input statement `stmt` and witness `wit`: the verifier's run
against the honest prover `R.prover stmt wit`. -/
def Reduction.runOutcome {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {W : S → Type} {T : Path s → Type}
    {Out : Transcript plainSig s → Type}
    (R : Reduction ambient s S W T Out) (stmt : S) (wit : W stmt) :
    OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) (Outcome plainSig s Out T) :=
  R.verifier.runWithCoins stmt (R.prover stmt wit)

/-- `Reduction.runOutcome` with rejection as failure of `OptionT`: an accepted run returns the
transcript, the prover's output and the output statement. -/
def Reduction.run {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {W : S → Type} {T : Path s → Type}
    {Out : Transcript plainSig s → Type}
    (R : Reduction ambient s S W T Out) (stmt : S) (wit : W stmt) :
    OptionT (OracleComp (unifSpec + (ambient + challengeSpec plainSig s)))
      ((tr : Transcript plainSig s) × Out tr × T tr.path) :=
  OptionT.mk do
    let ⟨tr, out, verdict⟩ ← R.runOutcome stmt wit
    pure (verdict.map fun t => ⟨tr, out, t⟩)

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
every challenge draw. This holds for any signature and either order of the two parties, and assumes
nothing about the distribution of the draws. -/
theorem simulateQ_runWith_sampler {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly0} (F : QueryImpl spec n) (order : Schedule) :
    (s : FreeM P Unit) → {Out : Transcript l s → Type} →
    (p : Prover l spec s Out) →
    (draw : (c : ChallengeNode l s) → OracleComp spec (challengeSpec l s c)) →
    simulateQ F (runWith order s p (sampler l s draw)) =
      runWith order s (Prover.simulate F p)
        (sampler l s (fun c => simulateQ F (draw c)))
  | .pure ⟨⟩, _, p, _ => by
    rw [runWith_pure, runWith_pure]
    cases order <;> simp only [Schedule.seq, simulateQ_bind, simulateQ_pure] <;> rfl
  | .liftBind a rest, _, p, draw => by
    rw [Interaction.TwoParty.Lens.runWith_node, Interaction.TwoParty.Lens.runWith_node]
    simp only [interaction]
    rw [Prover.simulate_node, sampler_node, sampler_node]
    rw [simulateQ_step, simulateQ_map, simulateQ_samplerNode, step_map_right, step_map]
    apply congrArg₂ (fun c k => step (owner l a) order (simulateQ F p) c k)
    · rfl
    · funext x pn cn
      rw [simulateQ_bind, simulateQ_runWith_sampler F order]
      simp only [simulateQ_pure]
      rfl

end Simulate

section SplitSimulation

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
  {ι κ : Type} {ambient : OracleSpec ι} {spec : OracleSpec κ}
  {n : Type → Type}
  [Monad n] [LawfulMonad n]

/-- `simulateQ_runWith_sampler` for `run`, where the prover's queries are first answered by `ιm` and
then by `h`. -/
theorem simulateQ_run_simulate_sampler (h : QueryImpl spec n)
    (ιm : QueryImpl ambient (OracleComp spec)) (s : FreeM P Unit)
    {Out : Transcript l s → Type} (k : Prover l ambient s Out)
    (draw : (c : ChallengeNode l s) → OracleComp spec (challengeSpec l s c)) :
    simulateQ h (Interaction.TwoParty.Lens.run s (k.simulate ιm) (sampler l s draw)) =
      Interaction.TwoParty.Lens.run s (k.simulate ⟨fun q => simulateQ h (ιm q)⟩)
        (sampler l s fun c => simulateQ h (draw c)) := by
  rw [Interaction.TwoParty.Lens.run, simulateQ_runWith_sampler, Prover.simulate_simulate]
  rfl

/-- Answering the queries of a prover commutes with `Strategy.splitSlot`, which separates the
computation of the prover's first step from the prover it returns. -/
theorem splitSlot_simulate (ιm : QueryImpl ambient n) :
    (s : FreeM P Unit) → {Out : Transcript l s → Type} →
    (prover : Prover l ambient s Out) →
    Strategy.splitSlot (prover.simulate ιm) =
      (fun k => Prover.simulate ιm k) <$> simulateQ ιm (Strategy.splitSlot prover)
  | .pure _, _, prover => by
    simp only [Strategy.splitSlot, Prover.simulate_done, simulateQ_map, Functor.map_map]
    rfl
  | .liftBind a rest, _, prover => by
    simp only [Strategy.splitSlot, Prover.simulate_node, simulateQ_map, Functor.map_map,
      simulateQ_pure]
    exact congrArg (· <$> _) (funext fun v => (LawfulApplicative.map_pure _ _).symm)

/-- Answering the queries of a prover on an appended protocol commutes with `Focal.splitPrefix`,
which turns it into a prover on the prefix that returns a prover for the suffix. -/
theorem splitPrefix_simulate (ιm : QueryImpl ambient n) :
    (s₁ : FreeM P Unit) → (s₂ : Path s₁ → FreeM P Unit) →
    {Out : Transcript l (s₁.append s₂) → Type} →
    (prover : Prover l ambient (s₁.append s₂) Out) →
    Focal.splitPrefix (prover.simulate ιm) =
      Strategy.mapOutput (fun _ k => Prover.simulate ιm k)
        (Prover.simulate ιm (Focal.splitPrefix prover))
  | .pure ⟨⟩, s₂, _, prover => splitSlot_simulate ιm (s₂ ⟨⟩) prover
  | .liftBind a next, s₂, _, prover => by
    simp only [Focal.splitPrefix, Strategy.mapOutput, PureEnd.mapOutput, Prover.simulate_node,
      simulateQ_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) _).symm
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) v).symm
    exact congrArg (fun f => Choice.map .focal (owner l a) f v)
      (funext fun x => funext fun r => splitPrefix_simulate ιm (next (l.toFunB a x))
        (fun p => s₂ ⟨l.toFunB a x, p⟩) r)

end SplitSimulation

/-- On an accepted statement, the guarded run is the run. -/
theorem Verifier.onAccept_run_some {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Type} {U : Path s → Type}
    {Out : Transcript plainSig s → Type}
    (V : Verifier ambient s T U) (t : T) (prover : Prover plainSig ambient s Out) :
    V.onAccept.run (some t) prover = V.run t prover := rfl

/-- On a rejected statement, the guarded run still plays the protocol and then rejects. -/
theorem Verifier.onAccept_run_none {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Type} {U : Path s → Type}
    {Out : Transcript plainSig s → Type}
    (V : Verifier ambient s T U) (prover : Prover plainSig ambient s Out) :
    V.onAccept.run none prover =
      (fun r => ⟨r.1, r.2.1, none⟩) <$> Interaction.TwoParty.Lens.run s
        (prover.simulate ⟨fun q => liftM ((ambient + challengeSpec plainSig s).query (.inl q))⟩)
        (sampler plainSig s (fun c =>
          liftM ((ambient + challengeSpec plainSig s).query (.inr c)))) := by
  simp only [Verifier.run, Verifier.onAccept, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  simp

/-- On an accepted statement the guarded private-coin run equals the original run. -/
theorem Verifier.onAccept_runWithCoins_some {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Type} {U : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier ambient s T U) (t : T) (p : Prover plainSig (unifSpec + ambient) s Out) :
    V.onAccept.runWithCoins (some t) p = V.runWithCoins t p := by
  simp only [Verifier.runWithCoins, Verifier.liftWorld_self, Verifier.onAccept]

end Interactive
