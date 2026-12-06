/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Execution
public import ArkLib.Interactive.LiftContext
public import ArkLib.Interactive.Oracle.Reassociation
public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.Interactive.Reduction
public import ArkLib.ToMathlib.Logic.SigmaCast

/-!
# Sequential composition of reductions

This file defines the sequential composition of a prefix reduction `R₁` with a family of suffix
reductions `R₂ path`, one for each prefix path `path`, and states how the composed reduction runs.

The prefix prover ends by handing over an intermediate statement `t` together with a witness
`w : W₂ path t` for it, so the witness type may depend on the statement. The suffix prover
`(R₂ path).prover t w` then continues the interaction. The composed verifier is the appended
verifier: it decides as `R₁.verifier` on the prefix transcript and, if that accepts with some
intermediate statement, as `(R₂ path).verifier` from that statement on the suffix transcript.

A run of the composed reduction performs both interactions before any decision. The prefix
decision is therefore made after the suffix interaction, and sees the ambient oracle state that
the suffix interaction left. `Reduction.append_runOutcome` makes this order explicit, and the
completeness theorems need a hypothesis that undoes it.

## Main definitions

* `Reduction.append R₁ R₂`: run `R₁`, then `R₂ path` from the statement and witness that `R₁`'s
  prover hands over.
* `OracleReduction.append R₁ R₂ compatible`: the same for oracle reductions. Here the prefix
  prover hands over a claim, a statement with its oracle data, and a witness for that claim.
* `Proof.append`, `OracleProof.append`: the special cases with a proof as suffix.
* `splitOut`: the prover output family of an appended protocol, and `splitOut.ofAppend`, the cast
  of a suffix output into it.
* `OracleVerifier.decideOnAccept`, `OracleVerifier.runOnAccept`: the suffix decision and run on
  an optional claim, which is `none` when the prefix rejects.

## Main statements

* `Reduction.append_runOutcome`: the composed run is the prefix interaction, the suffix
  interaction, the prefix decision, and the suffix decision after acceptance.
* `OracleReduction.append_runOutcome`: the same for oracle reductions.
* `OracleReduction.append_runOutcome_eq_onAccept`: the oracle run with the suffix decision taken
  on the accepted claim, which outputs the suffix output data.

## Implementation notes

The intermediate statement, the suffix output statement and the prover output may depend on the
paths and transcripts of the run. On an appended transcript
`Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂`, the suffix types at `tr₂` agree with the
composed types only up to `Generic.Transcript.split_append`, so the composed prover casts its output
(`splitOut.ofAppend`).

An oracle verifier's output oracles are given by an output map, which sees the input statement,
the path and the view, but not the intermediate statement that the prefix accepted. The suffix's
output map, in contrast, is indexed by that intermediate statement. The certificate `compatible`
(`OracleVerifier.OutputCompatibility`) supplies one composite output map that agrees with the
suffix's map on every intermediate statement the prefix can accept. The prefix decision may query
ambient oracles, which an output map cannot, so the composite map cannot simply rerun it.

Completeness of both compositions is in `ArkLib/Interactive/Security/Composition/Completeness.lean`.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ## Split transcripts -/

section split

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}

/-- The paths of the two parts of an appended transcript are the split of its path. -/
theorem Generic.Transcript.paths_eq_split_append (tr₁ : Generic.Transcript roles protocol₁)
    (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) :
    (⟨tr₁.path, tr₂.path⟩ : (path : Path protocol₁) × Path (protocol₂ path)) =
      Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path := by
  rw [Generic.Transcript.path_append, Path.split_append]

/-- The prover output family of an appended protocol: at a transcript of the appended protocol,
the suffix's output family at the split transcript. -/
abbrev splitOut (Out : (path : Path protocol₁) → Generic.Transcript roles (protocol₂ path) → Type)
    (tr : Generic.Transcript roles (protocol₁.append protocol₂)) : Type :=
  Out (Generic.Transcript.split protocol₁ protocol₂ tr).1.path (Generic.Transcript.split protocol₁
      protocol₂ tr).2

/-- A suffix output after the parts `tr₁` and `tr₂` is an output of `splitOut` at their append.
The cast follows `Generic.Transcript.split_append`. -/
def splitOut.ofAppend (Out : (path : Path protocol₁) → Generic.Transcript roles
    (protocol₂ path) → Type)
    (tr₁ : Generic.Transcript roles protocol₁) (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path))
      (out : Out tr₁.path tr₂) :
    splitOut Out (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) :=
  sigmaCast (fun (t : Generic.Transcript roles protocol₁) (u : Generic.Transcript roles (protocol₂
      t.path)) => Out
    t.path u)
    (Generic.Transcript.split_append protocol₁ protocol₂ tr₁ tr₂).symm out

/-- `splitOut.ofAppend` only transports its argument. -/
theorem splitOut.ofAppend_heq (Out : (path : Path protocol₁) → Generic.Transcript roles
    (protocol₂ path)
    → Type)
    (tr₁ : Generic.Transcript roles protocol₁) (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path))
      (out : Out tr₁.path tr₂) :
    HEq (splitOut.ofAppend Out tr₁ tr₂ out) out := by
  unfold splitOut.ofAppend
  exact sigmaCast_heq _ _ _

end split

/-! ## Simulating an appended prover -/

section simulate

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Simulating an appended prover simulates the prefix prover, the construction of the suffix
prover, and the suffix prover. -/
theorem Generic.ProverStrategy.simulate_append (impl : QueryImpl ambient m) :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    {Mid : Generic.Transcript roles protocol₁ → Type} → {ProverOut : Generic.Transcript roles
      (protocol₁.append
      protocol₂) → Type} →
    (p : Generic.ProverStrategy roles ambient protocol₁ Mid) →
    (f : (tr : Generic.Transcript roles protocol₁) → Mid tr → OracleComp ambient
      (Generic.ProverStrategy roles ambient (protocol₂ tr.path) (fun tail => ProverOut
        (Generic.Transcript.append protocol₁
        protocol₂ tr tail)))) →
    Generic.ProverStrategy.simulate impl (Generic.ProverStrategy.append p f) =
      Generic.ProverStrategy.append (Generic.ProverStrategy.simulate impl p)
        (fun tr mid => Generic.ProverStrategy.simulate impl <$> simulateQ impl (f tr mid))
  | .pure ⟨⟩, protocol₂, _, _, p, f =>
    (Generic.ProverStrategy.simulate_joinSlot (protocol := protocol₂ ⟨⟩) impl (p >>= f ⟨⟩)).trans
      (by rw [simulateQ_bind, _root_.map_bind]; rfl)
  | .liftBind a next, protocol₂, Mid, ProverOut, p, f => by
    simp only [Generic.ProverStrategy.append, Focal.compFlat, PureEnd.graft,
      Generic.ProverStrategy.simulate_node,
      simulateQ_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) v).symm
    exact congrArg (fun g => Choice.map .focal (owner roles a) g v)
      (funext fun x => funext fun r => Generic.ProverStrategy.simulate_append impl (next
        (roles.toFunB a x))
        (fun q => protocol₂ ⟨roles.toFunB a x, q⟩) (Mid := fun tr => Mid ⟨x, tr⟩)
        (ProverOut := fun tr => ProverOut ⟨x, tr⟩) r (fun tr => f ⟨x, tr⟩))

end simulate

/-! ## Appending reductions -/

section reduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol}
  {StmtIn : Type} {WitIn : StmtIn → Type} {StmtOut : Path protocol₁ → Type} {W₂ : (path' : Path
    protocol₁) → StmtOut path' → Type}
  {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type}
  {Out : (path' : Path protocol₁) → Transcript (protocol₂ path') → Type}

/-- Sequential composition of reductions. The prefix reduction `R₁` ends with its prover handing
over an intermediate statement `t` and a witness for it. At the prefix path `path`, the suffix
reduction `R₂ path` continues from that statement and witness.

The verifier is `Verifier.append`. The prover is `Generic.ProverStrategy.append` of the
prefix prover and
the suffix prover `(R₂ path).prover t w`, with its output cast into `splitOut ProverOut`. -/
def Reduction.append
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path)) :
    Reduction ambient (protocol₁.append protocol₂) StmtIn WitIn (splitFamily U) (splitOut Out) where
  prover stmt w := Generic.ProverStrategy.append (R₁.prover stmt w) fun tr mid =>
    pure (Strategy.mapOutput (fun tail => splitOut.ofAppend Out tr tail)
      ((R₂ (Generic.Transcript.path tr)).prover mid.1 mid.2))
  verifier := R₁.verifier.append fun path => (R₂ path).verifier

/-- Sequential composition of proofs: the prefix reduction hands over an intermediate statement
and witness, and the suffix is a proof. -/
abbrev Proof.append {ι : Type} {ambient : OracleSpec ι} {protocol₁ : Protocol}
    {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {WitIn : StmtIn → Type} {StmtOut : Path
      protocol₁ → Type}
    {W₂ : (path' : Path protocol₁) → StmtOut path' → Type}
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path' : Path protocol₁) → Proof ambient (protocol₂ path') (StmtOut path') (W₂ path')) :
    Proof ambient (protocol₁.append protocol₂) StmtIn WitIn :=
  Reduction.append R₁ R₂

/-- On an appended transcript, the composed decision is the prefix decision followed by the
suffix decision, with the suffix output transported to the split path. -/
theorem Verifier.append_decide_run_append {StmtIn : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (stmt : StmtIn) (tr₁ : Transcript protocol₁) (tr₂ : Transcript
      (protocol₂ tr₁.path)) :
    ((V₁.append V₂).decide stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂).path
        (toPlainView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).run =
      Option.map (sigmaCast U (Generic.Transcript.paths_eq_split_append tr₁ tr₂)) <$>
        (V₁.decide stmt tr₁.path (toPlainView protocol₁ tr₁) >>= fun mid =>
          (V₂ tr₁.path).decide mid tr₂.path (toPlainView _ tr₂)).run := by
  have key : ∀ {x y : (path : Path protocol₁) × Path (protocol₂ path)} (h : x = y)
      (a : OptionT (OracleComp ambient) (U y.1 y.2))
      (b : OptionT (OracleComp ambient) (U x.1 x.2)), HEq a b →
      a.run = Option.map (sigmaCast U h) <$> b.run := by
    intro x y h a b hab
    subst h
    cases hab
    have hid : Option.map (sigmaCast U (rfl : x = x)) = id := funext fun v => by cases v <;> rfl
    rw [hid, LawfulFunctor.id_map]
  exact key _ _ _ (Verifier.append_decide_transcript V₁ V₂ stmt tr₁ tr₂)

/-- A run of an appended reduction is the prefix interaction, the suffix interaction against the
handed-over suffix prover, the prefix decision, and the suffix decision after acceptance. -/
theorem Reduction.append_runOutcome
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (stmt : StmtIn) (w : WitIn stmt) :
    let full := unifSpec + (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode plainRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec plainRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    (R₁.append R₂).runOutcome stmt w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁ (Generic.ProverStrategy.simulate toFull
        (R₁.prover stmt w))
        (sampler plainRoles protocol₁ (prefixDraw plainRoles protocol₁ protocol₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull ((R₂ (Generic.Transcript.path o.1)).prover
          o.2.1.1 o.2.1.2))
        (sampler plainRoles _ (suffixDraw plainRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path
          o.1)))
      let mid ← simulateQ QueryImpl.verifierWithCoins (R₁.verifier.decide stmt
        (Generic.Transcript.path o.1)
        (toPlainView protocol₁ o.1)).run
      let v ← simulateQ QueryImpl.verifierWithCoins
        ((R₂ (Generic.Transcript.path o.1)).verifier.onAccept.decide mid
        (Generic.Transcript.path r.1) (toPlainView _ r.1)).run
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, splitOut.ofAppend Out
        o.1 r.1 r.2.1,
        v.map (sigmaCast U (Generic.Transcript.paths_eq_split_append o.1 r.1))⟩) := by
  intro full toFull draw
  simp only [Reduction.runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self, Reduction.append]
  rw [plainSampler_append_eq]
  rw [Generic.ProverStrategy.simulate_append]
  rw [run_appendSampler, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with ⟨tr₁, mid, ⟨⟩⟩
  simp only [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  rw [Generic.ProverStrategy.simulate_mapOutput]
  conv_lhs => rw [← Strategy.mapOutput_id (sampler plainRoles _ _), run_mapOutput_mapOutput]
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr₂, out, ⟨⟩⟩
  dsimp only
  rw [Verifier.append_decide_run_append]
  simp only [OptionT.run_bind, Verifier.onAccept, Option.elimM, simulateQ_bind, bind_assoc,
    map_eq_bind_pure_comp]
  refine bind_congr fun mid => ?_
  cases mid <;> simp

end reduction

/-! ## Oracle decisions on an optional claim -/

section onAccept

variable {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle} {outputOracles : Path protocol →
    OracleBundle}
  {ProverOut : OracleTranscript protocol → Type}

/-- The decision of an oracle verifier on an optional input claim, a statement with its input
oracle data. On `none` it rejects without queries. On `some c` it decides on `tr` from `c` and
pairs an accepted statement with the output data. This is the oracle form of the decision of
`Verifier.onAccept`. -/
def OracleVerifier.decideOnAccept (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles)
    (claim : Option (StmtIn × inputOracles.Data)) (tr : OracleTranscript protocol) :
    OracleComp ambient (Option (OracleVerifier.Output StmtOut outputOracles tr.path)) :=
  match claim with
  | none => pure none
  | some c => Option.map (fun t => (t, V.outputOn c.1 c.2 tr)) <$> V.decideOn c.1 c.2 tr

/-- The private-coin run equals the prover and sampler interaction followed by `decideOn` on
the resulting transcript. An accepted verdict pairs the output statement with `outputOn`. -/
theorem OracleVerifier.runWithCoins_eq_decideOn (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (prover : OracleProverStrategy (unifSpec + ambient)
      protocol ProverOut) :
    V.runWithCoins stmt data prover = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
        (prover.simulate QueryImpl.proverWithCoins)
        (sampler oracleRoles protocol QueryImpl.challengeWithCoins)
      let verdict ← simulateQ QueryImpl.verifierWithCoins (V.decideOn stmt data tr)
      pure ⟨tr, out, verdict.map fun t => (t, V.outputOn stmt data tr)⟩) := by
  rw [OracleVerifier.runWithCoins_eq V stmt data prover (OracleSpec.SubSpec.identity ambient),
    OracleVerifier.liftWorld_self]
  simp only [OracleVerifier.decideOn, OracleVerifier.simulateQ_decideWith, OracleVerifier.outputOn]

/-- Run the prover with private coins on an optional input claim. If the claim supplies a
statement and input oracle data, the verifier decides on that input and the transcript.
With no claim, the prover still interacts and the verifier rejects. -/
def OracleVerifier.runOnAccept (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles)
    (claim : Option (StmtIn × inputOracles.Data)) (prover : OracleProverStrategy
      (unifSpec + ambient)
      protocol ProverOut) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol))
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
    (prover.simulate QueryImpl.proverWithCoins)
        (sampler oracleRoles protocol QueryImpl.challengeWithCoins)
  let verdict ← simulateQ QueryImpl.verifierWithCoins (V.decideOnAccept claim tr)
  pure ⟨tr, out, verdict⟩

/-- With a supplied claim, `runOnAccept` equals `runWithCoins` on its statement and oracle data. -/
theorem OracleVerifier.runOnAccept_some (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (c : StmtIn × inputOracles.Data) (prover : OracleProverStrategy (unifSpec + ambient)
      protocol ProverOut) :
    V.runOnAccept (some c) prover = V.runWithCoins c.1 c.2 prover := by
  rw [OracleVerifier.runWithCoins_eq_decideOn, OracleVerifier.runOnAccept]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  simp only [OracleVerifier.decideOnAccept, simulateQ_map, bind_map_left]

end onAccept

/-! ## Appending oracle reductions -/

section oracleReduction

variable {ι : Type} {ambient : OracleSpec ι} {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol}
  {StmtIn : Type} {WitIn : StmtIn × inputOracles.Data → Type} {StmtOut : Path protocol₁ → Type}
  {middle : Path protocol₁ → OracleBundle}
  {W₂ : (path' : Path protocol₁) → StmtOut path' × (middle path').Data → Type}
  {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type}
  {outputOracles : (path' : Path protocol₁) → Path (protocol₂ path') → OracleBundle}
  {Out : (path' : Path protocol₁) → OracleTranscript (protocol₂ path') → Type}

/-- Sequential composition of oracle reductions. The prefix reduction `R₁` ends with its prover
handing over an intermediate claim `c`, a statement with its oracle data, and a witness for it.
At the prefix path `path`, the suffix reduction `R₂ path` continues from that claim and witness.

The verifier is `OracleVerifier.append` with the output-map certificate `compatible`. The prover is
`Generic.ProverStrategy.append` of the prefix prover and the suffix prover
`(R₂ path).prover c.1 c.2 w`,
with its output cast into `splitOut ProverOut`. -/
def OracleReduction.append
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier) :
    OracleReduction ambient (protocol₁.append protocol₂) StmtIn inputOracles WitIn (splitFamily U)
      (OracleVerifier.splitOutputs outputOracles) (splitOut Out) where
  prover stmt data w := Generic.ProverStrategy.append (R₁.prover stmt data w) fun tr mid =>
    pure (Strategy.mapOutput (fun tail => splitOut.ofAppend Out tr tail)
      ((R₂ (Generic.Transcript.path tr)).prover mid.1.1 mid.1.2 mid.2))
  verifier := R₁.verifier.append (fun path => (R₂ path).verifier) compatible

/-- Sequential composition of oracle proofs: the prefix oracle reduction hands over an
intermediate claim and witness, and the suffix is an oracle proof. -/
abbrev OracleProof.append
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) → OracleProof ambient (protocol₂ path) (StmtOut path)
      (middle path) (W₂ path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier) :
    OracleProof ambient (protocol₁.append protocol₂) StmtIn inputOracles WitIn :=
  OracleReduction.append R₁ R₂ compatible

/-- The prefix decision on `tr₁` followed, after acceptance, by the suffix decision on `tr₂`
from the prefix output data. -/
def OracleVerifier.appendDecideOn
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier ambient (protocol₂ path') (StmtOut path')
      (U path') (middle path') (outputOracles path'))
    (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    OracleComp ambient (Option (U tr₁.path tr₂.path)) :=
  V₁.decideOn stmt data tr₁ >>= fun
    | none => pure none
    | some mid => (V₂ tr₁.path).decideOn mid (V₁.outputOn stmt data tr₁) tr₂

/-- On an appended transcript, the composed oracle decision is the prefix decision followed,
after acceptance, by the suffix decision from the prefix output data. The suffix output is
transported to the split path. -/
theorem OracleVerifier.append_decideOn_append
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OracleVerifier.OutputCompatibility V₁ V₂) (stmt : StmtIn)
      (data : inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    (V₁.append V₂ compatible).decideOn stmt data (Generic.Transcript.append protocol₁
      protocol₂ tr₁ tr₂) =
      Option.map (sigmaCast U (Generic.Transcript.paths_eq_split_append tr₁ tr₂)) <$>
        OracleVerifier.appendDecideOn V₁ V₂ stmt data tr₁ tr₂ := by
  have key : ∀ {x y : (path : Path protocol₁) × Path (protocol₂ path)} (h : x = y)
      (a : OracleComp ambient (Option (U y.1 y.2)))
      (b : OracleComp ambient (Option (U x.1 x.2))), HEq a b →
      a = Option.map (sigmaCast U h) <$> b := by
    intro x y h a b hab
    subst h
    cases hab
    have hid : Option.map (sigmaCast U (rfl : x = x)) = id := funext fun v => by cases v <;> rfl
    rw [hid, LawfulFunctor.id_map]
  exact key _ _ _ (OracleVerifier.append_decideOn V₁ V₂ compatible stmt data tr₁ tr₂)

/-- A run of an appended oracle reduction is the prefix interaction, the suffix interaction
against the handed-over suffix prover, the prefix decision, and the suffix decision after
acceptance. The output data is the composed verifier's output data on the whole transcript. -/
theorem OracleReduction.append_runOutcome
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path' : Path protocol₁) →
      OracleReduction ambient (protocol₂ path') (StmtOut path') (middle path') (W₂ path') (U path')
        (outputOracles path') (Out path'))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path' => (R₂ path').verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn (stmt, data)) :
    let full := unifSpec + (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    (R₁.append R₂ compatible).runOutcome stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁ (Generic.ProverStrategy.simulate toFull
        (R₁.prover stmt data
        w))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path
          o.1)))
      let v ← simulateQ QueryImpl.verifierWithCoins (OracleVerifier.appendDecideOn R₁.verifier
        (fun path' => (R₂ path').verifier) stmt data o.1 r.1)
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, splitOut.ofAppend Out
        o.1 r.1 r.2.1,
        v.map fun u => (sigmaCast U (Generic.Transcript.paths_eq_split_append o.1 r.1) u,
          (R₁.verifier.append (fun path' => (R₂ path').verifier) compatible).outputOn stmt data
            (Generic.Transcript.append protocol₁ protocol₂ o.1 r.1))⟩) := by
  intro full toFull draw
  simp only [OracleReduction.runOutcome, OracleVerifier.runWithCoins_eq_decideOn,
    OracleReduction.append]
  rw [sampler_append_eq]
  rw [Generic.ProverStrategy.simulate_append]
  rw [run_appendSampler, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with ⟨tr₁, mid, ⟨⟩⟩
  simp only [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  rw [Generic.ProverStrategy.simulate_mapOutput]
  conv_lhs => rw [← Strategy.mapOutput_id (sampler oracleRoles _ _), run_mapOutput_mapOutput]
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr₂, out, ⟨⟩⟩
  dsimp only
  have hd := OracleVerifier.append_decideOn_append R₁.verifier (fun path' => (R₂ path').verifier)
    compatible stmt data tr₁ tr₂
  rw [hd, simulateQ_map, map_eq_bind_pure_comp, bind_assoc]
  simp only [OracleVerifier.outputOn, Function.comp_apply, LawfulMonad.pure_bind, Option.map_map]
  rfl

/-- A run of an appended oracle reduction with the two decisions separated: the prefix
interaction, the suffix interaction, the prefix decision, and the suffix decision on the
accepted claim (`OracleVerifier.decideOnAccept`). The claim pairs the accepted intermediate
statement with the prefix output data. The output data of an accepted run is the suffix output
data, transported to the split path. This form does not mention the certificate `compatible`:
the certificate fixes the composed output data only off the accepted runs. -/
theorem OracleReduction.append_runOutcome_eq_onAccept
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn (stmt, data)) :
    let full := unifSpec + (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    (R₁.append R₂ compatible).runOutcome stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁ (Generic.ProverStrategy.simulate toFull
        (R₁.prover stmt data
        w))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path
          o.1)))
      let mid ← simulateQ QueryImpl.verifierWithCoins (R₁.verifier.decideOn stmt data o.1)
      let v ← simulateQ QueryImpl.verifierWithCoins
        ((R₂ (Generic.Transcript.path o.1)).verifier.decideOnAccept
        (mid.map fun t => (t, R₁.verifier.outputOn stmt data o.1)) r.1)
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, splitOut.ofAppend Out
        o.1 r.1 r.2.1,
        v.map (sigmaCast (fun path q => OracleVerifier.Output (U path) (outputOracles path) q)
          (Generic.Transcript.paths_eq_split_append o.1 r.1))⟩) := by
  intro full toFull draw
  rw [OracleReduction.append_runOutcome]
  refine bind_congr fun o => bind_congr fun r => ?_
  simp only [OracleVerifier.appendDecideOn, simulateQ_bind, bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun mid hmid => ?_
  cases mid with
  | none =>
    simp only [Option.map_none, OracleVerifier.decideOnAccept, simulateQ_pure,
      LawfulMonad.pure_bind]
  | some m =>
    have hm : some m ∈ support (R₁.verifier.decideOn stmt data o.1) :=
      support_simulateQ_subset _ _ hmid
    have hout := OracleVerifier.append_outputOn R₁.verifier (fun path => (R₂ path).verifier)
      compatible stmt data o.1 r.1 m hm
    simp only [Option.map_some, OracleVerifier.decideOnAccept, simulateQ_map, bind_map_left,
      Option.map_map]
    have hf : (fun u => (sigmaCast U (Generic.Transcript.paths_eq_split_append o.1 r.1) u,
        (R₁.verifier.append (fun path => (R₂ path).verifier) compatible).outputOn stmt data
          (Generic.Transcript.append protocol₁ protocol₂ o.1 r.1))) =
        sigmaCast (fun path q => OracleVerifier.Output (U path) (outputOracles path) q)
          (Generic.Transcript.paths_eq_split_append o.1 r.1) ∘ fun t =>
            (t, (R₂ (Generic.Transcript.path o.1)).verifier.outputOn m
              (R₁.verifier.outputOn stmt data o.1) r.1) := by
      funext u
      rw [Function.comp_apply, sigmaCast_prod (fun path q => U path q) (fun path q =>
        (outputOracles path q).Data)]
      refine congrArg _ (eq_of_heq (hout.trans ?_))
      exact (sigmaCast_heq (fun path q => (outputOracles path q).Data)
        (Generic.Transcript.paths_eq_split_append o.1 r.1) _).symm
    rw [hf]

end oracleReduction

end Interactive
