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

/-!
# Sequential composition of reductions

This file defines the sequential composition of a prefix reduction `R₁` with a family of suffix
reductions `R₂ path`, one for each prefix path `path`, and states how the composed reduction runs.

The prefix prover ends by outputting an intermediate statement `stmtMid` and a witness `witMid`.
The suffix prover `(R₂ path).prover stmtMid witMid` then continues the interaction. The composed
verifier is the appended verifier: it decides as `R₁.verifier` on the prefix transcript and, if
that accepts with some intermediate statement, as `(R₂ path).verifier` from that statement on the
suffix transcript.

A run of the composed reduction performs both interactions before any decision. The prefix
decision of a plain reduction is therefore made after the suffix interaction, and sees the
ambient oracle state that the suffix interaction left. `Reduction.append_runOutcome` makes this
order explicit, and the plain completeness theorems need a hypothesis that undoes it. An oracle
decision queries only the input oracles and the oracle messages, so for oracle reductions the
order does not matter.

## Main definitions

* `Reduction.append R₁ R₂`: run `R₁`, then `R₂ path` from the statement and witness that `R₁`'s
  prover outputs.
* `OracleReduction.append R₁ R₂ compatible`: the same for oracle reductions. Here the prefix
  prover outputs a claim, a statement with its oracle data, and a witness for that claim.
* `Proof.append`, `OracleProof.append`: the special cases with a proof as suffix.
* `OracleVerifier.verifyOnAccept`, `OracleVerifier.runOnAccept`: the suffix decision and run on
  an optional claim, which is `none` when the prefix rejects.

## Main statements

* `Reduction.append_runOutcome`: the composed run is the prefix interaction, the suffix
  interaction, the prefix decision, and the suffix decision after acceptance.
* `OracleReduction.append_runOutcome`: the same for oracle reductions.
* `OracleReduction.append_runOutcome_eq_onAccept`: the oracle run with the suffix decision taken
  on the accepted claim, which outputs the suffix output data.

## Implementation notes

The intermediate and final statement and witness types are plain types, the same at every prefix
path. The composed prover's output is the suffix prover's output, with no transport.

An oracle verifier's output oracles are given by an output map, which sees the input statement
and the view transcript, but not the intermediate statement that the prefix accepted. The suffix's
output map, in contrast, is indexed by that intermediate statement. The certificate `compatible`
(`OracleVerifier.OutputCompatibility`) supplies one composite output map that agrees with the
suffix's map on every intermediate statement the prefix can accept. An output map is fixed by the
input statement and the view, so it cannot read the intermediate statement that the prefix
decision computes.

Completeness of both compositions is in `ArkLib/Interactive/Security/Composition/Completeness.lean`.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ## Simulating an appended prover -/

section simulate

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Simulating an appended prover simulates the prefix prover, the construction of the suffix
prover, and the suffix prover. -/
theorem Generic.ProverStrategy.simulate_append (impl : QueryImpl ambient m) :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    {Mid : Generic.Transcript roles protocol₁ → Type} →
      {ProverOut : Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    (p : Generic.ProverStrategy roles ambient protocol₁ Mid) →
    (f : (tr : Generic.Transcript roles protocol₁) → Mid tr → OracleComp ambient
      (Generic.ProverStrategy roles ambient (protocol₂ tr.path)
        (fun tail => ProverOut (Generic.Transcript.append protocol₁ protocol₂ tr tail)))) →
    Generic.ProverStrategy.simulate impl (Generic.ProverStrategy.append p f) =
      Generic.ProverStrategy.append (Generic.ProverStrategy.simulate impl p)
        (fun tr mid => Generic.ProverStrategy.simulate impl <$> simulateQ impl (f tr mid))
  | .pure ⟨⟩, protocol₂, _, _, p, f =>
    (Generic.ProverStrategy.simulate_joinSlot (protocol := protocol₂ ⟨⟩) impl (p >>= f ⟨⟩)).trans
      (by rw [simulateQ_bind, _root_.map_bind]; rfl)
  | .liftBind a next, protocol₂, Mid, ProverOut, p, f => by
    simp only [Generic.ProverStrategy.append, Focal.compFlat, PureEnd.graft,
      Generic.ProverStrategy.simulate_node, simulateQ_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) v).symm
    exact congrArg (fun g => Choice.map .focal (owner roles a) g v)
      (funext fun x => funext fun r => Generic.ProverStrategy.simulate_append impl
        (next (roles.toFunB a x)) (fun q => protocol₂ ⟨roles.toFunB a x, q⟩)
        (Mid := fun tr => Mid ⟨x, tr⟩) (ProverOut := fun tr => ProverOut ⟨x, tr⟩) r
        (fun tr => f ⟨x, tr⟩))

end simulate

/-! ## Appending reductions -/

section reduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol₁ : ProtocolSpec}
  {protocol₂ : Path protocol₁ → ProtocolSpec}
  {StmtIn WitIn StmtMid WitMid StmtOut WitOut : Type}

/-- Sequential composition of reductions. The prefix reduction `R₁` ends with its prover
outputting an intermediate statement and a witness. At the prefix path `path`, the suffix
reduction `R₂ path` continues from that statement and witness.

The verifier is `Verifier.append`. The prover is `Generic.ProverStrategy.append` of the prefix
prover and the suffix prover `(R₂ path).prover stmtMid witMid`. -/
def Reduction.append
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut) :
    Reduction ambient (protocol₁.append protocol₂) StmtIn WitIn StmtOut WitOut where
  prover stmt wit := Generic.ProverStrategy.append (R₁.prover stmt wit) fun tr mid =>
    pure ((R₂ (Generic.Transcript.path tr)).prover mid.1 mid.2)
  verifier := R₁.verifier.append fun path => (R₂ path).verifier

/-- Sequential composition of proofs: the prefix reduction outputs an intermediate statement and
witness, and the suffix is a proof. -/
abbrev Proof.append
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) → Proof ambient (protocol₂ path) StmtMid WitMid) :
    Proof ambient (protocol₁.append protocol₂) StmtIn WitIn :=
  Reduction.append R₁ R₂

/-- On an appended transcript, the composed decision is the prefix decision followed by the
suffix decision. -/
theorem Verifier.append_verify_run_append
    (V₁ : Verifier ambient protocol₁ StmtIn StmtMid) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtMid StmtOut)
    (stmt : StmtIn) (tr₁ : Transcript protocol₁) (tr₂ : Transcript
      (protocol₂ tr₁.path)) :
    ((V₁.append V₂).verify stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)).run =
      (V₁.verify stmt tr₁ >>= fun mid =>
        (V₂ tr₁.path).verify mid tr₂).run :=
  congrArg OptionT.run (Verifier.append_verify_transcript V₁ V₂ stmt tr₁ tr₂)

/-- A run of an appended reduction is the prefix interaction, the suffix interaction against the
suffix prover on the prefix prover's output, the prefix decision, and the suffix decision after
acceptance. -/
theorem Reduction.append_runOutcome
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (stmt : StmtIn) (wit : WitIn) :
    let full := unifSpec + (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode plainRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec plainRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    (R₁.append R₂).runOutcome stmt wit = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁
        (Generic.ProverStrategy.simulate toFull (R₁.prover stmt wit))
        (sampler plainRoles protocol₁ (prefixDraw plainRoles protocol₁ protocol₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
        (sampler plainRoles _ (suffixDraw plainRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path o.1)))
      let mid ← simulateQ QueryImpl.verifierWithCoins
        (R₁.verifier.verify stmt o.1).run
      let v ← simulateQ QueryImpl.verifierWithCoins
        ((R₂ (Generic.Transcript.path o.1)).verifier.onAccept.verify mid
        r.1).run
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, v⟩) := by
  intro full toFull draw
  simp only [Reduction.runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self, Reduction.append]
  rw [plainSampler_append_eq]
  rw [Generic.ProverStrategy.simulate_append]
  rw [run_appendSampler, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with ⟨tr₁, mid, ⟨⟩⟩
  simp only [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr₂, out, ⟨⟩⟩
  dsimp only
  rw [Verifier.append_verify_run_append]
  simp only [OptionT.run_bind, Verifier.onAccept, Option.elimM, simulateQ_bind, bind_assoc]
  refine bind_congr fun mid => ?_
  cases mid <;> simp

end reduction

/-! ## Oracle decisions on an optional claim -/

section onAccept

variable {protocol : OracleProtocolSpec} {StmtIn : Type}
  {StmtOut : Type} {inputOracles : OracleBundle} {outputOracles : OracleBundle}
  {ProverOut : OracleTranscript protocol → Type}

/-- The decision of an oracle verifier on an optional input claim, a statement with its input
oracle data. On `none` it rejects. On `some c` it decides on `tr` from `c` and pairs an accepted
statement with the output data. This is the oracle form of the decision of
`Verifier.onAccept`. -/
def OracleVerifier.verifyOnAccept (V : OracleVerifier protocol StmtIn StmtOut inputOracles
    outputOracles)
    (claim : Option (StmtIn × inputOracles.Data)) (tr : OracleTranscript protocol) :
    Option (OracleVerifier.Output StmtOut outputOracles) :=
  match claim with
  | none => none
  | some c => (V.verifyOn c.1 c.2 tr).map fun t => (t, V.outputOn c.1 c.2 tr)

/-- The run equals the prover and sampler interaction followed by `verifyOn` on the resulting
transcript. An accepted verdict pairs the output statement with `outputOn`. -/
theorem OracleVerifier.run_eq_verifyOn {ι : Type} {spec : OracleSpec ι}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy spec protocol ProverOut) :
    V.run stmt data prover = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
        (prover.simulate (QueryImpl.ofLift spec
          (OracleComp (spec + challengeSpec oracleRoles protocol))))
        (sampler oracleRoles protocol (QueryImpl.ofLift (challengeSpec oracleRoles protocol)
          (OracleComp (spec + challengeSpec oracleRoles protocol))))
      pure ⟨tr, out, (V.verifyOn stmt data tr).map fun t => (t, V.outputOn stmt data tr)⟩) := by
  unfold OracleVerifier.run OracleVerifier.executeWith
  simp only [_root_.map_bind, bind_map_left, LawfulApplicative.map_pure]
  rfl

/-- Run the prover with private coins on an optional input claim. If the claim supplies a
statement and input oracle data, the verifier decides on that input and the transcript.
With no claim, the prover still interacts and the verifier rejects. -/
def OracleVerifier.runOnAccept
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (claim : Option (StmtIn × inputOracles.Data))
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    OracleComp (unifSpec + challengeSpec oracleRoles protocol)
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
    (prover.simulate (QueryImpl.ofLift unifSpec
      (OracleComp (unifSpec + challengeSpec oracleRoles protocol))))
    (sampler oracleRoles protocol (QueryImpl.ofLift (challengeSpec oracleRoles protocol)
      (OracleComp (unifSpec + challengeSpec oracleRoles protocol))))
  pure ⟨tr, out, V.verifyOnAccept claim tr⟩

/-- With a supplied claim, `runOnAccept` equals `run` on its statement and oracle data. -/
theorem OracleVerifier.runOnAccept_some (V : OracleVerifier protocol StmtIn StmtOut
    inputOracles outputOracles)
    (c : StmtIn × inputOracles.Data) (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    V.runOnAccept (some c) prover = V.run c.1 c.2 prover := by
  rw [OracleVerifier.run_eq_verifyOn, OracleVerifier.runOnAccept]
  rfl

end onAccept

/-! ## Appending oracle reductions -/

section oracleReduction

variable {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {StmtIn WitIn StmtMid : Type} {middle : OracleBundle} {WitMid : Type}
  {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}

/-- Sequential composition of oracle reductions. The prefix reduction `R₁` ends with its prover
outputting an intermediate claim `c`, a statement with its oracle data, and a witness `w`. At the
prefix path `path`, the suffix reduction `R₂ path` continues from that claim and witness.

The verifier is `OracleVerifier.append` with the output-map certificate `compatible`. The prover is
`Generic.ProverStrategy.append` of the prefix prover and the suffix prover
`(R₂ path).prover c.1 c.2 w`. -/
def OracleReduction.append
    (R₁ : OracleReduction protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier) :
    OracleReduction (protocol₁.append protocol₂) StmtIn inputOracles WitIn StmtOut
      outputOracles WitOut where
  prover stmt data w := Generic.ProverStrategy.append (R₁.prover stmt data w) fun tr mid =>
    pure ((R₂ (Generic.Transcript.path tr)).prover mid.1.1 mid.1.2 mid.2)
  verifier := R₁.verifier.append (fun path => (R₂ path).verifier) compatible

/-- Sequential composition of oracle proofs: the prefix oracle reduction outputs an intermediate
claim and witness, and the suffix is an oracle proof. -/
abbrev OracleProof.append
    (R₁ : OracleReduction protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) → OracleProof (protocol₂ path) StmtMid middle WitMid)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier) :
    OracleProof (protocol₁.append protocol₂) StmtIn inputOracles WitIn :=
  OracleReduction.append R₁ R₂ compatible

/-- The prefix decision on `tr₁` followed, after acceptance, by the suffix decision on `tr₂`
from the prefix output data. -/
def OracleVerifier.appendVerifyOn
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid
      StmtOut middle outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    Option StmtOut :=
  (V₁.verifyOn stmt data tr₁).bind fun mid =>
    (V₂ tr₁.path).verifyOn mid (V₁.outputOn stmt data tr₁) tr₂

/-- On an appended transcript, the composed oracle decision is the prefix decision followed,
after acceptance, by the suffix decision from the prefix output data. -/
theorem OracleVerifier.append_verifyOn_append
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
      middle outputOracles)
    (compatible : OracleVerifier.OutputCompatibility V₁ V₂) (stmt : StmtIn)
      (data : inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    (V₁.append V₂ compatible).verifyOn stmt data
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) =
      OracleVerifier.appendVerifyOn V₁ V₂ stmt data tr₁ tr₂ :=
  OracleVerifier.append_verifyOn V₁ V₂ compatible stmt data tr₁ tr₂

/-- A run of an appended oracle reduction is the prefix interaction, the suffix interaction
against the handed-over suffix prover, then the prefix decision and the suffix decision after
acceptance. The output data is the composed verifier's output data on the whole transcript. -/
theorem OracleReduction.append_runOutcome
    (R₁ : OracleReduction protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn) :
    let full := unifSpec + challengeSpec oracleRoles (protocol₁.append protocol₂)
    let toFull : QueryImpl unifSpec (OracleComp full) := QueryImpl.ofLift unifSpec (OracleComp full)
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.ofLift (challengeSpec oracleRoles (protocol₁.append protocol₂)) (OracleComp full)
    (R₁.append R₂ compatible).runOutcome stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁
        (Generic.ProverStrategy.simulate toFull (R₁.prover stmt data w))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path o.1)))
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1,
        (OracleVerifier.appendVerifyOn R₁.verifier (fun path => (R₂ path).verifier) stmt data
          o.1 r.1).map fun u => (u,
          (R₁.verifier.append (fun path => (R₂ path).verifier) compatible).outputOn stmt data
            (Generic.Transcript.append protocol₁ protocol₂ o.1 r.1))⟩) := by
  intro full toFull draw
  simp only [OracleReduction.runOutcome, OracleVerifier.run_eq_verifyOn,
    OracleReduction.append]
  rw [sampler_append_eq]
  rw [Generic.ProverStrategy.simulate_append]
  rw [run_appendSampler, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with ⟨tr₁, mid, ⟨⟩⟩
  simp only [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr₂, out, ⟨⟩⟩
  dsimp only
  rw [OracleVerifier.append_verifyOn_append R₁.verifier (fun path => (R₂ path).verifier)
    compatible stmt data tr₁ tr₂]

/-- A run of an appended oracle reduction with the two decisions separated: the prefix
interaction, the suffix interaction, the prefix decision, and the suffix decision on the
accepted claim (`OracleVerifier.verifyOnAccept`). The claim pairs the accepted intermediate
statement with the prefix output data. The output data of an accepted run is the suffix output
data. This form does not mention the certificate `compatible`:
the certificate fixes the composed output data only off the accepted runs. -/
theorem OracleReduction.append_runOutcome_eq_onAccept
    (R₁ : OracleReduction protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn) :
    let full := unifSpec + challengeSpec oracleRoles (protocol₁.append protocol₂)
    let toFull : QueryImpl unifSpec (OracleComp full) := QueryImpl.ofLift unifSpec (OracleComp full)
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.ofLift (challengeSpec oracleRoles (protocol₁.append protocol₂)) (OracleComp full)
    (R₁.append R₂ compatible).runOutcome stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁
        (Generic.ProverStrategy.simulate toFull (R₁.prover stmt data w))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path o.1)))
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1,
        (R₂ (Generic.Transcript.path o.1)).verifier.verifyOnAccept
          ((R₁.verifier.verifyOn stmt data o.1).map fun t =>
            (t, R₁.verifier.outputOn stmt data o.1)) r.1⟩) := by
  intro full toFull draw
  rw [OracleReduction.append_runOutcome]
  refine bind_congr fun o => bind_congr fun r => ?_
  simp only [OracleVerifier.appendVerifyOn]
  cases hmid : R₁.verifier.verifyOn stmt data o.1 with
  | none => rfl
  | some m =>
    have hout := OracleVerifier.append_outputOn R₁.verifier (fun path => (R₂ path).verifier)
      compatible stmt data o.1 r.1 m hmid
    simp only [Option.bind_some, Option.map_some, OracleVerifier.verifyOnAccept, hout]

end oracleReduction

end Interactive
