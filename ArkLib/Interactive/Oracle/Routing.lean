/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition

/-!
# Running an appended oracle verifier

Sequential composition of two IOPs runs the first protocol, then the second, and the composed
verifier checks the first part before the second. The composition theorems
(`ArkLib.Interactive.Security.Composition.Soundness`) need that run written as its two halves.
This file proves the split. `run_append` writes the run of `V₁.append V₂` against any prover of
the appended protocol as four parts, in this order:

1. the prefix interaction;
2. the suffix interaction;
3. the prefix decision, on the data that `prefixRoute` computes, which is the inputs and the
   oracle messages of the prefix transcript alone;
4. only if the prefix accepts, the suffix decision, on the data that `suffixRoute` computes.

The output data is the composed output map applied to the inputs and all oracle messages of the
same run. The statement is an equality of oracle computations whose ambient and challenge
queries are not answered. It therefore keeps the order of those queries exactly.

## Main definitions

* `SplitOracleMessages protocol₁ protocol₂`: a path of each part of an appended protocol, with data
  for the oracle messages on each.

## Main statements

* `splitOracleMessages_append`, `splitOracleMessages_oracleMessages`: splitting the oracle
  messages of an appended path or transcript gives those of its two parts.
* `OracleVerifier.prefixRoute_oracleMessages`: in an appended run, the prefix decision receives
  the input data and the oracle messages of the prefix transcript.
* `OracleVerifier.run_append`: the run of an appended oracle verifier is the prefix interaction,
  the suffix interaction, the prefix decision and, after acceptance, the suffix decision.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

/-- A path of each part of the appended protocol `protocol₁.append protocol₂`, with data for the
oracle messages on each of the two paths. -/
abbrev SplitOracleMessages (protocol₁ : OracleProtocol) (protocol₂ : Path protocol₁ →
    OracleProtocol) :=
  (z : (path' : Path protocol₁) × Path (protocol₂ path')) ×
    ((oracleMessageBundle protocol₁ z.1).sum (oracleMessageBundle (protocol₂ z.1) z.2)).Data

/-- On the append of two paths `path₁` and `path₂`, `splitOracleMessages` splits the path into
`path₁` and `path₂`, and it splits the oracle messages as `oracleMessageBundle_split` does. -/
theorem splitOracleMessages_append : (protocol₁ : OracleProtocol) →
    (protocol₂ : Path protocol₁ → OracleProtocol) → (path₁ : Path protocol₁) → (path₂ : Path
      (protocol₂ path₁)) →
    (x : (oracleMessageBundle (protocol₁.append protocol₂) (Path.append protocol₁ protocol₂ path₁
      path₂)).Data) →
    (⟨Path.split protocol₁ protocol₂ (Path.append protocol₁ protocol₂ path₁ path₂),
      (splitOracleMessages protocol₁ protocol₂ (Path.append protocol₁ protocol₂ path₁ path₂)).f
        x⟩ : SplitOracleMessages protocol₁ protocol₂) =
      ⟨⟨path₁, path₂⟩, (oracleMessageBundle_split protocol₁ protocol₂ path₁ path₂).f x⟩
  | .pure _, _, ⟨⟩, _, _ => rfl
  | .liftBind (.message X) next, protocol₂, ⟨b, path₁⟩, path₂, x =>
    congrArg (fun z : SplitOracleMessages (next b) (fun path' => protocol₂ ⟨b, path'⟩) =>
      (⟨⟨⟨b, z.1.1⟩, z.1.2⟩, z.2⟩ : SplitOracleMessages (.liftBind (.message X) next) protocol₂))
      (splitOracleMessages_append (next b) (fun path' => protocol₂ ⟨b, path'⟩) path₁ path₂ x)
  | .liftBind (.challenge X) next, protocol₂, ⟨b, path₁⟩, path₂, x =>
    congrArg (fun z : SplitOracleMessages (next b) (fun path' => protocol₂ ⟨b, path'⟩) =>
      (⟨⟨⟨b, z.1.1⟩, z.1.2⟩, z.2⟩ : SplitOracleMessages (.liftBind (.challenge X) next) protocol₂))
      (splitOracleMessages_append (next b) (fun path' => protocol₂ ⟨b, path'⟩) path₁ path₂ x)
  | .liftBind (.oracle X I) next, protocol₂, ⟨b, path₁⟩, path₂, x =>
    congrArg (fun z : SplitOracleMessages (next b) (fun path' => protocol₂ ⟨b, path'⟩) =>
      (⟨⟨⟨b, z.1.1⟩, z.1.2⟩, ((x.1, z.2.1), z.2.2)⟩ :
        SplitOracleMessages (.liftBind (.oracle X I) next) protocol₂))
      (splitOracleMessages_append (next b) (fun path' => protocol₂ ⟨b, path'⟩) path₁ path₂ x.2)

/-- Splitting the path and the oracle messages of an appended transcript gives the paths and the
oracle messages of its two parts. -/
theorem splitOracleMessages_oracleMessages (protocol₁ : OracleProtocol)
    (protocol₂ : Path protocol₁ → OracleProtocol)
    (tr₁ : Generic.Transcript oracleRoles protocol₁)
    (tr₂ : Generic.Transcript oracleRoles (protocol₂ tr₁.path)) :
    (⟨Path.split protocol₁ protocol₂
        (Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)),
      (splitOracleMessages protocol₁ protocol₂
        (Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).f
        (oracleMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))⟩ :
          SplitOracleMessages
          protocol₁ protocol₂) =
      ⟨⟨tr₁.path, tr₂.path⟩, (oracleMessages protocol₁ tr₁, oracleMessages _ tr₂)⟩ := by
  have h := congrArg (fun d : PathWithOracleMessages (protocol₁.append protocol₂) =>
      (⟨Path.split protocol₁ protocol₂ d.1, (splitOracleMessages protocol₁ protocol₂ d.1).f d.2⟩ :
        SplitOracleMessages protocol₁ protocol₂))
    (oracleMessages_append protocol₁ protocol₂ tr₁ tr₂)
  refine h.trans ((splitOracleMessages_append protocol₁ protocol₂ _ _ _).trans ?_)
  rw [oracleMessageBundle_split_append]

namespace OracleVerifier
variable {ι : Type} {ambient : OracleSpec ι}
  {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol₁ → Type} {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type}
  {middle : Path protocol₁ → OracleBundle}
  {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}

/-- In an appended run, the oracle data that `prefixRoute` computes for the prefix decision is the
input data and the oracle messages of the prefix transcript `tr₁`, at the path of `tr₁`. -/
theorem prefixRoute_oracleMessages (data : inputOracles.Data) (tr₁ : Generic.Transcript oracleRoles
    protocol₁)
    (tr₂ : Generic.Transcript oracleRoles (protocol₂ tr₁.path)) :
    (⟨(Path.split protocol₁ protocol₂
        (Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1,
      (prefixRoute (inputOracles := inputOracles)
        (Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).f
        (data, oracleMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))⟩ :
      (path : Path protocol₁) × (pathBundle inputOracles protocol₁ path).Data) =
      ⟨tr₁.path, (data, oracleMessages protocol₁ tr₁)⟩ := by
  have h := congrArg (fun z : SplitOracleMessages protocol₁ protocol₂ =>
      (⟨z.1.1, (data, z.2.1)⟩ :
        (path : Path protocol₁) × (pathBundle inputOracles protocol₁ path).Data))
    (splitOracleMessages_oracleMessages protocol₁ protocol₂ tr₁ tr₂)
  refine Eq.trans ?_ h
  refine Sigma.ext rfl (heq_of_eq ?_)
  rfl

/-- The run of the appended oracle verifier `V₁.append V₂ compatible` against any prover of the
appended protocol. It is the prefix interaction and the suffix interaction, followed by the prefix
decision on the data that `prefixRoute` computes. Only if the prefix accepts, the suffix decision
follows, on the data that `suffixRoute` computes. The output data is the composed output map on
the inputs and all oracle messages of the same run. Ambient and challenge queries keep their
order. Intermediate and final statements and oracle bundles may depend on the paths. -/
theorem run_append (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn) (data : inputOracles.Data)
    {ProverOut : Generic.Transcript oracleRoles (protocol₁.append protocol₂) → Type}
    (prover : Generic.Prover oracleRoles ambient (protocol₁.append protocol₂) ProverOut) :
    let full := ambient + challengeSpec oracleRoles (protocol₁.append protocol₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      fun c => liftM (full.query (.inr c))
    (V₁.append V₂ compatible).run stmt data prover = (do
      let ⟨tr₁, next, _⟩ ← TwoParty.Lens.run protocol₁ (Focal.splitPrefix (prover.simulate toFull))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let ⟨tr₂, out, _⟩ ← Interaction.TwoParty.Lens.run _ next
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path
          tr₁)))
      let tr := Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂
      let path := tr.path
      let v := toView _ tr
      let pathData := (data, oracleMessages _ tr)
      let mid ← simulateQ (QueryImpl.addLift toFull
          ((pathBundle inputOracles protocol₁ (Path.split protocol₁ protocol₂ path).1).answer
            ((prefixRoute (inputOracles := inputOracles) path).f pathData)))
        (V₁.decide stmt (Path.split protocol₁ protocol₂ path).1 (View.split protocol₁ protocol₂
          path v).1).run
      match mid with
      | none => pure ⟨tr, out, none⟩
      | some mid => do
        let verdict ← simulateQ (QueryImpl.addLift toFull
            ((pathBundle (middle (Path.split protocol₁ protocol₂ path).1)
              _ (Path.split protocol₁ protocol₂ path).2).answer
              ((suffixRoute V₁ stmt path v).f pathData)))
          ((V₂ (Path.split protocol₁ protocol₂ path).1).decide mid (Path.split protocol₁ protocol₂
            path).2
            (View.split protocol₁ protocol₂ path v).2).run
        pure ⟨tr, out,
          verdict.map fun u => (u, (compatible.outputMap stmt path v).f pathData)⟩) := by
  intro full toFull draw
  simp only [OracleVerifier.run_eq]
  rw [sampler_append_eq, run_splitSampler]
  simp only [bind_assoc]
  refine bind_congr fun x => ?_
  obtain ⟨tr₁, next, _⟩ := x
  refine bind_congr fun y => ?_
  obtain ⟨tr₂, out, _⟩ := y
  refine (pure_bind _ _).trans ?_
  simp only [append, OptionT.run_mk, simulateQ_bind, bind_assoc]
  erw [OracleMap.simulate_withAmbient_addLift toFull
    (prefixRoute (inputOracles := inputOracles)
      (Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)))
    (data, oracleMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))]
  refine bind_congr fun mid => ?_
  cases mid with
  | none => simp
  | some mid =>
    erw [OracleMap.simulate_withAmbient_addLift toFull
      (suffixRoute V₁ stmt
        (Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)))
      (data, oracleMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))]

end OracleVerifier
end Interactive
