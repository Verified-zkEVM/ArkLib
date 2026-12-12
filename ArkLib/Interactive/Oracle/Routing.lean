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
same run. The statement is an equality of oracle computations whose prover and challenge queries
are not answered. It therefore keeps the order of those queries exactly.

## Main definitions

* `SplitViewMessages protocol₁ protocol₂`: a prefix path of an appended protocol, the prefix view
  with data for its oracle messages, and a suffix view at that path with data for its oracle
  messages.
* `splitViewMessages`: split a view of an appended protocol and the data for its oracle messages
  into a `SplitViewMessages`.

## Main statements

* `splitViewMessages_append`: splitting the view and the oracle messages of an appended transcript
  gives the views and the oracle messages of its two parts.
* `OracleVerifier.prefixRoute_viewMessages`: in an appended run, the prefix decision receives
  the input data and the oracle messages of the prefix transcript.
* `OracleVerifier.suffixRoute_viewMessages`: in an appended run, the suffix decision receives
  `V₁.outputMap` on the prefix and the oracle messages of the suffix transcript.
* `OracleVerifier.run_append`: the run of an appended oracle verifier is the prefix interaction,
  the suffix interaction, and the decision that `OracleVerifier.append_verifyWith` describes: the
  prefix decision and, after acceptance, the suffix decision.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A prefix path of the appended protocol `protocol₁.append protocol₂`, a view of `protocol₁` with
data for its oracle messages, and a view of the suffix at the prefix path with data for its oracle
messages. -/
abbrev SplitViewMessages (protocol₁ : OracleProtocolSpec)
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) :=
  (path₁ : Path protocol₁) ×
    ((view₁ : ViewTranscript protocol₁) × (oracleMessageBundle protocol₁ view₁.path).Data) ×
    ((view₂ : ViewTranscript (protocol₂ path₁)) ×
      (oracleMessageBundle (protocol₂ path₁) view₂.path).Data)

/-- Split a view of `protocol₁.append protocol₂` with `Generic.Transcript.split`, and the data for
its oracle messages with `splitOracleMessages`. The prefix path is the path of the prefix view. -/
def splitViewMessages (protocol₁ : OracleProtocolSpec)
    (protocol₂ : Path protocol₁ → OracleProtocolSpec)
    (v : ViewTranscript (protocol₁.append protocol₂))
    (x : (oracleMessageBundle (protocol₁.append protocol₂) v.path).Data) :
    SplitViewMessages protocol₁ protocol₂ :=
  ⟨(Generic.Transcript.split protocol₁ protocol₂ v).1.path,
    ⟨(Generic.Transcript.split protocol₁ protocol₂ v).1,
      ((splitOracleMessages protocol₁ protocol₂ v).f x).1⟩,
    ⟨(Generic.Transcript.split protocol₁ protocol₂ v).2,
      ((splitOracleMessages protocol₁ protocol₂ v).f x).2⟩⟩

/-- Splitting the view and the oracle messages of an appended transcript gives the path of the
prefix transcript, and the views and the oracle messages of the two parts. -/
theorem splitViewMessages_append : (protocol₁ : OracleProtocolSpec) →
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) → (tr₁ : OracleTranscript protocol₁) →
    (tr₂ : OracleTranscript (protocol₂ tr₁.path)) →
    splitViewMessages protocol₁ protocol₂
        (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (viewMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)) =
      ⟨tr₁.path, ⟨toView protocol₁ tr₁, viewMessages protocol₁ tr₁⟩,
        ⟨toView _ tr₂, viewMessages _ tr₂⟩⟩
  | .pure _, _, ⟨⟩, _ => rfl
  | .liftBind (.message X) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (fun z : SplitViewMessages (next x) (fun path => protocol₂ ⟨x, path⟩) =>
      (⟨⟨x, z.1⟩, ⟨⟨x, z.2.1.1⟩, z.2.1.2⟩, z.2.2⟩ :
        SplitViewMessages (.liftBind (.message X) next) protocol₂))
      (splitViewMessages_append (next x) (fun path => protocol₂ ⟨x, path⟩) tr₁ tr₂)
  | .liftBind (.challenge X) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (fun z : SplitViewMessages (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) =>
      (⟨⟨⟨⟩, z.1⟩, ⟨⟨x, z.2.1.1⟩, z.2.1.2⟩, z.2.2⟩ :
        SplitViewMessages (.liftBind (.challenge X) next) protocol₂))
      (splitViewMessages_append (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) tr₁ tr₂)
  | .liftBind (.oracle X I) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (fun z : SplitViewMessages (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) =>
      (⟨⟨⟨⟩, z.1⟩, ⟨⟨⟨⟩, z.2.1.1⟩, (x, z.2.1.2)⟩, z.2.2⟩ :
        SplitViewMessages (.liftBind (.oracle X I) next) protocol₂))
      (splitViewMessages_append (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) tr₁ tr₂)

namespace OracleVerifier
variable {ι : Type} {spec : OracleSpec ι}
  {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec} {StmtIn : Type}
  {StmtOut : Type} {U : Type}
  {middle : OracleBundle}
  {outputOracles : OracleBundle}

/-- In an appended run, the prefix view is the view of the prefix transcript `tr₁`, and the oracle
data that `prefixRoute` computes for the prefix decision is the input data and the oracle messages
of `tr₁`. -/
theorem prefixRoute_viewMessages (data : inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    (⟨(Generic.Transcript.split protocol₁ protocol₂
        (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1,
      (prefixRoute (inputOracles := inputOracles)
        (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).f
        (data, viewMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))⟩ :
      (view₁ : ViewTranscript protocol₁) × (pathBundle inputOracles protocol₁ view₁.path).Data) =
      ⟨toView protocol₁ tr₁, (data, viewMessages protocol₁ tr₁)⟩ :=
  congrArg (fun z : SplitViewMessages protocol₁ protocol₂ =>
      (⟨z.2.1.1, (data, z.2.1.2)⟩ :
        (view₁ : ViewTranscript protocol₁) × (pathBundle inputOracles protocol₁ view₁.path).Data))
    (splitViewMessages_append protocol₁ protocol₂ tr₁ tr₂)

/-- In an appended run, the suffix path, view, and routed oracle data equal `tr₁.path`, the view
of `tr₂`, and `(V₁.outputMap stmt (toView protocol₁ tr₁)).f (data, viewMessages protocol₁ tr₁)`
paired with the oracle messages of `tr₂`. -/
theorem suffixRoute_viewMessages
    (V₁ : OracleVerifier protocol₁ StmtIn StmtOut inputOracles middle)
    (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    (⟨(Generic.Transcript.split protocol₁ protocol₂
        (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1.path,
      ⟨(Generic.Transcript.split protocol₁ protocol₂
          (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).2,
        (suffixRoute V₁ stmt
          (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).f
          (data, viewMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))⟩⟩ :
      (path₁ : Path protocol₁) ×
        (view₂ : ViewTranscript (protocol₂ path₁)) ×
        (pathBundle middle (protocol₂ path₁) view₂.path).Data) =
      ⟨tr₁.path,
        ⟨toView (protocol₂ tr₁.path) tr₂,
          ((V₁.outputMap stmt (toView protocol₁ tr₁)).f (data, viewMessages protocol₁ tr₁),
            viewMessages (protocol₂ tr₁.path) tr₂)⟩⟩ := by
  have hpref := prefixRoute_viewMessages (inputOracles := inputOracles) (protocol₂ := protocol₂)
    data tr₁ tr₂
  have hprefOut :
      ((V₁.outputMap stmt
        (Generic.Transcript.split protocol₁ protocol₂
          (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1).f
        ((prefixRoute (inputOracles := inputOracles)
          (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).f
          (data, viewMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)))) =
      (V₁.outputMap stmt (toView protocol₁ tr₁)).f (data, viewMessages protocol₁ tr₁) :=
    congrArg (fun z : (view₁ : ViewTranscript protocol₁) ×
        (pathBundle inputOracles protocol₁ view₁.path).Data =>
      (V₁.outputMap stmt z.1).f z.2) hpref
  have hsvm := splitViewMessages_append protocol₁ protocol₂ tr₁ tr₂
  unfold splitViewMessages at hsvm
  change (⟨(Generic.Transcript.split protocol₁ protocol₂
      (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1.path,
    ⟨(Generic.Transcript.split protocol₁ protocol₂
        (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).2,
      ((V₁.outputMap stmt
        (Generic.Transcript.split protocol₁ protocol₂
          (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1).f
        ((prefixRoute (inputOracles := inputOracles)
          (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).f
          (data, viewMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))),
        ((splitOracleMessages protocol₁ protocol₂
          (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).f
          (viewMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).2)⟩⟩ :
    (path₁ : Path protocol₁) ×
      (view₂ : ViewTranscript (protocol₂ path₁)) ×
      (pathBundle middle (protocol₂ path₁) view₂.path).Data) = _
  rw [hprefOut]
  exact congrArg (fun z : SplitViewMessages protocol₁ protocol₂ =>
    (⟨z.1, ⟨z.2.2.1, ((V₁.outputMap stmt (toView protocol₁ tr₁)).f
      (data, viewMessages protocol₁ tr₁), z.2.2.2)⟩⟩ :
      (path₁ : Path protocol₁) ×
        (view₂ : ViewTranscript (protocol₂ path₁)) ×
        (pathBundle middle (protocol₂ path₁) view₂.path).Data)) hsvm

/-- The run of the appended oracle verifier `V₁.append V₂ compatible` against any prover of the
appended protocol, whose steps query the oracles `spec`. It is the prefix interaction and the suffix
interaction, followed by the prefix decision on the data that `prefixRoute` computes. Only if the
prefix accepts, the suffix decision follows, on the data that `suffixRoute` computes. The output
data is the composed output map on the inputs and all oracle messages of the same run. Prover and
challenge queries keep their order. -/
theorem run_append (V₁ : OracleVerifier protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtOut U
      middle outputOracles)
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn) (data : inputOracles.Data)
    {ProverOut : OracleTranscript (protocol₁.append protocol₂) → Type}
    (prover : OracleProverStrategy spec (protocol₁.append protocol₂) ProverOut) :
    let full := spec + challengeSpec oracleRoles (protocol₁.append protocol₂)
    let toFull : QueryImpl spec (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      fun c => liftM (full.query (.inr c))
    (V₁.append V₂ compatible).run stmt data prover = (do
      let ⟨tr₁, next, _⟩ ← TwoParty.Lens.run protocol₁ (Focal.splitPrefix (prover.simulate toFull))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let ⟨tr₂, out, _⟩ ← Interaction.TwoParty.Lens.run _ next
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path tr₁)))
      let tr := Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂
      let v := toView _ tr
      let views := Generic.Transcript.split protocol₁ protocol₂ v
      let pathData := (data, viewMessages _ tr)
      let verdict := (V₁.verifyWith stmt views.1
          ((prefixRoute (inputOracles := inputOracles) v).f pathData)).bind fun mid =>
        (V₂ views.1.path).verifyWith mid views.2 ((suffixRoute V₁ stmt v).f pathData)
      pure ⟨tr, out, verdict.map fun u => (u, (compatible.outputMap stmt v).f pathData)⟩) := by
  intro full toFull draw
  simp only [OracleVerifier.run_eq]
  rw [sampler_append_eq, run_splitSampler]
  simp only [bind_assoc]
  refine bind_congr fun x => ?_
  obtain ⟨tr₁, next, _⟩ := x
  refine bind_congr fun y => ?_
  obtain ⟨tr₂, out, _⟩ := y
  refine (pure_bind _ _).trans ?_
  rw [append_verifyWith]
  rfl

end OracleVerifier
end Interactive
