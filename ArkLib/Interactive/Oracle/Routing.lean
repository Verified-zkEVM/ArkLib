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

* `SplitOracleMessages s₁ s₂`: a path of each part of an appended protocol, with data for the
  oracle messages on each.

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

/-- A path of each part of the appended protocol `s₁.append s₂`, with data for the oracle messages
on each of the two paths. -/
abbrev SplitOracleMessages (s₁ : OracleProtocol) (s₂ : Path s₁ → OracleProtocol) :=
  (z : (p : Path s₁) × Path (s₂ p)) ×
    ((oracleMessageBundle s₁ z.1).sum (oracleMessageBundle (s₂ z.1) z.2)).Data

/-- On the append of two paths `p₁` and `p₂`, `splitOracleMessages` splits the path into `p₁` and
`p₂`, and it splits the oracle messages as `oracleMessageBundle_split` does. -/
theorem splitOracleMessages_append : (s₁ : OracleProtocol) →
    (s₂ : Path s₁ → OracleProtocol) → (p₁ : Path s₁) → (p₂ : Path (s₂ p₁)) →
    (x : (oracleMessageBundle (s₁.append s₂) (Path.append s₁ s₂ p₁ p₂)).Data) →
    (⟨Path.split s₁ s₂ (Path.append s₁ s₂ p₁ p₂),
      (splitOracleMessages s₁ s₂ (Path.append s₁ s₂ p₁ p₂)).f x⟩ : SplitOracleMessages s₁ s₂) =
      ⟨⟨p₁, p₂⟩, (oracleMessageBundle_split s₁ s₂ p₁ p₂).f x⟩
  | .pure _, _, ⟨⟩, _, _ => rfl
  | .liftBind (.message X) next, s₂, ⟨b, p₁⟩, p₂, x =>
    congrArg (fun z : SplitOracleMessages (next b) (fun p => s₂ ⟨b, p⟩) =>
      (⟨⟨⟨b, z.1.1⟩, z.1.2⟩, z.2⟩ : SplitOracleMessages (.liftBind (.message X) next) s₂))
      (splitOracleMessages_append (next b) (fun p => s₂ ⟨b, p⟩) p₁ p₂ x)
  | .liftBind (.challenge X) next, s₂, ⟨b, p₁⟩, p₂, x =>
    congrArg (fun z : SplitOracleMessages (next b) (fun p => s₂ ⟨b, p⟩) =>
      (⟨⟨⟨b, z.1.1⟩, z.1.2⟩, z.2⟩ : SplitOracleMessages (.liftBind (.challenge X) next) s₂))
      (splitOracleMessages_append (next b) (fun p => s₂ ⟨b, p⟩) p₁ p₂ x)
  | .liftBind (.oracle X I) next, s₂, ⟨b, p₁⟩, p₂, x =>
    congrArg (fun z : SplitOracleMessages (next b) (fun p => s₂ ⟨b, p⟩) =>
      (⟨⟨⟨b, z.1.1⟩, z.1.2⟩, ((x.1, z.2.1), z.2.2)⟩ :
        SplitOracleMessages (.liftBind (.oracle X I) next) s₂))
      (splitOracleMessages_append (next b) (fun p => s₂ ⟨b, p⟩) p₁ p₂ x.2)

/-- Splitting the path and the oracle messages of an appended transcript gives the paths and the
oracle messages of its two parts. -/
theorem splitOracleMessages_oracleMessages (s₁ : OracleProtocol)
    (s₂ : Path s₁ → OracleProtocol)
    (tr₁ : Transcript oracleRoles s₁)
    (tr₂ : Transcript oracleRoles (s₂ tr₁.path)) :
    (⟨Path.split s₁ s₂
        (Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂)),
      (splitOracleMessages s₁ s₂
        (Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂))).f
        (oracleMessages _ (Transcript.append s₁ s₂ tr₁ tr₂))⟩ : SplitOracleMessages s₁ s₂) =
      ⟨⟨tr₁.path, tr₂.path⟩, (oracleMessages s₁ tr₁, oracleMessages _ tr₂)⟩ := by
  have h := congrArg (fun d : PathWithOracleMessages (s₁.append s₂) =>
      (⟨Path.split s₁ s₂ d.1, (splitOracleMessages s₁ s₂ d.1).f d.2⟩ : SplitOracleMessages s₁ s₂))
    (oracleMessages_append s₁ s₂ tr₁ tr₂)
  refine h.trans ((splitOracleMessages_append s₁ s₂ _ _ _).trans ?_)
  rw [oracleMessageBundle_split_append]

namespace OracleVerifier
variable {ι : Type} {ambient : OracleSpec ι}
  {inputs : OracleBundle}
  {s₁ : OracleProtocol} {s₂ : Path s₁ → OracleProtocol} {S : Type}
  {T : Path s₁ → Type} {U : (p : Path s₁) → Path (s₂ p) → Type}
  {middle : Path s₁ → OracleBundle}
  {outputs : (p₁ : Path s₁) → Path (s₂ p₁) → OracleBundle}

/-- In an appended run, the oracle data that `prefixRoute` computes for the prefix decision is the
input data and the oracle messages of the prefix transcript `tr₁`, at the path of `tr₁`. -/
theorem prefixRoute_oracleMessages (data : inputs.Data) (tr₁ : Transcript oracleRoles s₁)
    (tr₂ : Transcript oracleRoles (s₂ tr₁.path)) :
    (⟨(Path.split s₁ s₂
        (Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂))).1,
      (prefixRoute (inputs := inputs)
        (Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂))).f
        (data, oracleMessages _ (Transcript.append s₁ s₂ tr₁ tr₂))⟩ :
      (p : Path s₁) × (pathBundle inputs s₁ p).Data) =
      ⟨tr₁.path, (data, oracleMessages s₁ tr₁)⟩ := by
  have h := congrArg (fun z : SplitOracleMessages s₁ s₂ =>
      (⟨z.1.1, (data, z.2.1)⟩ :
        (p : Path s₁) × (pathBundle inputs s₁ p).Data))
    (splitOracleMessages_oracleMessages s₁ s₂ tr₁ tr₂)
  refine Eq.trans ?_ h
  refine Sigma.ext rfl (heq_of_eq ?_)
  rfl

/-- The run of the appended oracle verifier `V₁.append V₂ compatible` against any prover of the
appended protocol. It is the prefix interaction and the suffix interaction, followed by the prefix
decision on the data that `prefixRoute` computes. Only if the prefix accepts, the suffix decision
follows, on the data that `suffixRoute` computes. The output data is the composed output map on
the inputs and all oracle messages of the same run. Ambient and challenge queries keep their
order. Intermediate and final statements and oracle bundles may depend on the paths. -/
theorem run_append (V₁ : OracleVerifier ambient s₁ S T inputs middle)
    (V₂ : (p : Path s₁) → OracleVerifier ambient (s₂ p) (T p) (U p) (middle p) (outputs p))
    (compatible : OutputCompatibility V₁ V₂) (stmt : S) (data : inputs.Data)
    {Out : Transcript oracleRoles (s₁.append s₂) → Type}
    (prover : Prover oracleRoles ambient (s₁.append s₂) Out) :
    let full := ambient + challengeSpec oracleRoles (s₁.append s₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode oracleRoles (s₁.append s₂)) →
        OracleComp full (challengeSpec oracleRoles (s₁.append s₂) c) :=
      fun c => liftM (full.query (.inr c))
    (V₁.append V₂ compatible).run stmt data prover = (do
      let ⟨tr₁, next, _⟩ ← TwoParty.Lens.run s₁ (Focal.splitPrefix (prover.simulate toFull))
        (sampler oracleRoles s₁ (prefixDraw oracleRoles s₁ s₂ draw))
      let ⟨tr₂, out, _⟩ ← Interaction.TwoParty.Lens.run _ next
        (sampler oracleRoles _ (suffixDraw oracleRoles s₁ s₂ draw (Transcript.path tr₁)))
      let tr := Transcript.append s₁ s₂ tr₁ tr₂
      let p := tr.path
      let v := toView _ tr
      let pathData := (data, oracleMessages _ tr)
      let mid ← simulateQ (QueryImpl.addLift toFull
          ((pathBundle inputs s₁ (Path.split s₁ s₂ p).1).answer
            ((prefixRoute (inputs := inputs) p).f pathData)))
        (V₁.decide stmt (Path.split s₁ s₂ p).1 (View.split s₁ s₂ p v).1).run
      match mid with
      | none => pure ⟨tr, out, none⟩
      | some mid => do
        let verdict ← simulateQ (QueryImpl.addLift toFull
            ((pathBundle (middle (Path.split s₁ s₂ p).1)
              _ (Path.split s₁ s₂ p).2).answer
              ((suffixRoute V₁ stmt p v).f pathData)))
          ((V₂ (Path.split s₁ s₂ p).1).decide mid (Path.split s₁ s₂ p).2
            (View.split s₁ s₂ p v).2).run
        pure ⟨tr, out, verdict.map fun u => (u, (compatible.outputMap stmt p v).f pathData)⟩) := by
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
    (prefixRoute (inputs := inputs)
      (Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂)))
    (data, oracleMessages _ (Transcript.append s₁ s₂ tr₁ tr₂))]
  refine bind_congr fun mid => ?_
  cases mid with
  | none => simp
  | some mid =>
    erw [OracleMap.simulate_withAmbient_addLift toFull
      (suffixRoute V₁ stmt
        (Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂))
        (toView _ (Transcript.append s₁ s₂ tr₁ tr₂)))
      (data, oracleMessages _ (Transcript.append s₁ s₂ tr₁ tr₂))]

end OracleVerifier
end Interactive
