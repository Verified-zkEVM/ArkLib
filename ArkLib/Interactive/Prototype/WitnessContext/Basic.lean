/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Extractor

/-! # Witnesses indexed by public context -/

@[expose] public section

namespace Interactive.WitnessContext

open Interaction Oracle PFunctor FreeM Interaction.TwoParty.Lens

/-- A relation whose witness carrier depends only on the context. -/
structure CtxRelation (C : Type) (S : C → Type) where
  /-- The witness carrier at a context. -/
  Witness : C → Type
  /-- The predicate on a statement and a witness in the same context. -/
  rel : (c : C) → S c → Witness c → Prop

/-- The statements with a related witness at the given context. -/
def CtxRelation.language {C : Type} {S : C → Type} (R : CtxRelation C S) (c : C) :
    Set (S c) := {x | ∃ w, R.rel c x w}

/-- Use a constant witness family in the existing relation interface. -/
abbrev CtxRelation.toFamily {C : Type} {S : C → Type} (R : CtxRelation C S) :
    Relation.Family C S := fun c => Relation.ofRel (R.rel c)

/-- The input context and the public prover path at the end of the run. -/
abbrev EndCtx {C : Type} (tree : C → Protocol) := (c : C) × Path (tree c)

/-- Restrict an output relation to the paths of one tree in the family. -/
def CtxRelation.atContext {C : Type} {tree : C → Protocol} {T : EndCtx tree → Type}
    (O : CtxRelation (EndCtx tree) T) (c : C) : CtxRelation (Path (tree c)) (fun p => T ⟨c, p⟩) :=
  ⟨fun p => O.Witness ⟨c, p⟩, fun p => O.rel ⟨c, p⟩⟩

section Outcome

universe u
variable {P : PFunctor.{u, 0}} {roles : PFunctor.Lens P rolePoly} {s : FreeM P PUnit}
  {T : Path s → Type} (O : CtxRelation (Path s) T)

/-- The prover submits a witness at the public path of its transcript. -/
abbrev Submitted (tr : Transcript roles s) := O.Witness tr.path

/-- The honest prover returns its optional claim and its witness. -/
abbrev HonestOut (tr : Transcript roles s) := Option (T tr.path) × Submitted O tr

/-- The verdict and the submitted witness satisfy the output relation. -/
def valid (obs : Outcome roles s (Submitted O) T) : Prop :=
  ∃ t, obs.2.2 = some t ∧ O.rel obs.1.path t obs.2.1

/-- The honest prover and verifier agree on an output statement related to the submitted witness. -/
def honest (obs : Outcome roles s (HonestOut O) T) : Prop :=
  ∃ t, obs.2.2 = some t ∧ obs.2.1.1 = some t ∧ O.rel obs.1.path t obs.2.1.2

@[simp] theorem valid_some (tr : Transcript roles s) (w : Submitted O tr) (t : T tr.path) :
    valid O ⟨tr, w, some t⟩ ↔ O.rel tr.path t w := by
  simp [valid]

@[simp] theorem valid_none (tr : Transcript roles s) (w : Submitted O tr) :
    ¬ valid O ⟨tr, w, none⟩ := by
  simp [valid]

@[simp] theorem honest_some (tr : Transcript roles s) (out : HonestOut O tr) (t : T tr.path) :
    honest O ⟨tr, out, some t⟩ ↔ out.1 = some t ∧ O.rel tr.path t out.2 := by
  simp [honest]

@[simp] theorem honest_none (tr : Transcript roles s) (out : HonestOut O tr) :
    ¬ honest O ⟨tr, out, none⟩ := by
  simp [honest]

/-- The bridge to the decoder interface uses the submitted witness and identity conversion. -/
def directDecoder :
    Extractor.OutputDecoder (roles := roles) (ProverOut := Submitted O) (WitOut := Submitted O)
      O.toFamily where
  claim _ _ := none
  witness obs _ _ := some obs.2.1
  convert _ _ w := w

@[simp] theorem directDecoder_valid (obs : Outcome roles s (Submitted O) T) :
    (directDecoder O).judgement.valid obs ↔ valid O obs := by
  simp [directDecoder, Extractor.OutputDecoder.judgement, OutputJudgement.ofOutcome,
    OutputJudgement.valid, valid]

/-- The bridge to the completeness interface reads both parts of the honest prover's output. -/
def honestJudgement :
    OutputJudgement (Outcome roles s (HonestOut O) T) O.toFamily :=
  .ofOutcome O.toFamily (fun _ out => out.1) (fun obs _ _ => some obs.2.1.2)

@[simp] theorem honestJudgement_honest (obs : Outcome roles s (HonestOut O) T) :
    (honestJudgement O).honest obs ↔ honest O obs := by
  simp [honestJudgement, OutputJudgement.ofOutcome, OutputJudgement.honest, honest, and_left_comm]

end Outcome
end Interactive.WitnessContext
