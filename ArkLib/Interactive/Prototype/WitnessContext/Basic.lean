/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Extractor

/-!
# Indexed relations and direct output witnesses

An indexed relation, as in Marlin and Fractal, is a set of triples `(index, stmt, wit)`. The
index fixes the shape: the types of the statement and of the witness. `IndexedRelation Index Stmt`
writes this with dependent types, giving the witness type at each index.

The output relation of a reduction is indexed by `OutputIndex`: the input index together with the
shape path of the public prover messages. The index of an output relation is therefore not a
preprocessing index. The prover chooses part of it during the run, and the verifier sees all of
it. Challenges and oracle payloads are not part of the index, so a prover's output witness has a
type that does not depend on them.

At the end of a run, the prover outputs its witness directly. Every security game checks that
witness against the verifier's accepted output statement.
-/

@[expose] public section

namespace Interactive.WitnessContext

open Interaction Oracle PFunctor FreeM Interaction.TwoParty.Lens

/-- An indexed relation: at each index, a relation between statements and witnesses whose types
the index fixes. -/
structure IndexedRelation (Index : Type) (Stmt : Index → Type) where
  /-- The witness type at an index. -/
  Witness : Index → Type
  /-- The statements and witnesses at an index that are related. -/
  rel : (index : Index) → Stmt index → Witness index → Prop

namespace IndexedRelation

variable {Index : Type} {Stmt : Index → Type}

/-- The statements at an index that have a related witness. -/
def language (relation : IndexedRelation Index Stmt) (index : Index) : Set (Stmt index) :=
  {stmt | ∃ wit, relation.rel index stmt wit}

/-- View an indexed relation as a family of relations whose witness type does not depend on the
statement. -/
abbrev toFamily (relation : IndexedRelation Index Stmt) : Relation.Family Index Stmt :=
  fun index => Relation.ofRel (relation.rel index)

end IndexedRelation

/-- The index of an output relation: the input index and the shape path of the public prover
messages in the protocol at that index. -/
abbrev OutputIndex {Index : Type} (protocol : Index → Protocol) :=
  (index : Index) × Path (protocol index)

/-- Fix the input index of an output relation, leaving a relation indexed by paths alone. -/
def IndexedRelation.atIndex {Index : Type} {protocol : Index → Protocol}
    {StmtOut : OutputIndex protocol → Type}
    (outputRelation : IndexedRelation (OutputIndex protocol) StmtOut) (index : Index) :
    IndexedRelation (Path (protocol index)) (fun path => StmtOut ⟨index, path⟩) :=
  ⟨fun path => outputRelation.Witness ⟨index, path⟩, fun path => outputRelation.rel ⟨index, path⟩⟩

section Outcome

universe u
variable {P : PFunctor.{u, 0}} {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit}
  {StmtOut : Path protocol → Type} (outputRelation : IndexedRelation (Path protocol) StmtOut)

/-- The witness the prover outputs: its type is the output relation's witness type at the shape
path of the transcript. -/
abbrev Submitted (transcript : Transcript roles protocol) :=
  outputRelation.Witness transcript.path

/-- The honest prover outputs the output statement it expects the verifier to accept, if any, and
its witness. -/
abbrev HonestOut (transcript : Transcript roles protocol) :=
  Option (StmtOut transcript.path) × Submitted outputRelation transcript

/-- The verifier accepts an output statement, and the prover's witness satisfies the output
relation with it. -/
def valid : Outcome roles protocol (Submitted outputRelation) StmtOut → Prop
  | ⟨transcript, wit, verdict⟩ =>
    ∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut wit

/-- The verifier accepts the output statement that the honest prover expects, and the honest
prover's witness satisfies the output relation with it. -/
def honest : Outcome roles protocol (HonestOut outputRelation) StmtOut → Prop
  | ⟨transcript, ⟨expected, wit⟩, verdict⟩ =>
    ∃ stmtOut, verdict = some stmtOut ∧ expected = some stmtOut ∧
      outputRelation.rel transcript.path stmtOut wit

@[simp] theorem valid_some (transcript : Transcript roles protocol)
    (wit : Submitted outputRelation transcript) (stmtOut : StmtOut transcript.path) :
    valid outputRelation ⟨transcript, wit, some stmtOut⟩ ↔
      outputRelation.rel transcript.path stmtOut wit := by
  simp [valid]

@[simp] theorem valid_none (transcript : Transcript roles protocol)
    (wit : Submitted outputRelation transcript) :
    ¬ valid outputRelation ⟨transcript, wit, none⟩ := by
  simp [valid]

@[simp] theorem honest_some (transcript : Transcript roles protocol)
    (out : HonestOut outputRelation transcript) (stmtOut : StmtOut transcript.path) :
    honest outputRelation ⟨transcript, out, some stmtOut⟩ ↔
      out.1 = some stmtOut ∧ outputRelation.rel transcript.path stmtOut out.2 := by
  simp [honest]

@[simp] theorem honest_none (transcript : Transcript roles protocol)
    (out : HonestOut outputRelation transcript) :
    ¬ honest outputRelation ⟨transcript, out, none⟩ := by
  simp [honest]

/-- The decoder that reads the prover's output as its witness, with no claimed statement and the
identity conversion. It connects the direct games to the existing decoder interface and appears
only in bridge lemmas. -/
def directDecoder :
    Extractor.OutputDecoder (roles := roles) (ProverOut := Submitted outputRelation)
      (WitOut := Submitted outputRelation) outputRelation.toFamily where
  claim _ _ := none
  witness := fun ⟨_, wit, _⟩ _ _ => some wit
  convert _ _ wit := wit

@[simp] theorem directDecoder_valid
    (outcome : Outcome roles protocol (Submitted outputRelation) StmtOut) :
    (directDecoder outputRelation).judgement.valid outcome ↔ valid outputRelation outcome := by
  obtain ⟨transcript, wit, verdict⟩ := outcome
  simp [directDecoder, Extractor.OutputDecoder.judgement, OutputJudgement.ofOutcome,
    OutputJudgement.valid, valid]

/-- The judgement that reads both parts of the honest prover's output. It connects the direct
completeness game to the existing completeness interface. -/
def honestJudgement :
    OutputJudgement (Outcome roles protocol (HonestOut outputRelation) StmtOut)
      outputRelation.toFamily :=
  .ofOutcome outputRelation.toFamily (fun _ out => out.1)
    (fun ⟨_, ⟨_, wit⟩, _⟩ _ _ => some wit)

@[simp] theorem honestJudgement_honest
    (outcome : Outcome roles protocol (HonestOut outputRelation) StmtOut) :
    (honestJudgement outputRelation).honest outcome ↔ honest outputRelation outcome := by
  obtain ⟨transcript, ⟨expected, wit⟩, verdict⟩ := outcome
  simp [honestJudgement, OutputJudgement.ofOutcome, OutputJudgement.honest, honest,
    and_left_comm]

end Outcome
end Interactive.WitnessContext
