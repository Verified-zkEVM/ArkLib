/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Clear
public import ArkLib.Interactive.Oracle.Replay
public import ArkLib.Interactive.Oracle.Reduction

/-!
# Commitment slots and claims for interactive BCS

Each oracle move in Construction 24.1.1 of [ChiesaYogev2024] gets a backend. Public messages
can select different subtrees. The compiler needs query equality for exact replay. Extraction
and query budgets are separate inputs to the security theorems.

## Main definitions

* `Schemes` assigns a `Slot` to each oracle move.
* `Fields` collects the commitments, states or claims along one path.
* `exactDomains` checks the distinct reads of each slot in first-read order.

## Implementation notes

`Address` indexes the entire tree. The prover and verifier only traverse one path.
`prependSlot` also lets a caller supply a root from the statement.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

/-- A backend with fixed public parameters and an executable comparison for reads. -/
structure Slot (ambient : OracleSpec.{0, 0} ι) {X : Type} (I : OracleInterface X) where
  /-- Commit and open a message. -/
  fc : FunctionalCommitment ambient X I
  /-- Public parameters shared by both parties. -/
  pp : fc.PP
  /-- Equality used by deduplication and lookup. -/
  eqQ : DecidableEq I.Query

/-- Assign a slot to every oracle move, including moves below public choices. -/
@[implicit_reducible]
def Schemes (ambient : OracleSpec.{0, 0} ι) : OracleProtocolSpec → Type 1
  | .pure _ => PUnit
  | .liftBind (.message X) next => (x : X) → Schemes ambient (next x)
  | .liftBind (.challenge _) next => Schemes ambient (next ())
  | .liftBind (.oracle _ I) next => Slot ambient I × Schemes ambient (next ())

/-- An oracle node in the entire tree, identified by the preceding public choices. -/
@[implicit_reducible]
def Address : OracleProtocolSpec → Type
  | .pure _ => Empty
  | .liftBind (.message X) next => (x : X) × Address (next x)
  | .liftBind (.challenge _) next => Address (next ())
  | .liftBind (.oracle _ _) next => Unit ⊕ Address (next ())

/-- The type and interface of a slot together with its implementation. -/
structure Backend (ambient : OracleSpec.{0, 0} ι) where
  /-- The original message type. -/
  Data : Type
  /-- The oracle exposed to the source decision. -/
  iface : OracleInterface Data
  /-- The commitment scheme used in the compiled argument. -/
  slot : Slot ambient iface

/-- Look up a slot without requiring a complete transcript. -/
def backend : {p : OracleProtocolSpec} → Schemes ambient p → Address p → Backend ambient
  | .pure _, _, i => nomatch i
  | .liftBind (.message _) next, s, ⟨x, i⟩ => backend (p := next x) (s x) i
  | .liftBind (.challenge _) next, s, i => backend (p := next ()) s i
  | .liftBind (.oracle X I) _, s, .inl _ => ⟨X, I, s.1⟩
  | .liftBind (.oracle _ _) next, s, .inr i => backend (p := next ()) s.2 i

/-- Security data for one backend. The compiler itself uses none of these fields. -/
structure Budget (b : Backend ambient) where
  /-- Extract a message from a checkpoint of the batch scheme. -/
  ext : b.slot.fc.sequentialBatch.OnlineExtractor
  /-- Maximum number of distinct reads at this slot. -/
  reads : ℕ
  /-- Maximum world calls of one component verifier, including rejection. -/
  cost : ℕ

/-- A budget for each syntactic slot. -/
abbrev Budgets (s : Schemes ambient p) := (i : Address p) → Budget (backend s i)

/-- Only the executable algorithms, independent of the numerical bounds. -/
abbrev Extractors (s : Schemes ambient p) :=
  (i : Address p) → (backend s i).slot.fc.sequentialBatch.OnlineExtractor

/-- Forget all costs before running the reduction or the straight-line extractor. -/
def Budgets.extractors {s : Schemes ambient p} (d : Budgets s) : Extractors s :=
  fun i => (d i).ext

/-- A list of queries paired pointwise with their dependently typed answers. -/
abbrev Claim (I : OracleInterface X) := (qs : List I.Query) × I.batch.spec qs

/-- Search the table from left to right and transport the response at a matching query. -/
def lookup (eqQ : DecidableEq I.Query) (q : I.Query) :
    (qs : List I.Query) → I.batch.spec qs → Option (I.spec q)
  | [], _ => none
  | a :: rest, ans =>
    if h : a = q then some (h ▸ ans 0) else lookup eqQ q rest fun i => ans i.succ

/-- Project the first slot and keep each query at its first occurrence. -/
def distinct {A D : Type} (eqQ : DecidableEq A) (qs : List (A ⊕ D)) : List A :=
  (qs.filterMap Sum.getLeft?).eraseDups

/-- A product over the slots on one path, with the field type chosen by the caller. -/
@[implicit_reducible]
def Fields (F : Backend ambient → Type) :
    {p : OracleProtocolSpec} → Schemes ambient p → Path p → Type
  | .pure _, _, _ => Unit
  | .liftBind (.message _) next, s, ⟨x, r⟩ =>
    Fields F (p := next x) (s x) r
  | .liftBind (.challenge _) next, s, ⟨_, r⟩ =>
    Fields F (p := next ()) s r
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩ =>
    F ⟨_, I, s.1⟩ × Fields F (p := next ()) s.2 r

/-- One batch per oracle message, in path order. -/
abbrev Claims (s : Schemes ambient p) := Fields (fun b => Claim b.iface) s

/-- Public roots in the compiled prefix. -/
abbrev Roots (s : Schemes ambient p) := Fields (fun b => b.slot.fc.Cm) s

/-- Private opening states in the honest prover. -/
abbrev Aux (s : Schemes ambient p) := Fields (fun b => b.slot.fc.Aux) s

/-- Answer only the reads covered by the claims. -/
def answers : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    Claims s r → QueryImpl (oracleMessageBundle p r).spec Option
  | .pure _, _, _, _ => ⟨fun q => nomatch q⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, c =>
    answers (p := next x) (s x) r c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c =>
    answers (p := next ()) s r c
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩, c =>
    ⟨fun
      | .inl q => lookup (I := I) s.1.eqQ q c.1.1 c.1.2
      | .inr q => answers (p := next ()) s.2 r c.2 q⟩

/-- Require the exact distinct reads in first-read order, separately at each slot. -/
def exactDomains : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    Claims s r → List (oracleMessageBundle p r).Query → Bool
  | .pure _, _, _, _, _ => true
  | .liftBind (.message _) next, s, ⟨x, r⟩, c, qs =>
    exactDomains (p := next x) (s x) r c qs
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c, qs =>
    exactDomains (p := next ()) s r c qs
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩, c, qs =>
    letI : DecidableEq I.Query := s.1.eqQ
    decide (c.1.1 = distinct s.1.eqQ qs) &&
      exactDomains (p := next ()) s.2 r c.2 (qs.filterMap Sum.getRight?)

/-- Construct honest answers from the logged decision on the actual messages. -/
def claimsFor : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    (oracleMessageBundle p r).Data → List (oracleMessageBundle p r).Query → Claims s r
  | .pure _, _, _, _, _ => ()
  | .liftBind (.message _) next, s, ⟨x, r⟩, d, qs =>
    claimsFor (p := next x) (s x) r d qs
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, d, qs =>
    claimsFor (p := next ()) s r d qs
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩, d, qs =>
    let keys := distinct s.1.eqQ qs
    (⟨keys, I.batch.answer d.1 keys⟩,
      claimsFor (p := next ()) s.2 r d.2 (qs.filterMap Sum.getRight?))

/-- Prepend a slot to the layout. For a root already present in the statement, the caller
uses the extended terminal protocol without executing an extra send. -/
def prependSlot (a : Slot ambient I) (s : Schemes ambient p) :
    Schemes ambient (.oracle X I p) := (a, s)

/-- Extend a budget at the same boundary, independently of the origin of the root. -/
def prependBudget (a : Slot ambient I) (s : Schemes ambient p) (head : Budget ⟨X, I, a⟩)
    (d : Budgets s) : Budgets (prependSlot a s)
  | .inl _ => head
  | .inr i => d i

end Interactive.BCS
