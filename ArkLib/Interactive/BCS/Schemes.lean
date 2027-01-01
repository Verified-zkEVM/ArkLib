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
# Commitment schemes and claims for interactive BCS

The compiler uses a commitment scheme for each oracle move in Construction 24.1.1 of
[ChiesaYogev2024]. Public messages can select different subtrees. The compiler needs query
equality for exact replay. The security theorems take extraction and query budgets as
separate inputs.

## Main definitions

* `Schemes` assigns a `Scheme` to each oracle move.
* `PerOracle` collects the commitments, states or claims along one path.
* `exactDomains` checks the distinct reads of each oracle message in first-read order.

## Implementation notes

`OracleNode` indexes the entire tree. The prover and verifier only traverse one path.
`prependScheme` also lets a caller supply a commitment from the statement.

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

/-- A commitment scheme with fixed public parameters and an executable comparison for reads. -/
structure Scheme (ambient : OracleSpec.{0, 0} ι) {X : Type} (I : OracleInterface X) where
  /-- Commit and open a message. -/
  fc : FunctionalCommitment ambient X I
  /-- Public parameters shared by both parties. -/
  pp : fc.PP
  /-- Equality used by deduplication and lookup. -/
  eqQ : DecidableEq I.Query

/-- Assign a commitment scheme to each oracle move, including moves below public choices. -/
@[implicit_reducible]
def Schemes (ambient : OracleSpec.{0, 0} ι) : OracleProtocolSpec → Type 1
  | .pure _ => PUnit
  | .liftBind (.message X) next => (x : X) → Schemes ambient (next x)
  | .liftBind (.challenge _) next => Schemes ambient (next ())
  | .liftBind (.oracle _ I) next => Scheme ambient I × Schemes ambient (next ())

/-- An oracle node in the entire tree, identified by the preceding public choices. -/
@[implicit_reducible]
def OracleNode : OracleProtocolSpec → Type
  | .pure _ => Empty
  | .liftBind (.message X) next => (x : X) × OracleNode (next x)
  | .liftBind (.challenge _) next => OracleNode (next ())
  | .liftBind (.oracle _ _) next => Unit ⊕ OracleNode (next ())

/-- The type and interface of an oracle message together with its commitment scheme. -/
structure OracleScheme (ambient : OracleSpec.{0, 0} ι) where
  /-- The original message type. -/
  Data : Type
  /-- The oracle exposed to the source decision. -/
  iface : OracleInterface Data
  /-- The commitment scheme used in the compiled argument. -/
  scheme : Scheme ambient iface

/-- Look up the scheme at an oracle node without a complete transcript. -/
def oracleScheme : {p : OracleProtocolSpec} → Schemes ambient p → OracleNode p →
    OracleScheme ambient
  | .pure _, _, i => nomatch i
  | .liftBind (.message _) next, s, ⟨x, i⟩ => oracleScheme (p := next x) (s x) i
  | .liftBind (.challenge _) next, s, i => oracleScheme (p := next ()) s i
  | .liftBind (.oracle X I) _, s, .inl _ => ⟨X, I, s.1⟩
  | .liftBind (.oracle _ _) next, s, .inr i => oracleScheme (p := next ()) s.2 i

/-- Security data for one oracle scheme. The compiler itself uses none of these fields. -/
structure Budget (b : OracleScheme ambient) where
  /-- Extract a message from a checkpoint of the batch scheme. -/
  ext : b.scheme.fc.sequentialBatch.OnlineExtractor
  /-- Maximum number of distinct reads at this oracle node. -/
  reads : ℕ
  /-- Maximum world calls of one component verifier, including rejection. -/
  cost : ℕ

/-- A budget for each oracle node in the protocol tree. -/
abbrev Budgets (s : Schemes ambient p) := (i : OracleNode p) → Budget (oracleScheme s i)

/-- Only the executable algorithms, independent of the numerical bounds. -/
abbrev Extractors (s : Schemes ambient p) :=
  (i : OracleNode p) → (oracleScheme s i).scheme.fc.sequentialBatch.OnlineExtractor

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

/-- Select the queries to the first oracle message and keep each at its first occurrence. -/
def distinct {A D : Type} (eqQ : DecidableEq A) (qs : List (A ⊕ D)) : List A :=
  (qs.filterMap Sum.getLeft?).eraseDups

/-- A product over the oracle nodes on one path. The caller chooses the type of each entry. -/
@[implicit_reducible]
def PerOracle (F : OracleScheme ambient → Type) :
    {p : OracleProtocolSpec} → Schemes ambient p → Path p → Type
  | .pure _, _, _ => Unit
  | .liftBind (.message _) next, s, ⟨x, r⟩ =>
    PerOracle F (p := next x) (s x) r
  | .liftBind (.challenge _) next, s, ⟨_, r⟩ =>
    PerOracle F (p := next ()) s r
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩ =>
    F ⟨_, I, s.1⟩ × PerOracle F (p := next ()) s.2 r

/-- One batch per oracle message, in path order. -/
abbrev Claims (s : Schemes ambient p) := PerOracle (fun b => Claim b.iface) s

/-- Public commitments in the commit phase of the compiled protocol. -/
abbrev Commitments (s : Schemes ambient p) := PerOracle (fun b => b.scheme.fc.Cm) s

/-- Private opening states in the honest prover. -/
abbrev Aux (s : Schemes ambient p) := PerOracle (fun b => b.scheme.fc.Aux) s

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

/-- Require exactly the distinct reads of each oracle message in first-read order. -/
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

/-- Prepend a commitment scheme for one oracle message. If the statement already contains
the commitment, the caller uses the extended opening phase without sending it again. -/
def prependScheme (a : Scheme ambient I) (s : Schemes ambient p) :
    Schemes ambient (.oracle X I p) := (a, s)

/-- Extend the budget at the same oracle node regardless of the source of the commitment. -/
def prependBudget (a : Scheme ambient I) (s : Schemes ambient p) (head : Budget ⟨X, I, a⟩)
    (d : Budgets s) : Budgets (prependScheme a s)
  | .inl _ => head
  | .inr i => d i

end Interactive.BCS
