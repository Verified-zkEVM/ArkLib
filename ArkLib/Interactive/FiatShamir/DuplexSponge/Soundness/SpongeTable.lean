/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Runner

/-!
# Lazy duplex-sponge tables and honest sponge evaluation

The soundness games answer public hash and permutation queries from a finite table of sampled
values. Each entry records which side was sampled: the hash value, the output of a forward
query, or the input of an inverse query. The table is stored newest first.

A *capacity collision* occurs when a sampled value has the capacity segment of a value that the
table already contains, or of the adversarial side of its own entry. Outside this event the
capacity segments of sampled values are pairwise distinct, which makes honest sponge evaluations
recoverable from the table.

An honest evaluation runs the sponge code against the table as a partial permutation.
`honestSqueezeInput` is the input of the `j`-th permutation call that squeezes the challenge at
a challenge node, when all earlier calls are defined by the table.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.1 (`SpongeTable` ≈ trace, `SpongeTable.CollisionFree` ≈ Definition 5.7).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type} [SpongeSize U]

/-- One sampled public answer. `hash stmt value` samples `value`; `forward input output` samples
`output`; `inverse input output` samples `input`. -/
inductive SpongeTableEntry (StmtIn U : Type) [SpongeSize U] where
  | hash (stmt : StmtIn) (value : Vector U (SpongeSize.C U))
  | forward (input output : CanonicalSpongeState U)
  | inverse (input output : CanonicalSpongeState U)

/-- A chronological table of sampled answers, newest entry first. -/
abbrev SpongeTable (StmtIn U : Type) [SpongeSize U] := List (SpongeTableEntry StmtIn U)

namespace SpongeTableEntry

/-- The table entry of one public sponge query and its answer. -/
def ofQuery : (q : (duplexSpongeOracle StmtIn U).Domain) →
    (duplexSpongeOracle StmtIn U).Range q → SpongeTableEntry StmtIn U
  | .inl stmt, answer => .hash stmt answer
  | .inr (.inl input), output => .forward input output
  | .inr (.inr output), input => .inverse input output


/-- The capacity segment of the sampled value. -/
def sampledCapacity : SpongeTableEntry StmtIn U → Vector U (SpongeSize.C U)
  | .hash _ value => value
  | .forward _ output => output.capacitySegment
  | .inverse input _ => input.capacitySegment

/-- Capacity segments of the values that the adversary supplied in this entry. -/
def queriedCapacities : SpongeTableEntry StmtIn U → List (Vector U (SpongeSize.C U))
  | .hash _ _ => []
  | .forward input _ => [input.capacitySegment]
  | .inverse _ output => [output.capacitySegment]

/-- Capacity segments of all values occurring in this entry. -/
def capacities (entry : SpongeTableEntry StmtIn U) : List (Vector U (SpongeSize.C U)) :=
  entry.sampledCapacity :: entry.queriedCapacities

/-- The permutation edge of a forward or inverse entry. -/
def edge? : SpongeTableEntry StmtIn U → Option (CanonicalSpongeState U × CanonicalSpongeState U)
  | .hash _ _ => none
  | .forward input output => some (input, output)
  | .inverse input output => some (input, output)

end SpongeTableEntry

namespace SpongeTable

/-- Capacity segments of all values in the table. -/
def capacities (table : SpongeTable StmtIn U) : List (Vector U (SpongeSize.C U)) :=
  table.flatMap SpongeTableEntry.capacities

/-- Every sampled capacity differs from the capacities present before it and from the
adversarial side of its own entry. -/
def CollisionFree : SpongeTable StmtIn U → Prop
  | [] => True
  | entry :: older =>
      entry.sampledCapacity ∉ capacities older ∧
        entry.sampledCapacity ∉ entry.queriedCapacities ∧ CollisionFree older

/-- Cached hash value for a statement. -/
def hashLookup [DecidableEq StmtIn] (table : SpongeTable StmtIn U) (stmt : StmtIn) :
    Option (Vector U (SpongeSize.C U)) :=
  table.findSome? fun
    | .hash stmt' value => if stmt' = stmt then some value else none
    | _ => none

/-- Cached forward answer at an input. -/
def forwardLookup [DecidableEq U] (table : SpongeTable StmtIn U)
    (input : CanonicalSpongeState U) : Option (CanonicalSpongeState U) :=
  table.findSome? fun entry =>
    match entry.edge? with
    | some (x, y) => if x = input then some y else none
    | none => none

/-- Cached inverse answer at an output. -/
def inverseLookup [DecidableEq U] (table : SpongeTable StmtIn U)
    (output : CanonicalSpongeState U) : Option (CanonicalSpongeState U) :=
  table.findSome? fun entry =>
    match entry.edge? with
    | some (x, y) => if y = output then some x else none
    | none => none

/-- The table as a partial forward permutation. -/
def partialPermutation [DecidableEq U] (table : SpongeTable StmtIn U) :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Option where
  toFun input := table.forwardLookup input

end SpongeTable

variable [SpongeUnit U]

/-- The sponge immediately before the squeeze of a challenge node: absorb the encoded
messages on the node's prefix and squeeze the earlier challenges, exactly as
`completeSponge` does. -/
def spongeToChallenge : (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    ChallengeNode plainRoles protocol → CanonicalDuplexSponge U →
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) (CanonicalDuplexSponge U)
  | .pure _, _, node, _ => node.val.elim
  | .liftBind (.message _) _, _, ⟨.inl _, h⟩, _ => nomatch h
  | .liftBind (.message X) rest, codec, ⟨.inr ⟨message, node⟩, h⟩, sponge => do
      let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
      let next ← sponge.absorb (codec.encode root message).toList
      spongeToChallenge (rest message) (codec.child message) ⟨node, h⟩ next
  | .liftBind (.challenge _) _, _, ⟨.inl _, _⟩, sponge => pure sponge
  | .liftBind (.challenge C) rest, codec, ⟨.inr ⟨⟨⟩, node⟩, h⟩, sponge => do
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let (_, next) ← sponge.squeeze (codec.challengeSize root)
      spongeToChallenge (rest ()) (codec.child ()) ⟨node, h⟩ next

/-- The sponge after the statement's hash answer and the absorbed salt. -/
def saltedStart {δ : Nat} (capacity : Vector U (SpongeSize.C U)) (salt : Vector U δ) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) (CanonicalDuplexSponge U) :=
  let sponge0 : CanonicalDuplexSponge U :=
    { state := ((Vector.replicate (SpongeSize.R U) (0 : U)) ++ capacity).cast (by simp)
      absorbPos := 0
      squeezePos := Fin.last (SpongeSize.R U) }
  sponge0.absorb salt.toList

/-- A squeeze key: statement, salt, challenge node, and permutation-call index within
that challenge's squeeze. -/
structure SqueezeKey (StmtIn U : Type) (δ : Nat) (protocol : ProtocolSpec) where
  stmt : StmtIn
  salt : Vector U δ
  node : ChallengeNode plainRoles protocol
  block : Nat

/-- The state after `block` further permutation calls, each answered by the table. -/
def iterateLookup [DecidableEq U] (table : SpongeTable StmtIn U) :
    Nat → CanonicalSpongeState U → Option (CanonicalSpongeState U)
  | 0, state => some state
  | n + 1, state => (iterateLookup table n state).bind table.forwardLookup

/-- The input of the honest permutation call named by a squeeze key, when the table defines all
earlier calls of the evaluation. The key's block must lie inside the challenge's squeeze. -/
def honestSqueezeInput [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (table : SpongeTable StmtIn U)
    (key : SqueezeKey StmtIn U δ protocol) : Option (CanonicalSpongeState U) := do
  guard (key.block * SpongeSize.R U < codec.challengeSize key.node)
  let capacity ← table.hashLookup key.stmt
  let start ← simulateQ table.partialPermutation (saltedStart capacity key.salt)
  let sponge ← simulateQ table.partialPermutation
    (spongeToChallenge protocol codec key.node start)
  iterateLookup table key.block sponge.state

end Interactive.DuplexSponge
