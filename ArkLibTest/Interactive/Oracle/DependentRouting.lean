/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Composition

/-!
# A public message may change the final claim type

A prefix exports its input oracle unchanged. The prover then announces whether the exported
input is zero, and the suffix verifier checks the announcement with one query. That public
Boolean changes both the final statement type and the data type of the final oracle
bundle: on `true` the statement is `()` and the final oracle is the input itself; on `false` the
statement is the input value and the final oracle is a pair answering its first component.

Output statement types and output oracle bundles are plain types since the PR that made verifier
outputs plain, so the dependence on the Boolean is now carried by a tag. The final statement is a
pair `⟨b, s⟩` of the announced Boolean and a statement for that branch, and the final bundle has
one oracle whose data is a tagged value `⟨b, d⟩`. Its interface reads the tag and answers the way
the branch's interface does: the value itself after `true`, the first component of the pair after
`false`. The read-out checks both tags against the public Boolean of the run. The runs below test
the same routing as before. The type-level statement that the final types follow the path has no
plain counterpart and is gone.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp

namespace Interactive.DependentRoutingTests

/-- A natural number answers the unit query with itself. -/
@[reducible]
def natInterface : OracleInterface Nat where
  Query := Unit
  spec := Unit →ₒ Nat
  answer m _ := m

/-- A pair answers the unit query with its first component. -/
@[reducible]
def pairInterface : OracleInterface (Nat × Nat) where
  Query := Unit
  spec := Unit →ₒ Nat
  answer m _ := m.1

/-- The single natural-number input oracle. -/
abbrev inputSlot (_ : Unit) : OracleBundle := OracleBundle.of Nat natInterface

/-- One natural-number input oracle. -/
@[instance_reducible]
def inputFamily : OracleBundle := OracleBundle.indexed inputSlot

/-- The prefix has no rounds. -/
abbrev done : OracleProtocolSpec := .pure ⟨⟩

/-- The suffix receives one public Boolean from the prover. -/
abbrev suffix : OracleProtocolSpec := .liftBind (.message Bool) (fun _ => .pure ⟨⟩)

/-- The composed protocol. -/
abbrev combined : OracleProtocolSpec := done.append (fun _ => suffix)

/-- The statement of a branch: `Unit` after `true`, a natural number after `false`. -/
def branchStmt : Bool → Type
  | true => Unit
  | false => Nat

/-- The final statement: the announced Boolean and the statement of its branch. -/
abbrev finalStmt : Type := (b : Bool) × branchStmt b

/-- The final oracle data of a branch: a natural number after `true`, a pair after `false`. -/
def branchData : Bool → Type
  | true => Nat
  | false => Nat × Nat

/-- Answer the unit query on tagged data with the interface of its tag: `natInterface` after
`true`, `pairInterface` after `false`. -/
def taggedAnswer : (b : Bool) × branchData b → Nat
  | ⟨true, m⟩ => natInterface.answer (m : Nat) ()
  | ⟨false, m⟩ => pairInterface.answer (m : Nat × Nat) ()

/-- Tagged final data answers the unit query with the interface of its tag. -/
@[reducible]
def taggedInterface : OracleInterface ((b : Bool) × branchData b) where
  Query := Unit
  spec := Unit →ₒ Nat
  answer d _ := taggedAnswer d

/-- The final oracle bundle: one oracle holding tagged data, so it covers both branch
interfaces. -/
@[instance_reducible]
def finalFamily : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Unit => (b : Bool) × branchData b) fun _ => taggedInterface

/-- The prefix accepts with `()` and exports its input oracle unchanged. -/
def exportInput : OracleVerifier done Unit Unit inputFamily
    inputFamily where
  verify _ _ := pure ()
  outputMap _ _ := OracleMap.fst _ _

/-- The bundle visible to the suffix at a completed suffix path. -/
abbrev suffixBundle (path : Path suffix) := pathBundle inputFamily suffix path

/-- Query the exported input through its interface. -/
def queryInput (path : Path suffix) :
    OptionT (OracleComp (suffixBundle path).spec) Nat :=
  liftM ((suffixBundle path).spec.query (.inl ⟨(), ()⟩))

/-- Route the final unit query to the input, which answers the input value. After `true` the
final oracle is the input tagged `true`; after `false` it is the pair of input copies tagged
`false`. -/
def finalMap : (path : Path suffix) → OracleMap (suffixBundle path) finalFamily
  | ⟨true, ⟨⟩⟩ =>
    { f := fun x _ => ⟨true, x.1 ()⟩
      impl := ⟨fun q =>
        (OracleMap.fst inputFamily (oracleMessageBundle suffix ⟨true, ⟨⟩⟩)).impl ⟨(), q.2⟩⟩
      law := fun _ _ => rfl }
  | ⟨false, ⟨⟩⟩ =>
    { f := fun x _ => ⟨false, (x.1 (), x.1 ())⟩
      impl := ⟨fun q =>
        (OracleMap.fst inputFamily (oracleMessageBundle suffix ⟨false, ⟨⟩⟩)).impl ⟨(), q.2⟩⟩
      law := fun _ _ => rfl }

/-- The suffix checks the announced Boolean against one input query. It returns `⟨true, ()⟩`
after a correct `true` and the queried value tagged `false` after a correct `false`. -/
def announce : OracleVerifier suffix Unit finalStmt inputFamily finalFamily where
  verify _ v := by
    rcases v with ⟨_ | _, ⟨⟩⟩
    · exact do
        let answer ← queryInput ⟨false, ⟨⟩⟩
        if answer = 0 then failure else pure ⟨false, (answer : Nat)⟩
    · exact do
        let answer ← queryInput ⟨true, ⟨⟩⟩
        if answer = 0 then pure ⟨true, ()⟩ else failure
  outputMap _ v := finalMap v.path

/-- The prefix accepts only `()`, so its output map is compatible with the suffix's. -/
def compatible :
    OracleVerifier.OutputCompatibility exportInput (fun _ => announce) :=
  .ofStatement _ _ (fun _ _ => ()) fun _ _ _ _ _ => rfl

/-- The composed verifier. The tags of its output statement and oracle follow the public
Boolean. -/
def composite := exportInput.append (fun _ => announce) compatible

/-- The prover announces whether its input is zero and keeps a branch-dependent private result. It
makes no query, so it is a prover for any oracle spec `spec`. -/
def prover {ι : Type} {spec : OracleSpec ι} (input : Nat) :
    OracleProverStrategy spec combined (fun _ => Nat) :=
  pure ⟨decide (input = 0), pure (if input = 0 then 13 else 29)⟩

/-- A prover that announces a fixed Boolean, whatever the input. It makes no query. -/
def announcer {ι : Type} {spec : OracleSpec ι} (b : Bool) :
    OracleProverStrategy spec combined (fun _ => Nat) :=
  pure ⟨b, pure 0⟩

/-- The value of a final statement: zero for the unit statement, the number otherwise. -/
def stmtValue : finalStmt → Nat
  | ⟨true, ()⟩ => 0
  | ⟨false, n⟩ => n

/-- Read the statement value and the final oracle's answer at the unit query, after checking that
the tags of the statement and of the oracle data are the public Boolean of the path. A claim
whose tags disagree with the path reads as `none`. -/
def readClaim (path : Path suffix) (claim : finalStmt × finalFamily.Data) : Option (Nat × Nat) :=
  if claim.1.1 = path.1 ∧ (claim.2 ()).1 = path.1 then
    some (stmtValue claim.1, finalFamily.answer claim.2 ⟨(), ()⟩)
  else none

/-- The composed run never queries an oracle: the provers run over the empty spec and there are no
challenges. -/
def noQueries : QueryImpl ([]ₒ + challengeSpec oracleRoles combined) Id where
  toFun
  | .inl e => e.elim
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, c⟩, _⟩ => c.elim

/-- Run the composed verifier on one input value and report the public Boolean, the prover's
private result, and the read-out of the accepted claim. -/
def observed (input : Nat) : Bool × Nat × Option (Nat × Nat) :=
  let obs := simulateQ noQueries (composite.run () (fun _ => input) (prover (spec := []ₒ) input))
  ((Generic.Transcript.path obs.1).1, obs.2.1,
    obs.2.2.bind (readClaim (Generic.Transcript.path obs.1)))

/-- Zero selects the unit statement and the input itself as the final oracle. -/
example : observed 0 = (true, 13, some (0, 0)) := rfl

/-- A nonzero input selects the input value as the statement and a pair as the final oracle,
which answers the pair's first component. -/
example : observed 7 = (false, 29, some (7, 7)) := rfl

/-- On the `false` branch the materialized final oracle is the pair of input copies, tagged
`false`. -/
example : (simulateQ noQueries (composite.run () (fun _ => 7) (prover (spec := []ₒ) 7))).2.2.map
    (fun claim => claim.2 ()) = some ⟨false, ((7, 7) : Nat × Nat)⟩ := rfl

/-- On the `true` branch the materialized final oracle is the input itself, tagged `true`. -/
example : (simulateQ noQueries (composite.run () (fun _ => 0) (prover (spec := []ₒ) 0))).2.2.map
    (fun claim => claim.2 ()) = some ⟨true, (0 : Nat)⟩ := rfl

/-- A claim whose tags disagree with the path is not read. -/
example : readClaim ⟨true, ⟨⟩⟩ (⟨false, (7 : Nat)⟩, fun _ => ⟨false, ((7, 7) : Nat × Nat)⟩) =
    none := rfl

/-- A prover that announces `false` for the zero input is rejected. -/
example : (simulateQ noQueries
    (composite.run () (fun _ => 0) (announcer (spec := []ₒ) false))).2.2.isNone = true := rfl

/-- A prover that announces `true` for a nonzero input is rejected. -/
example : (simulateQ noQueries
    (composite.run () (fun _ => 7) (announcer (spec := []ₒ) true))).2.2.isNone = true := rfl

run_cmd do
  unless observed 0 == (true, 13, some (0, 0)) do throwError "the true branch routes wrongly"
  unless observed 7 == (false, 29, some (7, 7)) do throwError "the false branch routes wrongly"

end Interactive.DependentRoutingTests
