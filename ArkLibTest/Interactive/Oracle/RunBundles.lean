/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Composition

/-!
# The decision bundle of a completed run: distinct oracles and hidden coordinates

The bundle of a completed run consists of the input family and the oracle nodes on its path, with
data read from the full transcript. Same-signature oracles stay distinct, an unqueried coordinate
of a message is not observable, and a path through an uninhabited oracle node has no oracle
message. For an appended protocol whose suffix protocol spec is selected by a prefix message, the
appended run's bundle answers every component oracle as the two component runs do.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp

namespace Interactive.RunBundlesTests

/-- Only the first coordinate of a sent pair can be queried. -/
@[reducible] def interface : OracleInterface (Nat × Nat) where
  Query := Unit
  spec := fun _ => Nat
  answer m _ := m.1

/-- One scalar input oracle. -/
def inputs : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : PUnit => Nat) fun _ => OracleInterface.instDefault

/-- The input oracle holds 7. -/
def inputData : inputs.Data := fun _ => 7

/-- A prover message `Bool`, then two oracle sends of equal signature. -/
def tree : OracleProtocolSpec :=
  .liftBind (.message Bool) fun _ =>
    .liftBind (.oracle (Nat × Nat) interface) fun _ =>
      .liftBind (.oracle (Nat × Nat) interface) fun _ => .pure ⟨⟩

/-- A run whose messages carry a private second coordinate. -/
def path (hidden : Nat) : OracleTranscript tree :=
  ⟨true, (11, hidden), (19, hidden + 1), ⟨⟩⟩

/-- The decision bundle on the path of `path`. -/
abbrev pathData := pathBundle inputs tree ⟨true, ⟨⟩, ⟨⟩, ⟨⟩⟩

/-- Read the input, first sent and last sent oracles. -/
def readAll : OracleComp pathData.spec (Nat × Nat × Nat) := do
  let old : Nat ← liftM (pathData.spec.query (.inl ⟨⟨⟩, ()⟩))
  let first : Nat ← liftM (pathData.spec.query (.inr (.inl ())))
  let last : Nat ← liftM (pathData.spec.query (.inr (.inr (.inl ()))))
  return (old, first, last)

-- RunSourcesExample RS1, restated: the old-layer closing handler becomes the bundle of the
-- completed run, `pathBundle inputs tree path` answered from the input data and the oracle
-- messages
-- of the same transcript. The old-layer public `Bool` is a prover message, and the old-layer
-- behaviour-only input `fun _ => 7` is input data 7. Holds for every hidden value.
example (hidden : Nat) :
    simulateQ ((pathBundle inputs tree (Generic.Transcript.path (path hidden))).answer
      (inputData, oracleMessages tree (path hidden))) readAll = (7, 11, 19) := rfl

-- RunSourcesExample RS2, restated: the bundle handler of the run does not depend on the private
-- coordinate of either message.
example (hidden₁ hidden₂ : Nat) :
    (pathBundle inputs tree (Generic.Transcript.path (path hidden₁))).answer
      (inputData, oracleMessages tree (path hidden₁)) =
    (pathBundle inputs tree (Generic.Transcript.path (path hidden₂))).answer
      (inputData, oracleMessages tree (path hidden₂)) := by
  ext q : 1
  rcases q with _ | (_ | (_ | i))
  · rfl
  · rfl
  · rfl
  · exact i.elim

/-- An oracle node whose carrier is uninhabited. -/
def impossible : OracleProtocolSpec :=
  .liftBind (.oracle Empty OracleInterface.instDefault) fun _ => .pure ⟨⟩

-- RunSourcesExample RS3, restated: the path through an `Empty` oracle node and its oracle index
-- exist. The oracle message at that index does not, and no full transcript exists either.
example : IsEmpty (OracleMessage impossible ⟨⟨⟩, ⟨⟩⟩ (.inl ⟨⟩)) := by
  change IsEmpty Empty
  infer_instance

example : IsEmpty (OracleTranscript impossible) :=
  ⟨fun tr => tr.1.elim⟩

/-! ## Dependent append with distinguishable oracles

A prover message `Bool` selects the suffix protocol spec: one oracle send, or a `Unit` message
followed by two sends. The messages keep private coordinates, and all same-signature oracles stay
distinct. -/

/-- A prover message `Bool`, then one oracle send. -/
def firstTree : OracleProtocolSpec :=
  .liftBind (.message Bool) fun _ =>
    .liftBind (.oracle (Nat × Nat) interface) fun _ => .pure ⟨⟩

/-- The suffix protocol spec selected by the prefix message. -/
def secondTree : Path firstTree → OracleProtocolSpec
  | ⟨true, _⟩ => .liftBind (.oracle (Nat × Nat) interface) fun _ => .pure ⟨⟩
  | ⟨false, _⟩ => .liftBind (.message Unit) fun _ =>
      .liftBind (.oracle (Nat × Nat) interface) fun _ =>
        .liftBind (.oracle (Nat × Nat) interface) fun _ => .pure ⟨⟩

/-- The appended protocol. -/
abbrev combined := firstTree.append secondTree

/-- The prefix run. -/
def firstPath (branch : Bool) (hidden : Nat) : OracleTranscript firstTree :=
  ⟨branch, (11, hidden), ⟨⟩⟩

/-- The suffix run selected by the prefix message. -/
def secondPath (branch : Bool) (hidden : Nat) :
    OracleTranscript
      (secondTree (Generic.Transcript.path (firstPath branch hidden))) :=
  match branch with
  | true => ⟨(19, hidden + 1), ⟨⟩⟩
  | false => ⟨(), (23, hidden + 1), (29, hidden + 2), ⟨⟩⟩

/-- The appended run. -/
def combinedPath (branch : Bool) (hidden : Nat) : OracleTranscript combined :=
  Generic.Transcript.append firstTree secondTree (firstPath branch hidden)
    (secondPath branch hidden)

-- RunSourcesExample RS4: tree conversion is absent; the dependent appended protocol spec is
-- explicit.
/-- Appending preserves the one-send and two-send suffix protocol specs selected by the message. -/
example : combined = .liftBind (.message Bool) (fun branch =>
    .liftBind (.oracle (Nat × Nat) interface) (fun _ => match branch with
      | true => .liftBind (.oracle (Nat × Nat) interface) (fun _ => .pure ⟨⟩)
      | false => .liftBind (.message Unit) (fun _ =>
          .liftBind (.oracle (Nat × Nat) interface) (fun _ =>
            .liftBind (.oracle (Nat × Nat) interface) (fun _ => .pure ⟨⟩))))) := by
  apply congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message Bool))
  funext branch
  cases branch <;> rfl

-- RunSourcesExample RS7: the concrete transcript split keeps every sent and hidden coordinate.
/-- Splitting the appended transcript recovers both full component transcripts. -/
example (branch : Bool) (hidden : Nat) :
    Generic.Transcript.split firstTree secondTree (combinedPath branch hidden) =
      ⟨firstPath branch hidden, secondPath branch hidden⟩ :=
  Generic.Transcript.split_append firstTree secondTree (firstPath branch hidden)
    (secondPath branch hidden)

-- RunSourcesExample RS8, restated: splitting the projected appended path selects the same
-- dependent suffix as projecting the two component runs. This is `project_split` with the
-- concrete `PathAlong.split` of an appended run. Holds for every branch and hidden value.
example (branch : Bool) (hidden : Nat) :
    Path.split firstTree secondTree
      (Generic.Transcript.path (combinedPath branch hidden)) =
      ⟨Generic.Transcript.path (firstPath branch hidden),
        Generic.Transcript.path (secondPath branch hidden)⟩ := by
  rw [← project_split, combinedPath, Generic.Transcript.split_append]

/-- The component bundle: the input, the prefix oracles and the suffix oracles. -/
abbrev splitPathBundle (branch : Bool) (hidden : Nat) :=
  inputs.sum
    ((oracleMessageBundle firstTree (Generic.Transcript.path (firstPath branch hidden))).sum
      (oracleMessageBundle _ (Generic.Transcript.path (secondPath branch hidden))))

/-- The component data of the two runs. -/
def splitData (branch : Bool) (hidden : Nat) : (splitPathBundle branch hidden).Data :=
  (inputData, (oracleMessages firstTree (firstPath branch hidden),
    oracleMessages _ (secondPath branch hidden)))

/-- Query the input and each prefix and suffix oracle, in oracle order. -/
def readSplit (branch : Bool) (hidden : Nat) :
    OracleComp (splitPathBundle branch hidden).spec (List Nat) :=
  match branch with
  | true => do
    let old : Nat ← liftM ((splitPathBundle true hidden).spec.query (.inl ⟨⟨⟩, ()⟩))
    let first : Nat ← liftM ((splitPathBundle true hidden).spec.query (.inr (.inl (.inl ()))))
    let last : Nat ← liftM ((splitPathBundle true hidden).spec.query (.inr (.inr (.inl ()))))
    return [old, first, last]
  | false => do
    let old : Nat ← liftM ((splitPathBundle false hidden).spec.query (.inl ⟨⟨⟩, ()⟩))
    let first : Nat ← liftM ((splitPathBundle false hidden).spec.query (.inr (.inl (.inl ()))))
    let next : Nat ← liftM ((splitPathBundle false hidden).spec.query (.inr (.inr (.inl ()))))
    let last : Nat ←
      liftM ((splitPathBundle false hidden).spec.query (.inr (.inr (.inr (.inl ())))))
    return [old, first, next, last]

-- RunSourcesExample RS9, restated: the old-layer prefix-then-suffix closing becomes the component
-- bundle `inputs.sum ((oracleMessageBundle …).sum (oracleMessageBundle …))` with the
-- oracle messages of the two component runs. Both suffix protocol specs answer each oracle. Holds
-- for every hidden value.
/-- Closing the two component runs answers each queried oracle in the selected suffix protocol spec.
-/
theorem readSplit_split (branch : Bool) (hidden : Nat) :
    simulateQ ((splitPathBundle branch hidden).answer (splitData branch hidden))
      (readSplit branch hidden) = if branch then [7, 11, 19] else [7, 11, 23, 29] := by
  cases branch <;> rfl

/-- Route component queries into the appended run's bundle: the input stays, and the oracle
nodes go through `oracleMessageBundle_split`. -/
def splitRoute (branch : Bool) (hidden : Nat) :=
  (OracleMap.id inputs).par
    (oracleMessageBundle_split firstTree secondTree
      (Generic.Transcript.path (firstPath branch hidden))
      (Generic.Transcript.path (secondPath branch hidden)))

/-- The appended run's bundle and data. -/
abbrev combinedBundle (branch : Bool) (hidden : Nat) :=
  pathBundle inputs combined (Generic.Transcript.path (combinedPath branch hidden))

/-- The input data and oracle messages of the appended transcript. -/
def combinedData (branch : Bool) (hidden : Nat) : (combinedBundle branch hidden).Data :=
  (inputData, oracleMessages combined (combinedPath branch hidden))

/-- On this run, the appended path materializes exactly the routed component oracle messages. -/
theorem payloads_combined (branch : Bool) (hidden : Nat) :
    oracleMessages combined (combinedPath branch hidden) =
      (oracleMessageBundle_append firstTree secondTree
        (Generic.Transcript.path (firstPath branch hidden))
        (Generic.Transcript.path (secondPath branch hidden))).f
        (oracleMessages firstTree (firstPath branch hidden),
          oracleMessages _ (secondPath branch hidden)) :=
  eq_of_heq (Sigma.mk.inj (oracleMessages_append firstTree secondTree (firstPath branch hidden)
    (secondPath branch hidden))).2

-- RunSourcesExample RS10, restated: the old-layer append query lemma for closing handlers becomes
-- the
-- appended run's bundle answering the component program through `oracleMessageBundle_split`. The
-- proof uses the oracle map lemma (`OracleMap.simulate_eq`), the append lemma for oracle messages
-- (`oracleMessages_append`) and `oracleMessageBundle_split_append`, then RS9. Holds for every
-- branch and hidden value.
example (branch : Bool) (hidden : Nat) :
    simulateQ ((combinedBundle branch hidden).answer (combinedData branch hidden))
      (simulateQ (splitRoute branch hidden).impl (readSplit branch hidden)) =
      if branch then [7, 11, 19] else [7, 11, 23, 29] := by
  refine (OracleMap.simulate_eq (splitRoute branch hidden) (combinedData branch hidden)
    (readSplit branch hidden)).trans ((congrArg (fun x => simulateQ
      ((splitPathBundle branch hidden).answer x) (readSplit branch hidden))
      ?_).trans (readSplit_split branch hidden))
  refine Prod.ext rfl ?_
  exact (congrArg (oracleMessageBundle_split firstTree secondTree _ _).f
      (payloads_combined branch hidden)).trans
    (oracleMessageBundle_split_append firstTree secondTree _ _ _)

-- RunSourcesExample RS11, restated: in both suffix protocol specs, the appended run's bundle
-- handler does not depend on the private coordinates.
example (branch : Bool) (hidden₁ hidden₂ : Nat) :
    HEq ((combinedBundle branch hidden₁).answer (combinedData branch hidden₁))
      ((combinedBundle branch hidden₂).answer (combinedData branch hidden₂)) := by
  cases branch <;> apply heq_of_eq <;> ext q : 1
  · rcases q with _ | _ | _ | _ | i <;> rfl
  · rcases q with _ | _ | _ | i <;> rfl

/-! ## Receiver-selected protocol specs in the general two-party role assignment

The general role assignment permits a receiver move to select a suffix protocol spec. Ownership
comes from positions, without converting a separate role decoration. -/

/-- A receiver bit followed by one sender pair. -/
abbrev receiverPrefix : FreeM rolePoly0 Unit :=
  .liftBind (.receiver, Bool) fun _ =>
    .liftBind (.sender, Nat × Nat) fun _ => .pure ⟨⟩

/-- One sender pair, or a sender unit followed by two sender pairs. -/
abbrev receiverSuffix : Path receiverPrefix → FreeM rolePoly0 Unit
  | ⟨true, _, _⟩ => .liftBind (.sender, Nat × Nat) fun _ => .pure ⟨⟩
  | ⟨false, _, _⟩ => .liftBind (.sender, Unit) fun _ =>
      .liftBind (.sender, Nat × Nat) fun _ =>
        .liftBind (.sender, Nat × Nat) fun _ => .pure ⟨⟩

/-- The protocol whose receiver bit selects the suffix protocol spec. -/
abbrev receiverCombined := receiverPrefix.append receiverSuffix

-- RunSourcesExample RS5: the generic position append lemma preserves the owner at every node.
/-- Appended ownership is the ownership of the corresponding prefix or suffix position. -/
example (node : Node receiverCombined) :
    owner (PFunctor.Lens.id rolePoly) (node.position receiverCombined) =
      Sum.elim (fun n => owner (PFunctor.Lens.id rolePoly) (n.position receiverPrefix))
        (fun x => owner (PFunctor.Lens.id rolePoly) (x.2.position (receiverSuffix x.1)))
        (Node.appendEquiv receiverPrefix receiverSuffix node) := by
  rw [Node.position_appendEquiv]
  cases Node.appendEquiv receiverPrefix receiverSuffix node <;> rfl

/-- The first sender node in either receiver-selected suffix. -/
abbrev receiverSuffixRoot : (path : Path receiverPrefix) → Node (receiverSuffix path)
  | ⟨true, _, _⟩ => .inl ⟨⟩
  | ⟨false, _, _⟩ => .inl ⟨⟩

-- RunSourcesExample RS6: the root is receiver-owned and each suffix root is sender-owned.
/-- The appended root belongs to the receiver who chooses the bit. -/
example : owner (PFunctor.Lens.id rolePoly)
    (Node.position receiverCombined (.inl ⟨⟩)) = .receiver := rfl

/-- Both suffix roots belong to the sender, for every prefix pair and receiver bit. -/
example (branch : Bool) (message : Nat × Nat) :
    owner (PFunctor.Lens.id rolePoly)
      (Node.position receiverCombined (Node.appendJoin receiverPrefix receiverSuffix
        (.inr ⟨⟨branch, message, ⟨⟩⟩, receiverSuffixRoot ⟨branch, message, ⟨⟩⟩⟩))) = .sender := by
  cases branch <;> rfl

end Interactive.RunBundlesTests
