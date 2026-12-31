/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.LiftContext

/-!
# Oracle context lifting on a concrete verifier

The protocol draws a challenge `r : Bool`, then the prover sends an oracle `g : Bool → Bool`.
The inner verifier has one input oracle `f : Bool → Bool`. It queries `f true`, accepts with the
output statement `r` when the answer is `true`, and exports `g`.

The outer verifier has a tag `b : Bool` and two input oracles `F : Bool → Bool → Bool`. The lens
answers the inner input oracle by `x ↦ F b (!x)`, lifts the output statement to `xor b r`, and
exports `x ↦ F (!b) x && g x`. The tests check the lifted decision, the lifted output data and
one routed output query on a concrete path, and obtain soundness of the lifted verifier with
error `0` from `OracleVerifier.liftContext_nonAdaptiveSoundness`.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec
open scoped ENNReal

namespace Interactive.OracleLiftContextTests

/-- A challenge `r : Bool`, then an oracle message `g : Bool → Bool`. -/
@[instance_reducible] def protocolSpec : OracleProtocolSpec :=
  .liftBind (.challenge Bool) (fun _ =>
    .liftBind (.oracle (Bool → Bool) OracleInterface.instFunction) (fun _ => .pure ⟨⟩))

/-- The only path of the protocol spec. -/
abbrev path : Path protocolSpec := ⟨⟨⟩, ⟨⟩, ⟨⟩⟩

/-- The verifier's view of a run with challenge `r`. -/
def view (r : Bool) : ViewTranscript protocolSpec := ⟨r, ⟨⟩, ⟨⟩⟩

/-- One function `Bool → Bool`, queried pointwise. -/
@[instance_reducible] def fn : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : PUnit => Bool → Bool) fun _ => OracleInterface.instFunction

/-- Two functions `Bool → Bool`, indexed by `Bool` and queried pointwise. -/
@[instance_reducible] def fnPair : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Bool => Bool → Bool) fun _ => OracleInterface.instFunction

/-! ### The inner verifier -/

/-- Export the path's oracle message. -/
def messageOut (path' : Path protocolSpec) : OracleMap (pathBundle fn protocolSpec path') fn := by
  rcases path' with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  exact
    { f x _ := x.2.1
      impl.toFun q := liftM ((pathBundle fn protocolSpec path).spec.query (.inr (.inl q.2)))
      law _ _ := rfl }

/-- Query the input oracle at `true`, accept with the challenge on `true`, and export the
oracle message. -/
def innerVerifier : OracleVerifier protocolSpec Unit Bool fn fn where
  verify _ v := by
    rcases v with ⟨r, ⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp (pathBundle fn protocolSpec path).spec) Bool
    exact OptionT.mk do
      let a : Bool ← liftM ((pathBundle fn protocolSpec path).spec.query (.inl ⟨⟨⟩, true⟩))
      pure (if a then some r else none)
  outputMap _ v := messageOut v.path

/-! ### The lens -/

/-- Answer the inner input oracle by `x ↦ F b (!x)`. -/
def projOracle (b : Bool) : OracleMap fnPair fn where
  f F _ x := F b (!x)
  impl.toFun q := liftM (fnPair.spec.query ⟨b, !q.2⟩)
  law _ _ := rfl

/-- Export `x ↦ F (!b) x && g x` from the outer inputs `F` and the inner output `g`. -/
def liftOracle (b : Bool) :
    OracleMap (fnPair.sum fn) fn where
  f x _ y := x.1 (!b) y && x.2 ⟨⟩ y
  impl.toFun q := do
    let a : Bool ← liftM ((fnPair.sum fn).spec.query
      (.inl ⟨!b, q.2⟩))
    let c : Bool ← liftM ((fnPair.sum fn).spec.query
      (.inr ⟨⟨⟩, q.2⟩))
    pure (a && c)
  law _ _ := by
    simp only [simulateQ_bind]
    rfl

/-- Tag `b`: project the inner input oracle from `F b`, lift the output statement `r` to
`xor b r`, and build the output oracle from `F (!b)` and the inner output oracle. -/
def lens : OracleStatementLens protocolSpec Bool Unit Bool Bool fnPair fn fn fn where
  stmt := { proj _ := (), lift b _ r := xor b r }
  projOracle := projOracle
  liftOracle b _ := liftOracle b

/-- The lifted verifier. -/
def outerVerifier : OracleVerifier protocolSpec Bool Bool fnPair fn :=
  innerVerifier.liftContext lens

/-! ### A concrete run of the lifted verifier -/

/-- The outer input oracles: `F true = not` and `F false = id`. -/
def outerData : ∀ _ : Bool, Bool → Bool
  | true => not
  | false => id

/-- The oracle message `g = id`. -/
def message : (oracleMessageBundle protocolSpec path).Data := (id, ())

/-- With tag `true`, the inner input oracle is `x ↦ not (!x) = x`, so `f true = true` and the
lifted verifier accepts `xor true r`. -/
example (r : Bool) :
    outerVerifier.verifyWith true (view r) (outerData, message) = some (!r) := by
  cases r <;> rfl

/-- With tag `false`, the inner input oracle is `x ↦ id (!x)`, so `f true = false` and the lifted
verifier rejects. -/
example (r : Bool) :
    outerVerifier.verifyWith false (view r) (outerData, message) = none := by
  cases r <;> rfl

/-- With tag `true`, the output oracle is `x ↦ F false x && g x = x`. -/
example (r : Bool) :
    (outerVerifier.outputMap true (view r)).f (outerData, message) ⟨⟩ = id := by
  funext x
  cases x <;> rfl

/-- With tag `false`, the output oracle is `x ↦ F true x && g x = false`. -/
example (r : Bool) :
    (outerVerifier.outputMap false (view r)).f (outerData, message) ⟨⟩ = fun _ => false := by
  funext x
  cases x <;> rfl

/-- A routed query of the lifted output oracle at `true`, answered from the outer input data and
the oracle message, agrees with the materialized output oracle at `true` (the `OracleMap`
equation). -/
example (r : Bool) :
    simulateQ ((pathBundle fnPair protocolSpec path).answer (outerData, message))
        ((outerVerifier.outputMap true (view r)).impl ⟨⟨⟩, true⟩) =
      ((outerVerifier.outputMap true (view r)).f (outerData, message) ⟨⟩ true : Bool) := rfl

/-- The same routed query with tag `false` returns `F true true && g true = false`. -/
example (r : Bool) :
    simulateQ ((pathBundle fnPair protocolSpec path).answer (outerData, message))
        ((outerVerifier.outputMap false (view r)).impl ⟨⟨⟩, true⟩) = (false : Bool) := rfl

/-! ### Soundness through the transfer -/

/-- Inner inputs whose oracle answers `true` at `true`. -/
def innerInput : Set ((Unit × fn.Data) × Unit) := {x | x.1.2 ⟨⟩ true = true}

/-- Outer inputs whose oracle `F b` answers `true` at `false`. -/
def outerInput : Set ((Bool × fnPair.Data) × Unit) := {x | x.1.2 x.1.1 false = true}

/-- An output statement `Bool` with one output oracle `Bool → Bool`. -/
abbrev Output : Type := OracleVerifier.Output Bool fn

/-- Outputs whose output oracle answers `true` at `true`. -/
def outputRelation : Set (Output × Unit) := {x | x.1.2 ⟨⟩ true = true}

/-- The inner verifier never accepts an input whose oracle answers `false` at `true`. -/
theorem innerVerifier_nonAdaptiveSoundness
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocolSpec)) :
    innerVerifier.nonAdaptiveSoundnessWithOracle oracle innerInput.language
      outputRelation.language 0 := by
  rw [OracleVerifier.nonAdaptiveSoundness_iff]
  intro ProverOut stmt hlang prover
  let : MeasurableSpace (Outcome oracleRoles protocolSpec ProverOut Output) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete]
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun obs hobs => ?_)
  rintro ⟨t, ht, -⟩
  have hrun := StatefulOracle.support_experiment_subset oracle
    (innerVerifier.run stmt.1 stmt.2 prover) hobs
  obtain ⟨v, -, msgs, hv, -⟩ :=
    innerVerifier.compatible_of_mem_support_run _ _ prover hrun ht
  have hfalse : stmt.2 ⟨⟩ true = false := by
    simpa [innerInput, Set.mem_language_iff] using hlang
  rcases v with ⟨r, ⟨⟩, ⟨⟩⟩
  have hd : innerVerifier.verifyWith stmt.1 ⟨r, ⟨⟩, ⟨⟩⟩ (stmt.2, msgs) =
      if stmt.2 ⟨⟩ true then some r else none := rfl
  rw [hd, hfalse] at hv
  simp at hv

/-- The lens projects a false outer input to a false inner input, and a lifted output oracle
that answers `true` at `true` comes from an inner output oracle that does. -/
theorem lens_isSound :
    lens.toStatementLens.IsSound outerInput.language innerInput.language
      outputRelation.language outputRelation.language
      innerVerifier.Compatible where
  proj_sound _ hlang hmem := by
    obtain ⟨w, hw⟩ := (Set.mem_language_iff _ _).mp hmem
    exact hlang ((Set.mem_language_iff _ _).mpr ⟨w, hw⟩)
  lift_sound _ _ _ _ _ hmem := by
    obtain ⟨w, hw⟩ := (Set.mem_language_iff _ _).mp hmem
    exact (Set.mem_language_iff _ _).mpr ⟨w, (Bool.and_eq_true _ _).mp hw |>.2⟩

/-- Soundness with error `0` of the lifted verifier, from the inner one. -/
theorem outerVerifier_nonAdaptiveSoundness
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocolSpec)) :
    outerVerifier.nonAdaptiveSoundnessWithOracle oracle outerInput.language
      outputRelation.language 0 :=
  OracleVerifier.liftContext_nonAdaptiveSoundness lens innerVerifier oracle lens_isSound
    (innerVerifier_nonAdaptiveSoundness oracle)

end Interactive.OracleLiftContextTests
