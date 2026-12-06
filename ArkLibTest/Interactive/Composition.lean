/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Composition
import ArkLibTest.Interactive.Oracle

/-! Terminal rejection never prevents the suffix interaction or its leaf effects. Composed oracle
decisions route suffix queries as materialized execution answers them. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens OracleComp

namespace Interactive.CompositionTests

abbrev done : Protocol := .pure ⟨⟩
abbrev ambient : OracleSpec Nat := Nat →ₒ PUnit

def firstProver : Generic.Prover plainRoles ambient done (fun _ => PUnit) := do
  liftM (ambient.query 0)
  pure ⟨⟩

def suffix : Generic.Prover plainRoles ambient done (fun _ => PUnit) := do
  liftM (ambient.query 2)
  pure ⟨⟩

def composed : Generic.Prover plainRoles ambient (done.append (fun _ => done)) (fun _ => PUnit) :=
  Generic.Prover.append firstProver (fun _ _ => do
    liftM (ambient.query 1)
    pure suffix)

/-- A verifier that queries the ambient oracle at `3` and then rejects. -/
def reject : Verifier ambient done Unit (fun _ => Unit) where
  decide _ _ _ := OptionT.mk do
    liftM (ambient.query 3)
    pure none

/-- A verifier that queries the ambient oracle at `4` and then accepts. -/
def accept : Verifier ambient done Unit (fun _ => Unit) where
  decide _ _ _ := do
    liftM (ambient.query 4)
    pure ()

def traceHandler : QueryImpl (ambient + challengeSpec plainRoles (done.append (fun _ => done)))
    (StateM (List Nat)) where
  toFun
  | .inl n => do
    modify (· ++ [n])
    pure ⟨⟩
  | .inr c => c.val.elim

run_cmd do
  let (obs, trace) := (simulateQ traceHandler
    ((reject.append (fun _ => accept)).run () composed)).run []
  unless trace == [0, 1, 2, 3] do
    throwError "suffix or terminal effects were skipped or reordered: {trace}"
  unless obs.2.2 == none do throwError "prefix rejection was lost"

open Interactive.OracleTests

/-- A suffix computes a virtual output from an embedded prefix oracle. -/
def virtualSuffix : OracleVerifier emptySpec0 emptyTree Nat (fun _ => Unit) functions
    (fun _ => functions) where
  decide _ _ _ := pure ()
  outputMap _ _ _ := doubled.comp (OracleMap.fst _ _)

def compatible : OracleVerifier.OutputCompatibility queryDecision (fun _ => virtualSuffix) where
  outputMap stmt path v :=
    (virtualSuffix.outputMap 0 (Path.split tree (fun _ => emptyTree) path).2
      (View.split tree (fun _ => emptyTree) path v).2).comp
      (OracleVerifier.suffixRoute queryDecision stmt path v)
  agrees _ _ _ _ _ _ := rfl

def combined := queryDecision.append (fun _ => virtualSuffix) compatible

/-- The prover sends the function `n ↦ n + 5` and finishes. -/
def oracleProver : Generic.Prover oracleRoles emptySpec0
    (tree.append (fun _ => emptyTree)) (fun _ => PUnit) :=
  pure ⟨fun n => n + 5, pure ⟨⟩⟩

def oracleHandler : QueryImpl
    (emptySpec0 + challengeSpec oracleRoles (tree.append (fun _ => emptyTree))) Id where
  toFun
  | .inl i => i.elim
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, i⟩, _⟩ => i.elim

run_cmd do
  let obs := simulateQ oracleHandler (combined.run () (fun i => i.elim) oracleProver)
  match obs.2.2 with
  | none => throwError "composed oracle decision rejected"
  | some (_, data) =>
    unless data ⟨⟩ 3 == 16 do throwError "composed virtual output disagrees with routing"

/-! Routing a suffix decision through both its input oracle and its own message oracle. -/

/-- Ambient queries carry a label, which the trace handler records. -/
abbrev labels : OracleSpec Nat := Nat →ₒ Nat

abbrev twoStages : OracleProtocol := tree.append (fun _ => tree)

/-- The prefix output is either its own message or a virtual oracle computed from it. -/
abbrev PrefixOutput :=
  (path : Path tree) → OracleMap (pathBundle emptyFamily tree path) functions

def embeddedOutput : PrefixOutput := fun path =>
  { f := fun x _ => x.2.1
    impl := ⟨fun q => liftM ((pathBundle emptyFamily tree path).spec.query (.inr (.inl q.2)))⟩
    law := fun _ _ => rfl }

def virtualOutput : PrefixOutput := fun path => doubled.comp (embeddedOutput path)

/-- The prefix records label 10, then evaluates its message at 3. -/
def routedPrefix (out : PrefixOutput) :
    OracleVerifier labels tree Unit (fun _ => Nat) emptyFamily (fun _ => functions) where
  decide _ path _ := by
    rcases path with ⟨⟨⟩, ⟨⟩⟩
    exact do
      let _ ← liftM ((labels + (pathBundle emptyFamily tree ⟨⟨⟩, ⟨⟩⟩).spec).query
        (.inl 10))
      let n : Nat ← pathLift labels emptyFamily (protocol := tree) ⟨⟨⟩, ⟨⟩⟩ (.inl (3 : Nat))
      pure n
  outputMap _ path _ := out path

/-- The suffix records 20, evaluates its input oracle and its own message at 1, then records 30. -/
def routedSuffix :
    OracleVerifier labels tree Nat (fun _ => Nat × Nat × Nat) functions (fun _ => functions) where
  decide mid path _ := by
    rcases path with ⟨⟨⟩, ⟨⟩⟩
    exact do
      let _ ← liftM ((labels + (pathBundle functions tree ⟨⟨⟩, ⟨⟩⟩).spec).query
        (.inl 20))
      let input : Nat ← liftM
        ((labels + (pathBundle functions tree ⟨⟨⟩, ⟨⟩⟩).spec).query
          (.inr (.inl ⟨⟨⟩, (1 : Nat)⟩)))
      let message : Nat ← pathLift labels functions (protocol := tree) ⟨⟨⟩, ⟨⟩⟩ (.inl (1 : Nat))
      let _ ← liftM ((labels + (pathBundle functions tree ⟨⟨⟩, ⟨⟩⟩).spec).query
        (.inl 30))
      pure (mid, input, message)
  outputMap _ path _ :=
    { f := fun x _ => x.2.1
      impl := ⟨fun q => liftM ((pathBundle functions tree path).spec.query (.inr (.inl q.2)))⟩
      law := fun _ _ => rfl }

/-- The suffix output map ignores the intermediate statement. -/
def routedCompatible (out : PrefixOutput) :
    OracleVerifier.OutputCompatibility (routedPrefix out) (fun _ => routedSuffix) where
  outputMap stmt path v :=
    (routedSuffix.outputMap 0 (Path.split tree (fun _ => tree) path).2
      (View.split tree (fun _ => tree) path v).2).comp
      (OracleVerifier.suffixRoute (routedPrefix out) stmt path v)
  agrees _ _ _ _ _ _ := rfl

def routed (out : PrefixOutput) :=
  (routedPrefix out).append (fun _ => routedSuffix) (routedCompatible out)

def firstMessage : Generic.Transcript oracleRoles tree := ⟨fun n => n + 5, ⟨⟩⟩
def secondMessage : Generic.Transcript oracleRoles tree := ⟨fun n => 7 * n, ⟨⟩⟩

def twoStageProver : Generic.Prover oracleRoles labels twoStages (fun _ => PUnit) :=
  pure ⟨firstMessage.1, pure ⟨secondMessage.1, pure ⟨⟩⟩⟩

def labelHandler : QueryImpl labels (StateM (List Nat)) where
  toFun n := do
    modify (· ++ [n])
    pure n

def twoStageHandler : QueryImpl (labels + challengeSpec oracleRoles twoStages)
    (StateM (List Nat)) where
  toFun
  | .inl n => labelHandler n
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- Decide each stage separately on materialized data: the prefix on its own payload, the suffix
on the prefix's materialized output and its own payload. -/
def materialized (out : PrefixOutput) : OracleComp labels (Option (Nat × Nat × Nat)) := do
  let prefixData : (pathBundle emptyFamily tree _).Data :=
    (fun i => i.elim, oracleMessages tree firstMessage)
  let mid ← (routedPrefix out).decideWith () _ (toView tree firstMessage) prefixData
  match mid with
  | none => pure none
  | some mid =>
    let middleData := ((routedPrefix out).outputMap () _ (toView tree firstMessage)).f prefixData
    routedSuffix.decideWith mid _ (toView tree secondMessage)
      (middleData, oracleMessages tree secondMessage)

def checkRouting (out : PrefixOutput) (input : Nat) : Lean.Elab.Command.CommandElabM Unit := do
  let (obs, trace) := (simulateQ twoStageHandler
    ((routed out).run () (fun i => i.elim) twoStageProver)).run []
  let (expected, expectedTrace) := (simulateQ labelHandler (materialized out)).run []
  unless trace == [10, 20, 30] && expectedTrace == trace do
    throwError "routed ambient queries were reordered: {trace} versus {expectedTrace}"
  match obs.2.2, expected with
  | some (verdict, data), some materializedVerdict =>
    unless verdict == (8, input, 7) && materializedVerdict == verdict do
      throwError "routing disagrees with materialized execution: {verdict}"
    unless data ⟨⟩ 3 == 21 do throwError "the composite output is not the suffix message"
  | _, _ => throwError "a routed or materialized decision rejected"

run_cmd checkRouting embeddedOutput 6
run_cmd checkRouting virtualOutput 12

/-- The prefix accepts only `false` and never consults the ambient oracle. -/
def deterministicPrefix : OracleVerifier (Unit →ₒ Bool) emptyTree Unit (fun _ => Bool)
    emptyFamily (fun _ => emptyFamily) where
  decide _ _ _ := pure false
  outputMap := ambientPrefix.outputMap

/-- Only the statement the prefix can accept constrains the composite output map. -/
def deterministicCompatible :
    OracleVerifier.OutputCompatibility deterministicPrefix (fun _ => constantSuffix) :=
  .ofStatement _ _ (fun _ _ _ => false) fun _ _ _ _ t h => by
    simpa [OracleVerifier.decideWith, deterministicPrefix] using h

def deterministicAppend :=
  deterministicPrefix.append (fun _ => constantSuffix) deterministicCompatible

def unitProver : Generic.Prover oracleRoles (Unit →ₒ Bool) (emptyTree.append (fun _ => emptyTree))
    (fun _ => PUnit) := pure ⟨⟩

def bitHandler : QueryImpl
    ((Unit →ₒ Bool) + challengeSpec oracleRoles (emptyTree.append (fun _ => emptyTree))) Id where
  toFun
  | .inl _ => true
  | .inr ⟨n, _⟩ => n.elim

run_cmd do
  let obs := simulateQ bitHandler
    (deterministicAppend.run () (fun i => i.elim) unitProver)
  match obs.2.2 with
  | none => throwError "the deterministic composition rejected"
  | some (_, data) =>
    unless data ⟨⟩ 0 == 0 do throwError "the composite output ignores the accepted prefix"

/-- A prefix bit read from the ambient oracle can be either value, so no certificate exists. -/
example : ¬ Nonempty
    (OracleVerifier.OutputCompatibility ambientPrefix (fun _ => constantSuffix)) := by
  rintro ⟨c⟩
  let path : Path (emptyTree.append (fun _ => emptyTree)) := ⟨⟩
  let v : View (emptyTree.append (fun _ => emptyTree)) path := ⟨⟨⟩, rfl⟩
  have reach : ∀ bit, some bit ∈ support (ambientPrefix.decideWith ()
      (Path.split emptyTree (fun _ => emptyTree) path).1
      (View.split emptyTree (fun _ => emptyTree) path v).1
      ((OracleVerifier.prefixRoute (inputOracles := emptyFamily) path).f emptyData)) := by
    intro bit
    change some bit ∈ support (simulateQ _
      ((liftM (((Unit →ₒ Bool) + emptyBundle.spec).query (.inl ())) :
        OptionT (OracleComp ((Unit →ₒ Bool) + emptyBundle.spec)) Bool).run))
    simp
  have h₀ := congrFun (congrFun (c.agrees () path v emptyData false (reach false)) PUnit.unit) 0
  have h₁ := congrFun (congrFun (c.agrees () path v emptyData true (reach true)) PUnit.unit) 0
  change (c.outputMap () path v).f emptyData PUnit.unit 0 = 0 at h₀
  change (c.outputMap () path v).f emptyData PUnit.unit 0 = 1 at h₁
  exact Nat.zero_ne_one (h₀.symm.trans h₁)

/-- Draw splitting recovers prefix draws without any monad structure, at unequal universes. -/
example {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly) {m : Type → Type 1}
    (protocol₁ : FreeM P PUnit) (protocol₂ : Path protocol₁ → FreeM P PUnit)
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c))
    (draw₂ : (path' : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path')) → m
      (challengeSpec roles (protocol₂ path') c)) :
    prefixDraw roles protocol₁ protocol₂ (combineDraw roles protocol₁ protocol₂ draw₁ draw₂)
      = draw₁ :=
  prefixDraw_combineDraw roles protocol₁ protocol₂ draw₁ draw₂

/-- Draw splitting recovers each path-dependent suffix at unequal universes. -/
example {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly) {m : Type → Type 1}
    (protocol₁ : FreeM P PUnit) (protocol₂ : Path protocol₁ → FreeM P PUnit)
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c))
    (draw₂ : (path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) → m
      (challengeSpec roles (protocol₂ path) c)) :
    suffixDraw roles protocol₁ protocol₂ (combineDraw roles protocol₁ protocol₂ draw₁ draw₂)
      = draw₂ :=
  suffixDraw_combineDraw roles protocol₁ protocol₂ draw₁ draw₂

/-- Combining split draws recovers the original family at unequal universes. -/
example {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly) {m : Type → Type 1}
    (protocol₁ : FreeM P PUnit) (protocol₂ : Path protocol₁ → FreeM P PUnit)
    (draw : (c : ChallengeNode roles (protocol₁.append protocol₂)) → m (challengeSpec roles
      (protocol₁.append protocol₂) c)) :
    combineDraw roles protocol₁ protocol₂ (prefixDraw roles protocol₁ protocol₂ draw)
      (suffixDraw roles protocol₁ protocol₂ draw) = draw :=
  combineDraw_prefixDraw_suffixDraw roles protocol₁ protocol₂ draw

end Interactive.CompositionTests

run_cmd do
  for decl in [``Interactive.appendSampler_eq, ``Interactive.appendOracleSampler_eq,
      ``Interactive.prefixDraw_combineDraw, ``Interactive.suffixDraw_combineDraw,
      ``Interactive.combineDraw_prefixDraw_suffixDraw,
      ``Interactive.run_appendSampler, ``Interactive.run_splitSampler,
      ``Interactive.OracleVerifier.append,
      ``Interactive.OracleVerifier.append_decideWith,
      ``Interactive.OracleMap.simulate_withAmbient] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
