/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.StateRestoration

/-! # State restoration with adaptive choice of context -/

@[expose] public section

namespace Interactive.WitnessContext.Adaptive

open PFunctor FreeM Oracle OracleSpec OracleComp

variable {C : Type} (S : C → Type) (tree : C → Protocol)

/-- The chooser returns a context and a statement in that context. -/
abbrev Instance := (c : C) × S c

/-- A challenge key identifies the entire chosen input and a challenge node in its tree. -/
abbrev Key := (x : Instance S) × ChallengeNode plainRoles (tree x.1)

/-- The answer type is the challenge type at the key's node. -/
abbrev KeyAnswer : OracleSpec (Key S tree) :=
  fun k => challengeSpec plainRoles (tree k.1.1) k.2

variable {T : EndCtx tree → Type} (O : CtxRelation (EndCtx tree) T)

/-- The submitted path and witness are indexed by the chosen input context. -/
abbrev Submission := (x : Instance S) × (p : Path (tree x.1)) × O.Witness ⟨x.1, p⟩

/-- The chosen input tags its outcome and optional extracted witness. -/
abbrev Joint {X : Type} (OutcomeAt WitIn : X → Type) :=
  (x : X) × OutcomeAt x × Option (WitIn x)

/-- Bind the chooser, verifier and extractor in a common oracle program. -/
def runStages {X : Type} {ι : Type} {spec : OracleSpec ι} {Payload OutcomeAt WitIn : X → Type}
    (choose : OracleComp spec ((x : X) × Payload x))
    (verify : ∀ x, Payload x → OracleComp spec (OutcomeAt x))
    (extract : ∀ x, OutcomeAt x → OracleComp spec (Option (WitIn x))) :
    OracleComp spec (Joint OutcomeAt WitIn) := do
  let ⟨x, payload⟩ ← choose
  let obs ← verify x payload
  return ⟨x, obs, ← extract x obs⟩

variable {ι : Type} {ambient : OracleSpec ι}

local notation "World" => unifSpec + (ambient + KeyAnswer S tree)

/-- A completed outcome in the chosen context, including both public query logs. -/
structure OutcomeAt (x : Instance S) where
  /-- The path submitted before completion. -/
  path : Path (tree x.1)
  /-- The view completed from the shared cache. -/
  view : PlainView (tree x.1) path
  /-- The prover's submitted witness. -/
  witness : O.Witness ⟨x.1, path⟩
  /-- The verifier's optional verdict. -/
  verdict : Option (T ⟨x.1, path⟩)
  /-- The chooser's public queries before submission. -/
  proverLog : QueryLog (ambient + KeyAnswer S tree)
  /-- The verifier's ambient queries. -/
  verifierLog : QueryLog ambient

/-- Query a node using the entire tagged input as part of the key. -/
def draw (x : Instance S) (q : ChallengeNode plainRoles (tree x.1)) :
    OracleComp World (challengeSpec plainRoles (tree x.1) q) :=
  liftM ((World).query (.inr (.inr ⟨x, q⟩)))

/-- Run the dependent SR experiment with one cache for choice, completion and extraction. -/
def extractionGame (V : (c : C) → Verifier ambient (tree c) (S c) (fun p => T ⟨c, p⟩))
    {A : C → Type}
    (E : ∀ x, OutcomeAt S tree O (ambient := ambient) x → OracleComp World (Option (A x.1)))
    (adv : OracleComp World (Submission S tree O)) :
    OracleComp World (Joint (OutcomeAt S tree O (ambient := ambient)) (fun x => A x.1)) :=
  runStages (Payload := fun x : Instance S =>
      ((p : Path (tree x.1)) × O.Witness ⟨x.1, p⟩) × QueryLog (ambient + KeyAnswer S tree))
    ((fun z => ⟨z.1.1, (z.1.2, z.2.publicQueries)⟩) <$> adv.withQueryLog)
    (fun x ⟨⟨p, w⟩, queries⟩ => do
      let view ← completeWith (tree x.1) p (draw S tree x)
      let ⟨verdict, verifyLog⟩ ← simulateQ QueryImpl.verifierWithCoins
        ((V x.1).decide x.2 p view).run.withQueryLog
      return ⟨p, view, w, verdict, queries, verifyLog⟩)
    (fun x obs => if obs.verdict.isSome then E x obs else pure none)

section Fixed

variable {X A : Type} {s : Protocol} {U : Path s → Type}
  (R : CtxRelation (Path s) U) (V : Verifier ambient s X U)
  (E : SRExtractor ambient X s (fun _ => A) (SRSubmitted R))
  (adv : SRProver ambient X s (SRSubmitted R))

local notation "FixedWorld" => unifSpec + (ambient + keyedChallengeSpec X s)
local notation "FixedOutcome" => SROutcome ambient X s (SRSubmitted R) U

/-- Insert the fixed-tree game into the dependent sequencing interface. -/
def fixedEmbedding : OracleComp FixedWorld
    (Joint (fun _ : X => FixedOutcome) (fun _ => A)) :=
  runStages
    (Payload := fun _ : X => ((p : Path s) × R.Witness p) ×
      QueryLog (ambient + keyedChallengeSpec X s))
    (OutcomeAt := fun _ : X => FixedOutcome)
    ((fun z => ⟨z.1.1, z.1.2, z.2.publicQueries⟩) <$> adv.withQueryLog)
    (fun x ⟨⟨p, w⟩, queries⟩ => do
      let view ← simulateQ QueryImpl.challengeWithCoins (complete x p)
      let ⟨verdict, verifyLog⟩ ← simulateQ QueryImpl.verifierWithCoins
        (V.decide x p view).run.withQueryLog
      return ⟨x, p, view, w, verdict, queries, verifyLog⟩)
    (fun _ obs => obs.extractWith (outputRelation := R.toFamily)
      (fun _ _ _ _ w => some w) (fun _ _ _ w => w) E)

/-- Tagging the fixed-tree stages preserves the joint distribution, including extraction. -/
theorem fixedEmbedding_experiment
    (world : StatefulOracle unifSpec (ambient + keyedChallengeSpec X s)) :
    world.experiment (fixedEmbedding R V E adv) =
      world.experiment (WitnessContext.srExtractionGame R V E adv) := by
  congr 1
  simp [fixedEmbedding, runStages, WitnessContext.srExtractionGame, Interactive.srExtractionGame,
    srGame, map_eq_bind_pure_comp, bind_assoc]

end Fixed
end Interactive.WitnessContext.Adaptive
