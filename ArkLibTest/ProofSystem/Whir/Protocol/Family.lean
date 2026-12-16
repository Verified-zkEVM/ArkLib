/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol

/-!
# WHIR levels built by `withFamily`

Tests of `LevelSpec.withFamily` from `ArkLib.ProofSystem.Whir.Protocol.Level`. The one-point
level has two claims. `withFamily` at the count two gives it the schedule of two independent
coefficients and exact batching.

* The level has arity two, and the honest run draws a seed of two coordinates.
* The verifier accepts the honest run, and a false claim fails the terminal check.
* The same level with arity three fails the arity check that the certificate of `withFamily`
  guarantees.

## References

* `ArkLibTest.ProofSystem.Whir.Protocol` supplies the one-point instance.
-/

namespace WhirProtocolTest.OnePoint.Family

open Whir Interactive Interactive.Choreo Interaction OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The one-point level at the fixed count two, built by `withFamily` from the schedules of
independent coefficients. -/
abbrev familyLevel : LevelSpec F17 1 0 code code :=
  (level.withFamily (Ch := fun t => Fin t → F17) (BatchSchedule.independent F17) 2
    (fun _ => rfl)).val

/-- The same level with arity three. Its two claims do not fit. -/
abbrev wrongLevel : LevelSpec F17 1 0 code code :=
  { familyLevel with
    BatchChal := Fin 3 → F17, arity := 3, batch := BatchSchedule.independent F17 3,
    batchMode := .exact, fintypeBatchChal := inferInstance }

/-- The one-point instance with the level `L`. -/
abbrev withLevel (L : LevelSpec F17 1 0 code code) : WhirSpec F17 D 1 code :=
  { config with levels := .cons L (.nil code) }

/-- The draws of the fixed-count level. Instance search does not unfold `withFamily`. This
instance names the challenge types by hand. -/
instance : HasUniformChallenges (whirLevelsSpec (withLevel familyLevel).levels) := by
  let : SampleableType familyLevel.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType familyLevel.R.Chal := inferInstanceAs (SampleableType F17)
  let : SampleableType familyLevel.OodChal := inferInstanceAs (SampleableType F17)
  let : SampleableType familyLevel.PosChal := inferInstanceAs (SampleableType Unit)
  let : SampleableType familyLevel.BatchChal := inferInstanceAs (SampleableType (Fin 2 → F17))
  exact inferInstanceAs (HasUniformChallenges
    (PFunctor.FreeM.append (levelSpec familyLevel) fun _ => OracleProtocolSpec.done))

/-- The draws of the level with arity three. -/
instance : HasUniformChallenges (whirLevelsSpec (withLevel wrongLevel).levels) := by
  let : SampleableType wrongLevel.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType wrongLevel.R.Chal := inferInstanceAs (SampleableType F17)
  let : SampleableType wrongLevel.OodChal := inferInstanceAs (SampleableType F17)
  let : SampleableType wrongLevel.PosChal := inferInstanceAs (SampleableType Unit)
  let : SampleableType wrongLevel.BatchChal := inferInstanceAs (SampleableType (Fin 3 → F17))
  exact inferInstanceAs (HasUniformChallenges
    (PFunctor.FreeM.append (levelSpec wrongLevel) fun _ => OracleProtocolSpec.done))

/-- The honest run of the one-point instance with the level `L` on the claim `cl`. -/
def run (L : LevelSpec F17 1 0 code code)
    [HasUniformChallenges (whirLevelsSpec (withLevel L).levels)] (cl : LinearClaim F17 (1 + 0)) :=
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec (withLevel L))) Id :=
    ⟨fun c => simulateQ verifierCoins17 (uniformDraw (whirSpec (withLevel L)) c)⟩
  simulateQ (coins17 + draw)
    ((Choreo.oracleReduction (whir (withLevel L))).runOutcome cl word message)

/-- The names of the checks that fail when the verifier replays the honest run on `cl`. -/
def failed (L : LevelSpec F17 1 0 code code)
    [HasUniformChallenges (whirLevelsSpec (withLevel L).levels)] (cl : LinearClaim F17 (1 + 0)) :
    List String :=
  (((whir (withLevel L) cl).eval word (run L cl).1).1.filter (!·.holds)).map (·.name)

/-- The claim `claim` with a wrong value. -/
def bad : LinearClaim F17 (1 + 0) := ⟨claim.weight, claim.value + 1⟩

-- The fixed-count level has arity two and draws a seed of two coordinates. The verifier accepts
-- the honest run. A false claim fails the terminal check and the verifier rejects it.
/-- info: (2, [1, 1], [], true, ["direct sum"], false) -/
#guard_msgs in
#eval
  let seed : Fin 2 → F17 := (run familyLevel claim).1.2.2.2.2.2.1
  (familyLevel.arity, List.ofFn seed, failed familyLevel claim,
    (run familyLevel claim).2.2.isSome, failed familyLevel bad, (run familyLevel bad).2.2.isSome)

-- With arity three, the two claims fail the exact arity check and the verifier rejects.
/-- info: (["batch arity"], false) -/
#guard_msgs in
#eval (failed wrongLevel claim, (run wrongLevel claim).2.2.isSome)

end WhirProtocolTest.OnePoint.Family
