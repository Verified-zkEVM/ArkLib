/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Bounds
public import ArkLib.ToVCVio.RandomOracleLowerBound

/-!
# Stability of BCS opening checks

## Main statements

* `stable_of_queryFree` handles checks with zero query cost in any world.
* `stable_of_stateless` applies to every oracle scheme when the oracle has no mutable state.
* `stable_randomOracle` applies to every oracle scheme in a lazy random oracle from any cache.

## Implementation notes

Stability compares the marginal acceptance probability of a fixed check with and without
an earlier computation. In the random oracle proof, both executions use the same completion
of the cache. Under a fixed table the earlier queries cannot affect the check.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.
* VCVio, `OracleComp.QueryTracking.RandomOracle.DependentTable`

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- If each component check is query-free, the entire batch is stable even when earlier
computations can change the world arbitrarily. -/
theorem stable_of_queryFree (world : StatefulOracle unifSpec ambient) {b : OracleScheme ambient}
    (free : CheckBound b 0) : Stable world b := by
  intro st before cm c tr
  have hb := batch_bound b 0 free b.scheme.pp cm c tr
  rw [Nat.mul_zero, isQueryBoundP_true_iff, isTotalQueryBound_zero_iff] at hb
  obtain ⟨z, hz⟩ := hb
  dsimp only
  rw [hz, simulateQ_bind, simulateQ_pure, StateT.run'_bind', StateT.run'_pure']
  exact (OracleComp.EvalDistEq.bind_const _ (pure z : ProbComp _)).prEvent_eq _

/-- An implementation that ignores and preserves its state gives stable checks. Its
responses may still use fresh private randomness on every call. -/
theorem stable_of_liftTarget (world : StatefulOracle unifSpec ambient)
    (impl : QueryImpl ambient ProbComp)
    (h : world.impl = impl.liftTarget (StateT world.State ProbComp)) (b : OracleScheme ambient) :
    Stable world b := by
  intro st before cm c tr
  dsimp only
  rw [h, simulateQ_liftTarget, simulateQ_liftTarget, simulateQ_bind]
  simp only [StateT.run'_eq, StateT.run_liftM, Functor.map_map]
  rw [bind_assoc]
  exact (OracleComp.EvalDistEq.bind_const (simulateQ impl before) _).prEvent_eq _

/-- A stateless implementation, including any fixed function lifted to private coins,
preserves the acceptance probability of every oracle scheme. -/
theorem stable_of_stateless (impl : QueryImpl ambient ProbComp) (b : OracleScheme ambient) :
    Stable (.ofStateless impl) b :=
  stable_of_liftTarget _ impl rfl b

/-- In the lazy random oracle, the earlier computation only reveals entries of the same
random table. This holds at every cache, even with infinitely many possible keys. -/
theorem stable_randomOracle [DecidableEq ι] [∀ q, SampleableType (ambient q)]
    (cache : ambient.QueryCache) (b : OracleScheme ambient) :
    Stable (.ofHandler ambient.randomOracle cache) b := by
  intro st before cm c tr
  let check := ((b.scheme.fc.sequentialBatch.verifier c.1).verify (b.scheme.pp, cm, c.2) tr).run
  have same := evalDistEq_romImpl_of_forall_tables
    (liftComp (before >>= fun _ => check) (unifSpec + ambient))
    (liftComp check (unifSpec + ambient)) st (by
      intro table _
      rw [liftComp_bind, simulateQ_bind]
      exact OracleComp.EvalDistEq.bind_const _ _)
  simp only [romImpl, QueryImpl.simulateQ_add_liftComp_right] at same
  exact same.prEvent_eq (fun z => z.isSome)

end Interactive.BCS
