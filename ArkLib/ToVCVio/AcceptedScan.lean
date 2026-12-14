/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.EvalDist.Monad.Branch
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan

/-!
# A first-accepted scan with key-dependent answers

`OracleComp.AcceptedScan.searchKeys ok keys` queries the keys `keys` of a random oracle in order
and returns the first key whose answer passes the test `ok`, together with that answer. The answer
type `spec.Range t` may depend on the key `t`, and the test may depend on the key too. When the
keys are distinct and none of them is in the cache, the scan finds no passing answer with
probability the product over the keys of the probability that a uniform answer fails
(`OracleComp.AcceptedScan.prEvent_searchKeys_eq_none`).

This file is staged for upstream VCVio, next to
`VCVio/OracleComp/QueryTracking/RandomOracle/AcceptedScan.lean`. Its `scanWithAnswer` scans a
random oracle with one answer type `Y` and one accepted set `Finset Y`. `searchKeys` generalizes
it to key-dependent answer types and tests. ArkLib deletes this file once the VCVio pin includes
the upstream version. The nonce search of Fiat–Shamir with grinding
(`ArkLib.Interactive.FiatShamir.Grind`) uses it.

## Main definitions

* `OracleComp.AcceptedScan.searchKeys`: query keys of a random oracle in order until an answer
  passes a test.

## Main statements

* `OracleComp.AcceptedScan.searchKeys_cons_run`: one step of the scan on a fresh key.
* `OracleComp.AcceptedScan.prEvent_searchKeys_eq_none`: on distinct fresh keys, the scan fails
  with the product of the per-key failure probabilities.
-/

@[expose] public section

open OracleSpec
open scoped ENNReal

namespace OracleComp.AcceptedScan

variable {δ : Type} {spec : OracleSpec.{0, 0} δ}

/-- Query the keys `keys` of a random oracle in order, and return the first key whose answer
passes `ok`, together with that answer. Return `none` when no answer passes. -/
def searchKeys (ok : ∀ t, spec.Range t → Bool) :
    List δ → OracleComp spec (Option ((t : δ) × spec.Range t))
  | [] => pure none
  | t :: ts => do
    let u ← liftM (spec.query t)
    if ok t u then pure (some ⟨t, u⟩) else searchKeys ok ts

variable [DecidableEq δ] [∀ t, SampleableType (spec.Range t)]

/-- One step of the scan on a fresh key: the random oracle draws a uniform answer `u`, caches
it, and the scan continues from the updated cache unless `u` passes. -/
theorem searchKeys_cons_run (ok : ∀ t, spec.Range t → Bool) (t : δ) (ts : List δ)
    (cache : spec.QueryCache) (ht : cache t = none) :
    (simulateQ spec.randomOracle (searchKeys ok (t :: ts))).run cache =
      ($ᵗ spec.Range t) >>= fun u =>
        (simulateQ spec.randomOracle
          (if ok t u then pure (some ⟨t, u⟩) else searchKeys ok ts)).run
            (cache.cacheQuery t u) := by
  simp [searchKeys, ht]

/-- **A scan over fresh keys.** If the keys are distinct and none of them is in the cache, the
scan finds no passing answer with probability the product over the keys of the probability that
a uniform answer fails `ok`. -/
theorem prEvent_searchKeys_eq_none (ok : ∀ t, spec.Range t → Bool) :
    ∀ (keys : List δ), keys.Nodup → ∀ (cache : spec.QueryCache), (∀ t ∈ keys, cache t = none) →
      Pr{let r ← (simulateQ spec.randomOracle (searchKeys ok keys)).run cache}[r.1 = none] =
        (keys.map fun t => Pr{let u ← $ᵗ spec.Range t}[ok t u = false]).prod
  | [], _, cache, _ => by simp [searchKeys]
  | t :: ts, hnd, cache, hc => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ t' ∈ ts, cache t' = none := fun t' ht' => hc t' (List.mem_cons_of_mem _ ht')
    have hnext (u : spec.Range t) : ∀ t' ∈ ts, (cache.cacheQuery t u) t' = none :=
      fun t' ht' => (QueryCache.cacheQuery_of_ne _ _ (ne_of_mem_of_not_mem ht' hnot)).trans
        (hrest t' ht')
    rw [searchKeys_cons_run ok t ts cache (hc t List.mem_cons_self), List.map_cons,
      List.prod_cons, ← prEvent_searchKeys_eq_none ok ts hnd' cache hrest]
    refine prEvent_bind_eq_mul_of_ite _ _ (fun u => ok t u = false) _ _ _ fun u => ?_
    cases hu : ok t u
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [prEvent_searchKeys_eq_none ok ts hnd' _ (hnext u),
        prEvent_searchKeys_eq_none ok ts hnd' cache hrest]
    · simp

end OracleComp.AcceptedScan
