/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.CachedChallenges
import ArkLib.Interactive.Security.OutcomeCache
import ArkLibTest.Interactive.Security.Implications

/-! Cached and fresh draws for the two-challenge verifier, and replay of two distinct answers. -/

open Interactive Interaction PFunctor FreeM OracleComp OracleSpec
open Interactive.ImplicationsTests Interactive.SecurityTests

namespace Interactive.CachedChallengeTests

private abbrev coins := challengeSpec plainRoles twoChallenges

private noncomputable local instance : DecidableEq (ChallengeNode plainRoles twoChallenges) :=
  Classical.decEq _

private local instance : ∀ q, SampleableType (coins q)
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType (Fin 4))
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType (Fin 4))
  | ⟨.inr ⟨_, .inr ⟨_, q⟩⟩, _⟩ => q.elim

example (world : StatefulOracle unifSpec counter) (stmt : Bool)
    (p : Generic.Prover plainRoles (unifSpec + counter) twoChallenges (fun _ => Unit))
    [MeasurableSpace (Outcome plainRoles twoChallenges (fun _ => Unit) (fun _ => Nat))] :
    𝒟[(world.prod (.cached coins)).experiment (twoVerifier.runWithCoins stmt p)] =
      𝒟[(world.prod (.fresh coins)).experiment (twoVerifier.runWithCoins stmt p)] :=
  twoVerifier.evalDist_experiment_cached_eq_fresh (ProverOut := fun _ => Unit) world stmt p
    (SubSpec.identity counter)

private abbrev first : ChallengeNode plainRoles twoChallenges := ⟨.inl (), rfl⟩

private abbrev second : ChallengeNode plainRoles twoChallenges := ⟨.inr ⟨(), .inl ()⟩, rfl⟩

private def transcript : Generic.Transcript plainRoles twoChallenges := ⟨(1 : Fin 4), (3 : Fin 4),
    ()⟩

private noncomputable def table : coins.QueryCache :=
  ((∅ : coins.QueryCache).cacheQuery first (1 : Fin 4)).cacheQuery second (3 : Fin 4)

example :
    (replayChallenges twoChallenges transcript.path coins.randomOracle).run table =
      pure ([⟨first, (1 : Fin 4)⟩, ⟨second, (3 : Fin 4)⟩], table) := by
  apply replayChallenges_cached transcript
  intro e he
  change e ∈ [⟨first, (1 : Fin 4)⟩, ⟨second, (3 : Fin 4)⟩] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact (QueryCache.cacheQuery_of_ne _ _ (show first ≠ second from fun h => by cases h)).trans
      (QueryCache.cacheQuery_self _ _ _)
  · exact QueryCache.cacheQuery_self _ _ _

private def counterWorld : StatefulOracle unifSpec counter := ⟨Nat, pure 0, tick⟩

private def observeBoth : Generic.Prover plainRoles (unifSpec + counter) twoChallenges (fun _ =>
    Unit) :=
  pure (fun _ => pure (fun _ => pure ()))

/-- Run the two-challenge verifier from an empty cache. Replaying from its final cache
returns the two recorded answers in order and preserves that cache. -/
example :
    let stage := (simulateQ (counterWorld.prod (.cached coins)).withImports.impl
      (twoVerifier.runWithCoins true observeBoth)).run ((0 : Nat), (∅ : coins.QueryCache))
    (stage >>= fun z => (replayChallenges twoChallenges z.1.1.path coins.randomOracle).run z.2.2) =
      (stage >>= fun z => pure ([⟨first, z.1.1.1⟩, ⟨second, z.1.1.2.1⟩], z.2.2)) := by
  dsimp only
  apply OracleComp.bind_congr_of_forall_mem_support
  intro z hz
  exact twoVerifier.replayChallenges_of_mem_support_runWithCoins
    counterWorld true observeBoth ((0 : Nat), (∅ : coins.QueryCache)) (SubSpec.identity counter) hz

end Interactive.CachedChallengeTests
