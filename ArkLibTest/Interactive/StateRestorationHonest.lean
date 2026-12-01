/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.StateRestoration.Honest

/-! Acceptance examples for an honest prover that echoes its challenge. -/

namespace Interactive.Tests.PlainSRHonest

open PFunctor FreeM OracleSpec OracleComp

private abbrev echo : Protocol := .challenge Bool (.message Bool fun _ => .done)

private def root : ChallengeNode plainSig echo := ⟨.inl ⟨⟩, rfl⟩

private theorem eq_root (q : ChallengeNode plainSig echo) : q = root := by
  apply Subtype.ext
  obtain ⟨node, h⟩ := q
  rcases node with ⟨⟩ | ⟨⟨⟩, node⟩
  · rfl
  · rcases node with ⟨⟩ | ⟨_, node⟩
    · contradiction
    · nomatch node

private instance : DecidableEq (ChallengeNode plainSig echo) :=
  fun q q' => isTrue ((eq_root q).trans (eq_root q').symm)

private instance (q : ChallengeNode plainSig echo) :
    SampleableType (challengeSpec plainSig echo q) := by
  rw [eq_root q]
  exact (inferInstance : SampleableType Bool)

private def world : StatefulOracle emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private def prover : Prover plainSig (unifSpec + emptySpec) echo (fun _ => Bool) :=
  pure fun challenge => pure ⟨challenge, pure challenge⟩

private def verifier : Readable.Verifier emptySpec echo Bool (fun _ => Bool) where
  decide stmt tr := if tr.1 = tr.2.1 then pure stmt else failure

/-- Replaying the messages before verification gives the same result as the interactive run. -/
example :
    SROutcome.toOutcome <$> experiment (world.prod (.cached _))
      (srGame verifier.toVerifier
        (SRProver.ofProver (Out := fun _ _ => Bool) true prover)) =
      (Sigma.mk true) <$> experiment (world.prod (.cached _))
        (verifier.toVerifier.runWithCoins true prover) := by
  have agreement := verifier.toVerifier.experiment_srGame_ofProver
    (Out := fun _ _ => Bool) world true prover
  exact agreement

private def transcript : Transcript plainSig echo := ⟨true, true, ()⟩

private def cache : (keyedChallengeSpec Bool echo).QueryCache :=
  (∅ : (keyedChallengeSpec Bool echo).QueryCache).cacheQuery (true, root) true

/-- Completion reuses the cached challenge and preserves the table. -/
example :
    (simulateQ (keyedChallengeSpec Bool echo).randomOracle
      (complete true transcript.path)).run cache =
      pure (toPlainView echo transcript, cache) := by
  apply complete_cached
  intro entry h
  change entry ∈ [⟨root, true⟩] at h
  obtain rfl := List.mem_singleton.mp h
  exact QueryCache.cacheQuery_self _ _ _

end Interactive.Tests.PlainSRHonest
