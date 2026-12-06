/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.StateRestoration.Honest
import ArkLib.Interactive.Security.StateRestoration.LoggedCompletion

/-! Acceptance examples for an honest prover that echoes its challenge. -/

namespace Interactive.Tests.PlainSRHonest

open PFunctor FreeM OracleSpec OracleComp

private abbrev echo : Protocol := .challenge Bool (.message Bool fun _ => .done)

private def root : ChallengeNode plainRoles echo := ⟨.inl ⟨⟩, rfl⟩

private theorem eq_root (q : ChallengeNode plainRoles echo) : q = root := by
  apply Subtype.ext
  obtain ⟨node, h⟩ := q
  rcases node with ⟨⟩ | ⟨⟨⟩, node⟩
  · rfl
  · rcases node with ⟨⟩ | ⟨_, node⟩
    · contradiction
    · nomatch node

private instance : DecidableEq (ChallengeNode plainRoles echo) :=
  fun q q' => isTrue ((eq_root q).trans (eq_root q').symm)

private instance (q : ChallengeNode plainRoles echo) :
    SampleableType (challengeSpec plainRoles echo q) := by
  rw [eq_root q]
  exact (inferInstance : SampleableType Bool)

private def world : StatefulOracle unifSpec emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private def prover : Generic.Prover plainRoles (unifSpec + emptySpec) echo (fun _ => Bool) :=
  pure fun challenge => pure ⟨challenge, pure challenge⟩

private def verifier : Readable.Verifier emptySpec echo Bool (fun _ => Bool) where
  decide stmt tr := if tr.1 = tr.2.1 then pure stmt else failure

/-- Replaying the messages before verification gives the same result as the interactive run. -/
example :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame verifier.toVerifier
        (SRProver.ofProver (Out := fun _ _ => Bool) true prover)) =
      (Sigma.mk true) <$> (world.prod (.cached _)).experiment
        (verifier.toVerifier.runWithCoins true prover) := by
  have agreement := verifier.toVerifier.experiment_srGame_ofProver
    (Out := fun _ _ => Bool) world true prover
  exact agreement

private def transcript : Generic.Transcript plainRoles echo := ⟨true, true, ()⟩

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

private def payload (tr : Generic.Transcript plainRoles echo) : Type :=
  Fin (if (show Bool from tr.1) then 2 else 1)

private def dependentProver : Generic.Prover plainRoles (unifSpec + emptySpec) echo payload :=
  pure fun challenge => pure ⟨challenge, pure ⟨0, by cases challenge <;> decide⟩⟩

/-- State restoration and the cached interactive run preserve the same challenge-dependent
payload with its completed view. -/
example :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame verifier.toVerifier (SRProver.ofTranscriptProver true dependentProver)) =
      (fun obs : Outcome plainRoles echo payload (fun _ => Bool) =>
        ⟨true, obs.1, ⟨toPlainView echo obs.1, obs.2.1⟩, obs.2.2⟩) <$>
        (world.prod (.cached _)).experiment
          (verifier.toVerifier.runWithCoins true dependentProver) := by
  have agreement := verifier.toVerifier.experiment_srGame_ofTranscriptProver
    world true dependentProver
  exact agreement

private def publicLog : QueryLog (emptySpec + keyedChallengeSpec Bool echo) :=
  [⟨.inr (false, root), false⟩, ⟨.inr (true, root), true⟩]

/-- Log replay selects the chosen statement's challenge and keeps the chosen message. -/
example : completeFromLog false transcript.path publicLog =
    some ⟨⟨false, true, ()⟩, rfl⟩ := rfl

example : completeFromLog true transcript.path publicLog =
    some (toPlainView echo transcript) := rfl

end Interactive.Tests.PlainSRHonest
