/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
public import ArkLib.Interactive.RoundSpec.Budget

/-!
# Fixed-round state restoration and Fiat–Shamir

The round-by-round errors `ε i` give state restoration and adaptive Fiat–Shamir an error
bound of `Q * (⨆ i, ε i) + ∑ i, ε i`. The budget `Q` counts all keyed challenge queries.
Each adversarial query contributes at most the supremum of the round errors. Completing the
path contributes one error per challenge. A final prover response contributes no challenge error.

The knowledge soundness bounds use extractors with unrestricted running time.
[CO25, Definition 3.14] requires a deterministic polynomial-time extractor that receives the
statement, the final salt tuple, the final prover messages, and the prover's trace.
[CO25, Definition 3.6] requires a deterministic polynomial-time extractor that receives the
statement, the proof, and the prover's trace.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp Oracle
open scoped ENNReal BigOperators

variable {n : ℕ} {rounds : RoundSpec n} {ι StmtIn : Type} {ambient : OracleSpec ι}

variable {StmtOut : Path rounds.protocol → Type} {V : Verifier ambient rounds.protocol StmtIn
    StmtOut}
  {world : StatefulOracle unifSpec ambient}
  {inputRelation : PromiseRelation StmtIn} {outputRelation : PromiseRelation.Family
    (Path rounds.protocol) StmtOut}
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles rounds.protocol)) → Prop} [DecidablePred
    counts]
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles rounds.protocol)]
  [∀ i, SampleableType (rounds.Challenge i)]
  {ε : rounds.RoundErrors} {Q : ℕ}
  {εNode : ChallengeNode plainRoles rounds.protocol → ℝ≥0∞} {e : ℝ≥0∞}

/-- Round-by-round soundness with per-round errors gives state-restoration soundness with
error `Q * (⨆ i, ε i) + ∑ i, ε i` when all keyed challenge queries count toward the budget `Q`. -/
theorem Verifier.srSoundness_of_rbrSoundness_rounds
    (h : V.rbrSoundness world.impl inputRelation outputRelation (challengeQueryImpl plainRoles
      rounds.protocol)
      (rounds.roundEps ε))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srSoundness world counts inputRelation outputRelation Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  V.srSoundness_mono world counts (Verifier.srSoundness_of_rbrSoundness h hcounts) le_rfl
    (rounds.srError_le_rounds ε Q)

/-- Round-by-round soundness with node errors at most `e` gives state-restoration soundness
error at most `(Q + n) * e`. The protocol has `n` rounds, and all keyed challenge queries
count toward `Q`. -/
theorem Verifier.srSoundness_of_rbrSoundness_rounds_uniform
    (h : V.rbrSoundness world.impl inputRelation outputRelation (challengeQueryImpl plainRoles
      rounds.protocol)
      εNode)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    V.srSoundness world counts inputRelation outputRelation Q ((Q + n : ℕ) * e) :=
  Verifier.srSoundness_of_rbrSoundness_uniform h hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

/-- Round-by-round soundness with per-round errors gives adaptive Fiat–Shamir soundness with
error `Q * (⨆ i, ε i) + ∑ i, ε i` when all keyed challenge queries count toward the budget `Q`. -/
theorem Verifier.fiatShamir_soundness_of_rbrSoundness_rounds
    (h : V.rbrSoundness world.impl inputRelation outputRelation (challengeQueryImpl plainRoles
      rounds.protocol)
      (rounds.roundEps ε))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts inputRelation
      outputRelation Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  (V.fiatShamir_soundness_iff_sr counts Q world inputRelation outputRelation _).mpr
    (Verifier.srSoundness_of_rbrSoundness_rounds h hcounts)

/-- Round-by-round soundness with node errors at most `e` gives adaptive Fiat–Shamir soundness
error at most `(Q + n) * e`. The protocol has `n` rounds, and all keyed challenge queries
count toward `Q`. -/
theorem Verifier.fiatShamir_soundness_of_rbrSoundness_rounds_uniform
    (h : V.rbrSoundness world.impl inputRelation outputRelation (challengeQueryImpl plainRoles
      rounds.protocol)
      εNode)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts inputRelation
      outputRelation Q
      ((Q + n : ℕ) * e) :=
  V.fiatShamir_soundness_of_rbrSoundness counts Q world h hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

variable {W : StmtIn → Transcript plainRoles rounds.protocol → Type}
  {relOut : (stmt : StmtIn) → (tr : Transcript plainRoles rounds.protocol) → StmtOut tr.path → W
    stmt tr →
    Prop}

section StateRestoration

variable {Out WitOut : StmtIn → Path rounds.protocol → Type}
  {statement : (obs : SROutcome ambient StmtIn rounds.protocol Out StmtOut) → Option
    (StmtOut obs.path)}
  {witness : ∀ stmt path, PlainView rounds.protocol path → ∀ t,
    Out stmt path → Option ((outputRelation path).Witness t)}
  {readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path}

/-- Round-by-round knowledge soundness with per-round errors gives state-restoration knowledge
soundness with error `Q * (⨆ i, ε i) + ∑ i, ε i` when all keyed challenge queries count toward the
budget `Q`. The decoder must preserve the output relation on valid acceptances of admissible
inputs. The extractor uses the statement, the completed transcript, and the decoded output
witness. Its running time is unrestricted. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_rounds
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation.admissible inputRelation.rel relOut
      (challengeQueryImpl plainRoles rounds.protocol) (rounds.roundEps ε))
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  V.srKnowledgeSoundness_mono world counts
    (Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness h decode hrel hcounts) le_rfl
    (rounds.srError_le_rounds ε Q)

/-- For `n` rounds with round-by-round knowledge soundness node errors at most `e`,
state-restoration knowledge soundness has error at most `(Q + n) * e`. All keyed challenge
queries must count toward the budget `Q`, and the decoder must preserve the output relation on
valid acceptances of admissible inputs. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_rounds_uniform
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation.admissible inputRelation.rel relOut
      (challengeQueryImpl plainRoles rounds.protocol) εNode)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness
      Q ((Q + n : ℕ) * e) :=
  Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform h decode hrel hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

end StateRestoration

variable {ProverOut WitOut : Transcript plainRoles (Protocol.narg (Path rounds.protocol)) → Type}

/-- Round-by-round knowledge soundness with per-round errors gives adaptive Fiat–Shamir knowledge
soundness. One extractor achieves error `Q * (⨆ i, ε i) + ∑ i, ε i` at every query budget `Q`.
All keyed challenge queries must count, and the decoder must preserve the output relation on
valid acceptances of admissible inputs. The extractor reconstructs the completed transcript from
the verifier's log, including challenges the prover did not query. It uses the statement and the
decoded output witness, and its running time is unrestricted. -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness_rounds
    (D : StmtIn → Extractor.OutputDecoder (ProverOut := ProverOut) (WitOut := WitOut)
      (fun path => outputRelation (Protocol.narg.pathEquiv path)))
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation.admissible inputRelation.rel relOut
      (challengeQueryImpl plainRoles rounds.protocol) (rounds.roundEps ε))
    (decode : ∀ stmt (tr : Transcript plainRoles rounds.protocol),
      WitOut ⟨tr.path, ()⟩ → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _)) counts inputRelation
      outputRelation D
      (fun q => q * (⨆ i, ε i) + ∑ i, ε i) := by
  obtain ⟨F, bounded⟩ := h
  apply (V.fiatShamir_knowledgeSoundness_iff_sr_uniform world counts inputRelation D _).mpr
  refine ⟨F.srExtractor decode, fun q => ?_⟩
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness (V := V)
    (world := world) (inputRelation := inputRelation) (outputRelation := outputRelation)
      (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) (readWitness := FiatShamir.srReadOut D)
    (WitOut := fun _ path => WitOut ⟨path, ()⟩) F bounded decode hrel hcounts q
  exact V.srKnowledgeSoundnessWith_mono world counts hs le_rfl (rounds.srError_le_rounds ε q)

/-- For a protocol of `n` rounds, one extractor achieves adaptive Fiat–Shamir knowledge
soundness error at most `(Q + n) * e` at every budget `Q`. The round-by-round knowledge
soundness node errors must be at most `e`, and all keyed challenge queries must count.
The decoder must preserve the output relation on valid acceptances of admissible inputs. -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness_rounds_uniform
    (D : StmtIn → Extractor.OutputDecoder (ProverOut := ProverOut) (WitOut := WitOut)
      (fun path => outputRelation (Protocol.narg.pathEquiv path)))
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation.admissible inputRelation.rel relOut
      (challengeQueryImpl plainRoles rounds.protocol) εNode)
    (decode : ∀ stmt (tr : Transcript plainRoles rounds.protocol),
      WitOut ⟨tr.path, ()⟩ → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _)) counts inputRelation
      outputRelation D
      (fun q => (q + n : ℕ) * e) :=
  V.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness world counts D h decode hrel hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

end Interactive
