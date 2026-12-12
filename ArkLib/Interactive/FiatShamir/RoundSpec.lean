/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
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

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal BigOperators

variable {n : ℕ} {rounds : RoundSpec n} {ι StmtIn : Type} {ambient : OracleSpec ι}

variable {StmtOut : Type} {V : Verifier ambient rounds.protocolSpec StmtIn
    StmtOut}
  {world : StatefulOracle unifSpec ambient} [Nonempty world.State]
  {inputLanguage : Set StmtIn}
  {outputLanguage : Set StmtOut}
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles rounds.protocolSpec)) → Prop} [DecidablePred
    counts]
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles rounds.protocolSpec)]
  [∀ i, SampleableType (rounds.Challenge i)]
  {ε : rounds.RoundErrors} {Q : ℕ}
  {εNode : ChallengeNode plainRoles rounds.protocolSpec → ℝ≥0∞} {e : ℝ≥0∞}

/-- Round-by-round soundness with per-round errors gives state-restoration soundness with
error `Q * (⨆ i, ε i) + ∑ i, ε i` when all keyed challenge queries count toward the budget `Q`. -/
theorem Verifier.srSoundness_of_rbrSoundness_rounds
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles
      rounds.protocolSpec)
      (rounds.roundEps ε))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srSoundness world counts inputLanguage outputLanguage Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  V.srSoundness_mono world counts (Verifier.srSoundness_of_rbrSoundness h hcounts) le_rfl
    (rounds.srError_le_rounds ε Q)

/-- Round-by-round soundness with node errors at most `e` gives state-restoration soundness
error at most `(Q + n) * e`. The protocol has `n` rounds, and all keyed challenge queries
count toward `Q`. -/
theorem Verifier.srSoundness_of_rbrSoundness_rounds_uniform
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles
      rounds.protocolSpec)
      εNode)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    V.srSoundness world counts inputLanguage outputLanguage Q ((Q + n : ℕ) * e) :=
  Verifier.srSoundness_of_rbrSoundness_uniform h hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

/-- Round-by-round soundness with per-round errors gives adaptive Fiat–Shamir soundness with
error `Q * (⨆ i, ε i) + ∑ i, ε i` when all keyed challenge queries count toward the budget `Q`. -/
theorem Verifier.fiatShamir_soundness_of_rbrSoundness_rounds
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles
      rounds.protocolSpec)
      (rounds.roundEps ε))
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts inputLanguage
      outputLanguage Q
      (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  (V.fiatShamir_soundness_iff_sr counts Q world inputLanguage outputLanguage _).mpr
    (Verifier.srSoundness_of_rbrSoundness_rounds h hcounts)

/-- Round-by-round soundness with node errors at most `e` gives adaptive Fiat–Shamir soundness
error at most `(Q + n) * e`. The protocol has `n` rounds, and all keyed challenge queries
count toward `Q`. -/
theorem Verifier.fiatShamir_soundness_of_rbrSoundness_rounds_uniform
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles
      rounds.protocolSpec)
      εNode)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    NARG.Verifier.soundness V.fiatShamir (world.prod (.cached _)) counts inputLanguage
      outputLanguage Q
      ((Q + n : ℕ) * e) :=
  V.fiatShamir_soundness_of_rbrSoundness counts Q world h hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

variable {WitIn DecodedWit : Type} {inputRelation : Set (StmtIn × WitIn)}
  {outputRelation : Set (StmtOut × DecodedWit)}
  {W : StmtIn → Transcript rounds.protocolSpec → Type}
  {relOut : (stmt : StmtIn) → (tr : Transcript rounds.protocolSpec) → StmtOut → W
    stmt tr →
    Prop}

section StateRestoration

variable {Out WitOut : StmtIn → Path rounds.protocolSpec → Type}
  {statement : (obs : SROutcome ambient StmtIn rounds.protocolSpec Out StmtOut) → Option
    StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles rounds.protocolSpec path → StmtOut →
    Out stmt path → Option DecodedWit}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}

/-- Round-by-round knowledge soundness with per-round errors gives state-restoration knowledge
soundness with error `Q * (⨆ i, ε i) + ∑ i, ε i` when all keyed challenge queries count toward the
budget `Q`. The decoder must preserve the output relation on valid acceptances. The extractor
uses the statement, the completed transcript, and the decoded output witness. Its running time
is unrestricted. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_rounds
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl
      (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      (challengeQueryImpl plainRoles rounds.protocolSpec) (rounds.roundEps ε))
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness Q (Q * (⨆ i, ε i) + ∑ i, ε i) :=
  V.srKnowledgeSoundness_mono world counts
    (Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness h decode hrel hcounts) le_rfl
    (rounds.srError_le_rounds ε Q)

/-- For `n` rounds with round-by-round knowledge soundness node errors at most `e`,
state-restoration knowledge soundness has error at most `(Q + n) * e`. All keyed challenge
queries must count toward the budget `Q`, and the decoder must preserve the output relation on
valid acceptances. -/
theorem Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_rounds_uniform
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl
      (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      (challengeQueryImpl plainRoles rounds.protocolSpec) εNode)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    V.srKnowledgeSoundness (Out := Out) world counts inputRelation outputRelation statement witness
      readWitness Q ((Q + n : ℕ) * e) :=
  Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform h decode hrel hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

end StateRestoration

variable {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path rounds.protocolSpec)) → Type}

/-- Round-by-round knowledge soundness with per-round errors gives adaptive Fiat–Shamir knowledge
soundness. One extractor achieves error `Q * (⨆ i, ε i) + ∑ i, ε i` at every query budget `Q`.
All keyed challenge queries must count, and the decoder must preserve the output relation on
valid acceptances. The extractor reconstructs the completed transcript from
the verifier's log, including challenges the prover did not query. It uses the statement and the
decoded output witness, and its running time is unrestricted. -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness_rounds
    (D : StmtIn → Extractor.OutputDecoder (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl
      (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      (challengeQueryImpl plainRoles rounds.protocolSpec) (rounds.roundEps ε))
    (decode : ∀ stmt (tr : Transcript rounds.protocolSpec),
      WitOut ⟨tr.path, ()⟩ → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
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
The decoder must preserve the output relation on valid acceptances. -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness_rounds_uniform
    (D : StmtIn → Extractor.OutputDecoder (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl
      (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      (challengeQueryImpl plainRoles rounds.protocolSpec) εNode)
    (decode : ∀ stmt (tr : Transcript rounds.protocolSpec),
      WitOut ⟨tr.path, ()⟩ → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, εNode c ≤ e) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _)) counts inputRelation
      outputRelation D
      (fun q => (q + n : ℕ) * e) :=
  V.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness world counts D h decode hrel hcounts hε
    (fun path => (rounds.card_challengeNodesOn path).le)

end Interactive
