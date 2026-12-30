/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Legacy.SRTransfer

/-!
# Plain extractors for the legacy single-salt game

An extractor with an empty ambient interface receives only challenge log entries and can
draw private coins. Its reduction and IP representations preserve these inputs and draws.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec _root_.ProtocolSpec PFunctor.FreeM
open scoped ENNReal

variable {StmtIn W Salt : Type} {n : ℕ} {pSpec : _root_.ProtocolSpec n}

private def extractCoins : QueryImpl (unifSpec + emptySpec.{0, 0}) ProbComp :=
  unifSpec.passthrough + (⟨fun q => nomatch q⟩ : QueryImpl []ₒ ProbComp)

private theorem liftComp_extractCoins {α : Type}
    (p : OracleComp (unifSpec + []ₒ) α) :
    liftComp (simulateQ extractCoins p) (unifSpec + []ₒ) = p := by
  rw [liftComp_def]
  conv_rhs => rw [← simulateQ_id' (spec := unifSpec + []ₒ) p]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · rfl
  · exact q.elim

private theorem emptyLog_eq_nil (log : QueryLog []ₒ) : log = [] := by
  cases log with
  | nil => rfl
  | cons q _ => exact q.1.elim

private theorem snd_inr_eq {ι : Type} {spec : OracleSpec ι}
    (log : QueryLog ([]ₒ + spec)) : log.snd.inr = log := by
  induction log with
  | nil => rfl
  | cons x log ih =>
    obtain ⟨q | q, a⟩ := x
    · exact q.elim
    · exact congrArg (⟨.inr q, a⟩ :: ·) ih

/-- Run an empty-world reduction extractor as an IP extractor, using the unit output witness,
the challenge log and an empty verifier log. -/
@[no_expose] def plainSRExtractor
    (E : _root_.Extractor.StateRestoration []ₒ StmtIn W Unit pSpec (Salt := Salt)) :
    IP.SRExtractor StmtIn W pSpec (Salt := Salt) :=
  fun x salt tr log => OptionT.mk (simulateQ extractCoins (E x salt () tr log.inr []).run)

/-- Passing the reduction extractor through the IP representation preserves its program. -/
theorem plainSRExtractor_toReduction
    (E : _root_.Extractor.StateRestoration []ₒ StmtIn W Unit pSpec (Salt := Salt)) :
    (plainSRExtractor E).toReduction = E := by
  funext x salt w tr adv verifier
  cases w
  have hv := emptyLog_eq_nil verifier
  have ha := snd_inr_eq adv
  change OptionT.mk (liftComp (simulateQ extractCoins (E x salt () tr adv.snd.inr []).run) _) =
    E x salt () tr adv verifier
  rw [liftComp_extractCoins, ha, ← hv]
  rfl

section Uniform

local notation "LegacyTableSpec" => srVerifierMessageOracle (StmtIn × Salt) pSpec

variable {Out : StmtIn → Path (saltedProtocol Salt pSpec) → Type}
  [Finite (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain]
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (saltedProtocol Salt pSpec))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol Salt pSpec) q)]

/-- A fixed legacy reduction extractor for a Boolean verifier with unit output witness gives
a keyed extractor with the same query budget and error under uniform challenge sampling. -/
theorem srKnowledgeSoundnessWithExtractor_of_legacyPlain
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier StmtIn pSpec)
    (relation : Set (StmtIn × W))
    (E : _root_.Extractor.StateRestoration []ₒ StmtIn W Unit pSpec (Salt := Salt))
    (Q : ℕ) (ε : ENNReal)
    (h : _root_.Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor
      init IP.emptyImpl
      relation IP.acceptRelation V E (_root_.Verifier.StateRestoration.isSrChallengeMove
        (Salt := Salt)) Q ε) :
    (embedSaltedVerifier Salt V).srKnowledgeSoundnessWithExtractor (Out := Out)
      srEmptyWorld (srCounts StmtIn Salt pSpec) relation
      IP.acceptRelation SROutcome.verdict (fun _ _ _ _ _ => some ())
      (fun _ _ _ => id) (embedSRExtractor (plainSRExtractor E)) Q ε := by
  apply srKnowledgeSoundnessWithExtractor_of_legacyReduction init hInit V relation
    (plainSRExtractor E) Q ε
  rw [plainSRExtractor_toReduction]
  exact h

/-- One legacy reduction extractor for all budgets gives one keyed extractor for all budgets. -/
theorem srKnowledgeSoundness_uniform_of_legacyPlain
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier StmtIn pSpec)
    (relation : Set (StmtIn × W)) (error : ℕ → ENNReal)
    (h : _root_.Verifier.StateRestoration.knowledgeSoundnessQueryBounded
      init IP.emptyImpl
      relation IP.acceptRelation V (_root_.Verifier.StateRestoration.isSrChallengeMove
        (Salt := Salt)) error) :
    ∃ E : SRExtractor []ₒ StmtIn (saltedProtocol Salt pSpec) W (fun _ _ => Unit), ∀ Q,
      (embedSaltedVerifier Salt V).srKnowledgeSoundnessWithExtractor (Out := Out)
        srEmptyWorld (srCounts StmtIn Salt pSpec) relation
        IP.acceptRelation SROutcome.verdict (fun _ _ _ _ _ => some ())
        (fun _ _ _ => id) E Q (error Q) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨embedSRExtractor (plainSRExtractor E), fun Q =>
    srKnowledgeSoundnessWithExtractor_of_legacyPlain init hInit V relation E Q _ (hE Q)⟩

end Uniform

end Interactive.Legacy
