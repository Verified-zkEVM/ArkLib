/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Legacy.SRKeys
public import ArkLib.Interactive.Legacy.SRTable
public import ArkLib.Interactive.Security.Extractor
public import ArkLib.OracleReduction.InteractiveProof.StateRestorationSoundness

/-!
# Relabelling state-restoration queries

Each keyed challenge query becomes one legacy move. The translation also preserves the
order of the challenge log and keeps private coins private.
-/

@[expose] public section

namespace Interactive.Legacy

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec ProtocolSpec

variable {n : ℕ} {α : Type}

/-- The native budget counts each keyed challenge query and excludes private draws. -/
def srCounts (S Salt : Type) (pSpec : ProtocolSpec n) :
    (unifSpec + ([]ₒ + keyedChallengeSpec S (saltedProtocol Salt pSpec))).Domain → Prop
  | .inl _ | .inr (.inl _) => False
  | .inr (.inr _) => True

/-- Decide whether a query is a keyed challenge query by its oracle slot. -/
instance (S Salt : Type) (pSpec : ProtocolSpec n) : DecidablePred (srCounts S Salt pSpec)
  | .inl _ | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue True.intro

/-- Ask one translated key for each keyed challenge query and decode its answer. -/
def srLegacyRoute (S Salt : Type) (pSpec : ProtocolSpec n) :
    QueryImpl (unifSpec + (emptySpec.{0, 0} + keyedChallengeSpec S (saltedProtocol Salt pSpec)))
      (OracleComp (unifSpec + (emptySpec.{0, 0} + srVerifierMessageOracle (S × Salt) pSpec))) :=
  ⟨fun
    | .inl q => liftM ((unifSpec + ([]ₒ + srVerifierMessageOracle (S × Salt) pSpec)).query (.inl q))
    | .inr (.inl q) => nomatch q
    | .inr (.inr q) => (srAnswerEquiv S Salt pSpec q).symm <$>
        liftM ((unifSpec + ([]ₒ + srVerifierMessageOracle (S × Salt) pSpec)).query
          (.inr (.inr (srKeyEquiv S Salt pSpec q))))⟩

variable {S Salt : Type} {pSpec : ProtocolSpec n}

/-- The native budget `Q` gives the same bound on legacy moves after relabelling. -/
theorem srLegacyRoute_queryBound
    (p : OracleComp (unifSpec + ([]ₒ + keyedChallengeSpec S (saltedProtocol Salt pSpec))) α)
    {Q : ℕ} (hp : p.IsQueryBoundP (srCounts S Salt pSpec) Q) :
    (simulateQ (srLegacyRoute S Salt pSpec) p).IsQueryBoundP
      (publicQuerySelector
        (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt) (oSpec := []ₒ))) Q := by
  apply hp.simulateQ_of_step
  · rintro (q | q | q) h
    · exact h.elim
    · exact q.elim
    · simp [srLegacyRoute]
  · rintro (q | q | q) h
    · simp [srLegacyRoute, publicQuerySelector]
    · exact q.elim
    · exact (h True.intro).elim

/-- Running a relabelled program with a legacy table gives the run with the transported table. -/
theorem simulateQ_srLegacyRoute_fixedTable
    (table : QueryImpl (srVerifierMessageOracle (S × Salt) pSpec) Id)
    (p : OracleComp (unifSpec + ([]ₒ + keyedChallengeSpec S (saltedProtocol Salt pSpec))) α) :
    simulateQ (srFixedTableImpl table) (simulateQ (srLegacyRoute S Salt pSpec) p) =
      simulateQ (srFixedTableImpl
        (srTransportTable (srKeyEquiv S Salt pSpec) (srAnswerEquiv S Salt pSpec) table)) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q | q)
  · exact simulateQ_spec_query (srFixedTableImpl table) (.inl q)
  · exact q.elim
  · change simulateQ (srFixedTableImpl table) ((srAnswerEquiv S Salt pSpec q).symm <$>
      liftM ((unifSpec + ([]ₒ + srVerifierMessageOracle (S × Salt) pSpec)).query
        (.inr (.inr (srKeyEquiv S Salt pSpec q))))) =
      pure ((srAnswerEquiv S Salt pSpec q).symm (table (srKeyEquiv S Salt pSpec q)))
    rw [simulateQ_map, simulateQ_spec_query]
    exact LawfulApplicative.map_pure _ _

/-- Relabel each query and answer in a native challenge log in order. -/
def srTranslateLog (S Salt : Type) (pSpec : ProtocolSpec n)
    (log : QueryLog (keyedChallengeSpec S (saltedProtocol Salt pSpec))) :
    QueryLog (srVerifierMessageOracle (S × Salt) pSpec) :=
  log.map fun ⟨q, value⟩ => ⟨srKeyEquiv S Salt pSpec q, srAnswerEquiv S Salt pSpec q value⟩

/-- The legacy challenge log of a routed run is the translated native challenge log. -/
theorem withQueryLog_srLegacyRoute
    (p : OracleComp (unifSpec + ([]ₒ + keyedChallengeSpec S (saltedProtocol Salt pSpec))) α) :
    (fun z => (z.1, z.2.publicQueries.snd)) <$>
        (simulateQ (srLegacyRoute S Salt pSpec) p).withQueryLog =
      simulateQ (srLegacyRoute S Salt pSpec)
        ((fun z => (z.1, srTranslateLog S Salt pSpec z.2.publicQueries.snd)) <$>
          p.withQueryLog) := by
  refine withQueryLog_simulateQ_project (srLegacyRoute S Salt pSpec)
    (fun log => srTranslateLog S Salt pSpec log.publicQueries.snd)
    (fun log => log.publicQueries.snd) rfl rfl ?_ ?_ ?_ p
  · intro first second
    simp only [srTranslateLog, QueryLog.publicQueries, QueryLog.snd_append, List.map_append]
  · intro first second
    simp only [QueryLog.publicQueries, QueryLog.snd_append]
  · rintro (q | q | q)
    · simp [srLegacyRoute, withQueryLog_query, QueryLog.publicQueries, QueryLog.snd, srTranslateLog]
      rfl
    · exact q.elim
    · simp only [ChallengeIdx, Challenge, liftBind_eq, bind_eq_bind, QueryLog.snd, add_apply_inr,
        QueryLog.publicQueries, srLegacyRoute, QueryImpl.mk_apply, withQueryLog_map,
        withQueryLog_query, LawfulMonad.bind_pure_comp, Functor.map_map, Option.some.injEq,
        List.filterMap_cons_some, List.filterMap_nil, srTranslateLog, List.map_cons, List.map_nil]
      congr 1
      funext answer
      erw [Equiv.apply_symm_apply]

end Interactive.Legacy
