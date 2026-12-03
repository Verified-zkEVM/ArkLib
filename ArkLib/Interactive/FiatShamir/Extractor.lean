/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.FiatShamir.Compiler
public import ArkLib.Interactive.Security.StateRestoration.LoggedCompletion

/-!
# Straight-line extractors for Fiat–Shamir

The compiled verifier queries the challenges in path order and then makes the source verifier's
world queries. Its public log therefore records the completed challenges.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol} {Win : S → Type}
  {Wout : Transcript plainRoles (Protocol.narg (Path s)) → Type}

local notation "World" => ambient + keyedChallengeSpec S s

/-- Reconstruct the compiled verifier's log from the completed view and the source decision log. -/
def FiatShamir.verifierLog (stmt : S) {path : Path s} (view : PlainView s path)
    (decision : QueryLog ambient) : QueryLog World :=
  let entries : QueryLog (keyedChallengeSpec S s) :=
    view.1.challengeEntries.map fun e => ⟨(stmt, e.1), e.2⟩
  entries.inr ++ decision.inl

private theorem lookup_of_mem_nodup {κ : Type} {spec : OracleSpec κ} [DecidableEq κ]
    (log : QueryLog spec) (distinct : (log.map Sigma.fst).Nodup)
    (e : Sigma spec) (he : e ∈ log) : log.lookup? e.1 = some e.2 := by
  induction log with
  | nil => cases he
  | cons a tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rw [QueryLog.lookup?_cons]
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have different : a.1 ≠ e.1 := fun h => fresh (h ▸ List.mem_map_of_mem he)
      simpa [different] using ih rest he

/-- Completing a path from the verifier log reconstructed for a view returns that same view. -/
theorem FiatShamir.completeFromLog_verifierLog [DecidableEq S]
    [DecidableEq (ChallengeNode plainRoles s)] (stmt : S) {path : Path s}
    (view : PlainView s path) (decision : QueryLog ambient) :
    completeFromLog stmt path (verifierLog stmt view decision) = some view := by
  obtain ⟨tr, rfl⟩ := view
  let key (e : (q : ChallengeNode plainRoles s) × challengeSpec plainRoles s q) :
      Sigma (keyedChallengeSpec S s) := ⟨(stmt, e.1), e.2⟩
  let log := tr.challengeEntries.map key
  have hs : (verifierLog stmt (toPlainView s tr) decision).snd = log := by
    simp [verifierLog, QueryLog.snd_append, QueryLog.snd_inr, QueryLog.snd_inl, log, key,
      toPlainView]
  change completeFromLog stmt tr.path (verifierLog stmt (toPlainView s tr) decision) = _
  rw [completeFromLog, complete, simulateQ_completeWith, hs]
  apply (completeWith_eq_some_iff s tr.path _ (toPlainView s tr)).mpr
  intro e he
  simp only [keyByStatement, simulateQ_spec_query, QueryCache.toPartialImpl_apply]
  apply lookup_of_mem_nodup log _ (key e) (List.mem_map_of_mem he)
  change ((tr.challengeEntries.map key).map Sigma.fst).Nodup
  have hn := tr.challengeEntries_nodup.map (f := Prod.mk stmt) (Prod.mk_right_injective stmt)
  simpa only [List.map_map, Function.comp_def, key] using hn

private theorem log_completeWith {κ : Type} {spec : OracleSpec κ} (s : Protocol) (p : Path s)
    (draw : (q : ChallengeNode plainRoles s) → OracleComp spec (challengeSpec plainRoles s q))
    (entry : Sigma (challengeSpec plainRoles s) → Sigma spec)
    (single : ∀ q, (draw q).withQueryLog = (fun a => (a, [entry ⟨q, a⟩])) <$> draw q) :
    (completeWith s p draw).withQueryLog =
      (fun v => (v, v.1.challengeEntries.map entry)) <$> completeWith s p draw := by
  induction s using FreeM.rec with
  | pure u => cases p; rfl
  | liftBind a rest ih =>
    obtain ⟨b, tail⟩ := p
    cases a with
    | message X =>
      erw [completeWith, withQueryLog_map, ih b tail _ (entry ∘ ChallengeNode.liftEntry b)
        (fun q => single (ChallengeNode.child b q))]
      simp only [Functor.map_map]
      congr 1
      funext v
      exact Prod.ext rfl (List.map_map.symm)
    | challenge C =>
      cases b
      rw [completeWith, withQueryLog_bind]
      change ((draw ⟨.inl (), rfl⟩).withQueryLog >>= _) = _
      erw [single, bind_map_left, _root_.map_bind]
      apply bind_congr
      intro x
      erw [withQueryLog_map, ih () tail _ (entry ∘
        ChallengeNode.liftEntry (a := .challenge C) (next := rest) (l := plainRoles) ())
        (fun q => single (ChallengeNode.child () q))]
      simp only [Functor.map_map]
      congr 1
      funext v
      exact Prod.ext rfl (congrArg (_ :: ·) List.map_map.symm)

/-- Logging completion records exactly the challenge entries of the returned view in path order. -/
theorem FiatShamir.withQueryLog_complete (stmt : S) (path : Path s) :
    (complete stmt path).withQueryLog =
      (fun v => (v, v.1.challengeEntries.map fun e =>
        (⟨(stmt, e.1), e.2⟩ : Sigma (keyedChallengeSpec S s)))) <$> complete stmt path := by
  apply log_completeWith
  intro q
  rw [keyByStatement, withQueryLog_query, map_eq_pure_bind]

/-- Turn a Fiat–Shamir extractor into an SR extractor by reconstructing the compiled verifier's
log from the completed view and the SR decision log. Pass the SR prover log unchanged. -/
def Extractor.StraightLine.toSR
    (E : Extractor.StraightLine World (Protocol.narg (Path s)) Win Wout) :
    SRExtractor ambient S s Win (fun _ path => Wout ⟨path, ()⟩) where
  extract stmt path view out proverLog decision :=
    E stmt ⟨path, ()⟩ out proverLog (FiatShamir.verifierLog stmt view decision)

/-- Turn an SR extractor into a Fiat–Shamir extractor by reconstructing the view from the
completion entries in the verifier log. Pass the prover log and the world portion of the verifier
log to the SR extractor. Extraction fails when a completion entry is missing. -/
def SRExtractor.toNARG [DecidableEq S] [DecidableEq (ChallengeNode plainRoles s)]
    (E : SRExtractor ambient S s Win (fun _ path => Wout ⟨path, ()⟩)) :
    Extractor.StraightLine World (Protocol.narg (Path s)) Win Wout :=
  fun stmt ⟨path, ()⟩ out proverLog verifyLog =>
    match completeFromLog stmt path verifyLog with
    | none => failure
    | some view => E.extract stmt path view out proverLog verifyLog.fst

/-- Build a deterministic Fiat–Shamir extractor from a function of the statement, proof path
and prover log. The extractor makes no queries ([CO25, Definition 3.14]). -/
def FiatShamir.deterministicExtractor
    (f : (stmt : S) → Path s → QueryLog World → Option (Win stmt)) :
    Extractor.StraightLine World (Protocol.narg (Path s)) Win Wout :=
  fun stmt tr _ log _ => OptionT.mk (pure (f stmt tr.1 log))

/-- Translating a deterministic extractor to SR gives the trace-only deterministic extractor. -/
theorem FiatShamir.toSR_deterministicExtractor
    (f : (stmt : S) → Path s → QueryLog World → Option (Win stmt)) :
    (deterministicExtractor (Wout := Wout) f).toSR = SRExtractor.ofDeterministic f := rfl

/-- Translating an SR extractor to Fiat–Shamir and back gives the original SR extractor. -/
theorem SRExtractor.toSR_toNARG [DecidableEq S] [DecidableEq (ChallengeNode plainRoles s)]
    (E : SRExtractor ambient S s Win (fun _ path => Wout ⟨path, ()⟩)) :
    E.toNARG.toSR = E := by
  cases E with
  | mk extract =>
    unfold Extractor.StraightLine.toSR
    congr 1
    funext stmt path view out log decision
    simp only [toNARG, FiatShamir.completeFromLog_verifierLog]
    simp [FiatShamir.verifierLog, QueryLog.fst_append, QueryLog.fst_inr, QueryLog.fst_inl]

end Interactive
