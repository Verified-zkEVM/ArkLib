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
  {Wout : Transcript plainSig (Protocol.narg (Path s)) → Type}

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

private theorem completeWith_of_entries (s : Protocol) (tr : Transcript plainSig s)
    (draw : (q : ChallengeNode plainSig s) → Option (challengeSpec plainSig s q))
    (hits : ∀ e ∈ tr.challengeEntries, draw e.1 = some e.2) :
    completeWith s tr.path draw = some (toPlainView s tr) := by
  induction s using FreeM.rec with
  | pure u => cases tr; rfl
  | liftBind a rest ih =>
    obtain ⟨x, tail⟩ := tr
    cases a with
    | message X =>
      change Transcript plainSig (rest x) at tail
      change PlainView.prepend x <$> completeWith (m := Option) _ tail.path _ = _
      rw [ih _ tail _ (fun e he => hits _ (List.mem_map_of_mem he))]
      rfl
    | challenge C =>
      change Transcript plainSig (rest ()) at tail
      have root := hits _ (List.mem_cons_self ..)
      change (rootDraw plainSig (.challenge C) rest draw rfl >>= _) = _
      rw [show rootDraw plainSig (.challenge C) rest draw rfl = some x from root]
      change PlainView.prepend x <$> completeWith (m := Option) _ tail.path _ = _
      rw [ih _ tail _ (fun e he => hits _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he)))]
      rfl

/-- Reading the completion entries in the compiled verifier log returns the original view. -/
theorem FiatShamir.completeFromLog_verifierLog [DecidableEq S]
    [DecidableEq (ChallengeNode plainSig s)] (stmt : S) {path : Path s}
    (view : PlainView s path) (decision : QueryLog ambient) :
    completeFromLog stmt path (verifierLog stmt view decision) = some view := by
  obtain ⟨tr, rfl⟩ := view
  let key (e : (q : ChallengeNode plainSig s) × challengeSpec plainSig s q) :
      Sigma (keyedChallengeSpec S s) := ⟨(stmt, e.1), e.2⟩
  let log := tr.challengeEntries.map key
  have hs : (verifierLog stmt (toPlainView s tr) decision).snd = log := by
    simp [verifierLog, QueryLog.snd_append, QueryLog.snd_inr, QueryLog.snd_inl, log, key,
      toPlainView]
  change completeFromLog stmt tr.path (verifierLog stmt (toPlainView s tr) decision) = _
  rw [completeFromLog, complete, simulateQ_completeWith, hs]
  apply completeWith_of_entries
  intro e he
  simp only [keyByStatement, simulateQ_spec_query, QueryCache.toPartialImpl_apply]
  apply lookup_of_mem_nodup log _ (key e) (List.mem_map_of_mem he)
  change ((tr.challengeEntries.map key).map Sigma.fst).Nodup
  have hn := tr.challengeEntries_nodup.map (f := Prod.mk stmt) (Prod.mk_right_injective stmt)
  simpa only [List.map_map, Function.comp_def, key] using hn

private theorem log_completeWith {κ : Type} {spec : OracleSpec κ} (s : Protocol) (p : Path s)
    (draw : (q : ChallengeNode plainSig s) → OracleComp spec (challengeSpec plainSig s q))
    (entry : Sigma (challengeSpec plainSig s) → Sigma spec)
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
        ChallengeNode.liftEntry (a := .challenge C) (next := rest) (l := plainSig) ())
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

/-- Run a general NARG extractor on the reconstructed verifier log. The SR prover log includes
all queries made while choosing the statement. -/
def Extractor.StraightLine.toSR
    (E : Extractor.StraightLine World (Protocol.narg (Path s)) Win Wout) :
    SRExtractor ambient S s Win (fun _ path => Wout ⟨path, ()⟩) where
  extract stmt path view out proverLog decision :=
    E stmt ⟨path, ()⟩ out proverLog (FiatShamir.verifierLog stmt view decision)

/-- Run a general SR extractor on the view recorded during completion. The adaptive extraction
game prepends the chooser's public queries to the message and output queries in `proverLog`.
This translation fails if the verifier log lacks a completion entry, even for a deterministic
SR extractor. -/
def SRExtractor.toNARG [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
    (E : SRExtractor ambient S s Win (fun _ path => Wout ⟨path, ()⟩)) :
    Extractor.StraightLine World (Protocol.narg (Path s)) Win Wout :=
  fun stmt ⟨path, ()⟩ out proverLog verifyLog =>
    match completeFromLog stmt path verifyLog with
    | none => failure
    | some view => E.extract stmt path view out proverLog verifyLog.fst

/-- The deterministic extractor of [CO25, Definition 3.14] uses just the statement, path and
prover log in either game. It makes no queries and needs no completion log. -/
def FiatShamir.deterministicExtractor
    (f : (stmt : S) → Path s → QueryLog World → Option (Win stmt)) :
    Extractor.StraightLine World (Protocol.narg (Path s)) Win Wout :=
  fun stmt tr _ log _ => OptionT.mk (pure (f stmt tr.1 log))

/-- Translating a deterministic extractor to SR gives the trace-only deterministic extractor. -/
theorem FiatShamir.toSR_deterministicExtractor
    (f : (stmt : S) → Path s → QueryLog World → Option (Win stmt)) :
    (deterministicExtractor (Wout := Wout) f).toSR = SRExtractor.ofDeterministic f := rfl

/-- A general SR extractor receives the same view, logs and witness after a round trip. -/
theorem SRExtractor.toSR_toNARG [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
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
