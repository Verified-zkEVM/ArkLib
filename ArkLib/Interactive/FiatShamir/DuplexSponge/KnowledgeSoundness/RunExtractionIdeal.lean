/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunExtractionHelpers
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionBias

/-!
# Ideal-to-packed-tracked step for generic knowledge soundness

First half of the generic knowledge soundness reduction (no `ChallengesAligned`, no `hpos`):
* `extractionTailWithRunTranslation` / `nativeExtractionTailRun` / `nativeCacheExtractionTailRun`:
  extraction tail running `d2sTraceRun` and `restoreZeroVerifierLog` on the original protocol.
* `prEvent_idealExtraction_le_packTracked`: bounds the ideal extraction program by the tracked
  `packCodec` execution plus the capacity collision term `(Q + L)² / |U|^C`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunExtraction

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun
open RunTraceReplay
open scoped NNReal ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

local notation "Word" c => challengeWordSpec StmtIn U δ c
local notation "Forward" => duplexSpongeForwardOracle StmtIn U
local notation "Full" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "Words" c => unifSpec + (ambient + challengeWordSpec StmtIn U δ c)
local notation "SpongeLog" => QueryLog (ambient + duplexSpongeOracle StmtIn U)
local notation "TargetLog" => QueryLog (ambient + targetSpec StmtIn U δ protocol)

/-! ## Generic extraction tail and query budget -/

section TailAndBudget

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

/-- Run the salted FS extractor `E` on translated prover/verifier logs after restoring `V(0)`
entries along the proof path. -/
noncomputable def extractFromRunTranslatedLogs (codec : Codec protocol U)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (stmt : StmtIn) (tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)))
    (out : WitOut tr)
    (translated : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))) :
    OracleComp (unifSpec + ambient) (Option WitIn) :=
  match translated with
  | none => pure none
  | some translated =>
    let rawProver := translated.filterMap fun (tag, entry) =>
      if tag then none else some entry
    let rawVerifier := translated.filterMap fun (tag, entry) =>
      if tag then some entry else none
    match restoreZeroVerifierLog codec stmt tr.1.1 tr.1.2 rawVerifier with
    | none => pure none
    | some restoredVerifier =>
      let proverLog := saltedLog rawProver
      let verifierLog := saltedLog restoredVerifier
      let cache := translatedKeyedCache (proverLog ++ verifierLog)
      liftComp
        ((simulateQ (extractorKeyedImpl (ambient := ambient))
          (E stmt (saltedTranscript tr) out proverLog verifierLog).run).run' cache)
        (unifSpec + ambient)

/-- Extraction tail parameterized by an optional translated tagged trace. -/
noncomputable def extractionTailWithRunTranslation (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      (Full).QueryLog) × (Option StmtOut × SpongeLog))
    (translation : OracleComp (unifSpec + ambient)
      (Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)))) :
    OracleComp (unifSpec + ambient)
      (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) := do
  let z := p.1.1
  let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨z.2.1, ()⟩
  let obs : DuplexSpongeOutcome (δ := δ) StmtOut ProverOut := ⟨tr, z.2.2, p.2.1⟩
  let wit ← match h : obs.2.2 with
    | none => pure none
    | some t => ((D z.1).reader obs t h).elim (pure none) fun out => do
        let translated ← translation
        extractFromRunTranslatedLogs codec E z.1 tr out translated
  pure ⟨z.1, obs, wit⟩

/-- Concrete extraction tail running `d2sTraceRun`. -/
noncomputable def nativeExtractionTailRun (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      (Full).QueryLog) × (Option StmtOut × SpongeLog)) :
    OracleComp (unifSpec + ambient)
      (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) :=
  let unitSampler : QueryImpl (Unit →ₒ U) ProbComp := ⟨fun _ => $ᵗ U⟩
  extractionTailWithRunTranslation codec D E p (liftComp
    (simulateQ unitSampler (d2sTraceRun (δ := δ) codec (taggedPrefixLogs p.1.2 p.2.2)).run) _)

/-- Cache-backed extraction tail running `traceFromCacheRun`. -/
noncomputable def nativeCacheExtractionTailRun (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      (Full).QueryLog) × (Option StmtOut × SpongeLog))
    (cache : (Word codec).QueryCache) :
    OracleComp (unifSpec + ambient)
      (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) :=
  let log := taggedPrefixLogs p.1.2 p.2.2
  extractionTailWithRunTranslation codec D E p
    (pure (traceFromCacheRun codec (occurrenceTable log) cache log []))

/-- `NARG.extractionProgram` with `d2sExtractor` factors into `dsfsLoggedPrefix` followed by
`nativeExtractionTailRun`. -/
theorem extractionProgram_eq_nativeExtractionTailRun
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
        (fun stmt => (D stmt).reader) (d2sExtractor codec E) adv =
      (do
        let p ← dsfsLoggedPrefix V codec adv
        liftComp (nativeExtractionTailRun codec D E p) Full) := by
  unfold NARG.extractionProgram dsfsLoggedPrefix
  simp only [bind_assoc, LawfulMonad.pure_bind]
  apply bind_congr; rintro ⟨⟨stmt, proof, out⟩, plog⟩
  apply bind_congr; rintro ⟨verdict, vlog⟩
  cases verdict with
  | none => simp [nativeExtractionTailRun, extractionTailWithRunTranslation]; rfl
  | some t =>
    simp only [nativeExtractionTailRun, extractionTailWithRunTranslation]
    cases (D stmt).reader ⟨⟨proof, ()⟩, out, some t⟩ t rfl with
    | none => simp; rfl
    | some wit =>
      simp only [Option.elim_some, d2sExtractor, extractFromRunTranslatedLogs,
        taggedPrefixLogs, OptionT.run_mk, liftComp_bind, liftComp_pure, bind_assoc]
      rw [liftComp_liftComp (spec₁ := unifSpec) (spec₂ := unifSpec + ambient)
        (spec₃ := Full) (fun _ => rfl)]
      apply bind_congr; intro translated
      cases translated with
      | none => rfl
      | some tr =>
        dsimp only
        cases restoreZeroVerifierLog codec stmt proof.1 proof.2 _ with
        | none => rfl
        | some rv =>
          rw [liftComp_liftComp (spec₁ := unifSpec + ambient)
            (spec₂ := unifSpec + ambient) (spec₃ := Full) (fun _ => rfl)]

omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))] [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)] in
/-- `dsfsLoggedPrefix` on `(V, codec, adv)` equals `dsfsLoggedPrefix` on `packSpec`. -/
theorem dsfsLoggedPrefix_eq_pack
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    dsfsLoggedPrefix V codec adv =
      (fun p => (((p.1.1.1, ⟨⟨p.1.1.2.1.1, (packPathEquiv protocol codec).symm p.1.1.2.1.2⟩,
        p.1.1.2.2⟩), p.1.2), p.2)) <$>
        dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
          (packAdversary codec adv) := by
  unfold dsfsLoggedPrefix
  rw [packAdversary_nargProgram, withQueryLog_map]
  simp only [bind_map_left, _root_.map_bind,
    LawfulApplicative.map_pure]
  refine bind_congr fun ⟨⟨stmt, proof, out⟩, plog⟩ => ?_
  have hdec : ((Verifier.duplexSpongeFiatShamir V codec δ).verify stmt ⟨proof, ()⟩).run =
      ((Verifier.duplexSpongeFiatShamir (packVerifier codec V) (packCodec protocol codec) δ).verify
        stmt ⟨⟨proof.1, packPathEquiv protocol codec proof.2⟩, ()⟩).run := by
    rw [duplexSpongeFiatShamir_verify_run_eq_completeFromStart,
      duplexSpongeFiatShamir_verify_run_eq_completeFromStart,
      completeFromStart_eq_pack]
    simp only [packVerifier, simulateQ_bind, simulateQ_pure, liftComp_bind, liftComp_pure,
      map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    refine bind_congr fun x => ?_
    rcases x with ⟨⟨tr, htr⟩, s⟩
    have haux : ∀ (p₁ p₂ : Path protocol) (_ : p₁ = p₂)
        (t : Generic.Transcript plainRoles (packSpec protocol codec))
        (h₁ : t.path = packPathEquiv protocol codec p₁)
        (h₂ : t.path = packPathEquiv protocol codec p₂),
        (unpackView protocol codec p₁ ⟨t, h₁⟩).1 =
          (unpackView protocol codec p₂ ⟨t, h₂⟩).1 := by
      rintro _ _ rfl _ _ _; rfl
    rw [haux _ _ (by rw [htr]; exact Equiv.symm_apply_apply _ _) tr
      (Equiv.apply_symm_apply _ tr.path).symm htr]
  rw [hdec]
  refine bind_congr fun _ => ?_
  simp [Equiv.symm_apply_apply]

/-- Running `extractionProgram` on `packCodec` keeps the sponge query budget at
`Q + verifierQueryBound U δ H` with zero `ChallengesAligned` assumption. -/
theorem isQueryBoundP_liftPublic_d2sExtractionProgram_run
    (codec : Codec protocol U) {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : Nat}
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    (liftPublic (δ := δ) (codec := packCodec protocol codec)
      (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
        (fun stmt => (D stmt).reader) (d2sExtractor codec E) adv)).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := packSpec protocol codec))
      (Q + verifierQueryBound U δ H) := by
  rw [extractionProgram_eq_nativeExtractionTailRun, dsfsLoggedPrefix_eq_pack]
  have hpackB := packCodec_hasHonestBudget codec hBudget
  have hpackQ := packAdversary_isQueryBoundP codec adv publicQueryCounts hQ
  have hpre : (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
      (packAdversary codec adv)).IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U))
      (Q + verifierQueryBound U δ H) := by
    unfold dsfsLoggedPrefix
    refine isQueryBoundP_bind ((isQueryBoundP_withQueryLog_iff _ _ _).mpr hpackQ) fun z _ => ?_
    refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    exact isQueryBoundP_liftComp_public
      (isQueryBoundP_withQueryLog_duplexSpongeFiatShamir_decide (packCodec protocol codec)
        hpackB (packVerifier codec V) z.1.1 z.1.2.1)
  have htail : ∀ p, (liftComp (nativeExtractionTailRun codec D E p) Full).IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) 0 := fun _ =>
    isQueryBoundP_liftComp_zero _ fun t => by rcases t with _ | _ <;> exact id
  apply isQueryBoundP_liftPublic
  rw [bind_map_left, ← Nat.add_zero (Q + verifierQueryBound U δ H)]
  exact isQueryBoundP_bind (m := 0) hpre fun _ _ => htail _

end TailAndBudget

/-! ## Ideal-to-packed-tracked and lazy-direct bias/Fiat–Shamir hops -/

section Hops

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

omit [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
private theorem historyImpl_run_forwardLookup_eq
    (codec : Codec protocol U)
    {α σ : Type} (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : σ) (start : HistoryState StmtIn U δ protocol)
    (hstart : ∀ input out, .forward input out ∈ start.occurrences →
      start.table.forwardLookup input = some out)
    {z : α × (σ × HistoryState StmtIn U δ protocol)}
    (hz : z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec)) program).run
      (a, start))) (hcf : z.2.2.table.CollisionFree) :
    ∀ input out, .forward input out ∈ z.2.2.occurrences →
      z.2.2.table.forwardLookup input = some out := by
  have hmain : ∀ (s : σ × HistoryState StmtIn U δ protocol)
      {w : α × (σ × HistoryState StmtIn U δ protocol)},
      w ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec)) program).run s) →
      (w.2.2.table.CollisionFree →
        (∀ input out, .forward input out ∈ s.2.occurrences →
          s.2.table.forwardLookup input = some out) →
        ∀ input out, .forward input out ∈ w.2.2.occurrences →
          w.2.2.table.forwardLookup input = some out) := by
    intro s w hw
    refine simulateQ_run_preservesInv (gameImpl ambientImpl (historyImpl codec))
      (fun u => u.2.table.CollisionFree →
        (∀ input out, .forward input out ∈ s.2.occurrences →
          s.2.table.forwardLookup input = some out) →
        ∀ input out, .forward input out ∈ u.2.occurrences →
          u.2.table.forwardLookup input = some out) ?_ program s ?_ w hw
    · intro q u hu next hnext hcf' hs'
      have hrec_cf : ∀ {t t' : SpongeTable StmtIn U} {e : SpongeTableEntry StmtIn U},
          t.Recorded e t' → t'.CollisionFree → t.CollisionFree := by
        intro t t' e hr h; cases hr <;> first | exact h | exact h.2.2
      have hlk_mono : ∀ {t t' : SpongeTable StmtIn U} {e : SpongeTableEntry StmtIn U},
          t.Recorded e t' → t'.CollisionFree → ∀ inp out,
            t.forwardLookup inp = some out → t'.forwardLookup inp = some out := by
        intro t t' e hr hc inp out hlk
        cases hr with
        | hash_cached _ | forward_cached _ | inverse_cached _ => exact hlk
        | hash_fresh _ =>
          simpa [SpongeTable.forwardLookup, SpongeTableEntry.edge?] using hlk
        | forward_fresh hnone =>
          rename_i x y
          simp only [SpongeTable.forwardLookup, List.findSome?_cons, SpongeTableEntry.edge?]
          split
          · rename_i b heq
            by_cases hxi : x = inp
            · subst hxi; rw [hnone] at hlk; cases hlk
            · simp [hxi] at heq
          · exact hlk
        | inverse_fresh hnone =>
          rename_i y x
          simp only [SpongeTable.forwardLookup, List.findSome?_cons, SpongeTableEntry.edge?]
          split
          · rename_i b heq
            by_cases hyi : y = inp
            · subst hyi
              have hmem : y.capacitySegment ∈ t.capacities := by
                rw [SpongeTable.forwardLookup, List.findSome?_eq_some_iff] at hlk
                rcases hlk with ⟨l₁, entry, l₂, ht, he, _⟩
                have hmem_e : entry ∈ t := ht ▸ List.mem_append_right _ List.mem_cons_self
                cases entry with
                | hash _ _ => simp [SpongeTableEntry.edge?] at he
                | forward x1 y1 =>
                  simp only [SpongeTableEntry.edge?] at he
                  split at he
                  · rename_i hax
                    have hax' : x1 = y := hax
                    subst hax'
                    exact List.mem_flatMap.mpr ⟨.forward x1 y1, hmem_e,
                      List.mem_cons_of_mem _ List.mem_cons_self⟩
                  · cases he
                | inverse x1 y1 =>
                  simp only [SpongeTableEntry.edge?] at he
                  split at he
                  · rename_i hax
                    have hax' : x1 = y := hax
                    subst hax'
                    exact List.mem_flatMap.mpr ⟨.inverse x1 y1, hmem_e, List.mem_cons_self⟩
                  · cases he
              exact False.elim (hc.1 (by simpa [SpongeTableEntry.sampledCapacity] using hmem))
            · simp [hyi] at heq
          · exact hlk
      rcases q with n | q | q
      · simp only [gameImpl, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hnext
        obtain ⟨_, _, rfl⟩ := hnext; exact hu hcf' hs'
      · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, mem_support_pure_iff] at hnext
        obtain ⟨_, _, rfl⟩ := hnext; exact hu hcf' hs'
      · simp only [gameImpl, historyImpl, StateT.run_mk, mem_support_bind_iff,
          mem_support_pure_iff] at hnext
        obtain ⟨x, hx, rfl⟩ := hnext
        obtain ⟨hrec, hocc, _⟩ := historyStep_recorded codec q u.2 x hx
        intro input out hm
        rw [hocc, List.mem_cons] at hm
        rcases hm with heq | htl
        · rcases q with stmt | inp | out' <;> cases heq
          generalize htb : u.2.table = tb at hrec
          generalize htb' : x.2.table = tb' at hrec
          cases hrec with
          | forward_fresh _ =>
            simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?]
          | forward_cached hlk => exact hlk
        · exact hlk_mono hrec hcf' input out (hu (hrec_cf hrec hcf') hs' input out htl)
    · intro _ hs; exact hs
  exact hmain (a, start) hz hcf hstart

omit [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Replacing `d2sTraceRun` by `traceFromCacheRun` on `slicePackCacheAll` preserves the
extraction tail distribution and ambient state under any valid collision-free `packCodec`
history state. -/
theorem run_nativeExtractionTailRun_evalDistEq_cache
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (world : StatefulOracle unifSpec ambient) (a : world.State)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      (Full).QueryLog) × (Option StmtOut × SpongeLog))
    (state : HistoryState StmtIn U δ (packSpec protocol codec))
    (hv : HistoryState.Valid (packCodec protocol codec) state)
    (hcf : state.table.CollisionFree)
    (hlog : state.occurrences = occurrenceTable (taggedPrefixLogs p.1.2 p.2.2))
    (hsub : ∀ input out, .forward input out ∈ state.occurrences →
      state.table.forwardLookup input = some out) :
    (simulateQ world.withImports.impl (nativeExtractionTailRun codec D E p)).run a =ᵈ
      (do
        let filled ← completeHistoryState (packCodec protocol codec) state
        (simulateQ world.withImports.impl
          (nativeCacheExtractionTailRun codec D E p (slicePackCacheAll codec filled.cache))).run
          a) := by
  let log := taggedPrefixLogs p.1.2 p.2.2
  obtain ⟨hvalid, hcover⟩ := hv.2 hcf
  rw [hlog] at hcover
  have hr : SpongeTable.Records (occurrenceTable log) state.table := hlog ▸ hv.1
  have hsub' : ∀ entry ∈ log, match entry.2 with
      | ⟨.inr (.inr (.inl input)), out⟩ =>
        ∀ rec, backtrackSqueezeKey (δ := δ) (packCodec protocol codec) (occurrenceTable log)
          input = .some rec → .forward input out ∈ state.table
      | _ => True := by
    intro entry he
    rcases entry with ⟨tag, ⟨q | stmt | input | output, ans⟩⟩ <;> try trivial
    intro rec hk
    have hhon := Codec.honestSqueezeInput_of_backtrackSqueezeKey (packCodec protocol codec)
      (packCodec_challengesAligned protocol codec) hr hcf input rec hk
    have hlk := hsub input ans (by
      rw [hlog]
      exact List.mem_reverse.mpr (List.mem_filterMap.mpr
        ⟨(tag, ⟨.inr (.inr (.inl input)), ans⟩), he, rfl⟩))
    exact Codec.honestSqueezeInput_forward_mem (packCodec protocol codec) hcf hhon hlk
  have hdom_of_support : ∀ {completed},
      completed ∈ support (fillHistories (packCodec protocol codec) state.histories) →
      ∀ k, (completed.1 k).isSome ↔ k ∈ state.histories.map SqueezeHistory.key := by
    intro completed hcomp k
    simpa [List.mem_map] using fillHistories_key (packCodec protocol codec) hcomp k
  have htr : simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (d2sTraceRun (δ := δ) codec log).run =ᵈ
      (do
        let completed ← fillHistories (packCodec protocol codec) state.histories
        pure (traceFromCacheRun codec (occurrenceTable log)
          (slicePackCache codec (state.histories.map SqueezeHistory.key) completed.1)
          log [])) := by
    refine d2sTraceRun_evalDistEq_fillHistories codec log hr hcf state.histories
      hvalid.keys hvalid.valid ?_ hsub'
    intro entry he
    rcases entry with ⟨tag, ⟨q | stmt | input | output, ans⟩⟩ <;> try trivial
    intro rec hk
    have hhon : honestSqueezeInput (packCodec protocol codec) state.table rec = some input :=
      Codec.honestSqueezeInput_of_backtrackSqueezeKey (packCodec protocol codec)
        (packCodec_challengesAligned protocol codec) hr hcf input rec hk
    rw [honestSqueezeInput] at hhon
    by_cases hbl : rec.block * SpongeSize.R U < (packCodec protocol codec).challengeSize rec.node
    · simp only [guard, hbl, ↓reduceIte, Option.pure_def] at hhon
      cases hhash : state.table.hashLookup rec.stmt with
      | none => rw [hhash] at hhon; cases hhon
      | some cap =>
        rw [hhash] at hhon
        change (simulateQ state.table.partialPermutation (saltedStart cap rec.salt) >>= fun start =>
          simulateQ state.table.partialPermutation
            (spongeToChallenge (packSpec protocol codec) (packCodec protocol codec) rec.node start)
            >>= fun sponge =>
          iterateLookup state.table rec.block sponge.state) = some input at hhon
        cases hstart : simulateQ state.table.partialPermutation (saltedStart cap rec.salt) with
        | none => rw [hstart] at hhon; cases hhon
        | some start =>
          rw [hstart] at hhon
          change (simulateQ state.table.partialPermutation
            (spongeToChallenge (packSpec protocol codec) (packCodec protocol codec) rec.node start)
            >>= fun sponge =>
            iterateLookup state.table rec.block sponge.state) = some input at hhon
          cases hsp : simulateQ state.table.partialPermutation
              (spongeToChallenge (packSpec protocol codec) (packCodec protocol codec)
                rec.node start) with
          | none => rw [hsp] at hhon; cases hhon
          | some sponge =>
            rw [hsp] at hhon
            have hiter : iterateLookup state.table rec.block sponge.state = some input := hhon
            let key0 : SqueezeKey StmtIn U δ (packSpec protocol codec) := { rec with block := 0 }
            have hhon0 : honestSqueezeInput (packCodec protocol codec) state.table key0 =
                some sponge.state := by
              have hpos0 : 0 < (packCodec protocol codec).challengeSize rec.node :=
                Nat.lt_of_le_of_lt (Nat.zero_le _) hbl
              rw [honestSqueezeInput]
              simp only [guard, key0, Nat.zero_mul, hpos0, ↓reduceIte, hhash]
              change (simulateQ state.table.partialPermutation (saltedStart cap rec.salt) >>=
                fun start => simulateQ state.table.partialPermutation
                  (spongeToChallenge (packSpec protocol codec) (packCodec protocol codec)
                    rec.node start) >>= fun sp =>
                iterateLookup state.table 0 sp.state) = some sponge.state
              rw [hstart]
              change (simulateQ state.table.partialPermutation
                (spongeToChallenge (packSpec protocol codec) (packCodec protocol codec)
                  rec.node start) >>= fun sp =>
                iterateLookup state.table 0 sp.state) = some sponge.state
              rw [hsp]; rfl
            have hkey0_mem : key0.wordKey ∈ state.histories.map SqueezeHistory.key := by
              by_cases hb0 : rec.block = 0
              · have hfwd : .forward input ans ∈ occurrenceTable log :=
                  List.mem_reverse.mpr (List.mem_filterMap.mpr
                    ⟨(tag, ⟨.inr (.inr (.inl input)), ans⟩), he, rfl⟩)
                simpa [key0, SqueezeKey.wordKey, hb0] using hcover input ans hfwd rec hk hb0
              · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hb0
                have hiter_front : ∀ (k : Nat) (st : CanonicalSpongeState U),
                    iterateLookup state.table (k + 1) st =
                      (state.table.forwardLookup st).bind (iterateLookup state.table k) := by
                  intro k
                  induction k with
                  | zero => intro st; simp [iterateLookup]
                  | succ k ih =>
                    intro st
                    rw [iterateLookup, ih st, Option.bind_assoc]
                    rfl
                rw [hk', hiter_front] at hiter
                simp only [Option.bind_eq_some_iff] at hiter
                obtain ⟨out0, hlk0, _⟩ := hiter
                have hf0 := Codec.honestSqueezeInput_forward_mem (packCodec protocol codec) hcf
                  hhon0 hlk0
                have hocc0 := forward_mem_of_sampled hr hf0
                have hbt0 := Codec.backtrackSqueezeKey_eq_of_records (packCodec protocol codec)
                  (packCodec_challengesAligned protocol codec) hcf hr key0 sponge.state hhon0
                exact hcover sponge.state out0 hocc0 key0 hbt0 rfl
            obtain ⟨h, hh, hhk⟩ := List.mem_map.mp hkey0_mem
            exact ⟨h, hh, hhk⟩
    · simp only [guard, hbl, ↓reduceIte] at hhon; cases hhon
  have htrAll : simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (d2sTraceRun (δ := δ) codec log).run =ᵈ
      (do
        let completed ← fillHistories (packCodec protocol codec) state.histories
        pure (traceFromCacheRun codec (occurrenceTable log)
          (slicePackCacheAll codec completed.1) log [])) :=
    htr.trans (EvalDistEq.bind_congr_of_support _ fun completed hcomp => by
      have hdec := fillHistories_cacheDecodes (packCodec protocol codec) hvalid.keys hcomp
      rw [slicePackCacheAll_eq_slicePackCache codec _ completed.1 hdec (hdom_of_support hcomp)])
  rcases p with ⟨⟨⟨stmt, proof, out⟩, plog⟩, verdict, vlog⟩
  cases verdict with
  | none =>
    simp only [nativeExtractionTailRun, nativeCacheExtractionTailRun,
      extractionTailWithRunTranslation, completeHistoryState, bind_map_left,
      simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    exact (EvalDistEq.bind_const _ _).symm
  | some t =>
    simp only [nativeExtractionTailRun, nativeCacheExtractionTailRun,
      extractionTailWithRunTranslation, completeHistoryState, bind_map_left]
    cases (D stmt).reader ⟨⟨proof, ()⟩, out, some t⟩ t rfl with
    | none =>
      simp only [Option.elim_none, simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
      exact (EvalDistEq.bind_const _ _).symm
    | some wit =>
      have hcoins {α : Type} (pc : ProbComp α) :
          (simulateQ world.withImports.impl
            (liftComp pc (unifSpec + ambient))).run a = (·, a) <$> pc :=
        QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl) pc a
      simp only [Option.elim_some, bind_assoc, simulateQ_bind, StateT.run_bind, hcoins,
        bind_map_left, LawfulMonad.pure_bind]
      refine (htrAll.bind_left (fun tr =>
        (simulateQ world.withImports.impl (extractFromRunTranslatedLogs codec E stmt
          ⟨proof, ()⟩ wit tr)).run a >>= fun r =>
          pure ((stmt, (⟨⟨proof, ()⟩, out, some t⟩ : DuplexSpongeOutcome (δ := δ) StmtOut
            ProverOut), r.1), r.2))).trans ?_
      simp only [bind_assoc, LawfulMonad.pure_bind]
      exact EvalDistEq.rfl

omit [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
private theorem simulateQ_gameImpl_history_liftComp
    (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    {α : Type} (p : OracleComp (unifSpec + ambient) α)
    (s : world.State × HistoryState StmtIn U δ (packSpec protocol codec)) :
    (simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
      (liftComp p Full)).run s =
    (fun r => (r.1, (r.2, s.2))) <$> (simulateQ world.withImports.impl p).run s.1 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t next ih =>
    rw [liftComp_bind, liftComp_query]
    rcases t with n | q
    · have hq : (simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          (liftM (OracleSpec.query (spec := Full) (Sum.inl n)))).run s =
          (fun v => (v, s)) <$> query (spec := unifSpec) n := by
        rw [simulateQ_query]
        simp only [OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map,
          gameImpl, QueryImpl.mk_apply, StateT.run_lift]
        exact LawfulMonad.bind_pure_comp (m := ProbComp) _ _
      have hq' : (simulateQ (unifSpec.passthrough + world.impl)
          (liftM (OracleSpec.query (spec := unifSpec + ambient) (Sum.inl n)))).run s.1 =
          (fun v => (v, s.1)) <$> query (spec := unifSpec) n := by
        rw [simulateQ_query]
        simp only [OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map]
        rfl
      simp only [OracleQuery.cont_query, OracleQuery.input_query, simulateQ_bind,
        StateT.run_bind, bind_map_left, StatefulOracle.withImports, hq', ih, _root_.map_bind]
      change (do
        let p ← (simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          (liftM (OracleSpec.query (spec := Full) (Sum.inl n)))).run s
        (fun (r : _ × world.State) => (r.1, (r.2, p.2.2))) <$>
          (simulateQ (unifSpec.passthrough + world.impl) (next p.1)).run p.2.1) = _
      rw [hq, bind_map_left]
    · have hq : (simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          (liftM (OracleSpec.query (spec := Full) (Sum.inr (Sum.inl q))))).run s =
          (fun r => (r.1, (r.2, s.2))) <$> (world.impl q).run s.1 := by
        rw [simulateQ_query]
        simp only [OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map,
          gameImpl, QueryImpl.mk_apply, StateT.run_mk, LawfulMonad.bind_pure_comp]
      have hq' : (simulateQ (unifSpec.passthrough + world.impl)
          (liftM (OracleSpec.query (spec := unifSpec + ambient) (Sum.inr q)))).run s.1 =
          (world.impl q).run s.1 := by
        rw [simulateQ_query]
        simp only [OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map]
        rfl
      simp only [OracleQuery.cont_query, OracleQuery.input_query, simulateQ_bind,
        StateT.run_bind, bind_map_left,
        StatefulOracle.withImports, hq', ih, _root_.map_bind]
      rw [show (liftM (OracleSpec.query (Sum.inr q)) : OracleComp Full _) =
        liftM (OracleSpec.query (spec := Full) (Sum.inr (Sum.inl q))) from rfl, hq,
        bind_map_left]
      rfl

omit [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
private theorem history_to_packTracked_le
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    [∀ q : ChallengeNode plainRoles (packSpec protocol codec),
      SampleableType (challengeSpec plainRoles (packSpec protocol codec) q)]
    [∀ q : ChallengeNode plainRoles (saltedProtocol U δ (packSpec protocol codec)),
      SampleableType (challengeSpec plainRoles (saltedProtocol U δ (packSpec protocol codec)) q)]
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (event : StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn → Prop)
    (a : world.State) :
    prEvent ((simulateQ (gameImpl world.impl (historyImpl (δ := δ) (packCodec protocol codec)))
        (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
          (packAdversary codec adv))).run
          (a, ({} : HistoryState StmtIn U δ (packSpec protocol codec))) >>= fun z =>
      (simulateQ (gameImpl world.impl (historyImpl (δ := δ) (packCodec protocol codec)))
        ((nativeExtractionTailRun codec D E
          (((z.1.1.1.1,
              ⟨⟨z.1.1.1.2.1.1, (packPathEquiv protocol codec).symm z.1.1.1.2.1.2⟩,
                z.1.1.1.2.2⟩), z.1.1.2), z.1.2)).liftComp Full)).run z.2 >>= fun r =>
      pure (event r.1 ∧ r.2.2.table.CollisionFree)) ≤
    prEvent ((simulateQ (gameImpl world.impl (trackedTotalImpl (packCodec protocol codec)
        (uniformWordSource (packCodec protocol codec))))
      (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
        (packAdversary codec adv))).run (a, ⟨[], {}, ∅, false⟩) >>= fun z =>
      (simulateQ world.withImports.impl
        (nativeCacheExtractionTailRun codec D E
          (((z.1.1.1.1,
              ⟨⟨z.1.1.1.2.1.1, (packPathEquiv protocol codec).symm z.1.1.1.2.1.2⟩,
                z.1.1.1.2.2⟩), z.1.1.2), z.1.2)
          (slicePackCacheAll codec z.2.2.cache))).run z.2.1 >>= fun x =>
      pure (event x.1 ∧ traceExtractionGood (packCodec protocol codec) z.2.2)) := by
  let _ : DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ (packSpec protocol codec))) :=
    Classical.decEq _
  let program := dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
    (packAdversary codec adv)
  let trP := fun (z1 : ((StmtIn × (proof : Proof U δ (packSpec protocol codec)) ×
      ProverOut ⟨⟨proof.1, (packPathEquiv protocol codec).symm proof.2⟩, ()⟩) ×
      (Full).QueryLog) × (Option StmtOut × SpongeLog)) =>
    (((z1.1.1.1,
        (⟨⟨z1.1.1.2.1.1, (packPathEquiv protocol codec).symm z1.1.1.2.1.2⟩,
          z1.1.1.2.2⟩ : (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)),
      z1.1.2), z1.2)
  let K (z : (((StmtIn × (proof : Proof U δ (packSpec protocol codec)) ×
      ProverOut ⟨⟨proof.1, (packPathEquiv protocol codec).symm proof.2⟩, ()⟩) ×
      (Full).QueryLog) × (Option StmtOut × SpongeLog)) ×
      (world.State × TrackedWordState StmtIn U δ (packCodec protocol codec))) := do
    let outcome ← (simulateQ world.withImports.impl
      (nativeCacheExtractionTailRun codec D E (trP z.1)
        (slicePackCacheAll codec z.2.2.cache))).run' z.2.1
    pure (outcome, z.2.2)
  have hbound := completedHistoryGame_prEvent_and_collisionFree_le
    (codec := packCodec protocol codec) (packCodec_challengesAligned protocol codec)
    world.impl program a K
    (fun z => event z.1 ∧ traceExtractionGood (packCodec protocol codec) z.2)
  let hs0 : HistoryState StmtIn U δ (packSpec protocol codec) := {}
  have hlhs_eq :
      prEvent ((simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          program).run (a, hs0) >>= fun z =>
        (simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          ((nativeExtractionTailRun codec D E (trP z.1)).liftComp Full)).run z.2 >>= fun r =>
        pure (event r.1 ∧ r.2.2.table.CollisionFree)) =
      prEvent ((simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          program).run (a, hs0) >>= fun z =>
        (fun outcome => event outcome ∧ z.2.2.table.CollisionFree) <$>
          (simulateQ world.withImports.impl (nativeExtractionTailRun codec D E (trP z.1))).run'
            z.2.1) := by
    refine congrArg prEvent (bind_congr fun z => ?_)
    rw [simulateQ_gameImpl_history_liftComp]
    simp only [StateT.run'_eq, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  have heq :
      prEvent ((simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          program).run (a, hs0) >>= fun z =>
        (fun outcome => event outcome ∧ z.2.2.table.CollisionFree) <$>
          (simulateQ world.withImports.impl (nativeExtractionTailRun codec D E (trP z.1))).run'
            z.2.1) =
      prEvent ((simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          program).run (a, hs0) >>= fun z =>
        completeHistoryState (packCodec protocol codec) z.2.2 >>= fun filled =>
          (fun b => (event b.1.1 ∧ traceExtractionGood (packCodec protocol codec) b.1.2) ∧
            b.2.CollisionFree) <$> (fun b => (b, z.2.2.table)) <$> K (z.1, (z.2.1, filled))) := by
    refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
    by_cases hc : z.2.2.table.CollisionFree
    · have hv := historyImpl_run_valid (packCodec protocol codec)
        (packCodec_challengesAligned protocol codec) world.impl program a z hz
      have hlog := historyImpl_run_dsfsLoggedPrefix_occurrences (packCodec protocol codec)
        world.impl (packVerifier codec V) (packAdversary codec adv) (a, hs0) z hz
      have hsub := historyImpl_run_forwardLookup_eq (packCodec protocol codec) world.impl
        program a hs0 (fun _ _ h => nomatch h) hz hc
      simp only [hs0, List.append_nil] at hlog
      have ht := (run_nativeExtractionTailRun_evalDistEq_cache codec world z.2.1 D E (trP z.1)
        z.2.2 hv hc (by simpa [trP, taggedPrefixLogs] using hlog) hsub).prEvent_eq
        (fun outcome => event outcome.1)
      simp only [hc, and_true, StateT.run'_eq, K, completeHistoryState,
        traceExtractionGood, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, hv.1,
        and_true] at ht ⊢
      exact ht
    · simp [hc, prEvent_norm]
  have hbound' :
      prEvent ((simulateQ (gameImpl world.impl (historyImpl (packCodec protocol codec)))
          program).run (a, hs0) >>= fun z =>
        completeHistoryState (packCodec protocol codec) z.2.2 >>= fun filled =>
          (fun b => (event b.1.1 ∧ traceExtractionGood (packCodec protocol codec) b.1.2) ∧
            b.2.CollisionFree) <$> (fun b => (b, z.2.2.table)) <$> K (z.1, (z.2.1, filled))) ≤
      prEvent ((simulateQ (gameImpl world.impl (trackedTotalImpl (packCodec protocol codec)
          (uniformWordSource (packCodec protocol codec)))) program).run (a, ⟨[], {}, ∅, false⟩) >>=
        fun z => do
          let x ← (simulateQ world.withImports.impl
            (nativeCacheExtractionTailRun codec D E (trP z.1)
            (slicePackCacheAll codec z.2.2.cache))).run z.2.1
          pure (event x.1 ∧ traceExtractionGood (packCodec protocol codec) z.2.2)) := by
    dsimp only [hs0] at hbound ⊢
    simpa only [prEvent_map, K, StateT.run'_eq, map_eq_pure_bind, bind_assoc,
      LawfulMonad.pure_bind, Functor.map_map] using hbound
  exact (le_of_eq hlhs_eq).trans ((le_of_eq heq).trans hbound')

end Hops

section IdealToPack

variable [VCVCompatible StmtIn] [VCVCompatible U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

omit [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- **Step 1 (ideal → packed tracked):** bounds the ideal extraction program by the tracked
`packCodec` execution running `nativeCacheExtractionTailRun` on `slicePackCacheAll`, plus the
collision error `(Q + verifierQueryBound U δ H)² / |U|^C`. -/
theorem prEvent_idealExtraction_le_packTracked
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) (Q : Nat)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q)
    (event : StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn → Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
          (fun stmt => (D stmt).reader) (d2sExtractor codec E) adv)}[event z] ≤
      prEvent (world.init >>= fun a =>
        (simulateQ (gameImpl world.impl (trackedTotalImpl (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec))))
          (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
            (packAdversary codec adv))).run (a, ⟨[], {}, ∅, false⟩) >>= fun z =>
        let pOg := (((z.1.1.1.1, ⟨⟨z.1.1.1.2.1.1, (packPathEquiv protocol codec).symm
          z.1.1.1.2.1.2⟩, z.1.1.1.2.2⟩), z.1.1.2), z.1.2)
        (fun outcome => event outcome ∧ traceExtractionGood (packCodec protocol codec) z.2.2) <$>
          (simulateQ world.withImports.impl
            (nativeCacheExtractionTailRun codec D E pOg
              (slicePackCacheAll codec z.2.2.cache))).run' z.2.1) +
      ((Q + verifierQueryBound U δ H : ℕ) : ENNReal) ^ 2 /
        (Fintype.card U : ENNReal) ^ SpongeSize.C U := by
  have hbudget := isQueryBoundP_liftPublic_d2sExtractionProgram_run codec hBudget V D E adv hQ
  have h := prEvent_idealProgram_le_historyGame (codec := packCodec protocol codec) world
    (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
      (fun stmt => (D stmt).reader) (d2sExtractor codec E) adv)
    (Q + verifierQueryBound U δ H) hbudget event
  refine h.trans (add_le_add ?_ le_rfl)
  rw [extractionProgram_eq_nativeExtractionTailRun, dsfsLoggedPrefix_eq_pack]
  unfold playGame
  let _ : ∀ q : ChallengeNode plainRoles (packSpec protocol codec),
      SampleableType (challengeSpec plainRoles (packSpec protocol codec) q) :=
    fun q => (packCodec_challenge_type protocol codec q) ▸
      (inferInstance : SampleableType (Vector U ((packCodec protocol codec).challengeSize q)))
  let _ : ∀ q : ChallengeNode plainRoles (saltedProtocol U δ (packSpec protocol codec)),
      SampleableType (challengeSpec plainRoles (saltedProtocol U δ (packSpec protocol codec)) q) :=
    fun ⟨v, h⟩ => match v, h with
      | .inl _, h => nomatch h
      | .inr ⟨_, q'⟩, h =>
        (packCodec_challenge_type protocol codec ⟨q', h⟩) ▸
          (inferInstance :
            SampleableType (Vector U ((packCodec protocol codec).challengeSize ⟨q', h⟩)))
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, LawfulMonad.pure_bind,
    map_eq_pure_bind, StateT.run'_eq]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ =>
    history_to_packTracked_le codec world V D E adv event a

end IdealToPack

end Interactive.DuplexSponge.RunExtraction
