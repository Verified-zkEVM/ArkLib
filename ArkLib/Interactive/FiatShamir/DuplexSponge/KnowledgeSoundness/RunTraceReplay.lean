/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunTraceSlots
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeVerifierLog
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeExtractionTail

/-!
# Trace replay and verifier-log readout for `d2sTraceRun`

Completes the replay theory of the block-aware trace translator `d2sTraceRun`:

* `emitBlockEntries_evalDistEq_fillSlots`: processing one block of entries couples with
  `fillSlots` (at most one entry crosses `h.outputs.length * R` and samples `h.fill`).
* `d2sTraceRun_go_evalDistEq_fillSlots` & `d2sTraceRun_evalDistEq_fillHistories`: `d2sTraceRun`
  matches `traceFromCacheRun` on `slicePackCache` applied to `fillHistories` of
  `packCodec protocol codec`.
* `traceFromCacheRun_uniformTag`: preserves a uniform phase tag.
* `traceFromCacheRun_verifierLog_eq` & `restoreZeroVerifierLog_traceFromCacheRun_verifier`:
  on a collision-free verifier execution of the original protocol, `traceFromCacheRun` recovers
  every positive-length challenge entry in chronological order (followed by the ambient decision
  log), and `restoreZeroVerifierLog` restores all zero-length challenge entries (`V(0)`) to yield
  `FiatShamir.verifierLog` with zero `hpos` assumption.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunTraceReplay

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

private theorem nodup_eq_of_mem_of_map_eq {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: rest, hnd, a, b, ha, hb, heq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hb'))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem ha'))
      · exact nodup_eq_of_mem_of_map_eq hnd.2 ha' hb' heq

omit [SpongeSize U] [SpongeUnit U] in
private theorem off_nodup_of_contiguous {codec : Codec protocol U} :
    ∀ {st tt : Nat} {es : List (RunEntry codec)},
      RunEntry.Contiguous st es tt → (es.map RunEntry.off).Nodup
  | _, _, [], _ => List.nodup_nil
  | _, _, a :: as, ⟨_, has⟩ =>
    List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨b, hb, hbEq⟩ := List.mem_map.mp hm
      have := has.off_ge b hb; have := a.pos; omega,
      off_nodup_of_contiguous has⟩

/-! ## Coupling `emitBlockEntries` and `d2sTraceRun` with `fillSlots` -/

section TraceRunCoupling

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  (codec : Codec protocol U)
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
  [SampleableType U]

omit [SpongeSize U] [SpongeUnit U] [SampleableType U] in
private theorem dlookup_singleton_eq {codec : Codec protocol U}
    (k₁ k₂ : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (v₁ : Vector U (codec.challengeSize k₁.2.2))
    (v₂ : Vector U (codec.challengeSize k₂.2.2))
    (h : (none.or (List.dlookup k₁ ([⟨k₂, v₂⟩] : Memo StmtIn U δ codec))) = some v₁) :
    k₁ = k₂ ∧ HEq v₁ v₂ := by
  simp only [Option.none_or, List.dlookup] at h
  by_cases hk : k₂ = k₁
  · subst hk; simp only [dite_true, Option.some.injEq] at h
    exact ⟨rfl, by cases h; rfl⟩
  · simp [hk] at h

/-- Pure cache lookup for one block of entries, mirroring `emitBlockEntries`. -/
def emitHeadOpt
    (tag : Bool) (stmt : StmtIn) (salt : Vector U δ)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (entries : List (RunEntry codec)) :
    Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) :=
  entries.mapM fun e =>
    let k := (stmt, salt, e.node)
    (cache k).map fun reply => (tag, ⟨.inr k, reply.1⟩)

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
  [SampleableType U] in
private theorem evalDistEq_cons_emitHeadOpt
    (tag : Bool) (stmt : StmtIn) (salt : Vector U δ)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (e : RunEntry codec) (es : List (RunEntry codec))
    (word : Vector U (codec.challengeSize e.node))
    (o₂ : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)))
    (hc : cache (stmt, salt, e.node) = some (codec.decode e.node word, word)) :
    let hd : Bool × Sigma (ambient + targetSpec StmtIn U δ protocol) :=
      (tag, ⟨.inr (stmt, salt, e.node), codec.decode e.node word⟩)
    (Option.map (hd :: ·) <$> match emitHeadOpt codec tag stmt salt cache es, o₂ with
      | some h, some t => (pure (some (h ++ t)) :
          ProbComp (Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))))
      | _, _ => pure none) =ᵈ
    match emitHeadOpt codec tag stmt salt cache (e :: es), o₂ with
      | some h, some t => (pure (some (h ++ t)) :
          ProbComp (Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))))
      | _, _ => pure none := by
  intro hd
  change (Option.map (hd :: ·) <$> match emitHeadOpt codec tag stmt salt cache es, o₂ with
      | some h, some t => pure (some (h ++ t)) | _, _ => pure none) =ᵈ _
  have hcons : emitHeadOpt codec tag stmt salt cache (e :: es) =
      (emitHeadOpt codec tag stmt salt cache es).map (hd :: ·) := by
    unfold emitHeadOpt
    rw [List.mapM_cons]
    dsimp only
    rw [hc]
    cases es.mapM (fun x : RunEntry codec =>
      (cache (stmt, salt, x.node)).map fun reply :
          (challengeWordSpec StmtIn U δ codec).Range (stmt, salt, x.node) =>
        ((tag, ⟨.inr (stmt, salt, x.node), reply.1⟩) :
          Bool × Sigma (ambient + targetSpec StmtIn U δ protocol))) <;> rfl
  rw [hcons]
  cases emitHeadOpt codec tag stmt salt cache es <;> cases o₂ <;> rfl

omit [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] in
private theorem simulateQ_cons_emit
    {log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U)}
    (input : CanonicalSpongeState U) (tag : Bool) (stmt : StmtIn) (salt : Vector U δ)
    (block : Nat) (rest : List (RunEntry codec)) (memo : Memo StmtIn U δ codec)
    (hd : Bool × Sigma (ambient + targetSpec StmtIn U δ protocol))
    (K : Memo StmtIn U δ codec → OptionT (OracleComp (Unit →ₒ U))
      (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (do
        let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
          stmt salt block rest memo
        let tail ← K memo'
        pure ((hd :: emitted) ++ tail)).run =
    Option.map (hd :: ·) <$>
      simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
        (do
          let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
            stmt salt block rest memo
          let tail ← K memo'
          pure (emitted ++ tail)).run := by
  rw [OptionT.run_bind, Option.elimM, simulateQ_bind]
  conv_rhs =>
    rw [map_eq_pure_bind, OptionT.run_bind, Option.elimM, simulateQ_bind, bind_assoc]
  refine bind_congr fun o => ?_
  cases o with
  | none => simp [simulateQ_pure]
  | some p =>
    simp only [Option.elim_some, OptionT.run_bind, OptionT.run_pure, Option.elimM,
      simulateQ_bind, bind_assoc]
    refine bind_congr fun x => by cases x <;> simp [simulateQ_pure]

/-- Processing one block of entries in `emitBlockEntries` couples with `fillSlots`. -/
theorem emitBlockEntries_evalDistEq_fillSlots
    {log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (tag : Bool) (input out : CanonicalSpongeState U) (hfwd : .forward input out ∈ table)
    (key : SqueezeKey StmtIn U δ (packSpec protocol codec))
    (hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) (occurrenceTable log) input =
      .some key)
    (entries : List (RunEntry codec))
    (hsub : ∀ e ∈ entries, e ∈ blockEntries codec key.node key.block)
    (remaining : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec)
    (slots : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec))
    (hinv : SlotsInv codec (occurrenceTable log) table remaining memo slots)
    (hsMem : ∃ s ∈ slots, s.history.key = key.wordKey)
    (K : Memo StmtIn U δ codec →
      OptionT (OracleComp (Unit →ₒ U))
        (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)))
    (Kpure : (challengeWordSpec StmtIn U δ codec).QueryCache →
      Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)))
    (hK : ∀ (memo' : Memo StmtIn U δ codec)
        (slots' : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec)),
        SlotsInv codec (occurrenceTable log) table remaining memo' slots' →
        (∀ s ∈ slots', ∃ s₀ ∈ slots, s₀.history.key = s.history.key) →
        (∀ s₀ ∈ slots, ∃ s ∈ slots', s.history.key = s₀.history.key) →
        simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp) (K memo').run =ᵈ
          (do
            let pc ← fillSlots codec slots'
            pure (Kpure (combinedCache codec memo' slots' pc)))) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (do
        let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
          key.stmt key.salt key.block entries memo
        let tail ← K memo'
        pure (emitted ++ tail)).run =ᵈ
      (do
        let pc ← fillSlots codec slots
        let cache := combinedCache codec memo slots pc
        let head := emitHeadOpt (ambient := ambient) codec tag key.stmt key.salt cache entries
        match head, Kpure cache with
        | some h, some t => pure (h ++ t)
        | _, _ => pure none) := by
  induction entries generalizing memo slots with
  | nil =>
    rw [show (do
        let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
          key.stmt key.salt key.block [] memo
        let tail ← K memo'
        pure (emitted ++ tail)) = K memo from by simp [emitBlockEntries]]
    simp only [emitHeadOpt, List.mapM_nil, Option.pure_def]
    have h := hK memo slots hinv (fun s hs => ⟨s, hs, rfl⟩) (fun s hs => ⟨s, hs, rfl⟩)
    refine h.trans (EvalDistEq.bind_right _ fun pc => ?_)
    cases Kpure (combinedCache codec memo slots pc) <;> simp
  | cons e rest ih =>
    have heBlk := hsub e List.mem_cons_self
    obtain ⟨s, hs, hkeyEq⟩ := hsMem
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hs
    have hndPre : s.history.key ∉ pre.map (fun x => x.history.key) := by
      have hnd := List.nodup_append.mp (by
        simpa only [List.map_append, List.map_cons] using hinv.nodup)
      exact fun hm => hnd.2.2 _ hm _ List.mem_cons_self rfl
    have hePack : e ∈ packNodeEntries protocol codec s.history.key.2.2 := by
      have := (List.mem_filter.mp heBlk).1
      rwa [show s.history.key.2.2 = key.node from congrArg (fun z => z.2.2) hkeyEq]
    have hv := hinv.valid s (by simp)
    obtain ⟨hb, _, hchain, hstop⟩ :=
      history_block_chain codec hr hcf s.history hv input out hfwd key hk hkeyEq.symm
    have hkeySt : s.history.key.1 = key.stmt := congrArg Prod.fst hkeyEq
    have hkeySa : s.history.key.2.1 = key.salt := congrArg (fun z => z.2.1) hkeyEq
    have hkeyNo : s.history.key.2.2 = key.node := congrArg (fun z => z.2.2) hkeyEq
    have hle := contiguous_end_le_total
      (packNodeEntries_contiguous protocol codec s.history.key.2.2) e hePack
    have hsameK : (key.stmt, key.salt, e.node) =
        (s.history.key.1, s.history.key.2.1, e.node) := by
      rw [hkeySt, hkeySa]
    let consOpt (hd : Bool × Sigma (ambient + targetSpec StmtIn U δ protocol)) :
        Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) →
        Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) :=
      Option.map (hd :: ·)
    cases hm : memo.dlookup (key.stmt, key.salt, e.node) with
    | some word =>
      let headItem : Bool × Sigma (ambient + targetSpec StmtIn U δ protocol) :=
        (tag, ⟨.inr (key.stmt, key.salt, e.node), codec.decode e.node word⟩)
      have hrest := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) memo (pre ++ s :: post)
        hinv ⟨s, by simp, hkeyEq⟩ hK
      have hlook : lookupEntryOrLookAhead codec (forwardTable log) input
          (key.stmt, key.salt, e.node) (e.off - key.block * SpongeSize.R U) memo =
          pure (word, memo) := by
        simp [lookupEntryOrLookAhead, hm]
      have hrew : simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
          ((do
            let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
              key.stmt key.salt key.block (e :: rest) memo
            let tail ← K memo'
            pure (emitted ++ tail)).run) =
          consOpt headItem <$>
            simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
              ((do
                let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
                  key.stmt key.salt key.block rest memo
                let tail ← K memo'
                pure (emitted ++ tail)).run) := by
        simp only [emitBlockEntries, hlook, bind_assoc, LawfulMonad.pure_bind, List.cons_append]
        exact simulateQ_cons_emit codec input tag key.stmt key.salt key.block rest memo headItem K
      rw [hrew]
      refine (hrest.map (consOpt headItem)).trans ?_
      have hcacheEq : ∀ pc, combinedCache codec memo (pre ++ s :: post) pc
          (key.stmt, key.salt, e.node) = some (codec.decode e.node word, word) := by
        intro pc; unfold combinedCache; rw [QueryCache.union_apply]
        let ans : (challengeWordSpec StmtIn U δ codec).Range (key.stmt, key.salt, e.node) :=
          (codec.decode e.node word, word)
        have hsome : (memoWordCache codec memo).toFn (key.stmt, key.salt, e.node) = some ans := by
          change (memo.dlookup _).map _ = _; rw [hm]; rfl
        rw [hsome, Option.some_or]; rfl
      simp only [_root_.map_bind]
      refine EvalDistEq.bind_right _ fun pc => ?_
      exact evalDistEq_cons_emitHeadOpt codec tag key.stmt key.salt _ e rest word _ (hcacheEq pc)
    | none =>
      by_cases hend : e.off + codec.challengeSize e.node ≤
          s.history.outputs.length * SpongeSize.R U
      · -- Subcase A: completely recorded in `s.history.outputs` (0 coins)
        have hnoCross : ∀ w ∈ support (Prod.fst <$> s.history.fill (packCodec protocol codec)),
            let word : Vector U (codec.challengeSize e.node) :=
              (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
                simp [min_eq_left hle])
            ∃ full : Vector U (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node),
              Lookahead.lookAhead
                (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
                input (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node) =
                pure (.some full) ∧
              (full.drop (e.off - key.block * SpongeSize.R U)).cast (by omega) = word := by
          intro w hw
          rw [_root_.support_map] at hw
          obtain ⟨⟨w', pend'⟩, hwp, rfl⟩ := hw
          exact lookAhead_complete_entrySlice codec hr hcf s.history input key.block hb hchain e
            (by rwa [hkeyNo]) hend w' hwp
        obtain ⟨w₀, hw₀⟩ := OracleComp.support_nonempty
          (Prod.fst <$> s.history.fill (packCodec protocol codec))
        obtain ⟨full, hlook, hslice₀⟩ := hnoCross w₀ hw₀
        let word : Vector U (codec.challengeSize e.node) :=
          (full.drop (e.off - key.block * SpongeSize.R U)).cast (by omega)
        have hwordAll : ∀ w ∈ support (Prod.fst <$> s.history.fill (packCodec protocol codec)),
            word = (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
              simp [min_eq_left hle]) := by
          intro w hw
          obtain ⟨full', hlook', hslice'⟩ := hnoCross w hw
          have hfEq : full = full' := by
            have := Option.some.inj (by simpa using hlook.symm.trans hlook' :
              (some (ExperimentOutput.some full)) = some (ExperimentOutput.some full'))
            exact ExperimentOutput.some.inj this
          dsimp only [word]; rw [hfEq, hslice']
        have hlookStep : lookupEntryOrLookAhead codec (forwardTable log) input
            (key.stmt, key.salt, e.node) (e.off - key.block * SpongeSize.R U) memo =
            pure (word, memo ++ [⟨(key.stmt, key.salt, e.node), word⟩]) := by
          simp [lookupEntryOrLookAhead, hm, hlook, word]
        have hinv' : SlotsInv codec (occurrenceTable log) table remaining
            (memo ++ [⟨(key.stmt, key.salt, e.node), word⟩]) (pre ++ s :: post) := by
          refine ⟨hinv.nodup, hinv.valid, hinv.fixed_mem, ?_, ?_, hinv.cover⟩
          · intro s' hs' e' he' w' hm'
            rw [List.dlookup_append] at hm'
            cases hprev : memo.dlookup (s'.history.key.1, s'.history.key.2.1, e'.node) with
            | some wOld =>
              rw [hprev] at hm'
              have := Option.some.inj hm'; subst this
              exact hinv.memo_agrees s' hs' e' he' wOld hprev
            | none =>
              rw [hprev] at hm'
              obtain ⟨hkeq', hweq⟩ := dlookup_singleton_eq _ _ _ _ hm'
              have hnEq : e'.node = e.node := congrArg (fun z => z.2.2) hkeq'
              have hqEq : s'.history.key.2.2 = s.history.key.2.2 :=
                packNodeEntries_disjoint he' hePack hnEq
              have hs1 : s'.history.key.1 = s.history.key.1 :=
                (congrArg Prod.fst hkeq').trans hkeySt.symm
              have hs2 : s'.history.key.2.1 = s.history.key.2.1 :=
                (congrArg (fun z => z.2.1) hkeq').trans hkeySa.symm
              have hsk : s'.history.key = s.history.key := Prod.ext hs1 (Prod.ext hs2 hqEq)
              have hsEq : s' = s := nodup_eq_of_mem_of_map_eq hinv.nodup hs' (by simp) hsk
              subst hsEq
              have heEq : e' = e := nodup_eq_of_mem_of_map_eq
                (packNodeEntries_nodup protocol codec s'.history.key.2.2) he' hePack hnEq
              subst heEq
              have hw'eq : w' = word := eq_of_heq hweq
              subst hw'eq
              refine ⟨fun wFixed hf => ⟨hle, hwordAll wFixed
                  (hinv.fixed_mem s' (by simp) wFixed hf)⟩,
                fun _ => ⟨hend, fun w hw => ⟨hle, hwordAll w hw⟩⟩⟩
          · intro s' hs' hf' e' he' hgt hlt
            have h := hinv.cross_memo s' hs' hf' e' he' hgt hlt
            rw [List.dlookup_append]
            cases hm0 : memo.dlookup (s'.history.key.1, s'.history.key.2.1, e'.node) with
            | some _ => rfl
            | none => rw [hm0] at h; simp at h
        let headItem : Bool × Sigma (ambient + targetSpec StmtIn U δ protocol) :=
          (tag, ⟨.inr (key.stmt, key.salt, e.node), codec.decode e.node word⟩)
        have hrest := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          (memo ++ [⟨(key.stmt, key.salt, e.node), word⟩]) (pre ++ s :: post)
          hinv' ⟨s, by simp, hkeyEq⟩ hK
        have hrew : simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
            ((do
              let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
                key.stmt key.salt key.block (e :: rest) memo
              let tail ← K memo'
              pure (emitted ++ tail)).run) =
            consOpt headItem <$>
              simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                ((do
                  let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
                    key.stmt key.salt key.block rest
                    (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] : Memo StmtIn U δ codec))
                  let tail ← K memo'
                  pure (emitted ++ tail)).run) := by
          simp only [emitBlockEntries, hlookStep, bind_assoc, LawfulMonad.pure_bind,
            List.cons_append]
          exact simulateQ_cons_emit codec input tag key.stmt key.salt key.block rest _ headItem K
        rw [hrew]
        refine (hrest.map (consOpt headItem)).trans ?_
        simp only [_root_.map_bind]
        refine EvalDistEq.bind_congr_of_support _ fun pc hpc => ?_
        obtain ⟨w, hpcW, hle', hcacheS⟩ := combinedCache_lookup_of_slot codec hinv
          (s := s) (by simp) hePack hpc
        have hwSup : w ∈ support (Prod.fst <$> s.history.fill (packCodec protocol codec)) := by
          obtain ⟨pre', post', hEq'⟩ := List.mem_iff_append.mp (show s ∈ pre ++ s :: post by simp)
          have hnd' := List.nodup_append.mp (by
            have := hinv.nodup; rwa [hEq', List.map_append, List.map_cons] at this)
          have hn' : s.history.key ∉ pre'.map (fun x => x.history.key) :=
            fun hm' => hnd'.2.2 _ hm' _ List.mem_cons_self rfl
          rw [hEq', support_eq_of_evalDistEq (fillSlots_select codec pre' post' s hn')] at hpc
          simp only [fillSlots, mem_support_bind_iff, mem_support_pure_iff] at hpc
          obtain ⟨w', hw', cache', _, hpcEq⟩ := hpc
          rw [hpcEq] at hpcW
          have hself := QueryCache.cacheQuery_self cache' s.history.key
            ((packCodec protocol codec).decode s.history.key.2.2 w', w')
          rw [hself] at hpcW
          have heqW : w' = w := congrArg Prod.snd (Option.some.inj hpcW)
          subst heqW
          cases hf : s.fixed with
          | none => simpa only [slotWord, hf] using hw'
          | some wF =>
            simp only [slotWord, hf, support_pure, Set.mem_singleton_iff] at hw'
            subst hw'
            exact hinv.fixed_mem s (by simp) _ hf
        have hwordEq := hwordAll w hwSup
        have hcombEq : combinedCache codec (memo ++ [⟨(key.stmt, key.salt, e.node), word⟩])
            (pre ++ s :: post) pc = combinedCache codec memo (pre ++ s :: post) pc := by
          unfold combinedCache
          rw [← List.concat_eq_append,
            memoWordCache_append codec memo (key.stmt, key.salt, e.node) word hm]
          ext k'
          by_cases hk' : k' = (key.stmt, key.salt, e.node)
          · subst hk'
            rw [QueryCache.union_apply]
            let ans : (challengeWordSpec StmtIn U δ codec).Range (key.stmt, key.salt, e.node) :=
              (codec.decode e.node word, word)
            have hself : ((memoWordCache codec memo).cacheQuery (key.stmt, key.salt, e.node)
                ans).toFn (key.stmt, key.salt, e.node) = some ans :=
              QueryCache.cacheQuery_self _ _ _
            rw [hself, Option.some_or]
            have hS := hcacheS
            rw [hkeySt, hkeySa] at hS
            rw [← hwordEq] at hS
            have hnone : (memoWordCache codec memo).toFn (key.stmt, key.salt, e.node) = none := by
              change (memo.dlookup _).map _ = none; rw [hm]; rfl
            unfold combinedCache at hS
            rw [QueryCache.union_apply, hnone, Option.none_or] at hS
            rw [QueryCache.union_apply, hnone, Option.none_or, hS]
            exact Iff.rfl
          · rw [QueryCache.union_apply, QueryCache.union_apply]
            have hne := QueryCache.cacheQuery_of_ne (memoWordCache codec memo)
              (codec.decode e.node word, word) hk'
            rw [hne]
        rw [hcombEq]
        have hheadEq : combinedCache codec memo (pre ++ s :: post) pc
            (key.stmt, key.salt, e.node) = some (codec.decode e.node word, word) := by
          have hS := hcacheS
          rw [hkeySt, hkeySa] at hS
          rwa [← hwordEq] at hS
        exact evalDistEq_cons_emitHeadOpt codec tag key.stmt key.salt _ e rest word _ hheadEq
      · -- Subcase B: crosses `s.history.outputs.length * R` (samples `s.history.fill` once)
        push Not at hend
        cases hf : s.fixed with
        | some w₀ =>
          have hlo : e.off < s.history.outputs.length * SpongeSize.R U := by
            have ⟨_, _, hhi⟩ := (mem_blockEntries_iff codec key.node key.block e).mp heBlk
            have hmul : (key.block + 1) * SpongeSize.R U ≤
                s.history.outputs.length * SpongeSize.R U := Nat.mul_le_mul_right _ hb
            omega
          have his := hinv.cross_memo s (by simp) (by simp [hf]) e hePack hend hlo
          rw [← hsameK, hm] at his
          simp at his
        | none =>
          have hcross := lookAhead_cross_evalDistEq_fill codec hr hcf s.history hv input key.block
            hb hchain hstop e (by rwa [hkeyNo]) hend
          have hsel := fillSlots_select codec pre post s hndPre
          have hrewL : simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
              ((do
                let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
                  key.stmt key.salt key.block (e :: rest) memo
                let tail ← K memo'
                pure (emitted ++ tail)).run) =
              ((simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                (Lookahead.lookAhead
                  (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
                  input (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node))) >>=
                fun res => match res with
                  | .err | .noResult => pure none
                  | .some full =>
                    let word : Vector U (codec.challengeSize e.node) :=
                      (full.drop (e.off - key.block * SpongeSize.R U)).cast
                        (Nat.add_sub_cancel_left _ _)
                    consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                      codec.decode e.node word⟩ :
                        Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                      simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                        ((do
                          let (tail, memo'') ← emitBlockEntries codec (forwardTable log) input tag
                            key.stmt key.salt key.block rest
                            (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] :
                              Memo StmtIn U δ codec))
                          let kTail ← K memo''
                          pure (tail ++ kTail)).run)) := by
            have hlift : ∀ {α} (m : OracleComp (Unit →ₒ U) α),
                OptionT.run (liftM m : OptionT (OracleComp (Unit →ₒ U)) α) =
                  Option.some <$> m := fun _ => by simp [monadLift]
            simp only [emitBlockEntries, lookupEntryOrLookAhead, hm, bind_assoc,
              LawfulMonad.pure_bind, List.cons_append]
            rw [OptionT.run_bind, Option.elimM, hlift, simulateQ_bind, simulateQ_map, bind_map_left]
            refine bind_congr fun res => ?_
            cases res with
            | err => simp [OptionT.run_failure, simulateQ_pure]
            | noResult => simp [OptionT.run_failure, simulateQ_pure]
            | some full =>
              simp only [Option.elim_some]
              exact simulateQ_cons_emit codec input tag key.stmt key.salt key.block rest _ _ K
          rw [hrewL]
          have hcross' := hcross.bind_left fun ow =>
            match ow with
            | none => pure none
            | some word =>
              consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                codec.decode e.node word⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                  ((do
                    let (tail, memo'') ← emitBlockEntries codec (forwardTable log) input tag
                      key.stmt key.salt key.block rest
                      (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] : Memo StmtIn U δ codec))
                    let kTail ← K memo''
                    pure (tail ++ kTail)).run)
          rw [bind_map_left] at hcross'
          have heqF : (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
              (Lookahead.lookAhead
                (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
                input (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node)) >>=
              fun res => match res with
                | .err | .noResult => pure none
                | .some full =>
                  let word : Vector U (codec.challengeSize e.node) :=
                    (full.drop (e.off - key.block * SpongeSize.R U)).cast
                      (Nat.add_sub_cancel_left _ _)
                  consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                    codec.decode e.node word⟩ :
                      Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                      ((do
                        let (tail, memo'') ← emitBlockEntries codec (forwardTable log) input tag
                          key.stmt key.salt key.block rest
                          (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] :
                            Memo StmtIn U δ codec))
                        let kTail ← K memo''
                        pure (tail ++ kTail)).run)) =
              (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                (Lookahead.lookAhead
                  (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
                  input (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node)) >>=
                fun res =>
                  match match res with
                    | .some full => some ((full.drop (e.off - key.block * SpongeSize.R U)).cast
                        (Nat.add_sub_cancel_left _ _))
                    | _ => none with
                  | none => pure none
                  | some word =>
                    consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                      codec.decode e.node word⟩ :
                        Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                      simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                        ((do
                          let (tail, memo'') ← emitBlockEntries codec (forwardTable log) input tag
                            key.stmt key.salt key.block rest
                            (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] :
                              Memo StmtIn U δ codec))
                          let kTail ← K memo''
                          pure (tail ++ kTail)).run)) :=
            bind_congr fun res => by cases res <;> rfl
          rw [heqF]
          have hcross'' :
              (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                (Lookahead.lookAhead
                  (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
                  input (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node)) >>=
                fun res =>
                  match match res with
                    | .some full => some ((full.drop (e.off - key.block * SpongeSize.R U)).cast
                        (Nat.add_sub_cancel_left _ _))
                    | _ => none with
                  | none =>
                    (pure none : ProbComp (Option (TaggedLog Bool
                      (ambient + targetSpec StmtIn U δ protocol))))
                  | some word =>
                    consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                      codec.decode e.node word⟩ :
                        Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                      simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                        ((do
                          let (tail, memo'') ← emitBlockEntries codec (forwardTable log) input tag
                            key.stmt key.salt key.block rest
                            (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] :
                              Memo StmtIn U δ codec))
                          let kTail ← K memo''
                          pure (tail ++ kTail)).run)) =ᵈ
              ((s.history.fill (packCodec protocol codec)).map (fun wp =>
                some ((wp.1.extract e.off (e.off + codec.challengeSize e.node)).cast
                  (by simp [min_eq_left hle]))) >>= fun ow =>
                match ow with
                | none =>
                  (pure none : ProbComp (Option (TaggedLog Bool
                    (ambient + targetSpec StmtIn U δ protocol))))
                | some word =>
                  consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                    codec.decode e.node word⟩ :
                      Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                      ((do
                        let (tail, memo'') ← emitBlockEntries codec (forwardTable log) input tag
                          key.stmt key.salt key.block rest
                          (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] :
                            Memo StmtIn U δ codec))
                        let kTail ← K memo''
                        pure (tail ++ kTail)).run)) := by
            have h := hcross'
            have hmap : ∀ {α β : Type} (f : α → β) (m : ProbComp α),
                FreeM.map f m = m >>= fun x => pure (f x) :=
              fun f m => map_eq_pure_bind f m
            rw [hmap, bind_assoc] at h
            simp only [LawfulMonad.pure_bind] at h
            have heq' :
                (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                  (Lookahead.lookAhead
                    (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
                    input (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node)) >>=
                  fun res =>
                    match match res with
                      | .some full => some ((full.drop (e.off - key.block * SpongeSize.R U)).cast
                          (Nat.add_sub_cancel_left _ _))
                      | _ => none with
                    | none =>
                      (pure none : ProbComp (Option (TaggedLog Bool
                        (ambient + targetSpec StmtIn U δ protocol))))
                    | some word =>
                      consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                        codec.decode e.node word⟩ :
                          Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                        simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                          ((do
                            let (tail, memo'') ← emitBlockEntries codec (forwardTable log) input tag
                              key.stmt key.salt key.block rest
                              (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] :
                                Memo StmtIn U δ codec))
                            let kTail ← K memo''
                            pure (tail ++ kTail)).run)) =
                (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                  (Lookahead.lookAhead
                    (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
                    input (e.off - key.block * SpongeSize.R U + codec.challengeSize e.node)) >>=
                  fun res =>
                    match match res with
                      | .some full => some ((full.drop (e.off - key.block * SpongeSize.R U)).cast
                          (Nat.add_sub_cancel_left _ _))
                      | _ => none with
                    | none =>
                      (pure none : ProbComp (Option (TaggedLog Bool
                        (ambient + targetSpec StmtIn U δ protocol))))
                    | some word =>
                      consOpt (tag, (⟨.inr (key.stmt, key.salt, e.node),
                        codec.decode e.node word⟩ :
                          Sigma (ambient + targetSpec StmtIn U δ protocol))) <$>
                        simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                          ((do
                            let __x ← emitBlockEntries codec (forwardTable log) input tag
                              key.stmt key.salt key.block rest
                              (memo ++ ([⟨(key.stmt, key.salt, e.node), word⟩] :
                                Memo StmtIn U δ codec))
                            let kTail ← K __x.2
                            pure (__x.1 ++ kTail)).run)) :=
              bind_congr fun res => by
                cases res with
                | err => rfl
                | noResult => rfl
                | some full =>
                  dsimp only
            rw [heq']
            have h' := h
            rw [show ∀ {α β : Type} (f : α → β) (m : ProbComp α),
                f <$> m = m >>= fun x => pure (f x) from fun f m => map_eq_pure_bind f m,
              bind_assoc] at h'
            simp only [LawfulMonad.pure_bind] at h'
            rw [show ∀ {α β : Type} (f : α → β) (m : ProbComp α),
                FreeM.map f m = m >>= fun x => pure (f x) from fun f m => map_eq_pure_bind f m,
              bind_assoc]
            simp only [LawfulMonad.pure_bind]
            have hpe : ∀ (m' : Memo StmtIn U δ codec),
                ((do
                  let __x ← emitBlockEntries (ambient := ambient) codec (forwardTable log) input tag
                    key.stmt key.salt key.block rest m'
                  match __x with
                  | (t, m) => do let kt ← K m; pure (t ++ kt)) :
                  OptionT (OracleComp (Unit →ₒ U))
                    (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))) =
                (do
                  let __x ← emitBlockEntries (ambient := ambient) codec (forwardTable log) input tag
                    key.stmt key.salt key.block rest m'
                  let kt ← K __x.2
                  pure (__x.1 ++ kt)) := fun _ => bind_congr fun ⟨_, _⟩ => rfl
            refine EvalDistEq.trans ?_ (h'.trans ?_)
            · exact EvalDistEq.bind_right _ fun res => by
                cases res with
                | err => exact EvalDistEq.rfl
                | noResult => exact EvalDistEq.rfl
                | some full => dsimp only; rw [hpe]
            · exact EvalDistEq.bind_right _ fun wp => by rw [hpe]
          refine hcross''.trans ?_
          rw [show ∀ {α β : Type} (f : α → β) (m : ProbComp α),
              FreeM.map f m = m >>= fun x => pure (f x) from fun f m => map_eq_pure_bind f m,
            bind_assoc]
          simp only [LawfulMonad.pure_bind]
          refine EvalDistEq.trans ?_ (hsel.bind_left _).symm
          simp only [fillSlots, slotWord, hf, bind_assoc, LawfulMonad.pure_bind, bind_map_left]
          refine EvalDistEq.bind_congr_of_support _ fun wp hwp => ?_
          let w := wp.1
          have hw : w ∈ support (Prod.fst <$> s.history.fill (packCodec protocol codec)) := by
            rw [_root_.support_map]; exact ⟨wp, hwp, rfl⟩
          let word : Vector U (codec.challengeSize e.node) :=
            (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
              simp [min_eq_left hle])
          let s' : PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec :=
            ⟨s.history, some w⟩
          have hinv' : SlotsInv codec (occurrenceTable log) table remaining
              (memo ++ [⟨(key.stmt, key.salt, e.node), word⟩]) (pre ++ s' :: post) := by
            refine ⟨by simpa only [List.map_append, List.map_cons, s'] using hinv.nodup,
              fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · exact hinv.valid x (List.mem_append_left _ hx)
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact hv
                  · exact hinv.valid x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)),
              fun x hx wF hfF => by
                rcases List.mem_append.mp hx with hx | hx
                · exact hinv.fixed_mem x (List.mem_append_left _ hx) wF hfF
                · rcases List.mem_cons.mp hx with rfl | hx
                  · simp only [s', Option.some.injEq] at hfF; subst hfF; exact hw
                  · exact hinv.fixed_mem x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) wF
                      hfF,
              ?_, ?_,
              fun entry he => by
                have hc := hinv.cover entry he
                rcases entry with ⟨t, ⟨q | st | inp | o, ans⟩⟩ <;> try trivial
                intro rec hk'
                obtain ⟨x, hx, hxk⟩ := hc rec hk'
                rcases List.mem_append.mp hx with hx | hx
                · exact ⟨x, List.mem_append_left _ hx, hxk⟩
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact ⟨s', by simp, hxk⟩
                  · exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hxk⟩⟩
            · intro x hx e' he' w' hm'
              rw [List.dlookup_append] at hm'
              cases hprev : memo.dlookup (x.history.key.1, x.history.key.2.1, e'.node) with
              | some wOld =>
                rw [hprev] at hm'
                have := Option.some.inj hm'; subst this
                rcases List.mem_append.mp hx with hx | hx
                · exact hinv.memo_agrees x (List.mem_append_left _ hx) e' he' wOld hprev
                · rcases List.mem_cons.mp hx with rfl | hx
                  · have hagg := hinv.memo_agrees s (by simp) e' he' wOld hprev
                    have hwo := (hagg.2 hf).2 w hw
                    exact ⟨fun wF hfF => by
                      simp only [s', Option.some.injEq] at hfF; subst hfF; exact hwo,
                      fun hn => by simp [s'] at hn⟩
                  · exact hinv.memo_agrees x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
                      e' he' wOld hprev
              | none =>
                rw [hprev] at hm'
                obtain ⟨hkeq', hweq⟩ := dlookup_singleton_eq _ _ _ _ hm'
                have hnEq : e'.node = e.node := congrArg (fun z => z.2.2) hkeq'
                have hqEq : x.history.key.2.2 = s.history.key.2.2 :=
                  packNodeEntries_disjoint he' hePack hnEq
                have hs1 : x.history.key.1 = s.history.key.1 :=
                  (congrArg Prod.fst hkeq').trans hkeySt.symm
                have hs2 : x.history.key.2.1 = s.history.key.2.1 :=
                  (congrArg (fun z => z.2.1) hkeq').trans hkeySa.symm
                have hxk : x.history.key = s'.history.key :=
                  Prod.ext hs1 (Prod.ext hs2 hqEq)
                have hnd' : ((pre ++ s' :: post).map fun y => y.history.key).Nodup := by
                  simpa only [List.map_append, List.map_cons, s'] using hinv.nodup
                have hxEq : x = s' := nodup_eq_of_mem_of_map_eq hnd' hx (by simp) hxk
                subst hxEq
                have heEq : e' = e := nodup_eq_of_mem_of_map_eq
                  (packNodeEntries_nodup protocol codec s.history.key.2.2) he' hePack hnEq
                subst heEq
                have hw'eq : w' = word := eq_of_heq hweq
                subst hw'eq
                exact ⟨fun wF hfF => by
                  simp only [s', Option.some.injEq] at hfF; subst hfF; exact ⟨hle, rfl⟩,
                  fun hn => by simp [s'] at hn⟩
            · intro x hx hf' e' he' hgt' hlt'
              rcases List.mem_append.mp hx with hx | hx
              · have h := hinv.cross_memo x (List.mem_append_left _ hx) hf' e' he' hgt' hlt'
                rw [List.dlookup_append]
                cases hm0 : memo.dlookup (x.history.key.1, x.history.key.2.1, e'.node) with
                | some _ => rfl
                | none => rw [hm0] at h; simp at h
              · rcases List.mem_cons.mp hx with rfl | hx
                · dsimp only [s'] at hgt' hlt'
                  have heEq : e' = e := by
                    have hcont := packNodeEntries_contiguous protocol codec s.history.key.2.2
                    rcases lt_trichotomy e'.off e.off with hltE | heqE | hgtE
                    · have hleE := off_add_len_le_of_lt_off hcont he' hePack hltE
                      have ⟨_, _, hhi⟩ := (mem_blockEntries_iff codec key.node key.block e).mp heBlk
                      have hmul : (key.block + 1) * SpongeSize.R U ≤
                          s.history.outputs.length * SpongeSize.R U := Nat.mul_le_mul_right _ hb
                      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hgt' hleE)
                        (Nat.le_trans (Nat.le_of_lt hhi) hmul)) (Nat.lt_irrefl _)
                    · exact nodup_eq_of_mem_of_map_eq (off_nodup_of_contiguous hcont)
                        he' hePack heqE
                    · have hleE := off_add_len_le_of_lt_off hcont hePack he' hgtE
                      exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt hleE hlt') hend)
                        (Nat.lt_irrefl _)
                  subst heEq
                  rw [List.dlookup_append, ← hsameK, hm]; simp
                · have h := hinv.cross_memo x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
                    hf' e' he' hgt' hlt'
                  rw [List.dlookup_append]
                  cases hm0 : memo.dlookup (x.history.key.1, x.history.key.2.1, e'.node) with
                  | some _ => rfl
                  | none => rw [hm0] at h; simp at h
          have hsel' := fillSlots_select codec pre post s' hndPre
          let headItem : Bool × Sigma (ambient + targetSpec StmtIn U δ protocol) :=
            (tag, ⟨.inr (key.stmt, key.salt, e.node), codec.decode e.node word⟩)
          have hrest := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            (memo ++ [⟨(key.stmt, key.salt, e.node), word⟩]) (pre ++ s' :: post)
            hinv' ⟨s', by simp, hkeyEq⟩
            (fun m' sl' hinv'' h1 h2 =>
              hK m' sl' hinv''
                (fun x hx => by
                  obtain ⟨y, hy, hyk⟩ := h1 x hx
                  rcases List.mem_append.mp hy with hy | hy
                  · exact ⟨y, List.mem_append_left _ hy, hyk⟩
                  · rcases List.mem_cons.mp hy with rfl | hy
                    · exact ⟨s, by simp, hyk⟩
                    · exact ⟨y, List.mem_append_right _ (List.mem_cons_of_mem _ hy), hyk⟩)
                (fun y hy => by
                  rcases List.mem_append.mp hy with hy | hy
                  · exact h2 y (List.mem_append_left _ hy)
                  · rcases List.mem_cons.mp hy with rfl | hy
                    · exact h2 s' (List.mem_append_right _ List.mem_cons_self)
                    · exact h2 y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))))
          refine (hrest.map (consOpt headItem)).trans ?_
          have hsel'G := hsel'.bind_left fun pc =>
            match emitHeadOpt (ambient := ambient) codec tag key.stmt key.salt
                (combinedCache codec memo (pre ++ s :: post) pc) (e :: rest),
              Kpure (combinedCache codec memo (pre ++ s :: post) pc) with
            | some h, some t => (pure (some (h ++ t)) : ProbComp _)
            | _, _ => pure none
          have hsel'G' : fillSlots codec (pre ++ s' :: post) >>= (fun pc =>
              match emitHeadOpt (ambient := ambient) codec tag key.stmt key.salt
                  (combinedCache codec memo (pre ++ s :: post) pc) (e :: rest),
                Kpure (combinedCache codec memo (pre ++ s :: post) pc) with
              | some h, some t => (pure (some (h ++ t)) : ProbComp _)
              | _, _ => pure none) =ᵈ
            (fillSlots codec (pre ++ post) >>= fun x =>
              match emitHeadOpt (ambient := ambient) codec tag key.stmt key.salt
                  (combinedCache codec memo (pre ++ s :: post)
                    (x.cacheQuery s.history.key
                      ((packCodec protocol codec).decode s.history.key.2.2 w, w))) (e :: rest),
                Kpure (combinedCache codec memo (pre ++ s :: post)
                  (x.cacheQuery s.history.key
                    ((packCodec protocol codec).decode s.history.key.2.2 w, w))) with
              | some h, some t => (pure (some (h ++ t)) : ProbComp _)
              | _, _ => pure none) := by
            refine hsel'G.trans ?_
            simp only [fillSlots, slotWord, s', LawfulMonad.pure_bind, bind_assoc]
            exact EvalDistEq.rfl
          refine EvalDistEq.trans ?_ hsel'G'
          simp only [_root_.map_bind]
          refine EvalDistEq.bind_congr_of_support _ fun pc hpc => ?_
          have hpcW : pc s.history.key =
              some ((packCodec protocol codec).decode s.history.key.2.2 w, w) := by
            rw [support_eq_of_evalDistEq hsel'] at hpc
            simp only [fillSlots, slotWord, s', LawfulMonad.pure_bind, mem_support_bind_iff,
              mem_support_pure_iff] at hpc
            obtain ⟨cache', _, rfl⟩ := hpc
            exact QueryCache.cacheQuery_self _ _ _
          have hcombEq : combinedCache codec (memo ++ [⟨(key.stmt, key.salt, e.node), word⟩])
              (pre ++ s' :: post) pc = combinedCache codec memo (pre ++ s :: post) pc := by
            unfold combinedCache
            have hkeysEq : ((pre ++ s' :: post).map fun x => x.history.key) =
                ((pre ++ s :: post).map fun x => x.history.key) := by simp [s']
            have happ := memoWordCache_append codec memo (key.stmt, key.salt, e.node) word hm
            rw [List.concat_eq_append] at happ
            rw [hkeysEq, happ]
            ext k'
            by_cases hk' : k' = (key.stmt, key.salt, e.node)
            · subst hk'
              let ans : (challengeWordSpec StmtIn U δ codec).Range (key.stmt, key.salt, e.node) :=
                (codec.decode e.node word, word)
              have hself : ((memoWordCache codec memo).cacheQuery (key.stmt, key.salt, e.node)
                  ans).toFn (key.stmt, key.salt, e.node) = some ans :=
                QueryCache.cacheQuery_self _ _ _
              rw [QueryCache.union_apply, hself, Option.some_or]
              have hsl := (slicePackCache_apply_of_mem codec
                ((pre ++ s :: post).map fun x => x.history.key) pc
                s.history.key (by simp) w hpcW e hePack).2
              have hnone : (memoWordCache codec memo).toFn
                  (s.history.key.1, s.history.key.2.1, e.node) = none := by
                change (memo.dlookup _).map _ = _; rw [← hsameK, hm]; rfl
              rw [hkeySt, hkeySa] at hnone hsl
              rw [QueryCache.union_apply, hnone, Option.none_or, hsl]
              exact Iff.rfl
            · rw [QueryCache.union_apply, QueryCache.union_apply]
              have hne := QueryCache.cacheQuery_of_ne (memoWordCache codec memo)
                (codec.decode e.node word, word) hk'
              rw [hne]
          rw [hcombEq]
          have hheadEq : combinedCache codec memo (pre ++ s :: post) pc
              (key.stmt, key.salt, e.node) = some (codec.decode e.node word, word) := by
            unfold combinedCache
            rw [QueryCache.union_apply]
            have hsl := (slicePackCache_apply_of_mem codec
              ((pre ++ s :: post).map fun x => x.history.key) pc
              s.history.key (by simp) w hpcW e hePack).2
            have hnone : (memoWordCache codec memo).toFn
                (s.history.key.1, s.history.key.2.1, e.node) = none := by
              change (memo.dlookup _).map _ = _; rw [← hsameK, hm]; rfl
            rw [hkeySt, hkeySa] at hnone hsl
            rw [hnone, Option.none_or, hsl]
          dsimp only [consOpt]
          exact evalDistEq_cons_emitHeadOpt codec tag key.stmt key.salt _ e rest word _ hheadEq

/-- `d2sTraceRun.go` couples with `fillSlots` and `traceFromCacheRun` on `combinedCache`. -/
theorem d2sTraceRun_go_evalDistEq_fillSlots
    {log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (remaining : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (hsub : ∀ e ∈ remaining, match e.2 with
      | ⟨.inr (.inr (.inl input)), out⟩ =>
        ∀ rec, backtrackSqueezeKey (δ := δ) (packCodec protocol codec) (occurrenceTable log)
          input = .some rec → .forward input out ∈ table
      | _ => True)
    (memo : Memo StmtIn U δ codec) (seen : List (CanonicalSpongeState U))
    (slots : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec))
    (hinv : SlotsInv codec (occurrenceTable log) table remaining memo slots) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (d2sTraceRun.go codec (occurrenceTable log) (forwardTable log) remaining memo seen).run =ᵈ
      (do
        let pc ← fillSlots codec slots
        pure (traceFromCacheRun codec (occurrenceTable log)
          (combinedCache codec memo slots pc) remaining seen)) := by
  induction remaining generalizing memo seen slots with
  | nil =>
    simp only [d2sTraceRun.go, traceFromCacheRun, OptionT.run_pure, simulateQ_pure]
    exact (EvalDistEq.bind_const (fillSlots codec slots)
      (pure (some ([] : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))))).symm
  | cons head rest ih =>
    have hinvRest : SlotsInv codec (occurrenceTable log) table rest memo slots :=
      ⟨hinv.nodup, hinv.valid, hinv.fixed_mem, hinv.memo_agrees, hinv.cross_memo,
        fun e he => hinv.cover e (List.mem_cons_of_mem _ he)⟩
    have hsubRest : ∀ e ∈ rest, match e.2 with
        | ⟨.inr (.inr (.inl input)), out⟩ =>
          ∀ rec, backtrackSqueezeKey (δ := δ) (packCodec protocol codec) (occurrenceTable log)
            input = .some rec → .forward input out ∈ table
        | _ => True := fun e he => hsub e (List.mem_cons_of_mem _ he)
    rcases head with ⟨tag, ⟨q | stmt | input | output, ans⟩⟩
    · simp only [d2sTraceRun.go, traceFromCacheRun, OptionT.run_bind, Option.elimM,
        simulateQ_bind, OptionT.run_pure]
      have hih0 := ih hsubRest memo seen slots hinvRest
      let f : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) →
          ProbComp (Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))) :=
        fun o => Option.elim o (pure none) fun tl => pure (some ((tag, ⟨.inl q, ans⟩) :: tl))
      have hrewF : (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
          (d2sTraceRun.go codec (occurrenceTable log) (forwardTable log) rest memo seen).run >>=
          fun o => simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
            (o.elim (pure none) fun tl => pure (some ((tag, ⟨.inl q, ans⟩) :: tl)))) =
          (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
            (d2sTraceRun.go codec (occurrenceTable log) (forwardTable log) rest memo seen).run >>=
            f) :=
        bind_congr fun o => by cases o <;> simp [f, simulateQ_pure]
      rw [hrewF]
      refine (hih0.bind_left f).trans ?_
      rw [bind_assoc]
      refine EvalDistEq.bind_right _ fun pc => ?_
      cases traceFromCacheRun codec (occurrenceTable log) (combinedCache codec memo slots pc)
        rest seen <;> simp [f]
    · exact ih hsubRest memo seen slots hinvRest
    · dsimp only [d2sTraceRun.go, traceFromCacheRun]
      cases hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
          (occurrenceTable log) input with
      | err =>
        have h : _ =ᵈ _ := EvalDistEq.bind_const (fillSlots codec slots)
          (pure (none : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))))
        exact h.symm
      | noResult =>
        exact ih hsubRest memo seen slots hinvRest
      | some key =>
        have hfwd : .forward input ans ∈ table := hsub _ List.mem_cons_self key hk
        by_cases hskip : (!tag && key.block ≠ 0 && input ∈ seen) = true
        · simp only [hskip, ↓reduceIte]
          exact ih hsubRest memo seen slots hinvRest
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          let seen' := if !tag && key.block ≠ 0 then input :: seen else seen
          have hsMem := hinv.cover _ List.mem_cons_self key hk
          have hcomp := emitBlockEntries_evalDistEq_fillSlots codec hr hcf tag input ans hfwd key hk
            (blockEntries codec key.node key.block) (fun _ h => h) rest memo slots hinvRest hsMem
            (fun memo' => d2sTraceRun.go codec (occurrenceTable log) (forwardTable log)
              rest memo' seen')
            (fun cache => traceFromCacheRun codec (occurrenceTable log) cache rest seen')
            (fun m' sl' hinv' _ _ => ih hsubRest m' seen' sl' hinv')
          have hpairEq :
              (do
                let __x ← emitBlockEntries codec (forwardTable log) input tag
                  key.stmt key.salt key.block (blockEntries codec key.node key.block) memo
                let tail ← d2sTraceRun.go codec (occurrenceTable log) (forwardTable log)
                  rest __x.2 seen'
                pure (__x.1 ++ tail)) =
              (do
                let (emitted, memo') ← emitBlockEntries codec (forwardTable log) input tag
                  key.stmt key.salt key.block (blockEntries codec key.node key.block) memo
                let tail ← d2sTraceRun.go codec (occurrenceTable log) (forwardTable log)
                  rest memo' seen'
                pure (emitted ++ tail)) := by
            refine bind_congr fun ⟨_, _⟩ => rfl
          rw [hpairEq]
          exact hcomp.trans (EvalDistEq.bind_right _ fun pc => by
            let hd := emitHeadOpt (ambient := ambient) codec tag key.stmt key.salt
              (combinedCache codec memo slots pc) (blockEntries codec key.node key.block)
            let tl := traceFromCacheRun codec (occurrenceTable log)
              (combinedCache codec memo slots pc) rest seen'
            change (match hd, tl with
                | some h, some t => (pure (some (h ++ t)) : ProbComp _)
                | _, _ => pure none) =ᵈ
              pure (match hd, tl with | some h, some t => some (h ++ t) | _, _ => none)
            cases hd <;> cases tl <;> rfl)
    · exact ih hsubRest memo seen slots hinvRest

/-- Main trace-replay theorem: `d2sTraceRun` on a recorded collision-free log has the exact
distribution of `traceFromCacheRun` on `slicePackCache` applied to `fillHistories` of
`packCodec protocol codec`. -/
theorem d2sTraceRun_evalDistEq_fillHistories
    (log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (histories : List (SqueezeHistory StmtIn U δ (packSpec protocol codec)))
    (hnd : (histories.map SqueezeHistory.key).Nodup)
    (hvalid : ∀ h ∈ histories, h.Valid (packCodec protocol codec) table)
    (hcover : ∀ entry ∈ log, match entry.2 with
      | ⟨.inr (.inr (.inl input)), _⟩ =>
        ∀ rec, backtrackSqueezeKey (δ := δ) (packCodec protocol codec) (occurrenceTable log)
          input = .some rec → ∃ h ∈ histories, h.key = rec.wordKey
      | _ => True)
    (hsub : ∀ entry ∈ log, match entry.2 with
      | ⟨.inr (.inr (.inl input)), out⟩ =>
        ∀ rec, backtrackSqueezeKey (δ := δ) (packCodec protocol codec) (occurrenceTable log)
          input = .some rec → .forward input out ∈ table
      | _ => True) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (d2sTraceRun (δ := δ) codec log).run =ᵈ
      (do
        let completed ← fillHistories (packCodec protocol codec) histories
        pure (traceFromCacheRun codec (occurrenceTable log)
          (slicePackCache codec (histories.map SqueezeHistory.key) completed.1) log [])) := by
  let slots : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec) :=
    histories.map fun h => ⟨h, none⟩
  have hinv : SlotsInv codec (occurrenceTable log) table log [] slots :=
    { nodup := by simpa [slots, List.map_map, Function.comp_def] using hnd
      valid := fun s hs => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hs; exact hvalid h hh
      fixed_mem := fun _ hs _ hf => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; cases hf
      memo_agrees := fun _ _ _ _ _ hm => by simp at hm
      cross_memo := fun _ hs hf => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; simp at hf
      cover := fun entry he => by
        have hc := hcover entry he
        rcases entry with ⟨t, ⟨q | st | inp | o, ans⟩⟩ <;> try trivial
        intro rec hk
        obtain ⟨h, hh, hhk⟩ := hc rec hk
        exact ⟨⟨h, none⟩, List.mem_map_of_mem hh, hhk⟩ }
  have hcomb : ∀ pc, combinedCache codec [] slots pc =
      slicePackCache codec (histories.map SqueezeHistory.key) pc := by
    intro pc; ext k
    simp only [combinedCache, QueryCache.union_apply]
    have hnone : (memoWordCache codec []).toFn k = none := rfl
    rw [hnone, Option.none_or]
    simp [slots, List.map_map, Function.comp_def]
  have hgo := d2sTraceRun_go_evalDistEq_fillSlots codec hr hcf log hsub [] [] slots hinv
  refine hgo.trans ?_
  simp only [hcomb, show fillSlots codec slots =
    Prod.fst <$> fillHistories (packCodec protocol codec) histories from
      fillSlots_pending_eq codec histories, bind_map_left]
  exact EvalDistEq.rfl

end TraceRunCoupling

end Interactive.DuplexSponge.RunTraceReplay
