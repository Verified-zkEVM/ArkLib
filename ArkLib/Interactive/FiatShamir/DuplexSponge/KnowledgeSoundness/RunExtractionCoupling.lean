/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunTraceVerifierLog
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverLog

/-!
# Coupling packed extraction runs with the lazy original-oracle wrapper

Provides the ghost-state coupling used by `RunExtraction`:

* `slicePackCacheAll`: slices every populated entry of a packed word cache back into the original
  `challengeWordSpec` cache (agreeing with `slicePackCache` on any key cover, and with `oc` under
  `PackCacheRel`).
* `traceFromCacheRunState` / `traceFromCacheRunState_append_split`: stateful prefix form of
  `traceFromCacheRun` that preserves the prover `seen` list across concatenation and ignores it on
  uniformly `true`-tagged verifier logs.
* `LazyPendingKeys`, `SeenSpec`, `TraceStateAgree`: collision-free invariants linking the lazy
  wrapper's `pending` list and ghost `seen` set to `honestSqueezeInput` and `traceFromCacheRun`.
* `cachedEagerLazyTraceImpl` / `gameEagerLazyTraceImpl`: extends `cachedEagerLazyGhostImpl` with
  ghost `(cleanTable, seen, pOcLog)`, proved to couple with `trackedTotalImpl (packCodec)` and to
  preserve all extraction invariants.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunExtraction

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun
open RunTraceReplay

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Slicing all entries of a packed word cache -/

section SliceAll

def sliceOneEntry (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (e : RunEntry codec) (n : ChallengeNode plainRoles protocol) (hn : e.node = n)
    (w : Vector U ((packCodec protocol codec).challengeSize q)) :
    Option (Move plainRoles (n.val.position protocol) × Vector U (codec.challengeSize n)) := by
  subst hn
  exact if hle : e.off + codec.challengeSize e.node ≤
      (packCodec protocol codec).challengeSize q then
    let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
      simp [min_eq_left hle])
    some (codec.decode e.node sl, sl)
  else none

/-- Slice every populated packed node in `pc` back into the original `challengeWordSpec` cache.
Zero-length original challenge nodes map to `none` because they never appear in
`packNodeEntries`. -/
noncomputable def slicePackCacheAll (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    (challengeWordSpec StmtIn U δ codec).QueryCache where
  toFn k := by
    classical
    exact if h : ∃ (q : ChallengeNode plainRoles (packSpec protocol codec)) (e : RunEntry codec),
        e ∈ packNodeEntries protocol codec q ∧ e.node = k.2.2 then
      let q := h.choose
      let e := h.choose_spec.choose
      match pc (k.1, k.2.1, q) with
      | none => none
      | some (_, w) => sliceOneEntry codec q e k.2.2 h.choose_spec.choose_spec.2 w
    else none

omit [SpongeUnit U] in
private theorem runEntry_eq_of_node_eq {codec : Codec protocol U}
    {q : ChallengeNode plainRoles (packSpec protocol codec)}
    {e₁ e₂ : RunEntry codec}
    (h₁ : e₁ ∈ packNodeEntries protocol codec q)
    (h₂ : e₂ ∈ packNodeEntries protocol codec q)
    (hn : e₁.node = e₂.node) : e₁ = e₂ := by
  have hnd := packNodeEntries_nodup protocol codec q
  have hgen : ∀ (es : List (RunEntry codec)), (es.map RunEntry.node).Nodup →
      e₁ ∈ es → e₂ ∈ es → e₁.node = e₂.node → e₁ = e₂ := by
    intro es; induction es with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hnd' hm₁ hm₂ heq
      simp only [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hm₁ with rfl | hm₁' <;>
        rcases List.mem_cons.mp hm₂ with rfl | hm₂'
      · rfl
      · exact False.elim (hnd'.1 (heq ▸ List.mem_map_of_mem hm₂'))
      · exact False.elim (hnd'.1 (heq.symm ▸ List.mem_map_of_mem hm₁'))
      · exact ih hnd'.2 hm₁' hm₂' heq
  exact hgen _ hnd h₁ h₂ hn

omit [SpongeUnit U] in
/-- `slicePackCacheAll` agrees with `slicePackCache` pointwise on any key list covering `pc`. -/
theorem slicePackCacheAll_apply_eq_slicePackCache (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles (packSpec protocol codec)))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (hdec : CacheDecodes (packCodec protocol codec) pc)
    (hcov : ∀ k, (pc k).isSome ↔ k ∈ keys)
    (k : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :
    slicePackCacheAll codec pc k = slicePackCache codec keys pc k := by
  rcases k with ⟨stmt, salt, n⟩
  dsimp only [slicePackCacheAll]
  by_cases hex : ∃ (q : ChallengeNode plainRoles (packSpec protocol codec)) (e : RunEntry codec),
      e ∈ packNodeEntries protocol codec q ∧ e.node = n
  · rw [dite_eq_left hex]
    let q := hex.choose
    let e := hex.choose_spec.choose
    have heMem : e ∈ packNodeEntries protocol codec q := hex.choose_spec.choose_spec.1
    have heNode : e.node = n := hex.choose_spec.choose_spec.2
    have hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec q) e heMem
    cases hpc : pc (stmt, salt, q) with
    | none =>
      dsimp only
      have hgen : ∀ (ks : List (StmtIn × Vector U δ ×
            ChallengeNode plainRoles (packSpec protocol codec)))
          (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
          acc (stmt, salt, n) = none →
          ks.foldl (fun oc k' =>
            match pc k' with
            | none => oc
            | some (_, w') => sliceWordInto codec k'.1 k'.2.1 k'.2.2 w' oc) acc
            (stmt, salt, n) = none := by
        intro ks; induction ks with
        | nil => intro _ ha; exact ha
        | cons k' rest ih =>
          intro acc ha; simp only [List.foldl_cons]; apply ih
          cases hpr : pc k' with
          | none => exact ha
          | some pair =>
            rcases pair with ⟨pf, pw⟩
            change sliceWordInto codec k'.1 k'.2.1 k'.2.2 pw acc (stmt, salt, n) = none
            rw [sliceWordInto_of_ne codec k'.1 k'.2.1 k'.2.2 pw acc (stmt, salt, n)
              (fun e' he' hkeq => by
              have hs : stmt = k'.1 := congrArg Prod.fst hkeq
              have hsa : salt = k'.2.1 := congrArg (fun z => z.2.1) hkeq
              have hn' : n = e'.node := congrArg (fun z => z.2.2) hkeq
              have hqeq : q = k'.2.2 := packNodeEntries_disjoint heMem he' (heNode.trans hn')
              have hkeq' : k' = (stmt, salt, q) := by
                rcases k' with ⟨k1, k2, k3⟩; dsimp only at hs hsa hqeq
                subst hs; subst hsa; subst hqeq; rfl
              cases hkeq'
              have : (none : Option _) = some (pf, pw) := hpc.symm.trans hpr
              cases this)]
            exact ha
      exact (hgen keys ∅ rfl).symm
    | some pair =>
      rcases pair with ⟨dec, w⟩
      have hd : (packCodec protocol codec).decode q w = dec := hdec (stmt, salt, q) (dec, w) hpc
      subst hd
      have hkMem : (stmt, salt, q) ∈ keys := (hcov _).mp (by rw [hpc]; rfl)
      obtain ⟨_, hval⟩ := slicePackCache_apply_of_mem codec keys pc (stmt, salt, q) hkMem
        w hpc e heMem
      have hcast : ∀ (n' : ChallengeNode plainRoles protocol) (hn : e.node = n'),
          sliceOneEntry codec q e n' hn w =
          slicePackCache codec keys pc (stmt, salt, n') := by
        intro n' hn; subst hn
        have : sliceOneEntry codec q e e.node rfl w =
            let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
              simp [min_eq_left hle])
            some (codec.decode e.node sl, sl) := by
          simp only [sliceOneEntry, dite_eq_left hle]
        rw [this]
        exact hval.symm
      exact hcast n heNode
  · rw [dite_eq_right hex]
    have hgen : ∀ (ks : List (StmtIn × Vector U δ ×
          ChallengeNode plainRoles (packSpec protocol codec)))
        (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
        acc (stmt, salt, n) = none →
        ks.foldl (fun oc k' =>
          match pc k' with
          | none => oc
          | some (_, w') => sliceWordInto codec k'.1 k'.2.1 k'.2.2 w' oc) acc
          (stmt, salt, n) = none := by
      intro ks; induction ks with
      | nil => intro _ ha; exact ha
      | cons k' rest ih =>
        intro acc ha; simp only [List.foldl_cons]; apply ih
        cases hpr : pc k' with
        | none => exact ha
        | some pair =>
          rcases pair with ⟨pf, pw⟩
          change sliceWordInto codec k'.1 k'.2.1 k'.2.2 pw acc (stmt, salt, n) = none
          rw [sliceWordInto_of_ne codec k'.1 k'.2.1 k'.2.2 pw acc (stmt, salt, n)
            (fun e' he' hkeq =>
            hex ⟨k'.2.2, e', he', (congrArg (fun z => z.2.2) hkeq).symm⟩)]
          exact ha
    exact (hgen keys ∅ rfl).symm

omit [SpongeUnit U] in
/-- `slicePackCacheAll` agrees with `slicePackCache` on any key list covering `pc`'s domain. -/
theorem slicePackCacheAll_eq_slicePackCache (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles (packSpec protocol codec)))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (hdec : CacheDecodes (packCodec protocol codec) pc)
    (hcov : ∀ k, (pc k).isSome ↔ k ∈ keys) :
    slicePackCacheAll codec pc = slicePackCache codec keys pc := by
  ext k v
  rw [show (slicePackCacheAll codec pc).toFn k = (slicePackCache codec keys pc).toFn k from
    slicePackCacheAll_apply_eq_slicePackCache codec keys pc hdec hcov k]

omit [SpongeUnit U] in
/-- Under `PackCacheRel codec pc oc`, `slicePackCacheAll codec pc` agrees with `oc` on every
original entry belonging to any packed node. -/
theorem slicePackCacheAll_eq_of_packCacheRel (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrel : PackCacheRel codec pc oc)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (e : RunEntry codec) (he : e ∈ packNodeEntries protocol codec q) :
    slicePackCacheAll codec pc (stmt, salt, e.node) = oc (stmt, salt, e.node) := by
  have hex : ∃ (q' : ChallengeNode plainRoles (packSpec protocol codec)) (e' : RunEntry codec),
      e' ∈ packNodeEntries protocol codec q' ∧ e'.node = e.node := ⟨q, e, he, rfl⟩
  dsimp only [slicePackCacheAll]
  rw [dite_eq_left hex]
  have hqeq : hex.choose = q :=
    packNodeEntries_disjoint hex.choose_spec.choose_spec.1 he hex.choose_spec.choose_spec.2
  have heeq : hex.choose_spec.choose = e := by
    have hm : hex.choose_spec.choose ∈ packNodeEntries protocol codec q := by
      simpa only [hqeq] using hex.choose_spec.choose_spec.1
    exact runEntry_eq_of_node_eq hm he hex.choose_spec.choose_spec.2
  have haux : ∀ (q' : ChallengeNode plainRoles (packSpec protocol codec))
      (e' : RunEntry codec) (hq' : q' = q) (he' : e' = e) (hn : e'.node = e.node)
      (hle' : e'.off + codec.challengeSize e'.node ≤ (packCodec protocol codec).challengeSize q'),
      (match pc (stmt, salt, q') with
       | none => none
       | some (_, w) => sliceOneEntry codec q' e' e.node hn w) = oc (stmt, salt, e.node) := by
    intro q' e' hq' he' hn hle'; subst hq'; subst he'
    rcases hrel stmt salt q' with ⟨hpcNone, hocNone⟩ | ⟨w, hpcW, hslices⟩
    · rw [hpcNone, hocNone e' he]
    · rw [hpcW]
      simp only [sliceOneEntry, dite_eq_left hle']
      obtain ⟨_, hval⟩ := hslices e' he
      exact hval.symm
  have hle0 : hex.choose_spec.choose.off + codec.challengeSize hex.choose_spec.choose.node ≤
      (packCodec protocol codec).challengeSize hex.choose :=
    contiguous_end_le_total (packNodeEntries_contiguous protocol codec hex.choose)
      hex.choose_spec.choose hex.choose_spec.choose_spec.1
  have hfin := haux hex.choose hex.choose_spec.choose hqeq heeq
    hex.choose_spec.choose_spec.2 hle0
  convert hfin using 1
  cases pc (stmt, salt, hex.choose) <;> rfl

end SliceAll

/-! ## Stateful `traceFromCacheRun` and block-entry logs -/

section TraceRunState

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Log entries of `es` read from `oc` in ascending order. -/
def blockEntriesLog (codec : Codec protocol U)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ) (es : List (RunEntry codec)) :
    QueryLog (ambient + targetSpec StmtIn U δ protocol) :=
  es.filterMap fun e =>
    (oc (stmt, salt, e.node)).map fun r => ⟨.inr (stmt, salt, e.node), r.1⟩

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem blockEntriesLog_eq_of_le (codec : Codec protocol U)
    {oc oc' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (stmt : StmtIn) (salt : Vector U δ) (es : List (RunEntry codec))
    (hdom : ∀ e ∈ es, (oc (stmt, salt, e.node)).isSome) (hle : oc ≤ oc') :
    blockEntriesLog (ambient := ambient) codec oc' stmt salt es =
      blockEntriesLog (ambient := ambient) codec oc stmt salt es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hs := hdom e List.mem_cons_self
    cases hce : oc (stmt, salt, e.node) with
    | none => simp [hce] at hs
    | some val =>
      have hce' : oc' (stmt, salt, e.node) = some val := hle hce
      simp only [blockEntriesLog, List.filterMap_cons, hce, hce', Option.map_some]
      exact congrArg _ (ih fun x hx => hdom x (List.mem_cons_of_mem _ hx))

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem mapM_cache_eq_blockEntriesLog (codec : Codec protocol U)
    {oc oc' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (tag : Bool) (stmt : StmtIn) (salt : Vector U δ) (es : List (RunEntry codec))
    (hdom : ∀ e ∈ es, (oc (stmt, salt, e.node)).isSome)
    (hag : ∀ e ∈ es, oc' (stmt, salt, e.node) = oc (stmt, salt, e.node)) :
    es.mapM (fun e =>
        (oc' (stmt, salt, e.node)).map fun r =>
          (tag, (⟨.inr (stmt, salt, e.node), r.1⟩ :
            Sigma (ambient + targetSpec StmtIn U δ protocol)))) =
      some ((blockEntriesLog (ambient := ambient) codec oc stmt salt es).map (tag, ·)) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hs := hdom e List.mem_cons_self
    cases hce : oc (stmt, salt, e.node) with
    | none => simp [hce] at hs
    | some val =>
      rw [List.mapM_cons, hag e List.mem_cons_self, hce, Option.map_some,
        ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
           (fun x hx => hag x (List.mem_cons_of_mem _ hx))]
      simp [blockEntriesLog, hce]

/-- Stateful version of `traceFromCacheRun`, also returning the updated `seenProverBlocks`. -/
def traceFromCacheRunState (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U) →
      List (CanonicalSpongeState U) →
      Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol) ×
        List (CanonicalSpongeState U))
  | [], seen => some ([], seen)
  | (tag, entry) :: rest, seen =>
    match entry with
    | ⟨.inl q, answer⟩ =>
      (traceFromCacheRunState codec occurrences cache rest seen).map
        fun (tl, s') => ((tag, ⟨.inl q, answer⟩) :: tl, s')
    | ⟨.inr (.inr (.inl input)), _⟩ =>
      match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | .err => none
      | .noResult => traceFromCacheRunState codec occurrences cache rest seen
      | .some recovered =>
        if !tag && recovered.block ≠ 0 && input ∈ seen then
          traceFromCacheRunState codec occurrences cache rest seen
        else
          let seen' := if !tag && recovered.block ≠ 0 then input :: seen else seen
          let entries := blockEntries codec recovered.node recovered.block
          let emitted : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) :=
            entries.mapM fun e =>
              let key := (recovered.stmt, recovered.salt, e.node)
              (cache key).map fun reply => (tag, ⟨.inr key, reply.1⟩)
          match emitted, traceFromCacheRunState codec occurrences cache rest seen' with
          | some head, some (tail, s') => some (head ++ tail, s')
          | _, _ => none
    | _ => traceFromCacheRunState codec occurrences cache rest seen

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem traceFromCacheRunState_fst (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (seen : List (CanonicalSpongeState U)) :
    (traceFromCacheRunState codec occurrences cache log seen).map Prod.fst =
      traceFromCacheRun codec occurrences cache log seen := by
  induction log generalizing seen with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨tag, ⟨q | stmt | input | output, ans⟩⟩
    · simp only [traceFromCacheRunState, traceFromCacheRun, Option.map_map, ← ih seen]
      cases traceFromCacheRunState codec occurrences cache rest seen <;> rfl
    · exact ih seen
    · dsimp only [traceFromCacheRunState, traceFromCacheRun]
      cases backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => rfl
      | noResult => exact ih seen
      | some rec =>
        by_cases hskip : (!tag && rec.block ≠ 0 && input ∈ seen) = true
        · simp only [hskip, ↓reduceIte]; exact ih seen
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          let seen' := if !tag && rec.block ≠ 0 then input :: seen else seen
          rw [← ih seen']
          cases (blockEntries codec rec.node rec.block).mapM (fun e =>
              let key := (rec.stmt, rec.salt, e.node)
              (cache key).map fun reply => (tag, (⟨.inr key, reply.1⟩ :
                Sigma (ambient + targetSpec StmtIn U δ protocol)))) <;>
            cases traceFromCacheRunState codec occurrences cache rest seen' <;> rfl
    · exact ih seen

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem traceFromCacheRunState_append_split (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (l₁ l₂ : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (seen : List (CanonicalSpongeState U))
    {out : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)}
    (h : traceFromCacheRun codec occurrences cache (l₁ ++ l₂) seen = some out) :
    ∃ out₁ seen₁ out₂,
      traceFromCacheRunState codec occurrences cache l₁ seen = some (out₁, seen₁) ∧
      traceFromCacheRun codec occurrences cache l₂ seen₁ = some out₂ ∧
      out = out₁ ++ out₂ := by
  induction l₁ generalizing seen out with
  | nil => exact ⟨[], seen, out, rfl, h, rfl⟩
  | cons head rest ih =>
    rcases head with ⟨tag, ⟨q | stmt | input | output, ans⟩⟩
    · simp only [List.cons_append, traceFromCacheRun, Option.map_eq_some_iff] at h
      obtain ⟨tl, htl, rfl⟩ := h
      obtain ⟨out₁, seen₁, out₂, h1, h2, hEq⟩ := ih seen htl
      exact ⟨(tag, ⟨.inl q, ans⟩) :: out₁, seen₁, out₂, by simp [traceFromCacheRunState, h1],
        h2, by simp [hEq]⟩
    · exact ih seen h
    · simp only [List.cons_append, traceFromCacheRun] at h
      cases hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => simp [hk] at h
      | noResult =>
        simp only [hk] at h
        obtain ⟨out₁, seen₁, out₂, h1, h2, hEq⟩ := ih seen h
        exact ⟨out₁, seen₁, out₂, by simp [traceFromCacheRunState, hk, h1], h2, hEq⟩
      | some rec =>
        simp only [hk] at h
        by_cases hskip : (tag = false ∧ rec.block ≠ 0 ∧ input ∈ seen)
        · have hst : (!tag && rec.block ≠ 0 && input ∈ seen) = true := by
            rcases hskip with ⟨rfl, hb, hi⟩; simp [hb, hi]
          have hst' : (tag = false ∧ ¬rec.block = 0) ∧ input ∈ seen :=
            ⟨⟨hskip.1, hskip.2.1⟩, hskip.2.2⟩
          simp only [hst, ↓reduceIte] at h
          obtain ⟨out₁, seen₁, out₂, h1, h2, hEq⟩ := ih seen h
          refine ⟨out₁, seen₁, out₂, ?_, h2, hEq⟩
          dsimp only [traceFromCacheRunState]
          rw [hk]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq, hst']
          exact h1
        · have hsf : (!tag && rec.block ≠ 0 && input ∈ seen) = false := by
            cases htag : tag <;> by_cases hb : rec.block = 0 <;> by_cases hi : input ∈ seen <;>
              simp_all
          simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h
          let seen' := if !tag && rec.block ≠ 0 then input :: seen else seen
          cases he : (blockEntries codec rec.node rec.block).mapM (fun e =>
              (cache (rec.stmt, rec.salt, e.node)).map fun r =>
                (tag, (⟨.inr (rec.stmt, rec.salt, e.node), r.1⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol)))) with
          | none => simp [he] at h
          | some hd =>
            rw [he] at h
            rw [show (if (!tag && rec.block ≠ 0) then input :: seen else seen) = seen'
                from rfl] at h
            cases htl : traceFromCacheRun codec occurrences cache (rest ++ l₂) seen' with
            | none => simp [htl] at h
            | some tl =>
              rw [htl] at h
              simp only [Option.some.injEq] at h
              subst out
              obtain ⟨out₁, seen₁, out₂, h1, h2, hEq⟩ := ih seen' htl
              refine ⟨hd ++ out₁, seen₁, out₂, ?_, h2, by simp [hEq, List.append_assoc]⟩
              dsimp only [traceFromCacheRunState]
              rw [hk]
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq]
              have hnot : ¬((tag = false ∧ ¬rec.block = 0) ∧ input ∈ seen) :=
                fun ⟨⟨h1', h2'⟩, h3'⟩ => hskip ⟨h1', h2', h3'⟩
              rw [ite_eq_right hnot, he]
              rw [show (if tag = false ∧ ¬rec.block = 0 then input :: seen else seen) = seen'
                  from by dsimp only [seen']; cases tag <;> by_cases hb : rec.block = 0 <;>
                    simp [hb], h1]
    · exact ih seen h

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem traceFromCacheRunState_snoc (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (l : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (e : Bool × Sigma (ambient + duplexSpongeOracle StmtIn U))
    (seen : List (CanonicalSpongeState U)) {out₁ seen₁}
    (h1 : traceFromCacheRunState codec occurrences cache l seen = some (out₁, seen₁)) :
    traceFromCacheRunState codec occurrences cache (l ++ [e]) seen =
      (traceFromCacheRunState codec occurrences cache [e] seen₁).map
        fun (out₂, seen₂) => (out₁ ++ out₂, seen₂) := by
  induction l generalizing seen out₁ seen₁ with
  | nil =>
    simp only [traceFromCacheRunState, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [List.nil_append]
    cases traceFromCacheRunState codec occurrences cache [e] seen <;> simp
  | cons head rest ih =>
    rcases head with ⟨tag, ⟨q | stmt | input | output, ans⟩⟩
    · simp only [traceFromCacheRunState, Option.map_eq_some_iff] at h1
      obtain ⟨⟨tl, s'⟩, htl, hEq⟩ := h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hih := ih seen htl
      conv_lhs => dsimp only [List.cons_append, traceFromCacheRunState]
      rw [hih]
      cases traceFromCacheRunState codec occurrences cache [e] s' <;> rfl
    · exact ih seen h1
    · conv_lhs at h1 => dsimp only [traceFromCacheRunState]
      cases hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => rw [hk] at h1; cases h1
      | noResult =>
        rw [hk] at h1
        have hih := ih seen h1
        conv_lhs => dsimp only [List.cons_append, traceFromCacheRunState]
        rw [hk]
        exact hih
      | some rec =>
        rw [hk] at h1
        by_cases hskip : (tag = false ∧ rec.block ≠ 0 ∧ input ∈ seen)
        · have hst : (!tag && rec.block ≠ 0 && input ∈ seen) = true := by
            rcases hskip with ⟨rfl, hb, hi⟩; simp [hb, hi]
          have hst' : (tag = false ∧ ¬rec.block = 0) ∧ input ∈ seen :=
            ⟨⟨hskip.1, hskip.2.1⟩, hskip.2.2⟩
          simp only [hst, ↓reduceIte] at h1
          have hih := ih seen h1
          conv_lhs => dsimp only [List.cons_append, traceFromCacheRunState]
          rw [hk]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq, hst']
          exact hih
        · have hsf : (!tag && rec.block ≠ 0 && input ∈ seen) = false := by
            cases htag : tag <;> by_cases hb : rec.block = 0 <;> by_cases hi : input ∈ seen <;>
              simp_all
          have hnot : ¬((tag = false ∧ ¬rec.block = 0) ∧ input ∈ seen) :=
            fun ⟨⟨h1', h2'⟩, h3'⟩ => hskip ⟨h1', h2', h3'⟩
          simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h1
          let seen' := if !tag && rec.block ≠ 0 then input :: seen else seen
          cases he : (blockEntries codec rec.node rec.block).mapM (fun x =>
              (cache (rec.stmt, rec.salt, x.node)).map fun r =>
                (tag, (⟨.inr (rec.stmt, rec.salt, x.node), r.1⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol)))) with
          | none => simp [he] at h1
          | some hd =>
            rw [he] at h1
            rw [show (if !tag && rec.block ≠ 0 then input :: seen else seen) = seen'
              from rfl] at h1
            cases htl : traceFromCacheRunState codec occurrences cache rest seen' with
            | none => simp [htl] at h1
            | some pair =>
              rcases pair with ⟨tl, s'⟩
              rw [htl] at h1
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              have hih := ih seen' htl
              conv_lhs => dsimp only [List.cons_append, traceFromCacheRunState]
              rw [hk]
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq, hnot,
                ↓reduceIte, he]
              rw [show (if tag = false ∧ ¬rec.block = 0 then input :: seen else seen) = seen'
                from by dsimp only [seen']; cases tag <;> by_cases hb : rec.block = 0 <;>
                  simp [hb], hih]
              cases traceFromCacheRunState codec occurrences cache [e] s' <;>
                simp [List.append_assoc]
    · exact ih seen h1

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- On a uniformly `true`-tagged verifier log, `traceFromCacheRun` ignores `seen`. -/
theorem traceFromCacheRun_true_seen_irrel (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (vl : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (seen₁ seen₂ : List (CanonicalSpongeState U)) :
    traceFromCacheRun codec occurrences cache (vl.map (true, ·)) seen₁ =
      traceFromCacheRun codec occurrences cache (vl.map (true, ·)) seen₂ := by
  induction vl with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨q | stmt | input | output, ans⟩
    · simp only [List.map_cons, traceFromCacheRun, ih]
    · exact ih
    · simp only [List.map_cons, traceFromCacheRun]
      cases backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => rfl
      | noResult => exact ih
      | some rec => simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
    · exact ih

end TraceRunState

/-! ## `LazyPendingKeys` and `SeenSpec` invariants -/

section PendingSeenInv

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Every entry in `pending` is a distinct honest positive-block squeeze input not yet in `seen`. -/
def LazyPendingKeys (codec : Codec protocol U)
    (pending : List (LazyTailEntry StmtIn U δ codec))
    (table : SpongeTable StmtIn U)
    (seen : List (CanonicalSpongeState U)) : Prop :=
  (∀ l ∈ pending, 0 < l.block ∧
    honestSqueezeInput (packCodec protocol codec) table
      ⟨l.stmt, l.salt, l.packNode, l.block⟩ = some l.output ∧
    l.output ∉ seen) ∧
  (pending.map LazyTailEntry.output).Nodup

/-- `seen` holds exactly the previously popped positive-block honest squeeze inputs, and every
seen state already has a forward lookup entry in `table`. -/
def SeenSpec (codec : Codec protocol U)
    (pending : List (LazyTailEntry StmtIn U δ codec))
    (table : SpongeTable StmtIn U)
    (seen : List (CanonicalSpongeState U)) : Prop :=
  (∀ s ∈ seen, ∃ key : SqueezeKey StmtIn U δ (packSpec protocol codec),
    0 < key.block ∧ honestSqueezeInput (packCodec protocol codec) table key = some s ∧
    s ∉ pending.map LazyTailEntry.output ∧ (table.forwardLookup s).isSome) ∧
  (∀ (key : SqueezeKey StmtIn U δ (packSpec protocol codec)) (s : CanonicalSpongeState U),
    0 < key.block → honestSqueezeInput (packCodec protocol codec) table key = some s →
    s ∈ seen ∨ s ∈ pending.map LazyTailEntry.output)

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem popLazyTailByInput_none_iff (codec : Codec protocol U)
    {ls : List (LazyTailEntry StmtIn U δ codec)} {input : CanonicalSpongeState U} :
    popLazyTailByInput ls input = none ↔ input ∉ ls.map LazyTailEntry.output := by
  induction ls with
  | nil => simp [popLazyTailByInput]
  | cons x xs ih =>
    simp only [popLazyTailByInput, List.map_cons, List.mem_cons, not_or]
    by_cases heq : x.output = input
    · simp [heq]
    · simp [heq, Ne.symm heq, ih]

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem popLazyTailByInput_some_perm (codec : Codec protocol U)
    {ls : List (LazyTailEntry StmtIn U δ codec)} {input : CanonicalSpongeState U}
    {hit : LazyTailEntry StmtIn U δ codec} {rest : List (LazyTailEntry StmtIn U δ codec)}
    (hp : popLazyTailByInput ls input = some (hit, rest)) :
    hit.output = input ∧ ls.Perm (hit :: rest) := by
  induction ls generalizing hit rest with
  | nil => simp [popLazyTailByInput] at hp
  | cons x xs ih =>
    simp only [popLazyTailByInput] at hp
    by_cases heq : x.output = input
    · simp only [heq, ite_true, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp; exact ⟨heq, List.Perm.refl _⟩
    · simp only [heq, ite_false] at hp
      cases hxs : popLazyTailByInput xs input with
      | none => rw [hxs] at hp; cases hp
      | some pair =>
        rcases pair with ⟨hit', rest'⟩
        rw [hxs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨ho, hperm⟩ := ih hxs
        exact ⟨ho, (List.Perm.cons x hperm).trans (List.Perm.swap hit' x rest')⟩

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem honestSqueezeInput_of_block_gt_zero
    (codec : Codec protocol U) {table : SpongeTable StmtIn U}
    {key : SqueezeKey StmtIn U δ (packSpec protocol codec)} {input : CanonicalSpongeState U}
    (hb : 0 < key.block)
    (h : honestSqueezeInput (packCodec protocol codec) table key = some input) :
    ∃ prev, honestSqueezeInput (packCodec protocol codec) table
      ⟨key.stmt, key.salt, key.node, key.block - 1⟩ = some prev ∧
      table.forwardLookup prev = some input := by
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨_, hguard, cap, hcap, start, hstart, sponge, hsponge, hiter⟩ := h
  have hbd : key.block * SpongeSize.R U < (packCodec protocol codec).challengeSize key.node := by
    by_contra hn; simp [hn] at hguard
  have hlt : (key.block - 1) * SpongeSize.R U <
      (packCodec protocol codec).challengeSize key.node := by
    have := Nat.mul_le_mul_right (SpongeSize.R U) (Nat.sub_le key.block 1); omega
  rw [show key.block = (key.block - 1) + 1 by omega] at hiter
  obtain ⟨prev, hprev, hstep⟩ := Option.bind_eq_some_iff.mp hiter
  exact ⟨prev, ⟨(), by simp [hlt], cap, hcap, start, hstart, sponge, hsponge, hprev⟩, hstep⟩

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem honestSqueezeInput_succ_of_forward
    (codec : Codec protocol U) {table : SpongeTable StmtIn U}
    {key : SqueezeKey StmtIn U δ (packSpec protocol codec)}
    {input output : CanonicalSpongeState U}
    (h : honestSqueezeInput (packCodec protocol codec) table key = some input)
    (hbd : (key.block + 1) * SpongeSize.R U <
      (packCodec protocol codec).challengeSize key.node)
    (hfl : table.forwardLookup input = some output) :
    honestSqueezeInput (packCodec protocol codec) table
      ⟨key.stmt, key.salt, key.node, key.block + 1⟩ = some output := by
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨_, _, cap, hcap, start, hstart, sponge, hsponge, hiter⟩ := h
  exact ⟨(), by simp [hbd], cap, hcap, start, hstart, sponge, hsponge,
    Option.bind_eq_some_iff.mpr ⟨input, hiter, hfl⟩⟩

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem honestSqueezeInput_anchor_cap
    (codec : Codec protocol U) {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {key : SqueezeKey StmtIn U δ (packSpec protocol codec)} {s : CanonicalSpongeState U}
    (h : honestSqueezeInput (packCodec protocol codec) table key = some s) :
    ∃ entry ∈ table, entry.sampledCapacity = s.capacitySegment := by
  obtain ⟨_, c0, calls, final, hh, hrun, rfl⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff (packCodec protocol codec) table key s).mp h
  have hst : (startSponge c0).state.capacitySegment = c0 :=
    CanonicalSpongeState.capacitySegment_startState c0 (SpongeSize.R_plus_C_eq_N U)
  have hch : HonestSpongeChain table key.stmt (calls ++ []) final.state.capacitySegment :=
    HonestSpongeChain.runSpongeOps _ (by rw [hst]; exact .start hh) hrun
  obtain ⟨entry, hm, hcap, _⟩ := hch.exists_anchor hcf
  exact ⟨entry, hm, hcap⟩

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem honestSqueezeInput_key_unique
    (codec : Codec protocol U) {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {k₁ k₂ : SqueezeKey StmtIn U δ (packSpec protocol codec)} {s : CanonicalSpongeState U}
    (h₁ : honestSqueezeInput (packCodec protocol codec) table k₁ = some s)
    (h₂ : honestSqueezeInput (packCodec protocol codec) table k₂ = some s) :
    k₁ = k₂ := by
  have ha := packCodec_challengesAligned protocol codec
  have hp₁ := (Codec.parseSqueezeKey_eq_some_iff (packCodec protocol codec) ha hcf s k₁).mpr h₁
  have hp₂ := (Codec.parseSqueezeKey_eq_some_iff (packCodec protocol codec) ha hcf s k₂).mpr h₂
  exact Option.some.inj (hp₁.symm.trans hp₂)

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem honestSqueezeInput_pos_of_fresh_forward
    (codec : Codec protocol U) {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (hfresh : SpongeTable.QueriesFresh (.forward input output :: table))
    (hcf : SpongeTable.CollisionFree (.forward input output :: table))
    {key : SqueezeKey StmtIn U δ (packSpec protocol codec)} {s : CanonicalSpongeState U}
    (hb : 0 < key.block)
    (h : honestSqueezeInput (packCodec protocol codec) (.forward input output :: table) key =
      some s) :
    honestSqueezeInput (packCodec protocol codec) table key = some s ∨
      (s = output ∧
        honestSqueezeInput (packCodec protocol codec) table
          ⟨key.stmt, key.salt, key.node, key.block - 1⟩ = some input) := by
  obtain ⟨prev, hprev, hfl⟩ := honestSqueezeInput_of_block_gt_zero codec hb h
  by_cases hpi : prev = input
  · subst hpi
    right
    rw [SpongeTable.forwardLookup, List.findSome?_cons] at hfl
    simp only [SpongeTableEntry.edge?, ite_true, Option.some.injEq] at hfl
    obtain ⟨entry, hm, hcap⟩ := honestSqueezeInput_anchor_cap codec hcf hprev
    have hinMem : prev.capacitySegment ∈ table.capacities := by
      rcases List.mem_cons.mp hm with rfl | hold
      · exact False.elim (hcf.2.1 (List.mem_singleton.mpr hcap))
      · exact SpongeTable.mem_capacities hold (hcap ▸ List.mem_cons_self ..)
    exact ⟨hfl.symm, Codec.honestSqueezeInput_of_append (packCodec protocol codec)
      (newer := [.forward prev output]) hfresh hcf hprev hinMem⟩
  · left
    rw [SpongeTable.forwardLookup, List.findSome?_cons] at hfl
    simp only [SpongeTableEntry.edge?, Ne.symm hpi, ite_false] at hfl
    have hsMem : s.capacitySegment ∈ table.capacities := by
      rcases SpongeTable.mem_of_forwardLookup_eq_some hfl with hm | hm
      · exact SpongeTable.mem_capacities hm (List.mem_cons_self ..)
      · exact SpongeTable.mem_capacities hm (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact Codec.honestSqueezeInput_of_append (packCodec protocol codec)
      (newer := [.forward input output]) hfresh hcf h hsMem

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem honestSqueezeInput_pos_of_fresh_hash
    (codec : Codec protocol U) {table : SpongeTable StmtIn U}
    {stmt : StmtIn} {cap : Vector U (SpongeSize.C U)}
    (hfresh : SpongeTable.QueriesFresh (.hash stmt cap :: table))
    (hcf : SpongeTable.CollisionFree (.hash stmt cap :: table))
    {key : SqueezeKey StmtIn U δ (packSpec protocol codec)} {s : CanonicalSpongeState U}
    (hb : 0 < key.block)
    (h : honestSqueezeInput (packCodec protocol codec) (.hash stmt cap :: table) key = some s) :
    honestSqueezeInput (packCodec protocol codec) table key = some s := by
  obtain ⟨_, _, hfl⟩ := honestSqueezeInput_of_block_gt_zero codec hb h
  rw [SpongeTable.forwardLookup, List.findSome?_cons] at hfl
  have hsMem : s.capacitySegment ∈ table.capacities := by
    rcases SpongeTable.mem_of_forwardLookup_eq_some hfl with hm | hm
    · exact SpongeTable.mem_capacities hm (List.mem_cons_self ..)
    · exact SpongeTable.mem_capacities hm (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact Codec.honestSqueezeInput_of_append (packCodec protocol codec)
    (newer := [.hash stmt cap]) hfresh hcf h hsMem

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem honestSqueezeInput_pos_of_fresh_inverse
    (codec : Codec protocol U) {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (hfresh : SpongeTable.QueriesFresh (.inverse input output :: table))
    (hcf : SpongeTable.CollisionFree (.inverse input output :: table))
    {key : SqueezeKey StmtIn U δ (packSpec protocol codec)} {s : CanonicalSpongeState U}
    (hb : 0 < key.block)
    (h : honestSqueezeInput (packCodec protocol codec) (.inverse input output :: table) key =
      some s) :
    honestSqueezeInput (packCodec protocol codec) table key = some s := by
  obtain ⟨prev, hprev, hfl⟩ := honestSqueezeInput_of_block_gt_zero codec hb h
  by_cases hpi : prev = input
  · subst hpi
    rw [SpongeTable.forwardLookup, List.findSome?_cons] at hfl
    simp only [SpongeTableEntry.edge?, ite_true, Option.some.injEq] at hfl
    have hfmem := Codec.honestSqueezeInput_forward_mem (packCodec protocol codec) hcf hprev
      (output := output)
      (by rw [SpongeTable.forwardLookup, List.findSome?_cons]; simp [SpongeTableEntry.edge?])
    rcases List.mem_cons.mp hfmem with hc | hold
    · cases hc
    · exact False.elim (hcf.1 (SpongeTable.mem_capacities hold
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · rw [SpongeTable.forwardLookup, List.findSome?_cons] at hfl
    have hfl' : table.forwardLookup prev = some s := by
      dsimp only [SpongeTableEntry.edge?] at hfl
      rw [ite_eq_right (Ne.symm hpi)] at hfl
      exact hfl
    have hsMem : s.capacitySegment ∈ table.capacities := by
      rcases SpongeTable.mem_of_forwardLookup_eq_some hfl' with hm | hm
      · exact SpongeTable.mem_capacities hm (List.mem_cons_self ..)
      · exact SpongeTable.mem_capacities hm (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact Codec.honestSqueezeInput_of_append (packCodec protocol codec)
      (newer := [.inverse input output]) hfresh hcf h hsMem

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem pending_seen_preserved_non_forward
    (codec : Codec protocol U)
    {pending : List (LazyTailEntry StmtIn U δ codec)}
    {table next : SpongeTable StmtIn U} {seen : List (CanonicalSpongeState U)}
    {entry : SpongeTableEntry StmtIn U}
    (hstep : SpongeTable.Recorded table entry next)
    (hfr : next.QueriesFresh) (hcf : next.CollisionFree)
    (hdown : ∀ (key : SqueezeKey StmtIn U δ (packSpec protocol codec)) (s : CanonicalSpongeState U),
      0 < key.block → honestSqueezeInput (packCodec protocol codec) next key = some s →
      honestSqueezeInput (packCodec protocol codec) table key = some s)
    (hpk : LazyPendingKeys codec pending table seen)
    (hss : SeenSpec codec pending table seen) :
    LazyPendingKeys codec pending next seen ∧ SeenSpec codec pending next seen := by
  obtain ⟨newer, hnewer⟩ := hstep.extends
  have hup : ∀ {key : SqueezeKey StmtIn U δ (packSpec protocol codec)} {s},
      honestSqueezeInput (packCodec protocol codec) table key = some s →
      honestSqueezeInput (packCodec protocol codec) next key = some s := fun h => by
    rw [hnewer]; exact honestSqueezeInput_append (packCodec protocol codec)
      (hnewer ▸ hfr) (hnewer ▸ hcf) h
  refine ⟨⟨fun l hl => ?_, hpk.2⟩,
    ⟨fun s hs => ?_, fun key s hb hs => hss.2 key s hb (hdown key s hb hs)⟩⟩
  · obtain ⟨hb, hh, hn⟩ := hpk.1 l hl; exact ⟨hb, hup hh, hn⟩
  · obtain ⟨k, hb, hh, hn, hfl⟩ := hss.1 s hs
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp hfl
    have hfl' := SpongeTable.forwardLookup_append (hnewer ▸ hfr) (hnewer ▸ hcf) ho
    exact ⟨k, hb, hup hh, hn, by rw [hnewer]; simp [hfl']⟩

end PendingSeenInv

/-! ## Ghost-state eager-lazy wrapper with `cleanTable`, `seen`, and `pOcLog` -/

section TraceWrapper

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

/-- Ghost tuple tracking `(cleanTable, seen, pOcLog)` alongside `cachedEagerLazyGhostImpl`. -/
abbrev TraceGhost (StmtIn U : Type) [SpongeSize U] [SpongeUnit U]
    {ι : Type} {ambient : OracleSpec ι} (δ : Nat) {protocol : ProtocolSpec} :=
  SpongeTable StmtIn U × List (CanonicalSpongeState U) ×
    QueryLog (ambient + targetSpec StmtIn U δ protocol)

/-- Step handler identical in distribution to `cachedEagerLazyGhostImpl`, maintaining ghost
`cleanTable`, `seen`, and emitted prover-side `pOcLog`. -/
def cachedEagerLazyTraceImpl (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        TraceGhost (ambient := ambient) StmtIn U δ (protocol := protocol)) ProbComp) where
  toFun
  | .inl stmt => StateT.mk fun (st, pc, oc, tbl, seen, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inl stmt))).run oc
      pure (ans, (st, pc, oc', recordSample tbl (.hash stmt ans), seen, pLog))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((LazyRun.hash codec stmt).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) =>
        pure (ans, ({ wrapper := w, aborted := false }, pc, oc',
          recordSample tbl (.hash stmt ans), seen, pLog))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec (.inl stmt))).run oc'
        pure (ans, ({ st with aborted := true }, pc, oc'',
          recordSample tbl (.hash stmt ans), seen, pLog))
  | .inr (.inl input) => StateT.mk fun (st, pc, oc, tbl, seen, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inr (.inl input)))).run oc
      pure (ans, (st, pc, oc', recordSample tbl (.forward input ans), seen, pLog))
    else
      match popLazyTailByInput st.wrapper.pending input with
      | some (tail, rest) =>
        let (res, oc') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((emitLazyBlock codec input tail.stmt tail.salt tail.packNode
                tail.block tail.carry rest).run st.wrapper).run)).run oc
        match res with
        | some (ans, w) =>
          let add := blockEntriesLog (ambient := ambient) codec oc' tail.stmt tail.salt
            (blockEntries codec tail.packNode tail.block)
          pure (ans, ({ wrapper := w, aborted := false }, pc, oc',
            recordSample tbl (.forward input ans), input :: seen, pLog ++ add))
        | none =>
          let (ans, oc'') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec (.inr (.inl input)))).run oc'
          pure (ans, ({ st with aborted := true }, pc, oc'',
            recordSample tbl (.forward input ans), seen, pLog))
      | none =>
        match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) st.wrapper.table input with
        | .err =>
          let (ans, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec (.inr (.inl input)))).run oc
          pure (ans, ({ st with aborted := true }, pc, oc',
            recordSample tbl (.forward input ans), seen, pLog))
        | .noResult =>
          let (res, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (((LazyRun.ordinaryForward codec input).run st.wrapper).run)).run oc
          match res with
          | some (ans, w) =>
            pure (ans, ({ wrapper := w, aborted := false }, pc, oc',
              recordSample tbl (.forward input ans), seen, pLog))
          | none =>
            let (ans, oc'') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (LazyRun.fallback codec (.inr (.inl input)))).run oc'
            pure (ans, ({ st with aborted := true }, pc, oc'',
              recordSample tbl (.forward input ans), seen, pLog))
        | .some key =>
          if key.block = 0 then
            let (u0, oc1) ←
              (queryCachedEntriesList codec (wordSampler codec)
                key.stmt key.salt (blockEntries codec key.node 0)).run oc
            let (u1, oc2) ←
              (queryCachedEntriesList codec (wordSampler codec)
                key.stmt key.salt (laterEntries codec key.node 0)).run oc1
            let pc' := ghostCacheUpdate codec pc key.stmt key.salt key.node (u0 ++ u1)
            let add := blockEntriesLog (ambient := ambient) codec oc2 key.stmt key.salt
              (blockEntries codec key.node 0)
            match TraceTableOps.inlu st.wrapper.index.p input with
            | some out =>
              pure (out, ({ wrapper := { st.wrapper with
                table := .forward input out :: st.wrapper.table }, aborted := false }, pc', oc2,
                recordSample tbl (.forward input out), seen, pLog ++ add))
            | none =>
              let (res, oc3) ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (((emitLazyBlockZero codec input key.stmt key.salt key.node
                      u0 st.wrapper.pending).run st.wrapper).run)).run oc2
              match res with
              | some (ans, w) =>
                pure (ans, ({ wrapper := w, aborted := false }, pc', oc3,
                  recordSample tbl (.forward input ans), seen, pLog ++ add))
              | none =>
                let (ans, oc4) ←
                  (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (LazyRun.fallback codec (.inr (.inl input)))).run oc3
                pure (ans, ({ st with aborted := true }, pc', oc4,
                  recordSample tbl (.forward input ans), seen, pLog))
          else
            let (res, oc') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((LazyRun.ordinaryForward codec input).run st.wrapper).run)).run oc
            match res with
            | some (ans, w) =>
              pure (ans, ({ wrapper := w, aborted := false }, pc, oc',
                recordSample tbl (.forward input ans), seen, pLog))
            | none =>
              let (ans, oc'') ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (LazyRun.fallback codec (.inr (.inl input)))).run oc'
              pure (ans, ({ st with aborted := true }, pc, oc'',
                recordSample tbl (.forward input ans), seen, pLog))
  | .inr (.inr output) => StateT.mk fun (st, pc, oc, tbl, seen, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inr (.inr output)))).run oc
      pure (ans, (st, pc, oc', recordSample tbl (.inverse ans output), seen, pLog))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((LazyRun.inverse codec output).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) =>
        pure (ans, ({ wrapper := w, aborted := false }, pc, oc',
          recordSample tbl (.inverse ans output), seen, pLog))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec (.inr (.inr output)))).run oc'
        pure (ans, ({ st with aborted := true }, pc, oc'',
          recordSample tbl (.inverse ans output), seen, pLog))

/-- Public game handler pairing `world.impl` and `cachedEagerLazyTraceImpl`, also recording
ambient queries in `pLog`. -/
def gameEagerLazyTraceImpl {σ : Type} (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (worldImpl : QueryImpl ambient (StateT σ ProbComp)) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (σ × (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        TraceGhost (ambient := ambient) StmtIn U δ (protocol := protocol))) ProbComp) where
  toFun
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl q) => StateT.mk fun (a, st, pc, oc, tbl, seen, pLog) => do
      let (ans, a') ← (worldImpl q).run a
      pure (ans, (a', st, pc, oc, tbl, seen, pLog ++ [⟨.inl q, ans⟩]))
  | .inr (.inr q) => StateT.mk fun (a, s) => do
      let (ans, s') ← (cachedEagerLazyTraceImpl codec q).run s
      pure (ans, (a, s'))

/-- Dropping `(tbl, seen, pLog)` from `cachedEagerLazyTraceImpl` gives
`cachedEagerLazyGhostImpl`. -/
theorem cachedEagerLazyTraceImpl_project_ghost (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U) (seen : List (CanonicalSpongeState U))
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol)) :
    (fun r => (r.1, (r.2.1, r.2.2.1, r.2.2.2.1))) <$>
      (cachedEagerLazyTraceImpl codec q).run (st, pc, oc, tbl, seen, pLog) =
    (cachedEagerLazyGhostImpl codec q).run (st, pc, oc) := by
  cases ha : st.aborted
  · rcases q with stmt | input | output
    · simp only [cachedEagerLazyTraceImpl, cachedEagerLazyGhostImpl, StateT.run_mk,
        ha, Bool.false_eq_true, ite_false, _root_.map_bind]
      refine bind_congr fun ⟨res, oc'⟩ => ?_; cases res <;> simp
    · simp only [cachedEagerLazyTraceImpl, cachedEagerLazyGhostImpl, StateT.run_mk,
        ha, Bool.false_eq_true, ite_false]
      cases popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        simp only [_root_.map_bind]
        refine bind_congr fun ⟨res, oc'⟩ => ?_; cases res <;> simp
      | none =>
        cases backtrackSqueezeKey (δ := δ) (packCodec protocol codec) st.wrapper.table input with
        | err => simp only [_root_.map_bind, LawfulApplicative.map_pure]
        | noResult =>
          simp only [_root_.map_bind]
          refine bind_congr fun ⟨res, oc'⟩ => ?_; cases res <;> simp
        | some key =>
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true, _root_.map_bind]
            refine bind_congr fun z0 => bind_congr fun z1 => ?_
            cases TraceTableOps.inlu st.wrapper.index.p input with
            | some _ => simp only [LawfulApplicative.map_pure]
            | none =>
              simp only [_root_.map_bind]
              refine bind_congr fun ⟨res, oc3⟩ => ?_; cases res <;> simp
          · simp only [hk0, ite_false, _root_.map_bind]
            refine bind_congr fun ⟨res, oc'⟩ => ?_; cases res <;> simp
    · simp only [cachedEagerLazyTraceImpl, cachedEagerLazyGhostImpl, StateT.run_mk,
        ha, Bool.false_eq_true, ite_false, _root_.map_bind]
      refine bind_congr fun ⟨res, oc'⟩ => ?_; cases res <;> simp
  · rcases q with _ | _ | _ <;>
      simp only [cachedEagerLazyTraceImpl, cachedEagerLazyGhostImpl, StateT.run_mk,
        ha, ite_true, _root_.map_bind, LawfulApplicative.map_pure]

/-- One step of `cachedEagerLazyTraceImpl` updates `tbl` deterministically by `recordSample`. -/
theorem cachedEagerLazyTraceImpl_tbl_eq (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U) (seen : List (CanonicalSpongeState U))
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    {r} (hr : r ∈ support ((cachedEagerLazyTraceImpl codec q).run
      (st, pc, oc, tbl, seen, pLog))) :
    r.2.2.2.2.1 = recordSample tbl (SpongeTableEntry.ofQuery q r.1) := by
  cases ha : st.aborted
  · rcases q with stmt | input | output
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk,
        ha, Bool.false_eq_true, ite_false, mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, _, hr'⟩ := hr
      cases res with
      | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; rfl
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨_, _, rfl⟩ := hr'; rfl
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk,
        ha, Bool.false_eq_true, ite_false] at hr
      cases hpop : popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        rcases pair with ⟨tail, rest⟩
        simp only [hpop, mem_support_bind_iff] at hr
        obtain ⟨⟨res, oc'⟩, _, hr'⟩ := hr
        cases res with
        | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; rfl
        | none =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
          obtain ⟨_, _, rfl⟩ := hr'; rfl
      | none =>
        rw [hpop] at hr
        cases hb : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
            st.wrapper.table input with
        | err =>
          simp only [hb, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨_, _, rfl⟩ := hr; rfl
        | noResult =>
          simp only [hb, mem_support_bind_iff] at hr
          obtain ⟨⟨res, oc'⟩, _, hr'⟩ := hr
          cases res with
          | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; rfl
          | none =>
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; rfl
        | some key =>
          rw [hb] at hr
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true, mem_support_bind_iff] at hr
            obtain ⟨_, _, _, _, hr'⟩ := hr
            cases hin : TraceTableOps.inlu st.wrapper.index.p input with
            | some _ =>
              simp only [hin, support_pure, Set.mem_singleton_iff] at hr'; subst hr'; rfl
            | none =>
              simp only [hin, mem_support_bind_iff] at hr'
              obtain ⟨⟨res, oc3⟩, _, hr''⟩ := hr'
              cases res with
              | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr''; subst hr''; rfl
              | none =>
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr''
                obtain ⟨_, _, rfl⟩ := hr''; rfl
          · simp only [hk0, ite_false, mem_support_bind_iff] at hr
            obtain ⟨⟨res, oc'⟩, _, hr'⟩ := hr
            cases res with
            | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; rfl
            | none =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk,
        ha, Bool.false_eq_true, ite_false, mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, _, hr'⟩ := hr
      cases res with
      | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; rfl
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨_, _, rfl⟩ := hr'; rfl
  · rcases q with _ | _ | _ <;>
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk,
        ha, ite_true, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr; rfl

/-- Program-level coupling between `trackedTotalImpl (packCodec)` (with `samplePending`) and
`gameEagerLazyTraceImpl`, preserving `withQueryLog` and `table`. -/
theorem simulateQ_trackedPack_evalDistEq_eagerLazyTrace {α σ : Type}
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (worldImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : σ) (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U) (seen : List (CanonicalSpongeState U))
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (hrel : GhostRel codec st pc oc) :
    (do
      let p ← samplePending codec pc st.wrapper.pending
      (simulateQ (gameImpl worldImpl (trackedTotalImpl (packCodec protocol codec)
          (uniformWordSource (packCodec protocol codec)))) program.withQueryLog).run
        (a, ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩)) =ᵈ
    (do
      let r ← (simulateQ (gameEagerLazyTraceImpl codec worldImpl) program.withQueryLog).run
        (a, (st, pc, oc, tbl, seen, pLog))
      let p' ← samplePending codec r.2.2.2.1 r.2.2.1.wrapper.pending
      pure (r.1, (r.2.1, ⟨r.2.2.2.2.2.1, (toPackState r.2.2.1 p').wrapper,
        r.2.2.2.1, r.2.2.1.aborted⟩))) := by
  induction program using OracleComp.inductionOn generalizing a st pc oc tbl seen pLog with
  | pure x =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    exact EvalDistEq.rfl
  | query_bind t next ih =>
    rw [withQueryLog_bind, withQueryLog_query]
    simp only [bind_assoc, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map,
      StateT.run_bind, StateT.run_map, LawfulMonad.pure_bind]
    rcases t with n | q | q
    · have hL0 : ∀ p, (gameImpl worldImpl (trackedTotalImpl (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec))) (.inl n)).run
          (a, ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩) =
          (fun v => (v, (a, ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩))) <$>
            query (spec := unifSpec) n := fun p => by
        change (StateT.lift (query (spec := unifSpec) n)).run _ = _
        rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
      have hR0 : (gameEagerLazyTraceImpl codec worldImpl (.inl n)).run
          (a, (st, pc, oc, tbl, seen, pLog)) =
          (fun v => (v, (a, (st, pc, oc, tbl, seen, pLog)))) <$>
            query (spec := unifSpec) n := by
        change (StateT.lift (query (spec := unifSpec) n)).run _ = _
        rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
      simp only [hL0, hR0, bind_map_left]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun v => ?_
      have hih := (ih v a st pc oc tbl seen pLog hrel).bind_left
        (fun z => (pure (Prod.map id (fun tl => [⟨.inl n, v⟩] ++ tl) z.1, z.2) :
          OracleComp unifSpec _))
      simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using hih
    · have hL0 : ∀ p, (gameImpl worldImpl (trackedTotalImpl (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec))) (.inr (.inl q))).run
          (a, ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩) =
          (fun z => (z.1, (z.2, ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩))) <$>
            (worldImpl q).run a := fun _ => by
        change (do let x ← (worldImpl q).run a; pure (x.1, (x.2, _))) = _
        rw [map_eq_pure_bind]
      have hR0 : (gameEagerLazyTraceImpl codec worldImpl (.inr (.inl q))).run
          (a, (st, pc, oc, tbl, seen, pLog)) =
          (fun z => (z.1, (z.2, (st, pc, oc, tbl, seen, pLog ++ [⟨.inl q, z.1⟩])))) <$>
            (worldImpl q).run a := by
        change (do let x ← (worldImpl q).run a; pure (x.1, (x.2, _))) = _
        rw [map_eq_pure_bind]
      simp only [hL0, hR0, bind_map_left]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun z => ?_
      have hih := (ih z.1 z.2 st pc oc tbl seen (pLog ++ [⟨.inl q, z.1⟩]) hrel).bind_left
        (fun w => (pure (Prod.map id (fun tl => [⟨.inr (.inl q), z.1⟩] ++ tl) w.1, w.2) :
          OracleComp unifSpec _))
      simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using hih
    · have hL0 : ∀ p, (gameImpl worldImpl (trackedTotalImpl (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec))) (.inr (.inr q))).run
          (a, ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩) =
          (fun z => (z.1, (a, z.2))) <$>
            (trackedTotalImpl (packCodec protocol codec)
              (uniformWordSource (packCodec protocol codec)) q).run
              ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩ := fun p => by
        change (do
          let x : (duplexSpongeOracle StmtIn U).Range q ×
            TrackedWordState StmtIn U δ (packCodec protocol codec) ←
            (trackedTotalImpl (packCodec protocol codec)
              (uniformWordSource (packCodec protocol codec)) q).run _
          pure (x.1, (a, x.2))) = _
        rw [map_eq_pure_bind]
      have hR0 : (gameEagerLazyTraceImpl codec worldImpl (.inr (.inr q))).run
          (a, (st, pc, oc, tbl, seen, pLog)) =
          (fun z => (z.1, (a, z.2))) <$>
            (cachedEagerLazyTraceImpl codec q).run (st, pc, oc, tbl, seen, pLog) := by
        change (do
          let x : (duplexSpongeOracle StmtIn U).Range q × _ ←
            (cachedEagerLazyTraceImpl codec q).run (st, pc, oc, tbl, seen, pLog)
          pure (x.1, (a, x.2))) = _
        rw [map_eq_pure_bind]
      simp only [hL0, hR0, bind_map_left]
      have hstep0 := pack_step_evalDistEq_eagerLazyGhost codec q st pc oc hrel
      let fMap := fun (r : (duplexSpongeOracle StmtIn U).Range q ×
          (TotalState StmtIn U ×
            (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)) =>
        (fun (w : (α × (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).QueryLog) ×
            (σ × TrackedWordState StmtIn U δ (packCodec protocol codec))) =>
          (Prod.map id (fun tl => [⟨.inr (.inr q), r.1⟩] ++ tl) w.1, w.2)) <$>
          (simulateQ (gameImpl worldImpl (trackedTotalImpl (packCodec protocol codec)
              (uniformWordSource (packCodec protocol codec)))) (next r.1).withQueryLog).run
            (a, ⟨recordSample tbl (SpongeTableEntry.ofQuery q r.1), r.2.1.wrapper,
              r.2.2, r.2.1.aborted⟩)
      have hL : (do
          let p ← samplePending codec pc st.wrapper.pending
          let z ← (trackedTotalImpl (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec)) q).run
            ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩
          (fun (w : (α × (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).QueryLog) ×
              (σ × TrackedWordState StmtIn U δ (packCodec protocol codec))) =>
            (Prod.map id (fun tl =>
              [(⟨.inr (.inr q), z.1⟩ :
                Sigma (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))] ++ tl) w.1, w.2)) <$>
            (simulateQ (gameImpl worldImpl (trackedTotalImpl (packCodec protocol codec)
                (uniformWordSource (packCodec protocol codec)))) (next z.1).withQueryLog).run
              (a, z.2)) =
        (do
          let p ← samplePending codec pc st.wrapper.pending
          let r ← (cachedPackImpl codec q).run (toPackState st p, pc)
          fMap r) := by
        refine bind_congr fun p => ?_
        have htr : (trackedTotalImpl (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec)) q).run
            ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩ =
          (fun r => (r.1, ⟨recordSample tbl (SpongeTableEntry.ofQuery q r.1),
            r.2.1.wrapper, r.2.2, r.2.1.aborted⟩)) <$>
            (cachedPackImpl codec q).run (toPackState st p, pc) := by
          simp only [trackedTotalImpl, cachedPackImpl, cachedTotalImpl, QueryImpl.mk_apply,
            StateT.run_mk, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
          rfl
        rw [htr, bind_map_left]
      change (do
          let p ← samplePending codec pc st.wrapper.pending
          let z ← (trackedTotalImpl (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec)) q).run
            ⟨tbl, (toPackState st p).wrapper, pc, st.aborted⟩
          (fun (w : (α × (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).QueryLog) ×
              (σ × TrackedWordState StmtIn U δ (packCodec protocol codec))) =>
            (Prod.map id (fun tl =>
              [(⟨.inr (.inr q), z.1⟩ :
                Sigma (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))] ++ tl) w.1, w.2)) <$>
            (simulateQ (gameImpl worldImpl (trackedTotalImpl (packCodec protocol codec)
                (uniformWordSource (packCodec protocol codec)))) (next z.1).withQueryLog).run
              (a, z.2)) =ᵈ _
      rw [hL]
      have hstep := hstep0.bind_left fMap
      simp only [bind_assoc, LawfulMonad.pure_bind] at hstep
      refine hstep.trans ?_
      have hproj := cachedEagerLazyTraceImpl_project_ghost codec q st pc oc tbl seen pLog
      rw [← hproj, bind_map_left]
      refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
      have hrel' : GhostRel codec r.2.1 r.2.2.1 r.2.2.2.1 := by
        have hmem : (r.1, (r.2.1, r.2.2.1, r.2.2.2.1)) ∈
            support ((cachedEagerLazyGhostImpl codec q).run (st, pc, oc)) := by
          rw [← hproj, _root_.support_map]
          exact ⟨r, hr, rfl⟩
        exact cachedEagerLazyGhostImpl_preserves_ghostRel codec q st pc oc hrel hmem
      have htbl := cachedEagerLazyTraceImpl_tbl_eq codec q st pc oc tbl seen pLog hr
      dsimp only [fMap]
      rw [← htbl]
      have hih' := (ih r.1 a r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
        r.2.2.2.2.2.2 hrel').bind_left
        (fun z => (pure (Prod.map id (fun tl => [⟨.inr (.inr q), r.1⟩] ++ tl) z.1, z.2) :
          ProbComp _))
      simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] at hih' ⊢
      convert hih' using 1
      rfl

end TraceWrapper

end Interactive.DuplexSponge.RunExtraction
