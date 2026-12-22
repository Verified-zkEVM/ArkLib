/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.RunSpecBridge
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.Extractor

/-!
# Block-aware trace translation and generic DSFS extractor

Extends `TraceTransform.d2sTrace` and `d2sAlignedExtractor` to arbitrary `ProtocolSpec` trees and
`Codec`s (removing `ChallengesAligned` and `hpos`) using the internal run-packed view from
`RunSpec`:

* `blockEntries`: the positive-length original challenge nodes in a packed node whose start offset
  lies in block `b` (`[b * R, (b + 1) * R)`).
* `d2sTraceRun`: computable block-aware trace translator calling `backtrackSqueezeKey` on
  `packCodec protocol codec`. Repeated prover occurrences (`tag = false`) at blocks `b > 0` are
  skipped via `seenProverBlocks` to match `lazyPack`, while verifier occurrences (`tag = true`)
  are always preserved.
* `traceFromCacheRun`: pure cache-backed counterpart of `d2sTraceRun` for the extraction proof.
* `d2sExtractor`: computable straight-line DSFS extractor for arbitrary protocols and codecs,
  restoring zero-length challenge entries (`V(0)`) deterministically via `restoreZeroVerifierLog`
  with zero sponge queries and zero `hpos` assumption.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS DSTraceStorage TraceTransform

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Block partitioning of packed run entries -/

/-- Original positive-length challenge nodes of packed node `q` starting in block `block`,
in ascending offset order. -/
def blockEntries (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) (block : Nat) :
    List (RunEntry codec) :=
  (packNodeEntries protocol codec q).filter fun e =>
    decide (block * SpongeSize.R U ≤ e.off ∧ e.off < (block + 1) * SpongeSize.R U)

omit [SpongeUnit U] in
/-- Every entry in `blockEntries` starts in `[block * R, (block + 1) * R)`. -/
theorem mem_blockEntries_iff (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) (block : Nat)
    (e : RunEntry codec) :
    e ∈ blockEntries codec q block ↔
      e ∈ packNodeEntries protocol codec q ∧
        block * SpongeSize.R U ≤ e.off ∧ e.off < (block + 1) * SpongeSize.R U := by
  simp [blockEntries]

omit [SpongeSize U] [SpongeUnit U] in
/-- Every entry in a contiguous list has offset at least the list's starting offset. -/
theorem RunEntry.Contiguous.off_ge {codec : Codec protocol U} :
    ∀ {start total : Nat} {entries : List (RunEntry codec)},
      RunEntry.Contiguous start entries total → ∀ x ∈ entries, start ≤ x.off
  | _, _, [], _, _, hx => nomatch hx
  | start, _, e :: rest, hc, x, hx => by
    obtain ⟨hoff, hrest⟩ := hc
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := hrest.off_ge x hx'
      have := e.pos
      omega

omit [SpongeSize U] [SpongeUnit U] in
/-- A contiguous list of entries with strictly increasing offsets has at most `b - a` entries
with offset in `[a, b)`. -/
theorem contiguous_filter_range_length_le {codec : Codec protocol U} :
    ∀ {start total a b : Nat} {entries : List (RunEntry codec)},
      RunEntry.Contiguous start entries total → a ≤ start →
      (entries.filter fun e => decide (a ≤ e.off ∧ e.off < b)).length ≤ b - a
  | _, _, _, _, [], _, _ => by simp
  | start, total, a, b, e :: rest, hc, ha => by
    obtain ⟨hoff, hrest⟩ := hc
    have hpos := e.pos
    by_cases hlt : start < b
    · have hih := contiguous_filter_range_length_le (a := start + codec.challengeSize e.node)
        (b := b) hrest le_rfl
      have hsub : (rest.filter fun x => decide (a ≤ x.off ∧ x.off < b)) =
          (rest.filter fun x =>
            decide (start + codec.challengeSize e.node ≤ x.off ∧ x.off < b)) := by
        refine List.filter_congr fun x hx => ?_
        have hge : start + codec.challengeSize e.node ≤ x.off := by
          have := hrest.off_ge x hx; omega
        simp only [decide_eq_decide]
        omega
      rw [List.filter_cons, decide_eq_true ⟨by omega, by omega⟩, ite_eq_left rfl,
        List.length_cons, hsub]
      omega
    · have hnil : rest.filter (fun x => decide (a ≤ x.off ∧ x.off < b)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx => ?_
        have hge : start + codec.challengeSize e.node ≤ x.off := by
          have := hrest.off_ge x hx; omega
        simp only [decide_eq_true_eq, not_and, not_lt]
        intro _
        omega
      rw [List.filter_cons, decide_eq_false (by omega), ite_eq_right (by decide), hnil]
      simp

omit [SpongeUnit U] in
/-- Each block of a packed node triggers at most `min R k` original positive-length queries
under `HasMaxPosRunLen protocol codec k`. -/
theorem blockEntries_length_le (codec : Codec protocol U) {k : Nat}
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) (block : Nat) :
    (blockEntries codec q block).length ≤ min (SpongeSize.R U) k := by
  refine le_min ?_ ?_
  · have hcont := packNodeEntries_contiguous protocol codec q
    have hgen : ∀ {s t : Nat} {es : List (RunEntry codec)},
        RunEntry.Contiguous s es t →
        (es.filter fun e =>
          decide (block * SpongeSize.R U ≤ e.off ∧ e.off < (block + 1) * SpongeSize.R U)).length ≤
          SpongeSize.R U := by
      intro s t es hc
      induction es generalizing s with
      | nil => simp
      | cons e rest ih =>
        obtain ⟨hoff, hrest⟩ := hc
        by_cases ha : block * SpongeSize.R U ≤ s
        · have h := contiguous_filter_range_length_le (a := block * SpongeSize.R U)
            (b := (block + 1) * SpongeSize.R U) (start := s) (entries := e :: rest)
            ⟨hoff, hrest⟩ ha
          have hsub : (block + 1) * SpongeSize.R U - block * SpongeSize.R U = SpongeSize.R U := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        · rw [List.filter_cons, decide_eq_false (by omega), ite_eq_right (by decide)]
          exact ih hrest
    exact hgen hcont
  · exact (List.length_filter_le _ _).trans (packNodeEntries_length_le hK q)

omit [SpongeUnit U] in
/-- Distinct blocks of the same packed node contain disjoint entries. -/
theorem blockEntries_disjoint (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    {b₁ b₂ : Nat} (hne : b₁ ≠ b₂) {e : RunEntry codec}
    (h₁ : e ∈ blockEntries codec q b₁) (h₂ : e ∈ blockEntries codec q b₂) : False := by
  have ⟨_, ha₁, hb₁⟩ := (mem_blockEntries_iff codec q b₁ e).mp h₁
  have ⟨_, ha₂, hb₂⟩ := (mem_blockEntries_iff codec q b₂ e).mp h₂
  have hdiv₁ : e.off / SpongeSize.R U = b₁ := by
    have hR := SpongeSize.R_pos U
    exact Nat.div_eq_of_lt_le ha₁ hb₁
  have hdiv₂ : e.off / SpongeSize.R U = b₂ := by
    have hR := SpongeSize.R_pos U
    exact Nat.div_eq_of_lt_le ha₂ hb₂
  exact hne (hdiv₁.symm.trans hdiv₂)

/-! ## Computable block-aware trace translation -/

section TraceRun

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Slice `len` symbols from `word` starting at `shift`, drawing via LookAhead on a memo miss. -/
def lookupEntryOrLookAhead (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (shift : Nat) (memo : Memo StmtIn U δ codec) :
    OptionT (OracleComp (Unit →ₒ U))
      (Vector U (codec.challengeSize key.2.2) × Memo StmtIn U δ codec) := do
  match memo.dlookup key with
  | some word => pure (word, memo)
  | none =>
    let len := codec.challengeSize key.2.2
    let index := ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog
    match ← liftM (Lookahead.lookAhead index.p input (shift + len)) with
    | .err | .noResult => failure
    | .some full =>
      let word : Vector U len := (full.drop shift).cast (by omega)
      pure (word, memo ++ [⟨key, word⟩])

/-- Process the entries of one block in ascending offset order, emitting decoded challenges. -/
def emitBlockEntries (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U)
    (tag : Tag) (stmt : StmtIn) (salt : Vector U δ) (block : Nat) :
    List (RunEntry codec) → Memo StmtIn U δ codec →
      OptionT (OracleComp (Unit →ₒ U))
        (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol) × Memo StmtIn U δ codec)
  | [], memo => pure ([], memo)
  | e :: rest, memo => do
    let key := (stmt, salt, e.node)
    let shift := e.off - block * SpongeSize.R U
    let (word, memo') ← lookupEntryOrLookAhead codec table input key shift memo
    let answer := codec.decode e.node word
    let (tail, memo'') ← emitBlockEntries codec table input tag stmt salt block rest memo'
    pure ((tag, ⟨.inr key, answer⟩) :: tail, memo'')

/-- Computable block-aware DSFS trace translator. Calls `backtrackSqueezeKey` on the internal
run-packed codec `packCodec protocol codec`. Repeated prover queries (`tag = false`) at blocks
`b > 0` are omitted using `seenProverBlocks`, while verifier queries (`tag = true`) are always
retained. -/
def d2sTraceRun (codec : Codec protocol U)
    (log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U)) :
    OptionT (OracleComp (Unit →ₒ U))
      (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) := do
  let occurrences := occurrenceTable log
  let table := forwardTable log
  let rec go (remaining : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
      (memo : Memo StmtIn U δ codec) (seenProverBlocks : List (CanonicalSpongeState U)) :
      OptionT (OracleComp (Unit →ₒ U))
        (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) := do
    match remaining with
    | [] => pure []
    | (tag, entry) :: rest =>
      match entry with
      | ⟨.inl q, answer⟩ =>
        pure ((tag, ⟨.inl q, answer⟩) :: (← go rest memo seenProverBlocks))
      | ⟨.inr (.inr (.inl input)), _⟩ =>
        match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
        | .err => failure
        | .noResult => go rest memo seenProverBlocks
        | .some recovered =>
          if !tag && recovered.block ≠ 0 && input ∈ seenProverBlocks then
            go rest memo seenProverBlocks
          else
            let seen' := if !tag && recovered.block ≠ 0 then input :: seenProverBlocks
              else seenProverBlocks
            let entries := blockEntries codec recovered.node recovered.block
            let (emitted, memo') ← emitBlockEntries codec table input tag
              recovered.stmt recovered.salt recovered.block entries memo
            pure (emitted ++ (← go rest memo' seen'))
      | _ => go rest memo seenProverBlocks
  go log [] []

/-- Pure cache-backed counterpart of `d2sTraceRun`, reading every entry of `blockEntries` from
the supplied original word cache. -/
def traceFromCacheRun (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U) →
      List (CanonicalSpongeState U) →
      Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))
  | [], _ => some []
  | (tag, entry) :: rest, seenProverBlocks =>
    match entry with
    | ⟨.inl q, answer⟩ =>
      (traceFromCacheRun codec occurrences cache rest seenProverBlocks).map
        ((tag, ⟨.inl q, answer⟩) :: ·)
    | ⟨.inr (.inr (.inl input)), _⟩ =>
      match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | .err => none
      | .noResult => traceFromCacheRun codec occurrences cache rest seenProverBlocks
      | .some recovered =>
        if !tag && recovered.block ≠ 0 && input ∈ seenProverBlocks then
          traceFromCacheRun codec occurrences cache rest seenProverBlocks
        else
          let seen' := if !tag && recovered.block ≠ 0 then input :: seenProverBlocks
            else seenProverBlocks
          let entries := blockEntries codec recovered.node recovered.block
          let emitted : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)) :=
            entries.mapM fun e =>
              let key := (recovered.stmt, recovered.salt, e.node)
              (cache key).map fun reply => (tag, ⟨.inr key, reply.1⟩)
          match emitted, traceFromCacheRun codec occurrences cache rest seen' with
          | some head, some tail => some (head ++ tail)
          | _, _ => none
    | _ => traceFromCacheRun codec occurrences cache rest seenProverBlocks

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Every key emitted by `traceFromCacheRun` is answered from `cache`. -/
theorem traceFromCacheRun_entry_eq_cache (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (seen : List (CanonicalSpongeState U))
    (translated : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))
    (ht : traceFromCacheRun codec occurrences cache log seen = some translated)
    {tag : Bool} {key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol}
    {reply : Move plainRoles (key.2.2.val.position protocol)}
    (hmem : (tag, ⟨.inr key, reply⟩) ∈ translated) :
    (cache key).map Prod.fst = some reply := by
  induction log generalizing seen translated with
  | nil =>
    simp only [traceFromCacheRun, Option.some.injEq] at ht
    subst translated
    cases hmem
  | cons head rest ih =>
    rcases head with ⟨t, ⟨q | stmt | input | output, answer⟩⟩
    · simp only [traceFromCacheRun, Option.map_eq_some_iff] at ht
      obtain ⟨tail, htail, rfl⟩ := ht
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
      · exact ih seen tail htail hmem'
    · exact ih seen translated ht hmem
    · dsimp only [traceFromCacheRun] at ht
      cases hkey : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => simp [hkey] at ht
      | noResult =>
        simp only [hkey] at ht
        exact ih seen translated ht hmem
      | some rec =>
        simp only [hkey] at ht
        by_cases hskip : (!t && rec.block ≠ 0 && input ∈ seen) = true
        · simp only [hskip, ↓reduceIte] at ht
          exact ih seen translated ht hmem
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at ht
          cases he : (blockEntries codec rec.node rec.block).mapM (fun e =>
              (cache (rec.stmt, rec.salt, e.node)).map fun r =>
                (t, (⟨.inr (rec.stmt, rec.salt, e.node), r.1⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol)))) with
          | none => simp [he] at ht
          | some emitted =>
            let seen' := if t = false ∧ ¬rec.block = 0 then input :: seen else seen
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq] at ht
            rw [he] at ht
            cases htail : traceFromCacheRun codec occurrences cache rest seen' with
            | none =>
              rw [show (if t = false ∧ ¬rec.block = 0 then input :: seen else seen) = seen'
                  from rfl, htail] at ht
              cases ht
            | some tail =>
              rw [show (if t = false ∧ ¬rec.block = 0 then input :: seen else seen) = seen'
                  from rfl, htail] at ht
              simp only [Option.some.injEq] at ht
              subst translated
              rcases List.mem_append.mp hmem with hm | hm
              · have hmemMapM : ∀ {es : List (RunEntry codec)} {out},
                    es.mapM (fun e =>
                      (cache (rec.stmt, rec.salt, e.node)).map fun r =>
                        (t, (⟨.inr (rec.stmt, rec.salt, e.node), r.1⟩ :
                          Sigma (ambient + targetSpec StmtIn U δ protocol)))) = some out →
                    (tag, ⟨.inr key, reply⟩) ∈ out →
                    (cache key).map Prod.fst = some reply := by
                  intro es
                  induction es with
                  | nil =>
                    intro out hmo hx
                    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmo
                    subst out; cases hx
                  | cons e es ihE =>
                    intro out hmo hx
                    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at hmo
                    obtain ⟨hd, ⟨val, hcv, rfl⟩, tl, htl, rfl⟩ := hmo
                    rcases List.mem_cons.mp hx with heq | hx'
                    · obtain ⟨_, heq'⟩ := Prod.mk.inj heq
                      cases heq'; exact congrArg (Option.map Prod.fst) hcv
                    · exact ihE htl hx'
                exact hmemMapM he hm
              · exact ih seen' tail htail hm
    · exact ih seen translated ht hmem

/-- `d2sTraceRun` on a log of ambient queries only passes every entry through unchanged. -/
theorem d2sTraceRun_ambient (codec : Codec protocol U)
    (log : TaggedLog Bool ambient) :
    d2sTraceRun (StmtIn := StmtIn) (δ := δ) codec
      (log.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) =
      pure (log.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) := by
  have hgo : ∀ (remaining : TaggedLog Bool ambient) (occurrences table : SpongeTable StmtIn U)
      (memo : Memo StmtIn U δ codec) (seen : List (CanonicalSpongeState U)),
      d2sTraceRun.go codec occurrences table
        (remaining.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) memo seen =
        pure (remaining.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) := by
    intro remaining
    induction remaining with
    | nil => intros; rfl
    | cons head rest ih =>
      intros
      simp [d2sTraceRun.go, ih]
  exact hgo log _ _ [] []

/-! ## Generic computable DSFS extractor (0 `ChallengesAligned`, 0 `hpos`) -/

variable [SampleableType U]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- **Generic duplex-sponge Fiat–Shamir extractor.** Runs `d2sTraceRun` on the tagged prover and
verifier logs, deterministically restores zero-length challenge entries (`V(0)`) along the proof
path via `restoreZeroVerifierLog` (requiring no `hpos` assumption), builds the keyed cache from
both logs, and invokes the salted Fiat–Shamir extractor `E` without issuing any sponge query. -/
def d2sExtractor (codec : Codec protocol U)
    {WitIn : Type}
    {WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut)) :
    Extractor.StraightLine (ambient + duplexSpongeOracle StmtIn U)
      (ProtocolSpec.narg (Proof U δ protocol)) StmtIn WitIn WitOut :=
  fun stmt tr out proveLog verifyLog => OptionT.mk do
    let tagged := proveLog.map (false, ·) ++ verifyLog.map (true, ·)
    let unitSampler : QueryImpl (Unit →ₒ U) ProbComp := ⟨fun _ => $ᵗ U⟩
    let translated ← liftComp
      (simulateQ unitSampler (d2sTraceRun (δ := δ) codec tagged).run)
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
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
          (unifSpec + (ambient + duplexSpongeOracle StmtIn U))

end TraceRun

end Interactive.DuplexSponge
