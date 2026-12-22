/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunTraceReplay

/-!
# Verifier-log readout for `d2sTraceRun`

Recovers `FiatShamir.verifierLog` from `traceFromCacheRun` on a collision-free verifier execution
of the original protocol, with zero `hpos` assumption:

* `traceFromCacheRun_uniformTag`: preserves a uniform phase tag.
* `traceFromCacheRun_verifierLog_eq`: recovers every positive-length challenge entry in
  chronological order followed by the ambient decision log.
* `saltedLog_restoreZeroVerifierLog_traceFromCacheRun_verifier`: restores zero-length challenge
  entries (`V(0)`) via `restoreZeroVerifierLog` and matches `FiatShamir.verifierLog`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunTraceReplay

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Uniform tag preservation and verifier-log readout (0 `hpos`) -/

section VerifierLogRun

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  (codec : Codec protocol U)

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- `traceFromCacheRun` preserves a uniform phase tag. -/
theorem traceFromCacheRun_uniformTag
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) (tag : Bool)
    (log : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (seen : List (CanonicalSpongeState U))
    {translated : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)}
    (h : traceFromCacheRun codec occurrences cache (log.map (tag, ·)) seen = some translated) :
    translated = (translated.map Prod.snd).map (tag, ·) := by
  induction log generalizing seen translated with
  | nil =>
    simp only [List.map_nil, traceFromCacheRun, Option.some.injEq] at h
    subst translated; rfl
  | cons entry rest ih =>
    rcases entry with ⟨q | stmt | input | output, ans⟩
    · simp only [List.map_cons, traceFromCacheRun, Option.map_eq_some_iff] at h
      obtain ⟨tail, htail, rfl⟩ := h
      exact congrArg (List.cons (tag, ⟨.inl q, ans⟩)) (ih seen htail)
    · exact ih seen h
    · simp only [List.map_cons, traceFromCacheRun] at h
      cases hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => simp [hk] at h
      | noResult => simp only [hk] at h; exact ih seen h
      | some rec =>
        simp only [hk] at h
        by_cases hskip : (!tag && rec.block ≠ 0 && input ∈ seen) = true
        · simp only [hskip, ↓reduceIte] at h; exact ih seen h
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
          let seen' := if (!tag && rec.block ≠ 0) then input :: seen else seen
          cases he : (blockEntries codec rec.node rec.block).mapM (fun e =>
              (cache (rec.stmt, rec.salt, e.node)).map fun r =>
                (tag, (⟨.inr (rec.stmt, rec.salt, e.node), r.1⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol)))) with
          | none => simp [he] at h
          | some head =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq] at h
            rw [he] at h
            rw [show (if tag = false ∧ ¬rec.block = 0 then input :: seen else seen) = seen'
                from by dsimp only [seen']; cases tag <;> by_cases hb : rec.block = 0 <;> simp [hb]]
              at h
            cases htail : traceFromCacheRun codec occurrences cache (rest.map (tag, ·)) seen' with
            | none => rw [htail] at h; cases h
            | some tail =>
              rw [htail] at h
              simp only [Option.some.injEq] at h
              subst translated
              have hheadTag : head = (head.map Prod.snd).map (tag, ·) := by
                have hgen : ∀ {es : List (RunEntry codec)} {out},
                    es.mapM (fun e =>
                      (cache (rec.stmt, rec.salt, e.node)).map fun r =>
                        (tag, (⟨.inr (rec.stmt, rec.salt, e.node), r.1⟩ :
                          Sigma (ambient + targetSpec StmtIn U δ protocol)))) = some out →
                    out = (out.map Prod.snd).map (tag, ·) := by
                  intro es; induction es with
                  | nil =>
                    intro out hmo; simp only [List.mapM_nil, Option.pure_def,
                      Option.some.injEq] at hmo; subst out; rfl
                  | cons e es ihE =>
                    intro out hmo
                    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at hmo
                    obtain ⟨hd, ⟨v, _, rfl⟩, tl, htl, rfl⟩ := hmo
                    exact congrArg (List.cons (tag, _)) (ihE htl)
                exact hgen he
              rw [List.map_append, List.map_append]
              exact congrArg₂ List.append hheadTag (ih seen' htail)
    · exact ih seen h

/-- Specialized `backtrackSqueezeKey` projection returning `some key` on a valid squeeze input. -/
private def projSqueezeKey (codec : Codec protocol U) (occurrences : SpongeTable StmtIn U)
    (input : CanonicalSpongeState U) :
    Option (SqueezeKey StmtIn U δ (packSpec protocol codec)) :=
  match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
  | .some key => some key
  | _ => none

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem projSqueezeKey_eq_some_iff
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ (packSpec protocol codec)) :
    projSqueezeKey codec occurrences input = some key ↔
      honestSqueezeInput (packCodec protocol codec) table key = some input := by
  constructor
  · intro h
    unfold projSqueezeKey at h
    cases hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
    | err => simp [hk] at h
    | noResult => simp [hk] at h
    | some k =>
      simp only [hk, Option.some.injEq] at h; subst h
      exact Codec.honestSqueezeInput_of_backtrackSqueezeKey (packCodec protocol codec)
        (packCodec_challengesAligned protocol codec) hr hcf input k hk
  · intro h
    have hk := Codec.backtrackSqueezeKey_eq_of_records (packCodec protocol codec)
      (packCodec_challengesAligned protocol codec) hcf hr key input h
    simp [projSqueezeKey, hk]

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Reading `List.replicate len .read` from a full squeeze boundary visits ascending blocks
`0, ..., numBlocks len - 1` of `key`. -/
private theorem runSpongeOps_read_squeezeKeys
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (capacity : Vector U (SpongeSize.C U))
    (hcap : table.hashLookup stmt = some capacity)
    (prefixMade : List (CanonicalSpongeState U))
    (start : CanonicalDuplexSponge U)
    (hstartRun : runSpongeOps table.partialPermutation (startSponge capacity)
      (Codec.opsToKey (packCodec protocol codec) ⟨stmt, salt, q, 0⟩) =
      some (prefixMade, start))
    (hfull : start.squeezePos = Fin.last (SpongeSize.R U))
    (_hpos : 0 < (packCodec protocol codec).challengeSize q)
    {len : Nat} (hlen : len ≤ (packCodec protocol codec).challengeSize q)
    {final : CanonicalDuplexSponge U} {made : List (CanonicalSpongeState U)}
    (hread : runSpongeOps table.partialPermutation start (List.replicate len .read) =
      some (made, final)) :
    made.reverse.filterMap (projSqueezeKey (δ := δ) codec occurrences) =
      (List.range (Lookahead.numBlocks (U := U) len)).map
        fun b => (⟨stmt, salt, q, b⟩ : SqueezeKey StmtIn U δ (packSpec protocol codec)) := by
  have _ := hlen
  have haux : ∀ (rem : Nat) (b : Nat) (sp : CanonicalDuplexSponge U)
      (acc : List (CanonicalSpongeState U)) (fin : CanonicalDuplexSponge U)
      (m : List (CanonicalSpongeState U)),
      sp.squeezePos.val ≤ SpongeSize.R U →
      (rem = 0 ∨ sp.squeezePos.val = SpongeSize.R U) →
      (b * SpongeSize.R U + rem ≤ (packCodec protocol codec).challengeSize q) →
      (∀ (j : Nat), j < b →
        (∃ s, iterateLookup table j start.state = some s)) →
      (sp.squeezePos.val = SpongeSize.R U →
        iterateLookup table b start.state = some sp.state) →
      runSpongeOps table.partialPermutation sp (List.replicate rem .read) = some (m, fin) →
      m.reverse.filterMap (projSqueezeKey (δ := δ) codec occurrences) =
        (List.range (Lookahead.numBlocks (U := U) rem)).map fun i => ⟨stmt, salt, q, b + i⟩ := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro b sp acc fin m hsqLe hfullSp hbd hprev hcur hrun
      cases rem with
      | zero =>
        simp only [List.replicate_zero, runSpongeOps, Option.some.injEq, Prod.mk.injEq] at hrun
        have hm : m = [] := hrun.1.symm
        subst hm
        have hnb0 : Lookahead.numBlocks (U := U) 0 = 0 := by
          unfold Lookahead.numBlocks; exact Nat.div_eq_of_lt (by have := SpongeSize.R_pos U; omega)
        simp [hnb0]
      | succ rem' =>
        have hR := SpongeSize.R_pos U
        have hspEq : sp.squeezePos = Fin.last (SpongeSize.R U) :=
          Fin.ext (by
            rcases hfullSp with h0 | hR'
            · exact absurd h0 (Nat.succ_ne_zero _)
            · exact hR')
        have hiter' : iterateLookup table b start.state = some sp.state :=
          hcur (congrArg Fin.val hspEq)
        have hread1 : runSpongeOps table.partialPermutation sp
            (.read :: List.replicate rem' .read) = some (m, fin) := by
          simpa [List.replicate_succ] using hrun
        dsimp only [runSpongeOps, spongeOpStep] at hread1
        have hspVal : sp.squeezePos.val = SpongeSize.R U := congrArg Fin.val hspEq
        rw [ite_eq_left hspVal] at hread1
        cases hlup : table.partialPermutation sp.state with
        | none => simp [hlup] at hread1
        | some out =>
          rw [hlup] at hread1
          dsimp only [Option.map_some, Option.bind_some] at hread1
          cases htl : runSpongeOps table.partialPermutation
              { state := out, absorbPos := 0, squeezePos := 0 + 1 }
              (List.replicate rem' SpongeOp.read) with
          | none => rw [htl] at hread1; cases hread1
          | some p =>
            rcases p with ⟨mTail, fin'⟩
            rw [htl] at hread1
            injection hread1 with hpair
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            have hkeyB : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences
                sp.state = .some ⟨stmt, salt, q, b⟩ := by
              refine Codec.backtrackSqueezeKey_eq_of_records (packCodec protocol codec)
                (packCodec_challengesAligned protocol codec) hcf hr _ sp.state ?_
              refine (Codec.honestSqueezeInput_eq_some_iff (packCodec protocol codec) table
                ⟨stmt, salt, q, b⟩ sp.state).mpr ?_
              have hperm := (runSpongeOps_permute table b start).trans hiter'
              obtain ⟨⟨bCalls, bFin⟩, hpermRun, hbState⟩ := Option.map_eq_some_iff.mp hperm
              have hkeyRun := runSpongeOps_append_of_eq_some hstartRun hpermRun
              exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rem')) hbd,
                capacity, bCalls ++ prefixMade, bFin, hcap,
                by simpa only [Codec.opsToKey, List.replicate_zero, List.append_nil,
                  List.append_assoc] using hkeyRun, hbState⟩
            have hconsume : ∀ (c : Nat) (sqPos : Fin (SpongeSize.R U + 1)) (rTail : Nat)
                (m0 : List (CanonicalSpongeState U)) (f0 : CanonicalDuplexSponge U),
                sqPos.val + c ≤ SpongeSize.R U →
                runSpongeOps table.partialPermutation
                  ⟨out, 0, sqPos⟩ (List.replicate (c + rTail) .read) = some (m0, f0) →
                ∃ sq' : Fin (SpongeSize.R U + 1), sq'.val = sqPos.val + c ∧
                  runSpongeOps table.partialPermutation
                    ⟨out, 0, sq'⟩ (List.replicate rTail .read) = some (m0, f0) := by
              intro c
              induction c with
              | zero => intro sqPos rTail m0 f0 _ h; exact ⟨sqPos, by simp, by simpa using h⟩
              | succ c ihC =>
                intro sqPos rTail m0 f0 hleC h
                have hltVal : sqPos.val ≠ SpongeSize.R U := by omega
                have hsucc : (sqPos + 1).val = sqPos.val + 1 := by
                  have hlt : sqPos.val + 1 < SpongeSize.R U + 1 := by omega
                  have h1 : (1 : Fin (SpongeSize.R U + 1)).val = 1 :=
                    Nat.mod_eq_of_lt (Nat.succ_lt_succ hR)
                  change (sqPos.val + (1 : Fin (SpongeSize.R U + 1)).val) %
                    (SpongeSize.R U + 1) = sqPos.val + 1
                  rw [h1, Nat.mod_eq_of_lt hlt]
                rw [show c + 1 + rTail = (c + rTail) + 1 by omega, List.replicate_succ] at h
                dsimp only [runSpongeOps, spongeOpStep] at h
                rw [ite_eq_right hltVal] at h
                simp only [Option.bind_some] at h
                rw [show (fun rest : List (CanonicalSpongeState U) × CanonicalDuplexSponge U =>
                    (rest.1 ++ [], rest.2)) = id from funext fun ⟨_, _⟩ => by simp,
                  Option.map_id] at h
                obtain ⟨sq', hsq', hr'⟩ := ihC (sqPos + 1) rTail m0 f0 (by omega) h
                exact ⟨sq', by omega, hr'⟩
            have h1val : (0 + 1 : Fin (SpongeSize.R U + 1)).val = 1 := by
              have h1 : (1 : Fin (SpongeSize.R U + 1)).val = 1 :=
                Nat.mod_eq_of_lt (Nat.succ_lt_succ hR)
              change (0 + (1 : Fin (SpongeSize.R U + 1)).val) % (SpongeSize.R U + 1) = 1
              rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (Nat.succ_lt_succ hR)]
            by_cases hremLt : rem' < SpongeSize.R U
            · obtain ⟨sq', hsq', hm0⟩ := hconsume rem' (0 + 1) 0 mTail fin'
                (by omega) (by rw [show List.replicate (rem' + 0) SpongeOp.read =
                  List.replicate rem' SpongeOp.read from by rw [Nat.add_zero]]; exact htl)
              simp only [List.replicate_zero, runSpongeOps, Option.some.injEq,
                Prod.mk.injEq] at hm0
              have hmNil : mTail = [] := hm0.1.symm
              subst hmNil
              have hnb1 : Lookahead.numBlocks (U := U) (rem' + 1) = 1 := by
                unfold Lookahead.numBlocks
                have : rem' + 1 + SpongeSize.R U - 1 = rem' + SpongeSize.R U := by omega
                rw [this, Nat.add_div_right _ hR, Nat.div_eq_of_lt hremLt]
              simp [hnb1, projSqueezeKey, hkeyB]
            · push Not at hremLt
              let nextRem := rem' + 1 - SpongeSize.R U
              have hsplit : rem' = (SpongeSize.R U - 1) + nextRem := by omega
              obtain ⟨sq', hsq', hm0⟩ := hconsume (SpongeSize.R U - 1) (0 + 1) nextRem
                mTail fin' (by omega) (by rw [← hsplit]; exact htl)
              have hsqEnd : sq'.val = SpongeSize.R U := by
                rw [hsq', h1val]; exact Nat.add_sub_of_le hR
              have hih := ih nextRem (by omega) (b + 1) ⟨out, 0, sq'⟩ [] fin' mTail
                (by omega) (Or.inr hsqEnd) (by rw [Nat.add_mul, Nat.one_mul]; omega)
                (fun j hj => by
                  by_cases hjb : j = b
                  · subst hjb; exact ⟨sp.state, hiter'⟩
                  · exact hprev j (by omega))
                (fun _ => by
                  simp only [iterateLookup, hiter', Option.bind_some]
                  exact hlup)
                hm0
              have hnbStep : Lookahead.numBlocks (U := U) (rem' + 1) =
                  1 + Lookahead.numBlocks (U := U) nextRem := by
                unfold Lookahead.numBlocks
                have : rem' + 1 + SpongeSize.R U - 1 =
                    (nextRem + SpongeSize.R U - 1) + SpongeSize.R U := by omega
                rw [this, Nat.add_div_right _ hR, Nat.add_comm]
              rw [List.reverse_append, List.reverse_singleton, List.filterMap_append,
                List.filterMap_cons, List.filterMap_nil, projSqueezeKey, hkeyB, hih, hnbStep,
                List.range_add]
              simp only [List.range_one, List.map_append, List.map_singleton, List.map_map,
                Function.comp_def, Nat.add_zero]
              have : (List.range (Lookahead.numBlocks (U := U) nextRem)).map
                  (fun i => (⟨stmt, salt, q, b + 1 + i⟩ :
                    SqueezeKey StmtIn U δ (packSpec protocol codec))) =
                (List.range (Lookahead.numBlocks (U := U) nextRem)).map
                  (fun i => ⟨stmt, salt, q, b + (1 + i)⟩) := by
                refine List.map_congr_left fun i _ => by congr 1; omega
              rw [this]
  have hrun0 := haux len 0 start [] final made
    (Nat.le_of_lt_succ start.squeezePos.isLt)
    (Or.inr (congrArg Fin.val hfull))
    (by simpa using hlen)
    (fun _ hj => nomatch hj)
    (fun _ => rfl)
    hread
  simpa using hrun0

private theorem honestSpongeChain_of_mem_runSpongeOps {table : SpongeTable StmtIn U}
    {stmt : StmtIn} :
    ∀ (ops : List (SpongeOp U)) {calls made : List (CanonicalSpongeState U)}
      {sponge final : CanonicalDuplexSponge U},
      HonestSpongeChain table stmt calls sponge.state.capacitySegment →
        runSpongeOps table.partialPermutation sponge ops = some (made, final) →
          ∀ after x before, made = after ++ x :: before →
            HonestSpongeChain table stmt (before ++ calls) x.capacitySegment
  | [], _, _, _, _, _, hrun, _, _, _, hmade => by
      cases hrun; simp at hmade
  | op :: ops, calls, _, sponge, _, hchain, hrun, after, x, before, hmade => by
      obtain ⟨stepMade, next, restMade, hstep, hrest, rfl⟩ := runSpongeOps_cons_eq_some hrun
      have hnext := hchain.spongeOpStep op hstep
      have hstepMade : stepMade = [] ∨ stepMade = [sponge.state] := by
        cases op with
        | write u =>
          dsimp only [spongeOpStep] at hstep
          split_ifs at hstep
          · cases hl : table.partialPermutation sponge.state with
            | none => simp [hl] at hstep
            | some o =>
              simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
              exact Or.inr hstep.1.symm
          · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            exact Or.inl hstep.1.symm
        | read =>
          dsimp only [spongeOpStep] at hstep
          split_ifs at hstep
          · cases hl : table.partialPermutation sponge.state with
            | none => simp [hl] at hstep
            | some o =>
              simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
              exact Or.inr hstep.1.symm
          · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            exact Or.inl hstep.1.symm
        | permute =>
          dsimp only [spongeOpStep] at hstep
          cases hl : table.partialPermutation sponge.state with
          | none => simp [hl] at hstep
          | some o =>
            simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
            exact Or.inr hstep.1.symm
      rcases hstepMade with rfl | rfl
      · rw [List.append_nil] at hmade
        exact honestSpongeChain_of_mem_runSpongeOps ops hnext hrest after x before hmade
      · have heq : restMade ++ [sponge.state] = after ++ x :: before := hmade
        cases before with
        | nil =>
          have hrev := congrArg List.reverse heq
          simp only [List.reverse_append, List.reverse_cons] at hrev
          have hhd := congrArg List.head? hrev
          have hx : sponge.state = x := Option.some.inj hhd
          rw [← hx]; exact hchain
        | cons b bs =>
          have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
          have hdrop := congrArg List.dropLast heq
          rw [List.dropLast_concat,
            show after ++ x :: b :: bs = (after ++ [x]) ++ b :: bs by simp,
            List.dropLast_append_of_ne_nil hne] at hdrop
          have hlast := congrArg List.getLast? heq
          rw [List.getLast?_concat,
            show after ++ x :: b :: bs = (after ++ [x]) ++ b :: bs by simp] at hlast
          rw [List.getLast?_append_of_ne_nil (after ++ [x]) hne] at hlast
          have hb : b :: bs = (b :: bs).dropLast ++ [sponge.state] := by
            conv_lhs => rw [← List.dropLast_append_getLast hne]
            have := List.getLast?_eq_some_getLast hne
            rw [this, Option.some.injEq] at hlast
            rw [hlast]
          rw [hb, List.append_assoc, List.singleton_append]
          exact honestSpongeChain_of_mem_runSpongeOps ops hnext hrest after x (b :: bs).dropLast
            (by simpa [List.append_assoc] using hdrop)

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Extending an `HonestSpongeChain` along `iterateLookup`. -/
private theorem honestSpongeChain_of_iterateLookup
    {table : SpongeTable StmtIn U} {stmt : StmtIn} :
    ∀ {b : Nat} {calls : List (CanonicalSpongeState U)} {first input : CanonicalSpongeState U},
      HonestSpongeChain table stmt calls first.capacitySegment →
      iterateLookup table b first = some input →
      ∃ extra, HonestSpongeChain table stmt (extra ++ calls) input.capacitySegment ∧
        (first = input ∨ first ∈ extra)
  | 0, _, _, _, hch, hiter => by
    simp only [iterateLookup, Option.some.injEq] at hiter; subst hiter
    exact ⟨[], hch, Or.inl rfl⟩
  | b + 1, _, first, _, hch, hiter => by
    simp only [iterateLookup, Option.bind_eq_some_iff] at hiter
    obtain ⟨mid, hmid, hstep⟩ := hiter
    obtain ⟨extra, hmidCh, hmem⟩ := honestSpongeChain_of_iterateLookup hch hmid
    refine ⟨mid :: extra, by simpa using HonestSpongeChain.step hmidCh hstep, Or.inr ?_⟩
    rcases hmem with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hm

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- On a collision-free execution of `completeFromStart` on the original protocol,
`traceFromCacheRun` on `taggedVerifierLog true` recovers all positive-length challenge entries
in chronological order followed by the ambient decision log. -/
theorem traceFromCacheRun_verifierLog_eq
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    {view : TranscriptAt plainRoles protocol path}
    {final : CanonicalDuplexSponge U} {spongeLog : (duplexSpongeForwardOracle StmtIn U).QueryLog}
    (h : simulateQ (spongeTableImpl table)
      (completeFromStart protocol codec stmt salt path).withQueryLog =
      some ((view, final), spongeLog))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hcache : ∀ entry ∈ view.1.challengeEntries, 0 < codec.challengeSize entry.1 →
      (cache (stmt, salt, entry.1)).map Prod.fst = some entry.2)
    (decisionLog : ambient.QueryLog) :
    traceFromCacheRun codec occurrences cache (taggedVerifierLog true spongeLog decisionLog) [] =
      some (((view.1.challengeEntries.filter fun e => decide (0 < codec.challengeSize e.1)).map
          fun entry => (true, ⟨.inr (stmt, salt, entry.1), entry.2⟩)) ++
        decisionLog.map (fun entry => (true, ⟨.inl entry.1, entry.2⟩))) := by
  have hpackRun : ∃ pview : TranscriptAt plainRoles (packSpec protocol codec)
        (packPathEquiv protocol codec path),
      unpackView protocol codec path pview = view ∧
      simulateQ (spongeTableImpl table)
        (completeFromStart (packSpec protocol codec) (packCodec protocol codec) stmt salt
          (packPathEquiv protocol codec path)).withQueryLog =
        some ((pview, final), spongeLog) := by
    rw [completeFromStart_eq_pack, withQueryLog_map, simulateQ_map] at h
    cases hp : simulateQ (spongeTableImpl table)
        (completeFromStart (packSpec protocol codec) (packCodec protocol codec) stmt salt
          (packPathEquiv protocol codec path)).withQueryLog with
    | none => simp [hp] at h
    | some r =>
      rw [hp] at h
      change some ((unpackView protocol codec path r.1.1, r.1.2), r.2) =
        some ((view, final), spongeLog) at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨h11, h12⟩ := Prod.mk.inj h1
      exact ⟨r.1.1, h11, by rw [← h2, ← h12]⟩
  obtain ⟨pview, _, hp⟩ := hpackRun
  obtain ⟨capacity, hcap, hrun⟩ :=
    Codec.completeFromStart_loggedInputs (packCodec protocol codec) table stmt salt
      (packPathEquiv protocol codec path) hp
  let proj := projSqueezeKey (δ := δ) codec occurrences
  let target := (pathNodes (packSpec protocol codec)
    (packPathEquiv protocol codec path)).flatMap fun q =>
      (List.range (Lookahead.numBlocks (U := U)
        ((packCodec protocol codec).challengeSize q))).map fun b =>
          (⟨stmt, salt, q, b⟩ : SqueezeKey StmtIn U δ (packSpec protocol codec))
  have hallKeys :
      (spongeLog.filterMap fun (entry : Sigma (duplexSpongeForwardOracle StmtIn U)) =>
        entry.1.elim (fun _ => none) proj) = target := by
    have hlogEq :
        (spongeLog.filterMap fun (entry : Sigma (duplexSpongeForwardOracle StmtIn U)) =>
          entry.1.elim (fun _ => none) proj) =
        (spongeLog.filterMap fun (entry : Sigma (duplexSpongeForwardOracle StmtIn U)) =>
          entry.1.elim (fun _ => none) some).reverse.reverse.filterMap proj := by
      rw [List.reverse_reverse, List.filterMap_filterMap]
      exact List.filterMap_congr fun e _ => by rcases e with ⟨a | b, c⟩ <;> rfl
    rw [hlogEq]
    obtain ⟨saltMade, start, pathMade, hsalt, hpath, hmade⟩ := runSpongeOps_append_eq_some hrun
    have hfull := runSpongeOps_write_squeezePos _ _ hsalt (Or.inr rfl)
    have hsub : target.Sublist
        (((spongeLog.filterMap fun (entry : Sigma (duplexSpongeForwardOracle StmtIn U)) =>
          entry.1.elim (fun _ => none) some).reverse.reverse).filterMap proj) := by
      rw [show (spongeLog.filterMap fun (entry : Sigma (duplexSpongeForwardOracle StmtIn U)) =>
          entry.1.elim (fun _ => none) some).reverse = pathMade ++ saltMade from hmade]
      rw [List.reverse_append, List.filterMap_append]
      have hsubAux : ∀ {p : ProtocolSpec} (pc : Codec p U) (pt : Path p) (fresh : Bool)
          (embed : ChallengeNode plainRoles p → ChallengeNode plainRoles (packSpec protocol codec))
          (prefOps : List (SpongeOp U)) (prefMade : List (CanonicalSpongeState U))
          (sp : CanonicalDuplexSponge U) (pMade : List (CanonicalSpongeState U))
          (fin : CanonicalDuplexSponge U),
          (∀ n, pc.challengeSize n = (packCodec protocol codec).challengeSize (embed n)) →
          (∀ n, prefOps ++ Codec.opsToChallenge pc n =
            Codec.opsToKey (packCodec protocol codec) ⟨stmt, salt, embed n, 0⟩) →
          Codec.AlignedFrom p fresh pc → (∀ n, 0 < pc.challengeSize n) →
          (fresh = true → sp.squeezePos = Fin.last (SpongeSize.R U)) →
          runSpongeOps table.partialPermutation (startSponge capacity) prefOps =
            some (prefMade, sp) →
          runSpongeOps table.partialPermutation sp (pc.pathOps pt) = some (pMade, fin) →
          ((pathNodes p pt).flatMap fun n =>
            (List.range (Lookahead.numBlocks (U := U) (pc.challengeSize n))).map fun b =>
              (⟨stmt, salt, embed n, b⟩ : SqueezeKey StmtIn U δ (packSpec protocol codec))).Sublist
            (pMade.reverse.filterMap proj) := by
        intro p
        induction p with
        | pure _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp [pathNodes]
        | liftBind op rest ih =>
          intro pc pt fresh embed prefOps prefMade sp pMade fin hsz hops hA hP hsp hpref hpr
          rcases op with X | Ch
          · obtain ⟨msg, restPt⟩ := pt
            obtain ⟨msgMade, mid, tailMade, hmsg, htail, hsplit⟩ :=
              runSpongeOps_append_eq_some hpr
            have hmidSp : (fresh || decide (0 < pc.messageSize ⟨.inl (), rfl⟩)) = true →
                mid.squeezePos = Fin.last (SpongeSize.R U) := fun htr =>
              runSpongeOps_write_squeezePos _ _ hmsg (by
                rcases (Bool.or_eq_true _ _).mp htr with hf | hp
                · exact Or.inr (hsp hf)
                · refine Or.inl ?_
                  intro hnil
                  have hpos := of_decide_eq_true hp
                  have hlen' : (pc.encode ⟨.inl (), rfl⟩ msg).toList.length =
                      pc.messageSize ⟨.inl (), rfl⟩ := by simp
                  rw [hnil, List.length_nil] at hlen'; omega)
            have hih := ih msg (pc.child msg) restPt
              (fresh || decide (0 < pc.messageSize ⟨.inl (), rfl⟩))
              (fun n => embed (ChallengeNode.child (roles := plainRoles) (next := rest) msg n))
              (prefOps ++ (pc.encode ⟨.inl (), rfl⟩ msg).toList.map .write)
              (msgMade ++ prefMade) mid tailMade fin
              (fun n => hsz _)
              (fun n => by
                rw [List.append_assoc]
                exact hops (ChallengeNode.child (roles := plainRoles) (next := rest) msg n))
              (hA msg) (fun n => hP _) hmidSp
              (runSpongeOps_append_of_eq_some hpref hmsg) htail
            rw [hsplit, List.reverse_append, List.filterMap_append]
            rw [pathNodes, List.flatMap_map]
            exact hih.trans (List.sublist_append_right _ _)
          · obtain ⟨⟨⟩, restPt⟩ := pt
            obtain ⟨hfTrue, hArest⟩ := hA
            obtain ⟨chMade, mid, tailMade, hch, htail, hsplit⟩ :=
              runSpongeOps_append_eq_some hpr
            let root : ChallengeNode plainRoles (.liftBind (.challenge Ch) rest) := ⟨.inl (), rfl⟩
            have hsq := hsp hfTrue
            have hopt : Codec.opsToKey (packCodec protocol codec) ⟨stmt, salt, embed root, 0⟩ =
                prefOps := by
              have hr := hops root
              have hch0 : Codec.opsToChallenge pc root = [] := rfl
              rw [hch0, List.append_nil] at hr
              exact hr.symm
            have hread := runSpongeOps_read_squeezeKeys codec hr hcf stmt salt (embed root)
              capacity hcap prefMade sp (hopt ▸ hpref) hsq
              (hsz root ▸ hP root) (le_of_eq (hsz root)) hch
            have hih := ih () (pc.child ()) restPt false
              (fun n => embed (ChallengeNode.child (roles := plainRoles) (next := rest) () n))
              (prefOps ++ List.replicate (pc.challengeSize root) .read)
              (chMade ++ prefMade) mid tailMade fin
              (fun n => hsz _)
              (fun n => by
                rw [List.append_assoc]
                exact hops (ChallengeNode.child (roles := plainRoles) (next := rest) () n))
              hArest (fun n => hP _) (fun hf => by cases hf)
              (runSpongeOps_append_of_eq_some hpref hch) htail
            rw [hsplit, List.reverse_append, List.filterMap_append]
            have hhd : chMade.reverse.filterMap proj =
                (List.range (Lookahead.numBlocks (U := U) (pc.challengeSize root))).map
                  fun b => ⟨stmt, salt, embed root, b⟩ := by
              simpa [hsz root] using hread
            rw [hhd, pathNodes, List.flatMap_cons, List.flatMap_map]
            exact List.Sublist.append (List.Sublist.refl _) hih
      have h0 := hsubAux (packCodec protocol codec) (packPathEquiv protocol codec path) true id
        (salt.toList.map .write) saltMade start pathMade final
        (fun _ => rfl) (fun _ => by simp [Codec.opsToKey])
        (packCodec_challengesAligned protocol codec) (packCodec_pos protocol codec)
        (fun _ => hfull) hsalt hpath
      exact h0.trans (List.sublist_append_right _ _)
    rw [List.reverse_reverse] at hsub ⊢
    have hstart : (startSponge capacity).state.capacitySegment = capacity :=
      CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)
    have hchain : HonestSpongeChain table stmt
        ((spongeLog.filterMap fun (entry : Sigma _) => entry.1.elim (fun _ => none) some).reverse
          ++ []) final.state.capacitySegment :=
      HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hcap) hrun
    have hdistinct :
        (spongeLog.filterMap fun (entry : Sigma _) => entry.1.elim (fun _ => none) some).Nodup :=
      List.nodup_reverse.mp (List.Nodup.of_map CanonicalSpongeState.capacitySegment
        (by simpa only [List.append_nil] using hchain.capacities_nodup hcf))
    have hkeyDistinct :
        ((spongeLog.filterMap fun (entry : Sigma _) =>
          entry.1.elim (fun _ => none) some).filterMap proj).Nodup :=
      hdistinct.filterMap fun x y k hx hy => by
        simp only [Option.mem_def] at hx hy
        have hx' := (projSqueezeKey_eq_some_iff codec hr hcf x k).mp hx
        have hy' := (projSqueezeKey_eq_some_iff codec hr hcf y k).mp hy
        exact Option.some.inj (hx'.symm.trans hy')
    refine (hsub.eq_of_length_le (hkeyDistinct.length_le_of_subset fun key hkm => ?_)).symm
    obtain ⟨input, hin, hpk⟩ := List.mem_filterMap.mp hkm
    have hhon := (projSqueezeKey_eq_some_iff codec hr hcf input key).mp hpk
    obtain ⟨hbd, cap₀, calls₀, final₀, hcap₀, hrun₀, hfinal₀⟩ :=
      (Codec.honestSqueezeInput_eq_some_iff (packCodec protocol codec) table key input).mp hhon
    have hnb : key.block < Lookahead.numBlocks (U := U)
        ((packCodec protocol codec).challengeSize key.node) := by
      have hR := SpongeSize.R_pos U
      rw [Lookahead.numBlocks, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hR, Nat.add_mul,
        Nat.one_mul]; omega
    have hsplitKey : Codec.opsToKey (packCodec protocol codec) key =
        Codec.opsToKey (packCodec protocol codec) ⟨key.stmt, key.salt, key.node, 0⟩ ++
          List.replicate key.block .permute := by simp [Codec.opsToKey]
    rw [hsplitKey] at hrun₀
    obtain ⟨callsPre, firstSponge, callsPerm, hrunPre, hrunPerm, _⟩ :=
      runSpongeOps_append_eq_some hrun₀
    have hiter : iterateLookup table key.block firstSponge.state = some input := by
      rw [← runSpongeOps_permute table key.block firstSponge, hrunPerm]; exact congrArg some hfinal₀
    have hst0 : (startSponge cap₀).state.capacitySegment = cap₀ :=
      CanonicalSpongeState.capacitySegment_startState cap₀ (SpongeSize.R_plus_C_eq_N U)
    have hfirstHon : honestSqueezeInput (packCodec protocol codec) table
        ⟨key.stmt, key.salt, key.node, 0⟩ = some firstSponge.state :=
      (Codec.honestSqueezeInput_eq_some_iff (packCodec protocol codec) table
        ⟨key.stmt, key.salt, key.node, 0⟩ firstSponge.state).mpr
          ⟨by simp [packCodec_pos protocol codec key.node], cap₀, callsPre, firstSponge,
            hcap₀, hrunPre, rfl⟩
    have hfirstCh : HonestSpongeChain table key.stmt callsPre
        firstSponge.state.capacitySegment := by
      have h0 := HonestSpongeChain.runSpongeOps _ (by rw [hst0]; exact .start hcap₀) hrunPre
      rwa [List.append_nil] at h0
    obtain ⟨extra, hkeyCh, hfirstPos⟩ := honestSpongeChain_of_iterateLookup hfirstCh hiter
    obtain ⟨after, before, hsplit⟩ := List.mem_iff_append.mp (List.mem_reverse.mpr hin)
    have hmadeCh := honestSpongeChain_of_mem_runSpongeOps _ (by rw [hstart]; exact .start hcap)
      hrun after input before hsplit
    rw [List.append_nil] at hmadeCh
    have ⟨_, hcallsEq⟩ := HonestSpongeChain.unique hcf hkeyCh hmadeCh
    have hfirstMem : firstSponge.state ∈
        (spongeLog.filterMap fun (entry : Sigma _) =>
          entry.1.elim (fun _ => none) some).reverse := by
        rw [hsplit]
        rcases hfirstPos with heq | hmemE
        · rw [heq]; exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_right _ (List.mem_cons_of_mem _
            (hcallsEq ▸ List.mem_append_left _ hmemE))
    obtain ⟨node, hnode, hctx⟩ := Codec.exists_pathNode_of_mem_calls
      (packCodec protocol codec) hcf hcap hrun hfirstMem hfirstHon
    simp only [target, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨node, hnode, key.block, ?_, ?_⟩
    · have hndEq : key.node = node := by cases hctx; rfl
      rwa [← hndEq]
    · cases key; cases hctx; rfl
  have htraceFold : ∀ (slog : (duplexSpongeForwardOracle StmtIn U).QueryLog),
      traceFromCacheRun codec occurrences cache (taggedVerifierLog true slog decisionLog) [] =
        Option.map (· ++ decisionLog.map (fun entry => (true, ⟨.inl entry.1, entry.2⟩)))
          (((slog.filterMap fun entry => entry.1.elim (fun _ => none) proj).flatMap fun key =>
                (blockEntries codec key.node key.block).map fun e =>
                  (key.stmt, key.salt, e.node)).mapM fun k =>
            ((cache k).map Prod.fst).map fun answer =>
              ((true, ⟨.inr k, answer⟩) :
                Bool × Sigma (ambient + targetSpec StmtIn U δ protocol))) := by
    intro slog
    induction slog with
    | nil =>
      induction decisionLog with
      | nil => rfl
      | cons entry rest ihD =>
        rcases entry with ⟨q, ans⟩
        simpa [taggedVerifierLog, traceFromCacheRun] using
          congrArg (Option.map ((true, ⟨.inl q, ans⟩) :: ·)) ihD
    | cons entry rest ih =>
      rcases entry with ⟨st | input, ans⟩
      · exact ih
      · simp only [taggedVerifierLog, List.map_cons, List.cons_append, traceFromCacheRun,
          List.filterMap_cons, Sum.elim_inr]
        cases hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
        | err =>
          exact False.elim (hr.backtrackSqueezeKey_ne_err (packCodec protocol codec) hcf input hk)
        | noResult =>
          simp only [proj, projSqueezeKey, hk]
          exact ih
        | some key =>
          simp only [proj, projSqueezeKey, hk, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.mapM_append]
          unfold taggedVerifierLog at ih
          rw [ih]
          simp only [List.mapM_map, Function.comp_def]
          have hheadEq : (blockEntries codec key.node key.block).mapM (fun e =>
              (cache (key.stmt, key.salt, e.node)).map fun r =>
                (true, (⟨.inr (key.stmt, key.salt, e.node), r.1⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol)))) =
            (blockEntries codec key.node key.block).mapM (fun e =>
              ((cache (key.stmt, key.salt, e.node)).map Prod.fst).map fun answer =>
                (true, (⟨.inr (key.stmt, key.salt, e.node), answer⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol)))) := by
            congr 1; funext e; cases cache (key.stmt, key.salt, e.node) <;> rfl
          rw [hheadEq]
          have hmapBind : ∀ (o₁ o₂ : Option (TaggedLog Bool
                (ambient + targetSpec StmtIn U δ protocol)))
              (sfx : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)),
              (match o₁, Option.map (· ++ sfx) o₂ with
                | some hd, some tl => some (hd ++ tl)
                | _, _ => none) =
              Option.map (· ++ sfx) (o₁.bind fun hd => o₂.bind fun tl => pure (hd ++ tl)) := by
            intro o₁ o₂ _; cases o₁ <;> cases o₂ <;> simp [List.append_assoc]
          exact hmapBind
            ((blockEntries codec key.node key.block).mapM fun e =>
              ((cache (key.stmt, key.salt, e.node)).map Prod.fst).map fun answer =>
                (true, (⟨.inr (key.stmt, key.salt, e.node), answer⟩ :
                  Sigma (ambient + targetSpec StmtIn U δ protocol))))
            (((rest.filterMap fun entry => entry.1.elim (fun _ => none) proj).flatMap
              fun k => (blockEntries codec k.node k.block).map fun e =>
                (k.stmt, k.salt, e.node)).mapM fun k =>
              ((cache k).map Prod.fst).map fun answer =>
                ((true, ⟨.inr k, answer⟩) :
                  Bool × Sigma (ambient + targetSpec StmtIn U δ protocol)))
            (decisionLog.map fun entry => (true, ⟨.inl entry.1, entry.2⟩))
  have hnodes : target.flatMap (fun key => (blockEntries codec key.node key.block).map fun e =>
        (key.stmt, key.salt, e.node)) =
      (view.1.challengeEntries.filter fun e => decide (0 < codec.challengeSize e.1)).map
        fun e => (stmt, salt, e.1) := by
    have hpos := packPath_posChallengeNodes protocol codec path
    have hce := challengeEntries_keys protocol view.1
    rw [view.2] at hce
    rw [← hce] at hpos
    have hfilt : (view.1.challengeEntries.map Sigma.fst).filter
        (fun n => decide (0 < codec.challengeSize n)) =
        (view.1.challengeEntries.filter fun e => decide (0 < codec.challengeSize e.1)).map
          Sigma.fst := List.filter_map
    rw [hfilt] at hpos
    dsimp only [target]
    rw [List.flatMap_assoc]
    have hinner : ∀ q : ChallengeNode plainRoles (packSpec protocol codec),
        ((List.range (Lookahead.numBlocks (U := U)
          ((packCodec protocol codec).challengeSize q))).map fun b =>
            (⟨stmt, salt, q, b⟩ : SqueezeKey StmtIn U δ (packSpec protocol codec))).flatMap
          (fun key => (blockEntries codec key.node key.block).map fun e =>
            (key.stmt, key.salt, e.node)) =
        (packNodeEntries protocol codec q).map fun e => (stmt, salt, e.node) := by
      intro q
      rw [List.flatMap_map,
        show (List.range (Lookahead.numBlocks (U := U)
            ((packCodec protocol codec).challengeSize q))).flatMap
            (fun b => (blockEntries codec q b).map fun e => (stmt, salt, e.node)) =
          ((List.range (Lookahead.numBlocks (U := U)
            ((packCodec protocol codec).challengeSize q))).flatMap (blockEntries codec q)).map
            fun e => (stmt, salt, e.node) from (List.map_flatMap).symm,
        flatMap_blockEntries_eq codec q]
    rw [List.flatMap_congr fun q _ => hinner q]
    rw [show (pathNodes (packSpec protocol codec) (packPathEquiv protocol codec path)).flatMap
        (fun q => (packNodeEntries protocol codec q).map fun e => (stmt, salt, e.node)) =
      ((pathNodes (packSpec protocol codec) (packPathEquiv protocol codec path)).flatMap
        fun q => (packNodeEntries protocol codec q).map RunEntry.node).map
        fun n => (stmt, salt, n) by
      simp [List.map_flatMap, List.map_map, Function.comp_def],
      ← hpos, List.map_map]
    rfl
  rw [htraceFold spongeLog, hallKeys, hnodes, List.mapM_map]
  have hposSub : ∀ entry ∈ view.1.challengeEntries.filter
      (fun e => decide (0 < codec.challengeSize e.1)),
      (cache (stmt, salt, entry.1)).map Prod.fst = some entry.2 :=
    fun entry he =>
      hcache entry (List.mem_filter.mp he).1 (of_decide_eq_true (List.mem_filter.mp he).2)
  have hmapM : ∀ (es : List ((q : ChallengeNode plainRoles protocol) ×
        challengeSpec plainRoles protocol q)),
      (∀ e ∈ es, (cache (stmt, salt, e.1)).map Prod.fst = some e.2) →
      es.mapM (fun e =>
        ((cache (stmt, salt, e.1)).map Prod.fst).map fun answer =>
          ((true, ⟨.inr (stmt, salt, e.1), answer⟩) :
            Bool × Sigma (ambient + targetSpec StmtIn U δ protocol))) =
        some (es.map fun e => (true, ⟨.inr (stmt, salt, e.1), e.2⟩)) := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hs
      rw [List.mapM_cons, hs e List.mem_cons_self,
        ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
      rfl
  change Option.map (· ++ decisionLog.map (fun entry => (true, ⟨.inl entry.1, entry.2⟩)))
    ((view.1.challengeEntries.filter fun e => decide (0 < codec.challengeSize e.1)).mapM fun e =>
      ((cache (stmt, salt, e.1)).map Prod.fst).map fun answer =>
        ((true, ⟨.inr (stmt, salt, e.1), answer⟩) :
          Bool × Sigma (ambient + targetSpec StmtIn U δ protocol))) = _
  rw [hmapM _ hposSub, Option.map_some]

/-- Applying `restoreZeroVerifierLog` to the output of `traceFromCacheRun` on a verifier
execution and salting recovers `FiatShamir.verifierLog` exactly, with no `hpos` assumption. -/
theorem saltedLog_restoreZeroVerifierLog_traceFromCacheRun_verifier
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    {view : TranscriptAt plainRoles protocol path}
    {final : CanonicalDuplexSponge U} {spongeLog : (duplexSpongeForwardOracle StmtIn U).QueryLog}
    (h : simulateQ (spongeTableImpl table)
      (completeFromStart protocol codec stmt salt path).withQueryLog =
      some ((view, final), spongeLog))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hcache : ∀ entry ∈ view.1.challengeEntries, 0 < codec.challengeSize entry.1 →
      (cache (stmt, salt, entry.1)).map Prod.fst = some entry.2)
    (decisionLog : ambient.QueryLog) :
    ((traceFromCacheRun codec occurrences cache
      (taggedVerifierLog true spongeLog decisionLog) []).bind (fun raw =>
        restoreZeroVerifierLog codec stmt salt path (raw.map Prod.snd))).map saltedLog =
      some (FiatShamir.verifierLog stmt
        (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
          salt view) decisionLog) := by
  have hzero : ∀ (q : ChallengeNode plainRoles protocol) (c : challengeSpec plainRoles protocol q),
      ⟨q, c⟩ ∈ view.1.challengeEntries → ∀ hsz : codec.challengeSize q = 0,
        c = codec.decode q (#v[].cast hsz.symm) := by
    rw [completeFromStart_eq_pack, withQueryLog_map, simulateQ_map] at h
    cases hp : simulateQ (spongeTableImpl table)
        (completeFromStart (packSpec protocol codec) (packCodec protocol codec) stmt salt
          (packPathEquiv protocol codec path)).withQueryLog with
    | none => simp [hp] at h
    | some r =>
      rw [hp] at h
      change some ((unpackView protocol codec path r.1.1, r.1.2), r.2) =
        some ((view, final), spongeLog) at h
      obtain ⟨h1, _⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨h11, _⟩ := Prod.mk.inj h1
      intro q c hmem hsz
      rw [← h11] at hmem
      exact unpackView_zero_entry_eq protocol codec path r.1.1 q c hmem hsz
  rw [traceFromCacheRun_verifierLog_eq codec hr hcf stmt salt path h cache hcache decisionLog]
  simp only [Option.bind_some, List.map_append, List.map_map, Function.comp_def]
  have hres := restoreZeroVerifierLog_eq_verifierLog codec stmt salt path view hzero decisionLog
  dsimp only [QueryLog.inl] at hres
  rw [hres]
  simp only [Option.map_some, saltedLog, FiatShamir.verifierLog,
    QueryLog.inr, QueryLog.inl, challengeEntries_prepend_msg, List.map_append, List.map_map,
    Function.comp_def]
  rfl

end VerifierLogRun

end Interactive.DuplexSponge.RunTraceReplay
