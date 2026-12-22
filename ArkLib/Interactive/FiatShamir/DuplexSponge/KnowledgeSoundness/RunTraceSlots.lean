/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunPackMain
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionHybrids

/-!
# Slot invariants and `Lookahead` coupling for `d2sTraceRun`

Supporting lemmas for `RunTraceReplay`:

* `numBlocks_add_mul_R`, `numBlocks_shift_add_eq`, `flatMap_blockEntries_eq`.
* `evalDistEq_uniformSample_vector_add`: splitting a uniform `List.Vector` of length `k₁ + k₂`.
* `sliceWordInto` / `slicePackCache`: slicing packed challenge words along `packNodeEntries`.
* `PackedSlot`, `fillSlots`, `SlotsInv`, `combinedCache`.
* `lookAhead_complete_entrySlice` and `lookAhead_cross_evalDistEq_fill`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunTraceReplay

open OracleComp OracleSpec Interaction PFunctor FreeM
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Arithmetic helpers and block partitioning -/

omit [SpongeUnit U] in
/-- Shifting an offset by `b * R` shifts `numBlocks` by `b`. -/
theorem numBlocks_add_mul_R (b x : Nat) :
    Lookahead.numBlocks (U := U) (b * SpongeSize.R U + x) =
      b + Lookahead.numBlocks (U := U) x := by
  have hR := SpongeSize.R_pos U
  unfold Lookahead.numBlocks
  have hadd : b * SpongeSize.R U + x + SpongeSize.R U - 1 =
      (x + SpongeSize.R U - 1) + SpongeSize.R U * b := by
    ring_nf; omega
  rw [hadd, Nat.add_mul_div_left _ _ hR, Nat.add_comm]

omit [SpongeUnit U] in
/-- For an entry starting in block `b`, `b + numBlocks (shift + len) = numBlocks (off + len)`. -/
theorem numBlocks_shift_add_eq {b off len : Nat} (hle : b * SpongeSize.R U ≤ off) :
    b + Lookahead.numBlocks (U := U) (off - b * SpongeSize.R U + len) =
      Lookahead.numBlocks (U := U) (off + len) := by
  have heq : b * SpongeSize.R U + (off - b * SpongeSize.R U + len) = off + len := by omega
  rw [← heq, numBlocks_add_mul_R]

omit [SpongeSize U] [SpongeUnit U] in
/-- Every entry in a contiguous list has start offset strictly below `total`. -/
theorem contiguous_off_lt_total {codec : Codec protocol U} :
    ∀ {s t : Nat} {es : List (RunEntry codec)},
      RunEntry.Contiguous s es t → ∀ e ∈ es, e.off < t
  | _, _, [], _, _, hm => nomatch hm
  | _, _, hd :: rest, hc, x, hx => by
    obtain ⟨_, hrest⟩ := hc
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hle := contiguous_start_le_total hrest
      have hpos := x.pos; omega
    · exact contiguous_off_lt_total hrest x hx'

omit [SpongeSize U] [SpongeUnit U] in
/-- The entries of `packNodeEntries` strictly before `e` end at or before `e.off`. -/
theorem off_add_len_le_of_lt_off {codec : Codec protocol U} :
    ∀ {s t : Nat} {es : List (RunEntry codec)},
      RunEntry.Contiguous s es t → ∀ {a b : RunEntry codec},
      a ∈ es → b ∈ es → a.off < b.off → a.off + codec.challengeSize a.node ≤ b.off
  | _, _, [], _, _, _, ha, _, _ => nomatch ha
  | _, _, _ :: rest, hc, a, b, ha, hb, hlt => by
    obtain ⟨hoff, hrest⟩ := hc
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · have hge := hrest.off_ge b hb'; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hge := hrest.off_ge a ha'; omega
      · exact off_add_len_le_of_lt_off hrest ha' hb' hlt

omit [SpongeUnit U] in
/-- Partitioning `packNodeEntries` across `block = 0, ..., numBlocks totalLen - 1` preserves
ascending offset order and every entry. -/
theorem flatMap_blockEntries_eq (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    (List.range (Lookahead.numBlocks (U := U)
      ((packCodec protocol codec).challengeSize q))).flatMap (blockEntries codec q) =
      packNodeEntries protocol codec q := by
  have hR := SpongeSize.R_pos U
  have hcont := packNodeEntries_contiguous protocol codec q
  have hdivLt : ∀ e ∈ packNodeEntries protocol codec q,
      e.off / SpongeSize.R U <
        Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize q) := by
    intro e he
    have hlt := contiguous_off_lt_total hcont e he
    have hlen := Lookahead.length_le_numBlocks_mul_R (U := U)
      ((packCodec protocol codec).challengeSize q)
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hstrict : (packNodeEntries protocol codec q).Pairwise (fun a b => a.off < b.off) := by
    have hgen : ∀ {s t : Nat} {es : List (RunEntry codec)},
        RunEntry.Contiguous s es t → es.Pairwise (fun a b => a.off < b.off) := by
      intro s t es hc
      induction es generalizing s with
      | nil => simp
      | cons e rest ih =>
        obtain ⟨hoff, hrest⟩ := hc
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hrest⟩
        have hge := hrest.off_ge x hx; have hpos := e.pos; omega
    exact hgen hcont
  have hdivMono : (packNodeEntries protocol codec q).Pairwise
      (fun a b => a.off / SpongeSize.R U ≤ b.off / SpongeSize.R U) :=
    hstrict.imp fun h => Nat.div_le_div_right h.le
  have hsplit_aux : ∀ (b : Nat) (bs : List Nat) (es : List (RunEntry codec)),
      (∀ b' ∈ bs, b < b') →
      es.Pairwise (fun a b => a.off / SpongeSize.R U ≤ b.off / SpongeSize.R U) →
      (∀ e ∈ es, e.off / SpongeSize.R U ∈ b :: bs) →
      es = es.filter (fun e =>
            decide (b * SpongeSize.R U ≤ e.off ∧ e.off < (b + 1) * SpongeSize.R U)) ++
          es.filter (fun e => decide (e.off / SpongeSize.R U ≠ b)) := by
    intro b bs es hltB hes hmem
    have heq_iff : ∀ e : RunEntry codec,
        (b * SpongeSize.R U ≤ e.off ∧ e.off < (b + 1) * SpongeSize.R U) ↔
          e.off / SpongeSize.R U = b := fun e =>
      ⟨fun ⟨h1, h2⟩ => Nat.div_eq_of_lt_le h1 h2, fun hd => by
        subst hd
        exact ⟨Nat.div_mul_le_self _ _, by
          have := Nat.lt_mul_div_succ e.off hR; rw [Nat.mul_comm] at this; exact this⟩⟩
    induction es with
    | nil => simp
    | cons e rest ihE =>
      obtain ⟨hrestLe, hrestP⟩ := List.pairwise_cons.mp hes
      by_cases hb : e.off / SpongeSize.R U = b
      · have hcond : decide (b * SpongeSize.R U ≤ e.off ∧
            e.off < (b + 1) * SpongeSize.R U) = true := decide_eq_true ((heq_iff e).mpr hb)
        have hne : decide (e.off / SpongeSize.R U ≠ b) = false := decide_eq_false (by omega)
        simp only [List.filter_cons, hcond, hne, ↓reduceIte, Bool.false_eq_true, List.cons_append]
        exact congrArg (e :: ·) (ihE hrestP fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      · have hcond : decide (b * SpongeSize.R U ≤ e.off ∧
            e.off < (b + 1) * SpongeSize.R U) = false :=
          decide_eq_false (mt (heq_iff e).mp hb)
        have hgt : b < e.off / SpongeSize.R U := by
          rcases List.mem_cons.mp (hmem e List.mem_cons_self) with heq | hm
          · exact absurd heq hb
          · exact hltB _ hm
        have hnil : rest.filter (fun x =>
            decide (b * SpongeSize.R U ≤ x.off ∧ x.off < (b + 1) * SpongeSize.R U)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by
            have := hrestLe x hx; simp only [decide_eq_true_eq]
            exact mt (heq_iff x).mp (by omega)
        have hall : rest.filter (fun x => decide (x.off / SpongeSize.R U ≠ b)) = rest :=
          List.filter_eq_self.mpr fun x hx => by
            have := hrestLe x hx; simp only [decide_eq_true_eq]; omega
        have hne : decide (e.off / SpongeSize.R U ≠ b) = true := decide_eq_true hb
        simp only [List.filter_cons, hcond, hne, Bool.false_eq_true, ↓reduceIte, hnil,
          List.nil_append, hall]
  have hgen : ∀ (bs : List Nat) (es : List (RunEntry codec)),
      bs.Pairwise (· < ·) →
      es.Pairwise (fun a b => a.off / SpongeSize.R U ≤ b.off / SpongeSize.R U) →
      (∀ e ∈ es, e.off / SpongeSize.R U ∈ bs) →
      bs.flatMap (fun b => es.filter fun e =>
        decide (b * SpongeSize.R U ≤ e.off ∧ e.off < (b + 1) * SpongeSize.R U)) = es := by
    intro bs
    induction bs with
    | nil =>
      intro es _ _ hmem
      cases es with
      | nil => rfl
      | cons e _ => exact absurd (hmem e List.mem_cons_self) (by simp)
    | cons b bs ih =>
      intro es hbs hes hmem
      obtain ⟨hltB, hbs'⟩ := List.pairwise_cons.mp hbs
      have hsp := hsplit_aux b bs es hltB hes hmem
      have hcongr : bs.flatMap (fun b' =>
          (es.filter fun e => decide (e.off / SpongeSize.R U ≠ b)).filter fun e =>
            decide (b' * SpongeSize.R U ≤ e.off ∧ e.off < (b' + 1) * SpongeSize.R U)) =
          bs.flatMap (fun b' => es.filter fun e =>
            decide (b' * SpongeSize.R U ≤ e.off ∧ e.off < (b' + 1) * SpongeSize.R U)) := by
        refine List.flatMap_congr fun b' hb' => ?_
        rw [List.filter_filter]
        refine List.filter_congr fun e _ => ?_
        have hnb : b' ≠ b := Nat.ne_of_gt (hltB b' hb')
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨fun h => h.1, fun h1 => ⟨h1, fun he => hnb ?_⟩⟩
        have hd : e.off / SpongeSize.R U = b' := Nat.div_eq_of_lt_le h1.1 h1.2
        exact hd.symm.trans he
      rw [List.flatMap_cons, ← hcongr,
        ih (es.filter fun e => decide (e.off / SpongeSize.R U ≠ b)) hbs' (hes.filter _)
          (fun e he => by
            obtain ⟨hem, hne⟩ := List.mem_filter.mp he
            rcases List.mem_cons.mp (hmem e hem) with h | h
            · exact absurd h (of_decide_eq_true hne)
            · exact h)]
      exact hsp.symm
  exact hgen _ _ List.pairwise_lt_range hdivMono fun e he => List.mem_range.mpr (hdivLt e he)

/-- Concatenate two `List.Vector` values. -/
def vecAppend {α : Type} {m n : Nat} (a : List.Vector α m) (b : List.Vector α n) :
    List.Vector α (m + n) :=
  ⟨a.1 ++ b.1, by simp [a.2, b.2]⟩

/-- Cast the length index of a `List.Vector`. -/
def vecCast {α : Type} {m n : Nat} (h : m = n) (v : List.Vector α m) : List.Vector α n :=
  ⟨v.1, h ▸ v.2⟩

/-- Splitting a uniform `List.Vector` of length `k₁ + k₂` yields two independent uniform vectors. -/
theorem evalDistEq_uniformSample_vector_add {α : Type} [SampleableType α] (k₁ k₂ : Nat) :
    ($ᵗ (List.Vector α (k₁ + k₂))) =ᵈ (do
      let v₁ ← $ᵗ (List.Vector α k₁)
      let v₂ ← $ᵗ (List.Vector α k₂)
      pure (vecAppend v₁ v₂)) := by
  induction k₁ with
  | zero =>
    have h0 : ($ᵗ (List.Vector α 0)) =ᵈ (pure List.Vector.nil : ProbComp (List.Vector α 0)) := by
      refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
      have huniq : ∀ v : List.Vector α 0, v = List.Vector.nil := fun ⟨l, hl⟩ => by
        cases l with
        | nil => rfl
        | cons _ _ => simp at hl
      by_cases hp : p List.Vector.nil
      · have h1 : prEvent (p <$> ($ᵗ (List.Vector α 0))) = 1 :=
          (prEvent_eq_one_iff _ _).mpr fun b _ => by rwa [huniq b]
        rw [h1]; simp [hp]
      · have h0' : prEvent (p <$> ($ᵗ (List.Vector α 0))) = 0 :=
          (prEvent_eq_zero_iff _ _).mpr fun b _ => by rwa [huniq b]
        rw [h0']; simp [hp]
    have hcast0 : ($ᵗ (List.Vector α (0 + k₂))) =ᵈ
        vecCast (Nat.zero_add k₂).symm <$> ($ᵗ (List.Vector α k₂)) :=
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (f := vecCast (α := α) (Nat.zero_add k₂).symm)
        ⟨fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector α (0 + k₂) => v.1) h),
         fun y => ⟨vecCast (Nat.zero_add k₂) y, Subtype.ext rfl⟩⟩).symm
    refine hcast0.trans (EvalDistEq.trans ?_ (h0.bind_left _).symm)
    simp only [map_eq_pure_bind, LawfulMonad.pure_bind]
    have hnil : ∀ v : List.Vector α k₂,
        vecCast (Nat.zero_add k₂).symm v = vecAppend List.Vector.nil v := fun _ => Subtype.ext rfl
    simp only [hnil]
    exact EvalDistEq.rfl
  | succ n ih =>
    have hadd : n + 1 + k₂ = (n + k₂) + 1 := by omega
    have h1 := SampleableType.evalDistEq_uniformSample_vector_succ (α := α) (n + k₂)
    have h2 := SampleableType.evalDistEq_uniformSample_vector_succ (α := α) n
    have hcast : ($ᵗ (List.Vector α (n + 1 + k₂))) =ᵈ
        (vecCast hadd.symm) <$> ($ᵗ (List.Vector α ((n + k₂) + 1))) :=
      (SampleableType.map_uniformSample_evalDistEq_of_bijective (f := vecCast (α := α) hadd.symm)
        ⟨fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector α (n + 1 + k₂) => v.1) h),
         fun y => ⟨vecCast hadd y, Subtype.ext rfl⟩⟩).symm
    refine hcast.trans ((h1.map _).trans ?_)
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    refine (EvalDistEq.bind_right _ fun a => ih.bind_left _).trans ?_
    refine EvalDistEq.trans ?_ (h2.bind_left _).symm
    simp only [bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right _ fun a =>
      EvalDistEq.bind_right _ fun v₁ =>
      EvalDistEq.bind_right _ fun v₂ => ?_
    have heq : vecCast hadd.symm (List.Vector.cons a (vecAppend v₁ v₂)) =
        vecAppend (List.Vector.cons a v₁) v₂ := Subtype.ext rfl
    rw [heq]

/-! ## Slicing a packed cache into an original cache -/

section SliceCache

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  (codec : Codec protocol U)
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]

/-- Insert one sliced run entry into an original `challengeWordSpec` cache. -/
def sliceEntryInto
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q))
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) :
    (challengeWordSpec StmtIn U δ codec).QueryCache :=
  if hle : e.off + codec.challengeSize e.node ≤ (packCodec protocol codec).challengeSize q then
    let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
      simp [min_eq_left hle])
    c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
  else c

/-- Slice one packed word `w` at `q` into an original `challengeWordSpec` cache. -/
def sliceWordInto
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q))
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (challengeWordSpec StmtIn U δ codec).QueryCache :=
  (packNodeEntries protocol codec q).foldl (sliceEntryInto codec stmt salt q w) oc

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] in
theorem sliceWordInto_self
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q))
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (e : RunEntry codec) (he : e ∈ packNodeEntries protocol codec q) :
    ∃ hle : e.off + codec.challengeSize e.node ≤ (packCodec protocol codec).challengeSize q,
      sliceWordInto codec stmt salt q w oc (stmt, salt, e.node) =
        let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
          simp [min_eq_left hle])
        some (codec.decode e.node sl, sl) := by
  have hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec q) e he
  refine ⟨hle, ?_⟩
  have hpres : ∀ (ys : List (RunEntry codec))
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache),
      e.node ∉ ys.map RunEntry.node →
      ys.foldl (sliceEntryInto codec stmt salt q w) c (stmt, salt, e.node) =
        c (stmt, salt, e.node) := by
    intro ys; induction ys with
    | nil => intro _ _; rfl
    | cons y ys ihY =>
      intro c hny
      simp only [List.map_cons, List.mem_cons, not_or] at hny
      simp only [List.foldl_cons]
      rw [ihY _ hny.2]
      unfold sliceEntryInto
      split
      · exact QueryCache.cacheQuery_of_ne _ _ fun h => hny.1 (congrArg (fun z => z.2.2) h)
      · rfl
  have hgen : ∀ (es : List (RunEntry codec))
      (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
      e ∈ es → (es.map RunEntry.node).Nodup →
      es.foldl (sliceEntryInto codec stmt salt q w) acc (stmt, salt, e.node) =
        let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
          simp [min_eq_left hle])
        some (codec.decode e.node sl, sl) := by
    intro es; induction es with
    | nil => intro _ hm _; cases hm
    | cons x xs ih =>
      intro acc hm hndX
      simp only [List.map_cons, List.nodup_cons] at hndX
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hpres xs _ hndX.1]
        unfold sliceEntryInto
        simp only [hle, ↓reduceDIte]
        exact QueryCache.cacheQuery_self _ _ _
      · exact ih _ hm' hndX.2
  exact hgen _ oc he (packNodeEntries_nodup protocol codec q)

omit [SpongeSize U] [SpongeUnit U]
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] in
theorem sliceWordInto_of_ne
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q))
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (k : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (hne : ∀ e ∈ packNodeEntries protocol codec q, k ≠ (stmt, salt, e.node)) :
    sliceWordInto codec stmt salt q w oc k = oc k := by
  have hgen : ∀ (es : List (RunEntry codec))
      (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
      (∀ e ∈ es, k ≠ (stmt, salt, e.node)) →
      es.foldl (sliceEntryInto codec stmt salt q w) acc k = acc k := by
    intro es; induction es with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hn
      simp only [List.foldl_cons]
      rw [ih _ (fun y hy => hn y (List.mem_cons_of_mem _ hy))]
      unfold sliceEntryInto
      split
      · exact QueryCache.cacheQuery_of_ne _ _ (hn x List.mem_cons_self)
      · rfl
  exact hgen _ oc hne

/-- Slice all packed words stored at `keys` in `pc` into an original `challengeWordSpec` cache. -/
def slicePackCache
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles (packSpec protocol codec)))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    (challengeWordSpec StmtIn U δ codec).QueryCache :=
  keys.foldl (fun oc k =>
    match pc k with
    | none => oc
    | some (_, w) => sliceWordInto codec k.1 k.2.1 k.2.2 w oc) ∅

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] in
theorem slicePackCache_apply_of_mem
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles (packSpec protocol codec)))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (k : StmtIn × Vector U δ × ChallengeNode plainRoles (packSpec protocol codec))
    (hk : k ∈ keys)
    (w : Vector U ((packCodec protocol codec).challengeSize k.2.2))
    (hpc : pc k = some ((packCodec protocol codec).decode k.2.2 w, w))
    (e : RunEntry codec) (he : e ∈ packNodeEntries protocol codec k.2.2) :
    ∃ hle : e.off + codec.challengeSize e.node ≤ (packCodec protocol codec).challengeSize k.2.2,
      slicePackCache codec keys pc (k.1, k.2.1, e.node) =
        let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
          simp [min_eq_left hle])
        some (codec.decode e.node sl, sl) := by
  have hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec k.2.2) e he
  refine ⟨hle, ?_⟩
  let target : (challengeWordSpec StmtIn U δ codec).Range (k.1, k.2.1, e.node) :=
    let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
      simp [min_eq_left hle])
    (codec.decode e.node sl, sl)
  have hrest : ∀ (rs : List (StmtIn × Vector U δ ×
        ChallengeNode plainRoles (packSpec protocol codec)))
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache),
      c (k.1, k.2.1, e.node) = some target →
      rs.foldl (fun oc k'' =>
        match pc k'' with
        | none => oc
        | some (_, w'') => sliceWordInto codec k''.1 k''.2.1 k''.2.2 w'' oc) c
        (k.1, k.2.1, e.node) = some target := by
    intro rs; induction rs with
    | nil => intro _ hc; exact hc
    | cons r rs ihR =>
      intro c hc; simp only [List.foldl_cons]; apply ihR
      cases hpr : pc r with
      | none => exact hc
      | some pair =>
        by_cases heq : ∃ e' ∈ packNodeEntries protocol codec r.2.2,
            (k.1, k.2.1, e.node) = (r.1, r.2.1, e'.node)
        · obtain ⟨e', he', hkeq⟩ := heq
          have hs : r.1 = k.1 := (congrArg Prod.fst hkeq).symm
          have hsa : r.2.1 = k.2.1 := (congrArg (fun z => z.2.1) hkeq).symm
          have hn : e'.node = e.node := (congrArg (fun z => z.2.2) hkeq).symm
          have hq : r.2.2 = k.2.2 := packNodeEntries_disjoint he' he hn
          have hrk : r = k := by
            rcases r with ⟨r1, r2, r3⟩; rcases k with ⟨k1, k2, k3⟩
            dsimp only at hs hsa hq; subst hs; subst hsa; subst hq; rfl
          subst hrk
          rcases pair with ⟨pf, pw⟩
          have hpw : pw = w := by
            have := Option.some.inj (hpr.symm.trans hpc)
            exact congrArg Prod.snd this
          change sliceWordInto codec r.1 r.2.1 r.2.2 pw c (r.1, r.2.1, e.node) = some target
          rw [hpw]
          exact (sliceWordInto_self codec r.1 r.2.1 r.2.2 w c e he).2
        · push Not at heq
          rcases pair with ⟨pf, pw⟩
          change sliceWordInto codec r.1 r.2.1 r.2.2 pw c (k.1, k.2.1, e.node) = some target
          rw [sliceWordInto_of_ne codec r.1 r.2.1 r.2.2 pw c _ heq]
          exact hc
  have hgen : ∀ (ks : List (StmtIn × Vector U δ ×
        ChallengeNode plainRoles (packSpec protocol codec)))
      (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
      k ∈ ks →
      ks.foldl (fun oc k' =>
        match pc k' with
        | none => oc
        | some (_, w') => sliceWordInto codec k'.1 k'.2.1 k'.2.2 w' oc) acc
        (k.1, k.2.1, e.node) = some target := by
    intro ks; induction ks with
    | nil => intro _ hm; cases hm
    | cons k' rest ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hpc]
        exact hrest rest _ (sliceWordInto_self codec k.1 k.2.1 k.2.2 w acc e he).2
      · exact ih _ hm'
  exact hgen keys ∅ hk

end SliceCache

/-! ## Packed history slots and `Lookahead` coupling -/

section TraceReplay

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  (codec : Codec protocol U)
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
  [SampleableType U]

/-- Proof slot for one packed challenge word during `d2sTraceRun` replay. -/
structure PackedSlot where
  history : SqueezeHistory StmtIn U δ (packSpec protocol codec)
  fixed : Option (Vector U ((packCodec protocol codec).challengeSize history.key.2.2))

/-- Sample a single slot's packed word (or return its fixed value). -/
def slotWord (s : PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec) :
    ProbComp (Vector U ((packCodec protocol codec).challengeSize s.history.key.2.2)) :=
  match s.fixed with
  | some w => pure w
  | none => Prod.fst <$> s.history.fill (packCodec protocol codec)

/-- Sample all unfixed slots independently to produce the packed word cache. -/
def fillSlots :
    List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec) →
      ProbComp (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache
  | [] => pure ∅
  | s :: rest => do
    let word ← slotWord codec s
    let cache ← fillSlots rest
    pure (cache.cacheQuery (spec := challengeWordSpec StmtIn U δ (packCodec protocol codec))
      s.history.key ((packCodec protocol codec).decode s.history.key.2.2 word, word))

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- When no slot is fixed yet, `fillSlots` has the exact cache distribution of `fillHistories`. -/
theorem fillSlots_pending_eq
    (histories : List (SqueezeHistory StmtIn U δ (packSpec protocol codec))) :
    fillSlots codec (histories.map fun h => ⟨h, none⟩) =
      Prod.fst <$> fillHistories (packCodec protocol codec) histories := by
  induction histories with
  | nil => simp [fillSlots, fillHistories]
  | cons h rest ih =>
    simp only [List.map_cons, fillSlots, slotWord, fillHistories, ih, _root_.map_bind,
      bind_map_left]
    rfl

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Reordering a slot to the front preserves the distribution of `fillSlots`. -/
theorem fillSlots_select
    (pre post : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec))
    (s : PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec)
    (hnd : s.history.key ∉ pre.map (fun x => x.history.key)) :
    fillSlots codec (pre ++ s :: post) =ᵈ fillSlots codec (s :: (pre ++ post)) := by
  induction pre with
  | nil => exact EvalDistEq.rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnd
    have hih := ih hnd.2
    simp only [List.cons_append, fillSlots]
    refine (EvalDistEq.bind_right _ fun w₁ => hih.bind_left _).trans ?_
    simp only [fillSlots, bind_assoc, LawfulMonad.pure_bind]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun w₂ => EvalDistEq.bind_right _ fun w₁ =>
      EvalDistEq.bind_right _ fun cache => ?_
    refine (congrArg (pure (f := ProbComp)) ?_) ▸ EvalDistEq.rfl
    ext k
    simp only [QueryCache.cacheQuery, QueryCache.ofFn]
    by_cases hks : k = s.history.key <;> by_cases hkp : k = p.history.key
    · exact absurd (hks.symm.trans hkp) hnd.1
    · subst hks; simp only [Function.update_of_ne hkp, Function.update_self]
    · subst hkp; simp only [Function.update_of_ne hks, Function.update_self]
    · simp only [Function.update_of_ne hks, Function.update_of_ne hkp]

omit [SpongeUnit U] [DecidableEq U] [SampleableType U] in
/-- Flattening a list of `R`-unit blocks has length `blocks.length * R`. -/
theorem length_flatMap_rate (blocks : List (Vector U (SpongeSize.R U))) :
    (blocks.flatMap Vector.toList).length = blocks.length * SpongeSize.R U := by
  induction blocks with
  | nil => simp
  | cons b bs ih => simp [ih, Nat.add_mul]; omega

omit [SpongeUnit U] [DecidableEq U] [SampleableType U] in
/-- Dropping `b * R` units from a flattened list of `R`-unit blocks drops the first `b` blocks. -/
theorem drop_mul_R_flatMap (blocks : List (Vector U (SpongeSize.R U))) (b : Nat) :
    (blocks.flatMap Vector.toList).drop (b * SpongeSize.R U) =
      (blocks.drop b).flatMap Vector.toList := by
  induction b generalizing blocks with
  | zero => simp
  | succ b ih =>
    cases blocks with
    | nil => simp
    | cons hd tl =>
      have hmul : (b + 1) * SpongeSize.R U = SpongeSize.R U + b * SpongeSize.R U := by ring
      rw [hmul, List.flatMap_cons, List.drop_append, List.drop_of_length_le (by simp),
        List.nil_append]
      have hsub : SpongeSize.R U + b * SpongeSize.R U - hd.toList.length = b * SpongeSize.R U := by
        simp
      rw [hsub, List.drop_succ_cons]
      exact ih tl

omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] in
/-- Every recorded rate output matches the corresponding units of every completed word. -/
theorem history_fill_unit_eq
    (h : SqueezeHistory StmtIn U δ (packSpec protocol codec))
    {w : Vector U ((packCodec protocol codec).challengeSize h.key.2.2)}
    {pend : Option (RateOnlyCacheEntry (U := U))}
    (hw : (w, pend) ∈ support (h.fill (packCodec protocol codec)))
    (i : Nat) (hi : i < h.outputs.length * SpongeSize.R U)
    (hilt : i < (packCodec protocol codec).challengeSize h.key.2.2) :
    w[i]'hilt =
      ((h.outputs.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).getD i 0 := by
  simp only [SqueezeHistory.fill, mem_support_bind_iff, mem_support_pure_iff] at hw
  obtain ⟨completed, hc, heq⟩ := hw
  cases heq
  obtain ⟨suffix, hblocks, _, _⟩ := RateOnlyTail.complete_support _ _ hc
  simp only [Vector.getElem_ofFn, hblocks, List.flatMap_append]
  have hlen : i <
      ((h.outputs.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).length := by
    rw [length_flatMap_rate, List.length_map]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

omit [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] [SampleableType U] in
/-- Every block of `packNodeEntries` visited by a forward entry in a collision-free recorded
table lies inside `h.outputs`, and its suffix forms a valid chain for `Lookahead`. -/
theorem history_block_chain
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree)
    (h : SqueezeHistory StmtIn U δ (packSpec protocol codec))
    (hv : h.Valid (packCodec protocol codec) table)
    (input out : CanonicalSpongeState U)
    (hmem : .forward input out ∈ table)
    (key : SqueezeKey StmtIn U δ (packSpec protocol codec))
    (hk : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input = .some key)
    (hkey : key.wordKey = h.key) :
    let suffix := h.outputs.drop key.block
    key.block < h.outputs.length ∧
    suffix ≠ [] ∧
    (input :: suffix).IsChain (fun a b => .forward a b ∈ table) ∧
    (0 < h.remaining → ∀ last, suffix.getLast? = some last → table.forwardLookup last = none) := by
  have haligned := packCodec_challengesAligned protocol codec
  have hhon := Codec.honestSqueezeInput_of_backtrackSqueezeKey (packCodec protocol codec)
    haligned hr hcf input key hk
  have hbound := ((Codec.honestSqueezeInput_eq_some_iff (packCodec protocol codec)
    table key input).mp hhon).1
  have hcount : key.block < Lookahead.numBlocks (U := U)
      ((packCodec protocol codec).challengeSize h.key.2.2) := by
    rw [← hkey]
    change key.block < Lookahead.numBlocks (U := U)
      ((packCodec protocol codec).challengeSize key.node)
    have hR := SpongeSize.R_pos U
    rw [Lookahead.numBlocks, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hR, Nat.add_mul,
      Nat.one_mul]; omega
  have hlup : table.forwardLookup input = some out :=
    SpongeTable.forwardLookup_of_mem hr.queriesFresh hcf hmem
  have hprev : iterateLookup table key.block h.start = some input := by
    have hst : honestSqueezeInput (packCodec protocol codec) table
        ⟨key.stmt, key.salt, key.node, 0⟩ = some h.start := by
      have hf := hv.first; rwa [← hkey] at hf
    simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hhon hst
    obtain ⟨_, _, c₁, hc₁, st₁, hst₁, sp₁, hsp₁, hrun₁⟩ := hhon
    obtain ⟨_, _, c₂, hc₂, st₂, hst₂, sp₂, hsp₂, hrun₂⟩ := hst
    have : c₁ = c₂ := Option.some.inj (hc₁.symm.trans hc₂); subst this
    have : st₁ = st₂ := Option.some.inj (hst₁.symm.trans hst₂); subst this
    have : sp₁ = sp₂ := Option.some.inj (hsp₁.symm.trans hsp₂); subst this
    simp only [iterateLookup, Option.some.injEq] at hrun₂
    rwa [← hrun₂]
  have hiter : iterateLookup table (key.block + 1) h.start = some out := by
    simp only [iterateLookup, hprev, Option.bind_some, hlup]
  obtain ⟨hb, _⟩ := hv.lookup_eq_output (packCodec protocol codec) hr.queriesFresh hcf
    key.block out hcount hiter
  have hsne : h.outputs.drop key.block ≠ [] := by simp [hb]
  have hchainIn :
      (input :: h.outputs.drop key.block).IsChain (fun a b => .forward a b ∈ table) := by
    have hdrop : (h.start :: h.outputs).drop key.block = input :: h.outputs.drop key.block := by
      cases hkEq : key.block with
      | zero =>
        rw [hkEq] at hprev; simp only [iterateLookup, Option.some.injEq] at hprev; simp [hprev]
      | succ b =>
        rw [hkEq] at hprev; simp only [List.drop_succ_cons]
        have ⟨_, heq'⟩ := hv.lookup_eq_output (packCodec protocol codec) hr.queriesFresh hcf
          b input (by omega) hprev
        rw [List.drop_eq_getElem_cons (by omega), heq']
    rw [← hdrop]; exact hv.chain.drop key.block
  refine ⟨hb, hsne, hchainIn, fun hrem last hlast => ?_⟩
  have hlastEq : last = h.frontier := by
    have : (h.outputs.drop key.block).getLast? = h.outputs.getLast? := by
      conv_rhs => rw [← List.take_append_drop key.block h.outputs]
      exact (List.getLast?_append_of_ne_nil _ hsne).symm
    rw [this] at hlast
    simp only [SqueezeHistory.frontier, List.getLastD_eq_getLast?, hlast, Option.getD_some]
  subst hlastEq; exact hv.fresh hrem

omit [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] in
/-- Deterministic `Lookahead` on a completely recorded suffix reproduces the entry slice. -/
theorem lookAhead_complete_entrySlice
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (h : SqueezeHistory StmtIn U δ (packSpec protocol codec))
    (input : CanonicalSpongeState U) (b : Nat) (hb : b < h.outputs.length)
    (hchain : (input :: h.outputs.drop b).IsChain (fun a c => .forward a c ∈ table))
    (e : RunEntry codec) (he : e ∈ blockEntries codec h.key.2.2 b)
    (hend : e.off + codec.challengeSize e.node ≤ h.outputs.length * SpongeSize.R U)
    (w : Vector U ((packCodec protocol codec).challengeSize h.key.2.2))
    {pend : Option (RateOnlyCacheEntry (U := U))}
    (hw : (w, pend) ∈ support (h.fill (packCodec protocol codec))) :
    let shift := e.off - b * SpongeSize.R U
    let len := codec.challengeSize e.node
    let hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec h.key.2.2)
      e (List.mem_filter.mp he).1
    ∃ full : Vector U (shift + len),
      Lookahead.lookAhead
        (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
        input (shift + len) = pure (.some full) ∧
      (full.drop shift).cast (by omega) =
        ((w.extract e.off (e.off + len)).cast (by dsimp only [len]; omega) : Vector U len) := by
  have ⟨_, hlo, hhi⟩ := (mem_blockEntries_iff codec h.key.2.2 b e).mp he
  let shift := e.off - b * SpongeSize.R U
  let len := codec.challengeSize e.node
  have hnbEq : b + Lookahead.numBlocks (U := U) (shift + len) =
      Lookahead.numBlocks (U := U) (e.off + len) := numBlocks_shift_add_eq (U := U) (len := len) hlo
  have hR := SpongeSize.R_pos U
  have hnbLe : Lookahead.numBlocks (U := U) (shift + len) ≤ (h.outputs.drop b).length := by
    have hnbTot : Lookahead.numBlocks (U := U) (e.off + len) ≤ h.outputs.length := by
      unfold Lookahead.numBlocks
      have hsub : e.off + len + SpongeSize.R U - 1 ≤
          h.outputs.length * SpongeSize.R U + (SpongeSize.R U - 1) := by omega
      have hdiv : (h.outputs.length * SpongeSize.R U + (SpongeSize.R U - 1)) / SpongeSize.R U =
          h.outputs.length := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      exact (Nat.div_le_div_right hsub).trans_eq hdiv
    rw [List.length_drop]
    have hleB : b ≤ h.outputs.length := hb.le
    omega
  let outPrefix := (h.outputs.drop b).take (Lookahead.numBlocks (U := U) (shift + len))
  have houtLen : outPrefix.length = Lookahead.numBlocks (U := U) (shift + len) := by
    simp only [outPrefix, List.length_take, Nat.min_eq_left hnbLe]
  have houtNe : outPrefix ≠ [] := by
    intro hnil; have hl := congrArg List.length hnil; rw [houtLen, List.length_nil] at hl
    have hpos : 0 < Lookahead.numBlocks (U := U) (shift + len) := by
      have := e.pos; unfold Lookahead.numBlocks; exact Nat.div_pos (by omega) hR
    omega
  let full : Vector U (shift + len) := Vector.ofFn fun i : Fin (shift + len) =>
    ((outPrefix.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).getD i.val 0
  have hfullList : full.toList =
      ((outPrefix.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).take
        (shift + len) := by
    apply List.ext_getElem
    · have hlenR : ((outPrefix.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).length =
          Lookahead.numBlocks (U := U) (shift + len) * SpongeSize.R U := by
        rw [length_flatMap_rate, List.length_map, houtLen]
      have hge := Lookahead.length_le_numBlocks_mul_R (U := U) (shift + len)
      simp only [full, Vector.length_toList, List.length_take, hlenR, Nat.min_eq_left hge]
    · intro i h1 h2
      have hlt : i <
          ((outPrefix.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).length := by
        rw [List.length_take] at h2; omega
      simp only [full, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_take,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hchainPref : (input :: outPrefix).IsChain (fun a c => .forward a c ∈ table) := by
    have htk : input :: outPrefix = (input :: h.outputs.drop b).take (outPrefix.length + 1) := by
      simp [outPrefix, houtLen]
    rw [htk]; exact hchain.take _
  refine ⟨full, lookAhead_of_recorded_chain hr hcf input outPrefix _ houtNe
    hchainPref houtLen full hfullList, ?_⟩
  have hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec h.key.2.2)
    e (List.mem_filter.mp he).1
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_cast, Vector.getElem_drop, Vector.getElem_extract, full,
    Vector.getElem_ofFn]
  have hidxLt : e.off + i < (packCodec protocol codec).challengeSize h.key.2.2 := by omega
  have hidxEnd : e.off + i < h.outputs.length * SpongeSize.R U := by omega
  rw [history_fill_unit_eq codec h hw (e.off + i) hidxEnd hidxLt]
  have hshiftEq : e.off + i = b * SpongeSize.R U + (shift + i) := by omega
  conv_rhs =>
    rw [hshiftEq, show ∀ (l : List U) (n j : Nat), l.getD (n + j) 0 = (l.drop n).getD j 0 from
      fun l n j => by simp [List.getD_eq_getElem?_getD, List.getElem?_drop],
      drop_mul_R_flatMap, ← List.map_drop]
  have hpref : (outPrefix.map CanonicalSpongeState.rateSegment).flatMap Vector.toList =
      (((h.outputs.drop b).map CanonicalSpongeState.rateSegment).flatMap Vector.toList).take
        (outPrefix.length * SpongeSize.R U) := by
    have htake : ∀ (rs : List (Vector U (SpongeSize.R U))) (m : Nat),
        (rs.take m).flatMap Vector.toList =
          (rs.flatMap Vector.toList).take (m * SpongeSize.R U) := by
      intro rs m; induction m generalizing rs with
      | zero => simp
      | succ m ih =>
        cases rs with
        | nil => simp
        | cons r rs =>
          have hmul : (m + 1) * SpongeSize.R U = SpongeSize.R U + m * SpongeSize.R U := by ring
          have hstep :
              (r.toList ++ rs.flatMap Vector.toList).take (SpongeSize.R U + m * SpongeSize.R U) =
              r.toList ++ (rs.flatMap Vector.toList).take (m * SpongeSize.R U) := by
            rw [List.take_append,
              List.take_of_length_le (show r.toList.length ≤ SpongeSize.R U + m * SpongeSize.R U by
                simp)]
            simp
          simp only [List.take_succ_cons, List.flatMap_cons, hmul, hstep, ih]
    rw [show outPrefix.map CanonicalSpongeState.rateSegment =
      ((h.outputs.drop b).map CanonicalSpongeState.rateSegment).take
        (Lookahead.numBlocks (U := U) (shift + len)) from List.map_take,
      htake, houtLen]
  have hilt : shift + i < outPrefix.length * SpongeSize.R U := by
    rw [houtLen]
    exact Nat.lt_of_lt_of_le (by omega) (Lookahead.length_le_numBlocks_mul_R (U := U) (shift + len))
  rw [hpref, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hilt]

omit [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] in
/-- Partially recorded `Lookahead` on the unique entry crossing `h.outputs.length * R` has the
exact law of sampling `h.fill (packCodec protocol codec)` and slicing that entry. -/
theorem lookAhead_cross_evalDistEq_fill
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (h : SqueezeHistory StmtIn U δ (packSpec protocol codec))
    (hv : h.Valid (packCodec protocol codec) table)
    (input : CanonicalSpongeState U) (b : Nat) (hb : b < h.outputs.length)
    (hchain : (input :: h.outputs.drop b).IsChain (fun a c => .forward a c ∈ table))
    (hstop : 0 < h.remaining → ∀ last, (h.outputs.drop b).getLast? = some last →
      table.forwardLookup last = none)
    (e : RunEntry codec) (he : e ∈ blockEntries codec h.key.2.2 b)
    (hcross : h.outputs.length * SpongeSize.R U < e.off + codec.challengeSize e.node) :
    let shift := e.off - b * SpongeSize.R U
    let len := codec.challengeSize e.node
    let hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec h.key.2.2)
      e (List.mem_filter.mp he).1
    (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (Lookahead.lookAhead
        (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p
        input (shift + len))).map (fun res => match res with
          | .some full => some ((full.drop shift).cast (by omega))
          | _ => none) =ᵈ
      (fun w => some (((w.extract e.off (e.off + len)).cast
          (by dsimp only [len]; omega) : Vector U len))) <$>
        (Prod.fst <$> h.fill (packCodec protocol codec)) := by
  have ⟨_, hlo, _⟩ := (mem_blockEntries_iff codec h.key.2.2 b e).mp he
  let shift := e.off - b * SpongeSize.R U
  let len := codec.challengeSize e.node
  have hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec h.key.2.2)
    e (List.mem_filter.mp he).1
  have hnbEq : b + Lookahead.numBlocks (U := U) (shift + len) =
      Lookahead.numBlocks (U := U) (e.off + len) := numBlocks_shift_add_eq (U := U) (len := len) hlo
  have hR := SpongeSize.R_pos U
  have hgt : h.outputs.length < Lookahead.numBlocks (U := U) (e.off + len) := by
    have := Lookahead.length_le_numBlocks_mul_R (U := U) (e.off + len)
    by_contra hnot; push Not at hnot
    have := Nat.mul_le_mul_right (SpongeSize.R U) hnot; omega
  have hnbLeTot : Lookahead.numBlocks (U := U) (e.off + len) ≤
      Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize h.key.2.2) := by
    unfold Lookahead.numBlocks; exact Nat.div_le_div_right (by omega)
  have hremPos : 0 < h.remaining := by
    have hlenV := hv.length
    omega
  have hsne : h.outputs.drop b ≠ [] := by simp [hb]
  have hlenSuffix : (h.outputs.drop b).length ≤ Lookahead.numBlocks (U := U) (shift + len) := by
    rw [List.length_drop]; have hleB : b ≤ h.outputs.length := hb.le; omega
  have hlook := lookAhead_evalDistEq_of_recorded_chain hr hcf input (h.outputs.drop b)
    (shift + len) hsne hchain hlenSuffix (fun _ => hstop hremPos)
  let k₁ := Lookahead.numBlocks (U := U) (shift + len) - (h.outputs.drop b).length
  let k₂ := h.remaining - k₁
  have hkSum : k₁ + k₂ = h.remaining := by
    dsimp only [k₁, k₂]; rw [List.length_drop]; have hlenV := hv.length; have := hb.le; omega
  have hfillEq : Prod.fst <$> h.fill (packCodec protocol codec) =ᵈ
      (do
        let f₁ ← $ᵗ (List.Vector (Vector U (SpongeSize.R U)) k₁)
        let f₂ ← $ᵗ (List.Vector (Vector U (SpongeSize.R U)) k₂)
        pure (Vector.ofFn fun i : Fin ((packCodec protocol codec).challengeSize h.key.2.2) =>
          ((h.outputs.map CanonicalSpongeState.rateSegment ++
            (f₁.toList ++ f₂.toList)).flatMap Vector.toList).getD i.val 0)) := by
    simp only [SqueezeHistory.fill, RateOnlyTail.complete, _root_.map_bind,
      LawfulApplicative.map_pure, bind_assoc, LawfulMonad.pure_bind]
    rw [← hkSum]
    refine ((evalDistEq_uniformSample_vector_add k₁ k₂).bind_left _).trans ?_
    simp only [bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right _ fun f₁ => EvalDistEq.bind_right _ fun f₂ => ?_
    have hto : (vecAppend f₁ f₂).toList = f₁.toList ++ f₂.toList := rfl
    rw [hto]
  refine (hlook.map _).trans (EvalDistEq.trans ?_ (hfillEq.map _).symm)
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  refine EvalDistEq.bind_right ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) k₁)) fun f₁ => ?_
  refine (EvalDistEq.bind_const ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) k₂)) _).symm.trans ?_
  refine EvalDistEq.bind_right _ fun f₂ => ?_
  have hval : ((Vector.ofFn fun i : Fin (shift + len) =>
      (((h.outputs.drop b).map CanonicalSpongeState.rateSegment ++ f₁.toList).flatMap
        Vector.toList).getD i.val 0).drop (e.off - b * SpongeSize.R U)).cast (by omega) =
    (((Vector.ofFn fun i : Fin ((packCodec protocol codec).challengeSize h.key.2.2) =>
        ((h.outputs.map CanonicalSpongeState.rateSegment ++
          (f₁.toList ++ f₂.toList)).flatMap Vector.toList).getD i.val 0).extract
          e.off (e.off + len)).cast (by dsimp only [len]; omega) : Vector U len) := by
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_cast, Vector.getElem_drop, Vector.getElem_extract,
      Vector.getElem_ofFn]
    have hshiftEq : e.off + i = b * SpongeSize.R U + (shift + i) := by omega
    conv_rhs =>
      rw [hshiftEq, show ∀ (l : List U) (n j : Nat), l.getD (n + j) 0 = (l.drop n).getD j 0 from
        fun l n j => by simp [List.getD_eq_getElem?_getD, List.getElem?_drop],
        drop_mul_R_flatMap]
    have hdropPref : (h.outputs.map CanonicalSpongeState.rateSegment ++
        (f₁.toList ++ f₂.toList)).drop b =
        ((h.outputs.drop b).map CanonicalSpongeState.rateSegment ++ f₁.toList) ++ f₂.toList := by
      rw [List.drop_append_of_le_length (by simp; omega), List.map_drop, List.append_assoc]
    have hlen1 : shift + i <
        (((h.outputs.drop b).map CanonicalSpongeState.rateSegment ++ f₁.toList).flatMap
          Vector.toList).length := by
      rw [length_flatMap_rate, List.length_append, List.length_map,
        show f₁.toList.length = k₁ from f₁.2]
      have hsum : (h.outputs.drop b).length + k₁ =
          Lookahead.numBlocks (U := U) (shift + len) := by omega
      rw [hsum]
      exact Nat.lt_of_lt_of_le (by omega)
        (Lookahead.length_le_numBlocks_mul_R (U := U) (shift + len))
    conv_rhs =>
      rw [hdropPref, List.flatMap_append, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlen1]
    exact List.getD_eq_getElem?_getD
  have hval' : ((Vector.ofFn fun i : Fin (shift + len) =>
      (((h.outputs.drop b).map CanonicalSpongeState.rateSegment ++ f₁.val).flatMap
        Vector.toList).getD i.val 0).drop (e.off - b * SpongeSize.R U)).cast (by omega) =
    (((Vector.ofFn fun i : Fin ((packCodec protocol codec).challengeSize h.key.2.2) =>
        ((h.outputs.map CanonicalSpongeState.rateSegment ++
          (f₁.toList ++ f₂.toList)).flatMap Vector.toList).getD i.val 0).extract
          e.off (e.off + len)).cast (by dsimp only [len]; omega) : Vector U len) := by
    simpa only [List.Vector.toList] using hval
  rw [hval']

/-- Slot-list invariant for `d2sTraceRun_go_evalDistEq_fillSlots`. -/
structure SlotsInv
    (occurrences table : SpongeTable StmtIn U)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec)
    (slots : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec)) : Prop where
  nodup : (slots.map fun s => s.history.key).Nodup
  valid : ∀ s ∈ slots, s.history.Valid (packCodec protocol codec) table
  fixed_mem : ∀ s ∈ slots, ∀ w, s.fixed = some w →
    w ∈ support (Prod.fst <$> s.history.fill (packCodec protocol codec))
  memo_agrees : ∀ s ∈ slots, ∀ e ∈ packNodeEntries protocol codec s.history.key.2.2,
    ∀ word, memo.dlookup (s.history.key.1, s.history.key.2.1, e.node) = some word →
      (∀ w, s.fixed = some w →
        ∃ hle : e.off + codec.challengeSize e.node ≤
            (packCodec protocol codec).challengeSize s.history.key.2.2,
          word = (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
            simp [min_eq_left hle])) ∧
      (s.fixed = none →
        e.off + codec.challengeSize e.node ≤ s.history.outputs.length * SpongeSize.R U ∧
        ∀ w ∈ support (Prod.fst <$> s.history.fill (packCodec protocol codec)),
          ∃ hle : e.off + codec.challengeSize e.node ≤
              (packCodec protocol codec).challengeSize s.history.key.2.2,
            word = (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
              simp [min_eq_left hle]))
  cross_memo : ∀ s ∈ slots, s.fixed.isSome →
    ∀ e ∈ packNodeEntries protocol codec s.history.key.2.2,
      s.history.outputs.length * SpongeSize.R U < e.off + codec.challengeSize e.node →
      e.off < s.history.outputs.length * SpongeSize.R U →
      (memo.dlookup (s.history.key.1, s.history.key.2.1, e.node)).isSome
  cover : ∀ entry ∈ remaining, match entry.2 with
    | ⟨.inr (.inr (.inl input)), _⟩ =>
      ∀ rec, backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input =
        .some rec → ∃ s ∈ slots, s.history.key = rec.wordKey
    | _ => True

/-- Combine `memoWordCache` and `slicePackCache` along `slots`. -/
def combinedCache
    (memo : Memo StmtIn U δ codec)
    (slots : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec))
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    (challengeWordSpec StmtIn U δ codec).QueryCache :=
  (memoWordCache codec memo).union (slicePackCache codec (slots.map fun s => s.history.key) pc)

/-- Look up an entry covered by `SlotsInv` in `combinedCache`. -/
theorem combinedCache_lookup_of_slot
    {occurrences table : SpongeTable StmtIn U}
    {remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {memo : Memo StmtIn U δ codec}
    {slots : List (PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec)}
    (hinv : SlotsInv codec occurrences table remaining memo slots)
    {s : PackedSlot (StmtIn := StmtIn) (U := U) (δ := δ) codec} (hs : s ∈ slots)
    {e : RunEntry codec} (he : e ∈ packNodeEntries protocol codec s.history.key.2.2)
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    (hpc : pc ∈ support (fillSlots codec slots)) :
    ∃ w : Vector U ((packCodec protocol codec).challengeSize s.history.key.2.2),
      pc s.history.key = some ((packCodec protocol codec).decode s.history.key.2.2 w, w) ∧
      ∃ hle : e.off + codec.challengeSize e.node ≤
          (packCodec protocol codec).challengeSize s.history.key.2.2,
        combinedCache codec memo slots pc (s.history.key.1, s.history.key.2.1, e.node) =
          let sl := (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
            simp [min_eq_left hle])
          some (codec.decode e.node sl, sl) := by
  have hpick : ∃ w, w ∈ support (match s.fixed with
      | some w₀ => pure w₀
      | none => Prod.fst <$> s.history.fill (packCodec protocol codec)) ∧
      pc s.history.key = some ((packCodec protocol codec).decode s.history.key.2.2 w, w) := by
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hs
    have hnd := List.nodup_append.mp (by
      simpa only [List.map_append, List.map_cons] using hinv.nodup)
    have hn : s.history.key ∉ pre.map (fun x => x.history.key) :=
      fun hm => hnd.2.2 _ hm _ List.mem_cons_self rfl
    rw [support_eq_of_evalDistEq (fillSlots_select codec pre post s hn)] at hpc
    simp only [fillSlots, mem_support_bind_iff, mem_support_pure_iff] at hpc
    obtain ⟨w, hw, cache, _, rfl⟩ := hpc
    cases hf : s.fixed with
    | some w₀ =>
      simp only [slotWord, hf, support_pure, Set.mem_singleton_iff] at hw
      exact ⟨w, by simp [hw], QueryCache.cacheQuery_self _ _ _⟩
    | none =>
      simp only [slotWord, hf] at hw
      exact ⟨w, by simpa [hf] using hw, QueryCache.cacheQuery_self _ _ _⟩
  obtain ⟨w, hw, hpcW⟩ := hpick
  have hle := contiguous_end_le_total (packNodeEntries_contiguous protocol codec s.history.key.2.2)
    e he
  refine ⟨w, hpcW, hle, ?_⟩
  unfold combinedCache
  rw [QueryCache.union_apply]
  cases hm : memo.dlookup (s.history.key.1, s.history.key.2.1, e.node) with
  | some word =>
    have hagree := hinv.memo_agrees s hs e he word hm
    have hword : word = (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
        simp [min_eq_left hle]) := by
      cases hf : s.fixed with
      | some w₀ =>
        rw [hf, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact (hagree.1 w hf).2
      | none =>
        rw [hf] at hw; exact ((hagree.2 hf).2 w hw).2
    let ans : (challengeWordSpec StmtIn U δ codec).Range
        (s.history.key.1, s.history.key.2.1, e.node) := (codec.decode e.node word, word)
    have hsome : (memoWordCache codec memo).toFn (s.history.key.1, s.history.key.2.1, e.node) =
        some ans := by
      change (memo.dlookup _).map _ = _; rw [hm]; rfl
    rw [hsome, Option.some_or]
    change some (codec.decode e.node word, word) = _
    rw [hword]
  | none =>
    have hnone : (memoWordCache codec memo).toFn (s.history.key.1, s.history.key.2.1, e.node) =
        none := by
      change (memo.dlookup _).map _ = _; rw [hm]; rfl
    rw [hnone, Option.none_or]
    exact (slicePackCache_apply_of_mem codec (slots.map fun x => x.history.key) pc
      s.history.key (List.mem_map_of_mem hs) w hpcW e he).2

end TraceReplay

end Interactive.DuplexSponge.RunTraceReplay
