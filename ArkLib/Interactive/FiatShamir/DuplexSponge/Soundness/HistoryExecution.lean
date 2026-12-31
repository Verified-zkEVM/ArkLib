/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.RateCacheCoupling

/-!
# Recording verifier-message histories

Each word history starts at the first permutation input of a verifier message and advances
as forward queries reveal its rate blocks. A repeated query preserves the same history.

## Main results

* `HistoriesValid.recorded_step` proves that recording a query preserves valid chains and
  distinct keys and frontiers outside a capacity collision.
* `HistoryKeysCover.recordHistory` preserves coverage of all recorded first-block requests.
* `HistoryKeysCover.pending_of_positive` identifies a fresh positive-block input as a
  pending frontier.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery
open OracleComp OracleSpec Interaction PFunctor FreeM
open DuplexSpongeFS ProverTransform DSTraceStorage
variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)

/-- The frontier of a nonempty recorded history is an output already visible in the table. -/
theorem SqueezeHistory.Valid.frontier_visible {history : SqueezeHistory StmtIn U δ protocol}
    {table : SpongeTable StmtIn U} (h : history.Valid codec table) :
    history.frontier.capacitySegment ∈ table.capacities := by
  have hn : (history.start :: history.outputs).dropLast ≠ [] := by
    have hn := h.nonempty
    cases he : history.outputs with
    | nil => exact False.elim (hn he)
    | cons a rest => simp
  have hlast := h.chain.rel_getLast_dropLast hn
  have he : ∃ input, SpongeTableEntry.forward input history.frontier ∈ table := by
    refine ⟨(history.start :: history.outputs).dropLast.getLast hn, ?_⟩
    simpa [SqueezeHistory.frontier, List.getLastD_eq_getLast?,
      List.getLast?_eq_getLast_of_ne_nil h.nonempty, h.nonempty] using hlast
  obtain ⟨input, hi⟩ := he
  exact List.mem_flatMap.mpr ⟨.forward input history.frontier, hi, List.mem_cons_self⟩

/-- Hash samples preserve the histories of verifier messages. -/
theorem SqueezeHistory.Valid.hash {history : SqueezeHistory StmtIn U δ protocol}
    {table : SpongeTable StmtIn U} (h : history.Valid codec table)
    (stmt : StmtIn) (capacity : Vector U (SpongeSize.C U))
    (hfresh : SpongeTable.QueriesFresh (.hash stmt capacity :: table))
    (hcf : SpongeTable.CollisionFree (.hash stmt capacity :: table)) :
    history.Valid codec (.hash stmt capacity :: table) := by
  apply h.append codec (newer := [.hash stmt capacity]) hfresh hcf
  intro hp
  simpa [SpongeTable.forwardLookup, SpongeTableEntry.edge?] using h.fresh hp

/-- Outside a capacity collision, an inverse sample cannot overwrite a pending frontier. -/
theorem SqueezeHistory.Valid.inverse {history : SqueezeHistory StmtIn U δ protocol}
    {table : SpongeTable StmtIn U} (h : history.Valid codec table)
    (input output : CanonicalSpongeState U)
    (hfresh : SpongeTable.QueriesFresh (.inverse input output :: table))
    (hcf : SpongeTable.CollisionFree (.inverse input output :: table)) :
    history.Valid codec (.inverse input output :: table) := by
  apply h.append codec (newer := [.inverse input output]) hfresh hcf
  intro hp
  have hne : input ≠ history.frontier := by
    intro he
    exact hcf.1 (he ▸ h.frontier_visible codec)
  simpa [SpongeTable.forwardLookup, SpongeTableEntry.edge?, hne] using h.fresh hp

/-- A forward sample at another input preserves a pending history. -/
theorem SqueezeHistory.Valid.forward_other {history : SqueezeHistory StmtIn U δ protocol}
    {table : SpongeTable StmtIn U} (h : history.Valid codec table)
    (input output : CanonicalSpongeState U)
    (hne : 0 < history.remaining → input ≠ history.frontier)
    (hfresh : SpongeTable.QueriesFresh (.forward input output :: table))
    (hcf : SpongeTable.CollisionFree (.forward input output :: table)) :
    history.Valid codec (.forward input output :: table) := by
  apply h.append codec (newer := [.forward input output]) hfresh hcf
  intro hp
  simpa [SpongeTable.forwardLookup, SpongeTableEntry.edge?, hne hp] using h.fresh hp

/-- The first permutation input of a recorded word has already been answered. -/
theorem SqueezeHistory.Valid.start_answered {history : SqueezeHistory StmtIn U δ protocol}
    {table : SpongeTable StmtIn U} (h : history.Valid codec table)
    (hfresh : table.QueriesFresh) (hcf : table.CollisionFree) :
    ∃ output, table.forwardLookup history.start = some output := by
  cases he : history.outputs with
  | nil => exact False.elim (h.nonempty he)
  | cons output rest =>
    have hc := h.chain
    rw [he, List.isChain_cons_cons] at hc
    exact ⟨output, SpongeTable.forwardLookup_of_mem hfresh hcf hc.1⟩

/-- Invariant of the recorded word histories: valid chains and distinct word/frontier keys. -/
structure HistoriesValid (histories : List (SqueezeHistory StmtIn U δ protocol))
    (table : SpongeTable StmtIn U) : Prop where
  valid : ∀ history ∈ histories, history.Valid codec table
  keys : (histories.map SqueezeHistory.key).Nodup
  frontiers : (histories.map SqueezeHistory.frontier).Nodup

/-- An empty history list satisfies the invariant. -/
theorem HistoriesValid.nil (table : SpongeTable StmtIn U) :
    HistoriesValid (δ := δ) codec [] table := by
  constructor <;> simp

/-- A fresh first squeeze input cannot reuse an already recorded word key. -/
theorem HistoriesValid.fresh_key {histories : List (SqueezeHistory StmtIn U δ protocol)}
    {table : SpongeTable StmtIn U} (h : HistoriesValid codec histories table)
    (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (input : CanonicalSpongeState U)
    (hfirst : honestSqueezeInput codec table ⟨key.1, key.2.1, key.2.2, 0⟩ = some input)
    (hinput : table.forwardLookup input = none) :
    key ∉ histories.map SqueezeHistory.key := by
  rintro hm
  obtain ⟨history, hh, he⟩ := List.mem_map.mp hm
  have hv := h.valid history hh
  have hs := hv.first
  rw [he, hfirst] at hs
  have hs' : input = history.start := Option.some.inj hs
  obtain ⟨output, ho⟩ := hv.start_answered codec hfresh hcf
  rw [← hs', hinput] at ho
  contradiction

private theorem middle_sublist {α : Type} (pre post : List α) (x : α) :
    (pre ++ post).Sublist (pre ++ x :: post) :=
  ((List.Sublist.refl post).cons x).append_left pre

/-- Removing a history leaves the others valid. -/
theorem HistoriesValid.remove (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol) {table : SpongeTable StmtIn U}
    (h : HistoriesValid codec (pre ++ history :: post) table) :
    HistoriesValid codec (pre ++ post) table := by
  have hs := middle_sublist pre post history
  exact ⟨fun other ho => h.valid other (hs.subset ho),
    (hs.map SqueezeHistory.key).nodup h.keys,
    (hs.map SqueezeHistory.frontier).nodup h.frontiers⟩

/-- A new word history has a fresh output frontier and a new source key. -/
theorem HistoriesValid.initial {histories : List (SqueezeHistory StmtIn U δ protocol)}
    {table : SpongeTable StmtIn U} (h : HistoriesValid codec histories table)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (input output : CanonicalSpongeState U) (count : Nat)
    (hfirst : honestSqueezeInput codec table ⟨key.1, key.2.1, key.2.2, 0⟩ = some input)
    (hinput : table.forwardLookup input = none)
    (hcount : Lookahead.numBlocks (U := U) (codec.challengeSize key.2.2) = count + 1)
    (hnopending : ∀ history ∈ histories, 0 < history.remaining → input ≠ history.frontier)
    (hfresh : SpongeTable.QueriesFresh (.forward input output :: table))
    (hcf : SpongeTable.CollisionFree (.forward input output :: table)) :
    HistoriesValid codec
      (histories ++ [⟨key, input, [output], count⟩]) (.forward input output :: table) := by
  have hkey := h.fresh_key codec
    (SpongeTable.QueriesFresh.of_append (newer := [.forward input output]) hfresh)
    hcf.2.2 key input hfirst hinput
  have hfrontier : output ∉ histories.map SqueezeHistory.frontier := by
    rintro hm
    obtain ⟨other, ho, he⟩ := List.mem_map.mp hm
    exact hcf.1 (he ▸ (h.valid other ho).frontier_visible codec)
  constructor
  · intro history hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (h.valid history hm).forward_other codec input output (hnopending history hm)
        hfresh hcf
    · have he : history = ⟨key, input, [output], count⟩ := List.mem_singleton.mp hm
      subst history
      exact SqueezeHistory.Valid.initial codec key input output count hfirst hcount hfresh hcf
  · simpa using h.keys.concat hkey
  · simpa [SqueezeHistory.frontier] using h.frontiers.concat hfrontier

private theorem not_mem_middle {α : Type} {pre post : List α} {x : α}
    (h : (pre ++ x :: post).Nodup) : x ∉ pre ++ post := by
  have hs := List.nodup_append.mp h
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hs.2.2 x hm x List.mem_cons_self rfl
  · exact (List.nodup_cons.mp hs.2.1).1 hm

/-- Advancing one pending history preserves all source keys and refreshes only its frontier. -/
theorem HistoriesValid.advance (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol) {table : SpongeTable StmtIn U}
    (h : HistoriesValid codec (pre ++ history :: post) table)
    (output : CanonicalSpongeState U) (hpositive : 0 < history.remaining)
    (hfresh : SpongeTable.QueriesFresh (.forward history.frontier output :: table))
    (hcf : SpongeTable.CollisionFree (.forward history.frontier output :: table)) :
    HistoriesValid codec (history.advance output :: (pre ++ post))
      (.forward history.frontier output :: table) := by
  have hm : history ∈ pre ++ history :: post := by simp
  have hold := h.remove codec pre post history
  have hkey : history.key ∉ (pre ++ post).map SqueezeHistory.key := by
    rw [List.map_append]
    exact not_mem_middle (by simpa only [List.map_append, List.map_cons] using h.keys)
  have hfrontier : history.frontier ∉ (pre ++ post).map SqueezeHistory.frontier := by
    rw [List.map_append]
    exact not_mem_middle (by simpa only [List.map_append, List.map_cons] using h.frontiers)
  have houtput : output ∉ (pre ++ post).map SqueezeHistory.frontier := by
    rintro ho
    obtain ⟨other, hh, he⟩ := List.mem_map.mp ho
    exact hcf.1 (he ▸ (hold.valid other hh).frontier_visible codec)
  constructor
  · intro other ho
    rcases List.mem_cons.mp ho with he | ho
    · subst other
      exact (h.valid history hm).advance codec output hpositive hfresh hcf
    · exact (hold.valid other ho).forward_other codec history.frontier output
        (fun _ he => hfrontier (List.mem_map.mpr ⟨other, ho, he.symm⟩)) hfresh hcf
  · simpa [SqueezeHistory.advance] using List.nodup_cons.mpr ⟨hkey, hold.keys⟩
  · simpa only [List.map_cons, SqueezeHistory.frontier_advance] using
      List.nodup_cons.mpr ⟨houtput, hold.frontiers⟩

private theorem extractp_some {α : Type} (p : α → Prop) [DecidablePred p]
    (xs : List α) {x : α} {rest : List α}
    (h : xs.extractp p = (some x, rest)) :
    p x ∧ ∃ pre post, xs = pre ++ x :: post ∧ rest = pre ++ post ∧
      ∀ y ∈ pre, ¬p y := by
  induction xs generalizing rest with
  | nil => simp [List.extractp] at h
  | cons a xs ih =>
    by_cases ha : p a
    · simp only [List.extractp, ha, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨ha, [], xs, rfl, rfl, by simp⟩
    · simp only [List.extractp, ha, ↓reduceIte] at h
      cases he : xs.extractp p with
      | mk found tail =>
        rw [he] at h
        have hpair := Prod.mk.inj h
        dsimp only at hpair
        rw [hpair.1] at he
        obtain ⟨hx, pre, post, hp, hr, hpre⟩ := ih he
        refine ⟨hx, a :: pre, post, by simp [hp], by simp [← hr, ← hpair.2], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ha
        · exact hpre y hy

private theorem extractp_none {α : Type} (p : α → Prop) [DecidablePred p]
    (xs rest : List α) (h : xs.extractp p = (none, rest)) :
    rest = xs ∧ ∀ x ∈ xs, ¬p x := by
  induction xs generalizing rest with
  | nil => simpa [List.extractp] using h.symm
  | cons a xs ih =>
    by_cases ha : p a
    · simp [List.extractp, ha] at h
    · simp only [List.extractp, ha, ↓reduceIte] at h
      cases he : xs.extractp p with
      | mk found tail =>
        rw [he] at h
        have hpair := Prod.mk.inj h
        dsimp only at hpair
        rw [hpair.1] at he
        obtain ⟨hr, hall⟩ := ih tail he
        refine ⟨by simp [← hpair.2, hr], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hall x hx

omit [SpongeUnit U] [DecidableEq StmtIn] in
/-- A pending history lookup removes the first waiting history at the given input. -/
theorem extractp_pending_some
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (input : CanonicalSpongeState U) {history : SqueezeHistory StmtIn U δ protocol}
    {rest : List (SqueezeHistory StmtIn U δ protocol)}
    (h : histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) =
      (some history, rest)) :
    (0 < history.remaining ∧ history.frontier = input) ∧
      ∃ pre post, histories = pre ++ history :: post ∧ rest = pre ++ post ∧
        ∀ other ∈ pre, ¬(0 < other.remaining ∧ other.frontier = input) :=
  extractp_some _ histories h

/-- Update proof histories with one public occurrence. Repeated edges do not reveal more of a
word; a fresh pending input advances its history; a fresh first block starts a history. -/
def recordHistory
    (occurrences table : SpongeTable StmtIn U)
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (entry : SpongeTableEntry StmtIn U) : List (SqueezeHistory StmtIn U δ protocol) :=
  match entry with
  | .forward input output =>
    match table.forwardLookup input with
    | some _ => histories
    | none =>
      match histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) with
      | (some history, rest) => history.advance output :: rest
      | (none, _) =>
        match backtrackSqueezeKey codec occurrences input with
        | .some key =>
          if key.block = 0 then
            histories ++ [⟨(key.stmt, key.salt, key.node), input, [output],
              Lookahead.numBlocks (U := U) (codec.challengeSize key.node) - 1⟩]
          else histories
        | _ => histories
  | _ => histories

/-- Every recorded occurrence preserves valid, disjoint word histories outside a capacity
collision. This is a proof invariant, not an extra hypothesis on the adversary. -/
theorem HistoriesValid.recorded_step
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    {histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    {occurrences table next : SpongeTable StmtIn U} {entry : SpongeTableEntry StmtIn U}
    (h : HistoriesValid (StaticCodec.toCodec schedule sc) histories table)
    (hrecord : SpongeTable.Records occurrences table)
    (hstep : SpongeTable.Recorded table entry next) (hcf : next.CollisionFree) :
    HistoriesValid (StaticCodec.toCodec schedule sc)
      (recordHistory (StaticCodec.toCodec schedule sc) occurrences table histories entry) next := by
  let codec := StaticCodec.toCodec schedule sc
  have hfresh := (hrecord.cons hstep).queriesFresh
  cases hstep with
  | hash_cached hc => exact h
  | hash_fresh hc =>
    exact ⟨fun history hh => (h.valid history hh).hash codec _ _ hfresh hcf, h.keys, h.frontiers⟩
  | inverse_cached hc => exact h
  | inverse_fresh hc =>
    exact ⟨fun history hh => (h.valid history hh).inverse codec _ _ hfresh hcf,
      h.keys, h.frontiers⟩
  | forward_cached hc => simpa [recordHistory, hc] using h
  | @forward_fresh input output hc =>
    simp only [recordHistory, hc]
    cases he : histories.extractp (fun history => 0 < history.remaining ∧
        history.frontier = input) with
    | mk found rest =>
      cases found with
      | some history =>
        obtain ⟨⟨hp, hi⟩, pre, post, hs, hr, _⟩ := extractp_some _ histories he
        subst histories
        subst rest
        rw [← hi] at hfresh hcf ⊢
        exact h.advance codec pre post history output hp hfresh hcf
      | none =>
        obtain ⟨_, hn⟩ := extractp_none _ histories rest he
        have hnot : ∀ history ∈ histories, 0 < history.remaining → input ≠ history.frontier := by
          intro history hh hp hi
          exact hn history hh ⟨hp, hi.symm⟩
        have hsame : HistoriesValid codec histories (.forward input output :: table) :=
          ⟨fun history hh => (h.valid history hh).forward_other codec _ _
            (hnot history hh) hfresh hcf, h.keys, h.frontiers⟩
        cases hk : backtrackSqueezeKey (δ := δ) codec occurrences input with
        | err => exact hsame
        | noResult => exact hsame
        | some key =>
          by_cases hb : key.block = 0
          · simp only [hb, ↓reduceIte]
            have hfirst := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey schedule sc
              haligned hrecord hcf.2.2 input key hk
            have hbound := ((StaticCodec.honestSqueezeInput_eq_some_iff
              schedule sc table key input).mp hfirst).1
            have hpositive : 0 < codec.challengeSize key.node := by simpa [hb] using hbound
            have hblocks := Lookahead.length_le_numBlocks_mul_R (U := U)
              (codec.challengeSize key.node)
            have hcpositive : 0 < Lookahead.numBlocks (U := U) (codec.challengeSize key.node) := by
              by_contra hn
              have hz : Lookahead.numBlocks (U := U) (codec.challengeSize key.node) = 0 := by omega
              rw [hz, Nat.zero_mul] at hblocks
              omega
            have heq : (⟨key.stmt, key.salt, key.node, 0⟩ :
                SqueezeKey StmtIn U δ schedule.toProtocol) = key := by
              cases key
              simp_all
            apply h.initial codec (key.stmt, key.salt, key.node) input output
              (Lookahead.numBlocks (U := U) (codec.challengeSize key.node) - 1)
              (by simpa only [heq] using hfirst) hc (by dsimp only; omega) hnot hfresh hcf
          · simpa only [hb, ↓reduceIte] using hsame

omit [SpongeUnit U] [DecidableEq U] in
private theorem block_lt_numBlocks_iff (length block : Nat) :
    block < Lookahead.numBlocks (U := U) length ↔ block * SpongeSize.R U < length := by
  have hR := SpongeSize.R_pos U
  rw [Lookahead.numBlocks, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hR, Nat.add_mul,
    Nat.one_mul]
  omega

omit [SpongeUnit U] in
private theorem iterateLookup_eq_getLastD_of_chain (table : SpongeTable StmtIn U)
    (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    (start : CanonicalSpongeState U) (outputs : List (CanonicalSpongeState U))
    (hchain : (start :: outputs).IsChain (fun a b => .forward a b ∈ table)) :
    iterateLookup table outputs.length start = some (outputs.getLastD start) := by
  induction outputs generalizing start with
  | nil => rfl
  | cons output outputs ih =>
    obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hchain
    have hout := SpongeTable.forwardLookup_of_mem hfresh hcf hstep
    rw [List.length_cons, iterateLookup_succ', hout, Option.bind_some, ih output htail]
    cases outputs <;> rfl

/-- A pending word's frontier is the honest input of its next squeeze block. -/
theorem SqueezeHistory.Valid.honestSqueezeInput_frontier
    {history : SqueezeHistory StmtIn U δ protocol} {table : SpongeTable StmtIn U}
    (h : history.Valid codec table) (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    (hremain : 0 < history.remaining) :
    honestSqueezeInput codec table
        ⟨history.key.1, history.key.2.1, history.key.2.2, history.outputs.length⟩ =
      some history.frontier := by
  have hblocks : history.outputs.length <
      Lookahead.numBlocks (U := U) (codec.challengeSize history.key.2.2) := by
    have := h.length
    omega
  have hbound := (block_lt_numBlocks_iff (U := U) _ _).mp hblocks
  have hfirst := h.first
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfirst ⊢
  obtain ⟨_, _, capacity, hcapacity, start, hstart, sponge, hsponge, hzero⟩ := hfirst
  have hstartEq : sponge.state = history.start := Option.some.inj hzero
  refine ⟨(), by simp [hbound], capacity, hcapacity, start, hstart, sponge, hsponge, ?_⟩
  rw [hstartEq]
  exact iterateLookup_eq_getLastD_of_chain table hfresh hcf _ _ h.chain

/-- Recording an occurrence only adds new source keys or reorders existing keys. -/
theorem recordHistory_keys_subset
    (occurrences table : SpongeTable StmtIn U)
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (entry : SpongeTableEntry StmtIn U) :
    histories.map SqueezeHistory.key ⊆
      (recordHistory codec occurrences table histories entry).map SqueezeHistory.key := by
  cases entry with
  | hash => exact fun _ h => h
  | inverse => exact fun _ h => h
  | forward input output =>
    cases hlookup : table.forwardLookup input with
    | some _ => simp [recordHistory, hlookup]
    | none =>
      simp only [recordHistory, hlookup]
      cases he : histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) with
      | mk found rest =>
        cases found with
        | none =>
          cases hk : backtrackSqueezeKey (δ := δ) codec occurrences input with
          | err => exact fun _ h => h
          | noResult => exact fun _ h => h
          | some key =>
            by_cases hblock : key.block = 0
            · simp only [hblock, ↓reduceIte, List.map_append]
              exact List.subset_append_left _ _
            · simp [hblock]
        | some history =>
          obtain ⟨_, pre, post, hs, hr, _⟩ := extractp_some _ histories he
          rw [hs, hr]
          simp only [List.map_append, List.map_cons, SqueezeHistory.advance]
          intro key hk
          simp only [List.mem_append, List.mem_cons] at hk ⊢
          tauto

/-- The history update covers every first verifier-message block in a collision-free log. -/
theorem HistoryKeysCover.recordHistory
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    {histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    {occurrences table next : SpongeTable StmtIn U} {entry : SpongeTableEntry StmtIn U}
    (hcover : HistoryKeysCover (StaticCodec.toCodec schedule sc) histories occurrences)
    (hvalid : HistoriesValid (StaticCodec.toCodec schedule sc) histories table)
    (hrecord : SpongeTable.Records occurrences table)
    (hstep : SpongeTable.Recorded table entry next) (hcf : next.CollisionFree) :
    HistoryKeysCover (StaticCodec.toCodec schedule sc)
      (D2SQuery.recordHistory (StaticCodec.toCodec schedule sc) occurrences table histories entry)
      (entry :: occurrences) := by
  let codec := StaticCodec.toCodec schedule sc
  have hkeys := recordHistory_keys_subset codec occurrences table histories entry
  refine hcover.recorded_step schedule sc haligned hrecord hstep hcf hkeys ?_
  intro input output he key hkey hblock
  subst entry
  cases hstep with
  | forward_cached hc =>
    exact hkeys (hcover.cached schedule sc haligned hrecord hcf input output key hc hkey hblock)
  | forward_fresh hc =>
    simp only [D2SQuery.recordHistory, hc]
    have hin := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey schedule sc haligned
      hrecord hcf.2.2 input key hkey
    cases hp : histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) with
    | mk found rest =>
      cases found with
      | none =>
        simp [hkey, hblock]
      | some history =>
        obtain ⟨⟨hremain, hfront⟩, pre, post, hs, _, _⟩ := extractp_some _ histories hp
        have hv := hvalid.valid history (by rw [hs]; simp)
        have hnext := hv.honestSqueezeInput_frontier codec hrecord.queriesFresh hcf.2.2 hremain
        rw [hfront] at hnext
        have heq := StaticCodec.honestSqueezeInput_injective schedule sc haligned hcf.2.2 hin hnext
        have hlen := congrArg SqueezeKey.block heq
        exact False.elim (hv.nonempty (List.length_eq_zero_iff.mp (hlen.symm.trans hblock)))

section Completion

variable [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- If the recorded histories have no pending frontier at `input`, every completion has
no pending cache entry there. -/
theorem fillHistories_pop_none_of_extractp_none
    {histories : List (SqueezeHistory StmtIn U δ protocol)}
    (input : CanonicalSpongeState U) {rest : List (SqueezeHistory StmtIn U δ protocol)}
    (hfind : histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) = (none, rest))
    {filled : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (hfilled : filled ∈ support (fillHistories codec histories)) :
    popRateOnlyTailByInput filled.2 input = none := by
  have hnone := (extractp_none _ histories rest hfind).2
  refine (popRateOnlyTailByInput_eq_none_iff _ _).mpr ?_
  intro entry he hinput
  obtain ⟨history, hh, hfrontier, hremaining⟩ := fillHistories_pending codec hfilled he
  apply hnone history hh
  refine ⟨?_, hfrontier.symm.trans hinput⟩
  rw [← hremaining]
  simp [RateOnlyTail.blocks]

end Completion


omit [DecidableEq StmtIn] [SpongeUnit U] in
private theorem iterateLookup_add (table : SpongeTable StmtIn U)
    (a b : Nat) (start : CanonicalSpongeState U) :
    iterateLookup table (a + b) start =
      (iterateLookup table a start).bind (iterateLookup table b) := by
  induction b with
  | zero => simp [iterateLookup]
  | succ b ih =>
    rw [Nat.add_succ]
    change (iterateLookup table (a + b) start).bind table.forwardLookup = _
    rw [ih, Option.bind_assoc]
    rfl

omit [SpongeUnit U] in
private theorem iterateLookup_getElem_of_chain (table : SpongeTable StmtIn U)
    (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    (start : CanonicalSpongeState U) (outputs : List (CanonicalSpongeState U))
    (chain : (start :: outputs).IsChain (fun a b => .forward a b ∈ table))
    (b : Nat) (hb : b < outputs.length) :
    iterateLookup table (b + 1) start = some outputs[b] := by
  induction outputs generalizing start b with
  | nil => simp at hb
  | cons out outputs ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp chain
    rw [iterateLookup_succ', SpongeTable.forwardLookup_of_mem hfresh hcf he, Option.bind_some]
    cases b with
    | zero => rfl
    | succ b =>
      exact ih out ht b (by simpa using hb)

/-- An answered block of a recorded word is its recorded output at that index. -/
theorem SqueezeHistory.Valid.lookup_eq_output
    {history : SqueezeHistory StmtIn U δ protocol} {table : SpongeTable StmtIn U}
    (h : history.Valid codec table) (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    (block : Nat) (output : CanonicalSpongeState U)
    (hblock : block < Lookahead.numBlocks (U := U) (codec.challengeSize history.key.2.2))
    (hlookup : iterateLookup table (block + 1) history.start = some output) :
    ∃ hb : block < history.outputs.length, history.outputs[block] = output := by
  have hb : block < history.outputs.length := by
    by_contra hn
    have hp : 0 < history.remaining := by have := h.length; omega
    have he : block + 1 = history.outputs.length + (block - history.outputs.length + 1) := by
      omega
    have hreach : iterateLookup table history.outputs.length history.start =
        some history.frontier :=
      iterateLookup_eq_getLastD_of_chain table hfresh hcf _ _ h.chain
    rw [he, iterateLookup_add, hreach, Option.bind_some, iterateLookup_succ', h.fresh hp] at hlookup
    cases hlookup
  exact ⟨hb, Option.some.inj
    ((iterateLookup_getElem_of_chain table hfresh hcf history.start history.outputs h.chain
      block hb).symm.trans hlookup)⟩


/-- An unanswered block of a recorded word is exactly its pending frontier. -/
theorem SqueezeHistory.Valid.unanswered_eq_frontier
    {history : SqueezeHistory StmtIn U δ protocol} {table : SpongeTable StmtIn U}
    (h : history.Valid codec table) (hfresh : table.QueriesFresh) (hcf : table.CollisionFree)
    (block : Nat) (input : CanonicalSpongeState U)
    (hinput : honestSqueezeInput codec table
      ⟨history.key.1, history.key.2.1, history.key.2.2, block⟩ = some input)
    (hunanswered : table.forwardLookup input = none) :
    0 < history.remaining ∧ history.frontier = input ∧ history.outputs.length = block := by
  have hfirst := h.first
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hinput hfirst
  obtain ⟨_, hguard, cap, hcap, start, hstart, sponge, hsponge, hrun⟩ := hinput
  obtain ⟨_, _, cap', hcap', start', hstart', sponge', hsponge', hzero⟩ := hfirst
  rw [hcap, Option.some.injEq] at hcap'
  subst cap'
  rw [hstart, Option.some.injEq] at hstart'
  subst start'
  rw [hsponge, Option.some.injEq] at hsponge'
  subst sponge'
  have hstartEq : sponge.state = history.start := Option.some.inj hzero
  rw [hstartEq] at hrun
  have hbound : block * SpongeSize.R U < codec.challengeSize history.key.2.2 := by
    by_contra hn
    simp [hn] at hguard
  have hblock := (block_lt_numBlocks_iff (U := U) _ _).mpr hbound
  have hchain := iterateLookup_eq_getLastD_of_chain table hfresh hcf _ _ h.chain
  change iterateLookup table history.outputs.length history.start = some history.frontier at hchain
  have hlen : history.outputs.length = block := by
    rcases lt_trichotomy history.outputs.length block with hlt | heq | hgt
    · have hremain : 0 < history.remaining := by
        have := h.length
        omega
      have heq : block = history.outputs.length + (block - history.outputs.length - 1 + 1) := by
        omega
      rw [heq, iterateLookup_add, hchain, Option.bind_some, iterateLookup_succ',
        h.fresh hremain] at hrun
      cases hrun
    · exact heq
    · have heq : history.outputs.length = block + (history.outputs.length - block - 1 + 1) := by
        omega
      conv at hchain => lhs; rw [heq]
      rw [iterateLookup_add, hrun, Option.bind_some, iterateLookup_succ', hunanswered] at hchain
      cases hchain
  rw [hlen, hrun] at hchain
  refine ⟨?_, (Option.some.inj hchain).symm, hlen⟩
  have := h.length
  omega

/-- A fresh query at a later squeeze block must advance an existing pending history. -/
theorem HistoryKeysCover.pending_of_positive
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    {histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    {occurrences table : SpongeTable StmtIn U}
    (hcover : HistoryKeysCover (StaticCodec.toCodec schedule sc) histories occurrences)
    (hvalid : HistoriesValid (StaticCodec.toCodec schedule sc) histories table)
    (hrecord : SpongeTable.Records occurrences table) (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ schedule.toProtocol)
    (hkey : backtrackSqueezeKey (StaticCodec.toCodec schedule sc) occurrences input = .some key)
    (hblock : 0 < key.block) (hinput : table.forwardLookup input = none) :
    ∃ history ∈ histories, 0 < history.remaining ∧ history.frontier = input := by
  let codec := StaticCodec.toCodec schedule sc
  have hh := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey schedule sc haligned
    hrecord hcf input key hkey
  have hx := hh
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
  obtain ⟨_, hguard, cap, hcap, start, hstart, sponge, hsponge, hrun⟩ := hx
  have hn : 0 < codec.challengeSize key.node :=
    lt_of_le_of_lt (Nat.zero_le _)
      ((StaticCodec.honestSqueezeInput_eq_some_iff schedule sc table key input).mp hh).1
  let firstKey := { key with block := 0 }
  have hfirst : honestSqueezeInput codec table firstKey = some sponge.state := by
    simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨(), by simp [firstKey, hn], cap, hcap, start, hstart, sponge, hsponge, rfl⟩
  have hb : key.block = key.block - 1 + 1 := by omega
  have hrun' := hrun
  conv at hrun' => lhs; rw [hb, iterateLookup_succ']
  cases hout : table.forwardLookup sponge.state with
  | none =>
    rw [hout] at hrun'
    cases hrun'
  | some out =>
    have hedge : SpongeTableEntry.forward sponge.state out ∈ occurrences :=
      hrecord.sampled_sublist.subset
        (StaticCodec.honestSqueezeInput_forward_mem schedule sc hcf hfirst hout)
    have hfirstRaw := StaticCodec.backtrackSqueezeKey_eq_of_records schedule sc haligned hcf
      hrecord firstKey sponge.state hfirst
    obtain ⟨history, hm, heq⟩ := List.mem_map.mp
      (hcover sponge.state out hedge firstKey hfirstRaw rfl)
    have hsame : honestSqueezeInput codec table
        ⟨history.key.1, history.key.2.1, history.key.2.2, key.block⟩ = some input := by
      rw [heq]
      exact hh
    obtain ⟨hp, hf, _⟩ := (hvalid.valid history hm).unanswered_eq_frontier codec
      hrecord.queriesFresh hcf key.block input hsame hinput
    exact ⟨history, hm, hp, hf⟩

/-- A no-pending lookup excludes a fresh positive-block query found by BackTrack. -/
theorem HistoryKeysCover.no_positive_of_extractp_none
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    {histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    {occurrences table : SpongeTable StmtIn U}
    (hcover : HistoryKeysCover (StaticCodec.toCodec schedule sc) histories occurrences)
    (hvalid : HistoriesValid (StaticCodec.toCodec schedule sc) histories table)
    (hrecord : SpongeTable.Records occurrences table) (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ schedule.toProtocol)
    (hkey : backtrackSqueezeKey (StaticCodec.toCodec schedule sc) occurrences input = .some key)
    (hinput : table.forwardLookup input = none)
    {rest : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    (hfind : histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) = (none, rest)) :
    key.block = 0 := by
  by_contra hzero
  obtain ⟨history, hm, hp, hf⟩ :=
    hcover.pending_of_positive schedule sc haligned hvalid hrecord hcf input key hkey
      (Nat.zero_lt_of_ne_zero hzero) hinput
  exact (extractp_none _ histories rest hfind).2 history hm ⟨hp, hf⟩

end Interactive.DuplexSponge.D2SQuery
