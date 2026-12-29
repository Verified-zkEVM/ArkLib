/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import ArkLib.Security.DuplexSponge.Sponge
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Absorption traces in a capacity forest

A recorded permutation edge gives a directed capacity edge labelled by the rate of its
input. In a capacity forest, its root and terminal state determine at most one absorbed
prefix of a given length, even when the remaining input depends on that prefix.

## Main definitions

* `CapacityForest`: acyclicity, asymmetric orientation and unique rate labels.
* `AbsorbTrace`: rate blocks and the final partially written block along recorded edges.
* `PrefixCandidate`: an encoded prefix whose absorption can reach an old permutation input.

## Main results

* `absorbTrace_of_mem_support_withQueryLog`: connects actual absorption to a fixed trace.
* `card_prefixCandidates_le` and `prEvent_prefixCandidate_le`: bound the number of encodings and
  their probability under an upper bound on each message atom.
-/

@[expose] public section

namespace Interactive.DuplexSponge.AbsorbTraceProof

open SimpleGraph

section DirectedWalks

variable {C : Type*} {G : SimpleGraph C}

/-- A graph walk follows a directed relation at every step. -/
def Directed (step : C → C → Prop) : {a b : C} → G.Walk a b → Prop
  | _, _, .nil => True
  | a, _, .cons (v := b) _ tail => step a b ∧ Directed step tail

/-- In an acyclic undirected graph, a walk following an asymmetric orientation is a path.
The asymmetry hypothesis excludes immediate backtracking; acyclicity excludes all other repeats. -/
theorem directed_isPath (hForest : G.IsAcyclic) (step : C → C → Prop)
    (hAsymm : ∀ {a b}, step a b → step b a → False)
    {a b : C} (walk : G.Walk a b) (hDirected : Directed step walk) : walk.IsPath := by
  induction walk with
  | nil => exact Walk.IsPath.nil
  | @cons a b c edge tail ih =>
    have hTail := ih hDirected.2
    apply hTail.cons
    intro hMem
    have hNext := hForest.eq_snd_of_adj_start hTail edge.symm hMem
    cases tail with
    | nil =>
      have hab : a = b := by simpa using hNext
      exact edge.ne hab
    | cons nextEdge rest =>
      simp only [Walk.snd_cons] at hNext
      have hBack := hDirected.2.1
      rw [← hNext] at hBack
      exact hAsymm hDirected.1 hBack

/-- Directed walks between fixed endpoints are unique in an acyclic graph with asymmetric
orientation. Their lengths need not be fixed in advance. -/
theorem directed_walk_unique (hForest : G.IsAcyclic) (step : C → C → Prop)
    (hAsymm : ∀ {a b}, step a b → step b a → False)
    {a b : C} (p q : G.Walk a b)
    (hLeft : Directed step p) (hRight : Directed step q) : p = q := by
  exact congrArg Subtype.val ((hForest.subsingleton_path a b).elim
    ⟨p, directed_isPath hForest step hAsymm p hLeft⟩
    ⟨q, directed_isPath hForest step hAsymm q hRight⟩)

end DirectedWalks

section TraceWords

variable {S C U : Type*}

/-- A permutation edge in a fixed trace, projected to its capacity endpoints.
Inverse query answers are represented by the same forward pair. -/
def CapacityEdge (trace : List (S × S)) (capacity : S → C) (a b : C) : Prop :=
  ∃ input output, (input, output) ∈ trace ∧ capacity input = a ∧ capacity output = b

/-- The undirected simple graph underlying the trace's capacity edges. -/
def capacityGraph (trace : List (S × S)) (capacity : S → C) : SimpleGraph C where
  Adj a b := a ≠ b ∧ (CapacityEdge trace capacity a b ∨ CapacityEdge trace capacity b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Local graph and labeling conditions supplied by a collision-free capacity trace.
Parallel identical entries are harmless; distinct rate labels on the same capacity edge are not. -/
structure CapacityForest (trace : List (S × S)) (capacity : S → C) (rate : S → List U) :
    Prop where
  acyclic : (capacityGraph trace capacity).IsAcyclic
  asymmetric : ∀ {a b}, CapacityEdge trace capacity a b →
    CapacityEdge trace capacity b a → False
  rate_unique : ∀ e ∈ trace, ∀ f ∈ trace,
    capacity e.1 = capacity f.1 → capacity e.2 = capacity f.2 → rate e.1 = rate f.1

/-- A capacity has not occurred at either endpoint of the preceding trace. -/
def CapacityFresh (trace : List (S × S)) (capacity : S → C) (value : C) : Prop :=
  ∀ edge ∈ trace, capacity edge.1 ≠ value ∧ capacity edge.2 ≠ value

/-- Adding a trace pair adds its single directed capacity edge. -/
theorem capacityEdge_cons (trace : List (S × S)) (capacity : S → C)
    (input output : S) (a b : C) :
    CapacityEdge ((input, output) :: trace) capacity a b ↔
      (capacity input = a ∧ capacity output = b) ∨ CapacityEdge trace capacity a b := by
  simp only [CapacityEdge, List.mem_cons, Prod.mk.injEq]
  aesop

/-- The capacity graph adds the corresponding undirected edge. -/
theorem capacityGraph_cons (trace : List (S × S)) (capacity : S → C) (input output : S) :
    capacityGraph ((input, output) :: trace) capacity =
      capacityGraph trace capacity ⊔ SimpleGraph.edge (capacity input) (capacity output) := by
  ext a b
  simp only [capacityGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj, capacityEdge_cons]
  aesop

/-- A capacity absent from the trace is isolated in its capacity graph. -/
theorem not_reachable_of_fresh {trace : List (S × S)} {capacity : S → C} {a b : C}
    (hFresh : CapacityFresh trace capacity a) (hNe : a ≠ b) :
    ¬(capacityGraph trace capacity).Reachable a b := by
  rintro ⟨walk⟩
  cases walk with
  | nil => exact hNe rfl
  | cons edge tail =>
    rcases edge.2 with h | h
    · obtain ⟨input, output, hMem, hInput, _⟩ := h
      exact (hFresh (input, output) hMem).1 hInput
    · obtain ⟨input, output, hMem, _, hOutput⟩ := h
      exact (hFresh (input, output) hMem).2 hOutput

/-- The empty trace is a capacity forest for every choice of capacity and rate projections. -/
theorem CapacityForest.nil (capacity : S → C) (rate : S → List U) :
    CapacityForest [] capacity rate := by
  have hGraph : capacityGraph ([] : List (S × S)) capacity = ⊥ := by
    ext a b
    simp [capacityGraph, CapacityEdge]
  refine ⟨?_, ?_, ?_⟩
  · rw [hGraph]
    exact SimpleGraph.isAcyclic_bot
  · intro a b h
    simp [CapacityEdge] at h
  · intro edge h
    simp at h

/-- A newly exposed permutation pair preserves the forest when its endpoints differ and
either endpoint has a fresh capacity. The two cases cover forward and inverse queries. -/
theorem CapacityForest.cons {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    (hForest : CapacityForest trace capacity rate) (input output : S)
    (hNe : capacity input ≠ capacity output)
    (hFresh : CapacityFresh trace capacity (capacity input) ∨
      CapacityFresh trace capacity (capacity output)) :
    CapacityForest ((input, output) :: trace) capacity rate := by
  have hNoOld : ¬CapacityEdge trace capacity (capacity input) (capacity output) ∧
      ¬CapacityEdge trace capacity (capacity output) (capacity input) := by
    constructor
    · rintro ⟨x, y, hMem, hX, hY⟩
      rcases hFresh with hFresh | hFresh
      · exact (hFresh (x, y) hMem).1 hX
      · exact (hFresh (x, y) hMem).2 hY
    · rintro ⟨x, y, hMem, hX, hY⟩
      rcases hFresh with hFresh | hFresh
      · exact (hFresh (x, y) hMem).2 hY
      · exact (hFresh (x, y) hMem).1 hX
  refine ⟨?_, ?_, ?_⟩
  · rw [capacityGraph_cons]
    apply hForest.acyclic.sup_edge_of_not_reachable
    rcases hFresh with hFresh | hFresh
    · exact not_reachable_of_fresh hFresh hNe
    · intro hReach
      exact not_reachable_of_fresh hFresh hNe.symm hReach.symm
  · intro a b hAB hBA
    rw [capacityEdge_cons] at hAB hBA
    have hAsymm := hForest.asymmetric (a := a) (b := b)
    grind
  · intro e he f hf hInput hOutput
    have hRate := hForest.rate_unique
    grind [CapacityEdge]

/-- Removing or reordering trace entries preserves a directed capacity edge that remains. -/
theorem CapacityEdge.mono {trace subtrace : List (S × S)} {capacity : S → C} {a b : C}
    (hSubset : subtrace ⊆ trace) (h : CapacityEdge subtrace capacity a b) :
    CapacityEdge trace capacity a b := by
  obtain ⟨input, output, hMem, hInput, hOutput⟩ := h
  exact ⟨input, output, hSubset hMem, hInput, hOutput⟩

/-- Forest invariants depend only on edge membership; filtering, reordering, and duplicating
already present trace entries preserve them. -/
theorem CapacityForest.of_subset {trace subtrace : List (S × S)}
    {capacity : S → C} {rate : S → List U}
    (hForest : CapacityForest trace capacity rate) (hSubset : subtrace ⊆ trace) :
    CapacityForest subtrace capacity rate := by
  have hGraphs : capacityGraph subtrace capacity ≤ capacityGraph trace capacity := by
    intro a b hAdj
    exact ⟨hAdj.1, hAdj.2.elim (fun h => Or.inl (h.mono hSubset))
      (fun h => Or.inr (h.mono hSubset))⟩
  refine ⟨hForest.acyclic.anti hGraphs, ?_, ?_⟩
  · intro a b hAB hBA
    exact hForest.asymmetric (hAB.mono hSubset) (hBA.mono hSubset)
  · intro e he f hf hInput hOutput
    exact hForest.rate_unique e (hSubset he) f (hSubset hf) hInput hOutput

/-- Repeating an already known permutation answer requires no freshness hypothesis. -/
theorem CapacityForest.cons_of_mem {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    (hForest : CapacityForest trace capacity rate) {edge : S × S} (hMem : edge ∈ trace) :
    CapacityForest (edge :: trace) capacity rate := by
  apply hForest.of_subset
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hMem
  · exact he

/-- Rate blocks read from the inputs of permutation edges following a given capacity walk.
An absorb overwrites the next input rate; it does not require consecutive output/input rates
to agree. Only the capacity segments link consecutive trace edges. -/
def Traced (trace : List (S × S)) (capacity : S → C) (rate : S → List U)
    {G : SimpleGraph C} : {a b : C} → G.Walk a b → List U → Prop
  | _, _, .nil, units => units = []
  | a, _, .cons (v := b) _ tail, units =>
    ∃ input output, (input, output) ∈ trace ∧ capacity input = a ∧ capacity output = b ∧
      ∃ rest, Traced trace capacity rate tail rest ∧ units = rate input ++ rest

/-- A trace-labeled walk follows the forward capacity relation. -/
theorem Traced.directed {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    {G : SimpleGraph C} {a b : C} {walk : G.Walk a b} {units : List U}
    (h : Traced trace capacity rate walk units) :
    Directed (CapacityEdge trace capacity) walk := by
  induction walk generalizing units with
  | nil => trivial
  | cons edge tail ih =>
    obtain ⟨input, output, hMem, hInput, hOutput, rest, hRest, _⟩ := h
    exact ⟨⟨input, output, hMem, hInput, hOutput⟩, ih hRest⟩

/-- Local uniqueness of rate labels determines the entire word along a fixed walk. -/
theorem Traced.word_unique {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    (hLabels : ∀ e ∈ trace, ∀ f ∈ trace,
      capacity e.1 = capacity f.1 → capacity e.2 = capacity f.2 → rate e.1 = rate f.1)
    {G : SimpleGraph C} {a b : C} {walk : G.Walk a b} {units₁ units₂ : List U}
    (h₁ : Traced trace capacity rate walk units₁)
    (h₂ : Traced trace capacity rate walk units₂) : units₁ = units₂ := by
  induction walk generalizing units₁ units₂ with
  | nil => exact h₁.trans h₂.symm
  | cons edge tail ih =>
    obtain ⟨input₁, output₁, hMem₁, hInput₁, hOutput₁, rest₁, hRest₁, hUnits₁⟩ := h₁
    obtain ⟨input₂, output₂, hMem₂, hInput₂, hOutput₂, rest₂, hRest₂, hUnits₂⟩ := h₂
    have hRate := hLabels (input₁, output₁) hMem₁ (input₂, output₂) hMem₂
      (hInput₁.trans hInput₂.symm) (hOutput₁.trans hOutput₂.symm)
    rw [hUnits₁, hUnits₂, hRate, ih hRest₁ hRest₂]

/-- In a capacity forest, fixed endpoints determine all fully absorbed rate blocks. -/
theorem traced_word_unique {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    (hForest : CapacityForest trace capacity rate) {a b : C}
    {p q : (capacityGraph trace capacity).Walk a b} {units₁ units₂ : List U}
    (h₁ : Traced trace capacity rate p units₁)
    (h₂ : Traced trace capacity rate q units₂) : units₁ = units₂ := by
  have hWalk := directed_walk_unique hForest.acyclic (CapacityEdge trace capacity)
    hForest.asymmetric p q h₁.directed h₂.directed
  subst q
  exact h₁.word_unique hForest.rate_unique h₂

/-- The salt followed by a fixed first prover message matches a trace path from the fixed hash
root to a terminal permutation state. Whole rate blocks are the trace inputs; the remaining units
form a prefix of the terminal rate segment, which may be empty, partial, or complete. -/
def MatchesSalt (trace : List (S × S)) (capacity : S → C) (rate : S → List U)
    (root : C) (message : List U) (target : S) {δ : ℕ} (salt : Vector U δ) : Prop :=
  ∃ (walk : (capacityGraph trace capacity).Walk root (capacity target)) (blocks tail : List U),
    Traced trace capacity rate walk blocks ∧ tail.IsPrefix (rate target) ∧
      salt.toList ++ message = blocks ++ tail

/-- A prefix of a fixed length is recovered by taking that length. This explicitly accounts
for the terminal partial rate block rather than adding zero padding to the salt. -/
theorem reconstruct_absorbed_word {δ : ℕ} (salt : Vector U δ) (message blocks tail endRate : List U)
    (hTail : tail.IsPrefix endRate) (hWord : salt.toList ++ message = blocks ++ tail) :
    salt.toList ++ message = (blocks ++ endRate).take (δ + message.length) := by
  have hPrefix : (salt.toList ++ message).IsPrefix (blocks ++ endRate) := by
    rw [hWord]
    exact (List.prefix_append_right_inj blocks).mpr hTail
  simpa only [List.length_append, Vector.length_toList] using
    List.prefix_iff_eq_take.mp hPrefix

/-- A fixed capacity forest, hash root, and terminal state determine every absorbed prefix
of a specified length. The suffixes may differ and may depend on the prefixes. -/
theorem matchesSalt_unique {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    (hForest : CapacityForest trace capacity rate) {root : C}
    {message₁ message₂ : List U} {target : S} {δ : ℕ} {salt₁ salt₂ : Vector U δ}
    (h₁ : MatchesSalt trace capacity rate root message₁ target salt₁)
    (h₂ : MatchesSalt trace capacity rate root message₂ target salt₂) : salt₁ = salt₂ := by
  obtain ⟨walk₁, blocks₁, tail₁, hTrace₁, hTail₁, hWord₁⟩ := h₁
  obtain ⟨walk₂, blocks₂, tail₂, hTrace₂, hTail₂, hWord₂⟩ := h₂
  have hBlocks := traced_word_unique hForest hTrace₁ hTrace₂
  have hReconstruct₁ := congrArg (List.take δ)
    (reconstruct_absorbed_word salt₁ message₁ blocks₁ tail₁ (rate target) hTail₁ hWord₁)
  have hReconstruct₂ := congrArg (List.take δ)
    (reconstruct_absorbed_word salt₂ message₂ blocks₂ tail₂ (rate target) hTail₂ hWord₂)
  simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    at hReconstruct₁ hReconstruct₂
  have hTake (salt : Vector U δ) (message : List U) :
      (salt.toList ++ message).take δ = salt.toList := by
    simpa only [Vector.length_toList] using
      (List.take_left : (salt.toList ++ message).take salt.toList.length = salt.toList)
  rw [hTake] at hReconstruct₁ hReconstruct₂
  rw [hBlocks] at hReconstruct₁
  exact Vector.toList_inj.mp (hReconstruct₁.trans hReconstruct₂.symm)

/-- Block-by-block absorption witnessed entirely by a fixed permutation trace.
At each permutation boundary, consume its complete input rate block and continue from its
output capacity. The final unpermuted units are a prefix of the terminal state's rate.
Unused terminal rate coordinates are intentionally not constrained. -/
inductive AbsorbTrace (trace : List (S × S)) (capacity : S → C) (rate : S → List U) :
    C → List U → S → Prop
  | done {target : S} {tail : List U} (hTail : tail.IsPrefix (rate target)) :
      AbsorbTrace trace capacity rate (capacity target) tail target
  | step {input output target : S} {rest : List U} (hMem : (input, output) ∈ trace)
      (hRest : AbsorbTrace trace capacity rate (capacity output) rest target) :
      AbsorbTrace trace capacity rate (capacity input) (rate input ++ rest) target

/-- Convert the block-by-block trace relation to a capacity walk and the word it carries.
This construction uses only the local no-reverse-edge condition, not path uniqueness. -/
theorem AbsorbTrace.exists_traced {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    (hAsymm : ∀ {a b}, CapacityEdge trace capacity a b →
      CapacityEdge trace capacity b a → False)
    {root : C} {units : List U} {target : S}
    (h : AbsorbTrace trace capacity rate root units target) :
    ∃ (walk : (capacityGraph trace capacity).Walk root (capacity target)) (blocks tail : List U),
      Traced trace capacity rate walk blocks ∧ tail.IsPrefix (rate target) ∧
        units = blocks ++ tail := by
  induction h with
  | done hTail => exact ⟨.nil, [], _, rfl, hTail, by simp⟩
  | @step input output target rest hMem hRest ih =>
    obtain ⟨walk, blocks, tail, hTrace, hTail, hUnits⟩ := ih
    have hEdge : CapacityEdge trace capacity (capacity input) (capacity output) :=
      ⟨input, output, hMem, rfl, rfl⟩
    have hNe : capacity input ≠ capacity output := by
      intro hEq
      have hLoop := hEdge
      rw [hEq] at hLoop
      exact hAsymm hLoop hLoop
    have hAdj : (capacityGraph trace capacity).Adj (capacity input) (capacity output) :=
      ⟨hNe, Or.inl hEdge⟩
    refine ⟨.cons hAdj walk, rate input ++ blocks, tail, ?_, hTail, ?_⟩
    · exact ⟨input, output, hMem, rfl, rfl, blocks, hTrace, rfl⟩
    · simp only [hUnits, List.append_assoc]

/-- A trace of absorbing the salt followed by the fixed message supplies the matching-salt
witness required by the counting theorem. -/
theorem AbsorbTrace.matchesSalt {trace : List (S × S)} {capacity : S → C} {rate : S → List U}
    (hAsymm : ∀ {a b}, CapacityEdge trace capacity a b →
      CapacityEdge trace capacity b a → False)
    {root : C} {message : List U} {target : S} {δ : ℕ} {salt : Vector U δ}
    (h : AbsorbTrace trace capacity rate root (salt.toList ++ message) target) :
    MatchesSalt trace capacity rate root message target salt :=
  h.exists_traced hAsymm

end TraceWords

end Interactive.DuplexSponge.AbsorbTraceProof

/-!
## Incremental capacity exposure

A new forward answer preserves the capacity forest when its capacity avoids the old trace
endpoints and the current input's capacity. The input itself may be old or new. The additional
current-input exclusion is necessary: freshness against an empty trace alone permits a loop.

The corresponding forbidden set contains at most `2 * trace.length + 1` capacities. These
are pointwise statements at a fixed execution prefix, suitable for use with a conditional
fresh-answer sampler. They do not assert unconditional uniformity of adaptive answers.
-/


namespace Interactive.DuplexSponge.AbsorbTraceProof

variable {S C U X : Type*} {n : Nat}

/-- An absorbed word is a candidate if an old input can be reached by absorbing the word and
some suffix from the initial capacity. The suffix may depend on the word. -/
def PrefixCandidate (trace : List (S × S)) (capacity : S → C) (rate : S → List U)
    (root : C) (word : Vector U n) : Prop :=
  ∃ suffix input output, (input, output) ∈ trace ∧
    AbsorbTrace trace capacity rate root (word.toList ++ suffix) input

/-- Each old permutation input is reachable from at most one candidate at a fixed encoded
length. Injective encodings therefore have at most as many candidates as trace entries. -/
theorem card_prefixCandidates_le (trace : List (S × S)) (capacity : S → C) (rate : S → List U)
    (root : C) (encode : X ↪ Vector U n) (candidates : Finset X)
    (forest : CapacityForest trace capacity rate)
    (hcandidates : ∀ x ∈ candidates, PrefixCandidate trace capacity rate root (encode x)) :
    candidates.card ≤ trace.length := by
  classical
  choose suffix input output hmem htrace using fun x : candidates => hcandidates x.val x.property
  let targets := (trace.map Prod.fst).toFinset
  let endpoint : candidates → targets := fun x => ⟨input x,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨(input x, output x), hmem x, rfl⟩)⟩
  have hinj : Function.Injective endpoint := by
    intro x y hxy
    have htarget : input x = input y := congrArg Subtype.val hxy
    have hx := (htrace x).matchesSalt forest.asymmetric
    have hy := (htrace y).matchesSalt forest.asymmetric
    rw [← htarget] at hy
    apply Subtype.ext
    exact encode.injective (matchesSalt_unique forest hx hy)
  exact (Finset.card_le_card_of_injective hinj).trans
    (by simpa only [targets, List.length_map] using (trace.map Prod.fst).toFinset_card_le)

end Interactive.DuplexSponge.AbsorbTraceProof

open OracleSpec OracleComp

namespace Interactive.DuplexSponge.AbsorbTraceProof

open CanonicalSpongeState

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The full rate block of a canonical permutation state, viewed as a list. -/
def rateList (state : CanonicalSpongeState U) : List U := (rateSegment state).toList

/-- The rate coordinates already overwritten in the current absorption block. -/
def absorbedPrefix (s : CanonicalDuplexSponge U) : List U :=
  (rateList s.state).take s.absorbPos.val

omit [SpongeUnit U] in
@[simp] theorem rateList_length (state : CanonicalSpongeState U) :
    (rateList state).length = (SpongeSize.R U) := by
  simp [rateList]

omit [SpongeUnit U] in
@[simp] theorem rateList_eq_take (state : CanonicalSpongeState U) :
    rateList state = state.toList.take (SpongeSize.R U) := by
  simp only [rateList, rateSegment, takeExact, Vector.toList_cast, Vector.toList_take]

/-- Updating a rate coordinate of the canonical state preserves the entire capacity. -/
theorem capacitySegment_modify_set (state : CanonicalSpongeState U) (i : Nat)
    (hi : i < (SpongeSize.R U)) (x : U) :
    capacitySegment (SpongeState.modify state
      (fun v => v.set i x (hi.trans (SpongeSize.R_lt_N (U := U))))) = capacitySegment state := by
  apply Vector.toList_inj.mp
  change (Vector.drop (state.set i x (hi.trans (SpongeSize.R_lt_N (U := U))))
    (SpongeSize.R U)).toList = (Vector.drop state (SpongeSize.R U)).toList
  rw [Vector.toList_drop, Vector.toList_drop, Vector.toList_set, List.drop_set, ite_eq_left hi]

/-- One rate overwrite appends exactly the newly absorbed unit to the written prefix. -/
theorem rateList_modify_set_take (state : CanonicalSpongeState U) (i : Nat)
    (hi : i < (SpongeSize.R U)) (x : U) :
    (rateList (SpongeState.modify state
      (fun v => v.set i x (hi.trans (SpongeSize.R_lt_N (U := U)))))).take (i + 1) =
      (rateList state).take i ++ [x] := by
  have hn : i < state.toList.length := by simpa using hi.trans (SpongeSize.R_lt_N (U := U))
  change (rateList (state.set i x (hi.trans (SpongeSize.R_lt_N (U := U))))).take (i + 1) =
    (rateList state).take i ++ [x]
  simp only [rateList_eq_take, Vector.toList_set, List.take_take,
    Nat.min_eq_left (Nat.succ_le_of_lt hi), Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [List.take_succ_eq_append_getElem (by simpa using hn),
    List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]

/-- Forget the dependent-query packaging of a forward-only oracle log. -/
def forwardEdges (log : QueryLog (forwardPermutationOracle (CanonicalSpongeState U))) :
    List (CanonicalSpongeState U × CanonicalSpongeState U) :=
  log.map fun entry => (entry.1, entry.2)

/-- An actual logged absorption follows an `AbsorbTrace` path, starting with the partially
written block. The fixed trace may contain other edges, repeated edges, or inverse-query edges
normalized to forward orientation; only inclusion of this execution's forward log is required. -/
theorem absorbTrace_of_mem_support_withQueryLog
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (s : CanonicalDuplexSponge U) (units : List U)
    {target : CanonicalDuplexSponge U}
    {log : QueryLog (forwardPermutationOracle (CanonicalSpongeState U))}
    (hRun : (target, log) ∈ support (s.absorb units).withQueryLog)
    (hTrace : forwardEdges log ⊆ trace) :
    AbsorbTrace trace capacitySegment rateList (capacitySegment s.state)
      (absorbedPrefix s ++ units) target.state := by
  induction units generalizing s log with
  | nil =>
    simp only [DuplexSponge.absorb, withQueryLog_pure, mem_support_pure_iff,
      Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl⟩
    simpa only [absorbedPrefix, List.append_nil] using
      (AbsorbTrace.done (trace := trace) (capacity := capacitySegment)
        (rate := rateList) (List.take_prefix _ _))
  | cons x xs ih =>
    simp only [DuplexSponge.absorb] at hRun
    split at hRun
    · rename_i hFull
      simp only [withQueryLog_bind, mem_support_bind_iff,
        support_map, Set.mem_image] at hRun
      obtain ⟨⟨output, headLog⟩, hQuery, ⟨result, tailLog⟩, hRest, hResult⟩ := hRun
      change (output, headLog) ∈ support
        (liftM (OracleSpec.query s.state) :
          OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) _).withQueryLog at hQuery
      simp only [withQueryLog_query, bind_pure_comp, support_map, Set.mem_image] at hQuery
      obtain ⟨answer, _, hQuery⟩ := hQuery
      cases hQuery
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hResult
      have hEdge : (s.state, output) ∈ trace :=
        hTrace (by simp [forwardEdges])
      have hTail : forwardEdges tailLog ⊆ trace :=
        fun edge hEdge => hTrace (List.mem_cons_of_mem _ hEdge)
      have hPath := ih _ hRest hTail
      have hPos : s.absorbPos.val = (SpongeSize.R U) := hFull
      have hOne : (1 : Fin ((SpongeSize.R U) + 1)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by have := (SpongeSize.R_pos U); omega)]
      have hZero : 0 < (SpongeSize.R U) := (SpongeSize.R_pos U)
      simp only [absorbedPrefix, hOne, capacitySegment_modify_set _ _ hZero,
        rateList_modify_set_take _ 0 hZero, List.take_zero, List.nil_append,
        List.singleton_append] at hPath
      simpa only [absorbedPrefix, hPos, ← rateList_length s.state,
        List.take_length] using AbsorbTrace.step hEdge hPath
    · rename_i hNotFull
      have hlt : s.absorbPos.val < (SpongeSize.R U) := by
        have hle := s.absorbPos.isLt
        omega
      have hPath := ih _ hRun hTrace
      have hNext : (s.absorbPos + 1).val = s.absorbPos.val + 1 :=
        Fin.val_add_one_of_lt hlt
      simpa only [absorbedPrefix, hNext, capacitySegment_modify_set _ _ hlt,
        rateList_modify_set_take _ _ hlt, List.append_assoc, List.singleton_append] using hPath

end Interactive.DuplexSponge.AbsorbTraceProof

namespace Interactive.DuplexSponge.AbsorbTraceProof

open OracleSpec OracleComp
open scoped NNReal ENNReal

/-- A source message with atom mass at most `μ` has at most `trace.length * μ`
probability of following an old chooser path, for any dependent suffix. -/
theorem prEvent_prefixCandidate_le
    {S C U X A : Type} {n : Nat} [Finite U]
    (trace : List (S × S)) (cap : S → C) (rate : S → List U) (root : C)
    (encode : X ↪ Vector U n) (forest : CapacityForest trace cap rate)
    (program : ProbComp A) (message : A → X) (μ : ℝ≥0)
    (hMass : ∀ x, Pr{let z ← program}[message z = x] ≤ (μ : ENNReal)) :
    Pr{let z ← program}[PrefixCandidate trace cap rate root (encode (message z))] ≤
      (trace.length : ENNReal) * μ := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofInjective encode encode.injective
  let candidates := Finset.univ.filter (fun x => PrefixCandidate trace cap rate root (encode x))
  have hCard := card_prefixCandidates_le trace cap rate root encode candidates forest
    (fun _ h => (Finset.mem_filter.mp h).2)
  calc
    _ ≤ Pr{let z ← program}[∃ x ∈ candidates, message z = x] :=
      prEvent_mono _ _ _ fun z hz => ⟨message z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
    _ ≤ (candidates.card : ENNReal) * μ :=
      prEvent_exists_finset_le_card_mul candidates program (fun x z => message z = x) (by
        intro x _
        exact hMass x)
    _ ≤ _ := by gcongr

end Interactive.DuplexSponge.AbsorbTraceProof
