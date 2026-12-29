/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SSimulator
public import ArkLib.Security.DuplexSponge.Lookahead
public import ArkLib.Security.DuplexSponge.RateOnlyCache
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.OracleComp.QueryTracking.QueryLog

/-!
# The duplex-to-standard oracle wrapper

`D2SQuery` answers hash and permutation queries while querying an encoded
verifier-message oracle at boundaries recovered by BackTrack. Its pending cache contains rate
blocks only. The wrapper samples each capacity when the corresponding forward query arrives.

The paper runs BackTrack before consulting the cache [CO25, §5.4, Item 4(a)–(c)].
ArkLib consumes a pending rate tail first. On a cache miss, a conflicting backward chain aborts.
A parseable first squeeze input queries the verifier-message oracle even when its permutation
answer is already recorded. This preserves repeated source-query occurrences for trace translation.

## Main definitions

* `D2SQuery.State` records public queries and the pending rate tails.
* `D2SQuery.impl` is the concrete oracle wrapper, with explicit failure on a BackTrack error.
* `D2SQuery.transform` runs an arbitrary oracle program through this wrapper, preserving its output.

## Main statements

* `D2SQuery.rateBlocks_uniform_joint` identifies a uniform verifier word and its padded blocks
  with uniform blocks and their word prefix, preserving both wrapper and source states.
* `D2SQuery.transform_isQueryBound` bounds source queries by the original sponge-query budget,
  on every branch, including an aborting branch.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.4, Item 4.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage

section Implementation

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}

/-- All public query occurrences, newest first, together with unrealized rate tails. -/
structure State (StmtIn U : Type) [SpongeSize U] [SpongeUnit U] where
  table : SpongeTable StmtIn U := []
  pending : List (RateOnlyCacheEntry (U := U)) := []

/-- The conflict-aware hash and permutation index of all recorded occurrences. -/
def State.index (state : State StmtIn U) : ListBacked.DefaultTraceDelta StmtIn U :=
  ListBacked.DefaultTraceDelta.ofQueryLog state.table.toQueryLog

/-- Source verifier messages and private coins of the oracle wrapper. -/
abbrev Source (StmtIn U : Type) (δ : Nat) {protocol : ProtocolSpec} (codec : Codec protocol U) :=
  OracleComp (challengeWordSpec StmtIn U δ codec + unifSpec)

/-- Mutable query table and rate cache, with an explicit abort result. -/
abbrev Run (StmtIn U : Type) [SpongeSize U] [SpongeUnit U] (δ : Nat)
    {protocol : ProtocolSpec} (codec : Codec protocol U) :=
  StateT (State StmtIn U) (OptionT (Source StmtIn U δ codec))

/-- Abort the wrapper without retaining its local state. -/
def abort {α : Type} (codec : Codec protocol U) : Run StmtIn U δ codec α :=
  StateT.mk fun _ => OptionT.mk (pure none)

variable [∀ n, SampleableType (Vector U n)]

/-- Draw a vector through the private-coin slot. -/
def sample (codec : Codec protocol U) (length : Nat) :
    Run StmtIn U δ codec (Vector U length) :=
  liftM (liftComp ($ᵗ (Vector U length)) (challengeWordSpec StmtIn U δ codec + unifSpec))

/-- Split a verifier message into rate blocks, sampling only the missing final-block units. -/
def rateBlocks (codec : Codec protocol U) :
    Nat → List U → Run StmtIn U δ codec (List (Vector U (SpongeSize.R U)))
  | 0, _ => pure []
  | count + 1, units => do
    let head := units.take (SpongeSize.R U)
    let pad ← sample codec (SpongeSize.R U - head.length)
    have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
      have hle := List.length_take_le (SpongeSize.R U) units
      simp only [List.length_append, Vector.length_toList]
      exact Nat.add_sub_of_le hle
    let block : Vector U (SpongeSize.R U) := ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
    pure (block :: (← rateBlocks codec count (units.drop (SpongeSize.R U))))

/-- Hash lookup or fresh uniform capacity, recording repeated queries as well. -/
def hash (codec : Codec protocol U) (stmt : StmtIn) :
    Run StmtIn U δ codec (Vector U (SpongeSize.C U)) := do
  let state ← get
  let capacity ← match TraceTableOps.inlu state.index.h stmt with
    | some capacity => pure capacity
    | none => sample codec (SpongeSize.C U)
  set { state with table := .hash stmt capacity :: state.table }
  pure capacity

/-- Inverse lookup or fresh uniform input, recording the inverse tag. -/
def inverse (codec : Codec protocol U) (output : CanonicalSpongeState U) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  let input ← match TraceTableOps.outlu state.index.p output with
    | some input => pure input
    | none => sample codec (SpongeSize.N U)
  set { state with table := .inverse input output :: state.table }
  pure input

/-- Return a recorded forward answer, or sample a full state when no squeeze boundary was parsed.
The caller has already ruled out a pending rate tail. -/
def ordinaryForward (codec : Codec protocol U) (input : CanonicalSpongeState U) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  let output ← match TraceTableOps.inlu state.index.p input with
    | some output => pure output
    | none => sample codec (SpongeSize.N U)
  set { state with table := .forward input output :: state.table }
  pure output

/-- Consume a pending rate block with one fresh capacity and rekey the remaining tail. -/
def consumeTail (codec : Codec protocol U) (input : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U))) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  let capacity ← sample codec (SpongeSize.C U)
  let (output, pending) := materializePoppedRateOnlyTail input tail rest capacity
  set { state with table := .forward input output :: state.table, pending }
  pure output

/-- Query the source word before looking up the recorded edge. A fresh edge materializes only
its first rate block; subsequent capacities remain unsampled. -/
def programForward (codec : Codec protocol U) (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let (_, word) ← StateT.lift <| OptionT.lift <|
    (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
    (.inl (key.stmt, key.salt, key.node)))
  let state ← get
  match TraceTableOps.inlu state.index.p input with
  | some output =>
    set { state with table := .forward input output :: state.table }
    pure output
  | none =>
    let blocks ← rateBlocks codec (Lookahead.numBlocks (U := U) (codec.challengeSize key.node))
      word.toList
    match blocks with
    | [] => abort codec
    | rate :: rest =>
      let capacity ← sample codec (SpongeSize.C U)
      let output := d2sSynthesisState rate capacity
      let pending : List (RateOnlyCacheEntry (U := U)) := match RateOnlyTail.ofBlocks? rest with
        | none => state.pending
        | some tail => state.pending ++ [⟨output, tail⟩]
      set { state with table := .forward input output :: state.table, pending }
      pure output

/-- Consume scheduled rate tails first. On a cache miss, BackTrack
recovers the first permutation input of a verifier message, or directs an ordinary lookup.
A conflicting backward chain aborts. -/
def forward (codec : Codec protocol U)
    (input : CanonicalSpongeState U) : Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  match popRateOnlyTailByInput state.pending input with
  | some (tail, rest) => consumeTail codec input tail rest
  | none =>
    match backtrackSqueezeKey (δ := δ) codec state.table input with
    | .err => abort codec
    | .noResult => ordinaryForward codec input
    | .some key =>
      if key.block = 0 then programForward codec input key else ordinaryForward codec input

/-- Concrete hash, forward and inverse handlers of `D2SQuery`. -/
def impl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U) (Run StmtIn U δ codec) where
  toFun
  | .inl stmt => hash codec stmt
  | .inr (.inl input) => forward codec input
  | .inr (.inr output) => inverse codec output

/-- A pending rate tail is consumed before BackTrack or any verifier-message oracle call. -/
theorem forward_of_pending (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (state : State StmtIn U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (h : popRateOnlyTailByInput state.pending input = some (tail, rest)) :
    (forward (δ := δ) codec input).run state = (consumeTail codec input tail rest).run state := by
  simp [forward, h]

/-- A cached hash query appends its occurrence without drawing fresh coins. -/
theorem hash_of_cached (codec : Codec protocol U) (stmt : StmtIn) (state : State StmtIn U)
    (capacity : Vector U (SpongeSize.C U))
    (h : TraceTableOps.inlu state.index.h stmt = some capacity) :
    ((hash (δ := δ) codec stmt).run state).run =
      pure (some (capacity, { state with table := .hash stmt capacity :: state.table })) := by
  simp [hash, h]

/-- The partial D2S wrapper. A successful run can pass its state to a later phase. -/
def partialHandler {ι : Type} {ambient : OracleSpec ι}
    (codec : Codec protocol U) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (State StmtIn U)
        (OptionT (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))))) :=
  let source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
    ⟨fun
      | .inl key => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inr (.inr key))
      | .inr n => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inl n)⟩
  ⟨fun
    | .inl n => StateT.lift <| OptionT.lift <|
      (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
        (.inl n))
    | .inr (.inl q) => StateT.lift <| OptionT.lift <|
      (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
        (.inr (.inl q)))
    | .inr (.inr q) => StateT.mk fun state =>
      OptionT.mk (simulateQ source (((impl codec q).run state).run))⟩

/-- Run an oracle program through `D2SQuery`; private and ambient queries pass through unchanged.
This is the oracle-substitution part of `D2SAlgo`, before interpreting source verifier messages
through the canonical FS oracle and its decoder-fiber sampler. -/
def transform {ι : Type} {ambient : OracleSpec ι} {α : Type}
    (codec : Codec protocol U)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OptionT (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) α :=
  Prod.fst <$> (simulateQ (partialHandler (δ := δ) codec) program).run {}

end Implementation

/-! ## Source words and their padded blocks -/

section RateBlocks

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)
  [∀ n, SampleableType (Vector U n)]

private theorem sample_run (length : Nat) (state : State StmtIn U) :
    ((sample (δ := δ) codec length).run state).run =
      (fun pad => some (pad, state)) <$>
        liftComp ($ᵗ (Vector U length)) (challengeWordSpec StmtIn U δ codec + unifSpec) := by
  change ((StateT.lift (OptionT.lift
    (liftComp ($ᵗ (Vector U length)) (challengeWordSpec StmtIn U δ codec + unifSpec)))).run
      state).run = _
  simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    bind_assoc, Option.elimM, Option.elim_some, LawfulMonad.pure_bind]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

/-- Splitting into `count` blocks preserves the wrapper state and the source prefix that fits.
Only padding beyond that prefix is sampled. -/
theorem rateBlocks_support (count : Nat) (units : List U) (state : State StmtIn U) :
    ∀ result ∈ support (((rateBlocks (δ := δ) codec count units).run state).run),
      ∃ blocks, result = some (blocks, state) ∧ blocks.length = count ∧
        units.take (count * SpongeSize.R U) <+: blocks.flatMap Vector.toList := by
  induction count generalizing units with
  | zero =>
    intro result hresult
    simp only [rateBlocks, StateT.run_pure, OptionT.run_pure, support_pure,
      Set.mem_singleton_iff] at hresult
    exact ⟨[], hresult, rfl, by simp⟩
  | succ count ih =>
    intro result hresult
    simp only [rateBlocks, StateT.run_bind, OptionT.run_bind, Option.elimM, sample_run,
      bind_map_left, Option.elim_some, mem_support_bind_iff] at hresult
    obtain ⟨pad, _, tail, htail, hresult⟩ := hresult
    obtain ⟨blocks, rfl, hlen, hprefix⟩ := ih (units.drop (SpongeSize.R U)) tail htail
    simp only [StateT.run_pure, OptionT.run_pure, Option.elim_some, support_pure,
      Set.mem_singleton_iff] at hresult
    refine ⟨_, hresult, by simp [hlen], ?_⟩
    simp only [List.flatMap_cons, Vector.toList_mk]
    by_cases hR : SpongeSize.R U ≤ units.length
    · have hpad : pad.toList = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [Vector.length_toList, List.length_take]
        omega
      rw [hpad, List.append_nil]
      obtain ⟨suffix, hsuffix⟩ := hprefix
      refine ⟨suffix, ?_⟩
      rw [Nat.succ_mul, Nat.add_comm, List.take_add]
      simpa only [List.append_assoc] using congrArg (units.take (SpongeSize.R U) ++ ·) hsuffix
    · have htake : units.take (SpongeSize.R U) = units := List.take_of_length_le (by omega)
      have htake' : units.take ((count + 1) * SpongeSize.R U) = units := by
        apply List.take_of_length_le
        rw [Nat.succ_mul]
        omega
      generalize pad.toList = padding
      rw [htake, htake']
      exact ⟨padding ++ blocks.flatMap Vector.toList, (List.append_assoc _ _ _).symm⟩

/-- Truncating the padded blocks to the source word length recovers that word exactly. -/
theorem rateBlocks_word_support {length : Nat} (word : Vector U length)
    (state : State StmtIn U) :
    ∀ result ∈ support (((rateBlocks (δ := δ) codec
        (Lookahead.numBlocks (U := U) length) word.toList).run state).run),
      ∃ blocks, result = some (blocks, state) ∧
        blocks.length = Lookahead.numBlocks (U := U) length ∧
        (blocks.flatMap Vector.toList).take length = word.toList := by
  intro result hresult
  obtain ⟨blocks, hresult, hlen, hprefix⟩ := rateBlocks_support codec _ _ state result hresult
  have hbound : word.toList.length ≤ Lookahead.numBlocks (U := U) length * SpongeSize.R U := by
    simpa only [Vector.length_toList] using Lookahead.length_le_numBlocks_mul_R (U := U) length
  rw [List.take_of_length_le hbound] at hprefix
  obtain ⟨suffix, hsuffix⟩ := hprefix
  refine ⟨blocks, hresult, hlen, ?_⟩
  rw [← hsuffix]
  simpa only [Vector.length_toList] using
    (show (word.toList ++ suffix).take word.toList.length = word.toList from List.take_left)

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem vectorAppend_bijective (a b : Nat) :
    Function.Bijective (fun p : Vector U a × Vector U b => p.1 ++ p.2) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    exact Prod.ext (Vector.append_inj h).1 (Vector.append_inj h).2
  · intro v
    refine ⟨((v.extract 0 a).cast (by omega),
      (v.extract a (a + b)).cast (by omega)), ?_⟩
    apply Vector.toArray_inj.mp
    simp

omit [SpongeSize U] [SpongeUnit U] in
/-- Independent uniform segments concatenate to a uniform vector. -/
private theorem uniform_append_evalDistEq (a b : Nat) :
    (do let x ← $ᵗ (Vector U a); let y ← $ᵗ (Vector U b); pure (x ++ y)) =ᵈ
      ($ᵗ (Vector U (a + b)) : ProbComp _) :=
  SampleableType.evalDistEq_uniformSample_pair_of_bijective (vectorAppend_bijective a b)


/-- The private-coin part of carving rate blocks, before reattaching the unchanged states. -/
private def sampleRates : Nat → List U → ProbComp (List (Vector U (SpongeSize.R U)))
  | 0, _ => pure []
  | count + 1, units => do
    let head := units.take (SpongeSize.R U)
    let pad ← $ᵗ (Vector U (SpongeSize.R U - head.length))
    have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
      have hle := List.length_take_le (SpongeSize.R U) units
      simp only [List.length_append, Vector.length_toList]
      exact Nat.add_sub_of_le hle
    let block : Vector U (SpongeSize.R U) := ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
    pure (block :: (← sampleRates count (units.drop (SpongeSize.R U))))

private theorem rateBlocks_run_lift (count : Nat) (units : List U) (state : State StmtIn U) :
    (((rateBlocks (δ := δ) codec count units).run state).run) =
      (fun blocks => some (blocks, state)) <$>
        liftComp (sampleRates count units) (challengeWordSpec StmtIn U δ codec + unifSpec) := by
  induction count generalizing units with
  | zero => simp [rateBlocks, sampleRates]
  | succ count ih =>
    simp only [rateBlocks, StateT.run_bind, OptionT.run_bind, Option.elimM, sample_run,
      bind_map_left, Option.elim_some, StateT.run_pure, OptionT.run_pure, ih,
      sampleRates, liftComp_bind, liftComp_pure, _root_.map_bind,
      LawfulApplicative.map_pure]

/-- Carving rate blocks uses only private coins and preserves both the wrapper and source states. -/
private theorem simulateQ_rateBlocks {σ : Type}
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT σ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (count : Nat) (units : List U) (state : State StmtIn U) (s : σ) :
    (simulateQ source (((rateBlocks (δ := δ) codec count units).run state).run)).run s =
      (fun blocks => (some (blocks, state), s)) <$> sampleRates count units := by
  have hsample {α : Type} (program : ProbComp α) (s : σ) :
      (simulateQ source (liftComp program (challengeWordSpec StmtIn U δ codec + unifSpec))).run s =
        (fun x => (x, s)) <$> program :=
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query source
      (fun n s => by
        change (simulateQ source (query
          (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run s = _
        rw [simulateQ_HasQuery_query, hcoins]
        rfl) program s
  induction count generalizing units with
  | zero => simp [rateBlocks, sampleRates]
  | succ count ih =>
    simp only [rateBlocks, StateT.run_bind, OptionT.run_bind, Option.elimM, sample_run,
      bind_map_left, Option.elim_some, StateT.run_pure, OptionT.run_pure,
      simulateQ_bind, StateT.run_bind, hsample, ih, simulateQ_pure,
      sampleRates, _root_.map_bind, LawfulApplicative.map_pure]


omit [SpongeUnit U] in
private theorem sampleRates_cons (count : Nat)
    (block : Vector U (SpongeSize.R U)) (rest : List U) :
    sampleRates (count + 1) (block.toList ++ rest) =ᵈ
      (block :: ·) <$> sampleRates count rest := by
  have htake : (block.toList ++ rest).take (SpongeSize.R U) = block.toList :=
    List.take_left' (by simp)
  have hdrop : (block.toList ++ rest).drop (SpongeSize.R U) = rest :=
    List.drop_left' (by simp)
  rw [sampleRates]
  have hpad (pad : Vector U
      (SpongeSize.R U - (List.take (SpongeSize.R U) (block.toList ++ rest)).length)) :
      pad.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [htake]
  have hblock (pad : Vector U
      (SpongeSize.R U - (List.take (SpongeSize.R U) (block.toList ++ rest)).length)) :
      (⟨((block.toList ++ rest).take (SpongeSize.R U) ++ pad.toList).toArray,
        by simp [htake, hpad pad]⟩ : Vector U (SpongeSize.R U)) = block := by
    apply Vector.toArray_inj.mp
    simp [htake, hpad pad, Vector.toArray_toList]
  simp only [hblock, hdrop]
  simpa only [map_eq_pure_bind] using EvalDistEq.bind_const
    ($ᵗ (Vector U (SpongeSize.R U -
      (List.take (SpongeSize.R U) (block.toList ++ rest)).length)))
    ((block :: ·) <$> sampleRates count rest : ProbComp _)


omit [SpongeUnit U] in
/-- A uniformly sampled verifier message and its independent final padding form independent
uniform rate blocks. -/
private theorem sampleRates_uniform (count length : Nat)
    (hlen : length ≤ count * SpongeSize.R U) :
    (do let word ← $ᵗ (Vector U length); sampleRates count word.toList) =ᵈ
      List.Vector.toList <$> ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) count)) := by
  induction count generalizing length with
  | zero =>
    have hlength : length = 0 := by omega
    subst length
    have hval : (List.Vector.toList : List.Vector (Vector U (SpongeSize.R U)) 0 → _) =
        fun _ => [] := by
      funext v
      rw [v.eq_nil]
      rfl
    refine (EvalDistEq.bind_const ($ᵗ (Vector U 0))
      (pure ([] : List (Vector U (SpongeSize.R U))) : ProbComp _)).trans ?_
    simpa only [hval] using
        (EvalDistEq.map_const ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) 0))
          ([] : List (Vector U (SpongeSize.R U)))).symm
  | succ count ih =>
    have hcons := (SampleableType.evalDistEq_uniformSample_vector_succ
      (α := Vector U (SpongeSize.R U)) count).symm.map List.Vector.toList
    refine EvalDistEq.trans ?_ hcons
    by_cases hfull : SpongeSize.R U ≤ length
    · obtain ⟨k, rfl⟩ : ∃ k, length = SpongeSize.R U + k := ⟨length - SpongeSize.R U, by omega⟩
      have hk : k ≤ count * SpongeSize.R U := by rw [Nat.succ_mul] at hlen; omega
      have hsplit := (uniform_append_evalDistEq (U := U) (SpongeSize.R U) k).symm.bind_left
        fun word => sampleRates (count + 1) word.toList
      refine hsplit.trans ?_
      simp only [bind_assoc, LawfulMonad.pure_bind, Vector.toList_append,
        _root_.map_bind, LawfulApplicative.map_pure, List.Vector.toList_cons]
      refine EvalDistEq.bind_right _ fun head => ?_
      have hhead := EvalDistEq.bind_right ($ᵗ (Vector U k)) fun tail =>
        sampleRates_cons count head tail.toList
      refine hhead.trans ?_
      simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, bind_map_left] using
        (ih k hk).map (head :: ·)
    · have hshort : length ≤ SpongeSize.R U := by omega
      have hstep (word : Vector U length) :
          sampleRates (count + 1) word.toList =
            (do
              let pad ← $ᵗ (Vector U (SpongeSize.R U - length))
              let tail ← sampleRates count ([] : List U)
              pure (((word ++ pad).cast (Nat.add_sub_of_le hshort)) :: tail)) := by
        have hword : word.toList.length ≤ SpongeSize.R U := by simpa using hshort
        simp only [sampleRates]
        congr! 4 <;> simp only [List.take_of_length_le hword,
          List.drop_of_length_le hword, Vector.length_toList, FreeM.pure_inj,
          List.cons.injEq, Vector.mk_eq, Vector.toArray_cast, Vector.toArray_append,
          Array.toArray_eq_append_iff, and_true]
        rename_i hty pad pad' hpad tail
        have hlen : SpongeSize.R U - (List.take (SpongeSize.R U) word.toList).length =
            SpongeSize.R U - length := by simp [List.take_of_length_le hword]
        have htoList {a b : Nat} (heq : a = b) (x : Vector U a) (y : Vector U b)
            (hxy : HEq x y) : x.toList = y.toList := by
          cases heq
          exact congrArg Vector.toList (eq_of_heq hxy)
        simpa only [Vector.toList_toArray] using
          congrArg (word.toList ++ ·) (htoList hlen pad pad' hpad)
      have hpair := (uniform_append_evalDistEq (U := U) length (SpongeSize.R U - length)).map
        (fun word => word.cast (Nat.add_sub_of_le hshort))
      have hcast := SampleableType.map_uniformSample_evalDistEq_of_bijective
        (f := fun word : Vector U (length + (SpongeSize.R U - length)) =>
          word.cast (Nat.add_sub_of_le hshort))
        ⟨fun _ _ h => by simpa using h, fun word =>
          ⟨word.cast (Nat.add_sub_of_le hshort).symm, by simp⟩⟩
      have hnil (word : Vector U 0) : word.toList = [] := by simp
      have htail : sampleRates count ([] : List U) =ᵈ
          List.Vector.toList <$> ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) count)) := by
        have hzero := ih 0 (Nat.zero_le _)
        simp only [hnil] at hzero
        exact (EvalDistEq.bind_const ($ᵗ (Vector U 0)) _).symm.trans hzero
      have h := (hpair.trans hcast).bind_congr fun head => htail.map (head :: ·)
      simpa [hstep, bind_assoc, bind_map_left, _root_.map_bind,
        LawfulApplicative.map_pure, List.Vector.toList_cons] using h


include codec in
/-- The input word is recovered from the padded rate blocks on every sampling branch. -/
private theorem sampleRates_word_recover {length : Nat} (word : Vector U length)
    (blocks : List (Vector U (SpongeSize.R U)))
    (hblocks : blocks ∈ support (sampleRates (Lookahead.numBlocks (U := U) length) word.toList)) :
    (Vector.ofFn fun i : Fin length => (blocks.flatMap Vector.toList).getD i.val 0) = word := by
  have hs : some (blocks, ({} : State Unit U)) ∈
      support (((rateBlocks (δ := 0) codec (Lookahead.numBlocks (U := U) length)
        word.toList).run {}).run) := by
    rw [rateBlocks_run_lift, _root_.support_map]
    exact ⟨blocks, by simpa only [support_liftComp] using hblocks, rfl⟩
  obtain ⟨blocks', heq, _, hword⟩ := rateBlocks_word_support codec word {} _ hs
  have hb : blocks' = blocks := (congrArg Prod.fst (Option.some.inj heq)).symm
  subst blocks'
  ext i hi
  have hget := congrArg (fun xs : List U => xs[i]?) hword
  simp only [List.getElem?_take, hi, ↓reduceIte, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hi] at hget
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD, hget, Option.getD_some]

include codec in
/-- Jointly with the word, carving a uniform word and padding is equivalent to drawing uniform
blocks and reading back their prefix. -/
private theorem sampleRates_uniform_joint (length : Nat) :
    (do
      let word ← $ᵗ (Vector U length)
      let blocks ← sampleRates (Lookahead.numBlocks (U := U) length) word.toList
      pure (word, blocks)) =ᵈ
    (fun blocks : List.Vector (Vector U (SpongeSize.R U)) (Lookahead.numBlocks (U := U) length) =>
      (Vector.ofFn (fun i : Fin length => (blocks.toList.flatMap Vector.toList).getD i.val 0),
        blocks.toList)) <$> ($ᵗ (List.Vector (Vector U (SpongeSize.R U))
          (Lookahead.numBlocks (U := U) length))) := by
  have h := (sampleRates_uniform (U := U) (Lookahead.numBlocks (U := U) length) length
    (Lookahead.length_le_numBlocks_mul_R length)).map
    (fun blocks => (Vector.ofFn (fun i : Fin length =>
      (blocks.flatMap Vector.toList).getD i.val 0), blocks))
  refine EvalDistEq.trans ?_ (by simpa only [Functor.map_map] using h)
  simp only [map_eq_pure_bind, bind_assoc]
  refine EvalDistEq.bind_right _ fun word => ?_
  refine EvalDistEq.bind_congr_of_support _ fun blocks hblocks => ?_
  rw [sampleRates_word_recover codec word blocks hblocks]


/-- Drawing a uniform verifier word and carving its rate blocks is, jointly with that word and
both states, equivalent to drawing independent uniform blocks and reading their prefix.
The source state may already contain the sampled word, as in a cached word oracle. -/
theorem rateBlocks_uniform_joint {σ : Type}
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec) (StateT σ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (length : Nat) (state : State StmtIn U) (sourceState : Vector U length → σ) :
    (do
      let word ← $ᵗ (Vector U length)
      let result ← (simulateQ source (((rateBlocks (δ := δ) codec
        (Lookahead.numBlocks (U := U) length) word.toList).run state).run)).run (sourceState word)
      pure (word, result)) =ᵈ
    (fun blocks : List.Vector (Vector U (SpongeSize.R U)) (Lookahead.numBlocks (U := U) length) =>
      (Vector.ofFn (fun i : Fin length => (blocks.toList.flatMap Vector.toList).getD i.val 0),
        (some (blocks.toList, state), sourceState (Vector.ofFn
          (fun i : Fin length => (blocks.toList.flatMap Vector.toList).getD i.val 0))))) <$>
      ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) (Lookahead.numBlocks (U := U) length))) := by
  have h := (sampleRates_uniform_joint codec length).map
    (fun pair => (pair.1, (some (pair.2, state), sourceState pair.1)))
  simpa only [simulateQ_rateBlocks codec source hcoins, bind_map_left,
    LawfulMonad.pure_bind, _root_.map_bind, LawfulApplicative.map_pure,
    Functor.map_map] using h


/-! ## Query-step support -/

section QuerySupport

variable [DecidableEq StmtIn] [DecidableEq U]

/-- A hash step records one occurrence and returns either its cached value or a fresh sample. -/
theorem hash_support (stmt : StmtIn) (state : State StmtIn U)
    {result : Option (Vector U (SpongeSize.C U) × State StmtIn U)}
    (h : result ∈ support (((hash (δ := δ) codec stmt).run state).run)) :
    ∃ capacity,
      result = some (capacity, { state with table := .hash stmt capacity :: state.table }) ∧
      (TraceTableOps.inlu state.index.h stmt = none ∨
        TraceTableOps.inlu state.index.h stmt = some capacity) := by
  cases hlookup : TraceTableOps.inlu state.index.h stmt with
  | none =>
    simp only [hash, StateT.run_bind, StateT.run_get, OptionT.run_bind, OptionT.run_pure,
      LawfulMonad.pure_bind, Option.elimM, Option.elim_some, hlookup, sample_run,
      bind_map_left, StateT.run_set, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at h
    obtain ⟨capacity, _, h⟩ := h
    exact ⟨capacity, h, Or.inl rfl⟩
  | some capacity =>
    simp only [hash, StateT.run_bind, StateT.run_get, OptionT.run_pure,
      LawfulMonad.pure_bind, hlookup, StateT.run_set, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at h
    exact ⟨capacity, h, Or.inr rfl⟩

/-- An inverse step records one occurrence, retaining the direction of the query. -/
theorem inverse_support (output : CanonicalSpongeState U) (state : State StmtIn U)
    {result : Option (CanonicalSpongeState U × State StmtIn U)}
    (h : result ∈ support (((inverse (δ := δ) codec output).run state).run)) :
    ∃ input, result = some (input, { state with table := .inverse input output :: state.table }) ∧
      (TraceTableOps.outlu state.index.p output = none ∨
        TraceTableOps.outlu state.index.p output = some input) := by
  cases hlookup : TraceTableOps.outlu state.index.p output with
  | none =>
    simp only [inverse, StateT.run_bind, StateT.run_get, OptionT.run_bind, OptionT.run_pure,
      LawfulMonad.pure_bind, Option.elimM, Option.elim_some, hlookup, sample_run,
      bind_map_left, StateT.run_set, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at h
    obtain ⟨input, _, h⟩ := h
    exact ⟨input, h, Or.inl rfl⟩
  | some input =>
    simp only [inverse, StateT.run_bind, StateT.run_get, OptionT.run_pure,
      LawfulMonad.pure_bind, hlookup, StateT.run_set, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at h
    exact ⟨input, h, Or.inr rfl⟩

/-- An ordinary forward step records its answer without modifying pending rate tails. -/
theorem ordinaryForward_support (input : CanonicalSpongeState U) (state : State StmtIn U)
    {result : Option (CanonicalSpongeState U × State StmtIn U)}
    (h : result ∈ support (((ordinaryForward (δ := δ) codec input).run state).run)) :
    ∃ output, result = some (output, { state with table := .forward input output :: state.table }) ∧
      (TraceTableOps.inlu state.index.p input = none ∨
        TraceTableOps.inlu state.index.p input = some output) := by
  cases hlookup : TraceTableOps.inlu state.index.p input with
  | none =>
    simp only [ordinaryForward, StateT.run_bind, StateT.run_get, OptionT.run_bind, OptionT.run_pure,
      LawfulMonad.pure_bind, Option.elimM, Option.elim_some, hlookup, sample_run,
      bind_map_left, StateT.run_set, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at h
    obtain ⟨output, _, h⟩ := h
    exact ⟨output, h, Or.inl rfl⟩
  | some output =>
    simp only [ordinaryForward, StateT.run_bind, StateT.run_get, OptionT.run_pure,
      LawfulMonad.pure_bind, hlookup, StateT.run_set, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at h
    exact ⟨output, h, Or.inr rfl⟩

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- A pending-tail step draws one capacity using only private coins.
The rate and residual cache are computed directly from the supplied tail. -/
theorem consumeTail_run (input : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (state : State StmtIn U) :
    ((consumeTail (δ := δ) codec input tail rest).run state).run =
      (fun capacity =>
        let next := materializePoppedRateOnlyTail input tail rest capacity
        some (next.1, { state with
          table := .forward input next.1 :: state.table, pending := next.2 })) <$>
        liftComp ($ᵗ (Vector U (SpongeSize.C U)))
          (challengeWordSpec StmtIn U δ codec + unifSpec) := by
  simp only [consumeTail, StateT.run_bind, StateT.run_get, OptionT.run_bind, OptionT.run_pure,
    LawfulMonad.pure_bind, Option.elimM, Option.elim_some, sample_run,
    StateT.run_set, StateT.run_pure, map_eq_pure_bind, bind_assoc]

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- Consuming a pending tail samples only a capacity and exposes exactly its next rate block. -/
theorem consumeTail_support (input : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (state : State StmtIn U) {result : Option (CanonicalSpongeState U × State StmtIn U)}
    (h : result ∈ support (((consumeTail (δ := δ) codec input tail rest).run state).run)) :
    ∃ capacity, let next := materializePoppedRateOnlyTail input tail rest capacity
      result = some (next.1, { state with
        table := .forward input next.1 :: state.table, pending := next.2 }) := by
  simp only [consumeTail, StateT.run_bind, StateT.run_get, OptionT.run_bind, OptionT.run_pure,
    LawfulMonad.pure_bind, Option.elimM, Option.elim_some, sample_run, bind_map_left,
    StateT.run_set, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at h
  obtain ⟨capacity, _, h⟩ := h
  exact ⟨capacity, h⟩

/-- A repeated first-block query still queries the source, then returns the recorded edge.
It leaves every pending rate tail unchanged. -/
theorem programForward_run_of_cached (input output : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) (state : State StmtIn U)
    (hcached : TraceTableOps.inlu state.index.p input = some output) :
    ((programForward codec input key).run state).run =
      (do
        let _ ← query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
          (.inl (key.stmt, key.salt, key.node))
        pure (some (output, { state with table := .forward input output :: state.table }))) := by
  simp only [programForward, StateT.run_bind, StateT.run_lift, OptionT.run_bind,
    OptionT.run_lift, Option.elimM, Option.elim_some, LawfulMonad.pure_bind, bind_assoc]
  congr 1
  funext ⟨message, word⟩
  simp only [StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind, hcached,
    StateT.run_set, StateT.run_pure, OptionT.run_pure]


/-- A fresh programming step queries its source word, splits it into rate blocks, and
materializes the first block with a fresh capacity. -/
theorem programForward_run_of_fresh (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) (state : State StmtIn U)
    (hfresh : TraceTableOps.inlu state.index.p input = none) :
    ((programForward codec input key).run state).run =
      (do
        let reply ← query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
          (.inl (key.stmt, key.salt, key.node))
        let result ← ((rateBlocks (δ := δ) codec
          (Lookahead.numBlocks (U := U) (codec.challengeSize key.node))
          reply.2.toList).run state).run
        match result with
        | none => pure none
        | some ([], _) => pure none
        | some (rate :: rest, _) =>
          let capacity ← liftComp ($ᵗ (Vector U (SpongeSize.C U)))
            (challengeWordSpec StmtIn U δ codec + unifSpec)
          let output := d2sSynthesisState rate capacity
          let pending : List (RateOnlyCacheEntry (U := U)) := match RateOnlyTail.ofBlocks? rest with
            | none => state.pending
            | some tail => state.pending ++ [(⟨output, tail⟩ : RateOnlyCacheEntry (U := U))]
          pure (some (output, { state with
            table := .forward input output :: state.table, pending }))) := by
  simp only [programForward, StateT.run_bind, StateT.run_lift, OptionT.run_bind,
    OptionT.run_lift, Option.elimM, Option.elim_some, LawfulMonad.pure_bind, bind_assoc]
  congr 1
  funext ⟨message, word⟩
  simp only [StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind, hfresh,
    OptionT.run_bind, Option.elimM]
  congr 1
  funext result
  rcases result with _ | ⟨blocks, next⟩
  · rfl
  · cases blocks with
    | nil => rfl
    | cons rate rest =>
      simp only [StateT.run_bind, OptionT.run_bind, sample_run, bind_map_left,
        Option.elimM, Option.elim_some, StateT.run_set, StateT.run_pure,
        LawfulMonad.pure_bind, OptionT.run_pure]

/-- A successful programming step either reuses its cached edge or installs the word's
first block and retains only its unmaterialized rate blocks. The source is queried in both cases. -/
theorem programForward_support (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) (state : State StmtIn U)
    {output : CanonicalSpongeState U} {next : State StmtIn U}
    (h : some (output, next) ∈ support (((programForward codec input key).run state).run)) :
    (TraceTableOps.inlu state.index.p input = some output ∧
      next = { state with table := .forward input output :: state.table }) ∨
    (TraceTableOps.inlu state.index.p input = none ∧
      ∃ (word : Vector U (codec.challengeSize key.node))
        (rate : Vector U (SpongeSize.R U)) (blocks : List (Vector U (SpongeSize.R U)))
        (capacity : Vector U (SpongeSize.C U)),
        (rate :: blocks).length = Lookahead.numBlocks (U := U) (codec.challengeSize key.node) ∧
        ((rate :: blocks).flatMap Vector.toList).take (codec.challengeSize key.node) = word.toList ∧
        output = d2sSynthesisState rate capacity ∧
        next = { table := .forward input output :: state.table
                 pending := match RateOnlyTail.ofBlocks? blocks with
                   | none => state.pending
                   | some tail => state.pending ++ [⟨output, tail⟩] }) := by
  simp only [programForward, StateT.run_bind, StateT.run_lift, OptionT.run_bind, OptionT.run_lift,
    Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some,
    mem_support_bind_iff] at h
  obtain ⟨answer, _, h⟩ := h
  rcases answer with ⟨answer, word⟩
  simp only [StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind] at h
  cases hlookup : TraceTableOps.inlu state.index.p input with
  | some cached =>
    simp only [hlookup, StateT.run_set, StateT.run_bind, StateT.run_pure,
      OptionT.run_pure, LawfulMonad.pure_bind, support_pure, Set.mem_singleton_iff,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [hlookup, StateT.run_bind, OptionT.run_bind, Option.elimM,
      mem_support_bind_iff] at h
    obtain ⟨result, hblocks, h⟩ := h
    obtain ⟨blocks, rfl, hlen, hword⟩ := rateBlocks_word_support codec word state result hblocks
    cases blocks with
    | nil => simp [abort] at h
    | cons rate blocks =>
      simp only [Option.elim_some, StateT.run_bind, OptionT.run_bind,
        Option.elimM, sample_run, bind_map_left, StateT.run_set, StateT.run_pure,
        OptionT.run_pure, LawfulMonad.pure_bind, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨capacity, _, rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, word, rate, blocks, capacity, hlen, hword, rfl, rfl⟩

/-- A positive-length source word supplies a first rate block, so programming cannot abort. -/
theorem programForward_ne_none (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) (state : State StmtIn U)
    (hsize : 0 < codec.challengeSize key.node) :
    none ∉ support (((programForward codec input key).run state).run) := by
  intro h
  simp only [programForward, StateT.run_bind, StateT.run_lift, OptionT.run_bind, OptionT.run_lift,
    Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some,
    mem_support_bind_iff] at h
  obtain ⟨answer, _, h⟩ := h
  rcases answer with ⟨answer, word⟩
  simp only [StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind] at h
  cases hlookup : TraceTableOps.inlu state.index.p input with
  | some cached =>
    simp [hlookup] at h
  | none =>
    simp only [hlookup, StateT.run_bind, OptionT.run_bind, Option.elimM,
      mem_support_bind_iff] at h
    obtain ⟨result, hblocks, h⟩ := h
    obtain ⟨blocks, rfl, hlen, _⟩ := rateBlocks_word_support codec word state result hblocks
    cases blocks with
    | nil =>
      have hbound := Lookahead.length_le_numBlocks_mul_R (U := U) (codec.challengeSize key.node)
      simp only [List.length_nil] at hlen
      rw [← hlen, Nat.zero_mul] at hbound
      omega
    | cons rate blocks =>
      simp only [Option.elim_some, StateT.run_bind, OptionT.run_bind,
        Option.elimM, sample_run, bind_map_left, StateT.run_set, StateT.run_pure,
        OptionT.run_pure, LawfulMonad.pure_bind, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff, reduceCtorEq, and_false, exists_const] at h

end QuerySupport

end RateBlocks

/-! ## Query budget -/

section QueryBudget

private theorem source_log_empty_of_bound_zero {ι κ α : Type}
    {a : OracleSpec ι} {b : OracleSpec κ} (p : OracleComp (a + b) α)
    (h : IsQueryBoundP p (fun q => q.isLeft = true) 0) :
    ∀ result ∈ support p.withQueryLog, result.2.fst = [] := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro result hr
    simp only [withQueryLog_pure, mem_support_pure_iff] at hr
    subst result
    rfl
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases q with q | q
    · simp at h
    · intro result hr
      rw [withQueryLog_bind, withQueryLog_query] at hr
      simp only [bind_assoc, LawfulMonad.pure_bind, mem_support_bind_iff,
        _root_.support_map, Set.mem_image] at hr
      obtain ⟨answer, _, r, hr, rfl⟩ := hr
      simpa [QueryLog.fst] using ih answer (by simpa using h.2 answer) r hr


private theorem bound_simulateQ_optionState
    {ι κ σ α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    {p : ι → Prop} [DecidablePred p] {q : κ → Prop} [DecidablePred q]
    (handler : QueryImpl spec (StateT σ (OptionT (OracleComp target))))
    (hstep : ∀ t s, IsQueryBoundP ((handler t).run s).run q (if p t then 1 else 0))
    {program : OracleComp spec α} {n : Nat} (h : IsQueryBoundP program p n) (state : σ) :
    IsQueryBoundP ((simulateQ handler program).run state).run q n := by
  induction program using OracleComp.inductionOn generalizing n state with
  | pure a => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      OptionT.run_bind, Option.elimM]
    by_cases hp : p t
    · have hpos : 0 < n := h.1.resolve_left (not_not.mpr hp)
      refine (isQueryBoundP_bind (by simpa [hp] using hstep t state) (m := n - 1) ?_).mono
        (by omega)
      intro result _
      cases result with
      | none => exact isQueryBoundP_pure _ _ _
      | some result => exact ih result.1 (by simpa [hp] using h.2 result.1) result.2
    · refine (isQueryBoundP_bind (n := 0) (m := n)
        (by simpa [hp] using hstep t state) ?_).mono (by omega)
      intro result _
      cases result with
      | none => exact isQueryBoundP_pure _ _ _
      | some result => exact ih result.1 (by simpa [hp] using h.2 result.1) result.2

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} {codec : Codec protocol U}

private def WordKeys {α : Type} (p : Run StmtIn U δ codec α)
    (keys : List (challengeWordSpec StmtIn U δ codec).Domain) : Prop :=
  ∀ state answer next log,
    (some (answer, next), log) ∈ support ((p.run state).run).withQueryLog →
      log.fst.map Sigma.fst = keys

private theorem WordKeys.bind {α β : Type} {p : Run StmtIn U δ codec α}
    {next : α → Run StmtIn U δ codec β}
    {ks ls : List (challengeWordSpec StmtIn U δ codec).Domain}
    (h : WordKeys p ks) (hn : ∀ a, WordKeys (next a) ls) :
    WordKeys (p >>= next) (ks ++ ls) := by
  intro state answer final log hr
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM,
    withQueryLog_bind, mem_support_bind_iff] at hr
  obtain ⟨r, hr, hr'⟩ := hr
  simp only [_root_.support_map, Set.mem_image] at hr'
  obtain ⟨s, hs, heq⟩ := hr'
  have hval : s.1 = some (answer, final) := congrArg Prod.fst heq
  have hlog : r.2 ++ s.2 = log := congrArg Prod.snd heq
  cases heqr : r.1 with
  | none =>
    simp only [heqr, Option.elim_none, withQueryLog_pure, mem_support_pure_iff] at hs
    simp [hs] at hval
  | some x =>
    simp only [heqr, Option.elim_some] at hs
    rw [← hlog, QueryLog.fst_append, List.map_append]
    have hp := h state x.1 x.2 r.2 (by simpa only [← heqr] using hr)
    have ht := hn x.1 x.2 answer final s.2 (by simpa only [← hval] using hs)
    rw [hp, ht]


private def WordBound {α : Type} (program : Run StmtIn U δ codec α) (bound : Nat) : Prop :=
  ∀ state, IsQueryBoundP ((program.run state).run) (fun q => q.isLeft = true) bound

private theorem WordBound.pure {α : Type} (a : α) {bound : Nat} :
    WordBound (pure a : Run StmtIn U δ codec α) bound := by
  intro state
  simp [StateT.run_pure, OptionT.run_pure]

private theorem WordBound.bind {α β : Type} {program : Run StmtIn U δ codec α}
    {next : α → Run StmtIn U δ codec β} {n m : Nat}
    (h : WordBound program n) (hn : ∀ a, WordBound (next a) m) :
    WordBound (program >>= next) (n + m) := by
  intro state
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
  refine isQueryBoundP_bind (h state) ?_
  intro result _
  cases result with
  | none => exact isQueryBoundP_pure _ _ _
  | some result => exact hn result.1 result.2

private theorem WordBound.get :
    WordBound (get : Run StmtIn U δ codec (State StmtIn U)) 0 := by
  intro state
  change IsQueryBoundP (Pure.pure (some (state, state))) _ _
  simp

private theorem WordBound.set (state : State StmtIn U) :
    WordBound (set state : Run StmtIn U δ codec Unit) 0 := by
  intro old
  change IsQueryBoundP (Pure.pure (some ((), state))) _ _
  simp

private theorem WordBound.mono {α : Type} {program : Run StmtIn U δ codec α}
    {n m : Nat} (h : WordBound program n) (hnm : n ≤ m) : WordBound program m :=
  fun state => (h state).mono hnm

private theorem WordBound.failure {α : Type} {n : Nat} :
    WordBound (abort codec : Run StmtIn U δ codec α) n := by
  intro state
  change IsQueryBoundP (Pure.pure none : Source StmtIn U δ codec (Option (α × State StmtIn U)))
    (fun q => q.isLeft = true) n
  exact isQueryBoundP_pure _ _ _

private theorem WordBound.wordQuery
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :
    WordBound (StateT.lift (OptionT.lift
      (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inl key))) :
        Run StmtIn U δ codec _) 1 := by
  intro state
  simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    bind_assoc, Option.elimM, LawfulMonad.pure_bind]
  exact isQueryBoundP_bind (n := 1) (m := 0)
    ((isQueryBoundP_query_iff _ _ _).mpr (by simp)) fun _ _ => isQueryBoundP_pure _ _ _

variable [∀ n, SampleableType (Vector U n)]

private theorem WordBound.sample (n : Nat) :
    WordBound (sample (StmtIn := StmtIn) (δ := δ) codec n) 0 := by
  intro state
  have h : ∀ {α : Type} (p : ProbComp α),
      IsQueryBoundP (liftComp p (challengeWordSpec StmtIn U δ codec + unifSpec))
        (fun q => q.isLeft = true) 0 := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q next ih =>
      rw [liftComp_bind]
      refine isQueryBoundP_bind_zero _ _ ?_ ih
      change IsQueryBoundP (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
        (.inr q))
        (fun t : (challengeWordSpec StmtIn U δ codec + unifSpec).Domain => t.isLeft = true) 0
      simp
  change IsQueryBoundP ((StateT.lift (OptionT.lift
    (liftComp ($ᵗ (Vector U n)) (challengeWordSpec StmtIn U δ codec + unifSpec)))).run state).run
      (fun q => q.isLeft = true) 0
  simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    bind_assoc, Option.elimM, LawfulMonad.pure_bind]
  exact isQueryBoundP_bind_zero _ _ (h ($ᵗ (Vector U n))) fun _ =>
    isQueryBoundP_pure _ _ _

private theorem WordBound.rateBlocks (count : Nat) (units : List U) :
    WordBound (D2SQuery.rateBlocks (StmtIn := StmtIn) (δ := δ) codec count units) 0 := by
  induction count generalizing units with
  | zero => exact WordBound.pure _
  | succ count ih =>
    dsimp only [D2SQuery.rateBlocks]
    refine WordBound.bind (n := 0) (m := 0) (WordBound.sample _) fun pad => ?_
    exact WordBound.bind (n := 0) (m := 0) (ih _) fun tail => WordBound.pure _

private theorem WordBound.consumeTail (input : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U))) :
    WordBound (D2SQuery.consumeTail (StmtIn := StmtIn) (δ := δ) codec input tail rest) 0 := by
  unfold D2SQuery.consumeTail
  refine WordBound.bind (n := 0) (m := 0)
    (WordBound.get (codec := codec) (δ := δ)) fun state => ?_
  exact
    WordBound.bind (n := 0) (m := 0) (WordBound.sample (codec := codec) (δ := δ) _) fun capacity =>
      WordBound.bind (n := 0) (m := 0) (WordBound.set (codec := codec) (δ := δ) _) fun
        _ => WordBound.pure _

variable [DecidableEq StmtIn] [DecidableEq U]

private theorem WordBound.hash (stmt : StmtIn) :
    WordBound (D2SQuery.hash (δ := δ) codec stmt) 0 := by
  unfold D2SQuery.hash
  refine WordBound.bind (n := 0) (m := 0)
    (WordBound.get (codec := codec) (δ := δ)) fun state => ?_
  cases TraceTableOps.inlu state.index.h stmt with
  | none =>
    exact WordBound.bind (n := 0) (m := 0) (WordBound.sample _) fun capacity =>
      WordBound.bind (n := 0) (m := 0) (WordBound.set _) fun _ => WordBound.pure _
  | some value =>
    exact WordBound.bind (n := 0) (m := 0) (WordBound.pure value) fun capacity =>
      WordBound.bind (n := 0) (m := 0) (WordBound.set _) fun _ => WordBound.pure _

private theorem WordBound.inverse (output : CanonicalSpongeState U) :
    WordBound (D2SQuery.inverse (StmtIn := StmtIn) (δ := δ) codec output) 0 := by
  unfold D2SQuery.inverse
  refine WordBound.bind (n := 0) (m := 0)
    (WordBound.get (codec := codec) (δ := δ)) fun state => ?_
  cases TraceTableOps.outlu state.index.p output with
  | none =>
    exact WordBound.bind (n := 0) (m := 0) (WordBound.sample _) fun input =>
      WordBound.bind (n := 0) (m := 0) (WordBound.set _) fun _ => WordBound.pure _
  | some value =>
    exact WordBound.bind (n := 0) (m := 0) (WordBound.pure value) fun input =>
      WordBound.bind (n := 0) (m := 0) (WordBound.set _) fun _ => WordBound.pure _

private theorem WordBound.ordinaryForward (input : CanonicalSpongeState U) :
    WordBound (D2SQuery.ordinaryForward (StmtIn := StmtIn) (δ := δ) codec input) 0 := by
  unfold D2SQuery.ordinaryForward
  refine WordBound.bind (n := 0) (m := 0)
    (WordBound.get (codec := codec) (δ := δ)) fun state => ?_
  cases TraceTableOps.inlu state.index.p input with
  | none =>
    exact WordBound.bind (n := 0) (m := 0) (WordBound.sample _) fun output =>
      WordBound.bind (n := 0) (m := 0) (WordBound.set _) fun _ => WordBound.pure _
  | some value =>
    exact WordBound.bind (n := 0) (m := 0) (WordBound.pure value) fun output =>
      WordBound.bind (n := 0) (m := 0) (WordBound.set _) fun _ => WordBound.pure _



private theorem WordBound.programForward (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) :
    WordBound (D2SQuery.programForward codec input key) 1 := by
  unfold D2SQuery.programForward
  refine WordBound.bind (n := 1) (m := 0) (WordBound.wordQuery _) fun answer => ?_
  rcases answer with ⟨message, word⟩
  refine WordBound.bind (n := 0) (m := 0)
    (WordBound.get (codec := codec) (δ := δ)) fun state => ?_
  cases TraceTableOps.inlu state.index.p input with
  | some output =>
    exact WordBound.bind (n := 0) (m := 0)
      (WordBound.set (codec := codec) (δ := δ) _) fun _ => WordBound.pure _
  | none =>
    refine WordBound.bind (n := 0) (m := 0) (WordBound.rateBlocks _ _) fun blocks => ?_
    cases blocks with
    | nil => exact WordBound.failure
    | cons rate rest =>
      exact WordBound.bind (n := 0) (m := 0) (WordBound.sample (codec := codec) (δ := δ) _) fun
        capacity =>
        WordBound.bind (n := 0) (m := 0) (WordBound.set (codec := codec) (δ := δ) _) fun
          _ => WordBound.pure _

private theorem WordBound.forward (input : CanonicalSpongeState U) :
    WordBound (D2SQuery.forward (StmtIn := StmtIn) (δ := δ) codec input) 1 := by
  unfold D2SQuery.forward
  refine WordBound.bind (n := 0) (m := 1)
    (WordBound.get (codec := codec) (δ := δ)) fun state => ?_
  cases popRateOnlyTailByInput state.pending input with
  | some pair =>
    exact (WordBound.consumeTail (codec := codec) (δ := δ) _ _ _).mono (m := 1) (by decide)
  | none =>
    cases backtrackSqueezeKey (δ := δ) codec state.table input with
    | err => exact WordBound.failure
    | noResult =>
      exact (WordBound.ordinaryForward (codec := codec) (δ := δ) _).mono (m := 1) (by decide)
    | some key =>
      dsimp only
      split
      · exact WordBound.programForward (codec := codec) (δ := δ) input key
      · exact (WordBound.ordinaryForward (codec := codec) (δ := δ) _).mono (m := 1) (by decide)

/-- Each public sponge query makes at most one source verifier-message query on every branch. -/
theorem impl_isQueryBound
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U) :
    IsQueryBoundP (((impl (δ := δ) codec q).run state).run) (fun q => q.isLeft = true) 1 := by
  rcases q with stmt | input | output
  · exact (WordBound.hash (codec := codec) (δ := δ) stmt).mono (m := 1) (by decide) state
  · exact WordBound.forward (codec := codec) (δ := δ) input state
  · exact (WordBound.inverse (codec := codec) (δ := δ) output).mono (m := 1) (by decide) state

/-- Count queries to the source oracle in `unifSpec + (ambient + source)`. -/
def queryCounts {ι κ : Type} : ℕ ⊕ (ι ⊕ κ) → Prop
  | .inr (.inr _) => True
  | _ => False

instance {ι κ : Type} : DecidablePred (queryCounts (ι := ι) (κ := κ)) :=
  fun q => match q with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue True.intro

/-- Count queries to the source oracle together with ambient queries satisfying `ambientCounts`. -/
def queryCountsWith {ι κ : Type} (ambientCounts : ι → Prop) : ℕ ⊕ (ι ⊕ κ) → Prop
  | .inl _ => False
  | .inr (.inl q) => ambientCounts q
  | .inr (.inr _) => True

instance {ι κ : Type} (ambientCounts : ι → Prop) [DecidablePred ambientCounts] :
    DecidablePred (queryCountsWith (ι := ι) (κ := κ) ambientCounts) :=
  fun q => match q with
  | .inl _ => isFalse id
  | .inr (.inl q) => inferInstanceAs (Decidable (ambientCounts q))
  | .inr (.inr _) => isTrue True.intro

/-- Resuming the partial wrapper from a prior phase preserves the query budget of the
new phase, including runs that abort. -/
theorem partialHandler_run_isQueryBound {ι α : Type} {ambient : OracleSpec ι}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {n : Nat} (h : IsQueryBoundP program queryCounts n) (state : State StmtIn U) :
    IsQueryBoundP ((simulateQ (partialHandler (δ := δ) codec) program).run state).run queryCounts
      n := by
  apply bound_simulateQ_optionState _ _ h
  rintro (coin | ambientQuery | spongeQuery) state
  · simp [partialHandler, queryCounts, StateT.run_lift, OptionT.run_lift]
  · simp [partialHandler, queryCounts, StateT.run_lift, OptionT.run_lift]
  · change IsQueryBoundP (simulateQ _ (((impl (δ := δ) codec spongeQuery).run state).run)) _ 1
    have hstep := impl_isQueryBound (codec := codec) (δ := δ) spongeQuery state
    simpa only [Nat.mul_one] using hstep.simulateQ_of_step_le (cost := 1)
      (fun t ht => by
        cases t with
        | inl key => simp [queryCounts]
        | inr coin => simp at ht)
      (fun t ht => by
        cases t with
        | inl key => simp at ht
        | inr coin => simp [queryCounts])

/-- The complete D2S wrapper preserves the worst-case public query budget, including branches
that abort. Private coins and ambient queries are not counted. -/
theorem transform_isQueryBound {ι α : Type} {ambient : OracleSpec ι}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {n : Nat} (h : IsQueryBoundP program queryCounts n) :
    IsQueryBoundP (transform (δ := δ) codec program).run queryCounts n := by
  unfold transform
  simp only [OptionT.run_map]
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  exact partialHandler_run_isQueryBound (δ := δ) (codec := codec) program h {}

omit [∀ n, SampleableType (Vector U n)] [DecidableEq StmtIn] [DecidableEq U] in
private theorem WordKeys.of_bound_zero {α : Type} {p : Run StmtIn U δ codec α}
    (h : WordBound p 0) : WordKeys p [] := by
  intro state answer next log hr
  rw [source_log_empty_of_bound_zero _ (h state) _ hr]
  rfl

omit [∀ n, SampleableType (Vector U n)] [DecidableEq StmtIn] [DecidableEq U] in
private theorem WordKeys.wordQuery
    (key : (challengeWordSpec StmtIn U δ codec).Domain) :
    WordKeys (StateT.lift (OptionT.lift
      (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inl key))) :
        Run StmtIn U δ codec _) [key] := by
  intro state answer next log hr
  change (some (answer, next), log) ∈ support
    ((query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inl key) >>= fun v =>
      Pure.pure (some (v, state))) : Source StmtIn U δ codec _).withQueryLog at hr
  have hq : (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inl key) :
      Source StmtIn U δ codec _).withQueryLog =
      (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inl key) >>= fun v =>
        Pure.pure (v, [⟨.inl key, v⟩])) := by
    simp [withQueryLog]
  rw [withQueryLog_bind, hq] at hr
  simp only [bind_assoc, LawfulMonad.pure_bind, withQueryLog_pure, LawfulApplicative.map_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hr
  obtain ⟨value, _, heq⟩ := hr
  have hlog := congrArg Prod.snd heq
  simp only [Prod.map_apply, id_eq, List.append_nil] at hlog
  rw [hlog]
  rfl

private theorem WordKeys.programForward (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) :
    WordKeys (D2SQuery.programForward codec input key) [(key.stmt, key.salt, key.node)] := by
  unfold D2SQuery.programForward
  refine WordKeys.bind (ls := []) (WordKeys.wordQuery _) ?_
  rintro ⟨message, word⟩
  apply WordKeys.of_bound_zero
  refine WordBound.bind (n := 0) (m := 0)
    (WordBound.get (codec := codec) (δ := δ)) fun state => ?_
  cases TraceTableOps.inlu state.index.p input with
  | some output =>
    exact WordBound.bind (n := 0) (m := 0)
      (WordBound.set (codec := codec) (δ := δ) _) fun _ => WordBound.pure _
  | none =>
    refine WordBound.bind (n := 0) (m := 0) (WordBound.rateBlocks _ _) fun blocks => ?_
    cases blocks with
    | nil => exact WordBound.failure
    | cons rate rest =>
      exact WordBound.bind (n := 0) (m := 0) (WordBound.sample (codec := codec) (δ := δ) _) fun
        capacity =>
        WordBound.bind (n := 0) (m := 0) (WordBound.set (codec := codec) (δ := δ) _) fun
          _ => WordBound.pure _

/-- A successful query emits exactly the source keys selected by its pending-cache and
BackTrack branches. In particular, a repeated first-block query is retained. -/
theorem impl_queryKeys
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U)
    (answer : (duplexSpongeOracle StmtIn U).Range q) (next : State StmtIn U)
    (log : (challengeWordSpec StmtIn U δ codec + unifSpec).QueryLog)
    (h : (some (answer, next), log) ∈ support (((impl codec q).run state).run).withQueryLog) :
    log.fst.map Sigma.fst = match (generalizing := false) q with
      | .inr (.inl input) =>
        match popRateOnlyTailByInput state.pending input with
        | some _ => []
        | none => match backtrackSqueezeKey (δ := δ) codec state.table input with
          | .some key => if key.block = 0 then [(key.stmt, key.salt, key.node)] else []
          | _ => []
      | _ => [] := by
  rcases q with stmt | input | output
  · exact WordKeys.of_bound_zero (WordBound.hash stmt) state answer next log h
  · change (some (answer, next), log) ∈ support
      (((forward (δ := δ) codec input).run state).run).withQueryLog at h
    simp only [forward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind] at h
    cases hpop : popRateOnlyTailByInput state.pending input with
    | some pair =>
      rcases pair with ⟨tail, rest⟩
      simp only [hpop] at h ⊢
      exact WordKeys.of_bound_zero (WordBound.consumeTail input tail rest)
        state answer next log h
    | none =>
      simp only [hpop] at h ⊢
      cases hkey : backtrackSqueezeKey (δ := δ) codec state.table input with
      | err => simp [hkey, abort] at h
      | noResult =>
        simp only [hkey] at h ⊢
        exact WordKeys.of_bound_zero (WordBound.ordinaryForward input) state answer next log h
      | some key =>
        by_cases hb : key.block = 0
        · simp only [hkey, hb, ite_true] at h ⊢
          exact WordKeys.programForward input key state answer next log h
        · simp only [hkey, hb, ite_false] at h ⊢
          exact WordKeys.of_bound_zero (WordBound.ordinaryForward input) state answer next log h
  · exact WordKeys.of_bound_zero (WordBound.inverse output) state answer next log h

/-- Every successful native query prepends exactly its own occurrence, even on a cache hit. -/
theorem impl_occurrence (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : State StmtIn U) (answer : (duplexSpongeOracle StmtIn U).Range q)
    (next : State StmtIn U)
    (h : some (answer, next) ∈ support (((impl (δ := δ) codec q).run state).run)) :
    next.table = SpongeTableEntry.ofQuery q answer :: state.table := by
  rcases q with stmt | input | output
  · obtain ⟨capacity, heq, _⟩ := hash_support codec stmt state h
    cases Option.some.inj heq
    rfl
  · change some (answer, next) ∈ support (((forward (δ := δ) codec input).run state).run) at h
    simp only [forward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind] at h
    cases hpop : popRateOnlyTailByInput state.pending input with
    | some pair =>
      rcases pair with ⟨tail, rest⟩
      simp only [hpop] at h
      obtain ⟨capacity, heq⟩ := consumeTail_support codec input tail rest state h
      cases Option.some.inj heq
      rfl
    | none =>
      simp only [hpop] at h
      cases hkey : backtrackSqueezeKey (δ := δ) codec state.table input with
      | err => simp [hkey, abort] at h
      | noResult =>
        simp only [hkey] at h
        obtain ⟨output, heq, _⟩ := ordinaryForward_support codec input state h
        cases Option.some.inj heq
        rfl
      | some key =>
        by_cases hb : key.block = 0
        · simp only [hkey, hb, ite_true] at h
          rcases programForward_support codec input key state h with
            ⟨_, rfl⟩ | ⟨_, word, rate, blocks, capacity, _, _, rfl, rfl⟩ <;> rfl
        · simp only [hkey, hb, ite_false] at h
          obtain ⟨output, heq, _⟩ := ordinaryForward_support codec input state h
          cases Option.some.inj heq
          rfl
  · obtain ⟨input, heq, _⟩ := inverse_support codec output state h
    cases Option.some.inj heq
    rfl


end QueryBudget

/-! ## Completing aborts for total adversaries -/

section TotalAdversary

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-- State of the total adversary adapter. After an abort it never re-enters the D2S wrapper. -/
structure TotalState (StmtIn U : Type) [SpongeSize U] [SpongeUnit U] where
  /-- The last wrapper state before an abort. -/
  wrapper : State StmtIn U := {}
  /-- Whether the partial wrapper has aborted. -/
  aborted : Bool := false

variable [∀ n, SampleableType (Vector U n)]

/-- Sample an answer using only private coins after the partial wrapper aborts. -/
def fallback (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U) (Source StmtIn U δ codec) where
  toFun
  | .inl _ => liftComp ($ᵗ (Vector U (SpongeSize.C U))) _
  | .inr (.inl _) => liftComp ($ᵗ (Vector U (SpongeSize.N U))) _
  | .inr (.inr _) => liftComp ($ᵗ (Vector U (SpongeSize.N U))) _

variable [DecidableEq StmtIn] [DecidableEq U]

/-- Run the partial wrapper until its first abort, then answer all further sponge queries from
private coins. The original adversary continues and produces its own output; this does not select
a fallback statement or proof by an existence test. -/
def totalImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (TotalState StmtIn U) (Source StmtIn U δ codec)) where
  toFun q := StateT.mk fun state => do
    if state.aborted then
      let answer ← fallback codec q
      pure (answer, state)
    else
      match ← ((impl codec q).run state.wrapper).run with
      | some (answer, wrapper) => pure (answer, { wrapper, aborted := false })
      | none =>
        let answer ← fallback codec q
        pure (answer, { state with aborted := true })

/-- A total oracle program using the D2S wrapper and its concrete post-abort continuation.
Ambient queries still pass through. Successful wrapper executions are unchanged. -/
def transformTotal {ι : Type} {ambient : OracleSpec ι} {α : Type}
    (codec : Codec protocol U)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) α := do
  let source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
    ⟨fun
      | .inl key => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inr (.inr key))
      | .inr n => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inl n)⟩
  let handler : QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (TotalState StmtIn U)
        (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))) :=
    ⟨fun
      | .inl n => StateT.lift <|
        (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) (.inl n))
      | .inr (.inl q) => StateT.lift <|
        (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inr (.inl q)))
      | .inr (.inr q) => StateT.mk fun state =>
        simulateQ source ((totalImpl codec q).run state)⟩
  Prod.fst <$> (simulateQ handler program).run {}

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] in
private theorem fallback_isQueryBound (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    IsQueryBoundP (fallback (δ := δ) codec q) (fun q => q.isLeft = true) 0 := by
  have h : ∀ {α : Type} (p : ProbComp α),
      IsQueryBoundP (liftComp p (challengeWordSpec StmtIn U δ codec + unifSpec))
        (fun q => q.isLeft = true) 0 := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q next ih =>
      rw [liftComp_bind]
      refine isQueryBoundP_bind_zero _ _ ?_ ih
      change IsQueryBoundP (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
        (.inr q))
        (fun t : (challengeWordSpec StmtIn U δ codec + unifSpec).Domain => t.isLeft = true) 0
      simp
  rcases q with stmt | input | output <;> exact h _

/-- Completing an abort with private randomness adds no source query to the step budget. -/
theorem totalImpl_isQueryBound (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : TotalState StmtIn U) :
    IsQueryBoundP ((totalImpl (δ := δ) codec q).run state) (fun q => q.isLeft = true) 1 := by
  unfold totalImpl
  dsimp only [StateT.run, StateT.mk]
  split
  · exact (isQueryBoundP_bind_zero _ _ (fallback_isQueryBound codec q) fun _ =>
      isQueryBoundP_pure _ _ _).mono (by decide)
  · refine isQueryBoundP_bind (n := 1) (m := 0) (impl_isQueryBound q state.wrapper) ?_
    intro result _
    cases result with
    | some pair => exact isQueryBoundP_pure _ _ _
    | none => exact isQueryBoundP_bind_zero _ _ (fallback_isQueryBound codec q) fun _ =>
        isQueryBoundP_pure _ _ _

/-- The total adapter preserves the budget counting source and selected ambient queries,
including post-abort paths. -/
theorem transformTotal_isQueryBound_withAmbient {ι α : Type} {ambient : OracleSpec ι}
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (codec : Codec protocol U)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {n : Nat} (h : IsQueryBoundP program (queryCountsWith ambientCounts) n) :
    IsQueryBoundP (transformTotal (δ := δ) codec program)
      (queryCountsWith ambientCounts) n := by
  unfold transformTotal
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  refine h.simulateQ_run_StateT_of_step (fun t state => ?_) ({} : TotalState StmtIn U)
  rcases t with coin | ambientQuery | spongeQuery
  · simp [queryCountsWith, StateT.run_lift]
  · by_cases hc : ambientCounts ambientQuery <;>
      simp [queryCountsWith, hc, StateT.run_lift]
  · change IsQueryBoundP (simulateQ _ ((totalImpl (δ := δ) codec spongeQuery).run state)) _ 1
    simpa only [Nat.mul_one] using
      (totalImpl_isQueryBound codec spongeQuery state).simulateQ_of_step_le
      (cost := 1)
      (fun t ht => by
        cases t with
        | inl key => simp [queryCountsWith]
        | inr coin => simp at ht)
      (fun t ht => by
        cases t with
        | inl key => simp at ht
        | inr coin => simp [queryCountsWith])

/-- The total adapter preserves the original sponge-query budget, including post-abort paths. -/
theorem transformTotal_isQueryBound {ι α : Type} {ambient : OracleSpec ι}
    (codec : Codec protocol U)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {n : Nat} (h : IsQueryBoundP program queryCounts n) :
    IsQueryBoundP (transformTotal (δ := δ) codec program) queryCounts n :=
  (isQueryBoundP_congr_pred (by rintro (_ | _ | _) <;> rfl)).mpr
    (transformTotal_isQueryBound_withAmbient (fun _ => False) codec program
      ((isQueryBoundP_congr_pred (by rintro (_ | _ | _) <;> rfl)).mp h))


end TotalAdversary

end Interactive.DuplexSponge.D2SQuery
