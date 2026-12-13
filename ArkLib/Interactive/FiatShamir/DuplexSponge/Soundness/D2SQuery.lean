/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SSimulator
public import ArkLib.Security.DuplexSponge.Lookahead
public import ArkLib.Security.DuplexSponge.RateOnlyCache

/-!
# The duplex-to-standard oracle wrapper

**[CO25, §5.4]** `D2SQuery` answers hash and permutation queries while querying an encoded
verifier-message oracle at boundaries recovered by BackTrack. Its pending cache contains rate
blocks only: each capacity is sampled when the corresponding forward query arrives.

A cached rate tail takes precedence over BackTrack. Otherwise a conflicting backward chain aborts;
a parseable first squeeze input queries the verifier-message oracle even when its permutation
answer is already recorded. This preserves repeated source-query occurrences for trace translation.

## Main definitions

* `D2SQuery.State` records public queries and the pending rate tails.
* `D2SQuery.impl` is the concrete oracle wrapper, with explicit failure on a BackTrack error.
* `D2SQuery.transform` runs an arbitrary oracle program through this wrapper, preserving its output.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage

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
    | [] => failure
    | rate :: rest =>
      let capacity ← sample codec (SpongeSize.C U)
      let output := d2sSynthesisState rate capacity
      let pending : List (RateOnlyCacheEntry (U := U)) := match RateOnlyTail.ofBlocks? rest with
        | none => state.pending
        | some tail => state.pending ++ [⟨output, tail⟩]
      set { state with table := .forward input output :: state.table, pending }
      pure output

/-- **[CO25, §5.4, Item 4]** Consume scheduled rate tails first. On a cache miss, BackTrack
recovers the first permutation input of a verifier message, or directs an ordinary lookup.
A conflicting backward chain aborts. -/
def forward (codec : Codec protocol U)
    (input : CanonicalSpongeState U) : Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  match popRateOnlyTailByInput state.pending input with
  | some (tail, rest) => consumeTail codec input tail rest
  | none =>
    match backtrackSqueezeKey (δ := δ) codec state.table input with
    | .err => failure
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

/-- Run an oracle program through `D2SQuery`; private and ambient queries pass through unchanged.
This is the oracle-substitution part of `D2SAlgo`, before interpreting source verifier messages
through the canonical FS oracle and its decoder-fiber sampler. -/
def transform {ι : Type} {ambient : OracleSpec ι} {α : Type}
    (codec : Codec protocol U)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OptionT (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) α := do
  let source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
    ⟨fun
      | .inl key => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inr (.inr key))
      | .inr n => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inl n)⟩
  let handler : QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (State StmtIn U)
        (OptionT (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))))) :=
    ⟨fun
      | .inl n => StateT.lift <| OptionT.lift <|
        (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inl n))
      | .inr (.inl q) => StateT.lift <| OptionT.lift <|
        (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inr (.inl q)))
      | .inr (.inr q) => StateT.mk fun state =>
        OptionT.mk (simulateQ source (((impl codec q).run state).run))⟩
  Prod.fst <$> (simulateQ handler program).run {}

end Interactive.DuplexSponge.D2SQuery
