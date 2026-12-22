/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunTrace
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeDirect

/-!
# Lazy block-by-block wrapper for run-packed protocols

Executes `backtrackSqueezeKey` on the internal run-packed codec `packCodec protocol codec` while
querying the *original* `challengeWordSpec StmtIn U δ codec` lazily, one rate block at a time.

For every block `b` of a packed challenge node `q`, `blockEntries codec q b` contains only the
original positive-length challenge nodes whose start offset lies in `[b * R, (b + 1) * R)`.
Therefore:

* each forward sponge query issues at most `min (SpongeSize.R U) k` queries to the original word
  oracle under `Codec.HasMaxPosRunLen protocol codec k` (and `0` for hash, inverse, ordinary
  forward, and repeat `b > 0` queries);
* `lazyPackD2SProver` makes at most `max 1 (min (SpongeSize.R U) k) * Q` keyed queries to the
  original salted Fiat–Shamir oracle (exactly `Q` when `k ≤ 1`);
* the decoder-bias charge of `lazyPackTransformTotal` on the original `bias : Codec.PathBias` is
  at most `(min (SpongeSize.R U) k * Q) * bias.max`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.LazyRun

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage TraceTransform D2SQuery
open scoped NNReal ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Lazy wrapper state and implementation -/

/-- A deferred rate tail of a packed challenge run, retaining only already-sampled leftover
units from earlier blocks. Entries for subsequent blocks are queried via `blockEntries`. -/
structure LazyTailEntry (StmtIn U : Type) [SpongeSize U] [SpongeUnit U]
    (δ : Nat) {protocol : ProtocolSpec} (codec : Codec protocol U) where
  output : CanonicalSpongeState U
  stmt : StmtIn
  salt : Vector U δ
  packNode : ChallengeNode plainRoles (packSpec protocol codec)
  block : Nat
  carry : List U

/-- State of the lazy run wrapper: the newest-first sponge table and deferred tails. -/
structure LazyState (StmtIn U : Type) [SpongeSize U] [SpongeUnit U]
    (δ : Nat) {protocol : ProtocolSpec} (codec : Codec protocol U) where
  table : SpongeTable StmtIn U := []
  pending : List (LazyTailEntry StmtIn U δ codec) := []

/-- The conflict-aware hash and permutation index of recorded occurrences. -/
def LazyState.index [DecidableEq StmtIn] [DecidableEq U] {codec : Codec protocol U}
    (state : LazyState StmtIn U δ codec) :
    ListBacked.DefaultTraceDelta StmtIn U :=
  ListBacked.DefaultTraceDelta.ofQueryLog state.table.toQueryLog

/-- Pop the first pending lazy tail whose input key matches `input`. -/
def popLazyTailByInput [DecidableEq U] {codec : Codec protocol U} :
    List (LazyTailEntry StmtIn U δ codec) → CanonicalSpongeState U →
      Option (LazyTailEntry StmtIn U δ codec × List (LazyTailEntry StmtIn U δ codec))
  | [], _ => none
  | entry :: rest, input =>
      if entry.output = input then some (entry, rest)
      else (popLazyTailByInput rest input).map fun (hit, tail) => (hit, entry :: tail)

/-- Source oracle of the lazy wrapper: the original challenge-word oracle and private coins. -/
abbrev OGSource (StmtIn U : Type) (δ : Nat) {protocol : ProtocolSpec} (codec : Codec protocol U) :=
  OracleComp (challengeWordSpec StmtIn U δ codec + unifSpec)

/-- Mutable lazy state with explicit abort on BackTrack conflicts. -/
abbrev Run (StmtIn U : Type) [SpongeSize U] [SpongeUnit U] (δ : Nat)
    {protocol : ProtocolSpec} (codec : Codec protocol U) :=
  StateT (LazyState StmtIn U δ codec) (OptionT (OGSource StmtIn U δ codec))

/-- Abort the lazy wrapper. -/
def abort {α : Type} (codec : Codec protocol U) : Run StmtIn U δ codec α :=
  StateT.mk fun _ => OptionT.mk (pure none)

variable [∀ n, SampleableType (Vector U n)]

/-- Sample a uniform vector through private coins. -/
def sample (codec : Codec protocol U) (length : Nat) : Run StmtIn U δ codec (Vector U length) :=
  liftM (liftComp ($ᵗ (Vector U length)) (challengeWordSpec StmtIn U δ codec + unifSpec))

/-- Query the original word oracle for each entry in ascending offset order, concatenating the
encoded units. -/
def queryBlockEntries (codec : Codec protocol U) (stmt : StmtIn) (salt : Vector U δ) :
    List (RunEntry codec) → Run StmtIn U δ codec (List U)
  | [] => pure []
  | e :: rest => do
      let (_, word) ← StateT.lift <| OptionT.lift <|
        query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inl (stmt, salt, e.node))
      let tail ← queryBlockEntries codec stmt salt rest
      pure (word.toList ++ tail)

/-- Build one rate block from `carry ++ queried`, sampling uniform padding if shorter than `R`
and a fresh capacity, and push the next block tail when `(block + 1) * R < totalLen`. -/
def emitLazyBlock (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (block : Nat) (carry : List U)
    (pendingBase : List (LazyTailEntry StmtIn U δ codec)) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  let queried ← queryBlockEntries codec stmt salt (blockEntries codec packNode block)
  let buf := carry ++ queried
  let head := buf.take (SpongeSize.R U)
  let pad ← sample codec (SpongeSize.R U - head.length)
  have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
    have hle := List.length_take_le (SpongeSize.R U) buf
    simp only [List.length_append, Vector.length_toList]
    exact Nat.add_sub_of_le hle
  let rate : Vector U (SpongeSize.R U) := ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
  let cap ← sample codec (SpongeSize.C U)
  let output := d2sSynthesisState rate cap
  let totalLen := (packCodec protocol codec).challengeSize packNode
  let pending :=
    if (block + 1) * SpongeSize.R U < totalLen then
      let entry : LazyTailEntry StmtIn U δ codec :=
        ⟨output, stmt, salt, packNode, block + 1, buf.drop (SpongeSize.R U)⟩
      if block = 0 then pendingBase ++ [entry] else entry :: pendingBase
    else pendingBase
  set ({ table := .forward input output :: state.table, pending } :
    LazyState StmtIn U δ codec)
  pure output

variable [DecidableEq StmtIn] [DecidableEq U]

/-- Hash lookup or fresh uniform capacity. -/
def hash (codec : Codec protocol U) (stmt : StmtIn) :
    Run StmtIn U δ codec (Vector U (SpongeSize.C U)) := do
  let state ← get
  let cap ← match TraceTableOps.inlu state.index.h stmt with
    | some cap => pure cap
    | none => sample codec (SpongeSize.C U)
  set { state with table := .hash stmt cap :: state.table }
  pure cap

/-- Inverse lookup or fresh uniform input. -/
def inverse (codec : Codec protocol U) (output : CanonicalSpongeState U) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  let input ← match TraceTableOps.outlu state.index.p output with
    | some input => pure input
    | none => sample codec (SpongeSize.N U)
  set { state with table := .inverse input output :: state.table }
  pure input

/-- Ordinary forward lookup or fresh full state. -/
def ordinaryForward (codec : Codec protocol U) (input : CanonicalSpongeState U) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  let output ← match TraceTableOps.inlu state.index.p input with
    | some output => pure output
    | none => sample codec (SpongeSize.N U)
  set { state with table := .forward input output :: state.table }
  pure output

/-- Lazy forward handler: pops deferred tails first, otherwise runs `backtrackSqueezeKey` on
`packCodec protocol codec`. At `block = 0` it queries `blockEntries codec key.node 0` even on a
cache hit (matching `d2sTraceRun`). -/
def forward (codec : Codec protocol U) (input : CanonicalSpongeState U) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  match popLazyTailByInput state.pending input with
  | some (tail, rest) =>
      emitLazyBlock codec input tail.stmt tail.salt tail.packNode tail.block tail.carry rest
  | none =>
      match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) state.table input with
      | .err => abort codec
      | .noResult => ordinaryForward codec input
      | .some key =>
          if key.block = 0 then
            match TraceTableOps.inlu state.index.p input with
            | some output =>
                let _ ← queryBlockEntries codec key.stmt key.salt (blockEntries codec key.node 0)
                set { state with table := .forward input output :: state.table }
                pure output
            | none =>
                emitLazyBlock codec input key.stmt key.salt key.node 0 [] state.pending
          else ordinaryForward codec input

/-- Partial lazy duplex-sponge oracle implementation. -/
def impl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U) (Run StmtIn U δ codec) where
  toFun
  | .inl stmt => hash codec stmt
  | .inr (.inl input) => forward codec input
  | .inr (.inr output) => inverse codec output

/-- State of the total lazy adversary adapter. -/
structure LazyTotalState (StmtIn U : Type) [SpongeSize U] [SpongeUnit U]
    (δ : Nat) {protocol : ProtocolSpec} (codec : Codec protocol U) where
  wrapper : LazyState StmtIn U δ codec := {}
  aborted : Bool := false

/-- Private-coin fallback after an abort. -/
def fallback (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U) (OGSource StmtIn U δ codec) where
  toFun
  | .inl _ => liftComp ($ᵗ (Vector U (SpongeSize.C U))) _
  | .inr (.inl _) => liftComp ($ᵗ (Vector U (SpongeSize.N U))) _
  | .inr (.inr _) => liftComp ($ᵗ (Vector U (SpongeSize.N U))) _

/-- Total lazy wrapper: answers from private coins after the first BackTrack conflict. -/
def totalImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec) (OGSource StmtIn U δ codec)) where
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

/-- Interpret a public program through `totalImpl`, keeping coins and ambient queries intact. -/
def transformTotal (codec : Codec protocol U) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) α :=
  let source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
    ⟨fun
      | .inl key => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inr (.inr key))
      | .inr n => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (.inl n)⟩
  let handler : QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (LazyTotalState StmtIn U δ codec)
        (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))) :=
    ⟨fun
      | .inl n => StateT.lift (query (spec := unifSpec +
          (ambient + challengeWordSpec StmtIn U δ codec)) (.inl n))
      | .inr (.inl q) => StateT.lift (query (spec := unifSpec +
          (ambient + challengeWordSpec StmtIn U δ codec)) (.inr (.inl q)))
      | .inr (.inr q) => StateT.mk fun state =>
          simulateQ source ((totalImpl codec q).run state)⟩
  Prod.fst <$> (simulateQ handler program).run {}

/-! ## Concrete lazy D2S prover and query bounds -/

section QueryBounds

private theorem isQueryBoundP_liftCoins {κ α : Type} {spec : OracleSpec κ} (p : ProbComp α) :
    IsQueryBoundP (liftComp p (spec + unifSpec)) (fun q => q.isLeft = true) 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih =>
    rw [liftComp_bind]
    refine isQueryBoundP_bind_zero _ _ ?_ ih
    change IsQueryBoundP (query (spec := spec + unifSpec) (.inr n))
      (fun t : (spec + unifSpec).Domain => t.isLeft = true) 0
    simp

omit [DecidableEq StmtIn] [DecidableEq U] in
private theorem sample_isQueryBound (codec : Codec protocol U) (n : Nat)
    (state : LazyState StmtIn U δ codec) :
    IsQueryBoundP (((sample (δ := δ) codec n).run state).run) (fun q => q.isLeft = true) 0 := by
  change IsQueryBoundP (((StateT.lift (OptionT.lift
    (liftComp ($ᵗ (Vector U n)) (challengeWordSpec StmtIn U δ codec + unifSpec)))).run
      state).run) _ 0
  simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    Option.elimM, Option.elim_some, bind_assoc, LawfulMonad.pure_bind]
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftCoins _) fun _ => isQueryBoundP_pure _ _ _

omit [(n : ℕ) → SampleableType (Vector U n)] [DecidableEq StmtIn] [DecidableEq U] in
private theorem queryBlockEntries_isQueryBound (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (entries : List (RunEntry codec))
    (state : LazyState StmtIn U δ codec) :
    IsQueryBoundP (((queryBlockEntries codec stmt salt entries).run state).run)
      (fun q => q.isLeft = true) entries.length := by
  induction entries generalizing state with
  | nil => simp [queryBlockEntries]
  | cons e rest ih =>
    simp only [queryBlockEntries, StateT.run_bind, StateT.run_lift, OptionT.run_bind,
      OptionT.run_lift, Option.elimM, Option.elim_some, bind_assoc, LawfulMonad.pure_bind,
      List.length_cons]
    rw [Nat.add_comm]
    refine isQueryBoundP_bind (n := 1) (m := rest.length)
      ((isQueryBoundP_query_iff (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
        (fun q => q.isLeft = true) _ _).mpr (by simp)) fun _ _ => ?_
    have hrest := ih state
    rw [show rest.length = rest.length + 0 by omega]
    refine isQueryBoundP_bind hrest fun res _ => ?_
    cases res with
    | none => simp
    | some _ => exact isQueryBoundP_pure _ _ _

omit [DecidableEq StmtIn] [DecidableEq U] in
private theorem emitLazyBlock_isQueryBound (codec : Codec protocol U) {k : Nat}
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (block : Nat) (carry : List U) (pendingBase : List (LazyTailEntry StmtIn U δ codec))
    (state : LazyState StmtIn U δ codec) :
    IsQueryBoundP (((emitLazyBlock codec input stmt salt packNode block carry pendingBase).run
        state).run) (fun q => q.isLeft = true) (min (SpongeSize.R U) k) := by
  simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, OptionT.run_bind, Option.elimM,
    LawfulMonad.pure_bind]
  have hq := (queryBlockEntries_isQueryBound codec stmt salt
    (blockEntries codec packNode block) state).mono
    (blockEntries_length_le codec hK packNode block)
  rw [show min (SpongeSize.R U) k = min (SpongeSize.R U) k + 0 by omega]
  refine isQueryBoundP_bind hq fun res _ => ?_
  cases res with
  | none => simp
  | some p =>
    simp only [Option.elim_some]
    refine isQueryBoundP_bind_zero _ _ (sample_isQueryBound codec _ p.2) fun r₁ => ?_
    cases r₁ with
    | none => simp
    | some p₁ =>
      simp only [Option.elim_some]
      refine isQueryBoundP_bind_zero _ _ (sample_isQueryBound codec _ p₁.2) fun r₂ => ?_
      cases r₂ <;> simp [StateT.run_pure, OptionT.run_pure]

/-- Under `HasMaxPosRunLen protocol codec k`, one lazy wrapper step makes at most
`min (SpongeSize.R U) k` queries to the original word oracle. -/
theorem impl_isQueryBound (codec : Codec protocol U) {k : Nat}
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : LazyState StmtIn U δ codec) :
    IsQueryBoundP (((impl codec q).run state).run) (fun t => t.isLeft = true)
      (min (SpongeSize.R U) k) := by
  rcases q with stmt | input | output
  · simp only [impl, hash, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
    cases TraceTableOps.inlu state.index.h stmt
    · simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
      refine (isQueryBoundP_bind_zero _ _ (sample_isQueryBound codec _ state) fun r => ?_).mono
        (Nat.zero_le _)
      cases r <;> simp [StateT.run_pure, OptionT.run_pure]
    · simp
  · simp only [impl, forward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
    cases hpop : popLazyTailByInput state.pending input with
    | some pair =>
      exact emitLazyBlock_isQueryBound codec hK input pair.1.stmt pair.1.salt pair.1.packNode
        pair.1.block pair.1.carry pair.2 state
    | none =>
      cases hkey : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) state.table input with
      | err => simp [abort]
      | noResult =>
        simp only [ordinaryForward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
        cases TraceTableOps.inlu state.index.p input
        · simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
          refine (isQueryBoundP_bind_zero _ _ (sample_isQueryBound codec _ state) fun r => ?_).mono
            (Nat.zero_le _)
          cases r <;> simp [StateT.run_pure, OptionT.run_pure]
        · simp
      | some key =>
        by_cases hb : key.block = 0
        · simp only [hb, ↓reduceIte]
          cases TraceTableOps.inlu state.index.p input
          · exact emitLazyBlock_isQueryBound codec hK input key.stmt key.salt key.node 0 []
              state.pending state
          · simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
            have hq := (queryBlockEntries_isQueryBound codec key.stmt key.salt
              (blockEntries codec key.node 0) state).mono
              (blockEntries_length_le codec hK key.node 0)
            rw [show min (SpongeSize.R U) k = min (SpongeSize.R U) k + 0 by omega]
            refine isQueryBoundP_bind hq fun res _ => ?_
            cases res <;> simp [StateT.run_pure, OptionT.run_pure]
        · simp only [hb, ↓reduceIte, ordinaryForward, StateT.run_bind, StateT.run_get,
            LawfulMonad.pure_bind]
          cases TraceTableOps.inlu state.index.p input
          · simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
            refine (isQueryBoundP_bind_zero _ _ (sample_isQueryBound codec _ state) fun r =>
              ?_).mono (Nat.zero_le _)
            cases r <;> simp [StateT.run_pure, OptionT.run_pure]
          · simp
  · simp only [impl, inverse, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
    cases TraceTableOps.outlu state.index.p output
    · simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
      refine (isQueryBoundP_bind_zero _ _ (sample_isQueryBound codec _ state) fun r => ?_).mono
        (Nat.zero_le _)
      cases r <;> simp [StateT.run_pure, OptionT.run_pure]
    · simp

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] in
private theorem fallback_isQueryBound (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    IsQueryBoundP (fallback (δ := δ) codec q) (fun t => t.isLeft = true) 0 := by
  rcases q with _ | _ | _ <;> exact isQueryBoundP_liftCoins _

/-- One total lazy wrapper step makes at most `min (SpongeSize.R U) k` OG word queries. -/
theorem totalImpl_isQueryBound (codec : Codec protocol U) {k : Nat}
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : LazyTotalState StmtIn U δ codec) :
    IsQueryBoundP ((totalImpl codec q).run state) (fun t => t.isLeft = true)
      (min (SpongeSize.R U) k) := by
  unfold totalImpl
  dsimp only [StateT.run, StateT.mk]
  split
  · exact (isQueryBoundP_bind_zero _ _ (fallback_isQueryBound codec q) fun _ =>
      isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  · rw [show min (SpongeSize.R U) k = min (SpongeSize.R U) k + 0 by omega]
    refine isQueryBoundP_bind (impl_isQueryBound codec hK q state.wrapper) fun res _ => ?_
    cases res with
    | some _ => exact isQueryBoundP_pure _ _ _
    | none => exact isQueryBoundP_bind_zero _ _ (fallback_isQueryBound codec q) fun _ =>
        isQueryBoundP_pure _ _ _

private theorem isQueryBoundP_simulateQ_run_StateT_of_step_le
    {α₁ β₁ σ₁ α : Type} {s₁ : OracleSpec α₁} {s₂ : OracleSpec β₁}
    {P : α₁ → Prop} [DecidablePred P] {R : β₁ → Prop} [DecidablePred R]
    (h : QueryImpl s₁ (StateT σ₁ (OracleComp s₂))) (cost : Nat)
    (hP : ∀ t st, P t → IsQueryBoundP ((h t).run st) R cost)
    (hN : ∀ t st, ¬P t → IsQueryBoundP ((h t).run st) R 0)
    (program : OracleComp s₁ α) {Q : Nat} (hQ : IsQueryBoundP program P Q) (st : σ₁) :
    IsQueryBoundP ((simulateQ h program).run st) R (Q * cost) := by
  induction program using OracleComp.inductionOn generalizing Q st with
  | pure _ => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [isQueryBoundP_query_bind_iff] at hQ
    obtain ⟨hhead, htail⟩ := hQ
    by_cases ht : P t
    · have hpos : 0 < Q := by
        rcases hhead with hnp | hp
        · exact absurd ht hnp
        · exact hp
      have hsub : Q * cost = cost + (Q - 1) * cost := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp [Nat.succ_mul, Nat.add_comm]
      rw [hsub]
      refine isQueryBoundP_bind (hP t st ht) fun r _ => ?_
      exact ih r.1 (by simpa [ht] using htail r.1) r.2
    · rw [show Q * cost = 0 + Q * cost by omega]
      refine isQueryBoundP_bind (hN t st ht) fun r _ => ?_
      exact ih r.1 (by simpa [ht] using htail r.1) r.2

/-- `transformTotal` issues at most `min R k * Q` original word queries. -/
theorem transformTotal_isQueryBound_word {α : Type} (codec : Codec protocol U) {k : Nat}
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {Q : Nat} (hQ : IsQueryBoundP program D2SQuery.queryCounts Q) :
    IsQueryBoundP (transformTotal (δ := δ) codec program) D2SQuery.queryCounts
      (Q * min (SpongeSize.R U) k) := by
  unfold transformTotal
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  refine isQueryBoundP_simulateQ_run_StateT_of_step_le _ (min (SpongeSize.R U) k)
    (fun t state ht => ?_) (fun t state ht => ?_) program hQ
    ({} : LazyTotalState StmtIn U δ codec)
  · rcases t with coin | amb | sq
    · simp [D2SQuery.queryCounts] at ht
    · simp [D2SQuery.queryCounts] at ht
    · change IsQueryBoundP (simulateQ _ ((totalImpl codec sq).run state)) _ _
      simpa only [Nat.mul_one] using
        (totalImpl_isQueryBound codec hK sq state).simulateQ_of_step_le (cost := 1)
          (fun t ht => by cases t <;> simp [D2SQuery.queryCounts] at ht ⊢)
          (fun t ht => by cases t <;> simp [D2SQuery.queryCounts] at ht ⊢)
  · rcases t with coin | amb | sq
    · simp [D2SQuery.queryCounts, StateT.run_lift]
    · simp [D2SQuery.queryCounts, StateT.run_lift]
    · simp [D2SQuery.queryCounts] at ht

/-- `transformTotal` preserves the combined query budget with multiplier `max 1 (min R k)`. -/
theorem transformTotal_isQueryBound_withAmbient {α : Type}
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (codec : Codec protocol U) {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {Q : Nat} (hQ : IsQueryBoundP program (D2SQuery.queryCountsWith ambientCounts) Q) :
    IsQueryBoundP (transformTotal (δ := δ) codec program) (D2SQuery.queryCountsWith ambientCounts)
      (Q * max 1 (min (SpongeSize.R U) k)) := by
  unfold transformTotal
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  refine isQueryBoundP_simulateQ_run_StateT_of_step_le _ (max 1 (min (SpongeSize.R U) k))
    (fun t state ht => ?_) (fun t state ht => ?_) program hQ
    ({} : LazyTotalState StmtIn U δ codec)
  · rcases t with coin | amb | sq
    · simp [D2SQuery.queryCountsWith] at ht
    · have h1 : IsQueryBoundP (query (spec := unifSpec +
          (ambient + challengeWordSpec StmtIn U δ codec)) (.inr (.inl amb)) :
          OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) _)
          (D2SQuery.queryCountsWith ambientCounts) 1 := by
        simp [D2SQuery.queryCountsWith] at ht ⊢
      have h1s : IsQueryBoundP ((StateT.lift (query (spec := unifSpec +
          (ambient + challengeWordSpec StmtIn U δ codec)) (.inr (.inl amb))) :
          StateT (LazyTotalState StmtIn U δ codec)
            (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) _).run
          state) (D2SQuery.queryCountsWith ambientCounts) 1 := by
        rw [StateT.run_lift]
        exact isQueryBoundP_bind (n := 1) (m := 0) h1 fun _ _ => isQueryBoundP_pure _ _ _
      exact h1s.mono (le_max_left _ _)
    · change IsQueryBoundP (simulateQ _ ((totalImpl codec sq).run state)) _ _
      refine ((totalImpl_isQueryBound codec hK sq state).simulateQ_of_step_le (cost := 1)
        (fun t ht => by cases t <;> simp [D2SQuery.queryCountsWith] at ht ⊢)
        (fun t ht => by cases t <;> simp [D2SQuery.queryCountsWith] at ht ⊢)).mono ?_
      simpa only [Nat.mul_one] using le_max_right 1 (min (SpongeSize.R U) k)
  · rcases t with coin | amb | sq
    · simp [D2SQuery.queryCountsWith, StateT.run_lift]
    · simp [D2SQuery.queryCountsWith] at ht ⊢
      simp [ht]
    · simp [D2SQuery.queryCountsWith] at ht

/-- Decoder-bias charge bound of `transformTotal` directly on `bias : Codec.PathBias`. -/
theorem isChargeBound_transformTotal {α : Type} [SampleableType U]
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U) {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    (bias : Codec.PathBias protocol codec)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    {Q : Nat} (hQ : program.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    IsChargeBound (transformTotal (δ := δ) codec program)
      (nativeWordCharge (ambient := ambient) bias)
      ((min (SpongeSize.R U) k * Q) * bias.max) := by
  have hc : IsQueryBoundP program D2SQuery.queryCounts Q :=
    (isQueryBoundP_congr_pred (by rintro (_ | _ | _) <;> rfl)).mp hQ
  have hb := transformTotal_isQueryBound_word (δ := δ) codec hK program hc
  have hcb := isChargeBound_of_wordQueryBound bias (transformTotal (δ := δ) codec program)
    (Q * min (SpongeSize.R U) k) hb
  simpa only [Nat.cast_mul, mul_comm (Q : ℝ≥0)] using hcb

/-- The lazy word-direct program running `transformTotal` then `nativeDirectDecide V codec`. -/
def wordDirectProgram {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
      (Option (StmtIn × StmtOut)) := do
  let (stmt, ⟨proof, _⟩) ← transformTotal (δ := δ) codec adv.nargProgram
  let verdict ← nativeDirectDecide V codec stmt proof
  pure (verdict.map (stmt, ·))

/-- Combined decoder-bias charge bound of `wordDirectProgram`. -/
theorem isChargeBound_wordDirectProgram {StmtOut : Type}
    [SampleableType U]
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U) {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    (bias : Codec.PathBias protocol codec)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : Nat}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    IsChargeBound (wordDirectProgram V codec adv)
      (nativeWordCharge (ambient := ambient) bias)
      ((min (SpongeSize.R U) k * Q) * bias.max + bias.total) := by
  refine IsChargeBound.bind (isChargeBound_transformTotal (δ := δ) codec hK bias _ hQ) fun x => ?_
  obtain ⟨stmt, proof, _⟩ := x
  exact (IsChargeBound.bind (B₂ := 0) (isChargeBound_nativeDirectDecide bias V stmt proof)
    fun _ => isChargeBound_pure _).mono (add_zero _).le

section Prover

variable [Fintype U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node : ChallengeNode plainRoles protocol,
    DecidableEq (Move plainRoles (node.val.position protocol))]

/-- Run the lazy wrapper through `codecTransform` and route recovered keys to the salted
canonical Fiat–Shamir oracle of the original protocol. -/
noncomputable def lazyD2SProgram (codec : Codec protocol U) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))) α :=
  simulateQ saltedSource (codecTransform codec (transformTotal codec program))

/-- Concrete lazy D2S adaptive prover on the *original* salted protocol. -/
noncomputable def lazyD2SProver
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    AdaptiveProver (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) StmtIn
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) (saltedFamily ProverOut) where
  State := (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩
  choose := lazyD2SProgram codec adv.nargProgram
  prover _ state := pure ⟨saltedPath state.1, pure state.2⟩

/-- `lazyD2SProver` preserves `fsKeyedCountsWith ambientCounts`
with multiplier `max 1 (min R k)`. -/
theorem lazyD2SProver_isQueryBound_withAmbient
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (codec : Codec protocol U) {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : Nat}
    (hQ : IsQueryBoundP adv.nargProgram (publicQueryCountsWith ambientCounts) Q) :
    IsQueryBoundP (lazyD2SProver codec adv).nargProgram (fsKeyedCountsWith ambientCounts)
      (max 1 (min (SpongeSize.R U) k) * Q) := by
  unfold AdaptiveProver.nargProgram lazyD2SProver
  refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => ?_
  · change IsQueryBoundP (lazyD2SProgram (δ := δ) codec adv.nargProgram) _
      (max 1 (min (SpongeSize.R U) k) * Q)
    unfold lazyD2SProgram
    rw [show max 1 (min (SpongeSize.R U) k) * Q = Q * max 1 (min (SpongeSize.R U) k) from
      Nat.mul_comm _ _]
    have h' : IsQueryBoundP adv.nargProgram (D2SQuery.queryCountsWith ambientCounts) Q :=
      (isQueryBoundP_congr_pred (by rintro (_ | _ | _) <;> rfl)).mp hQ
    have hc := codecTransform_isQueryBound_withAmbient ambientCounts _
      (transformTotal_isQueryBound_withAmbient (δ := δ) ambientCounts codec hK adv.nargProgram h')
    simpa only [Nat.mul_one] using hc.simulateQ_of_step_le (cost := 1)
      (fun q hq => by
        rcases q with _ | _ | key
        · simp [D2SQuery.queryCountsWith] at hq
        · simp [saltedSource, fsKeyedCountsWith]
        · change IsQueryBoundP
            ((query (spec := unifSpec +
                (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))
                (.inr (.inr (key.1, saltedNode key.2.1 key.2.2))) :
              OracleComp _ _) >>= _) (fsKeyedCountsWith ambientCounts) 1
          refine isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
          simp)
      (fun q hq => by
        rcases q with _ | _ | _
        · simp [saltedSource]
        · simp [D2SQuery.queryCountsWith] at hq
          simp [saltedSource, hq]
        · simp [D2SQuery.queryCountsWith] at hq)
  · simp only [owner_plain_message, LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind,
      isQueryBoundP_map_iff]
    exact isQueryBoundP_pure _ _ _

/-- With the challenge sampler, `wordDirectProgram` equals the canonical salted Fiat–Shamir
soundness experiment against `lazyD2SProver` on the *original* verifier and protocol. -/
theorem playLazyWordGame_challenge_eq_fiatShamir {StmtOut : Type}
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    [∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol))]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    playNativeWordGame codec world (challengeSampler codec) (wordDirectProgram V codec adv)
      =ᵈ
      NARG.Verifier.soundnessProgram (prependSaltVerifier (U := U) V δ).fiatShamir
        (world.prod (.cached _)) (lazyD2SProver codec adv) := by
  have hnarg : (lazyD2SProver codec adv).nargProgram = (do
      let (stmt, ⟨proof, out⟩) ← lazyD2SProgram codec adv.nargProgram
      pure (stmt, ⟨saltedPath proof, out⟩)) := by
    simp only [AdaptiveProver.nargProgram, lazyD2SProver, LawfulMonad.bind_pure_comp]
    rw [map_eq_pure_bind]
    exact bind_congr fun _ => rfl
  unfold NARG.Verifier.soundnessProgram
  rw [NARG.adaptiveRun_eq,
    ProtocolSpec.narg.experiment_prod (world.prod (.cached _)) (.fresh _) PUnit.unit rfl,
    ← StatefulOracle.experiment_map]
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, playNativeWordGame,
    StatefulOracle.prod, _root_.map_bind, bind_assoc, LawfulMonad.pure_bind,
    LawfulApplicative.map_pure, StateT.run'_eq]
  refine EvalDistEq.bind_right _ fun a => ?_
  change _ =ᵈ Prod.fst <$> (simulateQ (fsGameImpl world) _).run
    (a, (∅ : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache))
  simp only [wordDirectProgram, hnarg, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, LawfulMonad.pure_bind, _root_.map_bind]
  have hprog := codecTransform_saltedSource_evalDistEq (δ := δ) codec world
    (transformTotal (δ := δ) codec adv.nargProgram) a
  have hdec : (fun node a b => Classical.propDecidable (a = b)) =
      (inferInstance : ∀ node : ChallengeNode plainRoles protocol,
        DecidableEq (Move plainRoles (node.val.position protocol))) := by
    funext node a b; exact Subsingleton.elim _ _
  have hprog' : (simulateQ (fsGameImpl world) (lazyD2SProgram (δ := δ) codec adv.nargProgram)).run
      (a, ∅) =ᵈ (fun z => (z.1, z.2.1, keyedCacheOf z.2.2)) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (transformTotal (δ := δ) codec adv.nargProgram)).run (a, ∅) := by
    have heq : lazyD2SProgram (δ := δ) codec adv.nargProgram =
        simulateQ saltedSource (@codecTransform ι StmtIn U ambient _ _ δ protocol _ _
          (fun node a b => Classical.propDecidable (a = b)) codec _
          (transformTotal (δ := δ) codec adv.nargProgram)) := by
      rw [lazyD2SProgram]
      exact congrArg (simulateQ saltedSource) (congrArg (fun d =>
        @codecTransform ι StmtIn U ambient _ _ δ protocol _ _ d codec _
          (transformTotal (δ := δ) codec adv.nargProgram)) hdec.symm)
    rw [heq]
    exact hprog
  refine EvalDistEq.trans ?_ (hprog'.bind_left _).symm
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun z => ?_
  dsimp only
  have hd := nativeDirectDecide_challenge_evalDistEq V codec world z.1.1 z.1.2.1 z.2
  simpa only [Functor.map_map, Function.comp_apply, Prod.map_fst, id_eq, map_eq_pure_bind,
    LawfulMonad.pure_bind, bind_assoc, saltedDirectDecide, NARG.soundnessOutcome] using
    (hd.map fun w => w.1.map (z.1.1, ·))

end Prover

end QueryBounds

end Interactive.DuplexSponge.LazyRun
