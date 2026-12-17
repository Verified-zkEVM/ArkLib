/-
Copyright (c) 2024-2026 Chung Thai Nguyen, Yuxi Zheng, Michele Orrù. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.Constructions.Replicate
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Completing partially sampled verifier messages

The proof pool stores a prefix of independently sampled blocks at each key. For DSFS, a key
is `(stmt, salt, verifierMessageNode)` and a block lies in `Uʳ`. The pool itself does not depend
on the representation of the protocol or on the decoder.

Extending a prefix to `m` blocks and then to `m′` is the same computation as extending it to
`max m m′`. Extensions at different keys commute in distribution. These facts let the hybrid
proof complete hidden rate blocks before or after an adaptive query without changing the
joint law of the answer and the pool.

## Main definitions

* `BlockPool` stores the blocks already drawn at each key.
* `BlockPool.extend` draws only the missing suffix.
* `BlockPool.completeAll` completes the listed keys to their prescribed lengths.

## Main statements

* `BlockPool.extend_bind_extend` combines two extensions at the same key.
* `BlockPool.evalDist_extend_run_swap` exchanges extensions at distinct keys.
* `BlockPool.evalDist_extend_completeAll_swap` moves an extension past a completion.
* `BlockPool.complete_subset_absorbed` removes a completion repeated by a later one.

The pool is proof data; the runtime wrapper and extractor still execute BackTrack and
LookAhead. These arguments are adapted from the original DSFS block-pool hybrid proof.
-/

@[expose] public section
namespace Interactive.DuplexSponge.D2SQuery
open OracleComp OracleSpec

/-- For each verifier-message key, the prefix of rate blocks drawn so far. -/
abbrev BlockPool (Key Block : Type) := Key → List Block

namespace BlockPool
variable {Key Block : Type}

/-- The pool with no sampled blocks. -/
def empty : BlockPool Key Block := fun _ => []

@[simp] theorem empty_apply (key : Key) : (empty : BlockPool Key Block) key = [] := rfl

variable [DecidableEq Key] [SampleableType Block]

private abbrev freshList (β : Type) [SampleableType β] (n : Nat) : ProbComp (List β) :=
  OracleComp.replicate n ($ᵗ β)

private theorem length_of_mem_support_freshList (β : Type) [SampleableType β] (n : Nat)
    {xs : List β} (h : xs ∈ support (freshList β n)) : xs.length = n :=
  (show xs.length = n ∧ _ from by
    simpa only [freshList, support_replicate, Set.mem_ofPred_eq] using h).1

private theorem freshList_bind_congr (β : Type) [SampleableType β] (n : Nat) {α : Type}
    (f g : List β → ProbComp α) (h : ∀ xs, xs.length = n → f xs = g xs) :
    freshList β n >>= f = freshList β n >>= g :=
  bind_congr_of_forall_mem_support _ fun xs hx =>
    h xs (length_of_mem_support_freshList β n hx)

private theorem freshList_add (β : Type) [SampleableType β] (a b : Nat) :
    OracleComp.replicate (a + b) ($ᵗ β) = (do
      let xs ← OracleComp.replicate a ($ᵗ β)
      let ys ← OracleComp.replicate b ($ᵗ β)
      pure (xs ++ ys)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 from by omega]
    change (do let x ← $ᵗ β; let xs ← OracleComp.replicate (a + b) ($ᵗ β); pure (x :: xs)) = _
    rw [ih]
    simp [bind_assoc]

/-- Top key `κ` up to `m` drawn blocks with fresh independent blocks, and return the
key's whole block list. -/
def extend (κ : Key) (m : ℕ) :
    StateT (BlockPool Key Block) ProbComp
      (List Block) := fun pool => do
  let bs ← OracleComp.replicate (m - (pool κ).length) ($ᵗ Block)
  pure (pool κ ++ bs, Function.update pool κ (pool κ ++ bs))

/-- `extend` in explicit `run` form: one repeated uniform draw, one `Function.update`. -/
theorem extend_run (κ : Key) (m : ℕ)
    (pool : BlockPool Key Block) :
    (extend κ m).run pool
      = (do
          let bs ← OracleComp.replicate (m - (pool κ).length) ($ᵗ Block)
          pure (pool κ ++ bs, Function.update pool κ (pool κ ++ bs))) := rfl

/-- **Structure of an `extend` outcome.**  The returned list is the old prefix extended by
`m - |old|` fresh blocks, and the new pool is the old one updated at `κ` with that list. -/
theorem extend_run_structure
    {κ : Key} {m : ℕ}
    {pool : BlockPool Key Block}
    {p : List Block ×
      BlockPool Key Block}
    (hp : p ∈ support ((extend κ m).run pool)) :
    ∃ bs : List Block,
      bs.length = m - (pool κ).length ∧ p.1 = pool κ ++ bs ∧
        p.2 = Function.update pool κ p.1 := by
  rw [extend_run] at hp
  obtain ⟨bs, hbs, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  rw [mem_support_pure_iff] at hp
  subst hp
  exact ⟨bs, length_of_mem_support_freshList _ _ hbs, rfl, rfl⟩

/-- The returned list has length `max m |old|`; in particular at least `m` blocks are drawn. -/
theorem extend_run_length
    {κ : Key} {m : ℕ}
    {pool : BlockPool Key Block}
    {p : List Block ×
      BlockPool Key Block}
    (hp : p ∈ support ((extend κ m).run pool)) :
    p.1.length = max m (pool κ).length := by
  obtain ⟨bs, hlen, h1, -⟩ := extend_run_structure hp
  rw [h1]
  simp only [List.length_append, hlen]
  omega

/-- The updated pool stores the returned list at `κ`. -/
theorem extend_run_apply_self
    {κ : Key} {m : ℕ}
    {pool : BlockPool Key Block}
    {p : List Block ×
      BlockPool Key Block}
    (hp : p ∈ support ((extend κ m).run pool)) : p.2 κ = p.1 := by
  obtain ⟨bs, -, -, h2⟩ := extend_run_structure hp
  rw [h2]; simp

/-- **Keys are independent.**  Extending `κ` leaves every other key untouched. -/
theorem extend_run_apply_of_ne
    {κ κ' : Key} {m : ℕ}
    {pool : BlockPool Key Block}
    {p : List Block ×
      BlockPool Key Block}
    (hp : p ∈ support ((extend κ m).run pool)) (hne : κ' ≠ κ) : p.2 κ' = pool κ' := by
  obtain ⟨bs, -, -, h2⟩ := extend_run_structure hp
  rw [h2, Function.update_of_ne hne]

/-- **Monotonicity.**  Drawing never shrinks, reorders or rewrites a key's drawn prefix. -/
theorem extend_run_isPrefix
    {κ : Key} {m : ℕ}
    {pool : BlockPool Key Block}
    {p : List Block ×
      BlockPool Key Block}
    (hp : p ∈ support ((extend κ m).run pool))
    (κ' : Key) :
    pool κ' <+: p.2 κ' := by
  by_cases hκ : κ' = κ
  · subst hκ
    obtain ⟨bs, -, h1, h2⟩ := extend_run_structure hp
    rw [h2, Function.update_self, h1]
    exact List.prefix_append _ _
  · rw [extend_run_apply_of_ne hp hκ]

/-- **Idempotence.**  Re-drawing blocks that are already there is `pure`: no sampling, no state
change. -/
theorem extend_of_le (κ : Key) (m : ℕ)
    (pool : BlockPool Key Block)
    (h : m ≤ (pool κ).length) :
    (extend κ m).run pool = pure (pool κ, pool) := by
  rw [extend_run, show m - (pool κ).length = 0 from by omega]
  simp [Function.update_eq_self]

/-! ### The composition law -/

/-- **Composition of `extend`s at one key.**  Topping `κ` up to `m` and then to `m'` is topping
it up to `max m m'`: same block sequence, same final pool, same law. -/
theorem extend_bind_extend (κ : Key)
    (m m' : ℕ) :
    (do
      let _ ← extend κ m
      extend κ m') = extend (Block := Block) κ (max m m') := by
  funext pool
  have harith : max m m' - (pool κ).length
      = (m - (pool κ).length) + (m' - max m (pool κ).length) := by omega
  change (extend κ m).run pool >>= (fun p => (extend κ m').run p.2)
    = (extend κ (max m m')).run pool
  rw [extend_run, extend_run κ (max m m') pool, harith, freshList_add]
  simp only [bind_assoc, pure_bind]
  refine freshList_bind_congr _ _ _ _ (fun bs hbs => ?_)
  have hself : (Function.update pool κ (pool κ ++ bs)) κ = pool κ ++ bs := by
    simp
  rw [extend_run, hself,
    show (pool κ ++ bs).length = max m (pool κ).length from by
      simp only [List.length_append, hbs]; omega]
  refine bind_congr fun cs => ?_
  rw [Function.update_idem, List.append_assoc]


/-- **Commutation of `extend`s at distinct keys.** -/
theorem evalDist_extend_run_swap {γ : Type} [MeasurableSpace γ]
    {κ κ' : Key} (hne : κ ≠ κ')
    (m m' : ℕ) (pool : BlockPool Key Block)
    (Φ : List Block → List Block →
      BlockPool Key Block → ProbComp γ) :
    𝒟[(extend κ m).run pool >>= fun p =>
        (extend κ' m').run p.2 >>= fun q => Φ p.1 q.1 q.2]
      = 𝒟[(extend κ' m').run pool >>= fun q =>
        (extend κ m).run q.2 >>= fun p => Φ p.1 q.1 p.2] := by
  simp only [extend_run, bind_assoc, pure_bind,
    Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne)]
  simpa only [Function.update_comm (Ne.symm hne)] using
    OracleComp.evalDist_bind_bind_swap
      (freshList Block (m - (pool κ).length))
      (freshList Block (m' - (pool κ').length))
      (fun bs cs => Φ (pool κ ++ bs) (pool κ' ++ cs)
        (Function.update (Function.update pool κ (pool κ ++ bs)) κ' (pool κ' ++ cs)))


/-- Composition of two extensions in explicit state-passing form. -/
theorem extend_run_bind_extend_run (key : Key) (m m' : Nat) (pool : BlockPool Key Block) :
    ((extend key m).run pool >>= fun r => (extend key m').run r.2) =
      (extend key (max m m')).run pool := by
  rw [← extend_bind_extend key m m', StateT.run_bind]

variable (size : Key → Nat)

/-- Complete each listed key, preserving its previously drawn prefix. Repeated keys are
allowed: once a key is complete, visiting it again draws nothing. -/
def completeAll : List Key → StateT (BlockPool Key Block) ProbComp PUnit
  | [] => pure ⟨⟩
  | key :: keys => do
    let _ ← extend key (size key)
    completeAll keys

@[simp] theorem completeAll_nil :
    completeAll (Block := Block) size [] = pure ⟨⟩ := rfl

theorem completeAll_cons (key : Key) (keys : List Key) :
    completeAll (Block := Block) size (key :: keys) =
      (do let _ ← extend key (size key); completeAll size keys) := rfl

variable {γ : Type} [MeasurableSpace γ]

/-- Completing keys never shrinks, reorders or rewrites any key's drawn prefix. -/
theorem completeAll_run_isPrefix :
    ∀ (keys : List Key)
      (pool : BlockPool Key Block)
      {p : PUnit × BlockPool Key Block},
      p ∈ support ((completeAll size keys).run pool) →
      ∀ κ', pool κ' <+: p.2 κ'
  | [], pool, p, hp, κ' => by
      simp only [completeAll_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      rw [hp]
  | k :: ks, pool, p, hp, κ' => by
      rw [completeAll_cons, StateT.run_bind] at hp
      obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
      exact (extend_run_isPrefix hq κ').trans
        (completeAll_run_isPrefix ks q.2 hp κ')

/-- **Completion saturates.**  After `completeAll size keys` every listed key holds at least its
`size key` blocks. -/
theorem completeAll_run_saturates :
    ∀ (keys : List Key)
      (pool : BlockPool Key Block)
      {p : PUnit × BlockPool Key Block},
      p ∈ support ((completeAll size keys).run pool) →
      ∀ {κ}, κ ∈ keys → size κ ≤ (p.2 κ).length
  | [], _, _, _, _, hκ => absurd hκ (by simp)
  | k :: ks, pool, p, hp, κ, hκ => by
      rw [completeAll_cons, StateT.run_bind] at hp
      obtain ⟨q, hq, hrest⟩ := (mem_support_bind_iff _ _ _).mp hp
      rcases List.mem_cons.mp hκ with rfl | hmem
      · have h1 : (q.2 κ).length = max (size κ) (pool κ).length :=
          by rw [extend_run_apply_self hq]; exact extend_run_length hq
        have h2 : q.2 κ <+: p.2 κ := completeAll_run_isPrefix size ks q.2 hrest κ
        have := h2.length_le
        omega
      · exact completeAll_run_saturates ks q.2 hrest hmem

/-- **Push-to-end.**  A keyed extension may be moved past a whole `completeAll`, whatever the
number of blocks it draws. -/
theorem evalDist_extend_completeAll_swap
    (κ : Key) (m : ℕ) :
    ∀ (keys : List Key)
      (pool : BlockPool Key Block)
      (Φ : BlockPool Key Block → ProbComp γ),
      𝒟[(extend κ m).run pool >>= fun r => (completeAll size keys).run r.2 >>= fun p => Φ p.2]
        = 𝒟[(completeAll size keys).run pool >>= fun p =>
            (extend κ m).run p.2 >>= fun r => Φ r.2] := by
  classical
  intro keys
  induction keys with
  | nil =>
      intro pool Φ
      simp only [completeAll_nil, StateT.run_pure, pure_bind]
  | cons k ks ih =>
      intro pool Φ
      simp only [completeAll_cons, StateT.run_bind, bind_assoc]
      by_cases hk : k = κ
      · subst hk
        rw [← bind_assoc, extend_run_bind_extend_run]
        have hswap := evalDist_bind_congr
          ((extend k (size k)).run pool) _ _
          (fun e => (ih e.2 Φ).symm)
        rw [hswap]
        conv_rhs =>
          arg 1
          rw [← bind_assoc, ← bind_assoc, extend_run_bind_extend_run, bind_assoc]
        rw [Nat.max_comm]
      · rw [evalDist_extend_run_swap (fun h => hk h.symm) m
          (size k) pool
          (fun _ _ q => (completeAll size ks).run q >>= fun p => Φ p.2)]
        exact evalDist_bind_congr _ _ _ (fun e => ih e.2 Φ)


/-- Completing a key that a later completion list also completes is absorbed by it. -/
theorem extend_complete_absorbed (κ : Key) (keys : List Key) (hk : κ ∈ keys)
    (pool : BlockPool Key Block) (Φ : BlockPool Key Block → ProbComp γ) :
    𝒟[(extend κ (size κ)).run pool >>= fun r =>
      (completeAll size keys).run r.2 >>= fun p => Φ p.2] =
    𝒟[(completeAll size keys).run pool >>= fun p => Φ p.2] := by
  rw [evalDist_extend_completeAll_swap size]
  apply evalDist_bind_congr_of_support
  intro p hp
  rw [extend_of_le _ _ _ (completeAll_run_saturates size keys pool hp hk), pure_bind]

/-- A later completion absorbs any earlier completion of a subset of its keys. -/
theorem complete_subset_absorbed (old keys : List Key) (hsub : old ⊆ keys)
    (pool : BlockPool Key Block) (Φ : BlockPool Key Block → ProbComp γ) :
    𝒟[(completeAll size old).run pool >>= fun r =>
      (completeAll size keys).run r.2 >>= fun p => Φ p.2] =
    𝒟[(completeAll size keys).run pool >>= fun p => Φ p.2] := by
  induction old generalizing pool with
  | nil => simp only [completeAll_nil, StateT.run_pure, pure_bind]
  | cons κ old ih =>
    rw [completeAll_cons, StateT.run_bind, bind_assoc]
    refine Eq.trans (evalDist_bind_congr _ _ _ fun p => ih (fun k hk => hsub (by simp [hk])) p.2) ?_
    exact extend_complete_absorbed size κ keys (hsub (by simp)) pool Φ


/-! ## Reading a completed trace -/

omit [SampleableType Block] in
/-- Extending a prefix cannot change any of its already available initial segments. -/
theorem take_eq_of_prefix {xs ys : List Block} (h : xs <+: ys) {n : Nat}
    (hn : n ≤ xs.length) : ys.take n = xs.take n := by
  obtain ⟨suffix, rfl⟩ := h
  exact List.take_append_of_le_length hn

/-- Read each key's prescribed prefix in chronological order. Repeated keys return the
same blocks. The final pool is retained for subsequent source-oracle calls. -/
def readAll : List Key → StateT (BlockPool Key Block) ProbComp (List (List Block))
  | [] => pure []
  | key :: keys => do
    let blocks ← extend key (size key)
    let rest ← readAll keys
    pure (blocks.take (size key) :: rest)

/-- Completing every trace key first and then reading the pool gives the same computation
as completing keys at their first occurrence. This equality retains the final pool as well
as the ordered replies, including repetitions. -/
theorem readAll_run_eq_completeAll (keys : List Key) (pool : BlockPool Key Block) :
    (readAll size keys).run pool = (do
      let result ← (completeAll size keys).run pool
      pure (keys.map (fun key => (result.2 key).take (size key)), result.2)) := by
  induction keys generalizing pool with
  | nil => rfl
  | cons key keys ih =>
    simp only [readAll, completeAll_cons, StateT.run_bind, StateT.run_pure,
      bind_assoc, ih, pure_bind]
    refine bind_congr_of_forall_mem_support _ fun first hf => ?_
    refine bind_congr_of_forall_mem_support _ fun last hl => ?_
    have hprefix := completeAll_run_isPrefix size keys first.2 hl key
    have hlen := extend_run_length hf
    have hself := extend_run_apply_self hf
    rw [hself] at hprefix
    have ht : (last.2 key).take (size key) = first.1.take (size key) :=
      take_eq_of_prefix hprefix (by omega)
    simp only [List.map_cons, ht]

/-- Once every listed key has its prescribed prefix, completing the list is a pure no-op. -/
theorem completeAll_run_of_saturated (keys : List Key) (pool : BlockPool Key Block)
    (h : ∀ key ∈ keys, size key ≤ (pool key).length) :
    (completeAll size keys).run pool = pure (⟨⟩, pool) := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    rw [completeAll_cons, StateT.run_bind, extend_of_le key (size key) pool
      (h key List.mem_cons_self), pure_bind]
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk))

/-- The readout of an already completed trace consumes no randomness and leaves the pool
unchanged. -/
theorem readAll_run_of_saturated (keys : List Key) (pool : BlockPool Key Block)
    (h : ∀ key ∈ keys, size key ≤ (pool key).length) :
    (readAll size keys).run pool =
      pure (keys.map (fun key => (pool key).take (size key)), pool) := by
  rw [readAll_run_eq_completeAll, completeAll_run_of_saturated size keys pool h, pure_bind]


/-! ## The uniform-vector presentation used by LookAhead -/

private theorem uniformList_evalDistEq_replicate (count : Nat) :
    List.Vector.toList <$> ($ᵗ (List.Vector Block count) : ProbComp _) =ᵈ
      OracleComp.replicate count ($ᵗ Block) := by
  induction count with
  | zero =>
    have h : ∀ v : List.Vector Block 0, v.toList = [] := by
      intro v
      rw [v.eq_nil]
      rfl
    simp only [map_eq_pure_bind, h, replicate_zero]
    exact EvalDistEq.bind_const _ _
  | succ count ih =>
    refine ((SampleableType.evalDistEq_uniformSample_vector_succ
      (α := Block) count).map List.Vector.toList).trans ?_
    simp only [_root_.map_bind, LawfulApplicative.map_pure, List.Vector.toList_cons,
      replicate_succ_bind]
    refine EvalDistEq.bind_right _ fun block => ?_
    simpa only [map_eq_pure_bind, bind_assoc, pure_bind] using
      ih.map (List.cons block)

/-- The pool's independent block draws have the same joint law as one uniform vector.
This connects lazy pool extension to LookAhead's vector sampler without changing the
previously stored prefix or any other key. -/
theorem extend_run_evalDistEq_vector (key : Key) (count : Nat) (pool : BlockPool Key Block) :
    (extend key count).run pool =ᵈ (do
      let suffix ← $ᵗ (List.Vector Block (count - (pool key).length))
      let blocks := pool key ++ suffix.toList
      pure (blocks, Function.update pool key blocks)) := by
  rw [extend_run]
  have h := (uniformList_evalDistEq_replicate (Block := Block)
    (count - (pool key).length)).symm.bind_left
      (fun suffix => pure (pool key ++ suffix, Function.update pool key (pool key ++ suffix)))
  simpa only [bind_map_left] using h


end BlockPool
end Interactive.DuplexSponge.D2SQuery
