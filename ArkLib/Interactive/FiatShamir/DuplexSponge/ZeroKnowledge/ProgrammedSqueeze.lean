/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Programming
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import ArkLib.Data.Equiv.VectorAppend
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Buffered programmed blocks and recorded squeezing

A squeeze whose forward calls receive independent uniform full states, with every call recorded
as a forward edge, agrees in joint law with sampling a uniform encoded word into a `SpongeBuffer`
and subsequently materializing any unemitted partial block. This holds for arbitrary squeeze
lengths and arbitrary open buffer contents, with no cursor-alignment requirement.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory ProbabilityTheory

namespace Interactive.DuplexSponge.ProgrammedSqueeze

section Vectors

variable {α : Type}

/-- Heterogeneous vector equality retains the same underlying list. -/
private theorem vectorToList_heq {a b : ℕ} (h : a = b) (xs : Vector α a) (ys : Vector α b)
    (hxy : HEq xs ys) : xs.toList = ys.toList := by
  subst b
  cases hxy
  rfl

/-- Prepending a head is a bijection between a head/tail pair and a nonempty vector. -/
def vectorConsEquiv (m : ℕ) : α × Vector α m ≃ Vector α (m + 1) where
  toFun pair := pair.2.insertIdx 0 pair.1
  invFun v := (v[0], v.eraseIdx 0)
  left_inv := by
    intro pair
    apply Prod.ext
    · exact Vector.getElem_insertIdx_self _
    · exact Vector.eraseIdx_insertIdx_self
  right_inv := by
    intro v
    apply Vector.toList_inj.mp
    simp only [Vector.toList_insertIdx, List.insertIdx_zero]
    rw [Vector.toList_eraseIdx (xs := v) (i := 0) (by omega)]
    rw [List.eraseIdx_zero]
    simpa using (List.drop_eq_getElem_cons (l := v.toList) (i := 0) (by simp)).symm

/-- The canonical product sampler draws its two components independently. -/
private theorem uniform_prod [SampleableType α] {β : Type} [SampleableType β] :
    ($ᵗ (α × β)) = (do
      let a ← $ᵗ α
      let b ← $ᵗ β
      pure (a, b)) := by
  change (Prod.mk <$> ($ᵗ α) <*> ($ᵗ β)) = _
  simp [seq_eq_bind_map]

variable [Finite α] [Inhabited α] [SampleableType α]

omit [Inhabited α] in
/-- Sampling a zero-length vector is deterministic. -/
private theorem evalDist_uniform_vector_zero :
    (letI : MeasurableSpace (Vector α 0) := ⊤
    𝒟[$ᵗ (Vector α 0)] = 𝒟[(pure #v[] : ProbComp (Vector α 0))]) := by
  let : MeasurableSpace (Vector α 0) := ⊤
  let : Subsingleton (Vector α 0) := ⟨fun _ _ => by simp [Vector.eq_empty]⟩
  rw [SampleableType.evalDist_uniformSample, evalDist_pure, uniformOn,
    Subsingleton.count_eq_dirac (#v[] : Vector α 0), cond_univ]

omit [Inhabited α] in
/-- Continuation form of `evalDist_uniform_vector_zero`. -/
private theorem evalDist_uniform_vector_zero_bind {A : Type} (next : Vector α 0 → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[($ᵗ (Vector α 0)) >>= next] = 𝒟[next #v[]]) := by
  let : MeasurableSpace A := ⊤
  simpa only [pure_bind] using
    ((evalDistEq_iff_evalDist_eq.mpr
      (evalDist_uniform_vector_zero (α := α))).bind_left next).evalDist_eq

omit [Finite α] [Inhabited α] in
/-- Independently sampled vector pieces concatenate to a uniform vector of the total length. -/
private theorem evalDist_uniform_vector_append (a b : ℕ) :
    (letI : MeasurableSpace (Vector α (a + b)) := ⊤
    𝒟[do
      let xs ← $ᵗ (Vector α a)
      let ys ← $ᵗ (Vector α b)
      pure (xs ++ ys)] = 𝒟[$ᵗ (Vector α (a + b))]) := by
  let : MeasurableSpace (Vector α (a + b)) := ⊤
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := Vector α a × Vector α b) (Vector.appendEquiv (α := α) a b).bijective).evalDist_eq
  simpa only [uniform_prod, map_bind, map_pure, Vector.appendEquiv,
    Equiv.coe_fn_mk] using h

omit [Finite α] [Inhabited α] in
/-- Continuation form of splitting a fresh uniform word into independent fixed-length pieces. -/
private theorem evalDist_uniform_vector_split {A : Type} (a b : ℕ) (next : List α → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let units ← $ᵗ (Vector α (a + b))
      next units.toList] =
    𝒟[do
      let xs ← $ᵗ (Vector α a)
      let ys ← $ᵗ (Vector α b)
      next (xs.toList ++ ys.toList)]) := by
  let : MeasurableSpace A := ⊤
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_uniform_vector_append (α := α) a b)).bind_left
    (fun v => next v.toList)).evalDist_eq
  simpa only [bind_assoc, pure_bind, Vector.toList_append] using h.symm

omit [Finite α] [Inhabited α] in
/-- A uniform nonempty vector can be sampled head-first with an independent uniform tail. -/
private theorem evalDist_uniform_vector_cons (m : ℕ) :
    (letI : MeasurableSpace (Vector α (m + 1)) := ⊤
    𝒟[$ᵗ (Vector α (m + 1))] = 𝒟[do
      let head ← $ᵗ α
      let tail ← $ᵗ (Vector α m)
      pure (tail.insertIdx 0 head)]) := by
  let : MeasurableSpace (Vector α (m + 1)) := ⊤
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := α × Vector α m) (vectorConsEquiv (α := α) m).bijective).evalDist_eq
  simpa only [uniform_prod, map_bind, map_pure, vectorConsEquiv, Equiv.coe_fn_mk] using h.symm

omit [Finite α] [Inhabited α] in
/-- Head-first uniform vector sampling, followed by an arbitrary continuation. -/
private theorem evalDist_uniform_vector_cons_bind {A : Type} (m : ℕ)
    (next : Vector α (m + 1) → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[($ᵗ (Vector α (m + 1))) >>= next] =
    𝒟[do
      let head ← $ᵗ α
      let tail ← $ᵗ (Vector α m)
      next (tail.insertIdx 0 head)]) := by
  let : MeasurableSpace A := ⊤
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_uniform_vector_cons (α := α) m)).bind_left next).evalDist_eq
  simpa only [bind_assoc, pure_bind] using h

omit [Finite α] [Inhabited α] in
/-- Completing a fresh prefix with fresh padding is uniform jointly with that prefix. -/
private theorem evalDist_uniform_vector_complete {A : Type} (len size : ℕ) (h : len ≤ size)
    (next : List α → Vector α size → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let head ← $ᵗ (Vector α len)
      let pad ← $ᵗ (Vector α (size - len))
      next head.toList ((head ++ pad).cast (Nat.add_sub_of_le h))] =
    𝒟[do
      let block ← $ᵗ (Vector α size)
      next (block.toList.take len) block]) := by
  let : MeasurableSpace A := ⊤
  have hbij := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Equiv.mk (Vector.cast (α := α) (Nat.add_sub_of_le h)) (Vector.cast (by omega))
      (fun v => by simp) (fun v => by simp)).bijective).bind_left
    (fun block => next (block.toList.take len) block)).evalDist_eq
  rw [bind_map_left] at hbij
  have happ := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_uniform_vector_append (α := α) len (size - len))).bind_left
    (fun v => next (v.toList.take len) (v.cast (Nat.add_sub_of_le h)))).evalDist_eq
  have ht (v : Vector α len) : v.toList.take len = v.toList :=
    List.take_of_length_le (by simp)
  refine Eq.trans ?_ (happ.trans hbij)
  simp only [bind_assoc, pure_bind, Vector.toList_append, List.take_append,
    Vector.length_toList, Nat.sub_self, List.take_zero, List.append_nil, ht]

end Vectors

section VectorEquivalences

variable {α β : Type}

/-- Coordinatewise pairing is a bijection for equal-length vectors. -/
def vectorZipEquiv (m : ℕ) : Vector α m × Vector β m ≃ Vector (α × β) m where
  toFun pair := Vector.ofFn fun j => (pair.1.get j, pair.2.get j)
  invFun pairs := (pairs.map Prod.fst, pairs.map Prod.snd)
  left_inv := by intro pair; ext j <;> simp [Vector.get]
  right_inv := by intro pairs; ext j <;> simp [Vector.get]

/-- Applying a bijection coordinatewise gives a vector bijection. -/
def vectorMapEquiv (m : ℕ) (e : α ≃ β) : Vector α m ≃ Vector β m where
  toFun := Vector.map e
  invFun := Vector.map e.symm
  left_inv := by intro v; ext j; simp
  right_inv := by intro v; ext j; simp

/-- A length equality transports vectors bijectively. -/
def vectorCastEquiv {a b : ℕ} (h : a = b) : Vector α a ≃ Vector α b where
  toFun := Vector.cast h
  invFun := Vector.cast h.symm
  left_inv := by intro v; simp
  right_inv := by intro v; simp

end VectorEquivalences

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- One operational squeeze step, with the absorbing cursor reset before reading. -/
abbrev readStep (sponge : CanonicalDuplexSponge U) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
      (U × CanonicalDuplexSponge U) :=
  sponge.squeezeOne

/-- List-valued view of the actual squeeze, avoiding irrelevant output-vector casts. -/
def squeezeList (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
      (List U × CanonicalDuplexSponge U) :=
  (fun result => (result.1.toList, result.2)) <$> sponge.squeeze len

/-- Empty squeezing has no operational effect. -/
@[simp] private theorem squeezeList_zero (sponge : CanonicalDuplexSponge U) :
    squeezeList sponge 0 = pure ([], sponge) := by
  simp [squeezeList, DuplexSponge.squeeze]

/-- A positive squeeze is its first operational step followed by the remaining output. -/
private theorem squeezeList_succ (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    squeezeList sponge (len + 1) = (do
      let head ← readStep sponge
      let rest ← squeezeList head.2 len
      pure (head.1 :: rest.1, rest.2)) := by
  simp [squeezeList, DuplexSponge.squeeze, readStep, Vector.toList_cast, Vector.toList_append]

/-- Splitting a squeeze into consecutive lengths preserves all oracle operations. -/
private theorem squeezeList_add (sponge : CanonicalDuplexSponge U) (a b : ℕ) :
    squeezeList sponge (a + b) = (do
      let first ← squeezeList sponge a
      let second ← squeezeList first.2 b
      pure (first.1 ++ second.1, second.2)) := by
  induction a generalizing sponge with
  | zero => simp
  | succ a ih =>
    simp only [Nat.succ_add, squeezeList_succ, bind_assoc, pure_bind, ih, List.cons_append]

/-- Reading within a single rate segment makes no forward query. -/
private theorem squeezeList_within_rate (state : CanonicalSpongeState U) (pos len : ℕ)
    (h : pos + len ≤ (SpongeSize.R U)) :
    squeezeList ({ state := state, absorbPos := 0, squeezePos := ⟨pos, by omega⟩ } :
        CanonicalDuplexSponge U) len =
      pure ((state.toList.drop pos).take len,
        ({ state := state, absorbPos := 0, squeezePos := ⟨pos + len, by omega⟩ } :
          CanonicalDuplexSponge U)) := by
  induction len generalizing pos with
  | zero => simp
  | succ len ih =>
    have hpos : pos < (SpongeSize.R U) := by omega
    have hnext : (⟨pos, by omega⟩ : Fin ((SpongeSize.R U) + 1)) + 1 =
        ⟨pos + 1, by omega⟩ := by
      apply Fin.ext
      exact Fin.val_add_one_of_lt hpos
    rw [squeezeList_succ]
    simp only [readStep, DuplexSponge.squeezeOne, ite_eq_right (Nat.ne_of_lt hpos), pure_bind,
      hnext]
    rw [ih (pos + 1) (by omega)]
    have hstate : pos < state.toList.length := by
      simpa using hpos.trans (SpongeSize.R_lt_N (U := U))
    rw [List.drop_eq_getElem_cons hstate, List.take_succ_cons]
    simp only [pure_bind, SpongeState.get, id_eq, Vector.getElem_toList, Nat.add_assoc,
      Nat.add_comm 1 len]
    rfl

/-- A positive squeeze at the exhausted cursor first requests the next full state. -/
private theorem squeezeList_full (sponge : CanonicalDuplexSponge U) (len : ℕ) (hlen : 0 < len)
    (hpos : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    squeezeList sponge len = (do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      squeezeList ({ state := state, absorbPos := 0, squeezePos := 0 } :
        CanonicalDuplexSponge U) len) := by
  cases len with
  | zero => omega
  | succ len =>
    simp only [squeezeList_succ, readStep, DuplexSponge.squeezeOne, hpos, Fin.val_last, ↓reduceIte,
      Fin.val_zero, ite_eq_right (Nat.ne_of_lt (SpongeSize.R_pos U)), pure_bind, bind_assoc]

/-- A short positive squeeze from an exhausted cursor reads a prefix of one fresh state. -/
private theorem squeezeList_full_short (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (hlen : 0 < len) (hshort : len ≤ (SpongeSize.R U))
    (hpos : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    squeezeList sponge len = (do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      pure (state.toList.take len,
        ({ state := state, absorbPos := 0, squeezePos := ⟨len, by omega⟩ } :
          CanonicalDuplexSponge U))) := by
  rw [squeezeList_full sponge len hlen hpos]
  congr 1
  funext state
  simpa only [Nat.zero_add, List.drop_zero, Fin.zero_eta] using
    squeezeList_within_rate (U := U) state 0 len (by simpa using hshort)

/-- A complete rate block followed by a suffix exposes exactly one new full state first. -/
private theorem squeezeList_full_block (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (hpos : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    squeezeList sponge ((SpongeSize.R U) + len) = (do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      let rest ← squeezeList
        ({ state := state, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) } :
          CanonicalDuplexSponge U) len
      pure (state.toList.take (SpongeSize.R U) ++ rest.1, rest.2)) := by
  rw [squeezeList_add, squeezeList_full_short sponge (SpongeSize.R U) (SpongeSize.R_pos U)
    (Nat.le_refl _) hpos]
  simp only [bind_assoc, pure_bind]
  rfl

variable [VCVCompatible U] [FinEnum U] [Nonempty U]

noncomputable local instance : SampleableType U := SampleableType.ofFintype _

section Buffered

omit [SpongeUnit U] [SpongeSize U] in
/-- The executable vector sampler agrees in distribution with the uniform vector sampler. -/
private theorem evalDist_finEnum_vector (k : ℕ) :
    (@SampleableType.vector U (FinEnum.SampleableType U) k) =ᵈ ($ᵗ (Vector U k)) := by
  let : MeasurableSpace (Vector U k) := ⊤
  rw [evalDistEq_iff_evalDist_eq, SampleableType.evalDist_vector,
    SampleableType.evalDist_uniformSample]

/-- A rate segment and a capacity segment together are exactly one full state. -/
def stateEquiv : Vector U (SpongeSize.R U) × Vector U (SpongeSize.C U) ≃ CanonicalSpongeState U :=
  (Vector.appendEquiv (SpongeSize.R U) (SpongeSize.C U)).trans
    (vectorCastEquiv (SpongeSize.R_plus_C_eq_N U))

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- List view of `stateFromRateList`. -/
private theorem stateFromRateList_toList (rateList : List U)
    (hrate : rateList.length = SpongeSize.R U) (cap : Vector U (SpongeSize.C U)) :
    (stateFromRateList rateList hrate cap).toList = rateList ++ cap.toList := by
  simp [stateFromRateList, Vector.toList]

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- Building a state from a rate vector's list agrees with `stateEquiv`. -/
private theorem stateFromRateList_eq_stateEquiv (rate : Vector U (SpongeSize.R U))
    (hrate : rate.toList.length = SpongeSize.R U) (cap : Vector U (SpongeSize.C U)) :
    stateFromRateList rate.toList hrate cap = stateEquiv (rate, cap) := by
  apply Vector.toList_inj.mp
  rw [stateFromRateList_toList]
  simp only [stateEquiv, Equiv.trans_apply, Vector.appendEquiv, vectorCastEquiv,
    Equiv.coe_fn_mk, Vector.toList_cast, Vector.toList_append]

omit [SpongeUnit U] [FinEnum U] in
/-- Independent uniform rate and capacity vectors form a uniform full state. -/
private theorem evalDist_uniform_state {A : Type}
    (next : CanonicalSpongeState U → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      next (stateEquiv (rate, cap))] =
    𝒟[do
      let state ← $ᵗ (CanonicalSpongeState U)
      next state]) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (CanonicalSpongeState U) := ⊤
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := Vector U (SpongeSize.R U) × Vector U (SpongeSize.C U))
    (stateEquiv (U := U)).bijective).bind_left next
  simpa only [uniform_prod, map_bind, map_pure, bind_assoc, pure_bind] using h.evalDist_eq

/-- Interpret forward calls with fresh uniform replies and a plain chronological edge log. A proof
device, noncomputable through the uniform state sampler `SampleableType.ofFintype`. -/
noncomputable def runRecorded {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    ProbComp (A × PermutationProgram U) :=
  (simulateQ (QueryImpl.withTraceAppend
    ({ toFun := fun _ => $ᵗ (CanonicalSpongeState U) } :
      QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (fun state reply => [(state, reply)])) oa).run

omit [FinEnum U] in
/-- Recording a pure result emits no edges. -/
@[simp] theorem runRecorded_pure {A : Type} (a : A) :
    runRecorded (U := U) (pure a) = pure (a, []) := by
  simp [runRecorded]

omit [FinEnum U] in
/-- Sequential recorded executions concatenate their chronological edge lists. -/
theorem runRecorded_bind {A B : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A)
    (next : A → OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) B) :
    runRecorded (oa >>= next) = (do
      let first ← runRecorded oa
      let second ← runRecorded (next first.1)
      pure (second.1, first.2 ++ second.2)) := by
  simp [runRecorded, simulateQ_bind]

omit [FinEnum U] in
/-- Each recorded call samples one independent full state and records exactly its edge. -/
theorem runRecorded_query (state : CanonicalSpongeState U) :
    runRecorded (query (spec := forwardPermutationOracle (CanonicalSpongeState U)) state) = (do
      let reply ← $ᵗ (CanonicalSpongeState U)
      pure (reply, [(state, reply)])) := by
  simp [runRecorded, QueryImpl.withTraceAppend]

/-- Recorded squeezing with independent full-state replies. The chronological edge list is
retained alongside the encoded output and final sponge, without installing any permutation. A proof
device, noncomputable through `runRecorded`. -/
noncomputable def recordedSqueeze (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    ProbComp (Vector U len × CanonicalDuplexSponge U × PermutationProgram U) := do
  let result ← runRecorded (sponge.squeeze len)
  pure (result.1.1, result.1.2, result.2)

omit [FinEnum U] in
/-- Zero-length recorded squeezing leaves the sponge untouched and records no edges. -/
theorem recordedSqueeze_zero (sponge : CanonicalDuplexSponge U) :
    recordedSqueeze sponge 0 = pure (#v[], sponge, []) := by
  simp [recordedSqueeze, DuplexSponge.squeeze]

omit [FinEnum U] in
/-- Mapping the result of a recorded execution does not alter the emitted edges. -/
private theorem runRecorded_map {A B : Type} (f : A → B)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    runRecorded (f <$> oa) = Prod.map f id <$> runRecorded oa := by
  calc runRecorded (f <$> oa)
      = runRecorded (oa >>= fun a => pure (f a)) := by rw [map_eq_bind_pure_comp]; rfl
    _ = _ := by
        rw [runRecorded_bind]
        simp only [runRecorded_pure, map_eq_bind_pure_comp, pure_bind,
          List.append_nil, Prod.map, id_eq, Function.comp_def]

omit [FinEnum U] in
/-- Reading within the current rate block emits no edges and makes no permutation query. -/
private theorem runRecorded_squeezeList_within_rate (state : CanonicalSpongeState U) (pos len : ℕ)
    (h : pos + len ≤ SpongeSize.R U) :
    runRecorded (squeezeList
      ({ state := state, absorbPos := 0, squeezePos := ⟨pos, by omega⟩ } :
        CanonicalDuplexSponge U) len) =
      pure (((state.toList.drop pos).take len,
        ({ state := state, absorbPos := 0, squeezePos := ⟨pos + len, by omega⟩ } :
          CanonicalDuplexSponge U)), []) := by
  rw [squeezeList_within_rate state pos len h, runRecorded_pure]

/-- Materialize an open partial rate buffer by sampling uniform remaining rate units and a
uniform capacity, emitting its pending forward edge and keeping `squeezePos = rem.length`. -/
noncomputable def materializeBuf :
    SpongeBuffer U → ProbComp (CanonicalDuplexSponge U × PermutationProgram U)
  | .closed sponge => pure (sponge, [])
  | .openBuf pendingIn rem _ hlt => do
    let pad ← $ᵗ (Vector U (SpongeSize.R U - rem.length))
    let cap ← $ᵗ (Vector U (SpongeSize.C U))
    let rateList := rem ++ pad.toList
    have hrate : rateList.length = SpongeSize.R U := by
      simp [rateList, Nat.add_sub_of_le hlt.le]
    let nextState := stateFromRateList rateList hrate cap
    pure ({ state := nextState, absorbPos := 0, squeezePos := ⟨rem.length, by omega⟩ },
      [(pendingIn, nextState)])

/-- Flushing an open buffer agrees in distribution with materializing it and resetting
`squeezePos` to `Fin.last R`. -/
theorem flushBuffer_evalDistEq_materializeBuf (buf : SpongeBuffer U) :
    flushBuffer buf =ᵈ (fun (s, e) => (match buf with
      | .closed _ => s
      | .openBuf _ _ _ _ => { s with squeezePos := Fin.last (SpongeSize.R U) }, e)) <$>
        materializeBuf buf := by
  cases buf with
  | closed sponge =>
    simp [flushBuffer, materializeBuf]
  | openBuf pendingIn rem hpos hlt =>
    let : MeasurableSpace (CanonicalDuplexSponge U × PermutationProgram U) := ⊤
    rw [evalDistEq_iff_evalDist_eq]
    simp only [flushBuffer, materializeBuf, map_bind, map_pure]
    refine ((evalDist_finEnum_vector (SpongeSize.R U - rem.length)).bind_left _).evalDist_eq.trans
      (EvalDistEq.bind_right _ fun _ =>
        (evalDist_finEnum_vector (SpongeSize.C U)).bind_left _).evalDist_eq

omit [FinEnum U] in
/-- Rewrite `materializeBuf` on an open buffer using an explicit buffer-length index. -/
private theorem materializeBuf_openBuf_eq (pendingIn : CanonicalSpongeState U)
    (rem : List U) (hpos : 0 < rem.length) (hlt : rem.length < SpongeSize.R U)
    (m : ℕ) (hm : rem.length = m) :
    materializeBuf (.openBuf pendingIn rem hpos hlt) = (do
      let pad ← $ᵗ (Vector U (SpongeSize.R U - m))
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      let hrate : (rem ++ pad.toList).length = SpongeSize.R U := by
        rw [List.length_append, Vector.length_toList, hm]; omega
      let st := stateFromRateList (rem ++ pad.toList) hrate cap
      pure ({ state := st, absorbPos := 0, squeezePos := ⟨m, by omega⟩ },
        [(pendingIn, st)])) := by
  subst m; rfl

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- List view of `stateFromRateList` after dropping the `rem` prefix. -/
private theorem stateFromRateList_drop_take (rem : List U) (pad : List U)
    (hrate : (rem ++ pad).length = SpongeSize.R U) (cap : Vector U (SpongeSize.C U)) :
    ((stateFromRateList (rem ++ pad) hrate cap).toList.drop rem.length) =
      pad ++ cap.toList := by
  rw [stateFromRateList_toList, List.append_assoc, List.drop_left]

omit [VCVCompatible U] in
/-- Unfolding `pushFullBlocks` when fewer than `R` units remain. -/
private theorem pushFullBlocks_of_lt (s₀ : CanonicalSpongeState U) (units : List U)
    (hlt : units.length < SpongeSize.R U) :
    pushFullBlocks s₀ units = pure (mkSpongeBuffer s₀ units hlt, []) := by
  rw [pushFullBlocks]
  simp [Nat.not_le_of_gt hlt]

omit [VCVCompatible U] in
/-- Unfolding `pushFullBlocks` when at least one full `R`-unit block is available. -/
private theorem pushFullBlocks_of_ge (s₀ : CanonicalSpongeState U)
    (head : Vector U (SpongeSize.R U)) (tail : List U) :
    pushFullBlocks s₀ (head.toList ++ tail) = (do
      let _ : SampleableType U := FinEnum.SampleableType U
      let cap ← SampleableType.vector U (SpongeSize.C U)
      let nextState := stateEquiv (head, cap)
      let (buf', restProg) ← pushFullBlocks nextState tail
      pure (buf', (s₀, nextState) :: restProg)) := by
  rw [pushFullBlocks]
  have hfull : SpongeSize.R U ≤ (head.toList ++ tail).length := by simp
  simp only [dite_eq_left hfull]
  refine bind_congr fun cap => ?_
  have ht : (head.toList ++ tail).take (SpongeSize.R U) = head.toList := by simp
  have hd : (head.toList ++ tail).drop (SpongeSize.R U) = tail := by simp
  have hstate : stateFromRateList ((head.toList ++ tail).take (SpongeSize.R U))
      (by simp) cap = stateEquiv (head, cap) := by
    apply Vector.toList_inj.mp
    rw [stateFromRateList_toList, ht]
    simp [stateEquiv, Vector.appendEquiv, vectorCastEquiv, Vector.toList_cast, Vector.toList_append]
  simp only [hstate, hd]

/-- Pushing a uniform word of length `len` into a closed state and materializing any leftover
partial block agrees in joint distribution with `recordedSqueeze` from an exhausted cursor. -/
private theorem evalDist_uniform_pushFullBlocks_materialize_bind {A : Type}
    (s₀ : CanonicalSpongeState U) (len : ℕ)
    (next : List U → CanonicalDuplexSponge U → PermutationProgram U → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let units ← $ᵗ (Vector U len)
      let (buf', prog) ← pushFullBlocks s₀ units.toList
      let (sponge', extra) ← materializeBuf buf'
      next units.toList sponge' (prog ++ extra)] =
    𝒟[do
      let r ← runRecorded (squeezeList
        ({ state := s₀, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) } :
          CanonicalDuplexSponge U) len)
      next r.1.1 r.1.2 r.2]) := by
  let : MeasurableSpace A := ⊤
  induction len using Nat.strongRecOn generalizing s₀ next with
  | ind len ih =>
    rcases Nat.eq_zero_or_pos len with rfl | hpos
    · rw [evalDist_uniform_vector_zero_bind, Vector.toList_empty,
        pushFullBlocks_of_lt s₀ [] (SpongeSize.R_pos U)]
      simp [mkSpongeBuffer, materializeBuf, squeezeList_zero, runRecorded_pure]
    · by_cases hfull : SpongeSize.R U ≤ len
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfull
        rw [evalDist_uniform_vector_split (SpongeSize.R U) k (fun units => do
          let (buf', prog) ← pushFullBlocks s₀ units
          let (sponge', extra) ← materializeBuf buf'
          next units sponge' (prog ++ extra))]
        rw [squeezeList_full_block _ k rfl]
        simp only [runRecorded_bind, runRecorded_query, bind_assoc, pure_bind,
          pushFullBlocks_of_ge, List.cons_append]
        have hlhs :
            𝒟[do
              let head ← $ᵗ (Vector U (SpongeSize.R U))
              let tail ← $ᵗ (Vector U k)
              let cap ← @SampleableType.vector U (FinEnum.SampleableType U) (SpongeSize.C U)
              let (buf', restProg) ← pushFullBlocks (stateEquiv (head, cap)) tail.toList
              let (sponge', extra) ← materializeBuf buf'
              next (head.toList ++ tail.toList) sponge'
                ((s₀, stateEquiv (head, cap)) :: (restProg ++ extra))] =
            𝒟[do
              let head ← $ᵗ (Vector U (SpongeSize.R U))
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let tail ← $ᵗ (Vector U k)
              let (buf', restProg) ← pushFullBlocks (stateEquiv (head, cap)) tail.toList
              let (sponge', extra) ← materializeBuf buf'
              next (head.toList ++ tail.toList) sponge'
                ((s₀, stateEquiv (head, cap)) :: (restProg ++ extra))] := by
          refine evalDist_bind_congr _ _ _ fun head => ?_
          have hswap := (OracleComp.EvalDistEq.bind_bind_swap
            ($ᵗ (Vector U k))
            (@SampleableType.vector U (FinEnum.SampleableType U) (SpongeSize.C U))
            (fun tail cap => do
              let (buf', restProg) ← pushFullBlocks (stateEquiv (head, cap)) tail.toList
              let (sponge', extra) ← materializeBuf buf'
              next (head.toList ++ tail.toList) sponge'
                ((s₀, stateEquiv (head, cap)) :: (restProg ++ extra)))).evalDist_eq
          refine hswap.trans ?_
          exact ((evalDist_finEnum_vector (SpongeSize.C U)).bind_left _).evalDist_eq
        refine hlhs.trans ?_
        have hstep :
            𝒟[do
              let head ← $ᵗ (Vector U (SpongeSize.R U))
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let r ← runRecorded (squeezeList
                ({ state := stateEquiv (head, cap), absorbPos := 0,
                   squeezePos := Fin.last (SpongeSize.R U) } : CanonicalDuplexSponge U) k)
              next (head.toList ++ r.1.1) r.1.2 ((s₀, stateEquiv (head, cap)) :: r.2)] =
            𝒟[do
              let state ← $ᵗ (CanonicalSpongeState U)
              let r ← runRecorded (squeezeList
                ({ state := state, absorbPos := 0,
                   squeezePos := Fin.last (SpongeSize.R U) } : CanonicalDuplexSponge U) k)
              next (state.toList.take (SpongeSize.R U) ++ r.1.1) r.1.2 ((s₀, state) :: r.2)] := by
          have h := evalDist_uniform_state (U := U) (fun state => do
            let r ← runRecorded (squeezeList
              ({ state := state, absorbPos := 0,
                 squeezePos := Fin.last (SpongeSize.R U) } : CanonicalDuplexSponge U) k)
            next (state.toList.take (SpongeSize.R U) ++ r.1.1) r.1.2 ((s₀, state) :: r.2))
          refine Eq.trans ?_ h
          refine evalDist_bind_congr _ _ _ fun head => evalDist_bind_congr _ _ _ fun cap => ?_
          have htake : (stateEquiv (head, cap)).toList.take (SpongeSize.R U) = head.toList := by
            simp [stateEquiv, Vector.appendEquiv, vectorCastEquiv, Vector.toList_cast,
              Vector.toList_append]
          rw [htake]
        refine (evalDist_bind_congr _ _ _ fun head => evalDist_bind_congr _ _ _ fun cap =>
          ih k (by have := SpongeSize.R_pos U; omega) (stateEquiv (head, cap))
            (fun u s p => next (head.toList ++ u) s ((s₀, stateEquiv (head, cap)) :: p))).trans ?_
        simpa only [runRecorded_pure, bind_assoc, pure_bind, List.append_nil, List.nil_append]
          using hstep
      · have hlt : len < SpongeSize.R U := Nat.lt_of_not_ge hfull
        have hlhs :
            𝒟[do
              let units ← $ᵗ (Vector U len)
              let (buf', prog) ← pushFullBlocks s₀ units.toList
              let (sponge', extra) ← materializeBuf buf'
              next units.toList sponge' (prog ++ extra)] =
            𝒟[do
              let units ← $ᵗ (Vector U len)
              let pad ← $ᵗ (Vector U (SpongeSize.R U - len))
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let st := stateEquiv ((units ++ pad).cast (Nat.add_sub_of_le hlt.le), cap)
              next units.toList
                ({ state := st, absorbPos := 0, squeezePos := ⟨len, by omega⟩ } :
                  CanonicalDuplexSponge U)
                [(s₀, st)]] := by
          refine evalDist_bind_congr _ _ _ fun units => ?_
          rw [pushFullBlocks_of_lt s₀ units.toList (by simpa using hlt)]
          have hlenpos : 0 < units.toList.length := by simpa using hpos
          simp only [mkSpongeBuffer, dite_eq_left hlenpos, pure_bind, List.nil_append]
          rw [materializeBuf_openBuf_eq s₀ units.toList hlenpos (by simpa using hlt) len (by simp)]
          simp only [bind_assoc]
          refine congrArg (fun m => @evalDist _ _ _ ⊤ m) (bind_congr fun pad =>
            bind_congr fun cap => ?_)
          have hrate : (units.toList ++ pad.toList).length = SpongeSize.R U := by
            simp [Nat.add_sub_of_le hlt.le]
          have hst : stateFromRateList (units.toList ++ pad.toList) hrate cap =
              stateEquiv ((units ++ pad).cast (Nat.add_sub_of_le hlt.le), cap) := by
            have h1 := stateFromRateList_eq_stateEquiv
              ((units ++ pad).cast (Nat.add_sub_of_le hlt.le))
              (by simpa [Vector.toList_cast, Vector.toList_append] using hrate) cap
            simpa only [Vector.toList_cast, Vector.toList_append] using h1
          simp only [hst, pure_bind]
        refine hlhs.trans ?_
        have hcomp := evalDist_uniform_vector_complete len (SpongeSize.R U) hlt.le
          (fun u rate => do
            let cap ← $ᵗ (Vector U (SpongeSize.C U))
            let st := stateEquiv (rate, cap)
            next u ({ state := st, absorbPos := 0, squeezePos := ⟨len, by omega⟩ } :
              CanonicalDuplexSponge U) [(s₀, st)])
        refine hcomp.trans ?_
        have hst := evalDist_uniform_state (U := U) (fun st =>
          next (st.toList.take len)
            ({ state := st, absorbPos := 0, squeezePos := ⟨len, by omega⟩ } :
              CanonicalDuplexSponge U) [(s₀, st)])
        rw [squeezeList_full_short _ len hpos hlt.le rfl]
        simp only [runRecorded_bind, runRecorded_query, runRecorded_pure, bind_assoc, pure_bind,
          List.append_nil]
        refine Eq.trans ?_ hst
        refine evalDist_bind_congr _ _ _ fun rate => evalDist_bind_congr _ _ _ fun cap => ?_
        have htake : (stateEquiv (rate, cap)).toList.take len = rate.toList.take len := by
          simp only [stateEquiv, Vector.appendEquiv, vectorCastEquiv, Equiv.trans_apply,
            Equiv.coe_fn_mk, Vector.toList_cast, Vector.toList_append]
          exact List.take_append_of_le_length (by simp only [Vector.length_toList]; exact hlt.le)
        rw [htake]

/-- Buffered push law in list-valued form for any open or closed buffer. -/
private theorem evalDist_uniform_pushBuffer_materialize_list (buf : SpongeBuffer U) (len : ℕ)
    (hclosed : ∀ s, buf = .closed s → s.squeezePos = Fin.last (SpongeSize.R U)) :
    (letI : MeasurableSpace ((List U × CanonicalDuplexSponge U) × PermutationProgram U) := ⊤
    𝒟[do
      let units ← $ᵗ (Vector U len)
      let (buf', prog) ← pushBuffer buf units.toList
      let (sponge', extra) ← materializeBuf buf'
      pure ((units.toList, sponge'), prog ++ extra)] =
    𝒟[do
      let (sponge, extra) ← materializeBuf buf
      let r ← runRecorded (squeezeList sponge len)
      pure (r.1, extra ++ r.2)]) := by
  let : MeasurableSpace ((List U × CanonicalDuplexSponge U) × PermutationProgram U) := ⊤
  let A := (List U × CanonicalDuplexSponge U) × PermutationProgram U
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · rw [evalDist_uniform_vector_zero_bind]
    simp [pushBuffer, squeezeList_zero, runRecorded_pure]
  · cases buf with
    | closed sponge =>
      have hcur := hclosed sponge rfl
      have hpush : ∀ (units : Vector U len),
          pushBuffer (.closed sponge) units.toList = pushFullBlocks sponge.state units.toList := by
        intro units
        cases hl : units.toList with
        | nil =>
          have := congrArg List.length hl
          simp at this
          omega
        | cons u us => simp [pushBuffer]
      simp only [hpush, materializeBuf, pure_bind, List.nil_append]
      have h := evalDist_uniform_pushFullBlocks_materialize_bind sponge.state len
        (fun u s p => (pure ((u, s), p) : ProbComp A))
      have hsp :
          ({ state := sponge.state, absorbPos := 0,
             squeezePos := Fin.last (SpongeSize.R U) } :
            CanonicalDuplexSponge U) = { sponge with absorbPos := 0 } := by
        cases sponge; cases hcur; rfl
      have hsq : squeezeList sponge len = squeezeList { sponge with absorbPos := 0 } len := by
        cases len with
        | zero => omega
        | succ k => simp [squeezeList_succ, readStep, DuplexSponge.squeezeOne]
      rw [hsq, ← hsp]
      exact h
    | openBuf pendingIn rem hremPos hremLt =>
      have hpush : ∀ (units : Vector U len),
          pushBuffer (.openBuf pendingIn rem hremPos hremLt) units.toList =
            pushFullBlocks pendingIn (rem ++ units.toList) := by
        intro units
        cases hl : units.toList with
        | nil =>
          have := congrArg List.length hl
          simp at this
          omega
        | cons u us => simp [pushBuffer]
      simp only [hpush]
      by_cases hfit : rem.length + len < SpongeSize.R U
      · have hlhs :
            𝒟[do
              let units ← $ᵗ (Vector U len)
              let (buf', prog) ← pushFullBlocks pendingIn (rem ++ units.toList)
              let (sponge', extra) ← materializeBuf buf'
              pure ((units.toList, sponge'), prog ++ extra)] =
            𝒟[do
              let units ← $ᵗ (Vector U len)
              let pad' ← $ᵗ (Vector U (SpongeSize.R U - rem.length - len))
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let hrate : (rem ++ (units.toList ++ pad'.toList)).length = SpongeSize.R U := by
                simp; omega
              let st := stateFromRateList (rem ++ (units.toList ++ pad'.toList)) hrate cap
              pure ((units.toList,
                ({ state := st, absorbPos := 0, squeezePos := ⟨rem.length + len, by omega⟩ } :
                  CanonicalDuplexSponge U)), [(pendingIn, st)])] := by
          refine evalDist_bind_congr _ _ _ fun units => ?_
          have hlt' : (rem ++ units.toList).length < SpongeSize.R U := by simp; omega
          have hpos' : 0 < (rem ++ units.toList).length := by simp; omega
          rw [pushFullBlocks_of_lt pendingIn (rem ++ units.toList) hlt']
          simp only [mkSpongeBuffer, dite_eq_left hpos', pure_bind, List.nil_append]
          rw [materializeBuf_openBuf_eq pendingIn (rem ++ units.toList) hpos' hlt'
            (rem.length + len) (by simp)]
          have hsub : SpongeSize.R U - (rem.length + len) = SpongeSize.R U - rem.length - len := by
            omega
          simp only [bind_assoc]
          have hcastP := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
            (vectorCastEquiv (α := U) hsub.symm).bijective).bind_left
            (fun pad => do
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let hrate : ((rem ++ units.toList) ++ pad.toList).length = SpongeSize.R U := by
                simp; omega
              let st := stateFromRateList ((rem ++ units.toList) ++ pad.toList) hrate cap
              pure ((units.toList,
                ({ state := st, absorbPos := 0, squeezePos := ⟨rem.length + len, by omega⟩ } :
                  CanonicalDuplexSponge U)), [(pendingIn, st)]))).evalDist_eq
          rw [bind_map_left] at hcastP
          refine hcastP.symm.trans ?_
          refine congrArg (fun m => @evalDist _ _ _ ⊤ m) (bind_congr fun pad' =>
            bind_congr fun cap => ?_)
          have hst : stateFromRateList
              ((rem ++ units.toList) ++ ((vectorCastEquiv hsub.symm) pad').toList)
              (by simp; omega) cap =
              stateFromRateList (rem ++ (units.toList ++ pad'.toList))
                (by simp; omega) cap := by
            simp only [stateFromRateList, vectorCastEquiv, Equiv.coe_fn_mk, Vector.toList_cast,
              List.append_assoc]
          simp only [hst]
        refine hlhs.trans ?_
        have hrhs :
            𝒟[do
              let (sponge, extra) ← materializeBuf (.openBuf pendingIn rem hremPos hremLt)
              let r ← runRecorded (squeezeList sponge len)
              pure (r.1, extra ++ r.2)] =
            𝒟[do
              let pad ← $ᵗ (Vector U (SpongeSize.R U - rem.length))
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let hrate : (rem ++ pad.toList).length = SpongeSize.R U := by
                simp [Nat.add_sub_of_le hremLt.le]
              let st := stateFromRateList (rem ++ pad.toList) hrate cap
              pure (((pad.toList.take len),
                ({ state := st, absorbPos := 0, squeezePos := ⟨rem.length + len, by omega⟩ } :
                  CanonicalDuplexSponge U)), [(pendingIn, st)])] := by
          simp only [materializeBuf, bind_assoc, pure_bind]
          refine evalDist_bind_congr _ _ _ fun pad => ?_
          refine evalDist_bind_congr _ _ _ fun cap => ?_
          rw [runRecorded_squeezeList_within_rate _ rem.length len (by omega)]
          simp only [pure_bind, List.append_nil]
          have hdrop := stateFromRateList_drop_take rem pad.toList
            (by simp [Nat.add_sub_of_le hremLt.le]) cap
          rw [hdrop, List.take_append_of_le_length (by simp; omega)]
        rw [hrhs]
        have hlenSum : len + (SpongeSize.R U - rem.length - len) = SpongeSize.R U - rem.length := by
          omega
        have hpadCast := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
          (vectorCastEquiv (α := U) hlenSum).bijective).bind_left
          (fun pad => do
            let cap ← $ᵗ (Vector U (SpongeSize.C U))
            let hrate : (rem ++ pad.toList).length = SpongeSize.R U := by simp; omega
            let st := stateFromRateList (rem ++ pad.toList) hrate cap
            pure ((pad.toList.take len,
              ({ state := st, absorbPos := 0, squeezePos := ⟨rem.length + len, by omega⟩ } :
                CanonicalDuplexSponge U)), [(pendingIn, st)]))).evalDist_eq
        rw [bind_map_left] at hpadCast
        rw [← hpadCast]
        have hsplit := ((evalDistEq_iff_evalDist_eq.mpr
          (evalDist_uniform_vector_append (α := U) len
            (SpongeSize.R U - rem.length - len))).bind_left
          (fun pad => do
            let cap ← $ᵗ (Vector U (SpongeSize.C U))
            let hrate : (rem ++ pad.toList).length = SpongeSize.R U := by simp; omega
            let st := stateFromRateList (rem ++ pad.toList) hrate cap
            pure ((pad.toList.take len,
              ({ state := st, absorbPos := 0, squeezePos := ⟨rem.length + len, by omega⟩ } :
                CanonicalDuplexSponge U)), [(pendingIn, st)]))).evalDist_eq
        refine Eq.trans ?_ hsplit
        simp only [bind_assoc, pure_bind, Vector.toList_append]
        refine evalDist_bind_congr _ _ _ fun units => evalDist_bind_congr _ _ _ fun pad' => ?_
        have htk : (units.toList ++ pad'.toList).take len = units.toList := by simp
        simp only [htk]
      · have hge : SpongeSize.R U ≤ rem.length + len := Nat.le_of_not_lt hfit
        let d := SpongeSize.R U - rem.length
        let k := len - d
        have hdPos : 0 < d := by omega
        have hlenEq : d + k = len := by omega
        have hremAdd : rem.length + d = SpongeSize.R U := by omega
        have hcastU := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
          (vectorCastEquiv (α := U) hlenEq).bijective).bind_left
          (fun units => do
            let (buf', prog) ← pushFullBlocks pendingIn (rem ++ units.toList)
            let (sponge', extra) ← materializeBuf buf'
            pure ((units.toList, sponge'), prog ++ extra))).evalDist_eq
        rw [bind_map_left] at hcastU
        rw [← hcastU]
        simp only [vectorCastEquiv, Equiv.coe_fn_mk, Vector.toList_cast]
        rw [evalDist_uniform_vector_split d k (fun units => do
          let (buf', prog) ← pushFullBlocks pendingIn (rem ++ units)
          let (sponge', extra) ← materializeBuf buf'
          pure ((units, sponge'), prog ++ extra))]
        have hstepL :
            𝒟[do
              let head ← $ᵗ (Vector U d)
              let tail ← $ᵗ (Vector U k)
              let (buf', prog) ← pushFullBlocks pendingIn (rem ++ (head.toList ++ tail.toList))
              let (sponge', extra) ← materializeBuf buf'
              pure ((head.toList ++ tail.toList, sponge'), prog ++ extra)] =
            𝒟[do
              let head ← $ᵗ (Vector U d)
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let st := stateFromRateList (rem ++ head.toList) (by simp [hremAdd]) cap
              let tail ← $ᵗ (Vector U k)
              let (buf', restProg) ← pushFullBlocks st tail.toList
              let (sponge', extra) ← materializeBuf buf'
              pure ((head.toList ++ tail.toList, sponge'),
                (pendingIn, st) :: (restProg ++ extra))] := by
          refine evalDist_bind_congr _ _ _ fun head => ?_
          have hrateL : (rem ++ head.toList).length = SpongeSize.R U := by simp [hremAdd]
          let block : Vector U (SpongeSize.R U) :=
            ⟨(rem ++ head.toList).toArray, by simpa using hrateL⟩
          have hblockList : block.toList = rem ++ head.toList := by simp [block]
          have hrew : ∀ (tail : Vector U k),
              pushFullBlocks pendingIn (rem ++ (head.toList ++ tail.toList)) =
                pushFullBlocks pendingIn (block.toList ++ tail.toList) := fun tail => by
            rw [hblockList, List.append_assoc]
          simp only [hrew, pushFullBlocks_of_ge, bind_assoc, pure_bind, List.cons_append]
          have hswap := (OracleComp.EvalDistEq.bind_bind_swap
            ($ᵗ (Vector U k))
            (@SampleableType.vector U (FinEnum.SampleableType U) (SpongeSize.C U))
            (fun tail cap => do
              let st := stateEquiv (block, cap)
              let (buf', restProg) ← pushFullBlocks st tail.toList
              let (sponge', extra) ← materializeBuf buf'
              pure ((head.toList ++ tail.toList, sponge'),
                (pendingIn, st) :: (restProg ++ extra)))).evalDist_eq
          refine hswap.trans ?_
          exact ((evalDist_finEnum_vector (SpongeSize.C U)).bind_left _).evalDist_eq.trans
            (congrArg (fun m => @evalDist _ _ _ ⊤ m) (bind_congr fun cap => by
              have hst : stateEquiv (block, cap) =
                  stateFromRateList (rem ++ head.toList) hrateL cap := by
                have h1 := stateFromRateList_eq_stateEquiv block (by simp [hblockList, hrateL]) cap
                simpa only [hblockList] using h1.symm
              simp only [hst]))
        refine hstepL.trans ?_
        have hstepR :
            𝒟[do
              let (sponge, extra) ← materializeBuf (.openBuf pendingIn rem hremPos hremLt)
              let r ← runRecorded (squeezeList sponge len)
              pure (r.1, extra ++ r.2)] =
            𝒟[do
              let head ← $ᵗ (Vector U d)
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let st := stateFromRateList (rem ++ head.toList) (by simp [hremAdd]) cap
              let r ← runRecorded (squeezeList
                ({ state := st, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) } :
                  CanonicalDuplexSponge U) k)
              pure ((head.toList ++ r.1.1, r.1.2), (pendingIn, st) :: r.2)] := by
          simp only [materializeBuf, bind_assoc, pure_bind]
          refine evalDist_bind_congr _ _ _ fun head => evalDist_bind_congr _ _ _ fun cap => ?_
          have hrateL : (rem ++ head.toList).length = SpongeSize.R U := by
            rw [List.length_append, Vector.length_toList]; omega
          rw [← hlenEq, squeezeList_add, runRecorded_bind]
          rw [runRecorded_squeezeList_within_rate _ rem.length d (by omega)]
          have hdrop := stateFromRateList_drop_take rem head.toList hrateL cap
          have htk : (head.toList ++ cap.toList).take d = head.toList :=
            List.take_left' (by rw [Vector.length_toList])
          have hlast : (⟨rem.length + d, by omega⟩ : Fin (SpongeSize.R U + 1)) =
              Fin.last (SpongeSize.R U) := Fin.ext hremAdd
          simp only [hdrop, htk, hlast, bind_assoc, pure_bind, List.nil_append,
            List.singleton_append, runRecorded_bind, runRecorded_pure, List.append_nil]
        rw [hstepR]
        refine evalDist_bind_congr _ _ _ fun head => evalDist_bind_congr _ _ _ fun cap => ?_
        exact evalDist_uniform_pushFullBlocks_materialize_bind
          (stateFromRateList (rem ++ head.toList) (by simp [hremAdd]) cap) k
          (fun u s p => pure ((head.toList ++ u, s),
            (pendingIn, stateFromRateList (rem ++ head.toList) (by simp [hremAdd]) cap) :: p))

/-- **Buffered programmed squeeze law.** Sampling a uniform encoded word into any `SpongeBuffer`
and subsequently materializing any unemitted partial block matches materializing the buffer first
and running `recordedSqueeze`. Works for all lengths `len` and all buffer states, with no cursor
alignment assumption. -/
private theorem evalDist_uniform_pushBuffer_materialize (buf : SpongeBuffer U) (len : ℕ)
    (hclosed : ∀ s, buf = .closed s → s.squeezePos = Fin.last (SpongeSize.R U)) :
    (letI : MeasurableSpace
      (Vector U len × CanonicalDuplexSponge U × PermutationProgram U) := ⊤
    𝒟[do
      let units ← $ᵗ (Vector U len)
      let (buf', prog) ← pushBuffer buf units.toList
      let (sponge', extra) ← materializeBuf buf'
      pure (units, sponge', prog ++ extra)] =
    𝒟[do
      let (sponge, extra) ← materializeBuf buf
      let r ← recordedSqueeze sponge len
      pure (r.1, r.2.1, extra ++ r.2.2)]) := by
  let project := fun x : Vector U len × CanonicalDuplexSponge U × PermutationProgram U =>
    ((x.1.toList, x.2.1), x.2.2)
  have hinj : Function.Injective project := by
    intro a b hab
    simp only [project, Prod.mk.injEq] at hab
    exact Prod.ext (Vector.toList_inj.mp hab.1.1) (Prod.ext hab.1.2 hab.2)
  let : MeasurableSpace (Vector U len × CanonicalDuplexSponge U × PermutationProgram U) := ⊤
  let : MeasurableSpace ((List U × CanonicalDuplexSponge U) × PermutationProgram U) := ⊤
  have hemb : MeasurableEmbedding project :=
    ⟨hinj, Measurable.of_discrete, fun _ _ => MeasurableSet.of_discrete⟩
  apply hemb.map_injective
  rw [← evalDist_map_of_discrete, ← evalDist_map_of_discrete]
  have hl : project <$> (do
      let units ← $ᵗ (Vector U len)
      let (buf', prog) ← pushBuffer buf units.toList
      let (sponge', extra) ← materializeBuf buf'
      pure (units, sponge', prog ++ extra)) =
    (do
      let units ← $ᵗ (Vector U len)
      let (buf', prog) ← pushBuffer buf units.toList
      let (sponge', extra) ← materializeBuf buf'
      pure ((units.toList, sponge'), prog ++ extra)) := by
    simp only [project, map_bind, map_pure]
  have hr : project <$> (do
      let (sponge, extra) ← materializeBuf buf
      let r ← recordedSqueeze sponge len
      pure (r.1, r.2.1, extra ++ r.2.2)) =
    (do
      let (sponge, extra) ← materializeBuf buf
      let r ← runRecorded (squeezeList sponge len)
      pure (r.1, extra ++ r.2)) := by
    simp only [project, recordedSqueeze, squeezeList, runRecorded_map, map_bind, map_pure,
      bind_map_left, bind_assoc, pure_bind, Prod.map, id_eq]
  rw [hl, hr]
  exact evalDist_uniform_pushBuffer_materialize_list buf len hclosed

/-- Continuation form of `evalDist_uniform_pushBuffer_materialize`. -/
theorem evalDist_uniform_pushBuffer_materialize_bind {A : Type} (buf : SpongeBuffer U) (len : ℕ)
    (hclosed : ∀ s, buf = .closed s → s.squeezePos = Fin.last (SpongeSize.R U))
    (next : Vector U len → CanonicalDuplexSponge U → PermutationProgram U → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let units ← $ᵗ (Vector U len)
      let (buf', prog) ← pushBuffer buf units.toList
      let (sponge', extra) ← materializeBuf buf'
      next units sponge' (prog ++ extra)] =
    𝒟[do
      let (sponge, extra) ← materializeBuf buf
      let r ← recordedSqueeze sponge len
      next r.1 r.2.1 (extra ++ r.2.2)]) := by
  let : MeasurableSpace A := ⊤
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_uniform_pushBuffer_materialize buf len hclosed)).bind_left
    (fun x => next x.1 x.2.1 x.2.2)).evalDist_eq
  simpa only [bind_assoc, pure_bind] using h

end Buffered

end Interactive.DuplexSponge.ProgrammedSqueeze
