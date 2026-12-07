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
# Uniform programmed blocks and recorded squeezing

A squeeze whose forward calls receive independent uniform full states, with every call recorded
as a forward edge, has the same joint law as a uniform encoded word followed by
`programBlocks`. The comparison retains the encoded word, the final sponge and every edge.
Programming begins at an exhausted squeeze cursor; zero-length output preserves the sponge.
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
def readStep (sponge : CanonicalDuplexSponge U) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
      (U × CanonicalDuplexSponge U) := do
  let next ← if sponge.squeezePos.val = (SpongeSize.R U) then do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      pure ({ state := state, absorbPos := 0, squeezePos := 0 } : CanonicalDuplexSponge U)
    else pure { sponge with absorbPos := 0 }
  pure (next.state[next.squeezePos.val], { next with squeezePos := next.squeezePos + 1 })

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
  simp only [squeezeList, DuplexSponge.squeeze, readStep, pure_bind]
  split <;> simp [SpongeState.get, Vector.toList_cast, Vector.toList_append]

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
    simp only [readStep, ite_eq_right (Nat.ne_of_lt hpos), pure_bind, hnext]
    rw [ih (pos + 1) (by omega)]
    have hstate : pos < state.toList.length := by
      simpa using hpos.trans (SpongeSize.R_lt_N (U := U))
    rw [List.drop_eq_getElem_cons hstate, List.take_succ_cons]
    simp only [pure_bind, Vector.getElem_toList, Nat.add_assoc, Nat.add_comm 1 len]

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
    simp only [squeezeList_succ, readStep, hpos, Fin.val_last, ↓reduceIte,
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

section RateBlocks

/-- Recover the fixed-length vector represented by the rate-block sampler's list subtype. -/
def blockVector {m : ℕ}
    (blocks : {blocks : List (Vector U (SpongeSize.R U)) // blocks.length = m}) :
    Vector (Vector U (SpongeSize.R U)) m :=
  ⟨blocks.1.toArray, by simp [blocks.2]⟩

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- The vector wrapper retains exactly the sampled rate-block list. -/
@[simp] private theorem blockVector_toList {m : ℕ}
    (blocks : {blocks : List (Vector U (SpongeSize.R U)) // blocks.length = m}) :
    (blockVector blocks).toList = blocks.1 := by
  simp [blockVector]

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- A head rate block is represented by vector prepending. -/
private theorem blockVector_cons {m : ℕ} (head : Vector U (SpongeSize.R U))
    (tail : List (Vector U (SpongeSize.R U))) (h : tail.length = m) :
    blockVector ⟨head :: tail, by simp [h]⟩ =
      (blockVector ⟨tail, h⟩).insertIdx 0 head := by
  apply Vector.toList_inj.mp
  simp only [blockVector_toList, Vector.toList_insertIdx, List.insertIdx_zero]

/-- The padded-block sampler with its exact-length result exposed as a vector. A proof device,
noncomputable through the uniform unit sampler `SampleableType.ofFintype`. -/
noncomputable def rateBlocksVector (m : ℕ) (units : List U) :
    ProbComp (Vector (Vector U (SpongeSize.R U)) m) :=
  blockVector <$> rateBlocksFromUnits m units

omit [VCVCompatible U] in
/-- No rate blocks are needed when the requested block count is zero. -/
@[simp] private theorem rateBlocksVector_zero (units : List U) :
    rateBlocksVector (U := U) 0 units = pure #v[] := by
  simp [rateBlocksVector, rateBlocksFromUnits, blockVector]

omit [VCVCompatible U] in
/-- A complete first rate block is copied exactly, with no padding draw. -/
private theorem rateBlocksVector_full (m : ℕ) (head : Vector U (SpongeSize.R U)) (tail : List U) :
    rateBlocksVector (m + 1) (head.toList ++ tail) = (do
      let blocks ← rateBlocksVector (U := U) m tail
      pure (blocks.insertIdx 0 head)) := by
  simp only [rateBlocksVector, rateBlocksFromUnits, Vector.length_toList, List.take_left',
    ↓reduceDIte, List.get_eq_getElem, Vector.getElem_toList, Vector.ofFn_getElem,
    List.drop_left', bind_pure_comp, pure_bind, Functor.map_map, Vector.insertIdx_zero]
  congr 1
  funext blocks
  apply Vector.toList_inj.mp
  simp [blockVector]

omit [VCVCompatible U] in
/-- A short final block receives exactly the missing number of fresh padding units. -/
private theorem rateBlocksVector_partial (m len : ℕ) (head : Vector U len)
    (hlen : len < (SpongeSize.R U)) :
    rateBlocksVector (U := U) (m + 1) head.toList = (do
      let pad ← uniformSample (Vector U ((SpongeSize.R U) - len))
        (h := sampleableVector U _)
      let blocks ← rateBlocksVector (U := U) m []
      pure (blocks.insertIdx 0 ((head ++ pad).cast (Nat.add_sub_of_le hlen.le)))) := by
  have ht : head.toList.take (SpongeSize.R U) = head.toList :=
    List.take_of_length_le (by simpa using hlen.le)
  have hd : head.toList.drop (SpongeSize.R U) = [] :=
    List.drop_of_length_le (by simpa using hlen.le)
  simp only [rateBlocksVector, rateBlocksFromUnits, List.length_take,
    Vector.length_toList, Nat.min_eq_right hlen.le, dite_eq_right hlen.ne]
  simp only [map_bind, pure_bind, map_pure]
  congr! 2 <;> simp_all only [List.get_eq_getElem, bind_pure_comp,
    Vector.insertIdx_zero, Functor.map_map, List.take_eq_self_iff, List.drop_eq_nil_iff,
    Vector.length_toList, List.length_take, Nat.min_eq_right hlen.le]
  · have hidx : (head.toList.take (SpongeSize.R U)).length = len := by
      simp [Nat.min_eq_right hlen.le]
    let sampler (k : ℕ) : SampleableType (Vector U (SpongeSize.R U - k)) :=
      sampleableVector U _
    change HEq (sampler (head.toList.take (SpongeSize.R U)).length) (sampler len)
    rw [hidx]
  · rename_i pad₁ pad₂ hpad
    have hp := vectorToList_heq (by simp [Nat.min_eq_right hlen.le]) pad₁ pad₂ hpad
    rw [List.drop_of_length_le (by simpa using hlen.le)]
    congr 1
    funext blocks
    rw [blockVector_cons _ _ blocks.2]
    simp only [Vector.insertIdx_zero]
    congr 2
    ext j
    simp [hp,
      List.take_of_length_le (show head.toList.length ≤ (SpongeSize.R U) by simpa using hlen.le)]
    simp only [← Vector.toList_append, Vector.getElem_toList]

/-- A uniform encoded word and the padding sampler jointly form uniform rate blocks. The word
remains exactly the requested prefix of the flattened blocks. -/
private theorem evalDist_uniform_rateBlocks_bind {A : Type} (m len : ℕ)
    (hlen : len ≤ m * (SpongeSize.R U))
    (next : List U → Vector (Vector U (SpongeSize.R U)) m → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let units ← $ᵗ (Vector U len)
      let blocks ← rateBlocksVector (U := U) m units.toList
      next units.toList blocks] =
    𝒟[do
      let blocks ← $ᵗ (Vector (Vector U (SpongeSize.R U)) m)
      next ((blocks.toList.flatMap Vector.toList).take len) blocks]) := by
  let : MeasurableSpace A := ⊤
  induction m generalizing len with
  | zero =>
    have hzero : len = 0 := by omega
    subst len
    simp only [rateBlocksVector_zero, pure_bind]
    rw [evalDist_uniform_vector_zero_bind, evalDist_uniform_vector_zero_bind]
    simp
  | succ m ih =>
    rw [evalDist_uniform_vector_cons_bind (α := Vector U (SpongeSize.R U)) m]
    by_cases hfull : (SpongeSize.R U) ≤ len
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfull
      rw [evalDist_uniform_vector_split (SpongeSize.R U) k (fun units => do
        let blocks ← rateBlocksVector (U := U) (m + 1) units
        next units blocks)]
      simp only [rateBlocksVector_full, bind_assoc, pure_bind]
      refine evalDist_bind_congr _ _ _ fun head => ?_
      have hk : k ≤ m * (SpongeSize.R U) := by
        rw [Nat.succ_mul] at hlen
        omega
      have h := ih k hk (fun units tail => next (head.toList ++ units)
        (tail.insertIdx 0 head))
      have ht (tail : List U) : (head.toList ++ tail).take ((SpongeSize.R U) + k) =
          head.toList ++ tail.take k := by
        simpa only [Vector.length_toList] using List.take_length_add_append (l₁ := head.toList) k
      simpa only [Vector.toList_insertIdx, List.insertIdx_zero, List.flatMap_cons,
        ht] using h
    · have hshort : len < (SpongeSize.R U) := Nat.lt_of_not_ge hfull
      simp only [rateBlocksVector_partial m len _ hshort, bind_assoc, pure_bind]
      calc
        _ = 𝒟[do
            let units ← $ᵗ (Vector U len)
            let pad ← $ᵗ (Vector U ((SpongeSize.R U) - len))
            let tail ← $ᵗ (Vector (Vector U (SpongeSize.R U)) m)
            next units.toList (tail.insertIdx 0
              ((units ++ pad).cast (Nat.add_sub_of_le hshort.le)))] := by
          refine evalDist_bind_congr _ _ _ fun units => ?_
          let : MeasurableSpace (Vector U ((SpongeSize.R U) - len)) := ⊤
          have hpad : 𝒟[uniformSample (Vector U ((SpongeSize.R U) - len))
              (h := sampleableVector U _)] =
              𝒟[$ᵗ (Vector U ((SpongeSize.R U) - len))] :=
            SampleableType.evalDist_uniformSample_inst_irrel _ _
          refine (((evalDistEq_iff_evalDist_eq.mpr hpad).bind_left _).evalDist_eq).trans ?_
          refine evalDist_bind_congr _ _ _ fun pad => ?_
          have h := ih 0 (Nat.zero_le _) (fun _ tail => next units.toList
            (tail.insertIdx 0 ((units ++ pad).cast (Nat.add_sub_of_le hshort.le))))
          rw [evalDist_uniform_vector_zero_bind] at h
          simpa using h
        _ = _ := by
          have h := evalDist_uniform_vector_complete len (SpongeSize.R U) hshort.le
            (fun units head => do
              let tail ← $ᵗ (Vector (Vector U (SpongeSize.R U)) m)
              next units (tail.insertIdx 0 head))
          have ht (head : Vector U (SpongeSize.R U)) (tail : List U) :
              (head.toList ++ tail).take len = head.toList.take len :=
            List.take_append_of_le_length (by simpa using hshort.le)
          simpa only [Vector.toList_insertIdx, List.insertIdx_zero, List.flatMap_cons, ht]
            using h

end RateBlocks

/-- A rate segment and a capacity segment together are exactly one full state. -/
def stateEquiv : Vector U (SpongeSize.R U) × Vector U (SpongeSize.C U) ≃ CanonicalSpongeState U :=
  (Vector.appendEquiv (SpongeSize.R U) (SpongeSize.C U)).trans
    (vectorCastEquiv (SpongeSize.R_plus_C_eq_N U))

/-- Pairing rate and capacity vectors coordinatewise gives the complete full-state vector. -/
def statesEquiv (m : ℕ) :
    Vector (Vector U (SpongeSize.R U)) m × Vector (Vector U (SpongeSize.C U)) m ≃
      Vector (CanonicalSpongeState U) m :=
  (vectorZipEquiv m).trans (vectorMapEquiv m (stateEquiv (U := U)))

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- The state-vector bijection is the deterministic construction used by programming. -/
private theorem statesEquiv_apply (m : ℕ) (rates : Vector (Vector U (SpongeSize.R U)) m)
    (capacities : Vector (Vector U (SpongeSize.C U)) m) :
    statesEquiv m (rates, capacities) = Vector.ofFn (fun j =>
      (rates.get j ++ capacities.get j).cast (SpongeSize.R_plus_C_eq_N U)) := by
  ext j
  simp [statesEquiv, vectorZipEquiv, vectorMapEquiv, stateEquiv, Vector.appendEquiv,
    vectorCastEquiv, Vector.get]

omit [SpongeUnit U] [FinEnum U] in
/-- Independent uniform rates and capacities jointly yield independent uniform full states. -/
private theorem evalDist_uniform_states (m : ℕ) :
    (letI : MeasurableSpace (Vector (CanonicalSpongeState U) m) := ⊤
    𝒟[do
      let rates ← $ᵗ (Vector (Vector U (SpongeSize.R U)) m)
      let capacities ← $ᵗ (Vector (Vector U (SpongeSize.C U)) m)
      pure (statesEquiv m (rates, capacities))] =
    𝒟[$ᵗ (Vector (CanonicalSpongeState U) m)]) := by
  let : MeasurableSpace (Vector (CanonicalSpongeState U) m) := ⊤
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := Vector (Vector U (SpongeSize.R U)) m × Vector (Vector U (SpongeSize.C U)) m)
    (statesEquiv (U := U) m).bijective).evalDist_eq
  simpa only [uniform_prod, map_bind, map_pure] using h

/-- The rate units exposed by a chronological list of full states. -/
def stateUnits (states : List (CanonicalSpongeState U)) : List U :=
  states.flatMap (fun state => state.toList.take (SpongeSize.R U))

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- Projecting the rate segments of the paired full states recovers exactly the rate blocks. -/
private theorem stateUnits_statesEquiv (m : ℕ) (rates : Vector (Vector U (SpongeSize.R U)) m)
    (capacities : Vector (Vector U (SpongeSize.C U)) m) :
    stateUnits (statesEquiv m (rates, capacities)).toList =
      rates.toList.flatMap Vector.toList := by
  have h : (statesEquiv m (rates, capacities)).map
      (fun state => state.toList.take (SpongeSize.R U)) = rates.map Vector.toList := by
    rw [statesEquiv_apply]
    ext j
    simp [Vector.get, Vector.toList_cast, Vector.toList_append]
  have hl := congrArg (fun v : Vector (List U) m => v.toList.flatten) h
  simpa only [stateUnits, Vector.toList_map, List.flatMap_def] using hl

omit [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- The deterministic programming core is the full-state edge-path construction. -/
private theorem programBlocksFromSamples_eq_finish {m len : ℕ} (sponge : CanonicalDuplexSponge U)
    (rates : Vector (Vector U (SpongeSize.R U)) m)
    (capacities : Vector (Vector U (SpongeSize.C U)) m) :
    programBlocksFromSamples (len := len) sponge rates capacities =
      finishProgram sponge len (statesEquiv m (rates, capacities)).toList := by
  simp only [programBlocksFromSamples, statesEquiv_apply]
  rfl

/-- A uniform encoded word followed by block programming, as a list-valued joint law. A proof
device, noncomputable through the uniform unit sampler `SampleableType.ofFintype`. -/
noncomputable def uniformProgram (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    ProbComp (List U × ProgramBlocksOutput U) := do
  let units ← $ᵗ (Vector U len)
  let output ← programBlocks len sponge units
  pure (units.toList, output)

/-- Block programming samples its rate blocks and its capacities independently. -/
private theorem evalDist_uniformProgram_capacities (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    (letI : MeasurableSpace (List U × ProgramBlocksOutput U) := ⊤
    𝒟[uniformProgram sponge len] = 𝒟[do
      let units ← $ᵗ (Vector U len)
      let rates ← rateBlocksVector (U := U) (Nat.ceil ((len : ℚ) / SpongeSize.R U)) units.toList
      let capacities ← $ᵗ (Vector (Vector U (SpongeSize.C U))
        (Nat.ceil ((len : ℚ) / SpongeSize.R U)))
      pure (units.toList, programBlocksFromSamples (len := len) sponge rates capacities)]) := by
  let : MeasurableSpace (List U × ProgramBlocksOutput U) := ⊤
  unfold uniformProgram programBlocks rateBlocksVector
  refine evalDist_bind_congr _ _ _ fun units => ?_
  simp only [bind_assoc, bind_map_left, pure_bind]
  refine evalDist_bind_congr _ _ _ fun blocks => ?_
  obtain ⟨blocks, hblocks⟩ := blocks
  let : MeasurableSpace (Vector (Vector U (SpongeSize.C U))
    (Nat.ceil ((len : ℚ) / SpongeSize.R U))) := ⊤
  refine ((evalDistEq_iff_evalDist_eq.mpr ?_).bind_left _).evalDist_eq
  exact SampleableType.evalDist_uniformSample_inst_irrel _ _

/-- The complete programmed output is obtained from IID full states, retaining the encoded word,
final sponge and every edge. -/
private theorem evalDist_uniformProgram_states (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (hlen : len ≤ Nat.ceil ((len : ℚ) / SpongeSize.R U) * (SpongeSize.R U)) :
    (letI : MeasurableSpace (List U × ProgramBlocksOutput U) := ⊤
    𝒟[uniformProgram sponge len] = 𝒟[do
      let states ← $ᵗ (Vector (CanonicalSpongeState U) (Nat.ceil ((len : ℚ) / SpongeSize.R U)))
      pure ((stateUnits states.toList).take len, finishProgram sponge len states.toList)]) := by
  let : MeasurableSpace (List U × ProgramBlocksOutput U) := ⊤
  rw [evalDist_uniformProgram_capacities sponge len]
  rw [evalDist_uniform_rateBlocks_bind _ len hlen (fun units rates => do
    let capacities ← $ᵗ (Vector (Vector U (SpongeSize.C U))
      (Nat.ceil ((len : ℚ) / SpongeSize.R U)))
    pure (units, programBlocksFromSamples (len := len) sponge rates capacities))]
  have h := ((evalDistEq_iff_evalDist_eq.mpr (evalDist_uniform_states (U := U)
    (Nat.ceil ((len : ℚ) / SpongeSize.R U)))).bind_left
    (fun states => (pure ((stateUnits states.toList).take len,
      finishProgram sponge len states.toList) : ProbComp (List U × ProgramBlocksOutput
        U)))).evalDist_eq
  simpa only [stateUnits_statesEquiv, programBlocksFromSamples_eq_finish,
    bind_assoc, pure_bind] using h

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

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- The positive cursor agrees with the actual position within a short first block. -/
private theorem squeezePosAfterPositive_short (len : ℕ) (hlen : 0 < len)
    (hshort : len ≤ (SpongeSize.R U)) :
    squeezePosAfterPositive (U := U) len hlen = ⟨len, by omega⟩ := by
  apply Fin.ext
  simp only [squeezePosAfterPositive]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- Removing a whole rate block leaves the final positive cursor unchanged. -/
private theorem squeezePosAfterPositive_add_rate (len : ℕ) (hlen : 0 < len) :
    squeezePosAfterPositive (U := U) ((SpongeSize.R U) + len) (by omega) =
      squeezePosAfterPositive (U := U) len hlen := by
  apply Fin.ext
  simp only [squeezePosAfterPositive]
  rw [show (SpongeSize.R U) + len - 1 = (SpongeSize.R U) + (len - 1) by omega,
    Nat.add_mod_left]

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- A full-state prefix has exactly one rate block. -/
private theorem state_rate_length (state : CanonicalSpongeState U) :
    (state.toList.take (SpongeSize.R U)).length = (SpongeSize.R U) := by
  simp

/-- Joint result represented by a supplied sequence of full-state replies. -/
def stateResult (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (states : List (CanonicalSpongeState U)) :
    (List U × CanonicalDuplexSponge U) × PermutationProgram U :=
  (((stateUnits states).take len, (finishProgram sponge len states).sponge),
    (finishProgram sponge len states).program)

omit [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- Prepending a fresh full state contributes its rate prefix and precisely its forward edge. -/
private theorem stateResult_cons (sponge : CanonicalDuplexSponge U) (state : CanonicalSpongeState U)
    (states : List (CanonicalSpongeState U)) (len : ℕ) (hlen : 0 < len) :
    stateResult sponge ((SpongeSize.R U) + len) (state :: states) =
      let rest := stateResult
        ({ state := state, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) } :
          CanonicalDuplexSponge U) len states
      ((state.toList.take (SpongeSize.R U) ++ rest.1.1, rest.1.2),
        (sponge.state, state) :: rest.2) := by
  have hpositive : 0 < (SpongeSize.R U) + len := by omega
  have ht : ((state.toList.take (SpongeSize.R U)) ++ stateUnits states).take
      ((SpongeSize.R U) + len) = state.toList.take (SpongeSize.R U) ++ (stateUnits states).take
        len := by
    simpa only [state_rate_length] using
      List.take_length_add_append (l₁ := state.toList.take (SpongeSize.R U)) len
  simp only [stateResult, stateUnits, List.flatMap_cons] at ht ⊢
  simp only [ht, finishProgram, dite_eq_right (Nat.ne_of_gt hpositive),
    dite_eq_right (Nat.ne_of_gt hlen), List.getLastD_cons,
    squeezePosAfterPositive_add_rate len hlen, List.zip_cons_cons]

omit [FinEnum U] in
/-- IID interpretation of an actual positive squeeze is sampling its complete full-state path.
The two bounds specify exactly the number of forward calls, including a partial final block. -/
private theorem evalDist_runRecorded_squeeze_positive (sponge : CanonicalDuplexSponge U)
    (m len : ℕ) (hlow : m * (SpongeSize.R U) < len)
    (hhigh : len ≤ (m + 1) * (SpongeSize.R U))
    (hpos : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    (letI : MeasurableSpace ((List U × CanonicalDuplexSponge U) × PermutationProgram U) := ⊤
    𝒟[runRecorded (squeezeList sponge len)] =
    𝒟[do
      let states ← $ᵗ (Vector (CanonicalSpongeState U) (m + 1))
      pure (stateResult sponge len states.toList)]) := by
  let : MeasurableSpace ((List U × CanonicalDuplexSponge U) × PermutationProgram U) := ⊤
  induction m generalizing sponge len with
  | zero =>
    have hlen : 0 < len := by simpa using hlow
    have hshort : len ≤ (SpongeSize.R U) := by simpa using hhigh
    rw [squeezeList_full_short sponge len hlen hshort hpos]
    rw [evalDist_uniform_vector_cons_bind (α := CanonicalSpongeState U) 0]
    simp only [runRecorded_bind, runRecorded_query, runRecorded_pure, bind_assoc, pure_bind]
    refine evalDist_bind_congr _ _ _ fun state => ?_
    rw [evalDist_uniform_vector_zero_bind]
    simp only [Vector.toList_insertIdx, List.insertIdx_zero, Vector.toList_empty,
      List.append_nil]
    congr 2
    simp [stateResult, stateUnits, finishProgram, Nat.ne_of_gt hlen,
      squeezePosAfterPositive_short len hlen hshort, List.take_take, Nat.min_eq_left hshort]
  | succ m ih =>
    have hr : (SpongeSize.R U) ≤ len := by nlinarith [(SpongeSize.R_pos U)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hklo : m * (SpongeSize.R U) < k := by nlinarith
    have hkhi : k ≤ (m + 1) * (SpongeSize.R U) := by nlinarith
    have hkpos : 0 < k := by nlinarith
    rw [squeezeList_full_block sponge k hpos]
    rw [evalDist_uniform_vector_cons_bind (α := CanonicalSpongeState U) (m + 1)]
    simp only [runRecorded_bind, runRecorded_query, runRecorded_pure, bind_assoc, pure_bind,
      List.append_nil, List.singleton_append]
    refine evalDist_bind_congr _ _ _ fun state => ?_
    have h := ((evalDistEq_iff_evalDist_eq.mpr
      (ih ({ state := state, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) } :
        CanonicalDuplexSponge U) k hklo hkhi rfl)).bind_left
      (fun result => (pure ((state.toList.take (SpongeSize.R U) ++ result.1.1, result.1.2),
        (sponge.state, state) :: result.2) :
          ProbComp ((List U × CanonicalDuplexSponge U) × PermutationProgram U)))).evalDist_eq
    simpa only [Vector.toList_insertIdx, List.insertIdx_zero,
      stateResult_cons sponge state _ k hkpos, bind_assoc, pure_bind] using h

/-- Recorded squeezing with independent full-state replies. The chronological edge list is
retained alongside the encoded output and final sponge, without installing any permutation. A proof
device, noncomputable through `runRecorded`. -/
noncomputable def recordedSqueeze (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    ProbComp (Vector U len × ProgramBlocksOutput U) := do
  let result ← runRecorded (sponge.squeeze len)
  pure (result.1.1, ⟨result.1.2, result.2⟩)

omit [FinEnum U] in
/-- Zero-length recorded squeezing leaves the sponge untouched and records no edges. -/
private theorem recordedSqueeze_zero (sponge : CanonicalDuplexSponge U) :
    recordedSqueeze sponge 0 = pure (#v[], ⟨sponge, []⟩) := by
  simp [recordedSqueeze, DuplexSponge.squeeze]

omit [FinEnum U] in
/-- The list and vector presentations of recorded squeezing are the same computation. -/
private theorem recordedSqueeze_toList (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    (fun result => (result.1.toList, result.2)) <$> recordedSqueeze sponge len =
      (fun result => (result.1.1, (⟨result.1.2, result.2⟩ : ProgramBlocksOutput U))) <$>
        runRecorded (squeezeList sponge len) := by
  simp [recordedSqueeze, squeezeList, runRecorded_bind, map_eq_bind_pure_comp]

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- The ceiling block count covers the requested output length. -/
private theorem ceil_blocks_upper (len : ℕ) :
    len ≤ Nat.ceil ((len : ℚ) / (SpongeSize.R U)) * (SpongeSize.R U) := by
  have hr : (0 : ℚ) < (SpongeSize.R U) := by exact_mod_cast (SpongeSize.R_pos U)
  have h := (div_le_iff₀ hr).mp (Nat.le_ceil ((len : ℚ) / (SpongeSize.R U)))
  exact_mod_cast h

omit [SpongeUnit U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- A positive ceiling count is minimal: deleting its final block would be too short. -/
private theorem ceil_blocks_lower (len : ℕ) :
    Nat.ceil ((len : ℚ) / (SpongeSize.R U)) = 0 ∨
      (Nat.ceil ((len : ℚ) / (SpongeSize.R U)) - 1) * (SpongeSize.R U) < len := by
  by_cases h : Nat.ceil ((len : ℚ) / (SpongeSize.R U)) = 0
  · exact Or.inl h
  · right
    have hr : (0 : ℚ) < (SpongeSize.R U) := by exact_mod_cast (SpongeSize.R_pos U)
    have hlt : Nat.ceil ((len : ℚ) / (SpongeSize.R U)) - 1 <
        Nat.ceil ((len : ℚ) / (SpongeSize.R U)) := by omega
    have hq := (lt_div_iff₀ hr).mp (Nat.lt_ceil.mp hlt)
    exact_mod_cast hq

/-- Uniform programming equals recorded squeezing with IID full-state replies. Only cursor
alignment is required, and it is unnecessary for zero-length output. -/
private theorem evalDist_uniformProgram_recorded (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (hcursor : sponge.squeezePos = Fin.last (SpongeSize.R U) ∨ len = 0) :
    (letI : MeasurableSpace (List U × ProgramBlocksOutput U) := ⊤
    𝒟[uniformProgram sponge len] =
      𝒟[(fun result => (result.1.toList, result.2)) <$> recordedSqueeze sponge len]) := by
  let : MeasurableSpace (List U × ProgramBlocksOutput U) := ⊤
  rw [evalDist_uniformProgram_states sponge len (ceil_blocks_upper len)]
  rcases Nat.eq_zero_or_pos len with hzero | hlen
  · subst len
    have hm : Nat.ceil (((0 : ℕ) : ℚ) / (SpongeSize.R U)) = 0 := by simp
    rw [hm, evalDist_uniform_vector_zero_bind]
    simp [recordedSqueeze_zero, finishProgram, stateUnits]
  · have hpos := hcursor.resolve_right (Nat.ne_of_gt hlen)
    obtain hm | hlo := ceil_blocks_lower (U := U) len
    · have := ceil_blocks_upper (U := U) len
      rw [hm] at this
      omega
    obtain ⟨k, hk⟩ : ∃ k, Nat.ceil ((len : ℚ) / (SpongeSize.R U)) = k + 1 := by
      refine ⟨Nat.ceil ((len : ℚ) / (SpongeSize.R U)) - 1, ?_⟩
      have := ceil_blocks_upper (U := U) len
      have hne : Nat.ceil ((len : ℚ) / (SpongeSize.R U)) ≠ 0 := by
        intro h0
        rw [h0] at this
        omega
      omega
    have hupper := ceil_blocks_upper (U := U) len
    rw [hk] at hlo hupper ⊢
    rw [recordedSqueeze_toList]
    have h := ((evalDistEq_iff_evalDist_eq.mpr
      (evalDist_runRecorded_squeeze_positive sponge k len (by simpa using hlo) hupper
        hpos)).bind_left
      (fun result => (pure (result.1.1, (⟨result.1.2, result.2⟩ : ProgramBlocksOutput U)) :
        ProbComp (List U × ProgramBlocksOutput U)))).evalDist_eq
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, stateResult]
      using h.symm

/-- A fresh uniform encoded word followed by `programBlocks` has precisely the joint law of
squeezing with IID full-state replies and recorded chronological forward edges. -/
private theorem evalDist_uniform_programBlocks (len : ℕ) (sponge : CanonicalDuplexSponge U)
    (hcursor : sponge.squeezePos = Fin.last (SpongeSize.R U) ∨ len = 0) :
    (letI : MeasurableSpace (Vector U len × ProgramBlocksOutput U) := ⊤
    𝒟[do
      let encoded ← $ᵗ (Vector U len)
      let output ← programBlocks len sponge encoded
      pure (encoded, output)] =
      𝒟[recordedSqueeze sponge len]) := by
  let project := fun result : Vector U len × ProgramBlocksOutput U =>
    (result.1.toList, result.2)
  have hinj : Function.Injective project :=
    Function.Injective.prodMap (fun _ _ h => Vector.toList_inj.mp h) Function.injective_id
  have h := evalDist_uniformProgram_recorded sponge len hcursor
  let : MeasurableSpace (Vector U len × ProgramBlocksOutput U) := ⊤
  let : MeasurableSpace (List U × ProgramBlocksOutput U) := ⊤
  have hemb : MeasurableEmbedding project :=
    ⟨hinj, Measurable.of_discrete, fun _ _ => MeasurableSet.of_discrete⟩
  apply hemb.map_injective
  have hl : project <$> (do
      let encoded ← $ᵗ (Vector U len)
      let output ← programBlocks len sponge encoded
      pure (encoded, output)) = uniformProgram sponge len := by
    simp [uniformProgram, project, map_eq_bind_pure_comp]
  rw [← evalDist_map_of_discrete, ← evalDist_map_of_discrete, hl]
  exact h

/-- Continuation form of the exact joint programmed-squeeze law. -/
theorem evalDist_uniform_programBlocks_bind {A : Type} (len : ℕ)
    (sponge : CanonicalDuplexSponge U)
    (hcursor : sponge.squeezePos = Fin.last (SpongeSize.R U) ∨ len = 0)
    (next : Vector U len → ProgramBlocksOutput U → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let encoded ← $ᵗ (Vector U len)
      let output ← programBlocks len sponge encoded
      next encoded output] =
    𝒟[do
      let result ← recordedSqueeze sponge len
      next result.1 result.2]) := by
  let : MeasurableSpace A := ⊤
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_uniform_programBlocks len sponge hcursor)).bind_left
    (fun result => next result.1 result.2)).evalDist_eq
  simpa only [bind_assoc, pure_bind] using h

end Interactive.DuplexSponge.ProgrammedSqueeze
