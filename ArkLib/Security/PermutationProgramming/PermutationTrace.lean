/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Conditional permutation answers for the conditional-permutation coupling

A compatible trace specifies the law of the remaining permutation in both query directions.
-/

@[expose] public section

section

open OracleSpec OracleComp MeasureTheory

namespace OracleComp.PermutationTrace

open PermutationConditioning OracleComp.UniformPreimage

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The two directions use one and the same underlying permutation. -/
def reply (p : Equiv.Perm α) : QueryImpl ((α →ₒ α) + (α →ₒ α)) Id where
  toFun
  | .inl x => p x
  | .inr y => p.symm y

/-- Normalize either query direction to a forward edge. -/
def edge (q : (α ⊕ α)) : ((α →ₒ α) + (α →ₒ α)).Range q → α × α :=
  match q with
  | .inl x => fun y => (x, y)
  | .inr y => fun x => (x, y)

omit [Fintype α] [DecidableEq α] in
/-- An answer is correct exactly when its normalized edge belongs to the permutation. -/
private theorem reply_eq_iff (p : Equiv.Perm α) (q : (α ⊕ α))
    (r : ((α →ₒ α) + (α →ₒ α)).Range q) :
    reply p q = r ↔ p (edge q r).1 = (edge q r).2 := by
  cases q with
  | inl x => rfl
  | inr y => exact p.symm_apply_eq.trans eq_comm

/-- A trace is compatible if it admits at least one permutation completion. Repeated edges
are allowed, so repeated or cross-direction queries need no special-case semantics. -/
structure Trace (α : Type) where
  edges : List (α × α)
  compatible : Nonempty (Extensions edges)

/-- Recording an answer from a compatible completion preserves compatibility. -/
def record (t : Trace α) (q : (α ⊕ α)) (p : Extensions t.edges) :
    Trace α :=
  ⟨edge q (reply p.1 q) :: t.edges, ⟨⟨p.1, by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (reply_eq_iff p.1 q _).mp rfl
    · exact p.2 e he⟩⟩⟩

/-- One-step disintegration, retaining both the answer and the entire installed permutation.
It holds for arbitrary forward/inverse queries, including repeated and adaptive queries. -/
private theorem bind_uniformExtensions_record (t : Trace α) (q : (α ⊕ α))
    {β : Type} [MeasurableSpace β]
    (k : ((α →ₒ α) + (α →ₒ α)).Range q → Equiv.Perm α → ProbComp β) :
    𝒟[uniformExtensions t.edges t.compatible >>= fun p =>
      uniformExtensions (record t q p).edges (record t q p).compatible >>=
        fun p' => k (reply p.1 q) p'.1] =
    𝒟[uniformExtensions t.edges t.compatible >>= fun p => k (reply p.1 q) p.1] := by
  classical
  let observe := fun p : Extensions t.edges => reply p.1 q
  let := t.compatible
  let := SampleableType.ofFintype (Extensions t.edges)
  refine Eq.trans ?_ (bind_uniform_fiber_observe observe (fun a p => k a p.1))
  refine evalDist_bind_congr _ _ _ fun p => ?_
  let fiberEquiv : Preimage observe (observe p) ≃ Extensions (record t q p).edges :=
    { toFun := fun u => ⟨u.1.1, by
        intro edge he
        rcases List.mem_cons.mp he with rfl | he
        · exact (reply_eq_iff u.1.1 q _).mp u.2
        · exact u.1.2 edge he⟩
      invFun := fun u => ⟨⟨u.1, fun edge he => u.2 edge (List.mem_cons_of_mem _ he)⟩,
        (reply_eq_iff u.1 q _).mpr (u.2 _ (List.mem_cons_self ..))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := preimage_apply_nonempty observe p
  let := (record t q p).compatible
  let := SampleableType.ofFintype (Preimage observe (observe p))
  let := SampleableType.ofFintype (Extensions (record t q p).edges)
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective fiberEquiv.bijective
  have h := h.bind_left (fun u => k (observe p) u.1)
  simpa only [fiberEquiv, Equiv.coe_fn_mk, uniformExtensions, sampleUniformPreimage,
    bind_map_left] using h.evalDist_eq.symm

/-- Uniform sampling among permutations compatible with a recorded trace.
This uses the abstract finite sampler; it is not an efficient random-sampling backend. Noncomputable
through `uniformExtensions`, which enumerates permutations abstractly. -/
noncomputable def sampleExtensions (t : Trace α) : ProbComp (Extensions t.edges) :=
  uniformExtensions t.edges t.compatible

/-- The actual lazy oracle: draw a uniform compatible completion, answer in the requested
direction, and append the normalized edge. No freshness premise is required. Noncomputable through
`sampleExtensions`. -/
noncomputable def lazyImpl : QueryImpl ((α →ₒ α) + (α →ₒ α)) (StateT (Trace α) ProbComp) where
  toFun q := StateT.mk fun t =>
    (fun p => (reply p.1 q, record t q p)) <$> sampleExtensions t

/-- The uniform completion of the empty trace, observed through a continuation, is one uniform
permutation. -/
theorem uniformExtensions_empty_bind {γ : Type} [MeasurableSpace γ]
    [SampleableType (Equiv.Perm α)] (ht : Nonempty (Extensions ([] : List (α × α))))
    (k : Equiv.Perm α → ProbComp γ) :
    𝒟[uniformExtensions [] ht >>= fun p => k p.1] = 𝒟[($ᵗ (Equiv.Perm α)) >>= k] := by
  let _ := ht
  let _ := SampleableType.ofFintype (Extensions ([] : List (α × α)))
  have h := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    (f := (Subtype.val : Extensions ([] : List (α × α)) → Equiv.Perm α))
    ⟨Subtype.val_injective, fun p => ⟨⟨p, by simp⟩, rfl⟩⟩).bind_left k).evalDist_eq
  rw [bind_map_left] at h
  exact h

/-! ## Explicit fresh-answer samplers -/

/-- The unused output space of the reversed trace is the original unused input space. -/
def reversedUnusedEquiv (t : List (α × α)) :
    UnusedOutputs (t.map Prod.swap) ≃ UnusedInputs t where
  toFun x := ⟨x.1, fun e he => x.2 e.swap (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
  invFun x := ⟨x.1, by
    intro e he
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp he
    exact x.2 original horiginal⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A fresh inverse query as a fresh forward query to the reversed trace. -/
def reversedInput (t : Trace α) (y : UnusedOutputs t.edges) :
    UnusedInputs (t.edges.map Prod.swap) := ⟨y.1, by
  intro e he
  obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp he
  exact y.2 original horiginal⟩

/-- A fresh inverse answer must be an unused input. -/
def inverseAnswer (t : Trace α) (y : UnusedOutputs t.edges) (p : Extensions t.edges) :
    UnusedInputs t.edges :=
  reversedUnusedEquiv t.edges
    (answer (t.edges.map Prod.swap) (reversedInput t y) (inverseExtensionsEquiv t.edges p))

/-- Uniform sampling of the inputs still available to a fresh inverse query. -/
noncomputable def uniformUnusedInputs (t : Trace α) (y : UnusedOutputs t.edges) :
    ProbComp (UnusedInputs t.edges) :=
  letI := t.compatible.map (inverseAnswer t y)
  letI := SampleableType.ofFintype (UnusedInputs t.edges)
  $ᵗ (UnusedInputs t.edges)

/-- A uniform compatible permutation answers a fresh inverse query with a uniform unused input. -/
theorem map_inverseAnswer_uniformExtensions (t : Trace α) (y : UnusedOutputs t.edges) :
    (letI : MeasurableSpace (UnusedInputs t.edges) := ⊤
    𝒟[inverseAnswer t y <$> uniformExtensions t.edges t.compatible] =
      𝒟[uniformUnusedInputs t y]) := by
  let : MeasurableSpace (UnusedInputs t.edges) := ⊤
  let : MeasurableSpace (UnusedOutputs (t.edges.map Prod.swap)) := ⊤
  let : MeasurableSpace (Extensions (t.edges.map Prod.swap)) := ⊤
  let _ := t.compatible.map (inverseAnswer t y)
  let _ := SampleableType.ofFintype (UnusedInputs t.edges)
  let ht := t.compatible.map (inverseExtensionsEquiv t.edges)
  let _ := unusedOutputs_nonempty (t.edges.map Prod.swap) (reversedInput t y) ht
  let _ := SampleableType.ofFintype (UnusedOutputs (t.edges.map Prod.swap))
  calc
    _ = 𝒟[(reversedUnusedEquiv t.edges ∘ answer (t.edges.map Prod.swap) (reversedInput t y)) <$>
        (inverseExtensionsEquiv t.edges <$> uniformExtensions t.edges t.compatible)] := by
      rw [Functor.map_map]
      rfl
    _ = 𝒟[reversedUnusedEquiv t.edges <$> (answer (t.edges.map Prod.swap) (reversedInput t y) <$>
        uniformExtensions (t.edges.map Prod.swap) ht)] := by
      rw [Functor.map_map _ _ (uniformExtensions (t.edges.map Prod.swap) ht)]
      exact ((evalDistEq_iff_evalDist_eq.mpr
        (map_inverse_uniformExtensions t.edges t.compatible)).map
        (reversedUnusedEquiv t.edges ∘
          answer (t.edges.map Prod.swap) (reversedInput t y))).evalDist_eq
    _ = 𝒟[reversedUnusedEquiv t.edges <$>
        uniformUnusedOutputs (t.edges.map Prod.swap) (reversedInput t y) ht] :=
      ((evalDistEq_iff_evalDist_eq.mpr
        (map_answer_uniformExtensions (t.edges.map Prod.swap) (reversedInput t y) ht)).map
          _).evalDist_eq
    _ = _ := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (reversedUnusedEquiv t.edges).bijective).evalDist_eq

end OracleComp.PermutationTrace

end

section

open OracleSpec OracleComp MeasureTheory

namespace OracleComp.PermutationTrace

open PermutationConditioning OracleComp.UniformPreimage

variable {α : Type} [Fintype α] [DecidableEq α]

/-- No constraints have been exposed initially. This also works for the empty state type. -/
def emptyTrace : Trace α := ⟨[], ⟨⟨Equiv.refl α, by simp⟩⟩⟩

section Auxiliary

variable {ι : Type} {spec : OracleSpec ι}

/-- Add an auxiliary probabilistic oracle (in particular, private randomness) without altering
the permutation trace. Its queries may be interleaved adaptively with either direction.
Noncomputable through `lazyImpl`. -/
noncomputable def lazyImplWith (aux : QueryImpl spec ProbComp) :
    QueryImpl (((α →ₒ α) + (α →ₒ α)) + spec) (StateT (Trace α) ProbComp) where
  toFun
  | .inl q => lazyImpl q
  | .inr q => StateT.mk fun t => (fun r => (r, t)) <$> aux q

/-- The same auxiliary oracle alongside one fixed permutation. -/
def eagerImplWith (aux : QueryImpl spec ProbComp) (p : Equiv.Perm α) :
    QueryImpl (((α →ₒ α) + (α →ₒ α)) + spec) (StateT (List (α × α)) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t => pure (reply p q, edge q (reply p q) :: t)
  | .inr q => StateT.mk fun t => (fun r => (r, t)) <$> aux q

/-- Eager execution, with auxiliary randomness, retaining the final edge trace. -/
def eagerRunWith (aux : QueryImpl spec ProbComp) (p : Equiv.Perm α) {β : Type}
    (oa : OracleComp (((α →ₒ α) + (α →ₒ α)) + spec) β) (t : List (α × α)) :
    ProbComp (β × List (α × α)) := (simulateQ (eagerImplWith aux p) oa).run t

/-- Lazy execution with auxiliary randomness and final uniform completion installation.
Noncomputable through `lazyImplWith`. -/
noncomputable def lazyRunWith (aux : QueryImpl spec ProbComp) {β : Type}
    (oa : OracleComp (((α →ₒ α) + (α →ₒ α)) + spec) β) (t : Trace α) :
    ProbComp ((β × List (α × α)) × Equiv.Perm α) :=
  (simulateQ (lazyImplWith aux) oa).run t >>= fun bt =>
    uniformExtensions bt.2.edges bt.2.compatible >>= fun p =>
      pure ((bt.1, bt.2.edges), p.1)

/-- Exact adaptive eager/lazy equality in the presence of an auxiliary probabilistic oracle.
No independence is assumed for exposed answers; only the sampler specified by the handlers is
used. The whole final permutation remains in the joint result. -/
theorem lazyRunWith_eq_eagerRunWith (aux : QueryImpl spec ProbComp) {β : Type}
    (oa : OracleComp (((α →ₒ α) + (α →ₒ α)) + spec) β) (t : Trace α) :
    (letI : MeasurableSpace ((β × List (α × α)) × Equiv.Perm α) := ⊤
    𝒟[lazyRunWith aux oa t] = 𝒟[uniformExtensions t.edges t.compatible >>=
      fun p => (fun z => (z, p.1)) <$> eagerRunWith aux p.1 oa t.edges]) := by
  let : MeasurableSpace ((β × List (α × α)) × Equiv.Perm α) := ⊤
  induction oa using OracleComp.inductionOn generalizing t with
  | pure b =>
    simp only [lazyRunWith, eagerRunWith, simulateQ_pure, StateT.run_pure, pure_bind,
      map_pure]
  | query_bind q f ih =>
    cases q with
    | inl q =>
      have hlazy : lazyRunWith aux
          ((liftM (OracleSpec.query (Sum.inl q)) :
            OracleComp (((α →ₒ α) + (α →ₒ α)) + spec) _) >>= f) t =
          uniformExtensions t.edges t.compatible >>= fun p =>
            lazyRunWith aux (f (reply p.1 q)) (record t q p) := by
        simp only [lazyRunWith, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          lazyImplWith, lazyImpl, sampleExtensions, StateT.run_mk, bind_map_left, bind_assoc]
      rw [hlazy, evalDist_bind_congr _ _ _ fun p => ih (reply p.1 q) (record t q p)]
      refine (bind_uniformExtensions_record t q (fun r p =>
        (fun z => (z, p)) <$> eagerRunWith aux p (f r) (edge q r :: t.edges))).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerRunWith, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        eagerImplWith, StateT.run_mk, pure_bind]
    | inr q =>
      have hlazy : lazyRunWith aux
          ((liftM (OracleSpec.query (Sum.inr q)) :
            OracleComp (((α →ₒ α) + (α →ₒ α)) + spec) _) >>= f) t =
          aux q >>= fun r => lazyRunWith aux (f r) t := by
        simp only [lazyRunWith, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          lazyImplWith, StateT.run_mk, bind_map_left, bind_assoc]
        rfl
      rw [hlazy]
      refine (evalDist_bind_congr _ _ _ fun r => ih r t).trans ?_
      refine (OracleComp.evalDist_bind_bind_swap (aux q)
        (uniformExtensions t.edges t.compatible) _).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerRunWith, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        eagerImplWith, StateT.run_mk, bind_map_left, map_bind]
      rfl

end Auxiliary

end OracleComp.PermutationTrace
