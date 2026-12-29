/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PermutationProgramming.Conditioning
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Conditional permutation answers for the conditional-permutation coupling

A compatible trace specifies the law of the remaining permutation in both query directions.
-/

@[expose] public section

section

open OracleSpec OracleComp MeasureTheory

namespace OracleComp.PermutationTrace

open PermutationConditioning OracleComp.UniformPreimage OracleComp.RandomPermutation

variable {α : Type} [Fintype α] [DecidableEq α]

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
    (fun p => (permutationOracleImpl p.val q, record t q p)) <$> sampleExtensions t

/-! ## Explicit fresh-answer samplers -/

/-- The unused output space of the reversed trace is the original unused input space. -/
def reversedUnusedEquiv (t : List (α × α)) :
    UnusedOutputs (t.map Prod.swap) ≃ UnusedInputs t where
  toFun x := ⟨x.val, fun e he => x.property e.swap (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
  invFun x := ⟨x.val, by
    intro e he
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp he
    exact x.property original horiginal⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A fresh inverse query as a fresh forward query to the reversed trace. -/
def reversedInput (t : Trace α) (y : UnusedOutputs t.edges) :
    UnusedInputs (t.edges.map Prod.swap) := ⟨y.val, by
  intro e he
  obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp he
  exact y.property original horiginal⟩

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

open PermutationConditioning OracleComp.UniformPreimage OracleComp.RandomPermutation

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
  | .inl q => StateT.mk fun t =>
      pure (permutationOracleImpl p q, edge q (permutationOracleImpl p q) :: t)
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
      pure ((bt.1, bt.2.edges), p.val)

/-- Exact adaptive eager/lazy equality in the presence of an auxiliary probabilistic oracle.
No independence is assumed for exposed answers; only the sampler specified by the handlers is
used. The whole final permutation remains in the joint result. -/
theorem lazyRunWith_eq_eagerRunWith (aux : QueryImpl spec ProbComp) {β : Type}
    (oa : OracleComp (((α →ₒ α) + (α →ₒ α)) + spec) β) (t : Trace α) :
    (letI : MeasurableSpace ((β × List (α × α)) × Equiv.Perm α) := ⊤
    𝒟[lazyRunWith aux oa t] = 𝒟[uniformExtensions t.edges t.compatible >>=
      fun p => (fun z => (z, p.val)) <$> eagerRunWith aux p.val oa t.edges]) := by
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
            lazyRunWith aux (f (permutationOracleImpl p.val q)) (record t q p) := by
        simp only [lazyRunWith, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          lazyImplWith, lazyImpl, sampleExtensions, StateT.run_mk, bind_map_left, bind_assoc]
      rw [hlazy, evalDist_bind_congr _ _ _ fun p =>
        ih (permutationOracleImpl p.val q) (record t q p)]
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
