/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PermutationProgramming.Oracle
public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Conditioning and programming random permutation oracles

A trace records compatible forward edges for both query directions. The two summands label
forward and inverse inputs. Conditioning a uniform permutation on the trace determines the law
of its next answer.
Fresh programs extend the trace. The installation coupling relates the answer laws before
and after a fresh program, including the subdistribution that retains only safe answers.
The conditional laws use classical finite sampling over compatible permutation
completions. The trace-recording operations remain computable.

-/

@[expose] public section

/-! ## Conditional sampling -/

section

open OracleSpec OracleComp MeasureTheory

namespace OracleComp.RandomPermutation

open PermutationConditioning OracleComp.UniformPreimage

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Normalize either query direction to a forward edge. -/
def edge (q : (α ⊕ α)) : ((α →ₒ α) + (α →ₒ α)).Range q → α × α :=
  match q with
  | .inl x => fun y => (x, y)
  | .inr y => fun x => (x, y)

omit [Fintype α] [DecidableEq α] in
/-- An answer is correct exactly when its normalized edge belongs to the permutation. -/
theorem permutationOracleImpl_eq_iff (p : Equiv.Perm α) (q : (α ⊕ α))
    (r : ((α →ₒ α) + (α →ₒ α)).Range q) :
    permutationOracleImpl p q = r ↔ p (edge q r).1 = (edge q r).2 := by
  cases q with
  | inl x => rfl
  | inr y => exact p.symm_apply_eq.trans eq_comm

/-- A trace is compatible if it admits at least one permutation completion. Repeated edges
are allowed, so repeated or cross-direction queries need no special-case semantics. -/
structure Trace (α : Type) where
  /-- Recorded forward edges, in recording order. -/
  edges : List (α × α)
  /-- Some permutation is consistent with every recorded edge. -/
  compatible : Nonempty (Extensions edges)

/-- Recording an answer from a compatible completion preserves compatibility. -/
def record (t : Trace α) (q : (α ⊕ α)) (p : Extensions t.edges) :
    Trace α :=
  ⟨edge q (permutationOracleImpl p.val q) :: t.edges, ⟨⟨p.val, by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (permutationOracleImpl_eq_iff p.val q _).mp rfl
    · exact p.property e he⟩⟩⟩

/-- Draw `p ∼ Unif(Ext(T))` from the completions of trace `T` and answer query `q` with
`a = permutationOracleImpl p q`. Record the normalized edge and draw `p′` uniformly from the updated
completions. Then `(a, p′) =ᵈ (a, p)` for either query direction, including a repeated query. -/
theorem bind_uniformExtensions_record (t : Trace α) (q : (α ⊕ α))
    {β : Type} [MeasurableSpace β]
    (k : ((α →ₒ α) + (α →ₒ α)).Range q → Equiv.Perm α → ProbComp β) :
    𝒟[uniformExtensions t.edges t.compatible >>= fun p =>
      uniformExtensions (record t q p).edges (record t q p).compatible >>=
        fun p' => k (permutationOracleImpl p.val q) p'.val] =
    𝒟[uniformExtensions t.edges t.compatible >>= fun p =>
      k (permutationOracleImpl p.val q) p.val] := by
  classical
  let observe := fun p : Extensions t.edges => permutationOracleImpl p.val q
  let := t.compatible
  let := SampleableType.ofFintype (Extensions t.edges)
  refine Eq.trans ?_ (bind_uniform_fiber_observe observe (fun a p => k a p.val))
  refine evalDist_bind_congr _ _ _ fun p => ?_
  let fiberEquiv : Preimage observe (observe p) ≃ Extensions (record t q p).edges :=
    { toFun := fun u => ⟨u.val.val, by
        intro edge he
        rcases List.mem_cons.mp he with rfl | he
        · exact (permutationOracleImpl_eq_iff u.val.val q _).mp u.property
        · exact u.val.property edge he⟩
      invFun := fun u => ⟨⟨u.val, fun edge he => u.property edge (List.mem_cons_of_mem _ he)⟩,
        (permutationOracleImpl_eq_iff u.val q _).mpr (u.property _ (List.mem_cons_self ..))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := preimage_apply_nonempty observe p
  let := (record t q p).compatible
  let := SampleableType.ofFintype (Preimage observe (observe p))
  let := SampleableType.ofFintype (Extensions (record t q p).edges)
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective fiberEquiv.bijective
  have h := h.bind_left (fun u => k (observe p) u.val)
  simpa only [fiberEquiv, Equiv.coe_fn_mk, uniformExtensions, sampleUniformPreimage,
    bind_map_left] using h.evalDist_eq.symm

/-- The uniform completion of the empty trace, observed through a continuation, is one uniform
permutation. -/
theorem uniformExtensions_empty_bind {γ : Type} [MeasurableSpace γ]
    [SampleableType (Equiv.Perm α)] (ht : Nonempty (Extensions ([] : List (α × α))))
    (k : Equiv.Perm α → ProbComp γ) :
    𝒟[uniformExtensions [] ht >>= fun p => k p.val] = 𝒟[($ᵗ (Equiv.Perm α)) >>= k] := by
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

end OracleComp.RandomPermutation

end

/-! ## Fresh programming and preservation of existing answers -/

namespace OracleComp.DualTable

open PermutationConditioning

variable {α : Type}

/-- A normal query's forward-oriented edge avoids the planned domain and range. -/
def NormalSafe (program : List (α × α)) (edge : α × α) : Prop :=
  (∀ planned ∈ program, edge.1 ≠ planned.1) ∧
    (∀ planned ∈ program, edge.2 ≠ planned.2)

/-- Recording a safe normal query preserves the dual-table freshness invariant.
The edge need not be fresh for the original trace: repeated normal queries are allowed. -/
theorem fresh_program_record_normal (trace program : List (α × α)) (edge : α × α)
    (h : FreshProgram trace program) (hsafe : NormalSafe program edge) :
    FreshProgram (trace ++ [edge]) program := by
  refine ⟨h.sourcesNodup, h.targetsNodup, ?_, ?_⟩
  · intro planned hp old ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h.inputsFresh planned hp old ho
    · have he : old = edge := by simpa using ho
      subst old
      exact (hsafe.1 planned hp).symm
  · intro planned hp old ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h.outputsFresh planned hp old ho
    · have he : old = edge := by simpa using ho
      subst old
      exact (hsafe.2 planned hp).symm

/-- Recording a normal answer preserves freshness exactly when its edge avoids the program. -/
theorem fresh_program_record_normal_iff (trace program : List (α × α)) (edge : α × α) :
    FreshProgram (trace ++ [edge]) program ↔
      FreshProgram trace program ∧ NormalSafe program edge := by
  constructor
  · intro h
    refine ⟨⟨h.sourcesNodup, h.targetsNodup, ?_, ?_⟩, ?_, ?_⟩
    · intro planned hp old ho
      exact h.inputsFresh planned hp old (List.mem_append_left _ ho)
    · intro planned hp old ho
      exact h.outputsFresh planned hp old (List.mem_append_left _ ho)
    · intro planned hp
      exact (h.inputsFresh planned hp edge (by simp)).symm
    · intro planned hp
      exact (h.outputsFresh planned hp edge (by simp)).symm
  · rintro ⟨h, hsafe⟩
    exact fresh_program_record_normal trace program edge h hsafe

/-- Appending one fresh programming edge preserves distinct sources and distinct targets.
Cross-side coincidences, such as the new source equaling an old target, are permitted. -/
theorem fresh_program_append (trace program : List (α × α))
    (h : FreshProgram trace program) (x : UnusedInputs (trace ++ program))
    (y : UnusedOutputs (trace ++ program)) :
    FreshProgram trace (program ++ [(x.val, y.val)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨h.sourcesNodup, by simp, ?_⟩
    intro a ha b hb
    have hb' : b = x.val := by simpa using hb
    subst b
    obtain ⟨edge, he, rfl⟩ := List.mem_map.mp ha
    exact (x.property edge (List.mem_append_right _ he)).symm
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨h.targetsNodup, by simp, ?_⟩
    intro a ha b hb
    have hb' : b = y.val := by simpa using hb
    subst b
    obtain ⟨edge, he, rfl⟩ := List.mem_map.mp ha
    exact (y.property edge (List.mem_append_right _ he)).symm
  · intro edge he old ho
    rcases List.mem_append.mp he with he | he
    · exact h.inputsFresh edge he old ho
    · have he' : edge = (x.val, y.val) := by simpa using he
      subst edge
      exact x.property old (List.mem_append_left _ ho)
  · intro edge he old ho
    rcases List.mem_append.mp he with he | he
    · exact h.outputsFresh edge he old ho
    · have he' : edge = (x.val, y.val) := by simpa using he
      subst edge
      exact y.property old (List.mem_append_left _ ho)

/-- Appending an arbitrary programmed edge preserves freshness exactly when the old program
was fresh and both new endpoints avoid the corresponding sides of the combined trace. -/
theorem fresh_program_append_singleton_iff (trace program : List (α × α)) (edge : α × α) :
    FreshProgram trace (program ++ [edge]) ↔
      FreshProgram trace program ∧ NormalSafe (trace ++ program) edge := by
  constructor
  · intro h
    have hs : (program.map Prod.fst ++ [edge.1]).Nodup := by
      simpa only [List.map_append, List.map_singleton] using h.sourcesNodup
    have ht : (program.map Prod.snd ++ [edge.2]).Nodup := by
      simpa only [List.map_append, List.map_singleton] using h.targetsNodup
    refine ⟨⟨(List.nodup_append.mp hs).1, (List.nodup_append.mp ht).1, ?_, ?_⟩, ?_, ?_⟩
    · intro planned hp old ho
      exact h.inputsFresh planned (List.mem_append_left _ hp) old ho
    · intro planned hp old ho
      exact h.outputsFresh planned (List.mem_append_left _ hp) old ho
    · intro old ho
      rcases List.mem_append.mp ho with ho | ho
      · exact h.inputsFresh edge (by simp) old ho
      · exact ((List.nodup_append.mp hs).2.2 old.1
          (List.mem_map.mpr ⟨old, ho, rfl⟩) edge.1 (by simp)).symm
    · intro old ho
      rcases List.mem_append.mp ho with ho | ho
      · exact h.outputsFresh edge (by simp) old ho
      · exact ((List.nodup_append.mp ht).2.2 old.2
          (List.mem_map.mpr ⟨old, ho, rfl⟩) edge.2 (by simp)).symm
  · rintro ⟨h, hs, ht⟩
    exact fresh_program_append trace program h ⟨edge.1, hs⟩ ⟨edge.2, ht⟩

/-- Recording a correct normal answer preserves satisfiability, even for repeated queries. -/
def recordExtension (trace : List (α × α)) (p : Extensions trace) (edge : α × α)
    (hedge : p.val edge.1 = edge.2) : Extensions (trace ++ [edge]) :=
  ⟨p.val, by
    intro old ho
    rcases List.mem_append.mp ho with ho | ho
    · exact p.property old ho
    · have he : old = edge := by simpa using ho
      subst old
      exact hedge⟩

variable [DecidableEq α]

/-- Generic sequential installation preserves an edge outside both programmed endpoint sets. -/
theorem install_preserves_normal (p : Equiv.Perm α) (program : List (α × α))
    (edge : α × α) (hedge : p edge.1 = edge.2) (hsafe : NormalSafe program edge) :
    install p program edge.1 = edge.2 := by
  induction program generalizing p with
  | nil => exact hedge
  | cons first rest ih =>
    apply ih
    · change Equiv.swap (p first.1) first.2 (p edge.1) = edge.2
      rw [Equiv.swap_apply_of_ne_of_ne
        (p.injective.ne (hsafe.1 first (List.mem_cons_self ..)))
        (by rw [hedge]; exact hsafe.2 first (List.mem_cons_self ..))]
      exact hedge
    · exact ⟨fun e he => hsafe.1 e (List.mem_cons_of_mem _ he),
        fun e he => hsafe.2 e (List.mem_cons_of_mem _ he)⟩

end OracleComp.DualTable

/-! ## Resampling after recording a query -/

section

namespace OracleComp.DualTable

open PermutationConditioning OracleSpec OracleComp MeasureTheory

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Safety of a finite program edge is decidable from equality of states. -/
instance instDecidableNormalSafe (program : List (α × α)) (edge : α × α) :
    Decidable (NormalSafe program edge) :=
  inferInstanceAs (Decidable ((∀ planned ∈ program, edge.1 ≠ planned.1) ∧
    (∀ planned ∈ program, edge.2 ≠ planned.2)))

/-- Record either query direction by appending its normalized forward edge. -/
def recordNormal (t : RandomPermutation.Trace α) (q : (α ⊕ α))
    (p : Extensions t.edges) : RandomPermutation.Trace α :=
  ⟨t.edges ++ [RandomPermutation.edge q (permutationOracleImpl p.val q)],
    ⟨recordExtension t.edges p _ ((RandomPermutation.permutationOracleImpl_eq_iff p.val q _).mp
      rfl)⟩⟩

/-- Resampling after recording an answer preserves the joint law of the answer and permutation. -/
theorem bind_uniformExtensions_recordNormal (t : RandomPermutation.Trace α)
    (q : (α ⊕ α)) {β : Type} [MeasurableSpace β]
    (k : ((α →ₒ α) + (α →ₒ α)).Range q → Equiv.Perm α → ProbComp β) :
    𝒟[uniformExtensions t.edges t.compatible >>= fun p =>
      uniformExtensions (recordNormal t q p).edges (recordNormal t q p).compatible >>=
        fun p' => k (permutationOracleImpl p.val q) p'.val] =
      𝒟[uniformExtensions t.edges t.compatible >>=
        fun p => k (permutationOracleImpl p.val q) p.val] := by
  refine Eq.trans ?_ (RandomPermutation.bind_uniformExtensions_record t q k)
  refine evalDist_bind_congr _ _ _ fun p => ?_
  have hu := uniformPermutations_congr (recordNormal t q p).edges
    (RandomPermutation.record t q p).edges (recordNormal t q p).compatible
    (RandomPermutation.record t q p).compatible (by
      intro edge
      simp only [recordNormal, RandomPermutation.record, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false]
      exact or_comm)
  have hk := ((evalDistEq_iff_evalDist_eq.mpr
    hu).bind_left (k (permutationOracleImpl p.val q))).evalDist_eq
  simpa only [uniformPermutations, bind_map_left] using hk

end OracleComp.DualTable

end

/-! ## Pointwise bounds for answer distributions -/

section

namespace OracleComp.AnswerDomination

open PermutationConditioning DualTable OracleSpec OracleComp MeasureTheory

/-- An event implication on the support of a common sample gives an inequality of masses. -/
theorem map_apply_le_map_apply_of_imp {Ω A : Type} (d : ProbComp Ω) (f g : Ω → A) (a : A)
    (h : ∀ w ∈ support d, f w = a → g w = a) :
    Pr{let y ← f <$> d}[y = a] ≤ Pr{let y ← g <$> d}[y = a] := by
  rw [prEvent_map, prEvent_map]
  exact prEvent_mono_of_support d _ _ h

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Answer law of a uniform trace extension in either direction. -/
noncomputable def answerLaw (trace : List (α × α)) (htrace : Nonempty (Extensions trace))
    (q : (α ⊕ α)) : ProbComp (((α →ₒ α) + (α →ₒ α)).Range q) :=
  (fun p => permutationOracleImpl p q) <$> uniformPermutations trace htrace

/-- The answer law can equivalently be sampled directly from the extension subtype. -/
theorem answerLaw_eq_uniformExtensions (trace : List (α × α))
    (htrace : Nonempty (Extensions trace)) (q : (α ⊕ α)) :
    answerLaw trace htrace q =
      (fun p => permutationOracleImpl p.val q) <$> uniformExtensions trace htrace := by
  simp only [answerLaw, uniformPermutations, Functor.map_map]

/-- For a safe answer, conditioning on the original trace plus a fresh program can only
increase the mass of that answer. The law covers forward and inverse queries, including
queries already recorded in the trace. -/
theorem normal_answer_mass_le (trace program : List (α × α))
    (htrace : Nonempty (Extensions trace)) (h : FreshProgram trace program)
    (q : (α ⊕ α)) (a : ((α →ₒ α) + (α →ₒ α)).Range q)
    (hsafe : NormalSafe program (RandomPermutation.edge q a)) :
    Pr{let r ← answerLaw trace htrace q}[r = a] ≤
      Pr{let r ← (answerLaw (trace ++ program)
        (extensions_append_nonempty trace program h htrace) q)}[r = a] := by
  have hm := (evalDistEq_iff_evalDist_eq.mpr
    (map_install_uniformPermutations trace program h htrace)).prEvent_eq
    (fun p => permutationOracleImpl p q = a)
  rw [prEvent_map] at hm
  calc
    _ ≤ Pr{let r ← (fun p => permutationOracleImpl (install p program) q) <$>
        uniformPermutations trace htrace}[r = a] := by
      apply map_apply_le_map_apply_of_imp
      intro p _ hp
      apply (RandomPermutation.permutationOracleImpl_eq_iff (install p program) q a).mpr
      exact install_preserves_normal p program _
        ((RandomPermutation.permutationOracleImpl_eq_iff p q a).mp hp) hsafe
    _ = _ := by
      rw [prEvent_map, hm, answerLaw, prEvent_map]

/-- Discarding unsafe normal answers gives a subdistribution dominated pointwise by the
full answer law conditioned on the original trace plus the program. -/
theorem killed_normal_answer_mass_le (trace program : List (α × α))
    (htrace : Nonempty (Extensions trace)) (h : FreshProgram trace program)
    (q : (α ⊕ α)) (a : ((α →ₒ α) + (α →ₒ α)).Range q) :
    (if NormalSafe program (RandomPermutation.edge q a) then
      Pr{let r ← answerLaw trace htrace q}[r = a] else 0) ≤
      Pr{let r ← (answerLaw (trace ++ program)
        (extensions_append_nonempty trace program h htrace) q)}[r = a] := by
  by_cases hsafe : NormalSafe program (RandomPermutation.edge q a)
  · simp only [hsafe, ite_true]
    exact normal_answer_mass_le trace program htrace h q a hsafe
  · simp only [hsafe, ite_false, zero_le]

/-- Repeated recorded answers are deterministic under the extension law. -/
theorem answerLaw_eq_pure_of_recorded (trace : List (α × α))
    (htrace : Nonempty (Extensions trace)) (q : (α ⊕ α))
    (a : ((α →ₒ α) + (α →ₒ α)).Range q) (ha : RandomPermutation.edge q a ∈ trace) :
    (letI : MeasurableSpace (((α →ₒ α) + (α →ₒ α)).Range q) := ⊤
    𝒟[answerLaw trace htrace q] =
      𝒟[(pure a : ProbComp (((α →ₒ α) + (α →ₒ α)).Range q))]) := by
  let : MeasurableSpace (((α →ₒ α) + (α →ₒ α)).Range q) := ⊤
  let : MeasurableSpace (Extensions trace) := ⊤
  rw [answerLaw_eq_uniformExtensions]
  have hr : (fun p : Extensions trace => permutationOracleImpl p.val q) = fun _ => a := by
    funext p
    exact (RandomPermutation.permutationOracleImpl_eq_iff p.val q a).mpr (p.property _ ha)
  rw [hr, _root_.evalDist_map_const, measure_univ, one_smul, evalDist_pure]

/-- A fresh forward answer has exactly the uniform unused-output law in the ambient type:
every event of the answer has the probability of the same event of a uniform unused output. -/
theorem fresh_forward_answerLaw (trace : List (α × α))
    (htrace : Nonempty (Extensions trace)) (x : UnusedInputs trace) (P : α → Prop) :
    Pr{let r ← answerLaw trace htrace (.inl x.val)}[P r] =
      Pr{let y ← uniformUnusedOutputs trace x htrace}[P y.val] := by
  have h := (evalDistEq_iff_evalDist_eq.mpr
    (map_answer_uniformExtensions trace x htrace)).prEvent_eq (fun y => P y.val)
  rw [prEvent_map] at h
  rw [answerLaw_eq_uniformExtensions, prEvent_map]
  exact h

variable [SampleableType α]

/-- At an unused output of trace `T`, the uniform target mass `1 / |α|` is at most the
fresh forward answer mass `1 / |UnusedOutputs(T)|`. -/
theorem uniform_target_mass_le (trace : List (α × α))
    (htrace : Nonempty (Extensions trace)) (x : UnusedInputs trace)
    (y : UnusedOutputs trace) :
    Pr{let a ← $ᵗ α}[a = y.val] ≤
      Pr{let r ← answerLaw trace htrace (.inl x.val)}[r = y.val] := by
  refine LE.le.trans_eq ?_ (fresh_forward_answerLaw trace htrace x (· = y.val)).symm
  let := unusedOutputs_nonempty trace x htrace
  let := SampleableType.ofFintype (UnusedOutputs trace)
  change Pr{let a ← $ᵗ α}[a = y.val] ≤
    Pr{let z ← $ᵗ (UnusedOutputs trace)}[z.val = y.val]
  simp only [Subtype.val_inj, SampleableType.prEvent_uniformSample_eq_singleton]
  have hcard : Fintype.card (UnusedOutputs trace) ≤ Fintype.card α :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hcard)

/-- Kill a programming draw if its source or target is already constrained. The retained
unrestricted-uniform mass is pointwise dominated by the real forward-answer law. Apply this
with the combined trace `T ++ E` at a good dual-table state. -/
theorem killed_programming_answer_mass_le (trace : List (α × α))
    (htrace : Nonempty (Extensions trace)) (x y : α) :
    (if NormalSafe trace (x, y) then Pr{let a ← $ᵗ α}[a = y] else 0) ≤
      Pr{let r ← answerLaw trace htrace (.inl x)}[r = y] := by
  by_cases hsafe : NormalSafe trace (x, y)
  · simp only [hsafe, ite_true]
    exact uniform_target_mass_le trace htrace ⟨x, hsafe.1⟩ ⟨y, hsafe.2⟩
  · simp only [hsafe, ite_false, zero_le]

end OracleComp.AnswerDomination

end
