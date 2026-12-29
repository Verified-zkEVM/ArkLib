/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Programming
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazySponge
public import ArkLib.Security.PermutationProgramming.PermutationTrace
public import ArkLib.Interactive.NonInteractive.SoundnessProgram

/-!
# The real DSFS soundness game equals the lazy game

The ideal duplex-sponge world samples one hash function and one permutation and answers every
public query from them. `experiment_idealWorldWith_evalDistEq_lazy` shows that every program in
that world has the output law of the same program run against `lazySpongeImpl` from the empty
table; `soundnessProgram_duplexSpongeFiatShamir_eq_lazy` is the case of the DSFS soundness
program.

The proof tracks the realizations that extend a lazy table: a hash function that agrees with the
hash entries and a permutation that maps every recorded edge. A lazy answer is the answer of a
uniform extension, and resampling a uniform extension of the updated table keeps the joint law.
Induction over the program gives the equality.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec PermutationConditioning

variable {StmtIn U : Type} [SpongeSize U]

/-- The data of one eager realization: a hash function and a permutation. -/
abbrev SpongeRealization (StmtIn U : Type) [SpongeSize U] :=
  (StmtIn → Vector U (SpongeSize.C U)) × Equiv.Perm (CanonicalSpongeState U)

/-- The oracle family of a realization. -/
def SpongeRealization.family (r : SpongeRealization StmtIn U) :
    DuplexSpongeOracleFamily StmtIn U :=
  (⟨r.1⟩, r.2)

/-- The answer of a realization to a public query. -/
def SpongeRealization.answer (r : SpongeRealization StmtIn U) :
    (q : (duplexSpongeOracle StmtIn U).Domain) → (duplexSpongeOracle StmtIn U).Range q
  | .inl stmt => r.1 stmt
  | .inr (.inl input) => r.2 input
  | .inr (.inr output) => r.2.symm output

/-- A hash entry constrains the hash function at its statement; other entries do not. -/
def SpongeTableEntry.HashAgrees (f : StmtIn → Vector U (SpongeSize.C U)) :
    SpongeTableEntry StmtIn U → Prop
  | .hash stmt value => f stmt = value
  | _ => True

/-- A realization extends a table when it reproduces every recorded answer. -/
def SpongeTable.Extends (table : SpongeTable StmtIn U) (r : SpongeRealization StmtIn U) : Prop :=
  (∀ entry ∈ table, entry.HashAgrees r.1) ∧ ∀ edge ∈ table.edges, r.2 edge.1 = edge.2

/-- The realizations extending a table. -/
abbrev TableExtensions (table : SpongeTable StmtIn U) :=
  {r : SpongeRealization StmtIn U // table.Extends r}

section Tables

variable [DecidableEq StmtIn] [DecidableEq U]

/-- The table after the lazy oracle answers `q` by `a`: a cached query leaves it unchanged. -/
def SpongeTable.recordAnswer (table : SpongeTable StmtIn U) :
    (q : (duplexSpongeOracle StmtIn U).Domain) → (duplexSpongeOracle StmtIn U).Range q →
      SpongeTable StmtIn U
  | .inl stmt, value => match table.hashLookup stmt with
      | some _ => table
      | none => .hash stmt value :: table
  | .inr (.inl input), output => match table.forwardLookup input with
      | some _ => table
      | none => .forward input output :: table
  | .inr (.inr output), input => match table.inverseLookup output with
      | some _ => table
      | none => .inverse input output :: table

omit [DecidableEq U] in
/-- A cached hash value is recorded by a hash entry. -/
private theorem SpongeTable.hash_mem_of_hashLookup {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {value : Vector U (SpongeSize.C U)} (h : table.hashLookup stmt = some value) :
    .hash stmt value ∈ table := by
  obtain ⟨entry, hmem, hentry⟩ := List.exists_of_findSome?_eq_some h
  cases entry with
  | hash stmt' value' =>
    have heq : stmt' = stmt ∧ value' = value := by simpa using hentry
    obtain ⟨rfl, rfl⟩ := heq
    exact hmem
  | forward => simp at hentry
  | inverse => simp at hentry

omit [DecidableEq U] in
/-- A statement without a cached hash value has no hash entry. -/
private theorem SpongeTable.hash_not_mem_of_hashLookup {table : SpongeTable StmtIn U}
    {stmt : StmtIn}
    (h : table.hashLookup stmt = none) (value : Vector U (SpongeSize.C U)) :
    .hash stmt value ∉ table := fun hmem => by
  simpa using List.findSome?_eq_none_iff.mp h _ hmem

omit [DecidableEq StmtIn] in
/-- A cached forward answer is a recorded edge. -/
private theorem SpongeTable.mem_edges_of_forwardLookup {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    (input, output) ∈ table.edges := by
  obtain ⟨entry, hmem, hentry⟩ := List.exists_of_findSome?_eq_some h
  refine List.mem_filterMap.mpr ⟨entry, hmem, ?_⟩
  cases entry with
  | hash => simp [SpongeTableEntry.edge?] at hentry
  | forward input' output' =>
    have heq : input' = input ∧ output' = output := by simpa [SpongeTableEntry.edge?] using hentry
    obtain ⟨rfl, rfl⟩ := heq
    rfl
  | inverse input' output' =>
    have heq : input' = input ∧ output' = output := by simpa [SpongeTableEntry.edge?] using hentry
    obtain ⟨rfl, rfl⟩ := heq
    rfl

omit [DecidableEq StmtIn] in
/-- A cached inverse answer is a recorded edge. -/
private theorem SpongeTable.mem_edges_of_inverseLookup {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.inverseLookup output = some input) :
    (input, output) ∈ table.edges := by
  obtain ⟨entry, hmem, hentry⟩ := List.exists_of_findSome?_eq_some h
  refine List.mem_filterMap.mpr ⟨entry, hmem, ?_⟩
  cases entry with
  | hash => simp [SpongeTableEntry.edge?] at hentry
  | forward input' output' =>
    have heq : output' = output ∧ input' = input := by simpa [SpongeTableEntry.edge?] using hentry
    obtain ⟨rfl, rfl⟩ := heq
    rfl
  | inverse input' output' =>
    have heq : output' = output ∧ input' = input := by simpa [SpongeTableEntry.edge?] using hentry
    obtain ⟨rfl, rfl⟩ := heq
    rfl

omit [DecidableEq StmtIn] in
/-- An input without a cached forward answer is the source of no recorded edge. -/
private theorem SpongeTable.unused_of_forwardLookup {table : SpongeTable StmtIn U}
    {input : CanonicalSpongeState U} (h : table.forwardLookup input = none) :
    ∀ edge ∈ table.edges, input ≠ edge.1 := by
  intro edge hedge heq
  obtain ⟨entry, hmem, hentry⟩ := List.mem_filterMap.mp hedge
  have := List.findSome?_eq_none_iff.mp h entry hmem
  rw [hentry] at this
  simp [heq] at this

omit [DecidableEq StmtIn] in
/-- An output without a cached inverse answer is the target of no recorded edge. -/
private theorem SpongeTable.unused_of_inverseLookup {table : SpongeTable StmtIn U}
    {output : CanonicalSpongeState U} (h : table.inverseLookup output = none) :
    ∀ edge ∈ table.edges, output ≠ edge.2 := by
  intro edge hedge heq
  obtain ⟨entry, hmem, hentry⟩ := List.mem_filterMap.mp hedge
  have := List.findSome?_eq_none_iff.mp h entry hmem
  rw [hentry] at this
  simp [heq] at this

/-- After recording the answer of an extension `r`, the extensions of the table are the old
extensions that answer the query as `r` does. -/
private theorem SpongeTable.extends_recordAnswer_iff {table : SpongeTable StmtIn U}
    {r : SpongeRealization StmtIn U} (hr : table.Extends r)
    (q : (duplexSpongeOracle StmtIn U).Domain) (r' : SpongeRealization StmtIn U) :
    (table.recordAnswer q (r.answer q)).Extends r' ↔
      table.Extends r' ∧ r'.answer q = r.answer q := by
  rcases q with stmt | input | output
  · dsimp only [recordAnswer, SpongeRealization.answer]
    split
    next value hl =>
      have hmem := hash_mem_of_hashLookup hl
      exact ⟨fun h => ⟨h, (h.1 _ hmem).trans (hr.1 _ hmem).symm⟩, fun h => h.1⟩
    next hl =>
      simp only [Extends, List.forall_mem_cons, edges, List.filterMap_cons,
        SpongeTableEntry.edge?, SpongeTableEntry.HashAgrees]
      tauto
  · dsimp only [recordAnswer, SpongeRealization.answer]
    split
    next output hl =>
      have hmem := mem_edges_of_forwardLookup hl
      exact ⟨fun h => ⟨h, (h.2 _ hmem).trans (hr.2 _ hmem).symm⟩, fun h => h.1⟩
    next hl =>
      simp only [Extends, List.forall_mem_cons, edges, List.filterMap_cons,
        SpongeTableEntry.edge?, SpongeTableEntry.HashAgrees]
      tauto
  · dsimp only [recordAnswer, SpongeRealization.answer]
    split
    next input hl =>
      have hmem := mem_edges_of_inverseLookup hl
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      rw [Equiv.symm_apply_eq, r.2.symm_apply_eq.mpr (hr.2 _ hmem).symm]
      exact (h.2 _ hmem).symm
    next hl =>
      simp only [Extends, List.forall_mem_cons, edges, List.filterMap_cons,
        SpongeTableEntry.edge?, SpongeTableEntry.HashAgrees, Equiv.symm_apply_eq]
      tauto

variable [Fintype StmtIn] [Fintype U]

open scoped Classical in
/-- A uniform realization extending a table. -/
noncomputable def uniformTableExtension (table : SpongeTable StmtIn U)
    (h : Nonempty (TableExtensions table)) : ProbComp (TableExtensions table) :=
  letI := h
  uniformElement (TableExtensions table)

omit [Fintype StmtIn] [Fintype U] in
/-- A realization extending a table extends the table after recording its own answer. -/
private theorem SpongeTable.nonempty_recordAnswer {table : SpongeTable StmtIn U}
    (r : TableExtensions table) (q : (duplexSpongeOracle StmtIn U).Domain) :
    Nonempty (TableExtensions (table.recordAnswer q (r.val.answer q))) :=
  ⟨⟨r.val, (SpongeTable.extends_recordAnswer_iff r.property q r.val).2 ⟨r.property, rfl⟩⟩⟩

/-- Resampling a uniform extension of the recorded table keeps the joint law of the answer and
the realization. -/
private theorem bind_uniformTableExtension_record (table : SpongeTable StmtIn U)
    (h : Nonempty (TableExtensions table)) (q : (duplexSpongeOracle StmtIn U).Domain)
    {β : Type} [MeasurableSpace β]
    (k : (duplexSpongeOracle StmtIn U).Range q → SpongeRealization StmtIn U → ProbComp β) :
    𝒟[uniformTableExtension table h >>= fun r =>
      uniformTableExtension (table.recordAnswer q (r.val.answer q))
        (SpongeTable.nonempty_recordAnswer r q) >>= fun r' => k (r.val.answer q) r'.val] =
    𝒟[uniformTableExtension table h >>= fun r => k (r.val.answer q) r.val] := by
  classical
  let observe := fun r : TableExtensions table => r.val.answer q
  let := h
  let := SampleableType.ofFintype (TableExtensions table)
  refine Eq.trans ?_ (UniformPreimage.bind_uniform_fiber_observe observe (fun a r => k a r.val))
  refine evalDist_bind_congr _ _ _ fun r => ?_
  let fiberEquiv : UniformPreimage.Preimage observe (observe r) ≃
      TableExtensions (table.recordAnswer q (r.val.answer q)) :=
    { toFun := fun u => ⟨u.val.val, (SpongeTable.extends_recordAnswer_iff r.property q u.val.val).2
        ⟨u.val.property, u.property⟩⟩
      invFun := fun u =>
        ⟨⟨u.val, ((SpongeTable.extends_recordAnswer_iff r.property q u.val).1 u.property).1⟩,
          ((SpongeTable.extends_recordAnswer_iff r.property q u.val).1 u.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := UniformPreimage.preimage_apply_nonempty observe r
  let := SpongeTable.nonempty_recordAnswer r q
  let := SampleableType.ofFintype (UniformPreimage.Preimage observe (observe r))
  let := SampleableType.ofFintype (TableExtensions (table.recordAnswer q (r.val.answer q)))
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective fiberEquiv.bijective
  have h := h.bind_left (fun u => k (observe r) u.val)
  simpa only [fiberEquiv, Equiv.coe_fn_mk, uniformTableExtension, uniformElement,
    UniformPreimage.sampleUniformPreimage, bind_map_left] using h.evalDist_eq.symm

omit [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] [Fintype StmtIn] [Fintype U] in
/-- A uniform element read through an equivalence with a product has a uniform first
coordinate. -/
private theorem map_fst_uniformElement_equiv {A B C : Type} [Fintype A] [Nonempty A]
    [SampleableType B] [SampleableType C] (e : A ≃ B × C) :
    (fun a => (e a).1) <$> uniformElement A =ᵈ ($ᵗ B) := by
  let := SampleableType.ofFintype A
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective
    (β := B × C)).map Prod.fst
  rw [Functor.map_map] at h
  refine h.trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [_root_.map_bind, map_pure]
  let : MeasurableSpace B := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  refine (evalDist_bind_congr _ _ (fun b => pure b) fun b =>
    OracleComp.evalDist_bind_const _ _).trans ?_
  rw [bind_pure]

/-- At a statement with no cached hash, a uniform extension has a uniform hash value. -/
private theorem map_hash_uniformTableExtension [∀ n, SampleableType (Vector U n)]
    (table : SpongeTable StmtIn U) (h : Nonempty (TableExtensions table)) (stmt : StmtIn)
    (hfresh : table.hashLookup stmt = none) :
    (fun r => r.val.1 stmt) <$> uniformTableExtension table h =ᵈ
      ($ᵗ (Vector U (SpongeSize.C U))) := by
  classical
  have hupdate (r : TableExtensions table) (value : Vector U (SpongeSize.C U)) :
      table.Extends (Function.update r.val.1 stmt value, r.val.2) := by
    refine ⟨fun entry hmem => ?_, r.property.2⟩
    cases entry with
    | hash stmt' value' =>
      have hne : stmt' ≠ stmt := by
        rintro rfl
        exact SpongeTable.hash_not_mem_of_hashLookup hfresh value' hmem
      simpa [SpongeTableEntry.HashAgrees, Function.update_of_ne hne] using r.property.1 _ hmem
    | forward => trivial
    | inverse => trivial
  let base := Classical.choice h
  let fixed := base.val.1 stmt
  let : Nonempty {r : TableExtensions table // r.val.1 stmt = fixed} := ⟨⟨base, rfl⟩⟩
  let : SampleableType {r : TableExtensions table // r.val.1 stmt = fixed} :=
    SampleableType.ofFintype _
  let e : TableExtensions table ≃
      Vector U (SpongeSize.C U) × {r : TableExtensions table // r.val.1 stmt = fixed} :=
    { toFun := fun r => (r.val.1 stmt, ⟨⟨_, hupdate r fixed⟩, by simp⟩)
      invFun := fun p => ⟨_, hupdate p.2.val p.1⟩
      left_inv := fun r => by ext <;> simp
      right_inv := fun p => by
        obtain ⟨value, ⟨⟨⟨f, perm⟩, hr⟩, hfixed⟩⟩ := p
        simp only at hfixed
        ext <;> simp [← hfixed] }
  exact map_fst_uniformElement_equiv e

/-- The permutation of a uniform extension is a uniform extension of the recorded edges. -/
private theorem map_perm_uniformTableExtension (table : SpongeTable StmtIn U)
    (h : Nonempty (TableExtensions table)) :
    (fun r => (⟨r.val.2, r.property.2⟩ : Extensions table.edges)) <$>
      uniformTableExtension table h =ᵈ
      uniformExtensions table.edges (h.map fun r => ⟨r.val.2, r.property.2⟩) := by
  classical
  let Hashes := {f : StmtIn → Vector U (SpongeSize.C U) // ∀ entry ∈ table, entry.HashAgrees f}
  let : Nonempty Hashes := h.map fun r => ⟨r.val.1, r.property.1⟩
  let : Nonempty (Extensions table.edges) := h.map fun r => ⟨r.val.2, r.property.2⟩
  let : SampleableType Hashes := SampleableType.ofFintype _
  let : SampleableType (Extensions table.edges) := SampleableType.ofFintype _
  let e : TableExtensions table ≃ Extensions table.edges × Hashes :=
    { toFun := fun r => (⟨r.val.2, r.property.2⟩, ⟨r.val.1, r.property.1⟩)
      invFun := fun p => ⟨(p.2.val, p.1.val), p.2.property, p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (map_fst_uniformElement_equiv e).trans ?_
  let : MeasurableSpace (Extensions table.edges) := ⊤
  exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)

open scoped Classical in
/-- At an input with no cached answer, a uniform extension answers with a uniform unused
output. -/
private theorem map_forward_uniformTableExtension (table : SpongeTable StmtIn U)
    (h : Nonempty (TableExtensions table)) (input : CanonicalSpongeState U)
    (hfresh : table.forwardLookup input = none) :
    haveI : Nonempty (UnusedOutputs table.edges) := unusedOutputs_nonempty table.edges
      ⟨input, SpongeTable.unused_of_forwardLookup hfresh⟩ (h.map fun r => ⟨r.val.2, r.property.2⟩)
    (fun r => r.val.2 input) <$> uniformTableExtension table h =ᵈ
      Subtype.val <$> uniformElement (UnusedOutputs table.edges) := by
  let x : UnusedInputs table.edges := ⟨input, SpongeTable.unused_of_forwardLookup hfresh⟩
  let hE : Nonempty (Extensions table.edges) := h.map fun r => ⟨r.val.2, r.property.2⟩
  have h1 := ((map_perm_uniformTableExtension table h).map (answer table.edges x)).map
    Subtype.val
  simp only [Functor.map_map] at h1
  refine h1.trans ?_
  have h2 := (evalDistEq_iff_evalDist_eq.mpr
    (map_answer_uniformExtensions table.edges x hE)).map Subtype.val
  rw [Functor.map_map] at h2
  let : MeasurableSpace (UnusedOutputs table.edges) := ⊤
  refine h2.trans ((EvalDistEq.of_evalDist_eq ?_).map Subtype.val)
  exact SampleableType.evalDist_uniformSample_inst_irrel _ _

open scoped Classical in
/-- At an output with no cached answer, a uniform extension answers an inverse query with a
uniform unused input. -/
private theorem map_inverse_uniformTableExtension (table : SpongeTable StmtIn U)
    (h : Nonempty (TableExtensions table)) (output : CanonicalSpongeState U)
    (hfresh : table.inverseLookup output = none) :
    haveI : Nonempty (UnusedInputs table.edges) :=
      (h.map fun r => ⟨r.val.2, r.property.2⟩).map (RandomPermutation.inverseAnswer
        ⟨table.edges, h.map fun r => ⟨r.val.2, r.property.2⟩⟩
        ⟨output, SpongeTable.unused_of_inverseLookup hfresh⟩)
    (fun r => r.val.2.symm output) <$> uniformTableExtension table h =ᵈ
      Subtype.val <$> uniformElement (UnusedInputs table.edges) := by
  let trace : RandomPermutation.Trace (CanonicalSpongeState U) :=
    ⟨table.edges, h.map fun r => ⟨r.val.2, r.property.2⟩⟩
  let y : UnusedOutputs trace.edges := ⟨output, SpongeTable.unused_of_inverseLookup hfresh⟩
  have h1 := ((map_perm_uniformTableExtension table h).map
    (RandomPermutation.inverseAnswer trace y)).map Subtype.val
  simp only [Functor.map_map] at h1
  refine h1.trans ?_
  have h2 := (evalDistEq_iff_evalDist_eq.mpr
    (RandomPermutation.map_inverseAnswer_uniformExtensions trace y)).map Subtype.val
  rw [Functor.map_map] at h2
  let : MeasurableSpace (UnusedInputs table.edges) := ⊤
  refine h2.trans ((EvalDistEq.of_evalDist_eq ?_).map Subtype.val)
  exact SampleableType.evalDist_uniformSample_inst_irrel _ _

/-- One lazy answer is the answer of a uniform extension, recorded in the table. -/
private theorem lazySpongeImpl_run_evalDistEq [∀ n, SampleableType (Vector U n)]
    (table : SpongeTable StmtIn U) (h : Nonempty (TableExtensions table))
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    (lazySpongeImpl q).run table =ᵈ
      (fun r => (r.val.answer q, table.recordAnswer q (r.val.answer q))) <$>
        uniformTableExtension table h := by
  rcases q with stmt | input | output
  · cases hl : table.hashLookup stmt with
    | some value =>
      have hans : ∀ r : TableExtensions table, r.val.1 stmt = value := fun r =>
        r.property.1 _ (SpongeTable.hash_mem_of_hashLookup hl)
      simpa [lazySpongeImpl, lazyHash, hl, SpongeTable.recordAnswer, SpongeRealization.answer,
        hans] using (EvalDistEq.map_const (uniformTableExtension table h) (value, table)).symm
    | none =>
      have hmarg := (map_hash_uniformTableExtension table h stmt hl).map
        (fun value => (value, SpongeTableEntry.hash stmt value :: table))
      rw [Functor.map_map] at hmarg
      simpa [lazySpongeImpl, lazyHash, hl, SpongeTable.recordAnswer, SpongeRealization.answer]
        using hmarg.symm
  · cases hl : table.forwardLookup input with
    | some output =>
      have hans : ∀ r : TableExtensions table, r.val.2 input = output := fun r =>
        r.property.2 _ (SpongeTable.mem_edges_of_forwardLookup hl)
      simpa [lazySpongeImpl, lazyForward, hl, SpongeTable.recordAnswer,
        SpongeRealization.answer, hans] using
        (EvalDistEq.map_const (uniformTableExtension table h) (output, table)).symm
    | none =>
      have hmarg := (map_forward_uniformTableExtension table h input hl).map
        (fun output => (output, SpongeTableEntry.forward input output :: table))
      rw [Functor.map_map] at hmarg
      have hne : Nonempty (UnusedOutputs table.edges) := unusedOutputs_nonempty table.edges
        ⟨input, SpongeTable.unused_of_forwardLookup hl⟩ (h.map fun r => ⟨r.val.2, r.property.2⟩)
      have hrun : (lazySpongeImpl (.inr (.inl input))).run table =
          (fun output => (output, SpongeTableEntry.forward input output :: table)) <$>
            (Subtype.val <$> uniformElement (UnusedOutputs table.edges)) := by
        simp [lazySpongeImpl, lazyForward, hl, hne, -nonempty_subtype]
      rw [hrun, Functor.map_map]
      simpa [SpongeTable.recordAnswer, SpongeRealization.answer, hl] using hmarg.symm
  · cases hl : table.inverseLookup output with
    | some input =>
      have hans : ∀ r : TableExtensions table, r.val.2.symm output = input := fun r =>
        r.val.2.symm_apply_eq.mpr (r.property.2 _ (SpongeTable.mem_edges_of_inverseLookup hl)).symm
      simpa [lazySpongeImpl, lazyInverse, hl, SpongeTable.recordAnswer,
        SpongeRealization.answer, hans] using
        (EvalDistEq.map_const (uniformTableExtension table h) (input, table)).symm
    | none =>
      have hmarg := (map_inverse_uniformTableExtension table h output hl).map
        (fun input => (input, SpongeTableEntry.inverse input output :: table))
      rw [Functor.map_map] at hmarg
      have hne : Nonempty (UnusedInputs table.edges) :=
        (h.map fun r => ⟨r.val.2, r.property.2⟩).map (RandomPermutation.inverseAnswer
          ⟨table.edges, h.map fun r => ⟨r.val.2, r.property.2⟩⟩
          ⟨output, SpongeTable.unused_of_inverseLookup hl⟩)
      have hrun : (lazySpongeImpl (.inr (.inr output))).run table =
          (fun input => (input, SpongeTableEntry.inverse input output :: table)) <$>
            (Subtype.val <$> uniformElement (UnusedInputs table.edges)) := by
        simp [lazySpongeImpl, lazyInverse, hl, hne, -nonempty_subtype]
      rw [hrun, Functor.map_map]
      simpa [SpongeTable.recordAnswer, SpongeRealization.answer, hl] using hmarg.symm

omit [DecidableEq StmtIn] [DecidableEq U] [Fintype StmtIn] [Fintype U] in
/-- The fixed oracle family of a realization answers by the realization. -/
private theorem answer_run_family (r : SpongeRealization StmtIn U)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    (DuplexSpongeOracleFamily.answer q).run r.family = pure (r.answer q, r.family) := by
  rcases q with stmt | input | output <;> rfl

open scoped Classical in
/-- A uniform realization extending the final table, when it has one. -/
noncomputable def finalRealization (table : SpongeTable StmtIn U) :
    ProbComp (Option (SpongeRealization StmtIn U)) :=
  if h : Nonempty (TableExtensions table) then
    (fun r => some r.val) <$> uniformTableExtension table h
  else pure none

variable {ι : Type} {ambient : OracleSpec ι}

omit [DecidableEq StmtIn] [DecidableEq U] [Fintype StmtIn] [Fintype U] in
/-- One query of a game program, followed by a continuation, by query family. -/
private theorem gameImpl_run_query_bind {σ τ α β : Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT τ ProbComp))
    (q : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
    (f : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Range q →
      OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : σ × τ) (k : α × σ × τ → ProbComp β) :
    ((simulateQ (gameImpl ambientImpl spongeImpl)
      (liftM (OracleSpec.query q) >>= f)).run s >>= k) =
    match q, f with
    | .inl n, f => (query (spec := unifSpec) n : ProbComp _) >>= fun v =>
        (simulateQ (gameImpl ambientImpl spongeImpl) (f v)).run s >>= k
    | .inr (.inl q), f => (ambientImpl q).run s.1 >>= fun v =>
        (simulateQ (gameImpl ambientImpl spongeImpl) (f v.1)).run (v.2, s.2) >>= k
    | .inr (.inr q), f => (spongeImpl q).run s.2 >>= fun v =>
        (simulateQ (gameImpl ambientImpl spongeImpl) (f v.1)).run (s.1, v.2) >>= k := by
  rcases q with n | q | q <;>
    simp [simulateQ_bind, StateT.run_bind, gameImpl, bind_assoc]

/-- **Lazy/eager invariant.** From any satisfiable table, the lazy run followed by a uniform
extension of the final table has the law of a uniform extension of the initial table followed by
the eager run against it. -/
private theorem lazy_run_extension_evalDist [∀ n, SampleableType (Vector U n)]
    {σ α : Type} (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (a : σ)
    (table : SpongeTable StmtIn U) (h : Nonempty (TableExtensions table)) :
    (letI : MeasurableSpace (α × σ × Option (SpongeRealization StmtIn U)) := ⊤
    𝒟[(simulateQ (gameImpl ambientImpl lazySpongeImpl) oa).run (a, table) >>= fun z =>
      (fun r => (z.1, z.2.1, r)) <$> finalRealization z.2.2] =
    𝒟[uniformTableExtension table h >>= fun r =>
      (simulateQ (gameImpl ambientImpl DuplexSpongeOracleFamily.answer) oa).run
        (a, r.val.family) >>= fun z => pure (z.1, z.2.1, some r.val)]) := by
  let : MeasurableSpace (α × σ × Option (SpongeRealization StmtIn U)) := ⊤
  induction oa using OracleComp.inductionOn generalizing a table with
  | pure x =>
    simp [finalRealization, h, map_eq_bind_pure_comp]
  | query_bind q f ih =>
    rcases q with n | q | q
    · simp only [gameImpl_run_query_bind]
      refine (evalDist_bind_congr _ _ _ fun v => ih v a table h).trans ?_
      exact OracleComp.evalDist_bind_bind_swap _ _ _
    · simp only [gameImpl_run_query_bind]
      refine (evalDist_bind_congr _ _ _ fun (v : ambient.Range q × σ) =>
        ih v.1 v.2 table h).trans ?_
      exact OracleComp.evalDist_bind_bind_swap _ _ _
    · simp only [gameImpl_run_query_bind, answer_run_family, pure_bind]
      refine (((lazySpongeImpl_run_evalDistEq table h q).bind_left _).evalDist_eq).trans ?_
      rw [bind_map_left]
      refine (evalDist_bind_congr _ _ _ fun r => ih _ a _
        (SpongeTable.nonempty_recordAnswer r q)).trans ?_
      exact bind_uniformTableExtension_record table h q fun v r =>
        (simulateQ (gameImpl ambientImpl DuplexSpongeOracleFamily.answer) (f v)).run
          (a, r.family) >>= fun z => pure (z.1, z.2.1, some r)

end Tables

variable {ι : Type} {ambient : OracleSpec ι}

/-- The ideal oracle distribution samples the family of a uniform realization. -/
private theorem sample_evalDistEq_uniformTableExtension [VCVCompatible StmtIn] [VCVCompatible U]
    (h : Nonempty (TableExtensions ([] : SpongeTable StmtIn U))) :
    (fun r => r.val.family) <$> uniformTableExtension [] h =ᵈ
      DuplexSpongeOracleFamily.sample StmtIn U := by
  let : SampleableType (StmtIn → Vector U (SpongeSize.C U)) :=
    SampleableType.piOfFintype fun _ : StmtIn => Vector U (SpongeSize.C U)
  let : SampleableType (Equiv.Perm (CanonicalSpongeState U)) := SampleableType.ofFintype _
  have hsample : DuplexSpongeOracleFamily.sample StmtIn U =
      SpongeRealization.family <$> ($ᵗ (SpongeRealization StmtIn U)) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp [DuplexSpongeOracleFamily.sample, duplexSpongeHashOracleDistribution,
      duplexSpongePermutationOracleDistribution, SpongeRealization.family]
    rfl
  rw [hsample, ← Functor.map_map]
  refine EvalDistEq.map ?_ _
  classical
  let := h
  let : SampleableType (TableExtensions ([] : SpongeTable StmtIn U)) :=
    SampleableType.ofFintype _
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective
    ⟨Subtype.val_injective, fun r => ⟨⟨r, by simp [SpongeTable.Extends, SpongeTable.edges]⟩, rfl⟩⟩

/-- Answering lazily from the empty table has the output law of answering from one sampled
hash function and permutation. -/
theorem map_fst_lazy_run_evalDistEq [VCVCompatible StmtIn] [VCVCompatible U]
    [∀ n, SampleableType (Vector U n)] {σ α : Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (a : σ) :
    Prod.fst <$> (simulateQ (gameImpl ambientImpl lazySpongeImpl) oa).run (a, []) =ᵈ
      (DuplexSpongeOracleFamily.sample StmtIn U >>= fun realization =>
        Prod.fst <$> (simulateQ (gameImpl ambientImpl DuplexSpongeOracleFamily.answer) oa).run
          (a, realization)) := by
  have h : Nonempty (TableExtensions ([] : SpongeTable StmtIn U)) :=
    ⟨⟨(fun _ => default, 1), by simp [SpongeTable.Extends, SpongeTable.edges]⟩⟩
  have hmain := (evalDistEq_iff_evalDist_eq.mpr
    (lazy_run_extension_evalDist ambientImpl oa a [] h)).map Prod.fst
  simp only [_root_.map_bind, Functor.map_map, map_pure] at hmain
  refine EvalDistEq.trans ?_ (hmain.trans ?_)
  · rw [map_eq_bind_pure_comp]
    exact EvalDistEq.bind_right _ fun z => (EvalDistEq.map_const _ _).symm
  · refine EvalDistEq.trans ?_ ((sample_evalDistEq_uniformTableExtension h).bind_left _)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact EvalDistEq.refl _

section Soundness

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable [SpongeUnit U] {StmtOut : Type} {δ : Nat} {protocol : ProtocolSpec}

/-- The ambient world and the eager sponge family of `idealWorldWith` answer as `gameImpl`. -/
theorem idealWorldWith_withImports_impl [VCVCompatible StmtIn] [VCVCompatible U]
    (world : StatefulOracle unifSpec ambient) :
    (idealWorldWith (StmtIn := StmtIn) (U := U) world).withImports.impl =
      gameImpl world.impl DuplexSpongeOracleFamily.answer := by
  ext q : 1
  rcases q with n | q | q
  · rfl
  · refine StateT.ext fun s => ?_
    change Prod.map id (·, s.2) <$> (world.impl q).run s.1 = _
    rw [map_eq_bind_pure_comp]
    rfl
  · rfl

/-- The DSFS soundness program samples the ambient state and one realization, then runs
the soundness core against the fixed realization. -/
private theorem soundnessProgram_duplexSpongeFiatShamir_eq_eager [VCVCompatible StmtIn]
    [VCVCompatible U]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    {Out : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) Out) :
    NARG.Verifier.soundnessProgram (Verifier.duplexSpongeFiatShamir V codec δ)
        (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv =
      (world.init >>= fun a => DuplexSpongeOracleFamily.sample StmtIn U >>= fun realization =>
        Prod.fst <$> (simulateQ (gameImpl world.impl DuplexSpongeOracleFamily.answer)
          (dsfsSoundnessCore V codec adv)).run (a, realization)) := by
  unfold NARG.Verifier.soundnessProgram
  rw [NARG.adaptiveRun_eq, ProtocolSpec.narg.experiment_prod _ _ PUnit.unit rfl]
  unfold StatefulOracle.experiment StatefulOracle.runGame
  rw [idealWorldWith_withImports_impl]
  change _ <$> ((world.init >>= fun a => DuplexSpongeOracleFamily.sample StmtIn U >>= fun r =>
    pure (a, r)) >>= fun s : world.State × DuplexSpongeOracleFamily StmtIn U =>
      (simulateQ (gameImpl world.impl DuplexSpongeOracleFamily.answer) _).run' s) = _
  simp only [_root_.map_bind, bind_assoc]
  refine bind_congr fun a => bind_congr fun r => ?_
  rw [LawfulMonad.pure_bind, StateT.run'_eq, Functor.map_map]
  have hmap : ∀ {α β : Type} (g : α → β) (oa : OracleComp _ α),
      Prod.fst <$> (simulateQ (gameImpl world.impl DuplexSpongeOracleFamily.answer)
        (g <$> oa)).run (a, r) =
      (fun z => g z.1) <$> (simulateQ (gameImpl world.impl DuplexSpongeOracleFamily.answer)
        oa).run (a, r) := by
    intro α β g oa
    simp [simulateQ_map, StateT.run_map, Functor.map_map]
  rw [← hmap]
  congr 3
  simp only [dsfsSoundnessCore, _root_.map_bind]
  rfl

/-- **Lazy-sponge hop for every program.** A program in the ideal duplex-sponge world has the output
law of the program run against the lazy ideal sponge from the empty table. -/
theorem experiment_idealWorldWith_evalDistEq_lazy [VCVCompatible StmtIn] [VCVCompatible U]
    [∀ n, SampleableType (Vector U n)] (world : StatefulOracle unifSpec ambient)
    {α : Type} (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment program =ᵈ
      Prod.fst <$> playGame world lazySpongeImpl [] program := by
  unfold StatefulOracle.experiment StatefulOracle.runGame
  rw [idealWorldWith_withImports_impl]
  change ((world.init >>= fun a => DuplexSpongeOracleFamily.sample StmtIn U >>= fun r =>
    pure (a, r)) >>= fun s : world.State × DuplexSpongeOracleFamily StmtIn U =>
      (simulateQ (gameImpl world.impl DuplexSpongeOracleFamily.answer) program).run' s) =ᵈ _
  simp only [playGame, _root_.map_bind, bind_assoc, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  have h := (map_fst_lazy_run_evalDistEq world.impl program a).symm
  simp only [map_eq_bind_pure_comp, Function.comp_def] at h
  simpa only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    LawfulMonad.pure_bind] using h

/-- The DSFS soundness program in the ideal world is the soundness core run in that world. -/
private theorem soundnessProgram_duplexSpongeFiatShamir_eq_experiment [VCVCompatible StmtIn]
    [VCVCompatible U]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    {Out : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) Out) :
    NARG.Verifier.soundnessProgram (Verifier.duplexSpongeFiatShamir V codec δ)
        (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv =
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (dsfsSoundnessCore V codec adv) := by
  rw [soundnessProgram_duplexSpongeFiatShamir_eq_eager]
  unfold StatefulOracle.experiment StatefulOracle.runGame
  rw [idealWorldWith_withImports_impl]
  change _ = ((world.init >>= fun a => DuplexSpongeOracleFamily.sample StmtIn U >>= fun r =>
    pure (a, r)) >>= fun s : world.State × DuplexSpongeOracleFamily StmtIn U =>
      (simulateQ (gameImpl world.impl DuplexSpongeOracleFamily.answer) _).run' s)
  simp only [bind_assoc, LawfulMonad.pure_bind, StateT.run'_eq]

/-- **Lazy-sponge hop.** The DSFS soundness program in the ideal world has the output law of the
soundness core run against the lazy ideal oracle from the empty table. -/
theorem soundnessProgram_duplexSpongeFiatShamir_eq_lazy [VCVCompatible StmtIn]
    [VCVCompatible U] [∀ n, SampleableType (Vector U n)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    {Out : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) Out) :
    NARG.Verifier.soundnessProgram (Verifier.duplexSpongeFiatShamir V codec δ)
        (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv =ᵈ
      Prod.fst <$> playGame world lazySpongeImpl [] (dsfsSoundnessCore V codec adv) := by
  rw [soundnessProgram_duplexSpongeFiatShamir_eq_experiment]
  exact experiment_idealWorldWith_evalDistEq_lazy world _

end Soundness

end Interactive.DuplexSponge
