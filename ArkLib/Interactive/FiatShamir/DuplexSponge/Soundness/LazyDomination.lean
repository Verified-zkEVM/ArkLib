/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazySponge
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The lazy sponge oracle is dominated by the simulator until a capacity collision

The simulator run with fresh uniform blocks (`simulatorWith codec freshBlockSource`) answers every
fresh query with a uniform value: a hash query with a uniform capacity segment, a forward or
inverse query with a uniform state (a programmed forward answer joins a uniform rate block with a
uniform capacity, which is again a uniform state). The lazy ideal oracle `lazySpongeImpl` answers
a fresh permutation query uniformly among the unused outputs, respectively inputs, of the
recorded edges. Cached answers of both are read from the same table.

If the simulator's table stays collision free after a fresh forward answer, that answer's
capacity occurs nowhere in the older table, so the answer is not the output of a recorded edge;
the same holds for inverse answers and inputs. On such answers the simulator puts mass
`1 / |state space|`, at most the lazy oracle's mass `1 / |unused states|`. Hence the lazy oracle
is dominated by the simulator until the table has a capacity collision, and any event of the
lazy game is bounded by the same event or a collision in the simulator game
(`prEvent_playGame_lazy_le_simulator`).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec OracleComp.PermutationConditioning

/-! ## Pointwise domination of output distributions -/

/-- If every output outside `B` has at most the mass under `D₁` that it has under `D₂`, then an
event conjoined with `¬B` under `D₁` has at most the mass of the event under `D₂`. -/
private theorem prEvent_and_not_le_of_singleton_le {A : Type} (D₁ D₂ : ProbComp A) (B R : A → Prop)
    (h : ∀ a, ¬B a → Pr{let x ← D₁}[x = a] ≤ Pr{let x ← D₂}[x = a]) :
    Pr{let x ← D₁}[R x ∧ ¬B x] ≤ Pr{let x ← D₂}[R x] := by
  classical
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun a => ?_
  by_cases hR : R a
  · by_cases hB : B a
    · simp [hR, hB]
    · simpa [hR, hB] using h a hB
  · simp [hR]

/-- A uniform element of `α` hits a point of a subtype with at most the probability of a uniform
element of the subtype (or of `α`, if the subtype is empty). -/
private theorem prEvent_uniformSample_le_uniformSubtype {α : Type} [SampleableType α] (p : α → Prop)
    {_ : Fintype {x // p x}} {_ : Decidable (Nonempty {x // p x})} {y : α} (hy : p y) :
    Pr{let x ← $ᵗ α}[x = y] ≤
      Pr{let x ← (if _ : Nonempty {x // p x} then Subtype.val <$> uniformElement {x // p x}
        else $ᵗ α)}[x = y] := by
  by_cases hne : Nonempty {x // p x}
  · simp only [hne, ↓reduceDIte]
    rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard]
    calc (Nat.card α : ENNReal)⁻¹ ≤ (Nat.card {x // p x} : ENNReal)⁻¹ :=
          ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Finite.card_subtype_le p))
      _ = Pr{let x ← uniformElement {x // p x}}[x = ⟨y, hy⟩] := by
          have := hne
          let := SampleableType.ofFintype {x // p x}
          exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard _).symm
      _ = _ := by
          simp only [prEvent_norm]
          exact prEvent_congr _ _ _ fun x => Subtype.ext_iff
  · simp only [hne, ↓reduceDIte, le_refl]

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U]

/-! ## Collision-free answers are unused -/

/-- Both endpoints of a recorded edge have their capacity among the table's capacities. -/
private theorem capacitySegment_mem_capacities_of_mem_edges {table : SpongeTable StmtIn U}
    {edge : CanonicalSpongeState U × CanonicalSpongeState U} (h : edge ∈ table.edges) :
    edge.1.capacitySegment ∈ table.capacities ∧ edge.2.capacitySegment ∈ table.capacities := by
  obtain ⟨entry, hmem, hedge⟩ := List.mem_filterMap.1 h
  have hcap : edge.1.capacitySegment ∈ entry.capacities ∧
      edge.2.capacitySegment ∈ entry.capacities := by
    cases entry with
    | hash => simp [SpongeTableEntry.edge?] at hedge
    | forward x y =>
        simp only [SpongeTableEntry.edge?, Option.some.injEq] at hedge
        subst hedge
        exact ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), List.mem_cons_self⟩
    | inverse x y =>
        simp only [SpongeTableEntry.edge?, Option.some.injEq] at hedge
        subst hedge
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
  exact ⟨List.mem_flatMap.2 ⟨entry, hmem, hcap.1⟩, List.mem_flatMap.2 ⟨entry, hmem, hcap.2⟩⟩

/-- A forward answer that keeps the table collision free is an unused output. -/
private theorem forward_unused_of_collisionFree {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (h : SpongeTable.CollisionFree (.forward input output :: table)) :
    ∀ edge ∈ table.edges, output ≠ edge.2 := by
  rintro edge hedge rfl
  exact h.1 (capacitySegment_mem_capacities_of_mem_edges hedge).2

/-- An inverse answer that keeps the table collision free is an unused input. -/
private theorem inverse_unused_of_collisionFree {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (h : SpongeTable.CollisionFree (.inverse input output :: table)) :
    ∀ edge ∈ table.edges, input ≠ edge.1 := by
  rintro edge hedge rfl
  exact h.1 (capacitySegment_mem_capacities_of_mem_edges hedge).1

/-! ## A joined rate block and capacity is a uniform state -/

/-- Joining a rate block and a capacity segment is a bijection onto states. -/
private theorem joinSpongeState_bijective :
    Function.Bijective (Function.uncurry (joinSpongeState (U := U))) := by
  constructor
  · rintro ⟨r, c⟩ ⟨r', c'⟩ h
    have h' := congrArg Vector.toList h
    simp only [Function.uncurry_apply_pair, joinSpongeState, Vector.toList_cast,
      Vector.toList_append] at h'
    obtain ⟨hr, hc⟩ := List.append_inj h' (by simp)
    rw [Vector.toList_inj] at hr hc
    rw [hr, hc]
  · intro v
    exact ⟨(v.rateSegment, v.capacitySegment), CanonicalSpongeState.rate_capacity_recompose v⟩

/-- A uniform rate block joined with a uniform capacity is a uniform state. -/
private theorem prEvent_joinSpongeState_eq [∀ n, SampleableType (Vector U n)]
    (y : CanonicalSpongeState U) :
    Pr{let r ← $ᵗ Vector U (SpongeSize.R U); let c ← $ᵗ Vector U (SpongeSize.C U)}[
      joinSpongeState r c = y] = Pr{let x ← $ᵗ CanonicalSpongeState U}[x = y] :=
  SampleableType.prEvent_uniformSample_pair_of_bijective joinSpongeState_bijective (· = y)

/-! ## Lifting domination through the game handler -/

/-- Domination of sponge handlers until `bad` lifts to the game handlers that add private coins
and a common ambient handler. -/
private theorem gameImpl_dominatedUntilBad {α σ₁ σ₂ : Type}
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    {impl₁ : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ₁ ProbComp)}
    {impl₂ : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ₂ ProbComp)}
    {g : σ₁ → σ₂} {bad : σ₁ → Prop}
    (h : QueryImpl.DominatedUntilBad impl₁ impl₂ g (fun _ => True) bad) :
    QueryImpl.DominatedUntilBad (gameImpl ambientImpl impl₁) (gameImpl ambientImpl impl₂)
      (Prod.map id g) (fun _ => True) (fun s => bad s.2) := by
  intro t s _ hb Q
  rcases t with n | q | q
  · simp only [gameImpl, StateT.run_lift, prEvent_norm]
    exact prEvent_mono _ _ _ fun _ hx => hx.1
  · simp only [gameImpl, StateT.run_mk, prEvent_norm]
    exact prEvent_mono _ _ _ fun _ hx => hx.1
  · simp only [gameImpl, StateT.run_mk, prEvent_norm]
    exact h q s.2 trivial hb fun z => Q (z.1, (s.1, z.2))

/-- A predicate of the sponge state preserved by the sponge handler is preserved by the game
handler. -/
theorem gameImpl_preservesInv {α σ₁ : Type}
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    {impl₁ : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ₁ ProbComp)}
    {bad : σ₁ → Prop} (h : QueryImpl.PreservesInv impl₁ bad) :
    QueryImpl.PreservesInv (gameImpl ambientImpl impl₁) (fun s => bad s.2) := by
  intro t s hs
  rcases t with n | q | q
  · simp [gameImpl, hs]
  · intro z hz
    simp only [gameImpl, add_apply_inr, add_apply_inl, bind_pure_comp, QueryImpl.mk_apply,
      StateT.run_mk, MonadAttach.support_map, Set.mem_image, MonadAttach.mem_support,
      Prod.exists] at hz
    obtain ⟨a, b, -, rfl⟩ := hz
    exact hs
  · intro z hz
    simp only [gameImpl, add_apply_inr, bind_pure_comp, QueryImpl.mk_apply, StateT.run_mk,
      MonadAttach.support_map, Set.mem_image, MonadAttach.mem_support, Prod.exists] at hz
    obtain ⟨a, b, hab, rfl⟩ := hz
    exact h q s.2 hs _ hab

/-- If the sponge handler `impl₂` is dominated by `impl₁` until `bad` and `impl₁` preserves
`bad`, an output event of the game run with `impl₂` is bounded by the same event or `bad` of the
final sponge state in the game run with `impl₁`. -/
private theorem prEvent_playGame_le_of_dominatedUntilBad {α σ₁ σ₂ : Type}
    (world : StatefulOracle unifSpec ambient)
    {impl₁ : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ₁ ProbComp)}
    {impl₂ : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ₂ ProbComp)}
    {g : σ₁ → σ₂} {bad : σ₁ → Prop}
    (h : QueryImpl.DominatedUntilBad impl₁ impl₂ g (fun _ => True) bad)
    (hbad : QueryImpl.PreservesInv impl₁ bad) (start : σ₁)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (P : α → Prop) :
    Pr{let z ← playGame world impl₂ (g start) program}[P z.1] ≤
      Pr{let z ← playGame world impl₁ start program}[P z.1 ∨ bad z.2] := by
  unfold playGame
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun a => ?_
  have key := (gameImpl_dominatedUntilBad world.impl h).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (gameImpl_preservesInv world.impl hbad) program (a, start)
    trivial fun z => P z.1
  simpa only [prEvent_norm, Prod.map_apply, id_eq] using key

/-! ## The fresh-block source -/

section FreshBlocks

variable [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : Protocol}

/-- The fresh-block source runs a lifted private-coin computation unchanged. -/
private theorem freshBlockSource_run_liftComp {α : Type} (mx : ProbComp α) (u : Unit) :
    (simulateQ (freshBlockSource (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol))
      (liftM mx)).run u = (fun a => (a, u)) <$> mx :=
  QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun t s => by
    rw [OracleComp.liftComp_liftM_query]
    change StateT.run (simulateQ (freshBlockSource (StmtIn := StmtIn) (U := U) (δ := δ)
      (protocol := protocol)) (liftM ((squeezeBlockSpec StmtIn U δ protocol + unifSpec).query
      (.inr t)))) s = _
    simp [freshBlockSource]) mx u

/-- A block query to the fresh-block source draws a uniform rate block. -/
private theorem prEvent_freshBlockSource_inl_run_bind (key : SqueezeKey StmtIn U δ protocol)
    (u : Unit)
    (k : Vector U (SpongeSize.R U) → ProbComp Prop) :
    prEvent ((freshBlockSource (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol)
      (.inl key)).run u >>= fun a => k a.1) = prEvent ($ᵗ Vector U (SpongeSize.R U) >>= k) := by
  have h : ∀ {β : Type} (m : ProbComp β) (k : β → ProbComp Prop),
      (StateT.lift m : StateT Unit ProbComp β).run u >>= (fun a => k a.1) = m >>= k := by
    intros
    simp
  exact congrArg prEvent (h (β := (squeezeBlockSpec StmtIn U δ protocol + unifSpec).Range
    (.inl key)) ($ᵗ Vector U (SpongeSize.R U)) k)

/-! ## Domination of the lazy oracle by the simulator -/

variable [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

/-- The simulator with fresh blocks never repairs a capacity collision. -/
private theorem simulatorWith_freshBlockSource_preservesInv (codec : Codec protocol U) :
    QueryImpl.PreservesInv (simulatorWith (StmtIn := StmtIn) (δ := δ) codec freshBlockSource)
      (fun s => ¬ SpongeTable.CollisionFree s.1.table) := by
  have hcons : ∀ (entry : SpongeTableEntry StmtIn U) (table : SpongeTable StmtIn U),
      ¬ SpongeTable.CollisionFree table → ¬ SpongeTable.CollisionFree (entry :: table) :=
    fun _ _ h h' => h h'.2.2
  rintro t ⟨st, ⟨⟩⟩ hb
  change ¬ SpongeTable.CollisionFree st.table at hb
  rcases t with stmt | input | output
  · cases hlook : st.table.hashLookup stmt <;>
      simp [simulatorWith, simulatorImpl, simulatorHash, hlook, simulatorUniform,
        freshBlockSource_run_liftComp, SpongeTable.CollisionFree, hb]
  · cases hlook : st.table.forwardLookup input
    · cases hk : freshSqueezeKey codec st input
      · simp [simulatorWith, simulatorImpl, simulatorForward, hlook, hk, simulatorUniform,
          freshBlockSource_run_liftComp, SpongeTable.CollisionFree, hb]
      · intro z hz
        simp only [add_apply_inr, add_apply_inl, simulatorWith, simulatorImpl, simulatorForward,
          HasQuery.instOfMonadLift_query, simulatorUniform, liftComp_eq_liftM, bind_pure_comp,
          QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_mk, hlook,
          hk, StateT.run_lift, StateT.run_map, StateT.run_set, map_pure, Functor.map_map,
          bind_map_left, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, simulateQ_map, freshBlockSource_run_liftComp, map_bind,
          MonadAttach.support_bind, MonadAttach.mem_support, MonadAttach.support_map,
          support_uniformSample, Set.image_univ, Set.mem_iUnion, Set.mem_range, exists_prop,
          Prod.exists] at hz
        obtain ⟨a, b, -, y, rfl⟩ := hz
        exact hcons _ _ hb
    · simp [simulatorWith, simulatorImpl, simulatorForward, hlook, hb]
  · cases hlook : st.table.inverseLookup output <;>
      simp [simulatorWith, simulatorImpl, simulatorInverse, hlook, simulatorUniform,
        freshBlockSource_run_liftComp, SpongeTable.CollisionFree, hb]

variable [Fintype U]

/-- **Lazy oracle dominated by the simulator.** Each step of the simulator with fresh blocks,
read on its table and restricted to collision-free post-tables, puts on every event at most the
mass of the lazy oracle's step from the same table. -/
private theorem simulatorWith_freshBlockSource_dominatedUntilBad (codec : Codec protocol U) :
    QueryImpl.DominatedUntilBad (simulatorWith (δ := δ) codec freshBlockSource)
      (lazySpongeImpl (StmtIn := StmtIn)) (fun s => s.1.table) (fun _ => True)
      (fun s => ¬ SpongeTable.CollisionFree s.1.table) := by
  rintro t ⟨st, ⟨⟩⟩ - - Q
  rcases t with stmt | input | output
  · cases hlook : st.table.hashLookup stmt
    <;> refine le_trans (le_of_eq ?_) (prEvent_mono ((lazySpongeImpl (.inl stmt)).run st.table)
      (fun z => Q z ∧ SpongeTable.CollisionFree z.2) Q fun _ h => h.1)
    <;> simp [simulatorWith, simulatorImpl, simulatorHash, hlook, lazySpongeImpl, lazyHash,
      simulatorUniform, freshBlockSource_run_liftComp, prEvent_norm]
  · cases hlook : st.table.forwardLookup input with
    | some v =>
      refine le_trans (le_of_eq ?_) (prEvent_mono
        ((lazySpongeImpl (.inr (.inl input))).run st.table)
        (fun z => Q z ∧ SpongeTable.CollisionFree z.2) Q fun _ h => h.1)
      simp [simulatorWith, simulatorImpl, simulatorForward, hlook, lazySpongeImpl, lazyForward,
        prEvent_norm]
    | none =>
      simp only [lazySpongeImpl, lazyForward, hlook, StateT.run_bind, StateT.run_get,
        StateT.run_set, StateT.run_lift, StateT.run_map, prEvent_norm]
      cases hk : freshSqueezeKey codec st input with
      | some key =>
        refine le_trans (le_of_eq ?_) (prEvent_and_not_le_of_singleton_le
          (do let r ← $ᵗ Vector U (SpongeSize.R U); let c ← $ᵗ Vector U (SpongeSize.C U)
              pure (joinSpongeState r c)) _
          (fun y => ¬ SpongeTable.CollisionFree (.forward input y :: st.table))
          (fun y => Q (y, .forward input y :: st.table)) fun y hy => ?_)
        · refine (Eq.trans ?_ (prEvent_freshBlockSource_inl_run_bind key () fun r =>
            (fun c => Q (joinSpongeState r c, .forward input (joinSpongeState r c) :: st.table) ∧
              SpongeTable.CollisionFree (.forward input (joinSpongeState r c) :: st.table)) <$>
                ($ᵗ Vector U (SpongeSize.C U)))).trans ?_
          · simp [simulatorWith, simulatorImpl, simulatorForward, hlook, hk, simulatorUniform,
              freshBlockSource_run_liftComp, prEvent_norm]
          · simp [prEvent_norm]
        · simp only [prEvent_norm]
          rw [prEvent_joinSpongeState_eq]
          exact prEvent_uniformSample_le_uniformSubtype _
            (forward_unused_of_collisionFree (not_not.1 hy))
      | none =>
        refine le_trans (le_of_eq ?_) (prEvent_and_not_le_of_singleton_le
          ($ᵗ CanonicalSpongeState U) _
          (fun y => ¬ SpongeTable.CollisionFree (.forward input y :: st.table))
          (fun y => Q (y, .forward input y :: st.table)) fun y hy =>
            prEvent_uniformSample_le_uniformSubtype _
              (forward_unused_of_collisionFree (not_not.1 hy)))
        simp [simulatorWith, simulatorImpl, simulatorForward, hlook, hk, simulatorUniform,
          freshBlockSource_run_liftComp, prEvent_norm]
  · cases hlook : st.table.inverseLookup output with
    | some v =>
      refine le_trans (le_of_eq ?_) (prEvent_mono
        ((lazySpongeImpl (.inr (.inr output))).run st.table)
        (fun z => Q z ∧ SpongeTable.CollisionFree z.2) Q fun _ h => h.1)
      simp [simulatorWith, simulatorImpl, simulatorInverse, hlook, lazySpongeImpl, lazyInverse,
        prEvent_norm]
    | none =>
      simp only [lazySpongeImpl, lazyInverse, hlook, StateT.run_bind, StateT.run_get,
        StateT.run_set, StateT.run_lift, StateT.run_map, prEvent_norm]
      refine le_trans (le_of_eq ?_) (prEvent_and_not_le_of_singleton_le
        ($ᵗ CanonicalSpongeState U) _
        (fun x => ¬ SpongeTable.CollisionFree (.inverse x output :: st.table))
        (fun x => Q (x, .inverse x output :: st.table)) fun x hx =>
          prEvent_uniformSample_le_uniformSubtype _
            (inverse_unused_of_collisionFree (not_not.1 hx)))
      simp [simulatorWith, simulatorImpl, simulatorInverse, hlook, simulatorUniform,
        freshBlockSource_run_liftComp, prEvent_norm]

/-- **Domination hop.** An output event of the game run with the lazy ideal oracle is bounded by the
same event, or a capacity collision in the final table, in the game run with the simulator and
fresh uniform blocks. -/
theorem prEvent_playGame_lazy_le_simulator (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (P : α → Prop) :
    Pr{let z ← playGame world lazySpongeImpl [] program}[P z.1] ≤
      Pr{let z ← playGame world (simulatorWith (δ := δ) codec freshBlockSource)
                  ({}, ()) program}[P z.1 ∨ ¬ z.2.1.table.CollisionFree] :=
  prEvent_playGame_le_of_dominatedUntilBad world
    (simulatorWith_freshBlockSource_dominatedUntilBad codec)
    (simulatorWith_freshBlockSource_preservesInv codec) ({}, ()) program P

end FreshBlocks

end Interactive.DuplexSponge
