/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestFreshness
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.TaggedProver

/-!
# Monitored traversal of the honest sponge

The honest phase runs under the capacity monitor, starting from the chooser's history. Before
its first permutation call, the sponge's rate begins with the salt prefix and its capacity is the
statement hash. The first call is therefore fresh unless a chooser input shares the salt prefix.
After that call, the next input capacity is a fresh answer capacity, which rate-only edits keep.
Thus every supported honest run either raises the monitor flag, matches the salt prefix of a
chooser input, or ends with a good dual table.
-/

@[expose] public section

namespace Interactive.DuplexSponge.HonestTraversal

open OracleComp OracleSpec PermutationConditioning

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The capacity segment of a canonical permutation state. -/
def capacity (x : CanonicalSpongeState U) : Vector U (SpongeSize.C U) := x.capacitySegment

omit [SpongeUnit U] in
/-- Overwriting a rate position leaves the capacity unchanged. -/
private theorem capacity_set (x : CanonicalSpongeState U) (i : Nat) (u : U)
    (hi : i < SpongeSize.N U) (hR : i < SpongeSize.R U) :
    capacity (x.set i u hi) = capacity x := by
  unfold capacity CanonicalSpongeState.capacitySegment
  ext j hj
  simp only [Vector.getElem_drop, Vector.getElem_set]
  split_ifs with h
  · omega
  · rfl

omit [SpongeUnit U] in
/-- Rate and capacity segments split a canonical permutation state. -/
def stateSplit :
    CanonicalSpongeState U ≃ Vector U (SpongeSize.R U) × Vector U (SpongeSize.C U) where
  toFun x := (x.rateSegment, x.capacitySegment)
  invFun z := (z.1.append z.2).cast (SpongeSize.R_plus_C_eq_N U)
  left_inv x := CanonicalSpongeState.rate_capacity_recompose x
  right_inv z := by
    obtain ⟨r, c⟩ := z
    have happend : (r.append c).toList = r.toList ++ c.toList := Vector.toList_append
    refine Prod.ext ?_ ?_ <;> apply Vector.toList_inj.mp
    · change (((r.append c).cast (SpongeSize.R_plus_C_eq_N U)).take (SpongeSize.R U)).toList =
        r.toList
      rw [Vector.toList_take, Vector.toList_cast, happend]
      exact List.take_left' (by simp)
    · change (((r.append c).cast (SpongeSize.R_plus_C_eq_N U)).drop (SpongeSize.R U)).toList =
        c.toList
      rw [Vector.toList_drop, Vector.toList_cast, happend]
      exact List.drop_left' (by simp)

section Monitor

variable [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] {ι σ : Type} {aux : OracleSpec ι}

/-- The capacity monitor restricted to one tag on the forward permutation slot. A proof device,
noncomputable through `CapacityMonitor.monitor`. -/
noncomputable def forwardMonitor (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (kind : CapacityMonitor.Kind) :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState U))
      (StateT (σ × CapacityMonitor.History (CanonicalSpongeState U) × Bool) ProbComp) where
  toFun x := CapacityMonitor.monitor auxImpl capacity (.inr (kind, x))

omit [SpongeUnit U] in
/-- One monitored forward call answers by an honest step and only raises the flag. -/
private theorem forwardMonitor_mem_support (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (kind : CapacityMonitor.Kind) (x : CanonicalSpongeState U) (s : σ)
    (h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool)
    {z : CanonicalSpongeState U × σ × CapacityMonitor.History (CanonicalSpongeState U) × Bool}
    (hz : z ∈ support ((forwardMonitor auxImpl kind x).run (s, h, f))) :
    ∃ w ∈ support (CapacityMonitor.step h kind x), z.1 = w.1 ∧ z.2.2.1 = w.2 ∧
      (z.2.2.2 = false → f = false ∧ ¬ CapacityMonitor.Hit capacity h kind x w.1) := by
  simp only [forwardMonitor, CapacityMonitor.monitor, StateT.run_mk, support_map,
    Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w, hw, rfl, rfl, fun hf => ?_⟩
  simpa only [Bool.or_eq_false_iff, decide_eq_false_iff_not] using hf

/-- Before the first permutation call, the sponge's leading rate symbols agree with the
target word `W` as far as absorbed, and the pending input continues the target word. -/
def Pre (W : List U) (sp : CanonicalDuplexSponge U) (l : List U) : Prop :=
  sp.squeezePos = Fin.last (SpongeSize.R U) ∧
    sp.state.toList.take (min sp.absorbPos.val W.length) = W.take sp.absorbPos.val ∧
    (sp.absorbPos.val < W.length → W.drop sp.absorbPos.val <+: l)

/-- The traversal invariant: the flag is raised, or the history is still the chooser history and
the sponge is before its first call, or the post-warmup freshness invariant holds. -/
def Inv (h1 : CapacityMonitor.History (CanonicalSpongeState U)) (W : List U)
    (h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool)
    (sp : CanonicalDuplexSponge U) (l : List U) : Prop :=
  f = true ∨ (h = h1 ∧ Pre W sp l) ∨ HonestFreshness.Invariant h capacity sp.state

omit [SpongeUnit U] [SpongeSize U] [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- Writing the next pending symbol keeps the absorbed prefix on the target word. -/
private theorem prefix_write (l W : List U) (a : Nat) (x : U) (xs : List U) (hal : a < l.length)
    (htake : l.take (min a W.length) = W.take a)
    (hrest : a < W.length → W.drop a <+: x :: xs) :
    (l.set a x).take (min (a + 1) W.length) = W.take (a + 1) ∧
      (a + 1 < W.length → W.drop (a + 1) <+: xs) := by
  by_cases hk : a < W.length
  · have hp := hrest hk
    rw [List.drop_eq_getElem_cons hk, List.cons_prefix_cons] at hp
    obtain ⟨hx, hxs⟩ := hp
    refine ⟨?_, fun _ => hxs⟩
    rw [Nat.min_eq_left (by omega : a + 1 ≤ W.length)]
    rw [Nat.min_eq_left hk.le] at htake
    rw [List.take_add_one, List.take_add_one, List.getElem?_set_self hal, List.take_set,
      List.set_eq_of_length_le (by simp), htake, List.getElem?_eq_getElem hk, hx]
  · rw [not_lt] at hk
    refine ⟨?_, fun h => absurd h (by omega)⟩
    rw [Nat.min_eq_right (by omega : W.length ≤ a + 1)]
    rw [Nat.min_eq_right hk, List.take_of_length_le hk] at htake
    rw [List.take_set, List.set_eq_of_length_le (by simp; omega), htake,
      List.take_of_length_le (by omega)]

omit [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- With nothing left to absorb, the whole target word has been absorbed. -/
private theorem Pre.ready {W : List U} {sp : CanonicalDuplexSponge U} (hpre : Pre W sp []) :
    sp.state.toList.take W.length = W := by
  obtain ⟨-, htake, hrest⟩ := hpre
  have hk : W.length ≤ sp.absorbPos.val := by
    by_contra hlt
    have hp := hrest (by omega)
    have hnil : W.drop sp.absorbPos.val = [] := List.prefix_nil.mp hp
    have := List.length_drop (l := W) (i := sp.absorbPos.val)
    rw [hnil] at this
    simp only [List.length_nil] at this
    omega
  rw [Nat.min_eq_right hk, List.take_of_length_le hk] at htake
  exact htake

omit [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- Once the whole target word is absorbed, any pending input is admissible. -/
private theorem Pre.of_nil {W : List U} {sp : CanonicalDuplexSponge U} (hpre : Pre W sp [])
    (l : List U) : Pre W sp l := by
  refine ⟨hpre.1, hpre.2.1, fun hlt => ?_⟩
  have hp := hpre.2.2 hlt
  rw [List.prefix_nil.mp hp]
  exact List.nil_prefix

variable (auxImpl : QueryImpl aux (StateT σ ProbComp))
  (h1 : CapacityMonitor.History (CanonicalSpongeState U)) (W : List U)

omit [SpongeUnit U] in
/-- One monitored call from a ready input either raises the flag or establishes the
post-warmup invariant at its answer. -/
private theorem step_invariant (hProg : h1.programmed = [])
    (hfresh : ∀ e ∈ h1.original, e.1.toList.take W.length ≠ W)
    (kind : CapacityMonitor.Kind) (x : CanonicalSpongeState U) (s : σ)
    (h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool)
    (hready : f = true ∨ (h = h1 ∧ x.toList.take W.length = W) ∨
      HonestFreshness.Invariant h capacity x)
    {z : CanonicalSpongeState U × σ × CapacityMonitor.History (CanonicalSpongeState U) × Bool}
    (hz : z ∈ support ((forwardMonitor auxImpl kind x).run (s, h, f))) :
    z.2.2.2 = true ∨ HonestFreshness.Invariant z.2.2.1 capacity z.1 := by
  obtain ⟨w, hw, hz1, hz2, hflag⟩ := forwardMonitor_mem_support auxImpl kind x s h f hz
  cases hzf : z.2.2.2
  · right
    obtain ⟨hf, hNoHit⟩ := hflag hzf
    rw [hz1, hz2]
    rcases hready with hf' | ⟨rfl, hx⟩ | hinv
    · rw [hf] at hf'
      exact absurd hf' Bool.false_ne_true
    · have hSource : ∀ e ∈ h.original, x ≠ e.1 := by
        intro e he heq
        exact hfresh e he (heq ▸ hx)
      cases kind with
      | normal =>
          simp only [CapacityMonitor.step, support_map, Set.mem_image] at hw
          obtain ⟨p, _, rfl⟩ := hw
          exact HonestFreshness.firstNormal hProg
            (by intro he; exact hSource (x, p.1 x) he rfl) _ hNoHit
      | program =>
          simp only [CapacityMonitor.step, support_map, Set.mem_image] at hw
          obtain ⟨y, _, rfl⟩ := hw
          exact HonestFreshness.firstProgram hProg hSource hNoHit
    · exact hinv.of_step kind hw hNoHit
  · exact Or.inl rfl

/-- Monitored normal absorption preserves the traversal invariant. -/
private theorem absorb_invariant (hProg : h1.programmed = [])
    (hfresh : ∀ e ∈ h1.original, e.1.toList.take W.length ≠ W)
    (hW : W.length ≤ SpongeSize.R U) :
    ∀ (l : List U) (sp : CanonicalDuplexSponge U) (s : σ)
      (h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool),
      Inv h1 W h f sp l →
      ∀ z ∈ support ((simulateQ (forwardMonitor auxImpl .normal) (sp.absorb l)).run (s, h, f)),
        Inv h1 W z.2.2.1 z.2.2.2 z.1 []
  | [], sp, s, h, f, hinv, z, hz => by
      simp only [DuplexSponge.absorb, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact hinv
  | x :: xs, sp, s, h, f, hinv, z, hz => by
      simp only [DuplexSponge.absorb] at hz
      split_ifs at hz with hR
      · have ha : sp.absorbPos.val = SpongeSize.R U := by
          rw [hR]
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz
        replace hw : w ∈ support ((forwardMonitor auxImpl .normal sp.state).run (s, h, f)) := by
          simpa using hw
        have hready : f = true ∨ (h = h1 ∧ sp.state.toList.take W.length = W) ∨
            HonestFreshness.Invariant h capacity sp.state := by
          rcases hinv with hf | ⟨rfl, hpre⟩ | hinv
          · exact Or.inl hf
          · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
            have htake := hpre.2.1
            rw [ha, Nat.min_eq_right hW, List.take_of_length_le hW] at htake
            exact htake
          · exact Or.inr (Or.inr hinv)
        have hstep := step_invariant auxImpl h1 W hProg hfresh .normal sp.state s h f hready hw
        refine absorb_invariant hProg hfresh hW xs _ w.2.1 w.2.2.1 w.2.2.2 ?_ z hz
        rcases hstep with hf | hinv'
        · exact Or.inl hf
        · exact Or.inr (Or.inr
            (hinv'.of_capacity_eq (capacity_set _ _ _ (by simp) (SpongeSize.R_pos U))))
      · have ha : sp.absorbPos.val < SpongeSize.R U := by
          have := sp.absorbPos.isLt
          omega
        refine absorb_invariant hProg hfresh hW xs _ s h f ?_ z hz
        rcases hinv with hf | ⟨rfl, hpre⟩ | hinv
        · exact Or.inl hf
        · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
          have hval : (sp.absorbPos + 1).val = sp.absorbPos.val + 1 :=
            Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simpa using ha)
          have hw := prefix_write sp.state.toList W sp.absorbPos.val x xs
            (by simp) hpre.2.1 hpre.2.2
          rw [hval]
          refine ⟨?_, hw.2⟩
          convert hw.1 using 3
          rfl
        · exact Or.inr (Or.inr
            (hinv.of_capacity_eq
              (capacity_set _ _ _ (lt_of_lt_of_le ha (SpongeSize.R_le_N U)) ha)))

/-- Monitored programmed squeezing preserves the traversal invariant once the target word has
been absorbed. -/
private theorem squeeze_invariant (hProg : h1.programmed = [])
    (hfresh : ∀ e ∈ h1.original, e.1.toList.take W.length ≠ W) :
    ∀ (len : Nat) (sp : CanonicalDuplexSponge U) (s : σ)
      (h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool),
      Inv h1 W h f sp [] →
      ∀ z ∈ support ((simulateQ (forwardMonitor auxImpl .program) (sp.squeeze len)).run
        (s, h, f)), Inv h1 W z.2.2.1 z.2.2.2 z.1.2 []
  | 0, sp, s, h, f, hinv, z, hz => by
      simp only [DuplexSponge.squeeze, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact hinv
  | n + 1, sp, s, h, f, hinv, z, hz => by
      simp only [DuplexSponge.squeeze] at hz
      split_ifs at hz with hS
      · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
          StateT.run_pure, support_pure, Set.mem_singleton_iff, exists_eq_left] at hz
        obtain ⟨w, hw, v, hv, rfl⟩ := hz
        replace hw : w ∈ support ((forwardMonitor auxImpl .program sp.state).run (s, h, f)) := by
          simpa using hw
        have hready : f = true ∨ (h = h1 ∧ sp.state.toList.take W.length = W) ∨
            HonestFreshness.Invariant h capacity sp.state := by
          rcases hinv with hf | ⟨rfl, hpre⟩ | hinv
          · exact Or.inl hf
          · exact Or.inr (Or.inl ⟨rfl, hpre.ready⟩)
          · exact Or.inr (Or.inr hinv)
        have hstep := step_invariant auxImpl h1 W hProg hfresh .program sp.state s h f hready hw
        refine squeeze_invariant hProg hfresh n _ w.2.1 w.2.2.1 w.2.2.2 ?_ v hv
        rcases hstep with hf | hinv'
        · exact Or.inl hf
        · exact Or.inr (Or.inr hinv')
      · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
          StateT.run_pure, support_pure, Set.mem_singleton_iff, exists_eq_left] at hz
        obtain ⟨v, hv, rfl⟩ := hz
        refine squeeze_invariant hProg hfresh n _ s h f ?_ v hv
        rcases hinv with hf | ⟨rfl, hpre⟩ | hinv
        · exact Or.inl hf
        · exact absurd (by rw [hpre.1]; simp) hS
        · exact Or.inr (Or.inr hinv)

end Monitor

section Tagged

variable [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] {ι StmtIn σ : Type} {ambient : OracleSpec ι}

/-- The forward permutation slot of the public oracle. -/
def IsForward : (TaggedProver.Full ambient StmtIn U).Domain → Prop
  | .inr (.inr (.inr (.inl _))) => True
  | _ => False

omit [SpongeUnit U] [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- Lifted source prover steps use only private coins and ambient calls. -/
theorem allQueries_liftAmbient {α : Type} (p : OracleComp (unifSpec + ambient) α) :
    AllQueriesSatisfy (liftAmbient (StmtIn := StmtIn) (U := U) p)
      (fun t => ¬ IsForward (ambient := ambient) t) := by
  refine (allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial) p).simulateQ ?_
  intro t _
  rcases t with q | q <;> simp [IsForward]

omit [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- Starting the sponge only reads the statement hash. -/
theorem allQueries_start (stmt : StmtIn) :
    AllQueriesSatisfy
      (liftM (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
        OracleComp (TaggedProver.Full ambient StmtIn U) _)
      (fun t => ¬ IsForward (ambient := ambient) t) := by
  simp only [DuplexSponge.start, liftM_bind, liftM_pure]
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  change AllQueriesSatisfy (liftM (OracleSpec.query
    (spec := TaggedProver.Full ambient StmtIn U) (.inr (.inr (.inl stmt))))) _
  simp [IsForward]

omit [SpongeUnit U] [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- Routing a computation without forward calls produces only auxiliary honest-spec calls. -/
theorem allQueries_route_left {α : Type}
    {X : OracleComp (TaggedProver.Full ambient StmtIn U) α}
    (hX : AllQueriesSatisfy X (fun t => ¬ IsForward (ambient := ambient) t)) :
    AllQueriesSatisfy (simulateQ TaggedProver.route X) (fun t => t.isLeft = true) := by
  refine hX.simulateQ ?_
  intro t ht
  rcases t with q | q | q | q | q <;> simp_all [IsForward, TaggedProver.route]

variable (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))

omit [SpongeUnit U] in
/-- Auxiliary-only computations leave the monitor's history and flag unchanged. -/
theorem monitor_left_run {α : Type}
    {X : OracleComp (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
      (CanonicalSpongeState U)) α}
    (hX : AllQueriesSatisfy X (fun t => t.isLeft = true)) (s : σ)
    (h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool)
    {z : α × σ × CapacityMonitor.History (CanonicalSpongeState U) × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity) X).run
      (s, h, f))) : z.2.2 = (h, f) := by
  refine hX.holds_of_mem_support_run_simulateQ (fun st => st.2 = (h, f)) ?_ rfl hz
  intro t ht st hst w hw
  rcases t with a | a
  · obtain ⟨s', h', f'⟩ := st
    simp only at hst
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
    simp only [CapacityMonitor.monitor, StateT.run_mk, support_map, Set.mem_image] at hw
    obtain ⟨v, _, rfl⟩ := hw
    rfl
  · simp at ht

omit [SpongeUnit U] in
/-- Monitored normal routing of a forward computation is the normal forward monitor. -/
theorem monitor_route_forward {α : Type}
    (P : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.route
        (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) P)) =
      simulateQ (forwardMonitor auxImpl .normal) P := by
  unfold liftForwardPermutation
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl) P]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro x
  simp [TaggedProver.route, forwardMonitor]

omit [SpongeUnit U] in
/-- Monitored programming routing of a forward computation is the programming monitor. -/
theorem monitor_routeProgram_forward {α : Type}
    (P : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.routeProgram
        (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) P)) =
      simulateQ (forwardMonitor auxImpl .program) P := by
  unfold liftForwardPermutation
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl) P]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro x
  simp [TaggedProver.routeProgram, forwardMonitor]

/-- The traversal invariant after the sponge has been discarded. -/
def Final (h1 h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool) : Prop :=
  f = true ∨ h = h1 ∨ ∃ current, HonestFreshness.Invariant h capacity current

omit [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- The traversal invariant survives discarding the sponge. -/
theorem Inv.final {h1 h : CapacityMonitor.History (CanonicalSpongeState U)} {W : List U}
    {f : Bool} {sp : CanonicalDuplexSponge U} {l : List U} (hinv : Inv h1 W h f sp l) :
    Final h1 h f := by
  rcases hinv with hf | ⟨rfl, -⟩ | hinv
  · exact Or.inl hf
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, hinv⟩)

omit [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- An invariant with nothing pending holds for every pending input. -/
private theorem Inv.of_nil {h1 h : CapacityMonitor.History (CanonicalSpongeState U)} {W : List U}
    {f : Bool} {sp : CanonicalDuplexSponge U} (hinv : Inv h1 W h f sp []) (l : List U) :
    Inv h1 W h f sp l := by
  rcases hinv with hf | ⟨rfl, hpre⟩ | hinv
  · exact Or.inl hf
  · exact Or.inr (Or.inl ⟨rfl, hpre.of_nil l⟩)
  · exact Or.inr (Or.inr hinv)

omit [SpongeUnit U] [SpongeSize U] [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)] in
/-- A stateful run of a pure computation returns its value and the initial state. -/
theorem eq_of_mem_support_pure_run {spec : OracleSpec ι} {S α : Type}
    (impl : QueryImpl spec (StateT S ProbComp)) (a : α) (st : S) {z : α × S}
    (hz : z ∈ support ((simulateQ impl (pure a : OracleComp spec α)).run st)) : z = (a, st) := by
  simpa using hz

variable (h1 : CapacityMonitor.History (CanonicalSpongeState U)) (W : List U)

open Interaction in
/-- The monitored tagged prover keeps the traversal invariant to its end. -/
private theorem tagged_invariant (hProg : h1.programmed = [])
    (hfresh : ∀ e ∈ h1.original, e.1.toList.take W.length ≠ W)
    (hW : W.length ≤ SpongeSize.R U) (schedule : StaticProtocol) :
    ∀ (codec : Codec schedule.toProtocol U)
      {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
      (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
      (sp : CanonicalDuplexSponge U) (s : σ)
      (h : CapacityMonitor.History (CanonicalSpongeState U)) (f : Bool),
      Inv h1 W h f sp [] →
      ∀ z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
        (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) schedule codec prover
          sp)).run (s, h, f)), Final h1 z.2.2.1 z.2.2.2 := by
  induction schedule with
  | done =>
      intro codec ProverOut prover sp s h f hinv z hz
      rw [TaggedProver.runProverSpongeTagged] at hz
      obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
      exact hinv.final
  | message X tail ih =>
      intro codec ProverOut prover sp s h f hinv z hz
      simp only [TaggedProver.runProverSpongeTagged, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      have hw2 := monitor_left_run auxImpl
        (allQueries_route_left (allQueries_liftAmbient _)) s h f hw
      obtain ⟨⟨message, nextProver⟩, s', h', f'⟩ := w
      obtain ⟨rfl, rfl⟩ : h = h' ∧ f = f' := by simpa [eq_comm] using hw2
      split_ifs at hz with hc
      · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨v, hv, hz⟩ := hz
        rw [monitor_route_forward] at hv
        have hv' := absorb_invariant auxImpl h1 W hProg hfresh hW _ sp s' h f
          (Inv.of_nil hinv _) v hv
        obtain ⟨u, hu, hz⟩ := hz
        have hfin := ih _ _ _ _ _ _ hv' u hu
        obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
        exact hfin
      · simp only [simulateQ_bind, StateT.run_bind, LawfulMonad.pure_bind,
          mem_support_bind_iff] at hz
        obtain ⟨u, hu, hz⟩ := hz
        have hfin := ih _ _ _ _ _ _ hinv u hu
        obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
        exact hfin
  | challenge C tail ih =>
      intro codec ProverOut prover sp s h f hinv z hz
      rw [TaggedProver.runProverSpongeTagged] at hz
      split at hz
      · obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
        exact hinv.final
      · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz
        have hw2 := monitor_left_run auxImpl
          (allQueries_route_left (allQueries_liftAmbient _)) s h f hw
        obtain ⟨continuations, s', h', f'⟩ := w
        obtain ⟨rfl, rfl⟩ : h = h' ∧ f = f' := by simpa [eq_comm] using hw2
        obtain ⟨v, hv, hz⟩ := hz
        rw [monitor_routeProgram_forward] at hv
        have hv' := squeeze_invariant auxImpl h1 W hProg hfresh _ sp s' h f hinv v hv
        obtain ⟨⟨encoded, next⟩, s'', h'', f''⟩ := v
        obtain ⟨u, hu, hz⟩ := hz
        have hfin := ih _ _ _ _ _ _ hv' u hu
        obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
        exact hfin

/-- A monitored sponge start has its cursors at their initial positions. -/
theorem start_cursors (stmt : StmtIn)
    (st : σ × CapacityMonitor.History (CanonicalSpongeState U) × Bool)
    {z : CanonicalDuplexSponge U × σ × CapacityMonitor.History (CanonicalSpongeState U) × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.route
        (liftM (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run st)) :
    z.1.absorbPos = 0 ∧ z.1.squeezePos = Fin.last (SpongeSize.R U) := by
  simp only [DuplexSponge.start, HasQuery.instOfMonadLift_query, bind_pure_comp, liftM_map,
    simulateQ_map, StateT.run_map, MonadAttach.support_map, Set.mem_image,
    MonadAttach.mem_support, Prod.exists, Bool.exists_bool] at hz
  obtain ⟨_, _, _, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hz <;> exact ⟨rfl, rfl⟩

open Interaction in
/-- The tagged honest prover from its start, after a chooser history without programmed edges:
the flag is raised, the first salt block repeats a chooser input, or the traversal invariant
holds at the end. -/
theorem fromStart_final {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) (s : σ)
    (hProg : h1.programmed = [])
    {z : Proof U δ schedule.toProtocol × σ × CapacityMonitor.History (CanonicalSpongeState U) ×
      Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverFromStartTagged schedule codec sampleSalt stmt
        prover)).run (s, h1, false))) :
    (∃ e ∈ h1.original, e.1.toList.take (min δ (SpongeSize.R U)) =
      z.1.1.toList.take (min δ (SpongeSize.R U))) ∨ Final h1 z.2.2.1 z.2.2.2 := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hz⟩ := hz
  have ha2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_start stmt)) s h1 false ha
  obtain ⟨sp0, s0, h0, f0⟩ := a
  have hcur := start_cursors auxImpl stmt _ ha
  dsimp only at hcur
  obtain ⟨rfl, rfl⟩ : h1 = h0 ∧ false = f0 := by simpa [eq_comm] using ha2
  have hb2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _)) s0 h1
    false hb
  obtain ⟨salt, s1, h2, f2⟩ := b
  obtain ⟨rfl, rfl⟩ : h1 = h2 ∧ false = f2 := by simpa [eq_comm] using hb2
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
  by_cases hsalt : ∃ e ∈ h1.original, e.1.toList.take (min δ (SpongeSize.R U)) =
      salt.toList.take (min δ (SpongeSize.R U))
  · exact Or.inl hsalt
  refine Or.inr ?_
  let W := salt.toList.take (min δ (SpongeSize.R U))
  have hlen : W.length = min δ (SpongeSize.R U) := by
    simp only [W, List.length_take, Vector.length_toList]
    omega
  have hfresh : ∀ e ∈ h1.original, e.1.toList.take W.length ≠ W := by
    intro e he heq
    refine hsalt ⟨e, he, ?_⟩
    rw [hlen] at heq
    exact heq
  have hW : W.length ≤ SpongeSize.R U := by
    rw [hlen]
    exact Nat.min_le_right _ _
  have hinit : Inv h1 W h1 false sp0 salt.toList := by
    refine Or.inr (Or.inl ⟨rfl, hcur.2, ?_, fun _ => ?_⟩)
    · rw [hcur.1]
      simp
    · rw [hcur.1, Fin.val_zero, List.drop_zero]
      exact List.take_prefix _ _
  rw [monitor_route_forward] at hc
  have hc' := absorb_invariant auxImpl h1 W hProg hfresh hW _ sp0 s1 h1 false hinit c hc
  exact tagged_invariant auxImpl h1 W hProg hfresh hW schedule codec prover _ _ _ _ hc' d hd

end Tagged

end Interactive.DuplexSponge.HonestTraversal

/-! ## Continuation from a fresh state -/

namespace Interactive.DuplexSponge.HonestTraversal

open OracleSpec OracleComp PermutationConditioning Interaction PFunctor FreeM

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {aux : OracleSpec ι} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- A comparison history for reusing the generic continuation lemmas after ordinary freshness
is established. The live monitor continues to use its actual history. -/
def emptyHistory (S : Type) : CapacityMonitor.History S :=
  ⟨[], ⟨⟨Equiv.refl S, by simp⟩⟩, []⟩

omit [DecidableEq U] [Fintype (CanonicalSpongeState U)]
    [SampleableType (CanonicalSpongeState U)] in
/-- Once the flag is raised or the input invariant holds, no first-block condition is needed. -/
private theorem ready_to_continue {h : History} {f : Bool} {sp : CanonicalDuplexSponge U}
    (hready : f = true ∨ HonestFreshness.Invariant h capacity sp.state) :
    Inv (emptyHistory State) [] h f sp [] := by
  rcases hready with hf | hinv
  · exact Or.inl hf
  · exact Or.inr (Or.inr hinv)

/-- A supported squeeze continues the native traversal once its input is fresh or the
capacity monitor has raised the flag. -/
theorem squeeze_from_ready
    (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (len : Nat) (sp : CanonicalDuplexSponge U) (s : σ) (h : History) (f : Bool)
    (hready : f = true ∨ HonestFreshness.Invariant h capacity sp.state)
    {z : (Vector U len × CanonicalDuplexSponge U) × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .program) (sp.squeeze len)).run
      (s, h, f))) :
    Inv (emptyHistory State) [] z.2.2.1 z.2.2.2 z.1.2 [] :=
  squeeze_invariant auxImpl (emptyHistory State) [] rfl (by simp [emptyHistory])
    len sp s h f (ready_to_continue hready) z hz

/-- Finish a tagged prover after the first fresh call using the unchanged native traversal. -/
theorem tagged_from_ready
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (schedule : StaticProtocol) (codec : Codec schedule.toProtocol U)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
    (sp : CanonicalDuplexSponge U) (s : σ) (h : History) (f : Bool)
    (hinv : Inv (emptyHistory State) [] h f sp [])
    {z : Path schedule.toProtocol × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
        (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) schedule codec prover sp)).run
          (s, h, f))) :
    Final (emptyHistory State) z.2.2.1 z.2.2.2 :=
  tagged_invariant auxImpl (emptyHistory State) [] rfl (by simp [emptyHistory]) (by simp)
    schedule codec prover sp s h f hinv z hz

end Interactive.DuplexSponge.HonestTraversal
