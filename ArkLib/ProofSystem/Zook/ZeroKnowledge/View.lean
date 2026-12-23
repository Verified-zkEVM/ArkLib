/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! # ZOOK: honest-verifier zero knowledge for oracle reductions

Section 4 of [CFW26]: the extended view of an honest execution (Definition 4.1), uniform-query
distinguishers and simulators (Definitions 4.9 and 4.10), and the composition theorem
(Theorem 4.7).

An `Execution` is the honest run of an oracle reduction as a probabilistic computation. It returns
what the verifier sees, the verifier's queries to the input oracle, the output statement and
witness, and the data `under` from which each symbol of the output oracle is computed. A query to
the output oracle at `q` reads `under q`, so the extended view records `under` at the queried
positions. An `Execution` is written down for each reduction: it is not derived from the `Choreo`
script of the reduction.

In a composition, the queries of the second verifier to the intermediate oracle are part of the
view (`CompView`), with the data under them. When the intermediate oracle is computed from the
input oracle, [CFW26] counts these queries among the queries to the input oracle, which a
simulator must answer from that oracle (Definition 4.3). `simView` asks this only of the
verifier's own queries to the input oracle. The simulator of the sumcheck does forward the induced
queries to the input oracle, and the distance between the views covers them.

The number of queries of a distinguisher or a simulator is fixed, where [CFW26] allows any number
up to a bound.

## Correspondence with [CFW26]

* `UniformQuery`: Definitions 4.9 and 4.10.
* `ExtView`, `extView`: Definition 4.1.
* `simView`: the condition of Definition 4.3 on the queries in the output of the simulator.
* `HVZKOn`: Definition 4.3.
* `Execution.comp`: Construction 4.8.
* `UniformQuery.comp`, `HVZKOn.comp`: Theorem 4.7.
* `freshInput`: Definition 4.2.
* `Execution.fresh`: Definition 4.5.
* `Execution.comp_fresh`, `HVZKOn.comp_fresh`: Theorem 4.7.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp

/-- The result of an honest execution: the verifier's `view` (its randomness, the messages, and
the answers to its queries to the proof oracles), its `queries` to the input oracle, the output
statement `stmt`, the prover's output witness `wit`, and the data `under` that determines the
output oracle. -/
structure Outcome (V ι : Type) (b : ℕ) (X' W' ι' U : Type) where
  /-- What the verifier sees, except for its queries to the input oracle. -/
  view : V
  /-- The verifier's queries to the input oracle. -/
  queries : Fin b → ι
  /-- The output statement. -/
  stmt : X'
  /-- The prover's output witness. -/
  wit : W'
  /-- The data read by a query to the output oracle. -/
  under : ι' → U

/-- The honest execution of an oracle reduction with statement `X`, input oracle `ι → A` and
witness `W`. The output oracle is `fun q ↦ ans stmt (under q)`. -/
structure Execution (X ι A W V : Type) (b : ℕ) (X' W' ι' U A' : Type) where
  /-- The honest run on a statement, an input oracle and a witness. -/
  run : X → (ι → A) → W → ProbComp (Outcome V ι b X' W' ι' U)
  /-- The symbol of the output oracle computed from the data under it. -/
  ans : X' → U → A'

/-- An algorithm that computes a state from a statement, makes `n` uniform queries to an oracle
`ι → A`, and computes its output from the state, the queries and the answers. It is a uniform-query
distinguisher or the two algorithms of a uniform-query simulator. -/
structure UniformQuery (X ι A : Type) (n : ℕ) (S O : Type) where
  /-- The first algorithm: compute a state from the statement. -/
  init : X → ProbComp S
  /-- The second algorithm: compute the output from the state, the queries and the answers. -/
  decide : S → (Fin n → ι) → (Fin n → A) → ProbComp O

/-- An extended view: the verifier's view, its queries to the input oracle with their answers, the
queries of the distinguisher with the data under them, and the output of the distinguisher. -/
abbrev ExtView (V ι A : Type) (b : ℕ) (ι' U : Type) (t : ℕ) (O : Type) : Type :=
  V × ((Fin b → ι) × (Fin b → A)) × ((Fin t → ι') × (Fin t → U)) × O

variable {X ι A W V : Type} {b : ℕ} {X' W' ι' U A' : Type} {t : ℕ} {S O T : Type}

namespace Execution

/-- The `D`-extended view of an honest execution. -/
def extView [SampleableType ι']
    (E : Execution X ι A W V b X' W' ι' U A') (D : UniformQuery X' ι' A' t S O)
    (x : X) (y : ι → A) (w : W) : ProbComp (ExtView V ι A b ι' U t O) := do
  let e ← E.run x y w
  let s ← D.init e.stmt
  let Q ← $ᵗ (Fin t → ι')
  let o ← D.decide s Q fun i ↦ E.ans e.stmt (e.under (Q i))
  pure (e.view, (e.queries, fun i ↦ y (e.queries i)), (Q, fun i ↦ e.under (Q i)), o)

end Execution

namespace UniformQuery

/-- The output of a uniform-query simulator with oracle access to `y`. It makes `n` uniform queries.
The queries of the verifier to the input oracle are the simulator's queries at the positions `sel`,
so they are queries of the simulator with their answers, as honest-verifier zero knowledge requires.
A simulator may make more queries than the verifier: a query of the distinguisher to an output
oracle that is computed from the input oracle is a query to the input oracle. -/
def simView [SampleableType ι] {n : ℕ}
    (Sim : UniformQuery X ι A n T (V × ((Fin t → ι') × (Fin t → U)) × O))
    (sel : Fin b → Fin n) (x : X) (y : ι → A) : ProbComp (ExtView V ι A b ι' U t O) := do
  let s ← Sim.init x
  let Q ← $ᵗ (Fin n → ι)
  let r ← Sim.decide s Q fun i ↦ y (Q i)
  pure (r.1, (fun i ↦ Q (sel i), fun i ↦ y (Q (sel i))), r.2)

end UniformQuery

/-- Honest-verifier zero knowledge for one distinguisher, one statement and one distribution of
inputs: the extended view and the simulated view are at distance at most `ζ` when the oracle and the
witness are drawn from `inp`. A fixed input is `inp = pure _`, and a fresh input draws the
randomness of the witness uniformly. -/
def HVZKOn [SampleableType ι] [SampleableType ι'] {n : ℕ}
    (E : Execution X ι A W V b X' W' ι' U A') (D : UniformQuery X' ι' A' t S O)
    (Sim : UniformQuery X ι A n T (V × ((Fin t → ι') × (Fin t → U)) × O))
    (sel : Fin b → Fin n) (x : X) (inp : ProbComp ((ι → A) × W)) (ζ : ℝ) : Prop :=
  discreteTVDist (inp >>= fun yw ↦ E.extView D x yw.1 yw.2)
    (inp >>= fun yw ↦ Sim.simView (V := V) sel x yw.1) ≤ ζ

/-- A reduction run on a witness that is computed from another witness. -/
def Execution.comapWit {W₀ : Type} (E : Execution X ι A W V b X' W' ι' U A') (g : W₀ → W) :
    Execution X ι A W₀ V b X' W' ι' U A' where
  run x y w := E.run x y (g w)
  ans := E.ans

/-- Honest-verifier zero knowledge on every input that a distribution can produce gives
honest-verifier zero knowledge on the distribution. -/
theorem HVZKOn.of_forall [SampleableType ι] [SampleableType ι'] {n : ℕ}
    {E : Execution X ι A W V b X' W' ι' U A'} {D : UniformQuery X' ι' A' t S O}
    {Sim : UniformQuery X ι A n T (V × ((Fin t → ι') × (Fin t → U)) × O)}
    {sel : Fin b → Fin n} {x : X} {inp : ProbComp ((ι → A) × W)} {ζ : ℝ}
    (h : ∀ yw ∈ support inp, HVZKOn E D Sim sel x (pure yw) ζ) :
    HVZKOn E D Sim sel x inp ζ := by
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun yw h_yw ↦ ?_
  simpa only [HVZKOn, pure_bind] using h yw h_yw

section Composition

variable {X₂ W₂ ι₂ U₁ A₂ V₁ V₂ X₃ W₃ ι₃ U₂ A₃ T₁ T₂ : Type} {b₁ b₂ n₁ n₂ : ℕ}

/-- The verifier's view of a composition: the view of the first reduction, the queries of the
second verifier to its input oracle with the data under them, and the view of the second
reduction. -/
abbrev CompView (V₁ ι₂ U₁ V₂ : Type) (b₂ : ℕ) : Type :=
  V₁ × ((Fin b₂ → ι₂) × (Fin b₂ → U₁)) × V₂

/-- The composition of two reductions. -/
def Execution.comp
    (E₁ : Execution X ι A W V₁ b₁ X₂ W₂ ι₂ U₁ A₂)
    (E₂ : Execution X₂ ι₂ A₂ W₂ V₂ b₂ X₃ W₃ ι₃ U₂ A₃) :
    Execution X ι A W (CompView V₁ ι₂ U₁ V₂ b₂) b₁ X₃ W₃ ι₃ U₂ A₃ where
  run x y w := do
    let e₁ ← E₁.run x y w
    let e₂ ← E₂.run e₁.stmt (fun q ↦ E₁.ans e₁.stmt (e₁.under q)) e₁.wit
    pure ⟨(e₁.view, (e₂.queries, fun i ↦ e₁.under (e₂.queries i)), e₂.view),
      e₁.queries, e₂.stmt, e₂.wit, e₂.under⟩
  ans := E₂.ans

/-- The simulator of a composition: the simulator of the first reduction for the distinguisher that
runs the simulator of the second. -/
def UniformQuery.comp
    (Sim₁ : UniformQuery X ι A n₁ T₁
      (V₁ × ((Fin n₂ → ι₂) × (Fin n₂ → U₁)) × (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O)))
    (sel₂ : Fin b₂ → Fin n₂) :
    UniformQuery X ι A n₁ T₁
      (CompView V₁ ι₂ U₁ V₂ b₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O) where
  init := Sim₁.init
  decide s Q a := (fun r ↦ ((r.1, (fun i ↦ r.2.1.1 (sel₂ i), fun i ↦ r.2.1.2 (sel₂ i)),
    r.2.2.1), r.2.2.2)) <$> Sim₁.decide s Q a

/-- The map from an extended view of the first reduction, for the distinguisher that runs the
second simulator, to an extended view of the composition. -/
def assocView (sel₂ : Fin b₂ → Fin n₂)
    (v : ExtView V₁ ι A b₁ ι₂ U₁ n₂ (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O)) :
    ExtView (CompView V₁ ι₂ U₁ V₂ b₂) ι A b₁ ι₃ U₂ t O :=
  ((v.1, (fun i ↦ v.2.2.1.1 (sel₂ i), fun i ↦ v.2.2.1.2 (sel₂ i)), v.2.2.2.1), v.2.1,
    v.2.2.2.2)

variable [SampleableType ι] [SampleableType ι₂] [SampleableType ι₃]

omit [SampleableType ι₂] [SampleableType ι₃] in
/-- The simulated view of a composition is the simulated view of the first reduction, read as a
view of the composition. -/
theorem UniformQuery.simView_comp
    (Sim₁ : UniformQuery X ι A n₁ T₁
      (V₁ × ((Fin n₂ → ι₂) × (Fin n₂ → U₁)) × (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O)))
    (sel₁ : Fin b₁ → Fin n₁) (sel₂ : Fin b₂ → Fin n₂) (x : X) (y : ι → A) :
    (Sim₁.comp sel₂).simView sel₁ x y = assocView sel₂ <$> Sim₁.simView sel₁ x y := by
  simp [UniformQuery.simView, UniformQuery.comp, assocView, map_bind]

omit [SampleableType ι] [SampleableType ι₂] in
/-- The extended view of a composition is the extended view of the second reduction, run on the
output of the first and combined with the view of the first. -/
theorem Execution.extView_comp
    (E₁ : Execution X ι A W V₁ b₁ X₂ W₂ ι₂ U₁ A₂)
    (E₂ : Execution X₂ ι₂ A₂ W₂ V₂ b₂ X₃ W₃ ι₃ U₂ A₃)
    (D : UniformQuery X₃ ι₃ A₃ t S O) (x : X) (y : ι → A) (w : W) :
    (E₁.comp E₂).extView D x y w = E₁.run x y w >>= fun e₁ ↦
      (fun v ↦ ((e₁.view, (v.2.1.1, fun i ↦ e₁.under (v.2.1.1 i)), v.1),
          (e₁.queries, fun i ↦ y (e₁.queries i)), v.2.2)) <$>
        E₂.extView D e₁.stmt (fun q ↦ E₁.ans e₁.stmt (e₁.under q)) e₁.wit := by
  simp [Execution.extView, Execution.comp, map_bind]

omit [SampleableType ι] [SampleableType ι₃] in
/-- The extended view of the first reduction, for the distinguisher that runs the second
simulator, is the simulated view of the second reduction combined with the view of the first. -/
theorem Execution.assocView_extView
    (E₁ : Execution X ι A W V₁ b₁ X₂ W₂ ι₂ U₁ A₂)
    (Sim₂ : UniformQuery X₂ ι₂ A₂ n₂ T₂ (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O))
    (sel₂ : Fin b₂ → Fin n₂) (x : X) (y : ι → A) (w : W) :
    assocView sel₂ <$> E₁.extView Sim₂ x y w = E₁.run x y w >>= fun e₁ ↦
      (fun v : ExtView V₂ ι₂ A₂ b₂ ι₃ U₂ t O ↦
          ((e₁.view, (v.2.1.1, fun i ↦ e₁.under (v.2.1.1 i)), v.1),
          (e₁.queries, fun i ↦ y (e₁.queries i)), v.2.2)) <$>
        Sim₂.simView sel₂ e₁.stmt (fun q ↦ E₁.ans e₁.stmt (e₁.under q)) := by
  simp [Execution.extView, UniformQuery.simView, assocView, map_bind]

/-- **Composition of honest-verifier zero knowledge**, when the second reduction is zero-knowledge
on every output of the first. -/
theorem HVZKOn.comp
    {E₁ : Execution X ι A W V₁ b₁ X₂ W₂ ι₂ U₁ A₂}
    {E₂ : Execution X₂ ι₂ A₂ W₂ V₂ b₂ X₃ W₃ ι₃ U₂ A₃}
    {D : UniformQuery X₃ ι₃ A₃ t S O}
    {Sim₂ : UniformQuery X₂ ι₂ A₂ n₂ T₂ (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O)}
    {Sim₁ : UniformQuery X ι A n₁ T₁
      (V₁ × ((Fin n₂ → ι₂) × (Fin n₂ → U₁)) × (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O))}
    {sel₁ : Fin b₁ → Fin n₁} {sel₂ : Fin b₂ → Fin n₂}
    {x : X} {inp : ProbComp ((ι → A) × W)} {ζ₁ ζ₂ : ℝ}
    (h₁ : HVZKOn E₁ Sim₂ Sim₁ sel₁ x inp ζ₁)
    (h₂ : ∀ yw ∈ support inp, ∀ e₁ ∈ support (E₁.run x yw.1 yw.2),
      HVZKOn E₂ D Sim₂ sel₂ e₁.stmt
        (pure (fun q ↦ E₁.ans e₁.stmt (e₁.under q), e₁.wit)) ζ₂) :
    HVZKOn (E₁.comp E₂) D (Sim₁.comp sel₂) sel₁ x inp (ζ₁ + ζ₂) := by
  unfold HVZKOn at h₁ h₂ ⊢
  refine (discreteTVDist.triangle _
    (inp >>= fun yw ↦ assocView sel₂ <$> E₁.extView Sim₂ x yw.1 yw.2) _).trans ?_
  refine (add_le_add ?_ ?_).trans (add_comm ζ₂ ζ₁).le
  · refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun yw hyw ↦ ?_
    rw [Execution.extView_comp, Execution.assocView_extView]
    refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun e₁ he₁ ↦ ?_
    refine (discreteTVDist.map_le _ _ _).trans ?_
    simpa using h₂ yw hyw e₁ he₁
  · have h : ∀ yw : (ι → A) × W, (Sim₁.comp sel₂).simView sel₁ x yw.1 =
        assocView sel₂ <$> Sim₁.simView sel₁ x yw.1 :=
      fun yw ↦ UniformQuery.simView_comp Sim₁ sel₁ sel₂ x yw.1
    have h' := (discreteTVDist.map_le (inp >>= fun yw ↦ E₁.extView Sim₂ x yw.1 yw.2)
      (inp >>= fun yw ↦ Sim₁.simView sel₁ x yw.1) (assocView sel₂)).trans h₁
    simpa only [map_bind, h] using h'

end Composition

section Fresh

variable {M' Rn : Type} [SampleableType Rn]

/-- A fresh input for an encoding `enc`: the oracle is the encoding of the message `m` under uniform
randomness. -/
def freshInput (enc : M' × Rn → ι → A) (m : M') : ProbComp ((ι → A) × (M' × Rn)) := do
  let r ← $ᵗ Rn
  pure (enc (m, r), (m, r))

/-- A reduction with fresh output. The output oracle is the proof string `enc (m, r)`. The
randomness `r` is uniform and independent of the verifier's view, of the output statement and of the
output message `m`, which `pre` computes. -/
def Execution.fresh
    (pre : X → (ι → A) → W → ProbComp (V × (Fin b → ι) × X' × M'))
    (enc : M' × Rn → ι' → A') : Execution X ι A W V b X' (M' × Rn) ι' A' A' where
  run x y w := do
    let a ← pre x y w
    let r ← $ᵗ Rn
    pure ⟨a.1, a.2.1, a.2.2.1, (a.2.2.2, r), enc (a.2.2.2, r)⟩
  ans _ u := u

end Fresh

section FreshComposition

variable {X₂ M₂ Rn ι₂ A₂ V₁ V₂ X₃ W₃ ι₃ U₂ A₃ T₁ T₂ : Type} {b₁ b₂ n₁ n₂ : ℕ}
  [SampleableType Rn]

/-- A composition whose second reduction has fresh output has fresh output. -/
theorem Execution.comp_fresh {W₂ U₁ M₃ : Type}
    (E₁ : Execution X ι A W V₁ b₁ X₂ W₂ ι₂ U₁ A₂)
    (pre : X₂ → (ι₂ → A₂) → W₂ → ProbComp (V₂ × (Fin b₂ → ι₂) × X₃ × M₃))
    (enc : M₃ × Rn → ι₃ → A₃) :
    E₁.comp (Execution.fresh pre enc) = Execution.fresh (fun x y w ↦ do
      let e₁ ← E₁.run x y w
      let a ← pre e₁.stmt (fun q ↦ E₁.ans e₁.stmt (e₁.under q)) e₁.wit
      pure ((e₁.view, (a.2.1, fun i ↦ e₁.under (a.2.1 i)), a.1), e₁.queries, a.2.2.1, a.2.2.2))
      enc := by
  simp [Execution.comp, Execution.fresh]

variable [SampleableType ι] [SampleableType ι₂] [SampleableType ι₃]

omit [SampleableType ι] [SampleableType ι₂] in
/-- The extended view of a composition whose first reduction has fresh output: the extended view
of the second reduction on a fresh input, combined with the view of the first. -/
theorem Execution.extView_fresh_comp
    (pre : X → (ι → A) → W → ProbComp (V₁ × (Fin b₁ → ι) × X₂ × M₂))
    (enc : M₂ × Rn → ι₂ → A₂)
    (E₂ : Execution X₂ ι₂ A₂ (M₂ × Rn) V₂ b₂ X₃ W₃ ι₃ U₂ A₃)
    (D : UniformQuery X₃ ι₃ A₃ t S O) (x : X) (y : ι → A) (w : W) :
    ((Execution.fresh pre enc).comp E₂).extView D x y w = pre x y w >>= fun a ↦
      (fun v ↦ ((a.1, v.2.1, v.1), (a.2.1, fun i ↦ y (a.2.1 i)), v.2.2)) <$>
        (freshInput enc a.2.2.2 >>= fun yw ↦ E₂.extView D a.2.2.1 yw.1 yw.2) := by
  simp [Execution.extView, Execution.comp, Execution.fresh, freshInput, map_bind]

omit [SampleableType ι] [SampleableType ι₃] in
/-- The extended view of a reduction with fresh output, for the distinguisher that runs the second
simulator: the simulated view of the second reduction on a fresh input, combined with the view of
the first. -/
theorem Execution.assocView_extView_fresh
    (pre : X → (ι → A) → W → ProbComp (V₁ × (Fin b₁ → ι) × X₂ × M₂))
    (enc : M₂ × Rn → ι₂ → A₂)
    (Sim₂ : UniformQuery X₂ ι₂ A₂ n₂ T₂ (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O))
    (sel₂ : Fin b₂ → Fin n₂) (x : X) (y : ι → A) (w : W) :
    assocView sel₂ <$> (Execution.fresh pre enc).extView Sim₂ x y w = pre x y w >>= fun a ↦
      (fun v : ExtView V₂ ι₂ A₂ b₂ ι₃ U₂ t O ↦
          ((a.1, v.2.1, v.1), (a.2.1, fun i ↦ y (a.2.1 i)), v.2.2)) <$>
        (freshInput enc a.2.2.2 >>= fun yw ↦ Sim₂.simView sel₂ a.2.2.1 yw.1) := by
  simp [Execution.extView, UniformQuery.simView, Execution.fresh, freshInput, assocView, map_bind]

/-- **Composition of honest-verifier zero knowledge on fresh inputs.** The first reduction has fresh
output, and the second is zero-knowledge on the fresh inputs that the first produces. -/
theorem HVZKOn.comp_fresh
    {pre : X → (ι → A) → W → ProbComp (V₁ × (Fin b₁ → ι) × X₂ × M₂)}
    {enc : M₂ × Rn → ι₂ → A₂}
    {E₂ : Execution X₂ ι₂ A₂ (M₂ × Rn) V₂ b₂ X₃ W₃ ι₃ U₂ A₃}
    {D : UniformQuery X₃ ι₃ A₃ t S O}
    {Sim₂ : UniformQuery X₂ ι₂ A₂ n₂ T₂ (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O)}
    {Sim₁ : UniformQuery X ι A n₁ T₁
      (V₁ × ((Fin n₂ → ι₂) × (Fin n₂ → A₂)) × (V₂ × ((Fin t → ι₃) × (Fin t → U₂)) × O))}
    {sel₁ : Fin b₁ → Fin n₁} {sel₂ : Fin b₂ → Fin n₂}
    {x : X} {inp : ProbComp ((ι → A) × W)} {ζ₁ ζ₂ : ℝ}
    (h₁ : HVZKOn (Execution.fresh pre enc) Sim₂ Sim₁ sel₁ x inp ζ₁)
    (h₂ : ∀ yw ∈ support inp, ∀ a ∈ support (pre x yw.1 yw.2),
      HVZKOn E₂ D Sim₂ sel₂ a.2.2.1 (freshInput enc a.2.2.2) ζ₂) :
    HVZKOn ((Execution.fresh pre enc).comp E₂) D (Sim₁.comp sel₂) sel₁ x inp (ζ₁ + ζ₂) := by
  unfold HVZKOn at h₁ h₂ ⊢
  refine (discreteTVDist.triangle _
    (inp >>= fun yw ↦
      assocView sel₂ <$> (Execution.fresh pre enc).extView Sim₂ x yw.1 yw.2) _).trans ?_
  refine (add_le_add ?_ ?_).trans (add_comm ζ₂ ζ₁).le
  · refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun yw hyw ↦ ?_
    rw [Execution.extView_fresh_comp, Execution.assocView_extView_fresh]
    refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun a ha ↦ ?_
    exact (discreteTVDist.map_le _ _ _).trans (h₂ yw hyw a ha)
  · have h : ∀ yw : (ι → A) × W, (Sim₁.comp sel₂).simView sel₁ x yw.1 =
        assocView sel₂ <$> Sim₁.simView sel₁ x yw.1 :=
      fun yw ↦ UniformQuery.simView_comp Sim₁ sel₁ sel₂ x yw.1
    have h' := (discreteTVDist.map_le
      (inp >>= fun yw ↦ (Execution.fresh pre enc).extView Sim₂ x yw.1 yw.2)
      (inp >>= fun yw ↦ Sim₁.simView sel₁ x yw.1) (assocView sel₂)).trans h₁
    simpa only [map_bind, h] using h'

end FreshComposition

end Zook


end Whir
