/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.View

/-! # ZOOK: zero knowledge of a chain of reductions

The composition argument of Theorem 10.2 of [CFW26], for any chain. Level `i` has statements
`X i`, messages `Msg i`, randomness `Rn i` and an encoding `enc i`. Stage `i` is a reduction with
fresh output from level `i` to level `i + 1`, and a last reduction with trivial output can be run
at any level.

`tailExecution n i` is `n` stages from level `i`, followed by the last reduction at level
`i + n`. If these stages and the last reduction are honest-verifier zero-knowledge on valid fresh
inputs, and each of the stages maps valid inputs to valid outputs, then so is the tail, with the
sum of the errors (`tailExecution_hvzk`). The proof is the induction of [CFW26] from the last
reduction backwards, by `HVZKOn.comp_fresh`.

## Correspondence with [CFW26]

* `tailExecution_hvzk`: the composition argument of Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp

section Chain

variable (X ι A Msg Rn Vs Vb : ℕ → Type) (bs bb q : ℕ → ℕ)

/-- The number of queries of the verifier of a tail to its input oracle. -/
def tailQueries : ℕ → ℕ → ℕ
  | 0, i => bb i
  | _ + 1, i => bs i

/-- The verifier's view of `n` stages from level `i` followed by the last reduction. -/
def TailView : ℕ → ℕ → Type
  | 0, i => Vb i
  | n + 1, i => CompView (Vs i) (ι (i + 1)) (A (i + 1)) (TailView n (i + 1))
      (tailQueries bs bb n (i + 1))

variable {X ι A Msg Rn Vs Vb bs bb}

/-- `n` stages from level `i`, followed by the last reduction at level `i + n`. -/
def tailExecution [∀ i, SampleableType (Rn i)]
    (enc : ∀ i, Msg i × Rn i → ι i → A i)
    (pre : ∀ i, X i → (ι i → A i) → Msg i × Rn i →
      ProbComp (Vs i × (Fin (bs i) → ι i) × X (i + 1) × Msg (i + 1)))
    (last : ∀ i, Execution (X i) (ι i) (A i) (Msg i × Rn i) (Vb i) (bb i)
      Unit Unit Unit Unit Unit) :
    (n i : ℕ) → Execution (X i) (ι i) (A i) (Msg i × Rn i) (TailView ι A Vs Vb bs bb n i)
      (tailQueries bs bb n i) Unit Unit Unit Unit Unit
  | 0, i => last i
  | n + 1, i => (Execution.fresh (pre i) (enc (i + 1))).comp (tailExecution enc pre last n (i + 1))

variable {td : ℕ} {O : Type} (Tb : ℕ → Type) (Ts : ℕ → Type → Type → Type)

variable (ι A Vs Vb bs bb O td) in
/-- The state of the simulator of a tail. -/
def TailState : ℕ → ℕ → Type
  | 0, i => Tb i
  | n + 1, i => Ts i (TailState n (i + 1))
      (TailView ι A Vs Vb bs bb n (i + 1) × ((Fin td → Unit) × (Fin td → Unit)) × O)

variable {Tb Ts} {q}

/-- The positions of the queries of the verifier of a tail among those of its simulator. -/
def tailSel (selS : ∀ i, Fin (bs i) → Fin (q i)) (selB : ∀ i, Fin (bb i) → Fin (q i)) :
    (n i : ℕ) → Fin (tailQueries bs bb n i) → Fin (q i)
  | 0, i => selB i
  | _ + 1, i => selS i

/-- The simulator of a tail: the simulator of the first stage, for the distinguisher that runs the
simulator of the rest. -/
def tailSimulator
    (simS : ∀ (i : ℕ) (S' O' : Type), UniformQuery (X (i + 1)) (ι (i + 1)) (A (i + 1)) (q (i + 1))
      S' O' → UniformQuery (X i) (ι i) (A i) (q i) (Ts i S' O')
        (Vs i × ((Fin (q (i + 1)) → ι (i + 1)) × (Fin (q (i + 1)) → A (i + 1))) × O'))
    (simB : ∀ i, UniformQuery (X i) (ι i) (A i) (q i) (Tb i)
      (Vb i × ((Fin td → Unit) × (Fin td → Unit)) × O))
    (selS : ∀ i, Fin (bs i) → Fin (q i)) (selB : ∀ i, Fin (bb i) → Fin (q i)) :
    (n i : ℕ) → UniformQuery (X i) (ι i) (A i) (q i) (TailState ι A Vs Vb bs bb td O Tb Ts n i)
      (TailView ι A Vs Vb bs bb n i × ((Fin td → Unit) × (Fin td → Unit)) × O)
  | 0, i => simB i
  | n + 1, i => (simS i _ _ (tailSimulator simS simB selS selB n (i + 1))).comp
      (tailSel selS selB n (i + 1))

/-- The error of the simulator of a tail: the sum of the errors of its stages and of the last
reduction. -/
def tailError (ζs ζb : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => ζb i
  | n + 1, i => ζs i + tailError ζs ζb n (i + 1)

variable [∀ i, SampleableType (Rn i)] [∀ i, SampleableType (ι i)] {S : Type}

/-- **Zero knowledge of a chain.** Take `n` stages from level `i`. Suppose that on valid fresh
inputs the last reduction is honest-verifier zero-knowledge at level `i + n`, and each of the `n`
stages is honest-verifier zero-knowledge for every distinguisher that makes as many queries as the
simulator of the next level. Suppose that each of these stages maps valid inputs to valid outputs.
Then the stages followed by the last reduction are honest-verifier zero-knowledge on valid fresh
inputs, with the sum of the errors. Nothing is assumed of the other levels. -/
theorem tailExecution_hvzk
    (enc : ∀ i, Msg i × Rn i → ι i → A i)
    (pre : ∀ i, X i → (ι i → A i) → Msg i × Rn i →
      ProbComp (Vs i × (Fin (bs i) → ι i) × X (i + 1) × Msg (i + 1)))
    (last : ∀ i, Execution (X i) (ι i) (A i) (Msg i × Rn i) (Vb i) (bb i) Unit Unit Unit Unit Unit)
    (D : UniformQuery Unit Unit Unit td S O)
    (simS : ∀ (i : ℕ) (S' O' : Type), UniformQuery (X (i + 1)) (ι (i + 1)) (A (i + 1)) (q (i + 1))
      S' O' → UniformQuery (X i) (ι i) (A i) (q i) (Ts i S' O')
        (Vs i × ((Fin (q (i + 1)) → ι (i + 1)) × (Fin (q (i + 1)) → A (i + 1))) × O'))
    (simB : ∀ i, UniformQuery (X i) (ι i) (A i) (q i) (Tb i)
      (Vb i × ((Fin td → Unit) × (Fin td → Unit)) × O))
    (selS : ∀ i, Fin (bs i) → Fin (q i)) (selB : ∀ i, Fin (bb i) → Fin (q i))
    (Valid : ∀ i, X i → Msg i → Prop) (ζs ζb : ℕ → ℝ) :
    ∀ (n i : ℕ),
      (∀ j, j = i + n → ∀ x m, Valid j x m →
        HVZKOn (last j) D (simB j) (selB j) x (freshInput (enc j) m) (ζb j)) →
      (∀ j, i ≤ j → j < i + n → ∀ (S' O' : Type)
        (D' : UniformQuery (X (j + 1)) (ι (j + 1)) (A (j + 1)) (q (j + 1)) S' O') (x : X j)
        (m : Msg j), Valid j x m →
        HVZKOn (Execution.fresh (pre j) (enc (j + 1))) D' (simS j S' O' D') (selS j) x
          (freshInput (enc j) m) (ζs j)) →
      (∀ j, i ≤ j → j < i + n → ∀ x m, Valid j x m → ∀ rnd,
        ∀ a ∈ support (pre j x (enc j (m, rnd)) (m, rnd)), Valid (j + 1) a.2.2.1 a.2.2.2) →
      ∀ (x : X i) (m : Msg i), Valid i x m →
        HVZKOn (tailExecution enc pre last n i) D (tailSimulator simS simB selS selB n i)
          (tailSel selS selB n i) x (freshInput (enc i) m) (tailError ζs ζb n i)
  | 0, i, h_last, _, _, x, m, h_x => h_last i rfl x m h_x
  | n + 1, i, h_last, h_stage, h_valid, x, m, h_x => by
    refine HVZKOn.comp_fresh (h_stage i le_rfl (by omega) _ _ _ x m h_x) fun yw h_yw a h_a ↦ ?_
    simp only [freshInput, bind_pure_comp, support_map, Set.mem_image] at h_yw
    obtain ⟨rnd, -, rfl⟩ := h_yw
    exact tailExecution_hvzk enc pre last D simS simB selS selB Valid ζs ζb n (i + 1)
      (fun j h_j ↦ h_last j (by omega)) (fun j h₁ h₂ ↦ h_stage j (by omega) (by omega))
      (fun j h₁ h₂ ↦ h_valid j (by omega) (by omega)) _ _
      (h_valid i le_rfl (by omega) x m h_x rnd a h_a)

end Chain

end Zook

end Whir
