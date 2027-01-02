/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.PackedCommitment
public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Polynomial
public import ArkLib.ProofSystem.Sumcheck.Structured

/-!
# The same-commitment product-sumcheck relation

The public multiplier and the transported packed polynomial are multilinear over the challenge
ring. Their product has individual degree at most two. Every intermediate relation keeps the
original packed polynomial and its original commitment oracle collection. The witness here is the
packed polynomial; the public multiplier is determined by the retained query context.
`Sumcheck.Structured` instead carries a witness containing both factors.
-/

@[expose] public section

noncomputable section
namespace RingSwitching.Packing.ProductSumcheck
open Polynomial MvPolynomial
open Sumcheck.Structured (Multiplier)
variable {P C Context : Type} [CommRing P] [CommRing C] [Algebra P C] {m : ℕ}

/-- Public context, previously sampled coordinates, and the remaining cube sum claim. -/
structure Statement (Context C : Type) {m : ℕ} (i : Fin (m + 1)) where
  ctx : Context
  challenges : Fin i → C
  target : C

/-- The context and target of a round-`0` statement: the data of its product claim. -/
def Statement.claim (s : Statement Context C (0 : Fin (m + 1))) : Context × C :=
  (s.ctx, s.target)

/-- The exact residual-sum relation at a fixed challenge prefix. -/
def rel (multiplier : Multiplier Context C m) (pc : PackedCommitment P m)
    (i : Fin (m + 1)) :
    Set (((Statement Context C i) × (∀ j, pc.OStmt j)) × P⦃≤ 1⦄[X Fin m]) :=
  { ⟨⟨stmt, oStmt⟩, wit⟩ |
    stmt.target = hypercubeSum m (productPoly (multiplier stmt.ctx) wit).val
      i stmt.challenges ∧ pc.commitsTo oStmt wit }

/-- The initial relation is the Boolean cube sum of the challenge-algebra product. -/
theorem rel_zero (multiplier : Multiplier Context C m) (pc : PackedCommitment P m)
    (s : Statement Context C (0 : Fin (m + 1))) (oStmt : ∀ j, pc.OStmt j)
    (p : P⦃≤ 1⦄[X Fin m]) :
    ((s, oStmt), p) ∈ rel multiplier pc 0 ↔
      s.target = ∑ y : Fin m → Fin 2,
        (multiplier s.ctx).val.eval (y : Fin m → C) *
          aeval (y : Fin m → C) p.val ∧ pc.commitsTo oStmt p := by
  obtain ⟨ctx, challenges, target⟩ := s
  obtain rfl : challenges = Fin.elim0 := funext fun i => Fin.elim0 i
  change (target = hypercubeSum m (productPoly (multiplier ctx) p).val 0 Fin.elim0) ∧ _ ↔ _
  rw [hypercubeSum_zero]
  simp only [productPoly_eval]

/-- The terminal relation is exactly the public multiplier times the packed opening. -/
theorem rel_last (multiplier : Multiplier Context C m) (pc : PackedCommitment P m)
    (stmt : Statement Context C (Fin.last m)) (oStmt : ∀ j, pc.OStmt j)
    (p : P⦃≤ 1⦄[X Fin m]) :
    ((stmt, oStmt), p) ∈ rel multiplier pc (Fin.last m) ↔
      stmt.target = (multiplier stmt.ctx).val.eval stmt.challenges *
        aeval stmt.challenges p.val ∧ pc.commitsTo oStmt p := by
  change (_ = hypercubeSum m _ m _) ∧ _ ↔ _
  rw [hypercubeSum_last, productPoly_eval]

end RingSwitching.Packing.ProductSumcheck
