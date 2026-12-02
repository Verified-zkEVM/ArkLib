/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Sumcheck.Reduction

@[expose]
public section

namespace Whir

namespace Spec

section SubdomainSqrt

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} [NeZero log_order]
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {m : Type → Type} [Monad m]

@[grind =]
theorem mem_subdomain_one_iff_exists_sq {x : F} :
  x ∈ (domain.subdomain 1).toFinset ↔ ∃ y : domain, y.1 * y.1 = x := by
  open Domain CosetFftDomainClass in
  rw [CosetFftDomain.mem_toFinset_iff_mem]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      root_exists (ω := domain) (i := 0) (j := 1) NeZero.one_le (by simpa using hx)
    exact ⟨⟨y, CosetFftDomain.mem_toFinset_iff_mem.2 (mem_subdomain_0_iff_mem.1 hy)⟩, by ring⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    simpa [← pow_two] using pow_mem_subdomain_of_mem_subdomain_0 (ω := domain) (i := 1)
      NeZero.one_le (mem_subdomain_0_iff_mem.2 (CosetFftDomain.mem_toFinset_iff_mem.1 hy))

noncomputable def subdomainSqrt
  (z : domain.subdomain 1) : domain := (mem_subdomain_one_iff_exists_sq.1 z.2).choose

namespace IKnowWhatIamDoing

scoped prefix:max "√" => subdomainSqrt

scoped instance (priority := low) instNegDomain : Neg domain where
  neg x :=
    ⟨
      -x.1,
      Domain.CosetFftDomain.mem_toFinset_iff_mem.2
        (Domain.CosetFftDomainClass.neg_mem_domain_of_mem
          (Domain.CosetFftDomain.mem_toFinset_iff_mem.1 x.2))
    ⟩

@[simp, grind _=_]
lemma neg_domain_val {x : domain} : (-x).1 = -x.1 := rfl

end IKnowWhatIamDoing

open IKnowWhatIamDoing in
omit [NeZero log_order] in
/--
Paper's `Fold`.
The `domain` has a square root of `z`, so I noncomputably choose the one I want,
because I am evil 😈.

Junk value `0` when `log_order = 0`, where `domain` has a single point and no square roots.
-/
noncomputable def foldAtPoint
  (f : domain → m F) -- codeword
  (α : F) -- challenge
  (z : domain.subdomain 1) -- evaluation_point
  : m F :=
  if h : log_order = 0 then pure 0 else
  haveI : NeZero log_order := ⟨h⟩
  do
  let x   : domain := √z
  let fx  : F      ← f x
  let fy  : F      ← f (-x)
  let lhs : F      := (fx + fy) / 2
  let rhs : F      := α * ((fx - fy) / (2 * x))
  return lhs + rhs

omit [NeZero log_order] in
/--
Paper's hidden recursive `Fold`. Who's evil 😈 now...

> For k ≤ m and α=(α1,...,αk) ∈ Fk we define Fold(f,α): L(2k) → F to equal Fold(f,α) := fk
> where fk is defined recursively as follows: f0 := f, and fi := Fold(fi−1,αi).
> For a set S ⊆ FL we sometimes denote Fold(S,α) := {Fold(f,α) | f ∈ S}.
-/
noncomputable def foldAtPointRec
  (f : domain → m F) -- codeword
  (k : ℕ) -- folding_factor
  (α : Fin k → F) -- challenges
  (z : domain.subdomain k) -- evaluation_point
  : m F :=
  match k with
  | 0 => f ⟨z.1, by simpa using z.2⟩
  | k + 1 =>
    foldAtPoint
      (foldAtPointRec f k (Fin.init α))
      (α (Fin.last k))
      ⟨z.1, by simp⟩

end SubdomainSqrt

end Spec

end Whir

end
