/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Interactive.Security.Model
public import VCVio.CryptoFoundations.VectorCommitment.Completeness
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Consistency of a lazy random oracle

`Interactive.HashWorld` relates a stateful handler to every fixed hash function that extends
its final state. `Interactive.hashWorld_romHandler` proves this for the coin and hash part
of `Interactive.romWorld`, with agreement given by `Interactive.CacheAgrees`.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive

open OracleComp OracleSpec

variable {X Y σ : Type}
variable (F : QueryImpl (unifSpec + (X →ₒ Y)) (StateT σ ProbComp)) (Ag : σ → (X → Y) → Prop)

/-- The handler `F` passes coins through unchanged, and it answers hash queries consistently with
every hash function `H` that agrees with its final state (`Ag`). Agreement with the final state
implies agreement with every earlier state. -/
structure HashWorld : Prop where
  coin : ∀ {α : Type} (oa : ProbComp α) (st : σ),
    (simulateQ F (liftComp oa (unifSpec + (X →ₒ Y)))).run st = (fun a => (a, st)) <$> oa
  agree : ∀ {α : Type} (oa : OracleComp (unifSpec + (X →ₒ Y)) α) (st : σ),
    ∀ z ∈ support ((simulateQ F oa).run st), ∀ H, Ag z.2 H →
      Ag st H ∧ z.1 ∈ support (simulateQ (VectorCommitment.fixedOracleImpl H) oa)

variable [DecidableEq X] [SampleableType Y]

/-- The hash function `H` agrees with every entry of the cache of the lazy random oracle. -/
abbrev CacheAgrees (st : (X →ₒ Y).QueryCache × PUnit) (H : X → Y) : Prop :=
  st.1.AgreesWithFn (QueryImpl.ofFn H)

variable {κ : Type} {C : OracleSpec.{0, 0} κ} [∀ q, SampleableType (C q)]

/-- The lazy random oracle for `X →ₒ Y`, started from the
cache `c₀`, and fresh uniform challenges `C`. With the empty cache it is
`(StatefulOracle.cached (X →ₒ Y)).prod (.fresh C)`. -/
noncomputable abbrev romWorld (c₀ : (X →ₒ Y).QueryCache) (C : OracleSpec.{0, 0} κ)
    [∀ q, SampleableType (C q)] : StatefulOracle unifSpec ((X →ₒ Y) + C) :=
  (StatefulOracle.ofHandler (X →ₒ Y).randomOracle c₀).prod (.fresh C)

/-- The coin and hash handler of the product world. It leaves the challenge oracle unused. -/
noncomputable def romHandler (c₀ : (X →ₒ Y).QueryCache) (C : OracleSpec.{0, 0} κ)
    [∀ q, SampleableType (C q)] :
    QueryImpl (unifSpec + (X →ₒ Y)) (StateT ((X →ₒ Y).QueryCache × PUnit) ProbComp) :=
  ⟨fun q => simulateQ (romWorld c₀ C).withImports.impl
    (QueryImpl.proverWithCoins (ambient := (X →ₒ Y)) (chal := C) q)⟩

private theorem romHandler_inl (c₀ : (X →ₒ Y).QueryCache) (n : ℕ)
    (st : (X →ₒ Y).QueryCache × PUnit) :
    (romHandler c₀ C (.inl n)).run st =
      (fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  have e : romHandler c₀ C (.inl n) = (romWorld c₀ C).withImports.impl (.inl n) :=
    simulateQ_spec_query _ (Sum.inl n)
  rw [e]
  rfl

private theorem romHandler_inr (c₀ : (X →ₒ Y).QueryCache) (x : X)
    (st : (X →ₒ Y).QueryCache × PUnit) :
    (romHandler c₀ C (.inr x)).run st =
      (fun z => (z.1, z.2, st.2)) <$> ((X →ₒ Y).randomOracle x).run st.1 := by
  have e : romHandler c₀ C (.inr x) = (romWorld c₀ C).withImports.impl (.inr (.inl x)) :=
    simulateQ_spec_query _ (Sum.inr (Sum.inl x))
  rw [e]
  rfl

/-- The lazy random oracle is a `HashWorld`, with agreement on the cache. -/
theorem hashWorld_romHandler (c₀ : (X →ₒ Y).QueryCache) :
    HashWorld (romHandler c₀ C) (CacheAgrees (X := X) (Y := Y)) where
  coin oa st := by
    induction oa using OracleComp.inductionOn with
    | pure a => simp
    | query_bind n k ih =>
        rw [liftComp_bind, simulateQ_bind, StateT.run_bind]
        have e : simulateQ (romHandler c₀ C) (liftComp (liftM (unifSpec.query n) : ProbComp _)
            (unifSpec + (X →ₒ Y))) = romHandler c₀ C (.inl n) := by
          exact simulateQ_spec_query (romHandler c₀ C) (Sum.inl n)
        rw [e, romHandler_inl, bind_map_left, _root_.map_bind]
        exact bind_congr fun a => ih a
  agree oa := by
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro st z hz H hA
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨hA, by simp⟩
    | query_bind q k ih =>
        intro st z hz H hA
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz
        obtain ⟨h1, h2⟩ := ih w.1 w.2 z hz H hA
        rw [simulateQ_bind, simulateQ_spec_query]
        rcases q with n | x
        · erw [romHandler_inl, _root_.support_map] at hw
          obtain ⟨a, ha, rfl⟩ := hw
          exact ⟨h1, (mem_support_bind_iff _ _ _).mpr ⟨a, ha, h2⟩⟩
        · erw [romHandler_inr, _root_.support_map] at hw
          obtain ⟨a, ha, rfl⟩ := hw
          have key : CacheAgrees st H ∧ H x = a.1 := by
            rcases hc : st.1 x with _ | u
            · erw [QueryImpl.withCaching_run_none _ hc, _root_.support_map] at ha
              obtain ⟨u, -, rfl⟩ := ha
              refine ⟨fun {y v} hy => h1 ?_, h1 (t := x) ?_⟩
              · have : y ≠ x := by rintro rfl; rw [hc] at hy; cases hy
                simpa [QueryCache.cacheQuery_of_ne _ _ this] using hy
              · simp
            · erw [QueryImpl.withCaching_run_some _ hc, support_pure] at ha
              cases ha
              exact ⟨h1, h1 hc⟩
          refine ⟨key.1, (mem_support_bind_iff _ _ _).mpr ⟨H x, ?_, ?_⟩⟩
          · change H x ∈ support (pure (H x) : ProbComp Y)
            simp
          · rw [key.2]; exact h2

end Interactive
