/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.Model
public import Mathlib.Data.List.AList

/-!
# Programmable world oracles

A game can install a program between stages. The oracle chooses its program type and checks
whether the proposed update is compatible with its current state. The duplex-sponge Fiat–Shamir
(DSFS) simulator programs the permutation in forward and inverse pairs [CO25, Construction 7.5].
The oracle can check and install both entries in one update.
-/

@[expose] public section

namespace Interactive

open OracleComp OracleSpec

/-- A stateful oracle that can install a program between stages. The oracle defines the program
type and decides whether to accept each program and how to update the state. -/
structure ProgrammableOracle {ι : Type} (spec : OracleSpec ι)
    extends StatefulOracle unifSpec spec where
  /-- The proposed updates supported by the oracle. -/
  Program : Type
  /-- Return the updated state, or `none` if the oracle declines the program. -/
  install : Program → State → Option State

namespace ProgrammableOracle

variable {ι : Type} {spec : OracleSpec ι}

section Cached

variable [DecidableEq ι]

/-- Read a finite table first, then fall back to the original cache at all other keys. -/
def overlay (program : AList spec.Range) (state : spec.QueryCache) : spec.QueryCache :=
  .ofFn fun q => program.lookup q <|> state q

/-- At `q`, the overlay returns the programmed answer if present and the cached answer otherwise. -/
@[simp]
theorem overlay_apply (program : AList spec.Range) (state : spec.QueryCache) (q : ι) :
    overlay program state q = (program.lookup q <|> state q) := rfl

variable [∀ q, DecidableEq (spec.Range q)] [∀ q, SampleableType (spec.Range q)]

/-- A lazy random oracle that installs a finite table of dependent answers. The table may
contain a key that the cache already holds if both answers agree. A conflicting entry causes
installation to fail. Queries outside the table keep their lazy-sampling behavior. -/
def cached (spec : OracleSpec ι) [∀ q, DecidableEq (spec.Range q)]
    [∀ q, SampleableType (spec.Range q)] : ProgrammableOracle spec where
  toStatefulOracle := .cached spec
  Program := AList spec.Range
  install := fun (program : AList spec.Range) (state : spec.QueryCache) =>
    if program.entries.all (fun entry =>
      match state entry.1 with
      | none => true
      | some fixed => decide (fixed = entry.2)) then
      some (overlay program state)
    else none

/-- Installation returns `some updated` exactly when `updated` is the overlay of the program on
the old cache and each programmed key is either absent from the old cache or has the same answer. -/
theorem cached_install_eq_some_iff (program : AList spec.Range)
    (state updated : spec.QueryCache) :
    (cached spec).install program state = some updated ↔
      overlay program state = updated ∧
        ∀ entry ∈ program.entries, state entry.1 = none ∨ state entry.1 = some entry.2 := by
  have agrees : ∀ entry : Sigma spec.Range,
      (match state entry.1 with
        | none => true
        | some fixed => decide (fixed = entry.2)) = true ↔
        state entry.1 = none ∨ state entry.1 = some entry.2 := by
    intro entry
    cases state entry.1 <;> simp
  simp only [cached, List.all_eq_true, agrees]
  split
  · simp_all only [implies_true, and_true]
    exact Option.some_inj
  · simp_all

/-- The empty program succeeds in every state and returns that state. -/
@[simp]
theorem cached_install_empty (state : spec.QueryCache) :
    (cached spec).install (∅ : AList spec.Range) state = some state := by
  rw [cached_install_eq_some_iff]
  exact ⟨QueryCache.ext fun q => rfl, by simp⟩

/-- Installing a table of fresh keys succeeds. -/
theorem cached_install_of_fresh (state : spec.QueryCache) (program : AList spec.Range)
    (h : ∀ q ∈ program, state q = none) :
    (cached spec).install program state = some (overlay program state) := by
  rw [cached_install_eq_some_iff]
  exact ⟨rfl, fun entry he => Or.inl (h entry.1 (List.mem_keys_of_mem he))⟩

/-- After successful installation, a query to a programmed key returns its programmed answer
and preserves the updated cache. -/
theorem cached_impl_programmed {state updated : spec.QueryCache} {program : AList spec.Range}
    {q : ι} {answer : spec.Range q} (hInstall : (cached spec).install program state = some updated)
    (hLookup : program.lookup q = some answer) :
    ((cached spec).impl q).run updated = (pure (answer, updated) : ProbComp _) := by
  obtain ⟨rfl, -⟩ := (cached_install_eq_some_iff _ _ _).mp hInstall
  change (spec.randomOracle q).run (overlay program state) = _
  rw [randomOracle.run_eq, overlay_apply, hLookup]
  rfl

/-- After successful installation, a query outside the program is equivalent to running the
query against the old cache and overlaying the program on the resulting cache. -/
theorem cached_impl_unprogrammed {state updated : spec.QueryCache} {program : AList spec.Range}
    {q : ι} (hInstall : (cached spec).install program state = some updated)
    (hLookup : program.lookup q = none) :
    ((cached spec).impl q).run updated =
      Prod.map id (overlay program) <$> ((cached spec).impl q).run state := by
  obtain ⟨rfl, -⟩ := (cached_install_eq_some_iff _ _ _).mp hInstall
  change (spec.randomOracle q).run (overlay program state) =
    Prod.map id (overlay program) <$> (spec.randomOracle q).run state
  rw [randomOracle.run_eq, randomOracle.run_eq, overlay_apply, hLookup]
  cases state q with
  | some answer => simp [Prod.map]
  | none =>
    simp only [_root_.map_bind, map_pure, Prod.map, id_eq]
    apply bind_congr
    intro answer
    congr 2
    apply QueryCache.ext
    intro key
    by_cases he : key = q
    · subst key
      simp [hLookup]
    · simp [QueryCache.cacheQuery_of_ne _ _ he]

end Cached

/-- Run two oracles independently. Each optional program updates its own factor. If any
requested update fails, the product installation fails. -/
def prod {κ : Type} {other : OracleSpec κ}
    (a : ProgrammableOracle spec) (b : ProgrammableOracle other) :
    ProgrammableOracle (spec + other) where
  toStatefulOracle := a.toStatefulOracle.prod b.toStatefulOracle
  Program := Option a.Program × Option b.Program
  install program state := do
    let left ← program.1.elim (some state.1) (fun p => a.install p state.1)
    let right ← program.2.elim (some state.2) (fun p => b.install p state.2)
    return (left, right)

/-- Installing only a left program succeeds exactly when the left installation succeeds. The
result pairs the updated left state with the original right state. -/
@[simp]
theorem prod_install_left {κ : Type} {other : OracleSpec κ}
    (a : ProgrammableOracle spec) (b : ProgrammableOracle other)
    (p : a.Program) (s : a.State) (t : b.State) :
    (a.prod b).install (some p, none) (s, t) = (a.install p s).map (·, t) := by
  cases h : a.install p s <;> simp [prod, h]

/-- Installing only a right program succeeds exactly when the right installation succeeds. The
result pairs the original left state with the updated right state. -/
@[simp]
theorem prod_install_right {κ : Type} {other : OracleSpec κ}
    (a : ProgrammableOracle spec) (b : ProgrammableOracle other)
    (p : b.Program) (s : a.State) (t : b.State) :
    (a.prod b).install (none, some p) (s, t) = (b.install p t).map (s, ·) := by
  cases h : b.install p t <;> simp [prod, h]

end ProgrammableOracle

end Interactive
