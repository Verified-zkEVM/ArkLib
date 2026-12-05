/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Basic
public import ArkLib.Interactive.Prototype.WitnessContext.Composition
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # Trace and polynomial carriers selected by a public size -/

@[expose] public section

namespace Interactive.WitnessContext.Examples.PublicSizes

open PFunctor FreeM Oracle OracleSpec OracleComp

/-- The prefix sends the exponent of the trace length. -/
abbrev sizeProtocol : Protocol := .message Nat fun _ => .done

/-- The suffix has no further moves. -/
abbrev suffix (_ : Path sizeProtocol) : Protocol := .done

variable (F : Type) [CommSemiring F]

/-- The prefix hands over a trace with exactly the announced number of rows. -/
abbrev Trace (p : Path sizeProtocol) := Fin (Nat.pow 2 p.1) → F

/-- The suffix returns a polynomial in as many variables as the announced exponent. -/
abbrev Polynomial (p : Path sizeProtocol) := MvPolynomial (Fin p.1) F

/-- The trace witness is independent of the value of the middle statement. -/
def middle : IndexedRelation (Path sizeProtocol) (fun _ => Unit) :=
  ⟨Trace F, fun _ _ _ => True⟩

/-- The output witness type follows the prefix path after the split. -/
def output : IndexedRelation (Path (sizeProtocol.append suffix)) (fun _ => Unit) :=
  splitRelation (protocol₂ := suffix) (StmtOut := fun _ _ => Unit)
    (fun p => ⟨fun _ => Polynomial F p, fun _ _ _ => True⟩)

/-- The input size check compares the public announcement with the input context. -/
def checkSize (k : ℕ) (p : Path sizeProtocol) : Option Unit :=
  @ite _ (p.1 = k) (Nat.decEq p.1 k) (some ()) none

@[simp] theorem checkSize_eq_some (k : ℕ) (p : Path sizeProtocol) :
    checkSize k p = some () ↔ (p.1 : ℕ) = k := by
  by_cases h : (p.1 : ℕ) = k <;> simp [checkSize, h]

/-- The first prover sends the tagged trace length and returns the trace at that length. -/
def handover : Reduction emptySpec sizeProtocol ℕ (fun _ => (k : ℕ) × Trace F ⟨k, ()⟩)
    (fun _ => Unit) (Handover (middle F)) where
  prover := fun _ ⟨k, trace⟩ => pure ⟨k, pure ⟨(), trace⟩⟩
  verifier := ⟨fun k p _ => OptionT.mk (pure (checkSize k p))⟩

/-- The suffix uses the first trace entry as a constant coefficient. -/
noncomputable def finish (p : Path sizeProtocol) :
    Reduction emptySpec (suffix p) Unit (fun _ => Trace F p) (fun _ => Unit)
      (fun _ => Option Unit × Polynomial F p) where
  prover _ trace := pure (some (), MvPolynomial.C (trace ⟨0, Nat.pow_pos (by decide)⟩))
  verifier := ⟨fun _ _ _ => pure ()⟩

/-- The prover hands a tagged trace to the polynomial stage after the public size message. -/
noncomputable def appended :=
  Reduction.append (WitIn := fun _ : ℕ => (k : ℕ) × Trace F ⟨k, ()⟩)
    (W₂ := fun p _ => Trace F p) (handover F) (finish F)

omit [CommSemiring F] in
/-- The handover has the trace carrier at the prefix's public message. -/
theorem trace_carrier (tr : Transcript plainRoles (sizeProtocol.append suffix)) :
    Submitted (middle F) (Transcript.split sizeProtocol suffix tr).1 =
      (Fin (Nat.pow 2 (Path.split sizeProtocol suffix tr.path).1.1) → F) := by
  change Trace F (Transcript.split sizeProtocol suffix tr).1.path = _
  exact congrArg (fun p : (p : Path sizeProtocol) × Path (suffix p) => Trace F p.1)
    (Transcript.split_paths_eq tr)

/-- The appended prover returns the polynomial at the split public path. -/
theorem polynomial_carrier (tr : Transcript plainRoles (sizeProtocol.append suffix)) :
    splitOut (fun p _ => Option Unit × Polynomial F p) tr =
      HonestOut (roles := plainRoles) (output F) tr := by
  change (Option Unit × Polynomial F (Transcript.split sizeProtocol suffix tr).1.path) = _
  exact congrArg (fun p : (p : Path sizeProtocol) × Path (suffix p) =>
    Option Unit × Polynomial F p.1)
    (Transcript.split_paths_eq tr)

end Interactive.WitnessContext.Examples.PublicSizes
