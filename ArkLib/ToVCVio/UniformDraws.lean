/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Uniform draws from different enumerations

## Main statements

* `SampleableType.uniformSample_eq_dist` compares uniform draws without choosing a
  measurable space in the calling theorem.

## Implementation notes

Use the discrete measurable space to compare the output distributions.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open OracleComp

/-- Any two uniform sampling instances on the same type give the same distribution. -/
theorem SampleableType.uniformSample_eq_dist {A : Type} (a b : SampleableType A) :
    @uniformSample A a =ᵈ @uniformSample A b := by
  let : MeasurableSpace A := ⊤
  exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel a b)
