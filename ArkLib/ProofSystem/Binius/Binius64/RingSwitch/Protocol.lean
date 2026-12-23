/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.InterleavedWitness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Spec

/-!
# Input relations for the Binius64 ring-switching opening

Both relations require the evaluation claim to hold on the packed prefix. The exact-encoding
relation requires zero padding and the honest interleaved encoding. The proximity relation allows
a nonzero tail beyond the prefix: the multiplier uses only the prefix and does not test the tail.

## Main definitions

* `SourceClaim`
* `statementEvaluation`
* `exactEncodingRelation`
* `proximityRelation`

## Main statements

* `exactEncodingRelation_subset_proximityRelation`
* `proximityRelation_witness_unique`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open Encoding

/-- The public evaluation claim, with its first oracle as part of the input. -/
abbrev SourceClaim (config : AdditiveFri.Config) (s : ℕ) : Type :=
  RingSwitch.Statement config.challengeCount s × (Fin (2 ^ config.logInputLength) → Ghash)

/-- The evaluation of the supported part of the witness at the original claim point. -/
def statementEvaluation (config : AdditiveFri.Config) {s : ℕ}
    (stmt : RingSwitch.Statement config.challengeCount s) (witness : PackedWitness config) :
    Ghash :=
  RingSwitch.sourceEvaluation stmt.packedLength stmt.packingPoint stmt.packedPoint
    stmt.surplusPoint witness

/-- The exact input relation: a correct source claim, zero padding, and the encoded witness. -/
def exactEncodingRelation (config : AdditiveFri.Config) (s : ℕ) :
    Set (SourceClaim config s × PackedWitness config) :=
  { p | let ⟨⟨stmt, input⟩, witness⟩ := p
    RingSwitch.compatible stmt config = true ∧ stmt.value =
      statementEvaluation config stmt witness ∧
    (∀ i, stmt.packedLength ≤ (finFunctionFinEquiv i).val → witness i = 0) ∧
    encodeWitness config witness = some input }

/-- The proximity input relation: the claim holds on the prefix, and the input oracle
lies strictly within half the minimum column distance of the encoded witness. -/
def proximityRelation (config : AdditiveFri.Config) (s : ℕ) :
    Set (SourceClaim config s × PackedWitness config) :=
  { p | let ⟨⟨stmt, input⟩, witness⟩ := p
    RingSwitch.compatible stmt config = true ∧ stmt.value =
      statementEvaluation config stmt witness ∧
    oracleCompatible config input witness }

/-- Exact encodings have column distance zero, so the exact input relation refines the
proximity relation. -/
theorem exactEncodingRelation_subset_proximityRelation (config : AdditiveFri.Config) (s : ℕ) :
    exactEncodingRelation config s ⊆ proximityRelation config s := by
  rintro ⟨⟨stmt, input⟩, witness⟩ ⟨hConfig, hEval, _, hEncoding⟩
  refine ⟨hConfig, hEval, input, hEncoding, ?_⟩
  have hSelf : columnDistance config (columns config input) (columns config input) = 0 :=
    hammingDist_self (fun i : Fin (2 ^ config.logLength) => columns config input i)
  rw [hSelf]
  simp [columnMinimumDistance]

/-- The proximity input relation permits at most one packed witness for a given claim
and input oracle, even though it does not require the witness tail to be zero. -/
theorem proximityRelation_witness_unique (config : AdditiveFri.Config) {s : ℕ}
    {claim : SourceClaim config s} {a b : PackedWitness config}
    (ha : (claim, a) ∈ proximityRelation config s)
    (hb : (claim, b) ∈ proximityRelation config s) : a = b :=
  oracleCompatible_witness_unique config ha.2.2 hb.2.2

end Binius.Binius64.RingSwitch
