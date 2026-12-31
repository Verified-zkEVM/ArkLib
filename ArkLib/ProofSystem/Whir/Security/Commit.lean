/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Stage.Commit

/-!
# Round-by-round knowledge of the WHIR commit stages

The commit stages `Whir.commit` and `Whir.commitOverflow` draw no challenge. The verifier makes no
check, and the new oracle is not constrained by the relations of this file. So the stages are
round-by-round knowledge sound with error `0` for every input relation `rel`, with the output
relation that forgets the new word.

* `commit` keeps the prover's state, and the extractor is the identity. The knowledge witness has
  an arbitrary type `W`, so a relation can be about the statement alone (`W = Unit`) or about a
  message with auxiliary evidence. The prover's state is the table of `2 ^ (k' + c')` entries.
* `commitOverflow` sends the high part of the message in the clear and keeps the low part as its
  state. The output relation asks `rel` of the message that the output witness and the clear high
  part make up together, and the extractor appends the high part of the transcript to the output
  witness. On the honest transcript of a message `m` with output witness `lowPart m`, the extractor
  returns `m` (`append_lowPart_highPart`).

## Main definitions

* `Whir.commitKnowledgeStateFunction`, `Whir.commitOverflowKnowledgeStateFunction`: the
  bad-event state functions of the two stages, with no bad event.

## Main statements

* `Whir.lowPart_append`, `Whir.highPart_append`, `Whir.append_lowPart_highPart`: the low and high
  parts of a message round-trip through `Fin.append`.
* `Whir.commitKnowledgeStateFunction_extractAlong`,
  `Whir.commitOverflowKnowledgeStateFunction_extractAlong`: the extractors.
* `Whir.commit_rbrKnowledgeSoundness`, `Whir.commitOverflow_rbrKnowledgeSoundness`: round-by-round
  knowledge soundness with error `0`.

## Implementation notes

* **Relations.** Both stages start from the set `rel`. For `commit`, an output pair
  `(out, w)` belongs to the output relation if `((out.1, out.2.1), w) ∈ rel` holds. The output
  statement is the input statement, and `out.2.1` is the old oracle data. For `commitOverflow`,
  the condition is `((out.1.1, out.2.1), Fin.append w out.1.2) ∈ rel`. The output statement pairs
  the input statement with the high part `out.1.2`.
* **Leaf of the overflow stage.** The leaf is `fun _ tr w => Fin.append w tr.2.1`, built from the
  clear message of the transcript. Positive overflow, `0 < ℓ`, needs the clear high part to rebuild
  the witness: the output witness has `2 ^ (k' + c')` coefficients and the input witness has `ℓ`
  more, so an identity leaf cannot work. At `ℓ = 0` the same `Fin.append` also works. It appends
  the empty high part.
* **Errors.** The protocols have no challenge node, so every error function is the zero function.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo

variable {F : Type} [Field F] {ι' : Type} {c' : ℕ}

/-! ## The parts of a message -/

omit [Field F] in
/-- The low part of a message that is the low part followed by a high part is that low part. -/
@[simp]
theorem lowPart_append {n ℓ : ℕ} (a : Fin n → F) (b : Fin ℓ → F) :
    lowPart (Fin.append a b) = a := by
  funext i
  simp [lowPart]

omit [Field F] in
/-- The high part of a message that is a low part followed by the high part is that high part. -/
@[simp]
theorem highPart_append {n ℓ : ℕ} (a : Fin n → F) (b : Fin ℓ → F) :
    highPart (Fin.append a b) = b := by
  funext j
  simp [highPart]

omit [Field F] in
/-- A message is its low part followed by its high part. -/
@[simp]
theorem append_lowPart_highPart {n ℓ : ℕ} (m : Fin (n + ℓ) → F) :
    Fin.append (lowPart m) (highPart m) = m := Fin.append_castAdd_natAdd

/-! ## The commit stage -/

/-- The set of output pairs that keep the input statement, old oracle data and witness.
The new word plays no role in the test. -/
def commitOutRel {X W : Type} {B : OracleBundle} (k' : ℕ) (rel : Set ((X × B.Data) × W)) :
    Set ((X × (B.sum (wordSlot F ι' k').bundle).Data) × W) :=
  (fun q => ((q.1.1, q.1.2.1), q.2)) ⁻¹' rel

/-- **The state function of `commit`**: the bad-event state function with no bad event. It carries
the witness back unchanged. The witness type `W` is arbitrary: it can be the prover's message, a
message paired with auxiliary evidence, or `Unit` for a relation on the statement alone. The input
relation contains the pairs that satisfy `rel`. The output relation contains `(out, w)` exactly
when `((out.1, out.2.1), w) ∈ rel` holds at the statement and the old oracle data. -/
def commitKnowledgeStateFunction {X : Type} {B : OracleBundle} {W : Type}
    (C' : EvaluableCode F c' ι') (k' : ℕ) (rel : Set ((X × B.Data) × W)) :
    (oracleVerifier (commit (B := B) C' k')).KnowledgeStateFunction
      rel (commitOutRel (B := B) (F := F) (ι' := ι') k' rel) :=
  badEventsKnowledgeStateFunction (commit (B := B) C' k')
    rel
    (commitOutRel (B := B) (F := F) (ι' := ι') k' rel)
    (fun _ => .oracle fun _ => .done) (fun _ _ w => w)
    (fun _ _ _ _ h => Or.inl h)

/-- **The extractor of `commit`** is the identity: along every transcript it returns the output
witness. -/
theorem commitKnowledgeStateFunction_extractAlong {X : Type} {B : OracleBundle} {W : Type}
    (C' : EvaluableCode F c' ι') (k' : ℕ) (rel : Set ((X × B.Data) × W))
    (x : X × B.Data) (tr : OracleTranscript (commitSpec F ι' k')) (w : W) :
    (commitKnowledgeStateFunction C' k' rel).extractAlong x tr w = some w := by
  unfold commitKnowledgeStateFunction
  rw [badEventsKnowledgeStateFunction_extractAlong]

/-- **Round-by-round knowledge soundness of `commit`**, from any relation `rel` on any witness
type `W` to `commitOutRel`, with the uniform sampler and error
`0`. The stage has no challenge and no check, and the extractor is the identity. -/
theorem commit_rbrKnowledgeSoundness {X : Type} {B : OracleBundle} {W : Type}
    (C' : EvaluableCode F c' ι') (k' : ℕ) (rel : Set ((X × B.Data) × W)) :
    (oracleVerifier (commit (B := B) C' k')).rbrKnowledgeSoundness rel
      (commitOutRel (B := B) (F := F) (ι' := ι') k' rel)
      (fun _ => 0) := by
  refine (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨commitKnowledgeStateFunction C' k' rel, ?_⟩
  unfold commitKnowledgeStateFunction
  refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ ?_ _
  exact fun _ _ => trivial

/-! ## The commit stage with overflow -/

/-- The set of output pairs that keep the input statement and old oracle data and append
the public high coefficients to the low coefficients of the witness. -/
def commitOverflowOutRel {X : Type} {B : OracleBundle} (k' c' ℓ : ℕ)
    (rel : Set ((X × B.Data) × (Fin (2 ^ (k' + c') + ℓ) → F))) :
    Set (((X × (Fin ℓ → F)) × (B.sum (wordSlot F ι' k').bundle).Data) ×
      (Fin (2 ^ (k' + c')) → F)) :=
  (fun q => ((q.1.1.1, q.1.2.1), Fin.append q.2 q.1.1.2)) ⁻¹' rel

/-- **The state function of `commitOverflow`**: the bad-event state function with no bad event.
An output pair `(out, w)` belongs to the output relation if
`((out.1.1, out.2.1), Fin.append w out.1.2) ∈ rel` holds. The leaf appends the clear high part
`out.1.2` to the low part `w` to recover the message. -/
def commitOverflowKnowledgeStateFunction {X : Type} {B : OracleBundle}
    (C' : EvaluableCode F c' ι') (k' ℓ : ℕ)
    (rel : Set ((X × B.Data) × (Fin (2 ^ (k' + c') + ℓ) → F))) :
    (oracleVerifier (commitOverflow (B := B) C' k' ℓ)).KnowledgeStateFunction
      (WitOut := Fin (2 ^ (k' + c')) → F)
      rel
      (commitOverflowOutRel (B := B) (ι' := ι') k' c' ℓ rel) :=
  badEventsKnowledgeStateFunction (commitOverflow (B := B) C' k' ℓ)
    rel
    (commitOverflowOutRel (B := B) (ι' := ι') k' c' ℓ rel)
    (fun _ => .oracle fun _ => .message fun _ => .done) (fun _ tr w => Fin.append w tr.2.1)
    (fun _ _ _ _ h => Or.inl h)

/-- **The extractor of `commitOverflow`** appends the clear high part of the transcript to the
output witness. -/
theorem commitOverflowKnowledgeStateFunction_extractAlong {X : Type} {B : OracleBundle}
    (C' : EvaluableCode F c' ι') (k' ℓ : ℕ)
    (rel : Set ((X × B.Data) × (Fin (2 ^ (k' + c') + ℓ) → F))) (x : X × B.Data)
    (tr : OracleTranscript (commitOverflowSpec F ι' k' ℓ)) (w : Fin (2 ^ (k' + c')) → F) :
    (commitOverflowKnowledgeStateFunction C' k' ℓ rel).extractAlong x tr w =
      some (Fin.append w tr.2.1) := by
  unfold commitOverflowKnowledgeStateFunction
  rw [badEventsKnowledgeStateFunction_extractAlong]

/-- **The extractor of `commitOverflow` returns the message of the honest prover.** On the honest
transcript of a message `m`, with the output witness `lowPart m`, the extractor returns `m`. -/
theorem commitOverflowKnowledgeStateFunction_extractAlong_honest {X : Type} {B : OracleBundle}
    (C' : EvaluableCode F c' ι') (k' ℓ : ℕ)
    (rel : Set ((X × B.Data) × (Fin (2 ^ (k' + c') + ℓ) → F))) (x : X × B.Data)
    (m : Fin (2 ^ (k' + c') + ℓ) → F) :
    (commitOverflowKnowledgeStateFunction C' k' ℓ rel).extractAlong x
      ⟨C'.interleavedWord k' (lowPart m), ⟨highPart m, ⟨⟩⟩⟩ (lowPart m) = some m := by
  rw [commitOverflowKnowledgeStateFunction_extractAlong]
  exact congrArg some (append_lowPart_highPart m)

/-- **Round-by-round knowledge soundness of `commitOverflow`**, from any relation `rel` on the
message to `commitOverflowOutRel`, with the
uniform sampler and error `0`. The stage has no challenge and no check. -/
theorem commitOverflow_rbrKnowledgeSoundness {X : Type} {B : OracleBundle}
    (C' : EvaluableCode F c' ι') (k' ℓ : ℕ)
    (rel : Set ((X × B.Data) × (Fin (2 ^ (k' + c') + ℓ) → F))) :
    (oracleVerifier (commitOverflow (B := B) C' k' ℓ)).rbrKnowledgeSoundness rel
      (commitOverflowOutRel (B := B) (ι' := ι') k' c' ℓ rel)
      (fun _ => 0) := by
  refine (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨commitOverflowKnowledgeStateFunction C' k' ℓ rel, ?_⟩
  unfold commitOverflowKnowledgeStateFunction
  refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ ?_ _
  exact fun _ _ _ => trivial

end Whir
