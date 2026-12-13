/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Stage.Read

/-!
# Round-by-round knowledge of the WHIR read stage

After the folding loop and the position stage, the read stage `readColumns R dom C₀ k M` queries
the old word at the sampled positions, folds each column by the challenges of the loop, and adds
one claim for each position to the pending claims. The verifier draws no challenge and makes one
check, that the announced symbols are the folded values.

Write `n = k' + c'` for the message bits of the next level. The new word has `k'` row bits and the
code `C' : EvaluableCode F c' ι'`, with threshold `A'`. The folding round `R` has `n` message bits,
and the old code `C₀ : EvaluableCode F n ι` is at zero rows. The old word has `k` row bits and is
the oracle that the map `M` selects.

The relation of the stage says that the message `m` of the next level is a candidate for the new
word that satisfies the pending claims, and that the encoding of `m` under `C₀` equals the virtual
old word on every position of the statement, or that two distinct messages are candidates. The
virtual old word `vword (st, o)` is the old word folded by the challenges of the statement. The
stage keeps the relation, with more pending claims in the output.

## Main definitions

* `Whir.readRel`: the relation on the statement `ReadStmt R` and the oracle data, used as the input
  and the output relation of the stage.
* `Whir.readColumnsKnowledgeStateFunction`: the named bad-event state function of `readColumns`,
  with no bad event.

## Main statements

* `Whir.readColumns_knowledgeTerminal`: a valid output witness is a valid input witness.
* `Whir.readColumnsKnowledgeStateFunction_extractAlong`: the extractor is the identity.
* `Whir.readColumns_rbrKnowledgeSoundness`: round-by-round knowledge soundness with error `0`.

## Implementation notes

* **The bit count of the claims.** The statement `ReadStmt R` carries claims on the `c` message bits
  of the round `R : FoldingRound F ι c`. The relation needs claims on `k' + c'` bits, which is the
  message length of the candidates of the next level. The theorems take `R : FoldingRound F ι
  (k' + c')`, so the claims of `ReadStmt R` and of `readClaims C₀` are on `k' + c'` bits by
  definition, and no cast is needed.
* **The new word is read from the oracle data.** `gword : B.Data → ι' → Fin (2 ^ k') → F` does not
  depend on the statement, because the stage passes the oracles through. The pending claims are read
  from the statement, and the output statement has more of them.
* **The virtual old word.** The accessor `vword` reads the old word folded by the challenges of the
  statement. The hypothesis `hvword` says that it is `R.foldList (dom p) st.history (M.f o p)`, the
  value that `readValues` uses. The stage keeps the history, so `vword` at the output equals `vword`
  at the input.
* **Why the output claims are enough.** The new claims have the weight `C₀.colWeight p` and the
  folded value, so their truth on `m` says `C₀.enc m p = vword (st, o) p` at every position
  (`EvaluableCode.enc_apply`). The relation keeps this equation as a separate conjunct, so that a
  later stage can read it off.
* **No challenge and no bad event.** The terminal condition is a direct implication, with the
  extractor the identity.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι ι' : Type} [Fintype ι']
  {c' k' : ℕ} {B : OracleBundle}

/-! ## The relation of the read stage -/

section Relation

variable (R : FoldingRound F ι (k' + c')) (C' : EvaluableCode F c' ι') (A' : ℕ)
  (gword : B.Data → ι' → Fin (2 ^ k') → F) (C₀ : EvaluableCode F (k' + c') ι)
  (vword : ReadStmt R × B.Data → ι → F)

/-- **The relation of the read stage**, at the statement `x.1` and the oracle data `x.2`. Either
the message `m` of the next level is a candidate for the new word that satisfies the pending claims
of the statement, and its encoding under `C₀` equals the virtual old word at every position of the
statement, or two distinct messages are candidates (`MultiCandidate`). The stage keeps the
relation, and the claims of the output statement include the claims of the read columns. -/
def readRel : ReadStmt R × B.Data → (Fin (2 ^ (k' + c')) → F) → Prop :=
  fun x m =>
    (CandidateRel C' k' A' (fun y => gword y.2) (fun y => y.1.claims) x m ∧
        ∀ p ∈ x.1.positions, C₀.enc m p = vword x p) ∨
      MultiCandidate C' k' A' (fun y => gword y.2) (fun y => y.1.claims) x

end Relation

/-- **The bad events of the read stage**: none, since the verifier draws no challenge. -/
def readBadEvents : BadEventTree oracleRoles readSpec :=
  .done

/-! ## The state function of the read stage -/

section StateFunction

variable (R : FoldingRound F ι (k' + c')) (dom : ι → F) (C' : EvaluableCode F c' ι') (A' : ℕ)
  (gword : B.Data → ι' → Fin (2 ^ k') → F) (C₀ : EvaluableCode F (k' + c') ι) (k : ℕ)
  (M : OracleMap B (wordSlot F ι k).bundle) (vword : ReadStmt R × B.Data → ι → F)

/-- **The terminal condition of `readColumns`.** Let the virtual old word be the old word that `M`
selects, folded by the challenges of the statement (`hvword`). If the output witness `w` satisfies
`readRel` at the output statement, then it satisfies `readRel` at the input statement. In the
candidate case, the claims of the input are among the claims of the output, and the history and the
positions are unchanged, so `vword` is the same. In the other case, `MultiCandidate.mono` removes
the new claims. -/
theorem readColumns_knowledgeTerminal
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p))
    (x : ReadStmt R × B.Data) (tr : OracleTranscript readSpec) (w : Fin (2 ^ (k' + c')) → F)
    (hout : readRel R C' A' gword C₀ vword
      (((readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M x.1).eval x.2 tr).2.1,
        ((readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M x.1).eval x.2 tr).2.2) w) :
    readRel R C' A' gword C₀ vword x w ∨ readBadEvents.Occurs tr := by
  sorry

/-- **The state function of `readColumns`**, from `readRel` to `readRel`: the bad-event state
function with no bad event, whose leaf is the identity. -/
def readColumnsKnowledgeStateFunction
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p)) :
    (oracleVerifier
      (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (readRel R C' A' gword C₀ vword)
      (fun _ _ => readRel R C' A' gword C₀ vword) :=
  badEventsKnowledgeStateFunction
    (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M) (readRel R C' A' gword C₀ vword)
    (readRel R C' A' gword C₀ vword) (fun _ => readBadEvents) (fun _ _ w => w)
    fun x tr w _ hout => readColumns_knowledgeTerminal R dom C' A' gword C₀ k M vword hvword x tr w
      hout

/-- **The extractor of `readColumns` is the identity**: along every transcript it returns the output
witness. -/
theorem readColumnsKnowledgeStateFunction_extractAlong
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p))
    (x : ReadStmt R × B.Data) (tr : OracleTranscript readSpec) (w : Fin (2 ^ (k' + c')) → F) :
    (readColumnsKnowledgeStateFunction R dom C' A' gword C₀ k M vword hvword).extractAlong x tr
      w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

/-- **The state function of `readColumns` is locally bounded**, with the uniform sampler and error
`0`. The stage draws no challenge. -/
theorem readColumnsKnowledgeStateFunction_locallyBounded
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p)) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (readColumnsKnowledgeStateFunction R dom C' A' gword C₀ k M vword hvword)
      ⟨uniformDraw readSpec⟩ (fun _ => 0) :=
  locallyBoundedOfNodes_badEventsKnowledgeStateFunction
    (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M) _ _ (fun _ => readBadEvents) _
    (fun _ => trivial) fun x tr w _ hout =>
      readColumns_knowledgeTerminal R dom C' A' gword C₀ k M vword hvword x tr w hout

/-- **Round-by-round knowledge soundness of `readColumns`**, from `readRel` to `readRel`, with the
uniform sampler and error `0`. The hypothesis `hvword` says that the virtual old word is the folded
old word that the stage reads. The stage draws no challenge, the extractor is the identity, and the
output relation has the pending claims of the input and the new claims of the read columns. -/
theorem readColumns_rbrKnowledgeSoundness
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p)) :
    (oracleVerifier
      (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M)).rbrKnowledgeSoundnessOfNodes
      (readRel R C' A' gword C₀ vword) (fun _ _ => readRel R C' A' gword C₀ vword)
      ⟨uniformDraw readSpec⟩ (fun _ => 0) :=
  oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (fun _ => readBadEvents)
    (fun _ _ w => w) (fun _ => trivial) fun x tr w _ hout =>
      readColumns_knowledgeTerminal R dom C' A' gword C₀ k M vword hvword x tr w hout

end StateFunction

end Whir
