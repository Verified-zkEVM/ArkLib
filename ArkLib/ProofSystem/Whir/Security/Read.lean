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
one claim for each position to the pending claims. The verifier draws no challenge. It checks the
length of the history and, if the prover announced symbols, that they are the folded values.

Write `n = k' + c'` for the message bits of the next level. The new word has `k'` row bits and the
code `C' : EvaluableCode F c' ι'`, with threshold `A'`. The folding round `R` has `n` message bits,
and the old code `C₀ : EvaluableCode F n ι` is at zero rows. The old word has `k` row bits and is
the oracle that the map `M` selects.

The input relation `readInRel` says that the message `m` of the next level is a candidate for the
new word that satisfies the pending claims, and that the encoding of `m` under `C₀` equals the
virtual old word on every position of the statement, or two distinct candidates each satisfy every
pending claim.
The virtual old word `vword (st, o)` is the old word folded by the challenges of the statement. The
output relation `readOutRel` drops the equation at the positions and keeps the candidate relation
for the pending claims of the output, which include the new claims of the read. A later stage reads
`readOutRel` as its input relation (`readOutRel_eq_batchInRel`).

## Main definitions

* `Whir.readInRel`: the input relation on the statement `ReadStmt R` and the oracle data.
* `Whir.readOutRel`: the output relation, a candidate for the pending claims of the output
  statement, or two distinct candidates each satisfy every pending claim of the output statement.
* `Whir.ReadWordCompat`: the new word does not depend on the claims of the statement.
* `Whir.readColumnsKnowledgeStateFunction`: the named bad-event state function of `readColumns`,
  with no bad event.

## Main statements

* `Whir.readColumns_knowledgeTerminal`: a valid output witness is a valid input witness.
* `Whir.readColumnsKnowledgeStateFunction_extractAlong`: the extractor is the identity.
* `Whir.readColumns_rbrKnowledgeSoundness`: round-by-round knowledge soundness with error `0`.

## Implementation notes

* **The `MultiCandidate` disjunct.** On an input with two candidates the relations of this file
  hold at every witness. The theorems here therefore say nothing about such an input. The level
  proof discharges the disjunct at the out-of-domain sample (see the implementation notes of
  `Security/Candidates.lean`).
* **The bit count of the claims.** The statement `ReadStmt R` carries claims on the `c` message bits
  of the round `R : FoldingRound F ι c`. The relations need claims on `k' + c'` bits, which is the
  message length of the candidates of the next level. The theorems take `R : FoldingRound F ι
  (k' + c')`, so the claims of `ReadStmt R` and of `readClaims C₀` are on `k' + c'` bits by
  definition, and no cast is needed.
* **The new word is read from the statement and the oracle data.** The accessor
  `gword : ReadStmt R × B.Data → ι' → Fin (2 ^ k') → F` is used at the input and at the output
  statement. The hypothesis `hgword : ReadWordCompat R gword` says that it does not change when
  only the claims of the statement change, which is the only change that the stage makes.
* **The virtual old word.** The accessor `vword` reads the old word folded by the challenges of the
  statement. The hypothesis `hvword` says that it is `R.foldList (dom p) st.history (M.f o p)`, the
  value that `readValues` uses. The stage keeps the history, so `vword` at the output equals `vword`
  at the input.
* **Why the new claims give the equation at the positions.** The new claims have the weight
  `C₀.colWeight p` and the folded value, so their truth on `m` says `C₀.enc m p = vword (st, o) p`
  at every position of the statement (`EvaluableCode.enc_apply`). The input relation keeps this
  equation as a separate conjunct, so that the position stage can state it, and the output relation
  drops it.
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

/-! ## The relations of the read stage -/

section Relation

variable (R : FoldingRound F ι (k' + c')) (C' : EvaluableCode F c' ι') (A' : ℕ)
  (gword : ReadStmt R × B.Data → ι' → Fin (2 ^ k') → F) (C₀ : EvaluableCode F (k' + c') ι)
  (vword : ReadStmt R × B.Data → ι → F)

/-- **The input relation of the read stage**, at the statement `x.1` and the oracle data `x.2`.
Either the message `m` of the next level is a candidate for the new word, satisfies every pending
claim of the statement, and agrees under `C₀` with the virtual old word at every position of the
statement, or two distinct candidates for the new word each satisfy every pending claim
(`MultiCandidate`). -/
def readInRel : ReadStmt R × B.Data → (Fin (2 ^ (k' + c')) → F) → Prop :=
  fun x m =>
    (CandidateRel C' k' A' gword (fun y => y.1.claims) x m ∧
        ∀ p ∈ x.1.positions, C₀.enc m p = vword x p) ∨
      MultiCandidate C' k' A' gword (fun y => y.1.claims) x

omit [DecidableEq F] in
/-- **The output relation of the read stage**, at the output statement `x.1` and the oracle data
`x.2`. Either the message `m` of the next level is a candidate for the new word and satisfies every
pending claim of the output statement, which include the claims of the read columns, or two
distinct candidates for the new word each satisfy every pending claim of the output statement. The
equation at the positions is not part of it, because the new claims give it. -/
def readOutRel : ReadStmt R × B.Data → (Fin (2 ^ (k' + c')) → F) → Prop :=
  fun x m =>
    CandidateRel C' k' A' gword (fun y => y.1.claims) x m ∨
      MultiCandidate C' k' A' gword (fun y => y.1.claims) x

omit [Fintype F] [DecidableEq F] [Fintype ι'] in
/-- **The new word does not depend on the claims.** Replacing the claims of the statement does not
change the word that `gword` reads. The read stage changes only the claims of the statement. -/
def ReadWordCompat : Prop :=
  ∀ (st : ReadStmt R) (cls : List (LinearClaim F (k' + c'))) (o : B.Data),
    gword ({ st with claims := cls }, o) = gword (st, o)

end Relation

/-- **The bad events of the read stage**: none, since the verifier draws no challenge. -/
def readBadEvents : BadEventTree oracleRoles readSpec :=
  .done

/-! ## The state function of the read stage -/

section StateFunction

variable (R : FoldingRound F ι (k' + c')) (dom : ι → F) (C' : EvaluableCode F c' ι') (A' : ℕ)
  (gword : ReadStmt R × B.Data → ι' → Fin (2 ^ k') → F) (C₀ : EvaluableCode F (k' + c') ι) (k : ℕ)
  (M : OracleMap B (wordSlot F ι k).bundle) (vword : ReadStmt R × B.Data → ι → F)

/-- **The terminal condition of `readColumns`.** Let the virtual old word be the old word that `M`
selects, folded by the challenges of the statement (`hvword`), and let the new word not depend on
the claims (`hgword`). If the output witness `w` satisfies `readOutRel` at the output statement,
then it satisfies `readInRel` at the input statement. In the candidate case, the claims of the
input are among the claims of the output, and the new claims of the read columns hold on `w`. By
`EvaluableCode.enc_apply` the new claim at a position says that the encoding of `w` equals the
folded value there, and `hvword` says that this is `vword`. In the other case,
`MultiCandidate.mono` removes the new claims. -/
theorem readColumns_knowledgeTerminal
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p))
    (hgword : ReadWordCompat R gword)
    (x : ReadStmt R × B.Data) (tr : OracleTranscript readSpec) (w : Fin (2 ^ (k' + c')) → F)
    (hout : readOutRel R C' A' gword
      (((readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M x.1).eval x.2 tr).2.1,
        ((readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M x.1).eval x.2 tr).2.2) w) :
    readInRel R C' A' gword C₀ vword x w ∨ readBadEvents.Occurs tr := by
  obtain ⟨⟩ := tr
  rw [eval_readColumns] at hout
  let vals := readValues dom x.1 fun i => M.f x.2 (x.1.positions.get i)
  let cls := x.1.claims ++ readClaims C₀ x.1 vals
  change readOutRel R C' A' gword ({ x.1 with claims := cls }, x.2) w at hout
  simp only [readOutRel, MultiCandidate, CandidateRel, hgword x.1 cls x.2] at hout
  left
  rcases hout with ⟨hw, hcls⟩ | hmulti
  · obtain ⟨hold, hnew⟩ := (allHold_append x.1.claims (readClaims C₀ x.1 vals) w).mp hcls
    refine Or.inl ⟨⟨hw, hold⟩, ?_⟩
    have hvals : vals = x.1.positions.map (vword x) := by
      unfold vals readValues
      simp_rw [← hvword x]
      exact List.ofFn_getElem_eq_map _ _
    rw [hvals, readClaims, ← List.map_prod_left_eq_zip, List.map_map] at hnew
    intro p hp
    exact hnew _ (List.mem_map_of_mem hp)
  · refine Or.inr (MultiCandidate.mono (claims' := fun _ => cls) ?_ hmulti)
    exact fun m hm => ((allHold_append x.1.claims (readClaims C₀ x.1 vals) m).mp hm).1

/-- **The state function of `readColumns`**, from `readInRel` to `readOutRel`: the bad-event state
function with no bad event, whose leaf is the identity. -/
def readColumnsKnowledgeStateFunction
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p))
    (hgword : ReadWordCompat R gword) :
    (oracleVerifier
      (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F) (readInRel R C' A' gword C₀ vword)
      (fun _ _ => readOutRel R C' A' gword) :=
  badEventsKnowledgeStateFunction
    (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M) (readInRel R C' A' gword C₀ vword)
    (readOutRel R C' A' gword) (fun _ => readBadEvents) (fun _ _ w => w)
    fun x tr w _ hout =>
      readColumns_knowledgeTerminal R dom C' A' gword C₀ k M vword hvword hgword x tr w hout

/-- **The extractor of `readColumns` is the identity**: along every transcript it returns the output
witness. -/
theorem readColumnsKnowledgeStateFunction_extractAlong
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p))
    (hgword : ReadWordCompat R gword)
    (x : ReadStmt R × B.Data) (tr : OracleTranscript readSpec) (w : Fin (2 ^ (k' + c')) → F) :
    (readColumnsKnowledgeStateFunction R dom C' A' gword C₀ k M vword hvword hgword).extractAlong
      x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

/-- **The state function of `readColumns` is locally bounded**, with the uniform sampler and error
`0`. The stage draws no challenge. -/
theorem readColumnsKnowledgeStateFunction_locallyBounded
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p))
    (hgword : ReadWordCompat R gword) :
    KnowledgeStateFunction.LocallyBounded
      (readColumnsKnowledgeStateFunction R dom C' A' gword C₀ k M vword hvword hgword)
      ⟨uniformDraw readSpec⟩ (fun _ => 0) :=
  locallyBounded_badEventsKnowledgeStateFunction
    (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M) _ _ (fun _ => readBadEvents) _
    (fun _ => trivial) fun x tr w _ hout =>
      readColumns_knowledgeTerminal R dom C' A' gword C₀ k M vword hvword hgword x tr w hout

/-- **Round-by-round knowledge soundness of `readColumns`**, from `readInRel` to `readOutRel`, with
the uniform sampler and error `0`. The hypothesis `hvword` says that the virtual old word is the
folded old word that the stage reads, and `hgword` that the new word does not depend on the
claims. The stage draws no challenge and the extractor is the identity. The output relation has the
pending claims of the input and the new claims of the read columns. -/
theorem readColumns_rbrKnowledgeSoundness
    (hvword : ∀ (y : ReadStmt R × B.Data) (p : ι),
      vword y p = R.foldList (dom p) y.1.history (M.f y.2 p))
    (hgword : ReadWordCompat R gword) :
    (oracleVerifier
      (readColumns (W := Fin (2 ^ (k' + c')) → F) R dom C₀ k M)).rbrKnowledgeSoundness
      (readInRel R C' A' gword C₀ vword) (fun _ _ => readOutRel R C' A' gword)
      (fun _ => 0) :=
  oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ => readBadEvents)
    (fun _ _ w => w) (fun _ => trivial) fun x tr w _ hout =>
      readColumns_knowledgeTerminal R dom C' A' gword C₀ k M vword hvword hgword x tr w hout

end StateFunction

end Whir
