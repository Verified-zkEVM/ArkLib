/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: the last message as a checked step with a named extractor, an arbitrary
output map and relation, and the composition with the rounds
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Sumcheck.lean
-/
module

public import ArkLib.ProofSystem.Sumcheck.TableFormula

/-!
# The table values at the end of the table Sum-check

The `n` rounds of `Sumcheck.TableFormula.rounds` reduce a claim about the weighted sum of a table
formula to a claim `t = summand(z)` about a final point `z`. The verifier cannot evaluate the
summand, since it never reads the tables. The last message of the Sum-check therefore carries the
tables' values at `z`, and the verifier does the rest.

`T.finalValues` is the last message, as a `Choreo.sendChecked` step. In the words of the protocol
notation it reads

```
-- T.finalValues
protocol
  input (t, (x, z)), oracles o, witness w
  prover sends v : Vector F m := T.values x o w z
  verifier checks "sendChecked" : T.formula x z v = t
  output (x, z, v), oracles o
```

The prover sends the `m` values of its tables at the final point. The verifier checks that the
formula at the point and the values is the running claim `t`, and it outputs the point and the
values as *residual table claims*: the claim that `v` holds the values at `z` of the `m` tables of
the statement `x`. The side condition `side x o w` is part of the residual claim, and the step
passes the oracles and the prover's state on unchanged. The residual claims are the output
relation `TableFormula.relOut`: the values are the tables' values at the point, and the side
condition holds. A later protocol checks the residual claims, for example by evaluation proofs of
committed tables.

The composed protocol `T.sumcheck` is the rounds followed by this step. Its input relation
`TableFormula.relIn` says that the claimed sum is the weighted sum of the summand over the cube.

*Other outputs and invariants.* `T.finalValuesWith out` is the same step with an arbitrary output
map `out`, from the final claim and the values. Its security is stated for an arbitrary output
relation `relOut'` and an invariant `inv` of the rounds (`TableFormula.familyInv`), under one
hypothesis: an output claim in `relOut'` says that the values are the true ones and that the
terminal invariant `inv 0` holds (`TableFormula.final_reflect_inv`). `T.sumcheckWith inv out` is
the rounds of the invariant followed by this step. The step `finalValues` and the protocol
`sumcheck` are the cases of the residual output and of the invariant `side x o w`, and their
statements keep that form.

## Security

The step is perfectly complete (`finalValues_perfectlyComplete`): the honest values pass the check
because the claim is the summand at the point (`TableFormula.mem_rel_zero`), and they are the true
values. The same holds for any output map and output relation that accept the honest output
(`finalValuesWith_perfectlyComplete`). It is knowledge sound at error `0`. Its knowledge state
function `finalValuesKnowledgeStateFunction` is that of `Choreo.sendChecked`. A pair of a point and
values that passes the check and satisfies the output relation puts the input claim in the
relation: the values are the true ones, so the summand at the point is the claim. Its extractor
returns the prover state it is given (`finalValuesKnowledgeStateFunction_extractAlong`).

The composition is perfectly complete (`sumcheck_perfectlyComplete`) and round-by-round knowledge
sound at the error of the rounds, `d / |F|` at each challenge, because the last message has no
challenge (`sumcheck_rbrKnowledgeSoundness`). The named knowledge state function
`sumcheckKnowledgeStateFunction` is that of the rounds followed by that of the last message
(`Choreo.bindKnowledgeStateFunction`). Its extractor returns the prover state
(`sumcheckKnowledgeStateFunction_extractAlong`), so the knowledge statement does not extract an
arbitrary witness. It needs a subsingleton prover state, as the security of the rounds does. The
existential theorem is the corollary of the local bound
(`sumcheckKnowledgeStateFunction_locallyBounded`).

*The final check is necessary.* The last message without the check, `finalValuesUnchecked`, is not
knowledge sound at any error (`final_unchecked_no_security`), under two hypotheses: a claim that
no witness puts in the input relation, and a witness at the same public data that satisfies the
side condition. The prover sends the true values of its tables at the point, whatever the claim, so
the output claim holds, and the false claim has no input witness. Without the second hypothesis the
step can be knowledge sound: if the side condition is always false, no output is valid, and an
always-false knowledge state function meets the conditions at every error. The tests exhibit the
first case on an instance: the unchecked step accepts a false claim.

## Main definitions

* `Sumcheck.TableFormula.Out`: the residual table claims, the statement, the point and the values.
* `Sumcheck.TableFormula.relOut`: the output relation of the last message and the composition.
* `Sumcheck.TableFormula.finalValues`, `Sumcheck.TableFormula.finalValuesUnchecked`: the last
  message, and the last message without the check.
* `Sumcheck.TableFormula.sumcheck`: the rounds followed by the last message.
* `Sumcheck.TableFormula.finalValuesWith`, `Sumcheck.TableFormula.sumcheckWith`: the last message
  with an arbitrary output map, and the rounds of an invariant followed by it.
* `Sumcheck.TableFormula.finalValuesWithKnowledgeStateFunction`,
  `Sumcheck.TableFormula.sumcheckWithKnowledgeStateFunction`: their knowledge state functions.
* `Sumcheck.TableFormula.finalValuesKnowledgeStateFunction`,
  `Sumcheck.TableFormula.sumcheckKnowledgeStateFunction`: the knowledge state functions of the last
  message and of the composition.
* `Sumcheck.TableFormula.tableRbrError`: the round-by-round error of the composition.

## Main statements

* `Sumcheck.TableFormula.finalValuesWith_perfectlyComplete`,
  `Sumcheck.TableFormula.finalValues_perfectlyComplete`,
  `Sumcheck.TableFormula.sumcheck_perfectlyComplete`: completeness of the last message with an
  output map, of the last message and of the composition.
* `Sumcheck.TableFormula.finalValuesKnowledgeStateFunction_extractAlong`,
  `Sumcheck.TableFormula.sumcheckKnowledgeStateFunction_extractAlong`: the extractors keep the
  prover state.
* `Sumcheck.TableFormula.sumcheckKnowledgeStateFunction_locallyBounded`,
  `Sumcheck.TableFormula.sumcheck_rbrKnowledgeSoundness`: the composition is round-by-round
  knowledge sound at `d / |F|` for each challenge.
* `Sumcheck.TableFormula.final_reflect_inv`: a passing message with a valid output puts the input
  claim in the relation of the rounds with no variable left.
* `Sumcheck.TableFormula.finalValuesWith_rbrKnowledgeSoundness`,
  `Sumcheck.TableFormula.sumcheckWith_rbrKnowledgeSoundness`: knowledge soundness for an invariant,
  an output map and an output relation.
* `Sumcheck.TableFormula.final_unchecked_no_security`: without the check, the last message is not
  knowledge sound at any error, for a claim with no input witness and a witness that satisfies the
  side condition at the same public data.

## Implementation notes

* **The residual claims are not checked here.** The step outputs the point and the values, and
  does not evaluate a table. The output relation is the claim that they are the true values of
  the tables of the statement.
* **The generalization of `Spartan.rowValues`.** The row-values step of Spartan
  (`Spartan/RowValues.lean`) is the case of three tables, each a constant row polynomial, with
  no private prover state. This step takes any number of tables, any formula, and a prover state.

## References

* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan]
* The leanVM final values of the Sum-check of a virtual polynomial, the source of the last
  message and of the check that cannot be dropped.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CompPoly Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### The residual claims and the protocol specs -/

/-- **The protocol spec of the last message**: the prover sends the `m` table values. The verifier
sends nothing. -/
abbrev valuesProtocolSpec (F : Type) (m : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message (Vector F m) fun _ => OracleProtocolSpec.done

/-- **The protocol spec of the table Sum-check**: the `n` rounds with the codec `C`, then the last
message. -/
abbrev tableProtocolSpec {F : Type} [Field F] {d : ℕ} (C : Codec F d) (n m : ℕ) :
    OracleProtocolSpec :=
  FreeM.append (C.sumcheckProtocolSpec n) fun _ => valuesProtocolSpec F m

namespace TableFormula

/-- **The residual table claims**: the public statement, the final point and one value for each
table. -/
abbrev Out (F X : Type) (n m : ℕ) : Type := X × (Vector F n × Vector F m)

variable {F : Type} [Field F] {X : Type} {In : OracleBundle} {W : Type} {n m : ℕ}
  (T : TableFormula F X In W n m) (side : X → In.Data → W → Prop)

/-- **The output relation**: each value is its table's extension at the point, and the side
condition holds. These are the residual claims that a later protocol checks. -/
def relOut : Set ((Out F X n m × In.Data) × W) :=
  {p | T.values p.1.1.1 p.1.2 p.2 p.1.1.2.1 = p.1.1.2.2 ∧ side p.1.1.1 p.1.2 p.2}

/-! ### The last message -/

variable [DecidableEq F]

/-- **The last message with an output map.** On the final claim `s = (t, (x, z))`, the prover
sends the vector of the `m` values of its tables at `z`. The verifier checks that the formula at
`z` and the values is `t`, and outputs `out s v`. The oracles and the prover's state pass
through. -/
def finalValuesWith {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out') :
    Choreo.OracleScript (F × (X × Vector F n)) In Out' In (valuesProtocolSpec F m) W W :=
  protocol
    input s
    run Choreo.sendChecked (Vector F m) (fun s o w => T.values s.2.1 o w s.2.2)
      (fun s v => decide (T.formula s.2.1 s.2.2 v = s.1)) out

/-- **The last message of the table Sum-check.** On the final claim `(t, (x, z))`, the prover sends
the vector of the `m` values of its tables at `z`. The verifier checks that the formula at `z` and
the values is `t`, and outputs `(x, z, v)`. The oracles and the prover's state pass through. It is
`finalValuesWith` with the residual output. -/
def finalValues : Choreo.OracleScript (F × (X × Vector F n)) In (Out F X n m) In
    (valuesProtocolSpec F m) W W :=
  T.finalValuesWith fun s v => (s.2.1, s.2.2, v)

omit [DecidableEq F] in
/-- **The last message without the check.** The prover sends the values of its tables at the point,
and the verifier outputs the point and the values, whatever the claim. -/
def finalValuesUnchecked : Choreo.OracleScript (F × (X × Vector F n)) In (Out F X n m) In
    (valuesProtocolSpec F m) W W :=
  protocol
    input (_, (x, z)), oracles o, witness w
    prover sends v : Vector F m := T.values x o w z
    output (x, z, v), oracles o

/-- On the message `v`, the last message with an output map makes the one check
`T.formula x z v = t` and outputs `out (t, (x, z)) v` with the input oracle data. -/
theorem eval_finalValuesWith {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')
    (t : F) (x : X) (z : Vector F n) (o : In.Data) (v : Vector F m) :
    (T.finalValuesWith out (t, (x, z))).eval o ⟨v, ⟨⟩⟩ =
      ([⟨"sendChecked", decide (T.formula x z v = t)⟩], out (t, (x, z)) v, o) :=
  rfl

/-- On the message `v`, the last message makes the one check `T.formula x z v = t` and outputs
`(x, z, v)` with the input oracle data. -/
theorem eval_finalValues (t : F) (x : X) (z : Vector F n) (o : In.Data) (v : Vector F m) :
    (T.finalValues (t, (x, z))).eval o ⟨v, ⟨⟩⟩ =
      ([⟨"sendChecked", decide (T.formula x z v = t)⟩], (x, z, v), o) :=
  rfl

omit [DecidableEq F] in
/-- On the message `v`, the last message without the check makes no check and outputs `(x, z, v)`
with the input oracle data. -/
theorem eval_finalValuesUnchecked (t : F) (x : X) (z : Vector F n) (o : In.Data) (v : Vector F m) :
    (T.finalValuesUnchecked (t, (x, z))).eval o ⟨v, ⟨⟩⟩ = ([], (x, z, v), o) :=
  rfl

/-- **The values at the final point and the family.** The relation of the family after the last
round holds exactly when the side condition holds and the claim is the formula at the point and
the true values (`TableFormula.mem_rel_zero`). The honest values pass the check on such a
claim. -/
theorem formula_values_eq_of_mem_rel_zero (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F) (t : F) (x : X) (z : Vector F n) (o : In.Data) (w : W)
    (h : (((t, (x, z)), o), w) ∈ (T.family ord wt ν side).rel 0) :
    T.formula x z (T.values x o w z) = t := by
  exact ((T.mem_rel_zero ord wt ν side _).mp h).2.symm

/-- **Perfect completeness of the last message with an output map.** Suppose that the terminal
invariant `inv 0` implies that the honest output, the output map applied to the true values of the
tables at the point, is in the output relation `R`. Then from a claim in the relation of the family
of `inv` after the last round, the honest values pass the check, and the output claim is in `R`. -/
theorem finalValuesWith_perfectlyComplete (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F) (inv : (k : ℕ) → X × Vector F n → In.Data → W → Prop)
    {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')
    (R : Set ((Out' × In.Data) × W))
    (h : ∀ s o w, inv 0 s.2 o w → ((out s (T.values s.2.1 o w s.2.2), o), w) ∈ R) :
    Choreo.PerfectlyComplete (T.finalValuesWith out) ((T.familyInv ord wt ν inv).rel 0) R := by
  unfold finalValuesWith
  dsimp only
  apply Choreo.sendChecked_perfectlyComplete
  intro s o w hs
  obtain ⟨hinv, hsum⟩ := (T.mem_rel_zero_inv ord wt ν inv _).mp hs
  exact ⟨decide_eq_true hsum.symm, h s o w hinv⟩

/-- **Perfect completeness of the last message.** From a claim in the relation of the family after
the last round, the honest values pass the check, and the output claim is in the output
relation. -/
theorem finalValues_perfectlyComplete (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F) :
    Choreo.PerfectlyComplete T.finalValues ((T.family ord wt ν side).rel 0) (T.relOut side) :=
  T.finalValuesWith_perfectlyComplete ord wt ν (fun _ s o w => side s.1 o w) _ (T.relOut side)
    fun _ _ _ h => ⟨rfl, h⟩

/-- **The knowledge state function of the last message**, from `Choreo.sendChecked`. A message that
passes the check, with the output claim in the output relation at the state `w`, puts the input
claim in the relation of the family after the last round, at the same state. The extractor keeps
the state. -/
def finalValuesKnowledgeStateFunction (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F) :
    (Choreo.oracleVerifier T.finalValues).KnowledgeStateFunction
      (fun c (w : W) => (c, w) ∈ (T.family ord wt ν side).rel 0)
      (fun _ _ o (w : W) => (o, w) ∈ T.relOut side) := by
  unfold finalValues finalValuesWith
  dsimp only
  exact Choreo.sendCheckedKnowledgeStateFunction fun s o w v hc hout => by
    apply (T.mem_rel_zero ord wt ν side _).mpr
    refine ⟨hout.2, ?_⟩
    change s.1 = T.formula s.2.1 s.2.2 (T.values s.2.1 o w s.2.2)
    have hv : T.values s.2.1 o w s.2.2 = v := hout.1
    rw [hv]
    exact (of_decide_eq_true hc).symm

/-! #### Any invariant and any output -/

/-- **A passing message with a valid output puts the input claim in the relation.** Suppose that
every output claim in `relOut'` says that the values are the true values of the tables at the
point, and that the terminal invariant `inv 0` holds. Then a message that passes the check, with an
output claim in `relOut'`, puts the input claim in the relation of the family of `inv` with no
variable left, at the same state. The check says that the claim is the formula at the point and the
values, and the values are the true ones. -/
theorem final_reflect_inv (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F) (inv : (k : ℕ) → X × Vector F n → In.Data → W → Prop)
    {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')
    (relOut' : Set ((Out' × In.Data) × W))
    (h : ∀ s o w v, ((out s v, o), w) ∈ relOut' →
      T.values s.2.1 o w s.2.2 = v ∧ inv 0 s.2 o w)
    (s : F × (X × Vector F n)) (o : In.Data) (w : W) (v : Vector F m)
    (hc : decide (T.formula s.2.1 s.2.2 v = s.1) = true) (hout : ((out s v, o), w) ∈ relOut') :
    ((s, o), w) ∈ (T.familyInv ord wt ν inv).rel 0 := by
  obtain ⟨hv, hinv⟩ := h s o w v hout
  refine (T.mem_rel_zero_inv ord wt ν inv _).mpr ⟨hinv, ?_⟩
  change s.1 = T.formula s.2.1 s.2.2 (T.values s.2.1 o w s.2.2)
  rw [hv]
  exact (of_decide_eq_true hc).symm

/-- **The knowledge state function of the last message with an output map.** A message that passes
the check, with an output claim in `relOut'` at the state `w`, puts the input claim in the relation
of the family of `inv` with no variable left, at the same state (`final_reflect_inv`). The extractor
keeps the state. -/
def finalValuesWithKnowledgeStateFunction (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F) (inv : (k : ℕ) → X × Vector F n → In.Data → W → Prop)
    {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')
    (relOut' : Set ((Out' × In.Data) × W))
    (h : ∀ s o w v, ((out s v, o), w) ∈ relOut' →
      T.values s.2.1 o w s.2.2 = v ∧ inv 0 s.2 o w) :
    (Choreo.oracleVerifier (T.finalValuesWith out)).KnowledgeStateFunction
      (fun c (w : W) => (c, w) ∈ (T.familyInv ord wt ν inv).rel 0)
      (fun _ _ o (w : W) => (o, w) ∈ relOut') := by
  unfold finalValuesWith
  dsimp only
  exact Choreo.sendCheckedKnowledgeStateFunction fun s o w v hc hout =>
    T.final_reflect_inv ord wt ν inv out relOut' h s o w v hc hout

/-- **The extractor of the last message with an output map keeps the prover state.** -/
theorem finalValuesWithKnowledgeStateFunction_extractAlong (ord : BindOrder)
    (wt : CoordWeights F X n) {d : ℕ} (ν : Fin (d + 1) → F)
    (inv : (k : ℕ) → X × Vector F n → In.Data → W → Prop)
    {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')
    (relOut' : Set ((Out' × In.Data) × W))
    (h : ∀ s o w v, ((out s v, o), w) ∈ relOut' →
      T.values s.2.1 o w s.2.2 = v ∧ inv 0 s.2 o w)
    (stmt : (F × (X × Vector F n)) × In.Data) (tr : OracleTranscript (valuesProtocolSpec F m))
    (w : W) :
    (T.finalValuesWithKnowledgeStateFunction ord wt ν inv out relOut' h).extractAlong stmt tr w =
      some w := by
  obtain ⟨_, ⟨⟩⟩ := tr
  rfl

/-- **The knowledge state function of the last message with an output map is locally bounded** at
error `0` for every sampler and every error: the protocol has no challenge. -/
theorem finalValuesWithKnowledgeStateFunction_locallyBounded (ord : BindOrder)
    (wt : CoordWeights F X n) {d : ℕ} (ν : Fin (d + 1) → F)
    (inv : (k : ℕ) → X × Vector F n → In.Data → W → Prop)
    {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')
    (relOut' : Set ((Out' × In.Data) × W))
    (h : ∀ s o w v, ((out s v, o), w) ∈ relOut' →
      T.values s.2.1 o w s.2.2 = v ∧ inv 0 s.2 o w)
    (draw : QueryImpl (challengeSpec oracleRoles (valuesProtocolSpec F m)) ProbComp)
    (ε : ChallengeNode oracleRoles (valuesProtocolSpec F m) → ℝ≥0∞) :
    (T.finalValuesWithKnowledgeStateFunction ord wt ν inv out relOut' h).LocallyBoundedOfNodes
      draw ε := by
  dsimp only [finalValuesWithKnowledgeStateFunction, finalValuesWith, id]
  exact Choreo.sendCheckedKnowledgeStateFunction_locallyBounded _ draw ε

/-- **The last message with an output map is knowledge sound at error `0`**, for every invariant,
output map and output relation that satisfy the hypothesis of `final_reflect_inv`. -/
theorem finalValuesWith_rbrKnowledgeSoundness (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F) (inv : (k : ℕ) → X × Vector F n → In.Data → W → Prop)
    {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')
    (relOut' : Set ((Out' × In.Data) × W))
    (h : ∀ s o w v, ((out s v, o), w) ∈ relOut' →
      T.values s.2.1 o w s.2.2 = v ∧ inv 0 s.2 o w)
    (draw : QueryImpl (challengeSpec oracleRoles (valuesProtocolSpec F m)) ProbComp)
    (ε : ChallengeNode oracleRoles (valuesProtocolSpec F m) → ℝ≥0∞) :
    (Choreo.oracleVerifier (T.finalValuesWith out)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ (T.familyInv ord wt ν inv).rel 0)
      (fun _ _ o (w : W) => (o, w) ∈ relOut') draw ε :=
  (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨T.finalValuesWithKnowledgeStateFunction ord wt ν inv out relOut' h,
      T.finalValuesWithKnowledgeStateFunction_locallyBounded ord wt ν inv out relOut' h draw ε⟩

/-! #### Residual table claims -/

/-- **The extractor of the last message keeps the prover state.** Along every transcript, the
knowledge state function of the last message extracts the output state `w` as the input state
`w`. -/
theorem finalValuesKnowledgeStateFunction_extractAlong (ord : BindOrder) (wt : CoordWeights F X n)
    {d : ℕ} (ν : Fin (d + 1) → F) (stmt : (F × (X × Vector F n)) × In.Data)
    (tr : OracleTranscript (valuesProtocolSpec F m)) (w : W) :
    (T.finalValuesKnowledgeStateFunction side ord wt ν).extractAlong stmt tr w = some w := by
  exact T.finalValuesWithKnowledgeStateFunction_extractAlong ord wt ν
    (fun _ s o w => side s.1 o w) (fun s v => (s.2.1, s.2.2, v)) (T.relOut side)
    (fun _ _ _ _ h => h) stmt tr w

/-- **The last message is knowledge sound at error `0`.** It has no challenge, so its knowledge
state function is locally bounded for every sampler and every error. -/
theorem finalValues_rbrKnowledgeSoundness (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F)
    (draw : QueryImpl (challengeSpec oracleRoles (valuesProtocolSpec F m)) ProbComp)
    (ε : ChallengeNode oracleRoles (valuesProtocolSpec F m) → ℝ≥0∞) :
    (Choreo.oracleVerifier T.finalValues).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ (T.family ord wt ν side).rel 0)
      (fun _ _ o (w : W) => (o, w) ∈ T.relOut side) draw ε := by
  exact T.finalValuesWith_rbrKnowledgeSoundness ord wt ν (fun _ s o w => side s.1 o w)
    (fun s v => (s.2.1, s.2.2, v)) (T.relOut side) (fun _ _ _ _ h => h) draw ε

/-- **Without the final check, the last message has no security at any error.** Suppose that the
claim `(t, (x, z))` is false: no prover state puts it in the relation of the family after the last
round. Suppose also that some prover state satisfies the side condition. The unchecked step still
accepts the claim with the true values of that state's tables, and its output claim is in the
output relation. So the unchecked step is not round-by-round knowledge sound, for any sampler and
any error. -/
theorem final_unchecked_no_security (ord : BindOrder) (wt : CoordWeights F X n) {d : ℕ}
    (ν : Fin (d + 1) → F)
    {draw : QueryImpl (challengeSpec oracleRoles (valuesProtocolSpec F m)) ProbComp}
    {ε : ChallengeNode oracleRoles (valuesProtocolSpec F m) → ℝ≥0∞}
    (t : F) (x : X) (z : Vector F n) (o : In.Data)
    (hfalse : ∀ w, (((t, (x, z)), o), w) ∉ (T.family ord wt ν side).rel 0)
    (w₀ : W) (hside : side x o w₀) :
    ¬ (Choreo.oracleVerifier T.finalValuesUnchecked).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ (T.family ord wt ν side).rel 0)
      (fun _ _ o (w : W) => (o, w) ∈ T.relOut side) draw ε := by
  refine OracleVerifier.not_rbrKnowledgeSoundnessOfNodes_of_noChallenge
    ((t, x, z), o) hfalse ⟨T.values x o w₀ z, ⟨⟩⟩ w₀ ?_ rfl
  rw [Choreo.oracleVerifier_validAcceptance_iff, eval_finalValuesUnchecked]
  exact ⟨by simp, rfl, hside⟩

end TableFormula

/-! ### The composition -/

namespace TableFormula

variable {F : Type} [Field F] [DecidableEq F] {X : Type} {In : OracleBundle} {W : Type}
  {n m d : ℕ} (T : TableFormula F X In W n m) (ord : BindOrder) (wt : CoordWeights F X n)
  (ν : Fin (d + 1) → F) (side : X → In.Data → W → Prop) (C : Codec F d)

/-- **The table Sum-check**: the `n` rounds with the codec `C`, then the last message. On a claim
about the weighted sum with `n` variables left, it outputs the residual table claims. -/
def sumcheck : Choreo.OracleScript (F × (X × Vector F n)) In (Out F X n m) In
    (tableProtocolSpec C n m) W W :=
  protocol
    input c
    run T.rounds ord wt ν side C
    run T.finalValues

/-- `sumcheck` is the rounds bound to the last message, by definition. -/
theorem sumcheck_eq_bind :
    T.sumcheck ord wt ν side C =
      fun c => (T.rounds ord wt ν side C c).bind T.finalValues := by
  rfl

/-- **Perfect completeness of the table Sum-check**, for every prover state: from a claim that the
sum is the weighted sum of the summand, with the side condition, the honest prover makes the
verifier accept, and the residual claims hold. It needs the summand of degree at most `d` in each
coordinate, distinct nodes, and a codec that is lawful for the Boolean rule of every round. It
composes `rounds_perfectlyComplete` and `finalValues_perfectlyComplete`. -/
theorem sumcheck_perfectlyComplete (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν)
    (hC : ∀ k < n, ∀ x, C.Lawful ((T.family ord wt ν side).domain k x).toRule) :
    Choreo.PerfectlyComplete (T.sumcheck ord wt ν side C) (T.relIn wt side) (T.relOut side) := by
  exact (T.rounds_perfectlyComplete ord wt ν side C hV hν hC).bind
    (T.finalValues_perfectlyComplete side ord wt ν)

/-- **Completeness of the table Sum-check as an oracle reduction**, with error `0` for every
challenge oracle. -/
theorem sumcheck_completeness (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν)
    (hC : ∀ k < n, ∀ x, C.Lawful ((T.family ord wt ν side).domain k x).toRule)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (tableProtocolSpec C n m))) :
    (Choreo.oracleReduction (T.sumcheck ord wt ν side C)).completeness oracle
      (T.relIn wt side) (T.relOut side) 0 := by
  exact (T.sumcheck_perfectlyComplete ord wt ν side C hV hν hC).completeness oracle

variable [Fintype F]

omit [DecidableEq F] in
/-- **The round-by-round error of the table Sum-check**: the error `C.sumcheckRbrError n` of the
rounds, `d / |F|` at the challenge of every round. The last message has no challenge. It is
noncomputable only because the error is a real number. -/
noncomputable def tableRbrError :
    ChallengeNode oracleRoles (tableProtocolSpec C n m) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (C.sumcheckProtocolSpec n)
    (fun _ => valuesProtocolSpec F m) (C.sumcheckRbrError n) fun _ _ => 0

omit [DecidableEq F] in
/-- The round-by-round error of the table Sum-check is at most `d / |F|` at every challenge. -/
theorem tableRbrError_le (c : ChallengeNode oracleRoles (tableProtocolSpec C n m)) :
    tableRbrError C c ≤ (((d : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  exact combineDraw_le oracleRoles (C.sumcheckProtocolSpec n) (fun _ => valuesProtocolSpec F m)
    (C.sumcheckRbrError n) (fun _ _ => 0) (C.sumcheckRbrError_le n) (fun _ _ => bot_le) c

omit [DecidableEq F] in
/-- **The error along a path of the table Sum-check.** The errors along every path sum to at most
`n * d / |F|`: those of the rounds do, and the last message has no challenges. -/
theorem sum_challengeNodesOn_tableRbrError_le (path : Path (tableProtocolSpec C n m)) :
    ∑ c ∈ challengeNodesOn oracleRoles (tableProtocolSpec C n m) path, tableRbrError C c ≤
      (n : ℝ≥0∞) * (((d : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  rw [tableRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, add_zero]
  exact C.sum_challengeNodesOn_sumcheckRbrError_le n _

variable [SampleableType F]

/-- **The knowledge state function of the table Sum-check**: that of the rounds
(`roundsKnowledgeStateFunction`) followed by that of the last message
(`finalValuesKnowledgeStateFunction`), by `Choreo.bindKnowledgeStateFunction`. It runs from the
relation of the family with `n` variables left, which is the input relation (`rel_n`), to the
output relation. -/
def sumcheckKnowledgeStateFunction :
    (Choreo.oracleVerifier (T.sumcheck ord wt ν side C)).KnowledgeStateFunction
      (W := fun _ _ => W) (fun c (w : W) => (c, w) ∈ (T.family ord wt ν side).rel n)
      (fun _ _ o (w : W) => (o, w) ∈ T.relOut side) := by
  exact Choreo.bindKnowledgeStateFunction (T.rounds ord wt ν side C) T.finalValues
    (T.roundsKnowledgeStateFunction ord wt ν side C)
    (T.finalValuesKnowledgeStateFunction side ord wt ν)

end TableFormula

/-! ### The composition for an invariant and an output map -/

namespace TableFormula

variable {F : Type} [Field F] [DecidableEq F] {X : Type} {In : OracleBundle} {W : Type}
  {n m d : ℕ} (T : TableFormula F X In W n m) (ord : BindOrder) (wt : CoordWeights F X n)
  (ν : Fin (d + 1) → F) (inv : (k : ℕ) → X × Vector F n → In.Data → W → Prop) (C : Codec F d)
  {Out' : Type} (out : F × (X × Vector F n) → Vector F m → Out')

/-- **The table Sum-check for an invariant and an output map**: the `n` rounds of the invariant
with the codec `C`, then the last message with the output map `out`. -/
def sumcheckWith : Choreo.OracleScript (F × (X × Vector F n)) In Out' In
    (tableProtocolSpec C n m) W W :=
  protocol
    input c
    run T.roundsInv ord wt ν inv C
    run T.finalValuesWith out

/-- `sumcheckWith` is the rounds of the invariant bound to the last message, by definition. -/
theorem sumcheckWith_eq_bind :
    T.sumcheckWith ord wt ν inv C out =
      fun c => (T.roundsInv ord wt ν inv C c).bind (T.finalValuesWith out) :=
  rfl

variable [Fintype F]

variable [SampleableType F] (relOut' : Set ((Out' × In.Data) × W))
  (hreflect : ∀ s o w v, ((out s v, o), w) ∈ relOut' →
    T.values s.2.1 o w s.2.2 = v ∧ inv 0 s.2 o w)

include hreflect

/-- **The knowledge state function of the table Sum-check for an invariant and an output map**:
that of the rounds of the invariant followed by that of the last message, by
`Choreo.bindKnowledgeStateFunction`. -/
def sumcheckWithKnowledgeStateFunction :
    (Choreo.oracleVerifier (T.sumcheckWith ord wt ν inv C out)).KnowledgeStateFunction
      (W := fun _ _ => W) (fun c (w : W) => (c, w) ∈ (T.familyInv ord wt ν inv).rel n)
      (fun _ _ o (w : W) => (o, w) ∈ relOut') :=
  Choreo.bindKnowledgeStateFunction (T.roundsInv ord wt ν inv C) (T.finalValuesWith out)
    (T.roundsInvKnowledgeStateFunction ord wt ν inv C)
    (T.finalValuesWithKnowledgeStateFunction ord wt ν inv out relOut' hreflect)

omit [Fintype F] in
/-- **The extractor of the table Sum-check for an invariant keeps the prover state.** It is the
extractor of the rounds composed with that of the last message
(`Choreo.bindKnowledgeStateFunction_extractAlong`), and both keep the state. -/
theorem sumcheckWithKnowledgeStateFunction_extractAlong
    (stmt : (F × (X × Vector F n)) × In.Data)
    (tr : OracleTranscript (tableProtocolSpec C n m)) (w : W) :
    (T.sumcheckWithKnowledgeStateFunction ord wt ν inv C out relOut' hreflect).extractAlong
      stmt tr w = some w := by
  unfold sumcheckWithKnowledgeStateFunction
  rw [← Generic.Transcript.append_split (C.sumcheckProtocolSpec n)
    (fun _ => valuesProtocolSpec F m) tr]
  erw [Choreo.bindKnowledgeStateFunction_extractAlong,
    finalValuesWithKnowledgeStateFunction_extractAlong, Option.bind_some,
    roundsInvKnowledgeStateFunction_extractAlong]

variable [Subsingleton W]

/-- **The knowledge state function of the table Sum-check for an invariant is locally bounded** at
the error `tableRbrError C`, when the invariant is sound. -/
theorem sumcheckWithKnowledgeStateFunction_locallyBounded
    (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d) (hν : Function.Injective ν)
    (hsound : (T.familyInv ord wt ν inv).Sound n) :
    (T.sumcheckWithKnowledgeStateFunction ord wt ν inv C out relOut'
      hreflect).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw (tableProtocolSpec C n m)⟩ (tableRbrError C) := by
  have hlast :
      (T.finalValuesWithKnowledgeStateFunction ord wt ν inv out relOut' hreflect
        ).LocallyBoundedOfNodes ⟨Choreo.uniformDraw (valuesProtocolSpec F m)⟩ (fun _ => 0) :=
    T.finalValuesWithKnowledgeStateFunction_locallyBounded ord wt ν inv out relOut' hreflect _ _
  rw [show Choreo.uniformDraw (tableProtocolSpec C n m) = _ from
    Choreo.uniformDraw_append (C.sumcheckProtocolSpec n) (fun _ => valuesProtocolSpec F m)]
  exact Choreo.locallyBoundedOfNodes_bindKnowledgeStateFunction
    (T.roundsInv ord wt ν inv C) (T.finalValuesWith out)
    (T.roundsInvKnowledgeStateFunction_locallyBounded ord wt ν inv C hV hν hsound) hlast

/-- **Round-by-round knowledge soundness of the table Sum-check for an invariant and an output
map**, at the error `tableRbrError C`, when the invariant is sound and an output claim in `relOut'`
says that the values are true and that the terminal invariant holds. It is the existential
corollary of `sumcheckWithKnowledgeStateFunction_locallyBounded` and `mem_rel_n_inv`. -/
theorem sumcheckWith_rbrKnowledgeSoundness (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν) (hsound : (T.familyInv ord wt ν inv).Sound n) :
    (Choreo.oracleVerifier (T.sumcheckWith ord wt ν inv C out)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ T.relInInv wt inv)
      (fun _ _ o (w : W) => (o, w) ∈ relOut')
      ⟨Choreo.uniformDraw (tableProtocolSpec C n m)⟩ (tableRbrError C) := by
  have hrel : (T.familyInv ord wt ν inv).rel n = T.relInInv wt inv :=
    Set.ext (T.mem_rel_n_inv ord wt ν inv)
  rw [← hrel]
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨T.sumcheckWithKnowledgeStateFunction ord wt ν inv C out relOut' hreflect,
      T.sumcheckWithKnowledgeStateFunction_locallyBounded ord wt ν inv C out relOut' hreflect
        hV hν hsound⟩

end TableFormula

/-! ### Knowledge soundness for residual table claims -/

namespace TableFormula

variable {F : Type} [Field F] [DecidableEq F] {X : Type} {In : OracleBundle} {W : Type}
  {n m d : ℕ} (T : TableFormula F X In W n m) (ord : BindOrder) (wt : CoordWeights F X n)
  (ν : Fin (d + 1) → F) (side : X → In.Data → W → Prop) (C : Codec F d)
  [Fintype F] [SampleableType F]

omit [Fintype F] in
/-- **The extractor of the table Sum-check keeps the prover state.** Along every transcript, the
knowledge state function of the composition extracts the output state `w` as the input state `w`.
It is the extractor of the rounds composed with that of the last message
(`Choreo.bindKnowledgeStateFunction_extractAlong`), and both keep the state. With tables read from
the state, this is the read-back of the tables. -/
theorem sumcheckKnowledgeStateFunction_extractAlong (stmt : (F × (X × Vector F n)) × In.Data)
    (tr : OracleTranscript (tableProtocolSpec C n m)) (w : W) :
    (T.sumcheckKnowledgeStateFunction ord wt ν side C).extractAlong stmt tr w = some w := by
  exact T.sumcheckWithKnowledgeStateFunction_extractAlong ord wt ν
    (fun _ s o w => side s.1 o w) C (fun s v => (s.2.1, s.2.2, v)) (T.relOut side)
    (fun _ _ _ _ h => h) stmt tr w

variable [Subsingleton W]

/-- **The knowledge state function of the table Sum-check is locally bounded** at the error
`tableRbrError C`, at most `d / |F|` at every challenge. -/
theorem sumcheckKnowledgeStateFunction_locallyBounded
    (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d) (hν : Function.Injective ν) :
    (T.sumcheckKnowledgeStateFunction ord wt ν side C).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw (tableProtocolSpec C n m)⟩ (tableRbrError C) := by
  exact T.sumcheckWithKnowledgeStateFunction_locallyBounded ord wt ν
    (fun _ s o w => side s.1 o w) C (fun s v => (s.2.1, s.2.2, v)) (T.relOut side)
    (fun _ _ _ _ h => h) hV hν (T.family_sound ord wt ν side)

/-- **Round-by-round knowledge soundness of the table Sum-check**, at the error `tableRbrError C`,
at most `d / |F|` at every challenge and at most `n * d / |F|` along every path
(`sum_challengeNodesOn_tableRbrError_le`). From a prover state whose tables have the claimed
weighted sum, the extractor of `sumcheckKnowledgeStateFunction` returns that state. This is the
existential corollary of `sumcheckKnowledgeStateFunction_locallyBounded` and `rel_n`. -/
theorem sumcheck_rbrKnowledgeSoundness (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν) :
    (Choreo.oracleVerifier (T.sumcheck ord wt ν side C)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ T.relIn wt side)
      (fun _ _ o (w : W) => (o, w) ∈ T.relOut side)
      ⟨Choreo.uniformDraw (tableProtocolSpec C n m)⟩ (tableRbrError C) := by
  rw [← T.rel_n ord wt ν side]
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨T.sumcheckKnowledgeStateFunction ord wt ν side C,
      T.sumcheckKnowledgeStateFunction_locallyBounded ord wt ν side C hV hν⟩

end TableFormula

end Sumcheck
