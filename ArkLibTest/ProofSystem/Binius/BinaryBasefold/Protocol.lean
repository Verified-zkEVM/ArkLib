/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Binius.BinaryBasefold.Bridge
import ArkLib.ProofSystem.Binius.BinaryBasefold.BridgeQuery
import ArkLib.ProofSystem.Binius.BinaryBasefold.Completeness
import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge
import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Blocks
import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Commit
import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.FinalValue
import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Query
import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.SumcheckRound
import ArkLib.ProofSystem.Binius.BinaryBasefold.BlockSoundness
import ArkLib.Interactive.Choreo.Draw
import ArkLib.ToCompPoly.Multivariate.Eq
import CompPoly.Fields.Binary.Tower.Fast

/-!
# Executable tests for Binary Basefold as a protocol block

These checks run Binary Basefold ([DP24], Construction 4.12), as the block
`Binius.BinaryBasefold.basefold`, over the binary tower field `GF(2^8)` (CompPoly's `BT8`).
The basis is `β_k = 2^k`, the bit `k`, with `β₀ = 1`. Numbered references are to the May 2026
revision of [DP24] (ePrint 2024/504).

1. `basefold_completeness`, `commitBlock_rbrSoundness`, the main statements of the bridge to
   the legacy domains (`Bridge`, `BridgeQuery`), the lemma that the relation before
   round `0` of block `0` is the input relation of knowledge soundness,
   `sumcheckRound_rbrKnowledgeSoundness`, `commitTail_rbrKnowledgeSoundness`,
   `finalTail_rbrKnowledgeSoundness`, `commitBlock_rbrKnowledgeSoundness`,
   `finalBlock_rbrKnowledgeSoundness`, `repeatUp_commitBlock_rbrKnowledgeSoundness`,
   `closingSteps_rbrKnowledgeSoundness`, `sum_challengeNodesOn_basefoldKnowledgeError_le` and
   `basefold_rbrKnowledgeSoundness` depend only on the standard axioms.
2. **The algebra.** The hypothesis `Wⱼ(βⱼ) ≠ 0` of completeness holds for `j < 7`. The map `q⁽ⁱ⁾`
   drops the coordinate `i` (Lemma 4.2). Folding `f⁽¹⁾` gives `f⁽²⁾` on every point of `S⁽²⁾`
   (Lemma 4.14). After all `ℓ` challenges the honest word is the constant `t(r')`.
3. **Runs.** There are two instances: `ϑ = 1` with three blocks (`ℓ = 3`) and `ϑ = 2` with two
   blocks (`ℓ = 4`), both with rate `R = 1` and `γ = 2` query repetitions. The challenges come from
   the uniform samplers of the protocol (`Choreo.uniformDraw`) on deterministic coins that vary
   from draw to draw. The prover of the oracle reduction runs against its verifier.
   - The honest prover makes the verifier accept the true claim `s = t(r)`.
   - The verifier rejects a false claim.
   - It rejects a committed word `f⁽⁰⁾` that differs from the encoding of `t` by `1` at every
     point. The rounds do not read `f⁽⁰⁾`, and the query phase rejects.
4. **A wrong `c`.** The script `wrongBasefold` has the text of `basefold`, except that its last
   block sends `c + 1`. The verifier of `basefold` rejects the prover of `wrongBasefold` with
   `γ = 2` and with `γ = 0`. With `γ = 0` the query phase makes no checks, and the check
   `s_ℓ = eq̃(r, r') · c` alone rejects. The honest prover passes with `γ = 0`. `Choreo.eval` of
   the closing steps shows the one failed check `"claim"`.
5. **The query phase alone**, run by `VerifierComp.eval` on the honest words and two query points
   that differ at `v₄`. It accepts the honest `c` and words and rejects a wrong `c`. A change of
   `f⁽²⁾` at the second point fails both checks of the second repetition and passes both checks
   of the first. The interpreter agrees with `queryChecks` (`eval_queryPhase`). A change of `f⁽⁰⁾`
   at a point that no query reads goes unnoticed.
6. **The expansion.** `basefold` is definitionally equal to the nested `Choreo.repeatUp` of its
   blocks and rounds, in front of the last block and the closing steps (checked by `rfl`).

The whole file elaborates in about ten seconds.
-/

/--
info: 'Binius.BinaryBasefold.basefold_completeness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.basefold_completeness

/--
info: 'Binius.BinaryBasefold.commitBlock_rbrSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.commitBlock_rbrSoundness

/--
info: 'Binius.BinaryBasefold.sDomainFinEquiv_sDomainPoint_prependZeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.sDomainFinEquiv_sDomainPoint_prependZeros

/--
info: 'Binius.BinaryBasefold.encode_eq_polyToOracleFunc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.encode_eq_polyToOracleFunc

/--
info: 'Binius.BinaryBasefold.all_queryChecks_iff_iteratedFold' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.all_queryChecks_iff_iteratedFold

/--
info: 'Binius.BinaryBasefold.logicalCheckSingleRepetition_iff_all_queryChecks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.logicalCheckSingleRepetition_iff_all_queryChecks

/--
info: 'Binius.BinaryBasefold.prob_all_queryChecks_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.prob_all_queryChecks_le

/--
info: 'Binius.BinaryBasefold.roundKnowledgeRel_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.roundKnowledgeRel_zero_iff

/--
info: 'Binius.BinaryBasefold.sumcheckRound_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.sumcheckRound_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.commitTail_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.commitTail_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.finalTail_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.finalTail_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.commitBlock_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.commitBlock_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.finalBlock_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.finalBlock_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.repeatUp_commitBlock_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.repeatUp_commitBlock_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.closingSteps_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.closingSteps_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.sum_challengeNodesOn_basefoldKnowledgeError_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.sum_challengeNodesOn_basefoldKnowledgeError_le

/--
info: 'Binius.BinaryBasefold.basefold_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.basefold_rbrKnowledgeSoundness

namespace Binius.BinaryBasefold.ProtocolTest

open CPoly Interactive Interactive.Choreo Interaction OracleComp OracleSpec
open Binius.BinaryBasefold
open ConcreteBinaryTower.Fast
open Sumcheck (Input)
open Fri (historySlot)

/-! ### The field -/

/-- The test field `GF(2^8)`, CompPoly's packed binary tower field at level `3`. -/
abbrev L := BT8

-- A block checks the first word against the same witness that gives the honest claim.
example (G : Set ((L → L) × Input L 1 3)) (s : L) (r : Fin 3 → L) (r' : Fin 2 → L)
    (w : Fin 2 → L → L) :
    ((s, r'), w) ∈ blockLanguage r G 2 1 ↔ ∃ t, (w 0, t) ∈ G ∧ s = honestClaim r t r' :=
  Set.mem_language_iff (claimWitnessRel r (firstWordRel G 1) 2) ((s, r'), w)

/-- The elements of `GF(2^8)` as the numbers below `256`, by their bit patterns. -/
def bt8Equiv : Fin 256 ≃ L where
  toFun i := ofNat 3 i
  invFun x := ⟨x.toNat, x.isLt⟩
  left_inv i := by
    apply Fin.ext
    simp only [ofNat, FastBT.toNat, UInt64.toNat_ofNat']
    omega
  right_inv x := by
    obtain ⟨v, h⟩ := x
    simp only [ofNat, FastBT.toNat, FastBT.mk.injEq]
    rw [Nat.mod_eq_of_lt h, UInt64.ofNat_toNat]

/-- The uniform sampler of `GF(2^8)`, through `bt8Equiv`. -/
instance : SampleableType L := SampleableType.ofEquiv bt8Equiv

/-- The element with the bit pattern `n`. -/
abbrev el (n : ℕ) : L := ofNat 3 n

/-- The `F₂`-basis `β_k = 2^k` of `GF(2^8)`, with `β₀ = 1`. -/
def β : ℕ → L := fun k => el (2 ^ k)

/-- A multilinear polynomial in `n` variables with the Lagrange values `3 + 5j + j²` at the point
`j` of the cube (in bits). -/
def tOf (n : ℕ) : Input L 1 n :=
  ⟨CMvPolynomial.MLE fun w => el (3 + 5 * (∑ i, (w i : ℕ) * 2 ^ (i : ℕ)) +
      (∑ i, (w i : ℕ) * 2 ^ (i : ℕ)) ^ 2), CMvPolynomial.degreeOf_MLE_le _⟩

/-! ### The algebra -/

-- The hypothesis of `basefold_completeness` holds for `ℓ ≤ 7`: `Wⱼ(βⱼ) ≠ 0` for `j < 7`.
/-- info: true -/
#guard_msgs in
#eval (List.range 7).all fun j => subspaceVanishing β j (β j) != 0

-- `q⁽ⁱ⁾` drops the coordinate `i` (Lemma 4.2): on every point of `S⁽ⁱ⁾` for `ℓ + R = 4`.
/-- info: true -/
#guard_msgs in
#eval (List.finRange 3).all fun i => (List.finRange 16).all fun u =>
  let v : Fin 4 → Fin 2 := fun j => if u.val.testBit j then 1 else 0
  quotientMap β i (domainPoint β i v) == domainPoint β (i + 1) v

-- Lemma 4.14: folding the honest word `f⁽¹⁾` by `r₁` gives the honest word `f⁽²⁾`, on every point
-- of `S⁽²⁾` (here `ℓ = 3`, `R = 1`).
/-- info: true -/
#guard_msgs in
#eval
  let t := tOf 3
  (List.finRange 16).all fun u =>
    let v : Fin 4 → Fin 2 := fun j => if u.val.testBit j then 1 else 0
    iteratedFoldFiber β v 1 ![el 201] (fun u => honestWord β t ![el 77] (fiberPoint β v 1 1 u)) ==
      honestWord β t ![el 77, el 201] (domainPoint β 2 v)

-- After all `ℓ` challenges the honest word is the constant `t(r')`.
/-- info: true -/
#guard_msgs in
#eval
  let t := tOf 3
  let r' : Fin 3 → L := ![el 9, el 130, el 64]
  honestWord β t r' 0 == t.val.eval r' && honestWord β t r' (el 5) == t.val.eval r'

/-! ### Runs -/

section Runs

variable (ϑ k R γ : ℕ)

/-- Deterministic coins that vary: the `j`-th query for a number below `n + 1` answers
`(37 j + 11) mod (n + 1)`. -/
def coins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := modifyGet fun j => (⟨(37 * j + 11) % (n + 1), Nat.mod_lt _ n.succ_pos⟩, j + 1)

/-- Binary Basefold with `ϑ`, `k + 1` blocks, rate `R` and `γ` repetitions, over `GF(2^8)`. -/
abbrev script := basefold β (ϑ := ϑ) (k := k) R γ

/-- The uniform challenge samplers of the protocol, run on the coins. -/
def challenges :
    QueryImpl (challengeSpec oracleRoles (basefoldProtocolSpec L ϑ k R γ)) (StateM ℕ) where
  toFun c := simulateQ coins (Choreo.uniformDraw (basefoldProtocolSpec L ϑ k R γ) c)

/-- The evaluation point `r`. -/
def point (n : ℕ) : Fin n → L := fun i => el (17 * i + 29)

/-- Whether the verifier of `basefold` accepts against the prover `prover`, on the claim `s` with
the committed word `f`. -/
def accepts (s : L) (f : L → L)
    (prover : OracleProver (basefoldProtocolSpec L ϑ k R γ) (L × (Fin (ϑ * (k + 1)) → L))
      (historySlot L 0).bundle (Input L 1 (ϑ * (k + 1))) Unit OracleBundle.empty
      (Input L 1 (ϑ * (k + 1)))) : Bool :=
  let t := tOf (ϑ * (k + 1))
  ((simulateQ (coins + challenges ϑ k R γ)
    ((Choreo.oracleVerifier (script ϑ k R γ)).run (s, point _) (fun _ => f)
      (prover (s, point _) (fun _ => encode β t) t))).run' 0).2.2.isSome

/-- The honest run on the true claim `s = t(r)`. -/
def honestAccepts : Bool :=
  let t := tOf (ϑ * (k + 1))
  accepts ϑ k R γ (t.val.eval (point _)) (encode β t) (Choreo.oracleProver (script ϑ k R γ))

/-- The run on the false claim `t(r) + 1`. -/
def falseClaimRejects : Bool :=
  let t := tOf (ϑ * (k + 1))
  !accepts ϑ k R γ (t.val.eval (point _) + 1) (encode β t) (Choreo.oracleProver (script ϑ k R γ))

/-- The run on the true claim against a committed word that differs from the encoding of `t`
everywhere, by `1`. -/
def corruptWordRejects : Bool :=
  let t := tOf (ϑ * (k + 1))
  !accepts ϑ k R γ (t.val.eval (point _)) (fun x => encode β t x + 1)
    (Choreo.oracleProver (script ϑ k R γ))

end Runs

-- `ϑ = 1`, three blocks (`ℓ = 3`), `R = 1`, `γ = 2`.
/-- info: (true, true, true) -/
#guard_msgs in
#eval (honestAccepts 1 2 1 2, falseClaimRejects 1 2 1 2, corruptWordRejects 1 2 1 2)

-- `ϑ = 2`, two blocks (`ℓ = 4`), `R = 1`, `γ = 2`.
/-- info: (true, true, true) -/
#guard_msgs in
#eval (honestAccepts 2 1 1 2, falseClaimRejects 2 1 1 2, corruptWordRejects 2 1 1 2)

/-! ### A prover that sends a wrong `c` -/

section WrongFinalValue

open scoped Interactive.Choreo.ProtocolNotation

variable (ϑ k R γ : ℕ)

/-- The last block with a prover that sends `f⁽ℓ⁾(0, …, 0) + 1` instead of `c`. The verifier's part
is that of `finalBlock`. -/
def wrongFinalBlock (r : Fin (ϑ * (k + 1)) → L) :
    OracleScript (L × (Fin (ϑ * k) → L)) (historySlot L k).bundle
      (L × (Fin (ϑ * (k + 1)) → L) × L) (historySlot L k).bundle (finalProtocolSpec L ϑ)
      (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input x
    repeat j < ϑ from x, statement (L × (Fin (ϑ * k + j) → L)), oracles (historySlot L k).bundle
      run sumcheckRound r (ϑ * k + j)
    input (s, r'), oracles w, witness t
    prover sends c : L := honestWord β t r' 0 + 1
    output (s, r', c), oracles w

/-- Binary Basefold with the wrong last block, in the text of `basefold`. -/
def wrongBasefold :
    OracleScript (L × (Fin (ϑ * (k + 1)) → L)) (historySlot L 0).bundle Unit OracleBundle.empty
      (basefoldProtocolSpec L ϑ k R γ) (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s, r)
    repeat b < k from (s, ![]), statement (L × (Fin (ϑ * b) → L)), oracles (historySlot L b).bundle
      run commitBlock β r b
    run (s', r', c), oracles w ← wrongFinalBlock ϑ k r
    verifier checks "claim" : s' = eqTilde r r' * c
    verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
    verifier runs _ := queryPhase β w r' c v
    output ()

/-- The run of the prover of `wrongBasefold`, which sends `c + 1`, against the verifier of
`basefold` on the true claim. -/
def wrongFinalValueRejects : Bool :=
  let t := tOf (ϑ * (k + 1))
  !accepts ϑ k R γ (t.val.eval (point _)) (encode β t)
    (Choreo.oracleProver (wrongBasefold ϑ k R γ))

end WrongFinalValue

-- The verifier rejects the prover that sends `c + 1`, with `γ = 2` query repetitions and with
-- none. With `γ = 0` the query phase makes no checks, and the check `s_ℓ = eq̃(r, r') · c` alone
-- rejects. The honest prover passes with `γ = 0`.
/-- info: (true, true, true, true, true) -/
#guard_msgs in
#eval (wrongFinalValueRejects 1 2 1 2, wrongFinalValueRejects 2 1 1 2,
  wrongFinalValueRejects 1 2 1 0, wrongFinalValueRejects 2 1 1 0, honestAccepts 2 1 1 0)

/-! ### The query phase alone -/

section QueryPhase

/-- The challenges of the rounds, for `ϑ = 2`, `k = 1` (`ℓ = 4`). -/
def r' : Fin 4 → L := ![el 3, el 250, el 41, el 128]

/-- The words that the honest prover commits for `ϑ = 2`, `k = 1` after the challenges `r'`:
`f⁽⁰⁾` and `f⁽²⁾`. -/
def honestWords : Fin 2 → L → L :=
  ![encode β (tOf 4), honestWord β (tOf 4) (fun i : Fin 2 => r' ⟨i, by omega⟩)]

/-- Two query points of `B_{ℓ+R} = B_5`. They differ at `v₄`: the verifier reads `f⁽²⁾` on the
two disjoint fibers `{(u₂, u₃, 0)}` and `{(u₂, u₃, 1)}`. -/
def vs : Fin 2 → Fin 5 → Fin 2 := ![![1, 0, 1, 1, 0], ![0, 1, 0, 0, 1]]

/-- The checks of the query phase on the words `w` with the final value `c`, run by
`VerifierComp.eval`: for each query point, the consistency check of block `1`, then the final
check. -/
def phaseChecks (w : (historySlot L 1).bundle.Data) (c : L) : List (String × Bool) :=
  (VerifierComp.eval (c := .base (historySlot L 1).bundle) w
    (queryPhase β (ϑ := 2) (σ₀ := .base (historySlot L 1).bundle) (OracleMap.id _) r' c vs)).1.map
    fun ch => (ch.name, ch.holds)

/-- The honest final value `c = t(r')`. -/
def c : L := (tOf 4).val.eval r'

/-- The point of `S⁽²⁾` with the coordinates of the second query point: the consistency check of
the second repetition compares the fold of `f⁽⁰⁾` with `f⁽²⁾` there. -/
def secondConsistencyPoint : L := domainPoint β 2 (vs 1)

/-- A point of `S⁽⁰⁾` that no query reads: its coordinates `(v₂, v₃, v₄) = (0, 0, 0)` match neither
query point's `(1, 1, 0)` and `(0, 0, 1)`. -/
def unqueried : L := domainPoint β 0 (fun _ => 0 : Fin 5 → Fin 2)

/-- Word `j` of the honest words changed by `1` at the point `x`. -/
def corruptAt (j : Fin 2) (x : L) : Fin 2 → L → L :=
  Function.update honestWords j fun y => if y = x then honestWords j y + 1 else honestWords j y

-- The honest words and `c` pass every check, and a wrong `c` fails both final checks.
/--
info: ([("consistency", true), ("final", true), ("consistency", true), ("final", true)],
  [("consistency", true), ("final", false), ("consistency", true), ("final", false)])
-/
#guard_msgs in
#eval (phaseChecks honestWords c, phaseChecks honestWords (c + 1))

-- A change of `f⁽²⁾` at the second query point fails both checks of the second repetition. The
-- first repetition reads `f⁽²⁾` on the other fiber and passes.
/-- info: [("consistency", true), ("final", true), ("consistency", false), ("final", false)] -/
#guard_msgs in
#eval phaseChecks (corruptAt 1 secondConsistencyPoint) c

-- The interpreter and `queryChecks` agree (`eval_queryPhase`).
/-- info: true -/
#guard_msgs in
#eval phaseChecks (corruptAt 1 secondConsistencyPoint) c ==
  ((List.finRange 2).flatMap fun m =>
    queryChecks β (ϑ := 2) (corruptAt 1 secondConsistencyPoint) r' c (vs m)).map
      fun ch => (ch.name, ch.holds)

-- A change of `f⁽⁰⁾` at a point that no query reads goes unnoticed.
/-- info: true -/
#guard_msgs in
#eval (phaseChecks (corruptAt 0 unqueried) c).all (·.2)

open scoped Interactive.Choreo.ProtocolNotation in
/-- The closing steps of `basefold` for `ϑ = 2`, `k = 1`, `R = 1` and `γ = 0`, as in
`basefold_eq_repeatUp`: the check `s_ℓ = eq̃(r, r') · c` and a query phase with no points. -/
def closing (r : Fin 4 → L) :
    OracleScript (L × (Fin 4 → L) × L) (historySlot L 1).bundle Unit OracleBundle.empty
      (queryProtocolSpec 5 0) (Input L 1 4) (Input L 1 4) :=
  protocol
    input (s', r', c), oracles w
    verifier checks "claim" : s' = eqTilde r r' * c
    verifier sends challenge v : Fin 0 → Fin 5 → Fin 2
    verifier runs _ := queryPhase β (ϑ := 2) w r' c v
    output ()

-- On the honest claim `s_ℓ = eq̃(r, r') · c`, the closing steps with `γ = 0` make one check,
-- `"claim"`. It holds for the honest `c` and fails for `c + 1`.
/-- info: ([("claim", true)], [("claim", false)]) -/
#guard_msgs in
#eval
  let s' := eqTilde (point 4) r' * c
  let checks (c' : L) := (((closing (point 4)) (s', r', c')).eval honestWords
    ⟨Fin.elim0, ⟨⟩⟩).1.map fun ch => (ch.name, ch.holds)
  (checks c, checks (c + 1))

end QueryPhase

/-! ### The expansion -/

section Expansion

open scoped Interactive.Choreo.ProtocolNotation
variable {F : Type} [Field F] [DecidableEq F] (β : ℕ → F) (ϑ k R γ : ℕ)

/-- Binary Basefold without the notation: `Choreo.repeatUp` of the blocks, each `Choreo.repeatUp`
of its rounds in front of `commitTail`, and then the last block and the closing steps. The test
composes the named expansion lemmas `basefold_eq_repeatUp` and `commitBlock_eq_repeatUp` and checks
that together they give this two-level loop, the shape along which the security proofs compose. -/
example (r : Fin (ϑ * (k + 1)) → F) (s : F) :
    basefold β (ϑ := ϑ) (k := k) R γ (s, r) =
      Choreo.repeatUp (m := .oracle) (T := fun b => F × (Fin (ϑ * b) → F))
        (B := fun b => (historySlot F b).bundle) (W := fun _ => Input F 1 (ϑ * (k + 1)))
        (p := fun _ => blockProtocolSpec F ϑ) k
        (fun b y => Choreo.repeatUp (m := .oracle) (T := fun j => F × (Fin (ϑ * b + j) → F))
          (B := fun _ => (historySlot F b).bundle) (W := fun _ => Input F 1 (ϑ * (k + 1)))
          (p := fun _ => roundProtocolSpec F) ϑ (fun j y => sumcheckRound r (ϑ * b + j) y)
          (commitTail β (k := k) b) y)
        (fun y => (finalBlock β r y).bind
          (protocol
            input (s', r', c), oracles w
            verifier checks "claim" : s' = eqTilde r r' * c
            verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
            verifier runs _ := queryPhase β w r' c v
            output ()))
        (s, ![]) := by
  simp only [basefold_eq_repeatUp, commitBlock_eq_repeatUp]

end Expansion

end Binius.BinaryBasefold.ProtocolTest
