/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.ZeroCheck

/-!
# The final check of relative Sum-check

`Summand.chain` reduces a claim about a summand `S` with `k` variables left to a claim with none,
and does not check that final claim. A final claim `((t, x), o)` holds when the constant summand
`S.poly x o` is `t` (`Summand.mem_language_zero`). This file adds the stage that checks it by
queries, so that a summand with a query program gives a complete Sum-check reduction from a sum
claim to acceptance.

A summand need not let a verifier compute its constant from queries: the constant may depend on
oracle data that no query reads (design record D14, section 6, item 3). The program is therefore a
capability in addition to `Summand`. `S.FinalEval` holds a verifier program `eval x` over the
oracles of a final claim with statement `x`, and its correctness `eval_eq`: on the oracle data
`o`, the program makes no checks and returns the constant `S.poly x o`.

The final-check stage `E.finalCheck` runs `eval x`, compares the result with the target under the
check `"final"`, and outputs `()` with no oracles. It has no moves and draws no challenge. It
accepts exactly the claims in `S.language D 0` (`decisionOn_finalCheck`). It is therefore
perfectly complete from the final relation of the chain (`finalCheck_completeness`) and rejects
every final claim outside the final language with probability one (`finalCheck_rbrSoundness`,
`finalCheck_soundness`, both with error `0`).

`E.stage` is the check as a chain of one stage, and `E.checkedChain D k` appends it to
`S.chain D k` with `StageChain.Composed.append`, without changing the chain. The appended
reduction goes from a sum claim with `k` variables left to acceptance, and its security follows
from that of the chain by composition. The output language is `Set.univ`: soundness bounds the
probability that the verifier accepts at all. The same holds for every chain that ends with a
final claim about `S`, for example the zero-check reduction `G.zeroCheckChain k`, whose final
claims are about `G.eqWeighted` (`E.checkedZeroCheckChain k`).

## Main definitions

* `Sumcheck.Relative.Summand.FinalEval`: a query program that computes the constant summand of a
  final claim.
* `Sumcheck.Relative.Summand.FinalEval.oracleSummand`, `FinalEval.recordChallenges`,
  `FinalEval.frame`, `FinalEval.mul`, `FinalEval.eqWeighted`: the programs of plain Sum-check
  (one query) and of the summands that `Summand` builds from others.
* `Sumcheck.Relative.Summand.FinalEval.finalCheck`, `FinalEval.finalCheckDraw`,
  `FinalEval.stage`, `FinalEval.provers`, `FinalEval.rbrStages`: the final-check stage as a
  `Choreo` script and as a chain of one stage, with its empty challenge sampler, its honest prover
  and its round-by-round soundness certificate.
* `Sumcheck.Relative.Summand.FinalEval.checkedChain`, `FinalEval.checkedZeroCheckChain`: Sum-check
  and the zero-check reduction followed by the final check, with their provers and certificates.

## Main results

* `Sumcheck.Relative.Summand.FinalEval.decisionOn_finalCheck`: the final check accepts a final
  claim exactly when the constant summand is the target.
* `Sumcheck.Relative.Summand.FinalEval.finalCheck_completeness`,
  `FinalEval.finalCheck_rbrSoundness`, `FinalEval.finalCheck_soundness`: the stage is perfectly
  complete and sound with error `0`.
* `Sumcheck.Relative.Summand.FinalEval.iSup_sum_error_append_le`,
  `FinalEval.soundness_append`: a chain that ends with a final claim about `S`, followed by the
  final check, is sound from its input language to acceptance with the error of the chain. The
  final check adds no error.
* `Sumcheck.Relative.Summand.FinalEval.checkedChain_completeness`,
  `FinalEval.checkedChain_rbrSoundness`, `FinalEval.checkedRbrStages_error_le`,
  `FinalEval.checkedChain_soundness`: Sum-check with the final check is perfectly complete,
  round-by-round sound with error at most `deg / |R|` at every challenge, and sound with error
  `k * deg / |R|`.
* `Sumcheck.Relative.Summand.FinalEval.checkedZeroCheckChain_completeness`,
  `FinalEval.checkedZeroCheckChain_rbrSoundness`, `FinalEval.checkedZeroCheckChain_soundness`: the
  zero-check reduction with the final check is perfectly complete from the claims that `G`
  vanishes on the cube, and sound with error `k / |R| + k · (degG + 1) / |R|`.

## Implementation notes

* **A verifier program, not an `OracleComp`.** D14 sketched `eval x` as an
  `OracleComp (S.Oracle 0).spec R` with a correctness statement through `simulateQ`. The program is
  a `Choreo.VerifierComp` over the scope of the final claim instead. It is the type of the
  verifier's last step in a `Choreo` script (`Choreo.finish`), so the stage runs it as it is, and
  its pure interpreter `VerifierComp.eval` states correctness without oracle simulation and runs
  under `#eval`. The projections send its queries to the oracles through `VerifierComp.run`, which
  agrees with `eval` (`VerifierComp.simulate_run`). `eval_eq` also asks that the program make no
  checks, which every program here satisfies. The contract gives the stage a single rejection
  point, the check `"final"`: the stage rejects exactly when the program's value differs from the
  target (`decisionOn_finalCheck`). A program with checks that always pass would also keep honest
  acceptance, but its checks would add rejection points that the contract does not describe.
* **Extensionality.** A program exists only if the constant `S.poly x o` depends on `o` only
  through the answers of the bundle. This is the extensionality criterion of design record D10,
  applied to the final claim.
* **No moves.** The stage's protocol is `OracleProtocol.done`. Its verifier never hands the prover
  a challenge, and its only check is `"final"`. Its certificate `rbrStages` is computable: it
  eliminates the empty challenge node instead of naming an error value, which is `0`
  (`rbrStages_error`). Appending the
  stage leaves the number of challenges on every path of the chain unchanged.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp

namespace Summand

/-- **A query program for the constant summand of a final claim.** For a final claim with
statement `x`, `eval x` is a verifier program over the oracles `S.Oracle 0` that computes the
constant `S.poly x o` from queries to the oracle data `o`. Correctness (`eval_eq`): on the data `o`,
the program makes no checks and returns the value of `S.poly x o` at the empty point.

A summand need not have such a program: the constant may depend on oracle data that no query
reads. The final check of `chain` (`FinalEval.finalCheck`) needs this capability in addition to
`S`. For plain Sum-check (`FinalEval.oracleSummand`) the program is one query, at the empty
point. -/
structure FinalEval {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg) :
    Type 1 where
  /-- Compute the constant summand of a final claim with statement `x` from queries to its
  oracles. -/
  eval (x : S.Stmt 0) : Choreo.VerifierComp (.base (S.Oracle 0)) R
  /-- On the oracle data `o`, the program makes no checks and returns the value of the constant
  summand `S.poly x o` at the empty point. -/
  eval_eq (x : S.Stmt 0) (o : (S.Oracle 0).Data) :
    (eval x).eval (c := .base (S.Oracle 0)) o = ([], (S.poly x o).val.eval Fin.elim0)

namespace FinalEval

open Choreo

/-! ### Programs for the summands of `Summand` -/

section Instances

variable {R : Type} [CommSemiring R] [DecidableEq R]

/-- **The final check of plain Sum-check.** The oracle of a final claim holds the constant
summand, a polynomial in no variables, and the program queries it once, at the empty point. -/
def oracleSummand (deg : ℕ) : (Relative.oracleSummand R deg).FinalEval where
  eval _ := VerifierComp.query (c₀ := .base ((Relative.oracleSummand R deg).Oracle 0))
    (o := ⟨Input R deg 0, (input R deg 0).toInterface⟩) (OracleMap.id _) Fin.elim0
  eval_eq _ _ := rfl

variable {deg : ℕ} {S : Summand R deg}

/-- **The program of `S.recordChallenges`.** The summand and the oracles are those of `S`, and the
program is that of `S` on the part of the statement about `S`. -/
def recordChallenges (E : S.FinalEval) : S.recordChallenges.FinalEval where
  eval x := E.eval x.1
  eval_eq x o := E.eval_eq x.1 o

/-- **The program of `S.frame P B`.** The summand reads only the oracles of `S`, the left part of
the bundle, and the program is that of `S` with its queries sent to that part
(`VerifierComp.mapBundle` along `OracleMap.fst`). It makes no query to the extra oracles `B`. -/
def frame (E : S.FinalEval) (P : Type) (B : OracleBundle) : (S.frame P B).FinalEval where
  eval x := (E.eval x.1).mapBundle (c' := .base ((S.Oracle 0).sum B)) (OracleMap.fst _ _)
  eval_eq x o := (VerifierComp.eval_mapBundle (c := .base (S.Oracle 0))
    (c' := .base ((S.Oracle 0).sum B)) _ o _).trans (E.eval_eq x.1 o.1)

variable {deg₁ deg₂ : ℕ} {S₁ : Summand R deg₁} {S₂ : Summand R deg₂}

/-- **The program of the product `S₁.mul S₂`.** It runs the program of `S₁` on the left part of
the bundle and the program of `S₂` on the right part, and multiplies the two constants. It makes
the queries of both programs. -/
def mul (E₁ : S₁.FinalEval) (E₂ : S₂.FinalEval) : (S₁.mul S₂).FinalEval where
  eval x := show VerifierComp (.base ((S₁.Oracle 0).sum (S₂.Oracle 0))) R from do
    let a ← (E₁.eval x.1).mapBundle (OracleMap.fst _ _)
    let b ← (E₂.eval x.2).mapBundle (OracleMap.snd _ _)
    pure (a * b)
  eval_eq x o := by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨o₁, o₂⟩ := o
    have h₁ : VerifierComp.eval (c := .base ((S₁.Oracle 0).sum (S₂.Oracle 0))) (o₁, o₂)
        ((E₁.eval x₁).mapBundle (OracleMap.fst _ _)) =
          ([], (S₁.poly x₁ o₁).val.eval Fin.elim0) :=
      (VerifierComp.eval_mapBundle _ _ _).trans (E₁.eval_eq x₁ o₁)
    have h₂ : VerifierComp.eval (c := .base ((S₁.Oracle 0).sum (S₂.Oracle 0))) (o₁, o₂)
        ((E₂.eval x₂).mapBundle (OracleMap.snd _ _)) =
          ([], (S₂.poly x₂ o₂).val.eval Fin.elim0) :=
      (VerifierComp.eval_mapBundle _ _ _).trans (E₂.eval_eq x₂ o₂)
    refine (VerifierComp.eval_monadBind (c := .base ((S₁.Oracle 0).sum (S₂.Oracle 0)))
      (o₁, o₂) _ _).trans ?_
    rw [h₁]
    dsimp only
    rw [VerifierComp.eval_monadBind, h₂]
    exact Prod.ext rfl (CMvPolynomial.eval_mul ..).symm

end Instances

section EqWeighted

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} {G : Summand R degG}

/-- **The program of `G.eqWeighted`.** With no variables left, the weight `eq(τ, ·)` is the empty
product `1`, and the constant summand of the statement `(g, c, τ)` is `c` times that of `G`. The
program runs the program of `G` on `g` and multiplies the result by the scalar `c`, which it reads
from the statement. -/
def eqWeighted (E : G.FinalEval) : G.eqWeighted.FinalEval where
  eval x := show VerifierComp (.base (G.Oracle 0)) R from do
    let v ← E.eval x.1
    pure (x.2.1 * v)
  eval_eq x o := by
    obtain ⟨g, c, τ⟩ := x
    refine (VerifierComp.eval_monadBind (c := .base (G.Oracle 0)) o _ _).trans ?_
    rw [E.eval_eq g o]
    refine Prod.ext rfl ?_
    change c * (G.poly g o).val.eval Fin.elim0 =
      (CMvPolynomial.C c * CMvPolynomial.eqPolynomial τ * (G.poly g o).val).eval Fin.elim0
    rw [CMvPolynomial.eval_mul, CMvPolynomial.eval_mul, CMvPolynomial.eval_C,
      CMvPolynomial.eval_eqPolynomial, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

end EqWeighted

/-! ### The final-check stage -/

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} {S : Summand R deg}
  (E : S.FinalEval) {d : ℕ} (D : Fin d → R)

/-- **The final check**, as a `Choreo` script on a final claim `(t, x)` about `S` with input
oracles `o`. The protocol has no moves. The verifier runs the program `E.eval x`, which queries
the oracles, checks that its result is `t` under the name `"final"`, and outputs `()` with no
oracles. The prover's private state has type `W`, which defaults to `Unit`, and the prover keeps
it. The verifier does not depend on `W` (`oracleVerifier_finalCheck`). -/
def finalCheck (W : Type := Unit) :
    OracleScript (R × S.Stmt 0) (S.Oracle 0) Unit OracleBundle.empty OracleProtocol.done W W :=
  fun claim => .finish (OracleMap.toEmpty _) do
    let v ← E.eval claim.2
    VerifierComp.check "final" (decide (v = claim.1))

/-- The final check makes the one check `"final"`, that the constant summand `S.poly x o` is the
target `t`, and outputs `()` with no oracle data. -/
@[simp]
theorem eval_finalCheck (W : Type) (t : R) (x : S.Stmt 0) (o : (S.Oracle 0).Data) :
    (E.finalCheck W (t, x)).eval o ⟨⟩ =
      ([⟨"final", decide ((S.poly x o).val.eval Fin.elim0 = t)⟩], (), ()) := by
  simp only [finalCheck, Choreo.eval, VerifierComp.eval_monadBind, VerifierComp.eval_check]
  rw [E.eval_eq]
  rfl

/-- **The verifier of the final check does not depend on the prover state.** The script of
`E.finalCheck W` differs from that of `E.finalCheck`, where `W := Unit`, only in the prover's
private state, which the verifier never reads. `stage` stores the verifier of `E.finalCheck`, and
the prover of `E.finalCheck W` runs against it. -/
theorem oracleVerifier_finalCheck (W : Type) :
    oracleVerifier (E.finalCheck W) = oracleVerifier E.finalCheck :=
  rfl

/-- **The decision of the final check.** On the final claim `(t, x)` with oracle data `o`, the
verifier accepts, with the output `()` and no oracle data, exactly when the constant summand
`S.poly x o` is `t`, that is, when the claim lies in `S.language D 0` (`mem_language_zero`). -/
theorem decisionOn_finalCheck (t : R) (x : S.Stmt 0) (o : (S.Oracle 0).Data) :
    (oracleVerifier E.finalCheck).decisionOn ((t, x), o) ⟨⟩ =
      if (S.poly x o).val.eval Fin.elim0 = t then some ((), ()) else none := by
  rw [oracleVerifier_decisionOn_eq, eval_finalCheck]
  by_cases h : (S.poly x o).val.eval Fin.elim0 = t <;> simp [h]

/-- **Perfect completeness of the final check**, for every challenge oracle, every type `W` of
prover state and every invariant `inv`: from a true final claim, the verifier accepts. The final
relation is `Set.univ`: the stage outputs `()` with no oracles, and the prover keeps its state. -/
theorem finalCheck_completeness {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles OracleProtocol.done)) :
    (oracleReduction (E.finalCheck W)).completeness oracle (S.relation D inv 0) Set.univ 0 := by
  refine oracleReduction_completeness_of_jointRun _ _ _ ?_ oracle
  rintro ⟨⟨t, x⟩, o⟩ w ⟨hrel, -⟩ obs hobs
  have ht : (S.poly x o).val.eval Fin.elim0 = t := (S.mem_language_zero D t x o).mp hrel
  simp only [jointRun, finalCheck, jointRunAux_finish, support_pure, Set.mem_singleton_iff] at hobs
  subst hobs
  refine ⟨?_, trivial⟩
  have hd := E.eval_finalCheck W t x o
  simp only [finalCheck, Choreo.eval, Prod.mk.injEq] at hd
  obtain ⟨h₁, -, -⟩ := hd
  simp only [h₁, ht, decide_true, Bool.true_and]
  rfl

/-- The challenge sampler of a stage with no moves, `OracleProtocol.done`, which has no
challenges. -/
def finalCheckDraw :
    (c : ChallengeNode oracleRoles OracleProtocol.done) →
      ProbComp (challengeSpec oracleRoles OracleProtocol.done c) :=
  fun c => c.val.elim

/-- **Round-by-round soundness of the final check** with error `0`. The stage has no challenges,
and its check `"final"` fails on every final claim outside `S.language D 0`. -/
theorem finalCheck_rbrSoundness :
    (oracleVerifier E.finalCheck).rbrSoundness (S.language D 0) Set.univ ⟨finalCheckDraw⟩
      (fun _ => 0) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨⟨t, x⟩, o⟩ hfalse => ?_
  refine .done fun _ hacc => hfalse ?_
  rw [oracleVerifier_validAcceptance_iff, eval_finalCheck] at hacc
  exact (S.mem_language_zero D t x o).mpr (of_decide_eq_true (hacc.1 _ List.mem_cons_self))

/-- **Soundness of the final check** with error `0`: on every final claim outside
`S.language D 0`, every prover makes the verifier accept with probability `0`. -/
theorem finalCheck_soundness :
    (oracleVerifier E.finalCheck).soundness (.ofStateless ⟨finalCheckDraw⟩) (S.language D 0)
      Set.univ 0 := by
  simpa using OracleVerifier.soundness_of_rbrSoundness_uniform (k := 0) (e := 0)
    (E.finalCheck_rbrSoundness D) (fun _ => le_rfl) fun path => by
      rcases path with ⟨⟩
      simp

/-! ### The final check as a stage -/

/-- **The final check as a chain of one stage**, with the certificate `Choreo.oracleAccepts`. It
goes from a final claim about `S` to `()` with no oracles. `checkedChain` appends it to
`S.chain D k`. -/
def stage : StageChain.Composed (R × S.Stmt 0) (S.Oracle 0) Unit OracleBundle.empty :=
  .cons OracleProtocol.done (oracleVerifier E.finalCheck) finalCheckDraw
    (oracleAccepts E.finalCheck) fun _ => .nil _

/-- **The honest prover of `stage`**, with a private state of type `W` that it keeps. It starts
from the true final claims with a prover state that satisfies `inv`, `S.relation D inv 0`, and
ends at `Set.univ`. -/
def provers {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) :
    StageChain.Provers (Set.univ : Set ((Unit × OracleBundle.empty.Data) × W)) E.stage.chain W
      (S.relation D inv 0) :=
  .cons _ (oracleProver (E.finalCheck W)) fun _ => .nil

/-- The honest prover of `stage` is complete with error `0`, by `finalCheck_completeness`. -/
theorem provers_complete {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) : (E.provers D inv).Complete 0 :=
  (StageChain.Provers.complete_cons (ε₀ := 0) (ε' := 0) _ (oracleProver (E.finalCheck W))
    (fun _ => .nil) (fun challenges => E.finalCheck_completeness D inv (.ofStateless challenges))
    fun _ => trivial).mono (by simp)

/-- **The round-by-round soundness certificate of `stage`**: `finalCheck_rbrSoundness`. Its error
function has an empty domain, since the stage has no challenge, and the certificate eliminates the
empty challenge node instead of naming a value. The error is `0` (`rbrStages_error`). -/
def rbrStages :
    StageChain.RbrSoundnessStages Set.univ E.stage.chain (S.language D 0) :=
  .cons _ (oracleAccepts E.finalCheck) (fun ch => ch.val.elim)
    ((funext fun ch => ch.val.elim : (fun ch => ch.val.elim : ChallengeNode oracleRoles
      OracleProtocol.done → ℝ≥0∞) = fun _ => 0) ▸ E.finalCheck_rbrSoundness D) fun _ => .nil

/-- The error of `rbrStages` is `0`. -/
theorem rbrStages_error : (E.rbrStages D).error = fun _ => 0 :=
  funext fun ch => ch.val.elim

/-- Every error of `rbrStages` is at most every bound `e`, since it is `0`. -/
theorem rbrStages_errorsLE (e : ℝ≥0∞) : (E.rbrStages D).StageErrorsLE e :=
  ⟨fun ch => ch.val.elim, fun _ => trivial⟩

/-- Every path of `stage` meets no challenge. -/
theorem card_challengeNodesOn_stage (path : PFunctor.FreeM.Path E.stage.chain.protocol) :
    (challengeNodesOn oracleRoles E.stage.chain.protocol path).card ≤ 0 :=
  StageChain.card_challengeNodesOn_cons_le (k₁ := 0) (k₂ := 0) _ _ _
    (fun path => by rcases path with ⟨⟩; simp) (fun _ _ => Nat.le_of_eq rfl) path

/-- **The final check adds no error.** Let `c` be a chain that ends with a final claim about `S`,
with round-by-round soundness stages `T` that end at `S.language D 0`. Along every path of
`c.append E.stage`, the errors of `T.append (E.rbrStages D)` sum to at most the largest sum of the
errors of `T` along a path of `c`: the final check draws no challenge. -/
theorem iSup_sum_error_append_le {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B (R × S.Stmt 0) (S.Oracle 0)) {L : Set (StmtIn × B.Data)}
    (T : StageChain.RbrSoundnessStages (S.language D 0) c.chain L) :
    ⨆ path : PFunctor.FreeM.Path (c.append E.stage).chain.protocol,
        ∑ ch ∈ challengeNodesOn oracleRoles (c.append E.stage).chain.protocol path,
          (T.append (E.rbrStages D)).error ch ≤
      ⨆ path : PFunctor.FreeM.Path c.chain.protocol,
        ∑ ch ∈ challengeNodesOn oracleRoles c.chain.protocol path, T.error ch := by
  refine iSup_le fun path => ?_
  rw [StageChain.RbrSoundnessStages.error_append]
  refine (sum_challengeNodesOn_combineDraw c.chain.protocol (fun _ => E.stage.chain.protocol)
    T.error (fun _ => (E.rbrStages D).error) path).le.trans ?_
  have h0 : ∀ q, ∑ ch ∈ challengeNodesOn oracleRoles E.stage.chain.protocol q,
      (E.rbrStages D).error ch = 0 := fun _ => Finset.sum_eq_zero fun ch _ => ch.val.elim
  rw [h0, add_zero]
  exact le_iSup (fun path : PFunctor.FreeM.Path c.chain.protocol =>
    ∑ ch ∈ challengeNodesOn oracleRoles c.chain.protocol path, T.error ch) _

/-- **Soundness through the final check.** Let `c` be a chain that ends with a final claim about
`S`, with round-by-round soundness stages `T` from `L` to `S.language D 0`, whose errors sum to at
most `ε` along every path. Then `c` followed by the final check is sound from `L` to acceptance
with error `ε`: on every input outside `L`, every prover makes the verifier accept with
probability at most `ε`. The final check rejects every final claim outside `S.language D 0` and
adds no error (`iSup_sum_error_append_le`). -/
theorem soundness_append {StmtIn : Type} {B : OracleBundle}
    (c : StageChain.Composed StmtIn B (R × S.Stmt 0) (S.Oracle 0)) {L : Set (StmtIn × B.Data)}
    (T : StageChain.RbrSoundnessStages (S.language D 0) c.chain L) {ε : ℝ≥0∞}
    (hε : ⨆ path : PFunctor.FreeM.Path c.chain.protocol,
      ∑ ch ∈ challengeNodesOn oracleRoles c.chain.protocol path, T.error ch ≤ ε) :
    (c.append E.stage).verifier.soundness (.ofStateless ⟨(c.append E.stage).chain.draw⟩) L
      Set.univ ε := by
  have hs := OracleVerifier.soundness_of_rbrSoundness
    ((T.append (E.rbrStages D)).composed (c.append E.stage))
  rw [OracleVerifier.soundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans ((E.iSup_sum_error_append_le D c T).trans hε)

/-! ### Sum-check with the final check -/

section Chain

variable [Nontrivial R] [SampleableType R]

/-- **Relative Sum-check with the final check**: the `k` rounds `S.chain D k`, then `stage`,
appended with `StageChain.Composed.append`. It goes from a claim about `S` with `k` variables left
to `()` with no oracles, and the verifier accepts only if every round check and the final check
pass. -/
def checkedChain (k : ℕ) :
    StageChain.Composed (R × S.Stmt k) (S.Oracle k) Unit OracleBundle.empty :=
  (S.chain D k).append E.stage

/-- **The honest provers of `checkedChain`**, with a private state of type `W`: the provers
`S.provers D inv k` of the rounds, then the prover of the final check. -/
def checkedProvers {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop)
    (k : ℕ) :
    StageChain.Provers (Set.univ : Set ((Unit × OracleBundle.empty.Data) × W))
      (E.checkedChain D k).chain W (S.relation D inv k) :=
  (S.provers D inv k).append (E.provers D inv)

/-- **Perfect completeness of Sum-check with the final check**, for every stateless challenge
implementation and every invariant `inv` that fixing a variable keeps: from a true claim with `k`
variables left and a prover state that satisfies `inv`, the honest provers make the verifier
accept with probability one. This is `provers_complete` and `FinalEval.provers_complete` composed
by `StageChain.Provers.completeness_append`. -/
theorem checkedChain_completeness {W : Type}
    {inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop} (hinv : S.IsFixInvariant inv)
    (k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (E.checkedChain D k).chain.protocol)
      ProbComp) :
    ((E.checkedProvers D inv k).reduction (E.checkedChain D k).compatibility).completeness
      (.ofStateless challenges) (S.relation D inv k) Set.univ 0 := by
  have h := StageChain.Provers.completeness_append (S.provers D inv k) (E.provers D inv)
    (S.provers_complete D hinv k) (E.provers_complete D inv) (E.checkedChain D k).compatibility
    challenges
  rwa [add_zero] at h

end Chain

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **The round-by-round soundness certificate of `checkedChain`**: the certificate `rbrStages`
of the rounds, then that of the final check, with error `0`. -/
noncomputable def checkedRbrStages (k : ℕ) :
    StageChain.RbrSoundnessStages Set.univ (E.checkedChain D k).chain (S.language D k) :=
  (S.rbrStages D k).append (E.rbrStages D)

/-- **Round-by-round soundness of Sum-check with the final check**, with error
`(E.checkedRbrStages D k).error`, which is at most `deg / |R|` at every challenge
(`checkedRbrStages_error_le`). The output language is `Set.univ`: the bound concerns acceptance. -/
theorem checkedChain_rbrSoundness (k : ℕ) :
    (E.checkedChain D k).verifier.rbrSoundness (S.language D k) Set.univ
      ⟨(E.checkedChain D k).chain.draw⟩ (E.checkedRbrStages D k).error :=
  (E.checkedRbrStages D k).composed (E.checkedChain D k)

/-- The round-by-round soundness error of `checkedChain` is at most `deg / |R|` at every
challenge: every challenge belongs to a round, and the final check draws none. -/
theorem checkedRbrStages_error_le (k : ℕ)
    (ch : ChallengeNode oracleRoles (E.checkedChain D k).chain.protocol) :
    (E.checkedRbrStages D k).error ch ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  (E.checkedRbrStages D k).error_le
    (StageChain.RbrSoundnessStages.stageErrorsLE_append _ _ (S.rbrStages_errorsLE D k)
      (E.rbrStages_errorsLE D _)) ch

/-- **Soundness of Sum-check with the final check**, with error `k * deg / |R|`, when `R` is a
finite integral domain and every challenge is drawn uniformly. Let the input claim be false, with
`k` variables left. Then every prover makes the verifier accept with probability at most
`k * deg / |R|`, the error of `chain_soundness`: the final check rejects every false final claim
and adds no error. -/
theorem checkedChain_soundness (k : ℕ) :
    (E.checkedChain D k).verifier.soundness (.ofStateless ⟨(E.checkedChain D k).chain.draw⟩)
      (S.language D k) Set.univ
      ((k : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have h := StageChain.RbrSoundnessStages.soundness_append (S.rbrStages D k) (E.rbrStages D)
    (S.rbrStages_errorsLE D k) (E.rbrStages_errorsLE D _) (S.card_challengeNodesOn_chain D k)
    E.card_challengeNodesOn_stage
    (E.checkedChain D k).compatibility
  rwa [add_zero, nsmul_eq_mul] at h

end Soundness

/-! ### The zero-check reduction with the final check -/

section ZeroCheck

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} {G : Summand R degG}
  (E : G.FinalEval)

section Chain

variable [Nontrivial R] [SampleableType R]

/-- **The zero-check reduction with the final check**: `G.zeroCheckChain k`, then the final check
of `G.eqWeighted` with the program `E.eqWeighted`. It goes from a claim that `G` vanishes on the
cube `{0, 1}^k` to `()` with no oracles. -/
def checkedZeroCheckChain (k : ℕ) :
    StageChain.Composed (G.Stmt k) (G.Oracle k) Unit OracleBundle.empty :=
  (G.zeroCheckChain k).append E.eqWeighted.stage

/-- **The honest provers of `checkedZeroCheckChain`**, with a private state of type `W`: the
zero-check provers `G.zeroCheckProvers inv k`, then the prover of the final check. -/
def checkedZeroCheckProvers {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop) (k : ℕ) :
    StageChain.Provers (Set.univ : Set ((Unit × OracleBundle.empty.Data) × W))
      (E.checkedZeroCheckChain k).chain W (G.zeroCheckRelation inv k) :=
  (G.zeroCheckProvers inv k).append (E.eqWeighted.provers ![0, 1] fun k x o w => inv k x.1 o w)

/-- **Perfect completeness of the zero-check reduction with the final check**, for every stateless
challenge implementation and every invariant `inv` of `G` that fixing a variable keeps: from a
claim that `G` vanishes on the cube and a prover state that satisfies `inv`, the honest provers
make the verifier accept with probability one. A caller with no prover state uses `inv := ⊤` and
`IsFixInvariant.top`. -/
theorem checkedZeroCheckChain_completeness {W : Type}
    {inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop} (hinv : G.IsFixInvariant inv)
    (k : ℕ)
    (challenges :
      QueryImpl (challengeSpec oracleRoles (E.checkedZeroCheckChain k).chain.protocol) ProbComp) :
    ((E.checkedZeroCheckProvers inv k).reduction
      (E.checkedZeroCheckChain k).compatibility).completeness
      (.ofStateless challenges) (G.zeroCheckRelation inv k) Set.univ 0 := by
  have h := StageChain.Provers.completeness_append (G.zeroCheckProvers inv k)
    (E.eqWeighted.provers ![0, 1] fun k x o w => inv k x.1 o w) (G.zeroCheckProvers_complete hinv k)
    (E.eqWeighted.provers_complete ![0, 1] _) (E.checkedZeroCheckChain k).compatibility challenges
  rwa [add_zero] at h

end Chain

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **The round-by-round soundness certificate of `checkedZeroCheckChain`**: the certificate
`zeroCheckRbrStages` of the zero-check reduction, then that of the final check, with error `0`. -/
noncomputable def checkedZeroCheckRbrStages (k : ℕ) :
    StageChain.RbrSoundnessStages Set.univ (E.checkedZeroCheckChain k).chain
      (G.zeroCheckLanguage k) :=
  (G.zeroCheckRbrStages k).append (E.eqWeighted.rbrStages ![0, 1])

/-- **Round-by-round soundness of the zero-check reduction with the final check**, with error
`(E.checkedZeroCheckRbrStages k).error`: `k / |R|` at the challenge `τ`, at most
`(degG + 1) / |R|` at each challenge of Sum-check, and no challenge in the final check. -/
theorem checkedZeroCheckChain_rbrSoundness (k : ℕ) :
    (E.checkedZeroCheckChain k).verifier.rbrSoundness (G.zeroCheckLanguage k) Set.univ
      ⟨(E.checkedZeroCheckChain k).chain.draw⟩ (E.checkedZeroCheckRbrStages k).error :=
  (E.checkedZeroCheckRbrStages k).composed (E.checkedZeroCheckChain k)

/-- **Soundness of the zero-check reduction with the final check**, when `R` is a finite integral
domain and every challenge is drawn uniformly. Let `G` be nonzero at some point of the cube
`{0, 1}^k`. Then every prover makes the verifier accept with probability at most
`k / |R| + k · (degG + 1) / |R|`, the error of `zeroCheckChain_soundness`: the final check rejects
every false final claim and adds no error (`soundness_append`). -/
theorem checkedZeroCheckChain_soundness (k : ℕ) :
    (E.checkedZeroCheckChain k).verifier.soundness
      (.ofStateless ⟨(E.checkedZeroCheckChain k).chain.draw⟩) (G.zeroCheckLanguage k) Set.univ
      ((((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (k : ℝ≥0∞) * ((((degG + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  E.eqWeighted.soundness_append ![0, 1] (G.zeroCheckChain k) (G.zeroCheckRbrStages k)
    (G.iSup_sum_zeroCheckRbrStages_error_le k)

end Soundness

end ZeroCheck

end FinalEval

end Summand

end Sumcheck.Relative
