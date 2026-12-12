/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Round
public import ArkLib.Interactive.Security.Implications.RoundByRound

/-!
# The final check of relative Sum-check

The `k` rounds of relative Sum-check reduce a claim about a summand `S` with `k` variables left to
a claim with none, and do not check that final claim. A final claim `((t, x), o)` holds when the
constant summand `S.poly x o` is `t` (`Summand.mem_language_zero`). This file adds the step that
checks it by queries, so that a summand with a query program gives a Sum-check reduction from a
sum claim to acceptance.

Notation:

* `S : Summand R deg` is the summand.
* `E : S.FinalEval` is a query program that computes the constant summand of a final claim about
  `S` from queries to its oracles.
* `D : Fin d → R` is the grid of the Sum-check rounds before the final check.

A summand need not let a verifier compute its constant from queries: the constant may depend on
oracle data that no query reads (design record D14, section 6, item 3). The program is therefore a
capability in addition to `Summand`. `S.FinalEval` holds a verifier program `eval x` over the
oracles of a final claim with statement `x`, and its correctness `eval_eq`: on the oracle data
`o`, the program makes no checks and returns the constant `S.poly x o`.

The final check `E.finalCheck` runs `eval x`, compares the result with the target under the check
`"final"`, and outputs `()` with no oracles. Written in the `protocol` notation, it reads

```
-- E.finalCheck
protocol
  input (t, x)
  verifier runs v := E.eval x
  verifier checks "final" : v = t
  output ()
```

It has no moves and draws no challenge. It accepts exactly the claims in `S.language D 0`
(`decisionOn_finalCheck`). It is therefore perfectly complete from the true final claims
(`finalCheck_perfectlyComplete`, `finalCheck_completeness`) and rejects every final claim outside
the final language with probability one (`finalCheck_rbrSoundness`, `finalCheck_soundness`, both
with error `0`). `S.checkedSumcheck D E n` (`Sumcheck/Relative/Checked.lean`) runs `E.finalCheck`
after the rounds of Sum-check.

## Main definitions

* `Sumcheck.Relative.Summand.FinalEval`: a query program that computes the constant summand of a
  final claim.
* `Sumcheck.Relative.Summand.FinalEval.oracleSummand`, `FinalEval.recordChallenges`,
  `FinalEval.mul`, `FinalEval.eqWeighted`: the programs of plain Sum-check (one query) and of the
  summands that `Summand` builds from others.
* `Sumcheck.Relative.Summand.FinalEval.finalCheck`, `FinalEval.finalCheckDraw`: the final check as
  a `Choreo` script, and its empty challenge sampler.

## Main statements

* `Sumcheck.Relative.Summand.FinalEval.decisionOn_finalCheck`: the final check accepts a final
  claim exactly when the constant summand is the target.
* `Sumcheck.Relative.Summand.FinalEval.finalCheck_perfectlyComplete`,
  `FinalEval.finalCheck_completeness`, `FinalEval.finalCheck_rbrSoundness`,
  `FinalEval.finalCheck_soundness`: the final check is perfectly complete and sound with error
  `0`.

## Implementation notes

* **A verifier program, not an `OracleComp`.** D14 sketched `eval x` as an
  `OracleComp (S.Oracle 0).spec R` with a correctness statement through `simulateQ`. The program is
  a `Choreo.VerifierComp` over the scope of the final claim instead. A `verifier runs` line takes
  a program of this type, and the script runs it as it is. Its pure interpreter
  `VerifierComp.eval` states correctness without oracle simulation and runs under `#eval`. The
  projections send its queries to the oracles through `VerifierComp.run`, which agrees with `eval`
  (`VerifierComp.simulate_run`). `eval_eq` also asks that the program make no checks, which every
  program here satisfies. The contract gives the check a single rejection point, the check
  `"final"`: the verifier rejects exactly when the program's value differs from the target
  (`decisionOn_finalCheck`). A program with checks that always pass would also keep honest
  acceptance, but its checks would add rejection points that the contract does not describe.
* **Extensionality.** A program exists only if the constant `S.poly x o` depends on `o` only
  through the answers of the bundle. This is the extensionality criterion of design record D10,
  applied to the final claim.
* **No moves.** The protocol of the final check is `OracleProtocolSpec.done`. Its verifier never hands
  the prover a challenge, and its only check is `"final"`. Running it after the rounds leaves the
  number of challenges on every path unchanged.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp

namespace Summand

/-- **A query program for the constant summand of a final claim.** For a final claim with
statement `x`, `eval x` is a verifier program over the oracles `S.Oracle 0` that computes the
constant `S.poly x o` from queries to the oracle data `o`. Correctness (`eval_eq`): on the data `o`,
the program makes no checks and returns the value of `S.poly x o` at the empty point.

A summand need not have such a program: the constant may depend on oracle data that no query
reads. The final check after the rounds of Sum-check (`FinalEval.finalCheck`, which
`checkedSumcheck` runs) needs this capability in addition to `S`. For plain Sum-check
(`FinalEval.oracleSummand`) the program is one query, at the empty point. -/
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

/-! ### The final check -/

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} {S : Summand R deg}
  (E : S.FinalEval) {d : ℕ} (D : Fin d → R)

/-- **The final check**, as a `Choreo` script on a final claim `(t, x)` about `S` with input
oracles `o`. The protocol has no moves. The verifier runs the program `E.eval x`, which queries
the oracles, checks that its result is `t` under the name `"final"`, and outputs `()` with no
oracles. The prover's private state has type `W`, which defaults to `Unit`, and the prover keeps
it. The verifier does not depend on `W` (`oracleVerifier_finalCheck`). -/
def finalCheck (W : Type := Unit) :
    OracleScript (R × S.Stmt 0) (S.Oracle 0) Unit OracleBundle.empty OracleProtocolSpec.done W W :=
  protocol
    input (t, x)
    verifier runs v := E.eval x
    verifier checks "final" : v = t
    output ()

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
private state, which the verifier never reads. A composition can therefore store the verifier of
`E.finalCheck` and run the prover of `E.finalCheck W` against it. -/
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

/-- **Perfect completeness of the final check**, for every type `W` of prover state and every
invariant `inv`: from a true final claim, the verifier accepts. The final relation is `Set.univ`:
the stage outputs `()` with no oracles, and the prover keeps its state. -/
theorem finalCheck_perfectlyComplete {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) :
    PerfectlyComplete (E.finalCheck W) (S.relation D inv 0) Set.univ := by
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

/-- **Perfect completeness of the final check as an oracle reduction**, for every challenge
oracle: the reduction of the final check is complete with error `0`
(`finalCheck_perfectlyComplete`). -/
theorem finalCheck_completeness {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles OracleProtocolSpec.done)) :
    (oracleReduction (E.finalCheck W)).completeness oracle (S.relation D inv 0) Set.univ 0 :=
  (E.finalCheck_perfectlyComplete D inv).completeness oracle

/-- The challenge sampler of a stage with no moves, `OracleProtocolSpec.done`, which has no
challenges. -/
def finalCheckDraw :
    (c : ChallengeNode oracleRoles OracleProtocolSpec.done) →
      ProbComp (challengeSpec oracleRoles OracleProtocolSpec.done c) :=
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

end FinalEval

end Summand

end Sumcheck.Relative
