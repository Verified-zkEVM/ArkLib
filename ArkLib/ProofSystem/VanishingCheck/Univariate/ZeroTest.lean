/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.VanishingCheck.Univariate.Residual
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.RoundByRound.Tree
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeOfSoundness
public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness

/-!
# The zero test over a finite domain

The zero test works with univariate polynomials of degree at most `d` over a field `F`. It checks
the claim that a residual `P` vanishes on the points `D.points` of a finite domain `D`. Any finite
domain works, and the roots of unity are the main example. The test reduces this claim to one
evaluation at a random point. Its contract is the quotient test of GWZC19, Lemma 4.5. A
polynomial `f` of degree at most `d` vanishes on the points `D.points` exactly when the nodal
polynomial `Z = ∏ x ∈ D.points, (X - x)` divides it. The prover sends the quotient `t = f / Z`,
which has degree at most `d - |D.points|`, as an oracle. The verifier draws a point `ζ`, computes
`f(ζ)` with the evaluator of `P`, queries `t(ζ)`, and checks `f(ζ) = t(ζ) · Z(ζ)`. The domain
supplies `Z(ζ)` through its certified evaluation `D.evalNodal`, for example `ζ ^ n - 1` on the
`n`-th roots of unity. Written in the `protocol` notation, the stage reads

```
-- zeroTest P D
protocol
  input s, oracles o
  prover sends oracle t : CPolynomial.DegreeLT F (d - D.points.card + 1) := P.quotient D s o
  verifier sends challenge ζ : F
  verifier runs v := (P.evalAt s ζ).mapBundle (OracleMap.fst _ _)
  verifier queries tζ : F := t ζ
  verifier checks "quotient" : v = tζ * D.evalNodal ζ
  output ()
```

The evaluator of `P` queries the input oracles. After the oracle message, the oracles in scope are
the input oracles and `t`, and `OracleMap.fst` sends the evaluator's queries to the input oracles.
The stage outputs `()` with no oracles: acceptance is the whole guarantee.

If `P` vanishes on `D.points`, the honest quotient makes the check pass at every point
(`zeroTest_perfectlyComplete`), whatever the size of the domain. If `P` does not vanish on
`D.points`, no oracle `t` makes `f = t · Z`. The soundness statements assume that the domain has
at most `d` points and that `ζ` is uniform on `F`. Then `t · Z` has degree at most `d`, and the
nonzero polynomial `f - t · Z` vanishes at `ζ` with probability at most `d / |F|`
(`zeroTest_rbrSoundness`). The assumption `|D.points| ≤ d` is necessary. For a larger domain,
the degree bound `d - |D.points|` of the quotient oracle truncates to `0`. For a nonzero constant
`t`, the product `t · Z` has degree `|D.points| > d`. A false claim can then pass with
probability above `d / |F|`. For example, over `ZMod 13` with `d = 0` and `D.points = {0, 1}`,
the false claim `f = 2` with the oracle `t = 1` passes at `ζ = 2` and `ζ = 12`, with probability
`2 / 13`. With witness `Unit`, round-by-round soundness gives knowledge soundness under the same
assumptions, and the straight-line extractor returns `()`
(`zeroTest_nonAdaptiveKnowledgeSoundnessWithExtractor`).

## Relation to the multilinear zero-check

The Sum-check zero-check (`Sumcheck.Summand.zeroCheck`, in
`ArkLib/ProofSystem/Sumcheck/Checked.lean`) checks the same kind of claim for a
multivariate summand `G` on the Boolean cube. Its language is
`Sumcheck.Summand.zeroCheckLanguage`. The zero-check reduction in
`ArkLib/ProofSystem/Sumcheck/ZeroCheck.lean` starts it. The verifier draws a point `τ`
(`Sumcheck.Summand.drawEqPoint`), and the claim becomes that the sum over the cube of
`eq(τ, y) · G(y)` is zero. Sum-check then reduces that sum, and a final check decides the last
claim. For `k` variables over a finite integral domain `R`, with `τ` uniform on `R^k`, the error at
the draw of `τ` is `k / |R|` (`Sumcheck.Summand.drawEqPoint_rbrSoundnessUsing`). The univariate
test instead divides by the nodal polynomial of the domain and checks one evaluation. When the
domain has at most `d` points and `ζ` is uniform on `F`, its error is `d / |F|`.

## Main definitions

* `VanishingCheck.Univariate.Residual.quotient P D s o`: the honest prover's quotient of
  `P.poly s o` by the nodal polynomial of `D.points`.
* `VanishingCheck.Univariate.zeroTestProtocolSpec F D d`: the protocol of the zero test, an oracle
  message and a challenge.
* `VanishingCheck.Univariate.zeroTest P D`: the zero test, as a `Choreo` script.
* `VanishingCheck.Univariate.zeroTestDecoder P D`: the output decoder of the zero test, which
  reads the output witness `()` from every accepted run.

## Main statements

* `VanishingCheck.Univariate.eval_zeroTest`: the zero test makes the one check
  `f(ζ) = t(ζ) · Z(ζ)`.
* `VanishingCheck.Univariate.zeroTest_perfectlyComplete`: the zero test is perfectly complete.
* `VanishingCheck.Univariate.zeroTest_rbrSoundness`: round-by-round soundness with error `d / |F|`
  at a uniform `ζ`, when `|D.points| ≤ d`.
* `VanishingCheck.Univariate.zeroTest_rbrKnowledgeSoundness`: round-by-round knowledge soundness,
  with witness `Unit` and the same error and assumption.
* `VanishingCheck.Univariate.zeroTest_nonAdaptiveKnowledgeSoundnessWithExtractor`: knowledge
  soundness with error `d / |F|` when `|D.points| ≤ d`, with the straight-line extractor that
  returns `()`.
* `VanishingCheck.Univariate.zeroTest_nonAdaptiveKnowledgeSoundness`: knowledge soundness with error
  `d / |F|` when `|D.points| ≤ d`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Lemma 4.5.
-/

@[expose] public section

namespace VanishingCheck.Univariate

open scoped ENNReal ProbabilityTheory Interactive.Choreo.ProtocolNotation
open CompPoly Interactive Interactive.Choreo Interaction OracleComp Polynomial
  FiniteDomainQuotient

variable {F : Type} [Field F] [DecidableEq F] {Stmt : Type} {In : OracleBundle} {d : ℕ}

/-- **The honest quotient** of the claim with statement `s` and oracle data `o`: the quotient of
`P.poly s o` by the monic nodal polynomial of `D.points` (`FiniteDomainQuotient.quotient`). It has
degree at most `d - |D.points|`. If `P.poly s o` vanishes on `D.points`, then `P.poly s o = t · Z`,
where `t` is this quotient and `Z` is the nodal polynomial of `D.points`
(`FiniteDomainQuotient.quotient_identity`). -/
def Residual.quotient (P : Residual F Stmt In d) (D : Domain F) (s : Stmt) (o : In.Data) :
    CPolynomial.DegreeLT F (d - D.points.card + 1) :=
  FiniteDomainQuotient.quotient D.points (P.poly s o)

variable (F) in
/-- **The protocol of the zero test.** The prover sends a polynomial oracle of degree at most
`d - |D.points|`, which answers evaluation queries. The verifier then sends a point of `F`. -/
abbrev zeroTestProtocolSpec (D : Domain F) (d : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (CPolynomial.DegreeLT F (d - D.points.card + 1))
    CPolynomial.DegreeLT.instOracleInterface (OracleProtocolSpec.challenge F .done)

/-- **The zero test** of the residual `P` on the finite domain `D`, as a `Choreo` script on a
statement `s` with input oracles `o`. The prover sends the quotient `t` of `P.poly s o` by the
nodal polynomial of `D.points`, as an oracle. The verifier draws a point `ζ`, runs the evaluator of
`P` at `ζ` on the input oracles, and queries `t` at `ζ`. It then checks under the name
`"quotient"` that the value of `P` is `t(ζ) · D.evalNodal ζ`. It outputs `()` with no oracles. -/
def zeroTest (P : Residual F Stmt In d) (D : Domain F) :
    OracleScript Stmt In Unit OracleBundle.empty (zeroTestProtocolSpec F D d) Unit Unit :=
  protocol
    input s, oracles o
    prover sends oracle t : CPolynomial.DegreeLT F (d - D.points.card + 1) := P.quotient D s o
    verifier sends challenge ζ : F
    verifier runs v := (P.evalAt s ζ).mapBundle (OracleMap.fst _ _)
    verifier queries tζ : F := t ζ
    verifier checks "quotient" : v = tζ * D.evalNodal ζ
    output ()

variable (P : Residual F Stmt In d) (D : Domain F)

/-- On the oracle `t` and the point `ζ`, the zero test makes one check: the value of
`P.poly s o` at `ζ` is `t(ζ) · D.evalNodal ζ`. It outputs `()` with no oracle data. -/
@[simp]
theorem eval_zeroTest (s : Stmt) (o : In.Data) (t : CPolynomial.DegreeLT F (d - D.points.card + 1))
    (ζ : F) :
    (zeroTest P D s).eval o ⟨t, ζ, ⟨⟩⟩ =
      ([⟨"quotient", decide ((P.poly s o).val.eval ζ = t.val.eval ζ * D.evalNodal ζ)⟩],
        (), ()) := by
  simp only [zeroTest, Choreo.eval, VerifierComp.eval_monadBind, VerifierComp.eval_mapBundle,
    VerifierComp.eval_check, VerifierComp.eval_query, VerifierComp.eval_monadPure, OracleMap.fst,
    P.eval_evalAt]
  rw [← CPolynomial.eval_horner_eq_eval ζ t.val]
  rfl

/-- **The decision of the zero test.** On the claim `(s, o)`, the oracle `t` and the point `ζ`,
the verifier accepts exactly when the value of `P.poly s o` at `ζ` is `t(ζ) · D.evalNodal ζ`. On
acceptance it outputs `()` with no oracle data. -/
theorem decisionOn_zeroTest (s : Stmt) (o : In.Data)
    (t : CPolynomial.DegreeLT F (d - D.points.card + 1)) (ζ : F) :
    (oracleVerifier (zeroTest P D)).decisionOn (s, o) ⟨t, ζ, ⟨⟩⟩ =
      if (P.poly s o).val.eval ζ = t.val.eval ζ * D.evalNodal ζ then some ((), ()) else none := by
  rw [oracleVerifier_decisionOn_eq, eval_zeroTest]
  by_cases h : (P.poly s o).val.eval ζ = t.val.eval ζ * D.evalNodal ζ <;> simp [h]

/-- **Perfect completeness of the zero test.** From a claim `(s, o)` whose polynomial vanishes on
`D.points`, every honest run accepts. The honest oracle is the quotient `t` of `f = P.poly s o` by
the nodal polynomial `Z` of `D.points`, and `f = t · Z` (`FiniteDomainQuotient.quotient_identity`).
The check therefore passes at every point `ζ`, where `D.evalNodal ζ = Z(ζ)`
(`Domain.evalNodal_eq`). The output relation is `Set.univ`. Completeness needs no bound on the
size of the domain. -/
theorem zeroTest_perfectlyComplete :
    PerfectlyComplete (zeroTest P D) {x | x.1 ∈ P.language D.points} Set.univ := by
  rintro ⟨s, o⟩ w hrel obs hobs
  simp only [Choreo.jointRun, zeroTest, Choreo.withInputOracles, Choreo.jointRunAux_sendOracle,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨_, ⟨ζ, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id, Function.comp_apply]
  have hq : (P.poly s o).val.eval ζ = (P.quotient D s o).val.eval ζ * D.evalNodal ζ := by
    rw [CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, D.evalNodal_eq, Residual.quotient,
      ← Polynomial.eval_mul, ← quotient_identity D.points (P.poly s o) hrel]
  have hd := eval_zeroTest P D s o (P.quotient D s o) ζ
  simp only [zeroTest, Choreo.eval, Prod.mk.injEq] at hd
  obtain ⟨h₁, -, -⟩ := hd
  refine ⟨?_, trivial⟩
  simp only [h₁, hq, decide_true]
  rfl

section Soundness

variable [Fintype F] [SampleableType F]

/-- **Round-by-round soundness of the zero test**, with error `d / |F|` at the point `ζ`, when the
domain has at most `d` points and `ζ` is uniform. Let `f = P.poly s o` not vanish on `D.points`,
and let `t` be any oracle of degree at most `d - |D.points|`. The oracle message keeps the state
false, since no `t` makes `f = t · Z` for the nodal polynomial `Z` of `D.points`. The check passes
at `ζ` only if `f(ζ) = t(ζ) · Z(ζ)`, which has probability at most `d / |F|`
(`Polynomial.prob_eval_eq_mul_nodal_le`). The bound `|D.points| ≤ d` lets that lemma bound the
degree of `t · Z` by `d`. -/
theorem zeroTest_rbrSoundness (hcard : D.points.card ≤ d) :
    (oracleVerifier (zeroTest P D)).rbrSoundness (P.language D.points) Set.univ
      (fun _ => (d : ℝ≥0∞) / Fintype.card F) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨s, o⟩ hfalse => ?_
  refine .oracleKeep fun t => ?_
  let good (ζ : F) : Prop := (P.poly s o).val.toPoly.eval ζ =
    t.val.toPoly.eval ζ * (Lagrange.nodal D.points id).eval ζ
  refine .oracleChallenge good (fun _ => ?_) fun ζ => .done fun hbad hacc => hbad ?_
  · change Pr{let ζ ← $ᵗ F}[good ζ] ≤ (d : ℝ≥0∞) / Fintype.card F
    exact prob_eval_eq_mul_nodal_le hcard hfalse (natDegree_toPoly_le _) (natDegree_toPoly_le t)
  · rw [oracleVerifier_validAcceptance_iff, eval_zeroTest] at hacc
    have h := of_decide_eq_true (hacc.1 _ List.mem_cons_self)
    rwa [CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, D.evalNodal_eq] at h

/-- **Round-by-round knowledge soundness of the zero test**, with witness `Unit` and the error
`d / |F|` of `zeroTest_rbrSoundness` at `ζ`. It assumes that the domain has at most `d` points and
that `ζ` is uniform. The input relation holds at `(q, ())` when
`q ∈ P.language D.points`, and every output is valid. The extractor returns `()`
(`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`). -/
theorem zeroTest_rbrKnowledgeSoundness (hcard : D.points.card ≤ d) :
    (oracleVerifier (zeroTest P D)).rbrKnowledgeSoundness
      (fun q (_ : Unit) => q ∈ P.language D.points) (fun _ _ out (_ : Unit) => out ∈ Set.univ)
      (fun _ => (d : ℝ≥0∞) / Fintype.card F) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing (zeroTest_rbrSoundness P D hcard)

end Soundness

/-- **The output decoder of the zero test.** The prover's output is `()`. The decoder reads no
claim, reads the output witness `()` from every accepted run, and converts it to `()`. The
residual `P` fixes the degree `d` in the type of the protocol. -/
def zeroTestDecoder (_P : Residual F Stmt In d) (D : Domain F) :
    Extractor.OutputDecoder (roles := oracleRoles) («protocol» := zeroTestProtocolSpec F D d)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit)
      (OracleVerifier.Output Unit OracleBundle.empty) Unit where
  claim _ _ := none
  witness _ _ _ := some ()
  convert _ _ _ := ()

section Knowledge

variable [Fintype F] [SampleableType F]

/-- **Knowledge soundness of the zero test, with its extractor.** The extractor returns the
witness `()` on every run. The error is `d / |F|`, when the domain has at most `d` points and the
game draws `ζ` fresh and uniformly. For every prover and every claim `(s, o)` outside
`P.language D.points`, the runs in which the verifier accepts have probability at most `d / |F|`.

The proof turns `zeroTest_rbrSoundness` into a soundness state function
(`OracleVerifier.rbrSoundnessUsing_iff`), and then into a knowledge state function with witness
`Unit` (`StateFunction.toKnowledgeStateFunction`). It applies
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing` with the
decoder map that returns `()`. Extraction along every transcript returns `()`
(`StateFunction.extractAlong_toKnowledgeStateFunction`). The extractor of the implication is
therefore the constant one. Every path meets one challenge, and the path sum of the errors is
`d / |F|`. -/
theorem zeroTest_nonAdaptiveKnowledgeSoundnessWithExtractor (hcard : D.points.card ≤ d) :
    (oracleVerifier (zeroTest P D)).nonAdaptiveKnowledgeSoundnessWithExtractor
      (.ofStateless ⟨uniformDraw _⟩) {q | q.1 ∈ P.language D.points} Set.univ
      (zeroTestDecoder P D) (fun _ _ _ => OptionT.mk (pure (some ())))
      ((d : ℝ≥0∞) / Fintype.card F) := by
  obtain ⟨S, hS⟩ := (OracleVerifier.rbrSoundnessUsing_iff _ _ _ _ _).mp
    (zeroTest_rbrSoundness P D hcard)
  have h := OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
    (V := oracleVerifier (zeroTest P D)) (inputRelation := {q | q.1 ∈ P.language D.points})
    (outputRelation := Set.univ) (relOut := fun _ _ out (_ : Unit) => out ∈ Set.univ)
    S.toKnowledgeStateFunction (S.locallyBounded_toKnowledgeStateFunction
      (draw := ⟨uniformDraw (zeroTestProtocolSpec F D d)⟩)
      (ε := fun _ => (d : ℝ≥0∞) / Fintype.card F) hS)
    (zeroTestDecoder P D) (fun _ _ _ => some ()) fun _ _ _ _ _ _ _ _ => ⟨(), rfl, trivial⟩
  have hE : S.toKnowledgeStateFunction.oracleStraightLineExtractor (fun _ _ (_ : Unit) => some ()) =
      fun _ _ _ => OptionT.mk (pure (some ())) := by
    funext stmt tr out
    simp only [KnowledgeStateFunction.oracleStraightLineExtractor, Option.bind_some,
      StateFunction.extractAlong_toKnowledgeStateFunction]
  rw [hE, OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff] at h
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff]
  refine AdversaryModel.knowledgeSoundnessWithExtractor_mono h (iSup_le fun path => ?_)
  obtain ⟨t, ζ, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **Knowledge soundness of the zero test**, with error `d / |F|`, when the domain has at most
`d` points and the game draws `ζ` fresh and uniformly. It forgets the extractor of
`zeroTest_nonAdaptiveKnowledgeSoundnessWithExtractor`. -/
theorem zeroTest_nonAdaptiveKnowledgeSoundness (hcard : D.points.card ≤ d) :
    (oracleVerifier (zeroTest P D)).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨uniformDraw _⟩) {q : (Stmt × In.Data) × Unit | q.1 ∈ P.language D.points}
      Set.univ
      (zeroTestDecoder P D) ((d : ℝ≥0∞) / Fintype.card F) :=
  (OracleVerifier.nonAdaptiveKnowledgeSoundness_iff _ _ _ _ _ _).mpr
    ⟨_, (OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff _ _ _ _ _ _ _).mp
      (zeroTest_nonAdaptiveKnowledgeSoundnessWithExtractor P D hcard)⟩

end Knowledge

end VanishingCheck.Univariate
