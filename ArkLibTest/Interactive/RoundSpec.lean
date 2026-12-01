/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.FiatShamir.RoundSpec

/-! Two rounds with different message types and four possible challenges in each round. -/

namespace Interactive.Tests.RoundSpec

open Interaction PFunctor FreeM OracleSpec OracleComp Oracle
open scoped ENNReal

private abbrev rounds : Interactive.RoundSpec 2 where
  Message := Fin.cons Bool fun _ => Fin 3
  Challenge _ := Fin 4

private def path : Path rounds.protocol := ⟨true, (), (2 : Fin 3), (), ()⟩

example : rounds.pathEquiv path 0 = true := rfl
example : rounds.pathEquiv path 1 = (2 : Fin 3) := rfl

private def transcript : Transcript plainSig rounds.protocol :=
  ⟨true, (3 : Fin 4), (2 : Fin 3), (1 : Fin 4), ()⟩

example : rounds.transcriptEquiv transcript 0 = (true, 3) := rfl
example : rounds.transcriptEquiv transcript 1 = ((2 : Fin 3), 1) := rfl
example : transcript.path = path := rfl

example (p : Path rounds.protocol) : (challengeNodesOn plainSig rounds.protocol p).card = 2 :=
  rounds.card_challengeNodesOn p

private def input : PromiseRelation Unit where
  Witness _ := Unit
  rel _ _ := False

private def output (_ : Path rounds.protocol) : PromiseRelation (Fin 4) where
  Witness _ := Unit
  rel t _ := t = 0

-- The verifier returns the second challenge. A false statement succeeds exactly when it is zero.
private def verifier : Verifier []ₒ rounds.protocol Unit (fun _ => Fin 4) where
  decide _ _ view := pure view.1.2.2.2.1

private def state (world : StatefulOracle []ₒ) :
    StateFunction plainSig rounds.protocol Unit input.admissible input.language
      (fun stmt tr => verifier.validAcceptance world.impl stmt tr (output tr.path).language) where
  toFun {_} sp history _ := match sp, history with
    | .down _ (.down _ (.down _ (.down _ _))), hist => hist.2.2.2.1.1 = (0 : Fin 4)
    | _, _ => False
  root _ _ h := h.elim
  send sp _ _ h := by
    cases sp with
    | root => exact fun _ _ => id
    | down _ tail =>
      cases tail with
      | root => contradiction
      | down _ tail =>
        cases tail with
        | root => exact fun _ _ => id
        | down _ tail =>
          cases tail with
          | root => contradiction
          | down _ tail => cases tail
  leaf sp hist stmt h := by
    cases sp with | down _ sp =>
      cases sp with | down _ sp =>
        cases sp with | down _ sp =>
          cases sp with | down _ sp =>
            cases sp
            rcases hist with ⟨⟨m, hm⟩, ⟨x, hx⟩, ⟨m', hm'⟩, ⟨y, hy⟩, ⟨⟩⟩
            subst_vars
            rintro accept
            obtain ⟨s, t, final, ht, _, hz⟩ := (verifier.validAcceptance_iff_support ..).mp accept
            change (some t, final) ∈ support (pure (some (show Fin 4 from y), s) : ProbComp _) at ht
            rw [support_pure, Set.mem_singleton_iff] at ht
            exact h ((Option.some.inj (congrArg Prod.fst ht)).symm.trans hz)

private theorem rbr (world : StatefulOracle []ₒ) :
    verifier.rbrSoundness world.impl input output (challengeQueryImpl plainSig rounds.protocol)
      (fun _ => 1 / 4) := by
  refine ⟨state world, ?_⟩
  intro stmt _ _ a next sp h hist
  cases sp with
  | root => contradiction
  | down _ sp =>
    cases sp with
    | root =>
      change 𝒟[id <$> ($ᵗ Fin 4 : ProbComp (Fin 4))]
        (Set.ofPred fun _ : Fin 4 => ¬ False ∧ False) ≤ _
      simp
    | down _ sp =>
      cases sp with
      | root => contradiction
      | down _ sp =>
        cases sp with
        | root =>
          change 𝒟[id <$> ($ᵗ Fin 4 : ProbComp (Fin 4))] _ ≤ _
          rw [LawfulFunctor.id_map]
          calc
            _ ≤ 𝒟[($ᵗ Fin 4 : ProbComp (Fin 4))] {0} := by
              apply MeasureTheory.measure_mono
              rintro x ⟨_, hx⟩
              exact hx
            _ = _ := by
              rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin, one_div]
              rfl
        | down _ sp => cases sp

-- One adversarial query and two completion queries give an SR error of at most three quarters.
open Classical in
example (world : StatefulOracle []ₒ) :
    verifier.srSoundness world (fun _ => True) input output 1 (3 / 4) := by
  convert Verifier.srSoundness_of_rbrSoundness_rounds_uniform (rounds := rounds)
    (world := world) (counts := fun _ => True) (Q := 1) (rbr world)
    (fun _ => trivial) (fun _ => le_rfl) using 1
  norm_num [div_eq_mul_inv]

end Interactive.Tests.RoundSpec
