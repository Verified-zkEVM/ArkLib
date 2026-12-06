/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.FiatShamir.RoundSpec
import ArkLib.Interactive.Legacy.RoundSpec

/-! Fixed-round paths, challenge-node equality, legacy indices, and a state-restoration bound. -/

namespace Interactive.Tests.RoundSpec

open Interaction PFunctor FreeM OracleSpec OracleComp Oracle
open scoped ENNReal

private abbrev rounds : Interactive.RoundSpec 2 where
  Message := Fin.cons Bool fun _ => Fin 3
  Challenge _ := Fin 4

private def path : Path rounds.protocol := ⟨true, (), (2 : Fin 3), (), ()⟩

example : (rounds.pathEquiv path).1 0 = true := rfl
example : (rounds.pathEquiv path).1 1 = (2 : Fin 3) := rfl
example : (rounds.pathEquiv path).2 = () := rfl

private def transcript : Generic.Transcript plainRoles rounds.protocol :=
  ⟨true, (3 : Fin 4), (2 : Fin 3), (1 : Fin 4), ()⟩

example : (rounds.transcriptEquiv transcript).1 0 = (true, 3) := rfl
example : (rounds.transcriptEquiv transcript).1 1 = ((2 : Fin 3), 1) := rfl
example : (rounds.transcriptEquiv transcript).2 = () := rfl
example : transcript.path = path := rfl

example (path : Path rounds.protocol) : (challengeNodesOn plainRoles rounds.protocol path).card =
    2 :=
  rounds.card_challengeNodesOn path

private abbrev schnorrShape : Interactive.RoundSpec 1 where
  Message _ := Bool
  Challenge _ := Fin 4
  finalMessage := some (Fin 5)

private def schnorrPath : Path schnorrShape.protocol := ⟨true, (), (4 : Fin 5), ()⟩

private def schnorrTranscript : Generic.Transcript plainRoles schnorrShape.protocol :=
  ⟨true, (3 : Fin 4), (4 : Fin 5), ()⟩

example : (schnorrShape.pathEquiv schnorrPath).1 0 = true := rfl
example : (schnorrShape.pathEquiv schnorrPath).2 = (4 : Fin 5) := rfl
example : (schnorrShape.transcriptEquiv schnorrTranscript).1 0 = (true, 3) := rfl
example : (schnorrShape.transcriptEquiv schnorrTranscript).2 = (4 : Fin 5) := rfl
example : schnorrTranscript.path = schnorrPath := rfl
example : (challengeNodesOn plainRoles schnorrShape.protocol schnorrPath).card = 1 :=
  schnorrShape.card_challengeNodesOn schnorrPath

private instance (i : Fin 2) : DecidableEq (rounds.Message i) :=
  Fin.cases (inferInstanceAs (DecidableEq Bool))
    (fun _ => inferInstanceAs (DecidableEq (Fin 3))) i

private def firstChallenge (m : Bool) : ChallengeNode plainRoles rounds.protocol :=
  ⟨.inr ⟨m, .inl ()⟩, rfl⟩

private def secondChallenge (m : Bool) (x : Fin 3) : ChallengeNode plainRoles rounds.protocol :=
  ⟨.inr ⟨m, .inr ⟨(), .inr ⟨x, .inl ()⟩⟩⟩, rfl⟩

run_cmd do
  unless decide (firstChallenge true = firstChallenge true) &&
      decide (firstChallenge true ≠ firstChallenge false) &&
      decide (firstChallenge true ≠ secondChallenge true 2) &&
      decide (secondChallenge true 2 ≠ secondChallenge true 0) do
    throwError "challenge-node equality should compare rounds and their preceding messages"

private def legacySpec (m : ℕ) : ProtocolSpec m where
  dir i := if (i : ℕ) % 2 = 0 then .P_to_V else .V_to_P
  «Type» i := Fin (i + 2)

example : (Legacy.toRoundSpec 2 false (legacySpec 4)).Message 1 = Fin 4 := rfl
example : (Legacy.toRoundSpec 2 false (legacySpec 4)).Challenge 1 = Fin 5 := rfl
example : (Legacy.toRoundSpec 2 false (legacySpec 4)).finalMessage = none := rfl
example : (Legacy.toRoundSpec 2 true (legacySpec 5)).Message 1 = Fin 4 := rfl
example : (Legacy.toRoundSpec 2 true (legacySpec 5)).Challenge 1 = Fin 5 := rfl
example : (Legacy.toRoundSpec 2 true (legacySpec 5)).finalMessage = some (Fin 6) := rfl

example : Legacy.protocol (legacySpec 4) = (Legacy.toRoundSpec 2 false (legacySpec 4)).protocol :=
  Legacy.protocol_toRoundSpec 2 false (legacySpec 4)
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)
    (by intro h; cases h)

example : Legacy.protocol (legacySpec 5) = (Legacy.toRoundSpec 2 true (legacySpec 5)).protocol :=
  Legacy.protocol_toRoundSpec 2 true (legacySpec 5)
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)
    (by intro _; simp [legacySpec])

private def input : Relation Unit where
  Witness _ := Unit
  rel _ _ := False

private def output (_ : Path rounds.protocol) : Relation (Fin 4) where
  Witness _ := Unit
  rel t _ := t = 0

-- The verifier returns the second challenge. A false statement succeeds exactly when that
-- challenge is zero.
private def verifier : Verifier []ₒ rounds.protocol Unit (fun _ => Fin 4) where
  decide _ _ view := pure view.1.2.2.2.1

private def state (world : StatefulOracle unifSpec []ₒ) :
    StateFunction plainRoles rounds.protocol Unit input.language
      (fun stmt tr => verifier.validAcceptance world.impl stmt tr (output tr.path).language) where
  toFun {_} pathPrefix history _ := match pathPrefix, history with
    | .down _ (.down _ (.down _ (.down _ _))), hist => hist.2.2.2.1.1 = (0 : Fin 4)
    | _, _ => False
  emptyTranscript _ h := h.elim
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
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
  fullTranscript pathPrefix hist stmt h := by
    cases pathPrefix with | down _ pathPrefix =>
      cases pathPrefix with | down _ pathPrefix =>
        cases pathPrefix with | down _ pathPrefix =>
          cases pathPrefix with | down _ pathPrefix =>
            cases pathPrefix
            rcases hist with ⟨⟨m, hm⟩, ⟨x, hx⟩, ⟨m', hm'⟩, ⟨y, hy⟩, ⟨⟩⟩
            subst_vars
            rintro accept
            obtain ⟨s, t, final, ht, _, hz⟩ := (verifier.validAcceptance_iff_support ..).mp accept
            change (some t, final) ∈ support (pure (some (show Fin 4 from y), s) : ProbComp _) at ht
            rw [support_pure, Set.mem_singleton_iff] at ht
            exact h ((Option.some.inj (congrArg Prod.fst ht)).symm.trans hz)

private theorem rbr (world : StatefulOracle unifSpec []ₒ) [Nonempty world.State] :
    verifier.rbrSoundness world.impl input.language (Relation.Family.language output)
      (challengeQueryImpl plainRoles rounds.protocol)
      (fun _ => 1 / 4) := by
  refine ⟨state world, ?_⟩
  intro stmt _ a next pathPrefix h hist
  cases pathPrefix with
  | root => contradiction
  | down _ pathPrefix =>
    cases pathPrefix with
    | root =>
      change 𝒟[id <$> ($ᵗ Fin 4 : ProbComp (Fin 4))]
        (Set.ofPred fun _ : Fin 4 => ¬ False ∧ False) ≤ _
      simp
    | down _ pathPrefix =>
      cases pathPrefix with
      | root => contradiction
      | down _ pathPrefix =>
        cases pathPrefix with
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
        | down _ pathPrefix => cases pathPrefix

-- One adversarial query and two challenge nodes on the completion path give an SR error of at
-- most three quarters.
example (world : StatefulOracle unifSpec []ₒ) :
    verifier.srSoundness world (fun _ => True) input.language
      (Relation.Family.language output) 1 (3 / 4) := by
  let : Nonempty world.State := ⟨Classical.choose (OracleComp.support_nonempty world.init)⟩
  convert Verifier.srSoundness_of_rbrSoundness_rounds_uniform (rounds := rounds)
    (world := world) (counts := fun _ => True) (Q := 1) (rbr world)
    (fun _ => trivial) (fun _ => le_rfl) using 1
  norm_num [div_eq_mul_inv]

end Interactive.Tests.RoundSpec
