/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors, Yuxi Zheng, Chung Thai Nguyen, Michele Orrù
-/

import ArkLib.OracleReduction.Security.RoundByRound
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-! Proof systems with non-Boolean witnesses and a fixed-statement soundness bound. -/

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory QueryImpl

section

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
  {n : ℕ} {pSpec : ProtocolSpec n} [∀ i, SampleableType (pSpec.Challenge i)]
  (relation : Set (Nat × Nat)) (verifier : Verifier oSpec Nat Bool pSpec)

-- Proof-system witnesses need not be Boolean.
example : Prop := Proof.knowledgeSoundness init impl relation verifier 0

example : Prop := Proof.rbrKnowledgeSoundness init impl relation verifier (fun _ => 0)

example (rel : Set (Nat × Nat)) :
    (Verifier.id : Verifier oSpec Nat Nat _).knowledgeSoundness init impl rel rel 0 :=
  Verifier.id_knowledgeSoundness init impl

end

namespace FixedStatementTest

abbrev coinSpec : OracleSpec Unit := Unit →ₒ Bool
def bitInit : ProbComp Bool := $ᵗ Bool
def bitImpl : QueryImpl coinSpec (StateT Bool ProbComp) where
  toFun _ := get
def coin : OracleComp coinSpec Bool := query (spec := coinSpec) ()

def bitVerifier : Verifier coinSpec Bool Bool (!p[]) where
  verify x _ := (fun h => decide (x = h)) <$>
    (OptionT.lift coin : OptionT (OracleComp coinSpec) Bool)

-- A fixed statement can match the sampled oracle bit with probability at most one half.
theorem nonadaptive_bound :
    bitVerifier.soundness bitInit bitImpl (∅ : Set Bool) {true} (1 / 2) := by
  intro WitIn WitOut witIn prover x _hx
  let pImpl := bitImpl + challengeQueryImpl (pSpec := (!p[] : ProtocolSpec 0))
  have hInv : ∀ b : Bool, QueryImpl.PreservesInv pImpl (· = b) := by
    intro b q
    rcases q with _ | ⟨i, _⟩
    · intro σ₀ hσ z hz
      simp_all [pImpl, bitImpl]
    · exact i.val.elim0
  have key : ∀ {T : Type} (Y : Bool → ProbComp (T × Bool)),
      (∀ a, ∀ p ∈ support (Y a), p.2 = a) →
      Pr{let a ← (liftM ($ᵗ Bool : ProbComp Bool) : OptionT ProbComp Bool)
         let z ← (OptionT.mk ((fun p => some (p.1, decide (x = p.2))) <$> Y a) :
            OptionT ProbComp (T × Bool))}[z.2 = true] * 2 ≤ 1 := by
    intro T Y hY
    have hmk3 : ∀ a, ((fun z => z.2 = true) <$> (OptionT.mk
        ((fun p => some (p.1, decide (x = p.2))) <$> Y a) : OptionT ProbComp (T × Bool))) =
        OptionT.lift ((fun p => x = p.2) <$> Y a) := by
      intro a
      apply OptionT.ext
      simp [OptionT.run_lift]
    have hlift : ∀ {α β : Type} (m : ProbComp α) (Z : α → ProbComp β),
        ((liftM m : OptionT ProbComp α) >>= fun a => OptionT.lift (Z a)) =
          OptionT.lift (m >>= Z) := by
      intro α β m Z
      apply OptionT.ext
      simp [OptionT.run_bind, OptionT.run_lift, Option.elimM]
    have hpl : ∀ W : ProbComp Prop, prEvent (OptionT.lift W) = prEvent W := by
      intro W
      simpa only [id_map'] using OptionT.prEvent_lift W (fun p => p)
    simp only [hmk3, hlift, hpl]
    have hb := prEvent_bind_le_prEvent_of_forall_eq_zero (m := ProbComp) ($ᵗ Bool)
      (fun a => (fun p => x = p.2) <$> Y a) (fun a => x = a) (fun y => y) (by
        intro a ha
        simp only [id_map']
        exact prEvent_eq_zero_of_forall_mem_support (Y a) (fun p => x = p.2)
          (fun p hp h => ha (h.trans (hY a p hp))))
    simp only [id_map'] at hb
    calc
      _ * 2 ≤ Pr{let a ← ($ᵗ Bool : ProbComp Bool)}[x = a] * 2 := by gcongr
      _ ≤ 1 := by
        simp only [SampleableType.prEvent_uniformSample, Fintype.univ_bool,
          Fintype.card_bool, Nat.cast_ofNat]
        have hc : (Finset.filter (Eq x) ({true, false} : Finset Bool)).card = 1 := by
          cases x <;> decide
        rw [hc, Nat.cast_one, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  have h := key (fun a => (simulateQ pImpl (prover.run x witIn)).run a)
    (fun a p hp => simulateQ_run_preservesInv _ _ (hInv a) _ a rfl p hp)
  simpa [pImpl, bitVerifier, bitImpl, bitInit, coin, Reduction.run_run_eq_bind,
    Verifier.run, OptionT.run_map, OptionT.run_lift,
    QueryImpl.simulateQ_add_liftM_left, QueryImpl.addLift_def, liftComp_eq_liftM,
    StateT.run_map, StateT.run_bind] using h

end FixedStatementTest
