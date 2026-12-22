/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Schedule
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.HonestTranscript

/-!
# Honest transcripts of the batched Binius64 opening

The mask challenge, if present, is handled before the shared prover schedule. The observed
polynomials are those of the executable opening on the observed sumcheck challenges.

## Main definitions

* `suffixRoundStep`
* `suffixWordStep`
* `SuffixIsHonest`
* `replaySuffix`

## Main statements

* `run_suffixProver_eq_replaySuffix`
* `replaySuffix_isHonest`
* `suffixSchedule_balanced`
* `suffix_honestRounds`
* `suffix_rounds_eq_prove_rounds`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched
open Interactive Interaction OracleComp OracleSpec
open Interaction.TwoParty.Lens

variable {F : Type} [CommRing F] [BEq F] [LawfulBEq F]

/-- Sumcheck round-message specialization for the batched suffix statement. -/
abbrev suffixRoundStep (config : Config) (stmt : SuffixStatement F config)
    (witness : RoundWitness F config) :=
  Opening.sumcheckRoundMessage (multiplierTable config (combinedTransparents stmt.relation))
    (witnessTable config (prepareRoundOracles witness stmt.relation) (stmt.mask.map Prod.snd))

/-- Next-word specialization for the batched suffix statement and input oracles. -/
abbrev suffixWordStep (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config) :=
  nextWord config twiddle (prepareInputs input) (stmt.mask.map Prod.snd)

/-- The suffix transcript follows the actual prover's sumcheck and oracle computations. -/
def SuffixIsHonest (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (tr : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config))) : Prop :=
  Opening.IsHonestWith (suffixRoundStep config stmt witness)
    (suffixWordStep config twiddle stmt input) (suffixSchedule config) ⟨#[], none⟩ tr

/-- Replay the suffix strategy under arbitrary draws of the scheduled challenges. -/
def replaySuffix {m : Type → Type} [Monad m] (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (draw : Opening.Draw m F (suffixSchedule config)) :
    m (OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config))) :=
  Opening.transcriptWith (suffixRoundStep config stmt witness)
    (suffixWordStep config twiddle stmt input) (suffixSchedule config) ⟨#[], none⟩ draw

/-- The library runner for the actual suffix prover agrees with replay under the same draws. -/
theorem run_suffixProver_eq_replaySuffix {m : Type → Type} [Monad m] [LawfulMonad m]
    [DecidableEq F] (impl : QueryImpl unifSpec m) (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (draw : Opening.Draw m F (suffixSchedule config)) :
    run (Opening.protocolSpecOf F (suffixSchedule config))
        (((suffixProof config twiddle).prover stmt input witness).simulate impl)
        (sampler oracleRoles (Opening.protocolSpecOf F (suffixSchedule config)) draw) =
      (do
        let tr ← replaySuffix config twiddle stmt input witness draw
        pure ⟨tr, (((), ()), ()), ()⟩) :=
  Opening.run_honestStrategyWith_eq impl _ _ _ _ _

/-- Every transcript in the support of suffix replay is honest for the supplied witness. -/
theorem replaySuffix_isHonest {ι : Type} {spec : OracleSpec ι}
    (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (draw : Opening.Draw (OracleComp spec) F (suffixSchedule config))
    (tr : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config)))
    (h : tr ∈ support (replaySuffix config twiddle stmt input witness draw)) :
    SuffixIsHonest config twiddle stmt input witness tr :=
  Opening.mem_support_transcriptWith _ _ _ _ _ tr h

/-- The batched suffix schedule has balanced polynomial and challenge counts. -/
theorem suffixSchedule_balanced (config : Config) :
    Opening.Balanced (suffixSchedule config) 0 0 := by
  have h := Opening.schedule_balanced config.toFri
  cases hMasked : isMasked config with
  | false => simpa only [unmasked_suffixSchedule config hMasked] using h
  | true =>
    rw [masked_schedule config hMasked] at h
    exact (Opening.balanced_add_iff (suffixSchedule config) 0 0 1).mp h.2

/-- Both masked and unmasked honest suffixes send the same round array as executable proving,
using the sumcheck challenges observed by the verifier. -/
theorem suffix_honestRounds (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (tr : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config)))
    (hProfile : hasOpeningProfile config = true)
    (hHonest : SuffixIsHonest config twiddle stmt input witness tr) :
    let data := Opening.viewData (suffixSchedule config)
      (toView (Opening.protocolSpecOf F (suffixSchedule config)) tr)
    data.rounds.toArray = CompressedSumcheck.honestRounds
      (multiplierTable config (combinedTransparents stmt.relation))
      (witnessTable config (prepareRoundOracles witness stmt.relation) (stmt.mask.map Prod.snd))
      data.challenges.toArray := by
  let view := toView (Opening.protocolSpecOf F (suffixSchedule config)) tr
  have hCount := (Opening.viewData_lengths (suffixSchedule config) view).1
  exact Opening.honestRounds_of_isHonest (suffixWordStep config twiddle stmt input) _ _
    (suffixSchedule config) tr (suffixSchedule_balanced config)
    (hCount.symm.trans (suffix_view_lengths config hProfile view).1) hHonest

/-- If the array prover succeeds on the same supplied input words and challenges, its proof
contains exactly the honest interactive suffix's sumcheck messages. -/
theorem suffix_rounds_eq_prove_rounds (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (tr : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config)))
    (hProfile : hasOpeningProfile config = true)
    (hHonest : SuffixIsHonest config twiddle stmt input witness tr)
    (proof : Batched.Proof F) :
    let data := Opening.viewData (suffixSchedule config)
      (toView (Opening.protocolSpecOf F (suffixSchedule config)) tr)
    Batched.prove config twiddle (prepareRoundOracles witness stmt.relation)
        (Array.ofFn fun i => Array.ofFn (input i)) (stmt.mask.map Prod.snd)
        data.challenges.toArray = some proof →
      data.rounds.toArray = proof.messages.rounds := by
  let data := Opening.viewData (suffixSchedule config)
    (toView (Opening.protocolSpecOf F (suffixSchedule config)) tr)
  let prepared := prepareRoundOracles witness stmt.relation
  let γ := stmt.mask.map Prod.snd
  change Batched.prove config twiddle prepared (prepareInputs input) γ
    data.challenges.toArray = some proof → data.rounds.toArray = proof.messages.rounds
  intro hProve
  have hRounds := suffix_honestRounds config twiddle stmt input witness tr hProfile hHonest
  change data.rounds.toArray = CompressedSumcheck.honestRounds
    (multiplierTable config (combinedTransparents stmt.relation))
    (witnessTable config prepared γ) data.challenges.toArray at hRounds
  rw [← prepareRoundOracles_transparents witness stmt.relation] at hRounds
  unfold Batched.prove at hProve
  split at hProve
  · contradiction
  · cases hFri : AdditiveFri.Batch.prove config twiddle (prepareInputs input)
        (γ.toArray ++ data.challenges.toArray) with
    | none => simp [hFri] at hProve
    | some folds =>
      simp only [hFri] at hProve
      rw [← Option.some.inj hProve]
      exact hRounds

end Binius.Binius64.Batched
