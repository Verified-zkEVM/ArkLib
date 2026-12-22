/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.DecoderBias
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.FirstHybrid
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.VerifierHop

/-!
# The duplex-sponge Fiat–Shamir main lemma

Each experiment records the chosen statement, salted proof, dependent prover output and
verifier verdict. The observation also includes the ordered public query logs of both phases.
A prover abort returns `none`. The verifier retains the proof and logs on rejection, including
when the wrapper in Hyb₁–Hyb₃ aborts during verification.

This is a standalone formalization of the logged comparison. The zero-knowledge, soundness and
knowledge-soundness theorems of the transformation do not depend on it.

## Main results

* `hyb0_hyb4_tv_le`: the four steps of the logged hybrid comparison.
* `dsfs_canonicalFS_tv_le`: the endpoint comparison with a per-position decoder-bias sum.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.
-/

@[expose] public section

namespace Interactive.DuplexSponge.KeyLemma

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} {δ : Nat}
  {protocol : ProtocolSpec}
  {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U]
  [SampleableType U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

variable (codec : Codec protocol U)

local notation "Adversary" =>
  AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
    (ProtocolSpec.narg (Proof U δ protocol)) ProverOut
local notation "SourceVerifier" =>
  Interactive.Verifier ambient protocol StmtIn StmtOut
local notation:max "capLoss" q:arg "," h:arg =>
  (((q + verifierQueryBound U δ h : ℕ) : ENNReal) ^ 2 /
    (Fintype.card U : ENNReal) ^ SpongeSize.C U)

private theorem ofReal_triangle {α : Type} (x y z : ProbComp α) :
    ENNReal.ofReal (discreteTVDist x z) ≤
      ENNReal.ofReal (discreteTVDist x y) + ENNReal.ofReal (discreteTVDist y z) :=
  (ENNReal.ofReal_le_ofReal (discreteTVDist.triangle _ _ _)).trans ENNReal.ofReal_add_le

/-- The four logged hybrids compare the ideal duplex-sponge game with
salted canonical Fiat–Shamir. With `N = Q + verifierQueryBound U δ H`, the first and last
steps each cost `N² / |U|^C`. Resampling the wrapper's word replies costs at most
`N * bias.max`. Moving to salted Fiat–Shamir keys preserves the distribution exactly. -/
theorem hyb0_hyb4_tv_le
    (haligned : codec.ChallengesAligned) (hpos : ∀ node, 0 < codec.challengeSize node)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec)
    (world : StatefulOracle unifSpec ambient) (V : SourceVerifier) (adv : Adversary)
    (Q : ℕ) (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    ENNReal.ofReal (discreteTVDist (hyb0 world V codec adv) (hyb4 codec world V adv)) ≤
      2 * capLoss Q, H + ENNReal.ofReal
        (((Q + verifierQueryBound U δ H : ℕ) : ℝ) * (bias.max : ℝ)) := by
  have h01 := hyb0_hyb1_tv_le codec haligned hBudget world V adv Q hQ
  have h12 := ENNReal.ofReal_le_ofReal (hyb1_hyb2_tv_le codec hBudget bias world V adv hQ)
  have h23 := discreteTVDist.eq_zero_of_evalDistEq (hyb2_hyb3_evalDistEq world V codec adv)
  have h34 := ofReal_discreteTVDist_hyb3_hyb4_le codec haligned hpos hBudget world V adv hQ
  calc
    _ ≤ ENNReal.ofReal (discreteTVDist (hyb0 world V codec adv) (hyb1 world V codec adv)) +
        ENNReal.ofReal (discreteTVDist (hyb1 world V codec adv) (hyb4 codec world V adv)) :=
      ofReal_triangle _ _ _
    _ ≤ capLoss Q, H +
        (ENNReal.ofReal (discreteTVDist (hyb1 world V codec adv) (hyb2 world V codec adv)) +
          (ENNReal.ofReal (discreteTVDist (hyb2 world V codec adv) (hyb3 world V codec adv)) +
            ENNReal.ofReal (discreteTVDist (hyb3 world V codec adv) (hyb4 codec world V adv)))) :=
      add_le_add h01 (ofReal_triangle _ _ _ |>.trans
        (add_le_add le_rfl (ofReal_triangle _ _ _)))
    _ ≤ capLoss Q, H + (ENNReal.ofReal
        (((Q + verifierQueryBound U δ H : ℕ) : ℝ) * (bias.max : ℝ)) + capLoss Q, H) := by
      rw [h23, ENNReal.ofReal_zero, zero_add]
      exact add_le_add le_rfl (add_le_add h12 h34)
    _ = _ := by rw [two_mul, add_comm (ENNReal.ofReal _) (capLoss Q, H), add_assoc]

/-- The joint endpoint comparison with the decoder-bias sum along a path. Switch to direct
verification before changing the sampler, so verification charges each challenge node along the
path once and the adaptive prover charges at most `Q * bias.max`. -/
theorem dsfs_canonicalFS_tv_le
    (haligned : codec.ChallengesAligned) (hpos : ∀ node, 0 < codec.challengeSize node)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec)
    (world : StatefulOracle unifSpec ambient) (V : SourceVerifier) (adv : Adversary)
    (Q : ℕ) (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    ENNReal.ofReal (discreteTVDist (hyb0 world V codec adv) (hyb4 codec world V adv)) ≤
      2 * capLoss Q, H + ENNReal.ofReal ((Q : ℝ) * (bias.max : ℝ) + (bias.total : ℝ)) := by
  let direct := nativeWordGameThen codec world (wordSampler codec) (directWordProgram codec V adv)
    (fun x _ _ => pure x)
  have h01 := hyb0_hyb1_tv_le codec haligned hBudget world V adv Q hQ
  have h1d : ENNReal.ofReal (discreteTVDist (hyb1 world V codec adv) direct) ≤ capLoss Q, H :=
    ofReal_discreteTVDist_wordHybrid_directWordGameThen_le codec haligned hpos hBudget world
      (wordSampler codec) (fun _ => le_rfl) V adv hQ
  have hd4 : discreteTVDist direct (hyb4 codec world V adv) ≤
      (Q : ℝ) * (bias.max : ℝ) + (bias.total : ℝ) := by
    let : ∀ node : ChallengeNode plainRoles protocol,
        SampleableType (Move plainRoles (node.val.position protocol)) :=
      ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)›
    have heq := hyb4_evalDistEq_directWord codec world V adv
    exact (discreteTVDist.triangle _ _ _).trans
      (by rw [discreteTVDist.eq_zero_of_evalDistEq heq.symm, add_zero]
          exact directWordGame_word_challenge_tv_le codec bias world V adv hQ)
  calc
    _ ≤ ENNReal.ofReal (discreteTVDist (hyb0 world V codec adv) (hyb1 world V codec adv)) +
        ENNReal.ofReal (discreteTVDist (hyb1 world V codec adv) (hyb4 codec world V adv)) :=
      ofReal_triangle _ _ _
    _ ≤ capLoss Q, H + (capLoss Q, H +
        ENNReal.ofReal ((Q : ℝ) * (bias.max : ℝ) + (bias.total : ℝ))) :=
      add_le_add h01 ((ofReal_triangle _ direct _).trans
        (add_le_add h1d (ENNReal.ofReal_le_ofReal hd4)))
    _ = _ := by rw [two_mul, add_assoc]

end Interactive.DuplexSponge.KeyLemma
