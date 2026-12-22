/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.Binius64
import ArkLib.ProofSystem.RingSwitching.PrefixHead

/-!
# Headline statement and axiom checks for Binius64

Pins the types of every headline security theorem and read-back connection theorem across
`ArkLib.ProofSystem.Binius.Binius64` and `ArkLib.ProofSystem.RingSwitching.PrefixHead`, and
verifies that all depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`.

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

namespace Binius.Binius64.StatementsCheck

/--
info: @CompressedSumcheck.RoundMessage.evaluate_eq_omitCoeff : ∀ {F : Type} [inst : CommRing F]
  [inst_1 : DecidableEq F]
  (msg : CompressedSumcheck.RoundMessage F) (claim challenge : F),
  msg.evaluate claim challenge =
    Sumcheck.Impl.Representation.evaluate F 2
      ((Sumcheck.Codec.omitCoeff 2).decode (Sumcheck.Rule.grid ![0, 1]) claim msg.toCodec) challenge
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.CompressedSumcheck.RoundMessage.evaluate_eq_omitCoeff

/--
info: Opening.rbrKnowledgeSoundness : ∀ (config : AdditiveFri.Config) [NeZero config.logInvRate],
  config.IsValid →
    FitsGhash config.logLength →
      (Opening.verifier config gaoMateerTwiddle).rbrKnowledgeSoundness
        (Opening.productClaimProximity config)
        (fun x x_1 x_2 x_3 ↦ True) (Opening.openingRbrError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.rbrKnowledgeSoundness

/--
info: Opening.nonAdaptiveKnowledgeSoundness : ∀ (config : AdditiveFri.Config) [NeZero
  config.logInvRate],
  config.IsValid →
    FitsGhash config.logLength →
      ∀ {ProverOut : Interactive.OracleTranscript (Opening.protocolSpec Ghash config) → Type},
        (Opening.verifier config gaoMateerTwiddle).nonAdaptiveKnowledgeSoundness
          (StatefulOracle.ofStateless
            (Interactive.challengeQueryImpl Interactive.oracleRoles (Opening.protocolSpec Ghash
              config)))
          {z | Opening.productClaimProximity config z.1 z.2} Set.univ
            Interactive.OracleVerifier.acceptanceDecoder
          (⨆ path,
            ∑ node ∈ Interactive.challengeNodesOn Interactive.oracleRoles (Opening.protocolSpec
              Ghash config) path,
              Opening.openingRbrError config node)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.nonAdaptiveKnowledgeSoundness

/--
info: Opening.oracleProof_perfectCompleteness : ∀ (config : AdditiveFri.Config)
  (oracle :
    StatefulOracle unifSpec (Interactive.challengeSpec Interactive.oracleRoles (Opening.protocolSpec
      Ghash config))),
  Interactive.OracleReduction.completeness (Opening.oracleProof config gaoMateerTwiddle) oracle
    (Opening.productClaimRelation config) Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Opening.oracleProof_perfectCompleteness

/--
info: @RingSwitching.PrefixHead.prefixWeight_fullCube : ∀ {L : Type} [inst : Field L] {m : ℕ} (z :
  Fin m → L)
  (surplus : Fin 0 → L) (y : RingSwitching.Packing.TensorPrefix.Computable.Cube m),
  RingSwitching.PrefixHead.prefixWeight (2 ^ m) z surplus y =
    RingSwitching.Packing.TensorPrefix.Computable.eqWeight y z
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.prefixWeight_fullCube

/--
info: @RingSwitching.PrefixHead.headVerify_honestColumns : ∀ {K L : Type} [inst : Field K] [inst_1 :
  Field L]
  [inst_2 : Algebra K L] {κ m s : ℕ} (B : RingSwitching.PrefixHead.ComputableBasis K L κ) [inst_3 :
    DecidableEq L]
  (nPack : ℕ) (zLow : Fin κ → L) (z : Fin m → L) (surplus : Fin s → L) (challenge : Fin κ → L)
  (packed : RingSwitching.Packing.TensorPrefix.Computable.Cube m → L),
  RingSwitching.PrefixHead.headVerify B zLow (RingSwitching.PrefixHead.sourceEvaluation B nPack zLow
    z surplus packed)
      (RingSwitching.PrefixHead.honestColumns B nPack z surplus packed) challenge =
    some (∑ y, packed y * RingSwitching.PrefixHead.multiplierTable B nPack z surplus challenge y)
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.headVerify_honestColumns

/--
info: @RingSwitching.PrefixHead.head_perfectCompleteness : ∀ {K L : Type} [inst : Field K] [inst_1 :
  Field L]
  [inst_2 : Algebra K L] {κ m s : ℕ} [inst_3 : DecidableEq L] (B :
    RingSwitching.PrefixHead.ComputableBasis K L κ)
  (I : Interactive.OracleBundle) (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L)
  (oracle :
    StatefulOracle unifSpec
      (Interactive.challengeSpec Interactive.oracleRoles (RingSwitching.PrefixHead.headProtocolSpec
        κ L)))
  (bind : optParam (I.Data → (RingSwitching.Packing.TensorPrefix.Computable.Cube m → L) → Prop) fun
    x x_1 ↦ True),
  (RingSwitching.PrefixHead.head B I).completeness oracle
    {p |
      p.1.1.nPack = nPack ∧
        p.1.1.z = z ∧
          p.1.1.surplus = surplus ∧
            bind p.1.2 p.2 ∧
              p.1.1.value =
                RingSwitching.PrefixHead.sourceEvaluation B p.1.1.nPack p.1.1.zLow p.1.1.z
                  p.1.1.surplus p.2}
    {p |
      bind p.1.2 p.2 ∧ p.1.1.fst = ∑ y, p.2 y * RingSwitching.PrefixHead.multiplierTable B nPack z
        surplus p.1.1.snd y}
    0
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.head_perfectCompleteness

/--
info: @RingSwitching.PrefixHead.prob_batchColumns_eq_le : ∀ {K L : Type} [inst : Field K] [inst_1 :
  Field L]
  [inst_2 : Algebra K L] {κ : ℕ} [inst_3 : Fintype L] [inst_4 : SampleableType L]
  (B : RingSwitching.PrefixHead.ComputableBasis K L κ) {columns other : Fin (2 ^ κ) → L},
  columns ≠ other →
    Pr{let row ←
            $ᵗ
                (Fin κ →
                  L)}[RingSwitching.PrefixHead.batchColumns B columns row =
          RingSwitching.PrefixHead.batchColumns B other row] ≤
      ↑(↑κ / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.prob_batchColumns_eq_le

/--
info: @RingSwitching.PrefixHead.head_rbrKnowledgeSoundness : ∀ {K L : Type} [inst : Field K] [inst_1
  : Field L]
  [inst_2 : Algebra K L] {κ m s : ℕ} (B : RingSwitching.PrefixHead.ComputableBasis K L κ) [inst_3 :
    DecidableEq L]
  [inst_4 : Fintype L] [inst_5 : SampleableType L] (I : Interactive.OracleBundle)
  (bind : I.Data → (RingSwitching.Packing.TensorPrefix.Computable.Cube m → L) → Prop),
  (∀ (d : I.Data) (w₁ w₂ : RingSwitching.Packing.TensorPrefix.Computable.Cube m → L), bind d w₁ →
    bind d w₂ → w₁ = w₂) →
    (RingSwitching.PrefixHead.headVerifier B I).rbrKnowledgeSoundness
      (fun claim packed ↦
        bind claim.2 packed ∧
          claim.1.value =
            RingSwitching.PrefixHead.sourceEvaluation B claim.1.nPack claim.1.zLow claim.1.z
              claim.1.surplus packed)
      (fun claim x out packed ↦
        bind out.2 packed ∧
          out.1.fst =
            ∑ y,
              packed y * RingSwitching.PrefixHead.multiplierTable B claim.1.nPack claim.1.z
                claim.1.surplus out.1.snd y)
      (RingSwitching.PrefixHead.headError κ L)
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.head_rbrKnowledgeSoundness

/--
info: RingSwitch.head_rbrKnowledgeSoundness : ∀ (config : AdditiveFri.Config) (s : ℕ),
  (RingSwitch.headVerifier config s).rbrKnowledgeSoundness
    (fun claim w ↦ (claim, w) ∈ RingSwitch.proximityRelation config s)
    (fun x x_1 ↦ Opening.productClaimProximity config) RingSwitch.headError
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.head_rbrKnowledgeSoundness

/--
info: RingSwitch.oracleProof_rbrKnowledgeSoundness : ∀ (config : AdditiveFri.Config) (s : ℕ) [NeZero
  config.logInvRate],
  config.IsValid →
    FitsGhash config.logLength →
      (RingSwitch.oracleProof config s).verifier.rbrKnowledgeSoundness
        (fun claim w ↦ (claim, w) ∈ RingSwitch.proximityRelation config s) (fun x x_1 x_2 x_3 ↦
          True)
        (RingSwitch.rbrError config (Opening.openingRbrError config))
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.oracleProof_rbrKnowledgeSoundness

/--
info: RingSwitch.oracleProof_nonAdaptiveSoundness : ∀ (config : AdditiveFri.Config) (s : ℕ) [NeZero
  config.logInvRate],
  config.IsValid →
    FitsGhash config.logLength →
      (RingSwitch.oracleProof config s).verifier.nonAdaptiveSoundness
        (StatefulOracle.ofStateless
          (Interactive.challengeQueryImpl Interactive.oracleRoles (RingSwitch.protocolSpec config)))
        {claim | ∃ w, (claim, w) ∈ RingSwitch.proximityRelation config s} Set.univ
        (⨆ path,
          ∑ node ∈ Interactive.challengeNodesOn Interactive.oracleRoles (RingSwitch.protocolSpec
            config) path,
            RingSwitch.rbrError config (Opening.openingRbrError config) node)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveSoundness

/--
info: RingSwitch.oracleProof_nonAdaptiveSoundness_concrete : ∀ (config : AdditiveFri.Config) (s : ℕ)
  [NeZero config.logInvRate],
  config.IsValid →
    FitsGhash config.logLength →
      (RingSwitch.oracleProof config s).verifier.nonAdaptiveSoundness
        (StatefulOracle.ofStateless
          (Interactive.challengeQueryImpl Interactive.oracleRoles (RingSwitch.protocolSpec config)))
        {claim | ∃ w, (claim, w) ∈ RingSwitch.proximityRelation config s} Set.univ
          (RingSwitch.totalError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveSoundness_concrete

/--
info: RingSwitch.oracleProof_nonAdaptiveKnowledgeSoundness : ∀ (config : AdditiveFri.Config) (s : ℕ)
  [NeZero config.logInvRate],
  config.IsValid →
    FitsGhash config.logLength →
      ∀ {ProverOut : Interactive.OracleTranscript (RingSwitch.protocolSpec config) → Type},
        (RingSwitch.oracleProof config s).verifier.nonAdaptiveKnowledgeSoundness
          (StatefulOracle.ofStateless
            (Interactive.challengeQueryImpl Interactive.oracleRoles (RingSwitch.protocolSpec
              config)))
          (RingSwitch.proximityRelation config s) Set.univ
            Interactive.OracleVerifier.acceptanceDecoder
          (RingSwitch.totalError config)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveKnowledgeSoundness

/--
info: RingSwitch.oracleProof_perfectCompleteness : ∀ (config : AdditiveFri.Config) (s : ℕ),
  Interactive.OracleReduction.completeness (RingSwitch.oracleProof config s)
    (StatefulOracle.ofStateless (RingSwitch.uniformDraw config)) (RingSwitch.exactEncodingRelation
      config s) Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.RingSwitch.oracleProof_perfectCompleteness

/--
info: Batched.rbrKnowledgeSoundness : ∀ (config : AdditiveFri.Batch.Config) [inst : NeZero
  config.toFri.logInvRate]
  (hDomain : FitsGhash config.toFri.logLength),
  Batched.hasOpeningProfile config = true →
    ∀ (cap : ℕ),
      (Batched.oracleProof config gaoMateerTwiddle).verifier.rbrKnowledgeSoundness
        (Batched.proximityRelationWithinCap config hDomain cap) (fun x x_1 x_2 x_3 ↦ True)
        (Batched.batchedRbrError config cap)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Batched.rbrKnowledgeSoundness

/--
info: Batched.oracleProof_nonAdaptiveSoundness : ∀ (config : AdditiveFri.Batch.Config) [inst :
  NeZero config.toFri.logInvRate]
  (hDomain : FitsGhash config.toFri.logLength),
  Batched.hasOpeningProfile config = true →
    ∀ (cap : ℕ),
      (Batched.oracleProof config gaoMateerTwiddle).verifier.nonAdaptiveSoundness
        (StatefulOracle.ofStateless
          (Interactive.challengeQueryImpl Interactive.oracleRoles (Batched.protocolSpec Ghash
            config)))
        {claim | ∃ w, Batched.proximityRelationWithinCap config hDomain cap claim w} Set.univ
        (Batched.totalError config cap)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Batched.oracleProof_nonAdaptiveSoundness

/--
info: Batched.oracleProof_nonAdaptiveKnowledgeSoundness : ∀ (config : AdditiveFri.Batch.Config)
  [inst : NeZero config.toFri.logInvRate] (hDomain : FitsGhash config.toFri.logLength),
  Batched.hasOpeningProfile config = true →
    ∀ (cap : ℕ) {ProverOut : Interactive.OracleTranscript (Batched.protocolSpec Ghash config) →
      Type},
      (Batched.oracleProof config gaoMateerTwiddle).verifier.nonAdaptiveKnowledgeSoundness
        (StatefulOracle.ofStateless
          (Interactive.challengeQueryImpl Interactive.oracleRoles (Batched.protocolSpec Ghash
            config)))
        {pair | Batched.proximityRelationWithinCap config hDomain cap pair.1 pair.2} Set.univ
        Interactive.OracleVerifier.acceptanceDecoder (Batched.totalError config cap)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Batched.oracleProof_nonAdaptiveKnowledgeSoundness

/--
info: Batched.oracleProof_perfectCompleteness : ∀ (config : AdditiveFri.Batch.Config),
  config.toFri.logLength < 128 →
    ∀
      (oracle :
        StatefulOracle unifSpec
          (Interactive.challengeSpec Interactive.oracleRoles (Batched.protocolSpec Ghash config))),
      Interactive.OracleReduction.completeness (Batched.oracleProof config gaoMateerTwiddle) oracle
        (Batched.exactEncodingRelation config) Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.Batched.oracleProof_perfectCompleteness

/--
info: @PublicEvaluation.verifier_verifyWith_eq_verify : ∀ {n : ℕ} (stmt : PublicEvaluation.Statement
  n) (claim : Ghash)
  (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash)
  (rest : Interactive.ViewTranscript (PublicEvaluation.roundsProtocolSpec n))
  (input : Interactive.OracleBundle.empty.Data)
  (msgs :
    (Interactive.oracleMessageBundle (PublicEvaluation.protocolSpec n)
        (Interactive.Generic.Transcript.path ⟨claim, ⟨columns, ⟨row, rest⟩⟩⟩)).Data),
  match PublicEvaluation.roundsViewData rest with
  | (roundMsgs, cs) =>
    (PublicEvaluation.verifier n).verifyWith stmt ⟨claim, ⟨columns, ⟨row, rest⟩⟩⟩ (input, msgs) =
      if
          PublicEvaluation.packedLog stmt.words.size = n ∧
            stmt.claimed = PublicEvaluation.extensionFactor n stmt.point * claim then
        Option.map (fun x ↦ ())
          (PublicEvaluation.verify stmt.words stmt.point row cs.toArray
            { claim := claim, columns := columns, rounds := roundMsgs.toArray })
      else none
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.verifier_verifyWith_eq_verify

/--
info: PublicEvaluation.oracleProof_perfectCompleteness : ∀ (n : ℕ)
  (oracle :
    StatefulOracle unifSpec (Interactive.challengeSpec Interactive.oracleRoles
      (PublicEvaluation.protocolSpec n))),
  Interactive.OracleReduction.completeness (PublicEvaluation.oracleProof n) oracle
    {z | z.1 ∈ PublicEvaluation.validStatement n} Set.univ 0
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.oracleProof_perfectCompleteness

/--
info: PublicEvaluation.rbrSoundness : ∀ (n : ℕ),
  (PublicEvaluation.verifier n).rbrSoundness (PublicEvaluation.validStatement n) Set.univ
    (PublicEvaluation.rbrError n)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.rbrSoundness

/--
info: PublicEvaluation.nonAdaptiveSoundness : ∀ (n : ℕ),
  (PublicEvaluation.verifier n).nonAdaptiveSoundness
    (StatefulOracle.ofStateless
      (Interactive.challengeQueryImpl Interactive.oracleRoles (PublicEvaluation.protocolSpec n)))
    (PublicEvaluation.validStatement n) Set.univ (PublicEvaluation.totalError n)
-/
#guard_msgs (whitespace := lax) in
#check @Binius.Binius64.PublicEvaluation.nonAdaptiveSoundness

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := #[
    ``Binius.Binius64.CompressedSumcheck.RoundMessage.evaluate_eq_omitCoeff,
    ``Binius.Binius64.Opening.rbrKnowledgeSoundness,
    ``Binius.Binius64.Opening.nonAdaptiveKnowledgeSoundness,
    ``Binius.Binius64.Opening.oracleProof_perfectCompleteness,
    ``RingSwitching.PrefixHead.prefixWeight_fullCube,
    ``RingSwitching.PrefixHead.headVerify_honestColumns,
    ``RingSwitching.PrefixHead.head_perfectCompleteness,
    ``RingSwitching.PrefixHead.prob_batchColumns_eq_le,
    ``RingSwitching.PrefixHead.head_rbrKnowledgeSoundness,
    ``Binius.Binius64.RingSwitch.head_rbrKnowledgeSoundness,
    ``Binius.Binius64.RingSwitch.oracleProof_rbrKnowledgeSoundness,
    ``Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveSoundness,
    ``Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveSoundness_concrete,
    ``Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveKnowledgeSoundness,
    ``Binius.Binius64.RingSwitch.oracleProof_perfectCompleteness,
    ``Binius.Binius64.Batched.rbrKnowledgeSoundness,
    ``Binius.Binius64.Batched.oracleProof_nonAdaptiveSoundness,
    ``Binius.Binius64.Batched.oracleProof_nonAdaptiveKnowledgeSoundness,
    ``Binius.Binius64.Batched.oracleProof_perfectCompleteness,
    ``Binius.Binius64.PublicEvaluation.verifier_verifyWith_eq_verify,
    ``Binius.Binius64.PublicEvaluation.oracleProof_perfectCompleteness,
    ``Binius.Binius64.PublicEvaluation.rbrSoundness,
    ``Binius.Binius64.PublicEvaluation.nonAdaptiveSoundness
  ]
  for name in names do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name} depends on unexpected axioms: {axioms}"

end Binius.Binius64.StatementsCheck
