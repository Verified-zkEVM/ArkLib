/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Security.Agreement
import ArkLib.Interactive.Legacy.OracleKnowledge

/-! # Agreement clients

Agreement transports runs and security statements between verifiers with the same decisions and
outputs. Knowledge witnesses depend on the statement and transcript. The security definitions
take their data in `Type`, so every argument here does.
-/

open PFunctor FreeM Interactive Interaction Interactive.OracleVerifier OracleComp

namespace Interactive.AgreementUniversesTests

variable {StmtIn : Type} {I : Type}
  {protocol protocol' : OracleProtocolSpec} {A : I → Type}
  {StmtOut : Type} {O : ∀ i, OracleInterface (A i)}
  {outputOracles : OracleBundle}
  {V V' : OracleVerifier protocol StmtIn StmtOut (.ofIndexed A O) outputOracles}

example (h : Agrees V V') (stmt : StmtIn) (data : ∀ i, A i)
    {ProverOut : OracleTranscript protocol → Type} (p : OracleProverStrategy unifSpec protocol
      ProverOut) :
    V.run stmt data p = V'.run stmt data p := h.run_eq stmt data p

example (h : Agrees V V')
    (inputLanguage : Set (StmtIn × (∀ i, A i)))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ENNReal) :
    V.rbrSoundnessUsing inputLanguage outputLanguage draw ε ↔
      V'.rbrSoundnessUsing inputLanguage outputLanguage draw ε :=
  h.rbrSoundnessUsing_iff inputLanguage outputLanguage draw ε

example {WitIn : (StmtIn × (∀ i, A i)) → Type}
    {W : (StmtIn × (∀ i, A i)) → OracleTranscript protocol → Type}
    (h : Agrees V V')
    (relIn : (stmt : StmtIn × (∀ i, A i)) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × (∀ i, A i)) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ENNReal) :
    V.rbrKnowledgeSoundnessUsing relIn relOut draw ε ↔
      V'.rbrKnowledgeSoundnessUsing relIn relOut draw ε :=
  h.rbrKnowledgeSoundnessUsing_iff relIn relOut draw ε

-- These applications specialize the Cast APIs before any tree equality is supplied.
#check OracleVerifier.nonAdaptiveSoundness_cast (StmtIn := StmtIn) (StmtOut := StmtOut)
  (inputOracles := .ofIndexed A O) (outputOracles := outputOracles)

section KnowledgeCast
variable {WitIn : (StmtIn × (∀ i, A i)) → Type}
  {W : (StmtIn × (∀ i, A i)) → OracleTranscript protocol → Type}

#check OracleVerifier.rbrKnowledgeSoundnessUsing_cast (StmtIn := StmtIn) (StmtOut := StmtOut)
  (inputOracles := .ofIndexed A O) (outputOracles := outputOracles) (WitIn := WitIn) (W := W)
end KnowledgeCast
section LegacyOutputs
variable {J T : Type} {B : J → Type} {Oₒ : ∀ j, OracleInterface (B j)}

-- These legacy relation adapters transport completeness and knowledge soundness along a tree
-- equality.
#check Legacy.completeness_cast (StmtIn' := StmtIn) (Oᵢ := O) (Oₒ := Oₒ)
#check Legacy.nonAdaptiveKnowledgeSoundness_cast (StmtIn' := StmtIn) (Oᵢ := O) (Oₒ := Oₒ)
end LegacyOutputs

section Bundles

variable {inputOracles : OracleBundle} {V V' : OracleVerifier protocol StmtIn StmtOut
    inputOracles outputOracles}

-- Agreement follows from equal decisions and outputs on every transcript.
example
    (hd : ∀ (stmt : StmtIn) (tr : OracleTranscript protocol),
      V.verify stmt (toView protocol tr) = V'.verify stmt (toView protocol tr))
    (ho : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
      (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
        (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr)) :
    Agrees V V' := Agrees.of_verify_eq hd ho

#check OracleVerifier.outputMap_cast (StmtIn := StmtIn) (StmtOut := StmtOut)
  (inputOracles := inputOracles) (outputOracles := outputOracles)
#check OracleVerifier.verifyWith_cast (StmtIn := StmtIn) (StmtOut := StmtOut)
  (inputOracles := inputOracles) (outputOracles := outputOracles)

end Bundles

end Interactive.AgreementUniversesTests
