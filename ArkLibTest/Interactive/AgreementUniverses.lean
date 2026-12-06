/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Security.Agreement
import ArkLib.Interactive.Legacy.OracleKnowledge

/-! # Agreement clients

Agreement transports runs and security statements between verifiers with the same decisions and
outputs. Output families depend on the shape path, and knowledge witnesses depend on the statement
and transcript. The security definitions take their data in `Type`, so every argument here does.
-/

open PFunctor FreeM Interactive Interaction Interactive.OracleVerifier Interactive.Oracle OracleComp

namespace Interactive.AgreementUniversesTests

variable {ι : Type} {StmtIn : Type} {I : Type}
  {ambient : OracleSpec ι} {protocol protocol' : OracleProtocol} {A : I → Type}
  {StmtOut : Path protocol → Type} {O : ∀ i, OracleInterface (A i)}
  {outputOracles : Path protocol → OracleBundle}
  {V V' : OracleVerifier ambient protocol StmtIn StmtOut (.ofIndexed A O) outputOracles}

example (h : Agrees V V') (stmt : StmtIn) (data : ∀ i, A i)
    {ProverOut : Generic.Transcript oracleRoles protocol → Type} (p : Generic.Prover oracleRoles
      ambient protocol
      ProverOut) :
    V.run stmt data p = V'.run stmt data p := h.run_eq stmt data p

example {σ : Type} [Nonempty σ] (h : Agrees V V') (impl : QueryImpl ambient (StateT σ ProbComp))
    (inputLanguage : Set (StmtIn × (∀ i, A i)))
    (outputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles path))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ENNReal) :
    V.rbrSoundness impl inputLanguage outputLanguage draw ε ↔ V'.rbrSoundness impl inputLanguage
      outputLanguage draw ε :=
  h.rbrSoundness_iff impl inputLanguage outputLanguage draw ε

example {σ : Type} [Nonempty σ] {WitIn : (StmtIn × (∀ i, A i)) → Type}
    {W : (StmtIn × (∀ i, A i)) → Generic.Transcript oracleRoles protocol → Type}
    (h : Agrees V V') (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn × (∀ i, A i)) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × (∀ i, A i)) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol) (ε : PrefixError oracleRoles protocol) :
    V.rbrKnowledgeSoundness impl relIn relOut draw ε ↔
      V'.rbrKnowledgeSoundness impl relIn relOut draw ε :=
  h.rbrKnowledgeSoundness_iff impl relIn relOut draw ε

-- These applications specialize the Cast APIs before any tree equality is supplied.
#check OracleVerifier.soundness_cast (StmtIn := StmtIn) (StmtOut := StmtOut) (ambient := ambient)
  (inputOracles := .ofIndexed A O) (outputOracles := outputOracles)

section KnowledgeCast
variable {WitIn : (StmtIn × (∀ i, A i)) → Type}
  {W : (StmtIn × (∀ i, A i)) → Generic.Transcript oracleRoles protocol → Type}

#check OracleVerifier.rbrKnowledgeSoundness_cast (StmtIn := StmtIn) (StmtOut := StmtOut)
    (ambient := ambient)
  (inputOracles := .ofIndexed A O) (outputOracles := outputOracles) (WitIn := WitIn) (W := W)
end KnowledgeCast
section LegacyOutputs
variable {J T : Type} {B : J → Type} {Oₒ : ∀ j, OracleInterface (B j)}

-- These legacy relation adapters transport completeness and knowledge soundness along a tree
-- equality.
#check Legacy.completeness_cast (StmtIn' := StmtIn) (Oᵢ := O) (Oₒ := Oₒ)
#check Legacy.knowledgeSoundness_cast (StmtIn' := StmtIn) (Oᵢ := O) (Oₒ := Oₒ)
end LegacyOutputs

section Bundles

variable {inputOracles : OracleBundle} {V V' : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles}

-- Agreement follows from equal decisions and outputs on every transcript.
example
    (hd : ∀ (stmt : StmtIn) (tr : Generic.Transcript oracleRoles protocol),
      V.decide stmt _ (toView protocol tr) = V'.decide stmt _ (toView protocol tr))
    (ho : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : Generic.Transcript oracleRoles
      protocol),
      (V.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr) =
        (V'.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr)) :
    Agrees V V' := Agrees.of_decide_eq hd ho

#check OracleVerifier.outputMap_cast (StmtIn := StmtIn) (StmtOut := StmtOut) (ambient := ambient)
  (inputOracles := inputOracles) (outputOracles := outputOracles)
#check OracleVerifier.simulateQ_decide_cast (StmtIn := StmtIn) (StmtOut := StmtOut)
    (ambient := ambient)
  (inputOracles := inputOracles) (outputOracles := outputOracles)

end Bundles

end Interactive.AgreementUniversesTests
