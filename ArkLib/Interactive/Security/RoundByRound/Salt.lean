/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec.Salt
public import ArkLib.Interactive.Security.RoundByRound.Insert

/-!
# Round-by-round security of a salted protocol

Salting keeps round-by-round soundness and round-by-round knowledge soundness, with the same error
at each challenge: the salted protocol `p.salt S` (`ArkLib.Interactive.ProtocolSpec.Salt`) has the
error `ε c.unsalt` at its challenge node `c`. Both protocols draw every challenge uniformly. The
state function of the salted protocol at a node is the state function of `p` at the node without
salts, and the extractor of the salted protocol is the extractor of `p` run on the transcript
without salts. A salt does not change the state or the witness.

These are the instances of `rbrSoundness_insertMessages` and
`rbrKnowledgeSoundnessOfNodes_insertMessages` (`ArkLib.Interactive.Security.RoundByRound.Insert`)
with the identity on challenges and the gate that always passes.

## Main statements

* `rbrSoundness_salt`, `rbrKnowledgeSoundnessOfNodes_salt`: round-by-round soundness and
  round-by-round knowledge soundness of `p.salt S`, from those of `p`.
* `Verifier.rbrSoundness_ignoreSalt`, `Verifier.rbrKnowledgeSoundnessOfNodes_ignoreSalt`: the same
  for the verifier `V.ignoreSalt S`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

variable {p : ProtocolSpec} {S : ChallengeNode plainRoles p → Type}
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.salt S) c)]
  {ε : ChallengeNode plainRoles p → ℝ≥0∞}

/-- Uniform draws meet `ProtocolSpec.InsertBound` for salting, with the error `ε c.unsalt` at each
challenge node `c` of `p.salt S`, for every gate. -/
theorem ProtocolSpec.InsertBound.salt {gate : ∀ c, challengeSpec plainRoles p c → Prop} :
    ProtocolSpec.InsertBound (S := S) (fun _ x => x) gate (challengeQueryImpl plainRoles p) ε
      (challengeQueryImpl plainRoles (p.salt S)) fun c => ε c.unsalt :=
  ProtocolSpec.InsertBound.of_uniform fun _ _ hE =>
    (prEvent_mono _ _ _ fun _ h => h.2).trans hE

/-- **Round-by-round soundness of a salted protocol.** If `p` is round-by-round sound from
`language` for the accepting condition `accepts` with uniform challenges and error `ε c` at each
challenge node `c`, then `p.salt S` is round-by-round sound for the condition `accepts` on the
transcript without salts, with error `ε c.unsalt` at each challenge node `c`. -/
theorem rbrSoundness_salt {StmtIn : Type} {language : Set StmtIn}
    {accepts : StmtIn → Transcript p → Prop}
    (h : rbrSoundness plainRoles p language accepts (challengeQueryImpl plainRoles p) ε) :
    rbrSoundness plainRoles (p.salt S) language (fun stmt tr => accepts stmt (Transcript.unsalt tr))
      (challengeQueryImpl plainRoles (p.salt S)) fun c => ε c.unsalt := by
  have heq : (fun stmt (tr : Transcript (p.salt S)) =>
      Transcript.Gates (fun _ _ => True) tr ∧ accepts stmt (Transcript.unsalt tr)) =
      fun stmt tr => accepts stmt (Transcript.unsalt tr) :=
    funext₂ fun _ tr => propext (and_iff_right (Transcript.gates_true tr))
  rw [← heq]
  exact rbrSoundness_insertMessages h _ _ ProtocolSpec.InsertBound.salt

/-- **Round-by-round knowledge soundness of a salted protocol.** If `p` is round-by-round
knowledge sound from `relIn` to `validOutput` with uniform challenges and error `ε c` at each
challenge node `c`, then `p.salt S` is round-by-round knowledge sound from `relIn` to
`validOutput` on the transcript without salts, with error `ε c.unsalt` at each challenge node `c`.
The knowledge state function and the extractor are those of `p`, run without the salts: the
construction is `KnowledgeStateFunction.insertMessages`, and
`KnowledgeStateFunction.extractAlong_insertMessages` computes its extractor. -/
theorem rbrKnowledgeSoundnessOfNodes_salt {StmtIn : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Transcript p) → W stmt tr → Prop}
    (h : rbrKnowledgeSoundnessOfNodes plainRoles p relIn validOutput
      (challengeQueryImpl plainRoles p) ε) :
    rbrKnowledgeSoundnessOfNodes plainRoles (p.salt S)
      (W := fun stmt tr => W stmt (Transcript.unsalt tr))
      relIn (fun stmt tr w => validOutput stmt (Transcript.unsalt tr) w)
      (challengeQueryImpl plainRoles (p.salt S)) fun c => ε c.unsalt := by
  have heq : (fun stmt (tr : Transcript (p.salt S)) (w : W stmt (Transcript.unsalt tr)) =>
      Transcript.Gates (fun _ _ => True) tr ∧ validOutput stmt (Transcript.unsalt tr) w) =
      fun stmt tr w => validOutput stmt (Transcript.unsalt tr) w :=
    funext₃ fun _ tr _ => propext (and_iff_right (Transcript.gates_true tr))
  rw [← heq]
  exact rbrKnowledgeSoundnessOfNodes_insertMessages h _ _
    ProtocolSpec.InsertBound.salt

variable {ι σ : Type} [Nonempty σ] {ambient : OracleSpec ι} {StmtIn StmtOut : Type}
  {V : Verifier ambient p StmtIn StmtOut} {impl : QueryImpl ambient (StateT σ ProbComp)}

/-- **Round-by-round soundness of the verifier that ignores the salts.** If `V` is round-by-round
sound with uniform challenges and error `ε c` at each challenge node `c`, then `V.ignoreSalt S` is
round-by-round sound with error `ε c.unsalt` at each challenge node `c` of `p.salt S`. -/
theorem Verifier.rbrSoundness_ignoreSalt {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut}
    (h : V.rbrSoundness impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε) :
    (V.ignoreSalt S).rbrSoundness impl inputLanguage outputLanguage
      (challengeQueryImpl plainRoles (p.salt S)) fun c => ε c.unsalt :=
  V.rbrSoundness_ofInserted h _ _ ProtocolSpec.InsertBound.salt

/-- **Round-by-round knowledge soundness of the verifier that ignores the salts.** If `V` is
round-by-round knowledge sound from `relIn` to `relOut` with uniform challenges and error `ε c` at
each challenge node `c`, then `V.ignoreSalt S` is round-by-round knowledge sound from `relIn` to
`relOut` on the transcript without salts, with error `ε c.unsalt` at each challenge node `c`. The
knowledge state function and the extractor are those of `V`, run without the salts: the
construction is `KnowledgeStateFunction.ofInserted`, and
`KnowledgeStateFunction.extractAlong_ofInserted` computes its extractor. -/
theorem Verifier.rbrKnowledgeSoundnessOfNodes_ignoreSalt {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    (h : V.rbrKnowledgeSoundnessOfNodes impl relIn relOut (challengeQueryImpl plainRoles p) ε) :
    (V.ignoreSalt S).rbrKnowledgeSoundnessOfNodes impl
      (W := fun stmt tr => W stmt (Transcript.unsalt tr))
      relIn (fun stmt tr stmtOut w => relOut stmt (Transcript.unsalt tr) stmtOut w)
      (challengeQueryImpl plainRoles (p.salt S)) fun c => ε c.unsalt :=
  V.rbrKnowledgeSoundnessOfNodes_ofInserted h _ _
    ProtocolSpec.InsertBound.salt

end Interactive
