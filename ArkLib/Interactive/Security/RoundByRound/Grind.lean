/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec.Grind
public import ArkLib.Interactive.Security.RoundByRound.Insert

/-!
# Round-by-round security of a protocol with grinding

Grinding (`ArkLib.Interactive.ProtocolSpec.Grind`) keeps round-by-round soundness and
round-by-round knowledge soundness, and scales the error at each challenge node `c` by
`(2 ^ b c)⁻¹`. The protocol with grinding `p.withGrinding b Nonce` has the error
`ε c.original * (2 ^ b c.original)⁻¹` at its challenge node `c`, where `ε` is the error of `p`. At
a node with `b c = 0` the error is `ε c`. Both protocols draw every challenge uniformly.

The proof is one probability fact. A uniform pair of a proof-of-work word of `bits` bits and a
challenge has a zero word and a challenge in an event `E` with probability
`Pr[E] * (2 ^ bits)⁻¹`, because the word and the challenge are independent
(`prEvent_powWord_eq_zero_and`). The rest is the transfer through inserted messages
(`ArkLib.Interactive.Security.RoundByRound.Insert`). The knowledge state function at a node with
grinding holds when every earlier word is zero and the knowledge state function of `p` holds on
the transcript without grinding. A bad step at `c` with grinding is a bad step of `p` at
`c.original` together with a zero word. The extractor is the extractor of `p`, run on the
transcript without grinding.

## Main statements

* `prEvent_powWord_eq_zero_and`, `prEvent_powWord_eq_zero`: the word of a uniform pair is zero
  with probability `(2 ^ bits)⁻¹`, independently of the challenge.
* `ProtocolSpec.InsertBound.withGrinding`: uniform draws meet the hypothesis of the transfer with
  the error `ε c.original * (2 ^ b c.original)⁻¹`.
* `rbrSoundness_withGrinding`, `rbrKnowledgeSoundnessOfNodes_withGrinding`: round-by-round
  soundness and round-by-round knowledge soundness of `p.withGrinding b Nonce`, from those of `p`.
* `Verifier.rbrSoundness_withGrinding`, `Verifier.rbrKnowledgeSoundnessOfNodes_withGrinding`: the
  same for the verifier `V.withGrinding b Nonce`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### The proof-of-work word -/

/-- **The word and the challenge are independent.** For a uniform pair of a proof-of-work word of
`bits` bits and a challenge, the probability that the word is zero and the challenge lies in `E`
is the probability of `E` times `(2 ^ bits)⁻¹`. -/
theorem prEvent_powWord_eq_zero_and (bits : ℕ) {C : Type} [SampleableType C] (E : C → Prop) :
    Pr{let x ← $ᵗ (PowWord bits × C)}[x.1 = 0 ∧ E x.2] =
      Pr{let y ← $ᵗ C}[E y] * ((2 : ℝ≥0∞) ^ bits)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_prod]
  refine (prEvent_bind_bind_and ($ᵗ (PowWord bits)) ($ᵗ C) (· = 0) E).trans ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, mul_comm]
  simp [PowWord]

/-- The word of a uniform pair is zero with probability `(2 ^ bits)⁻¹`. -/
theorem prEvent_powWord_eq_zero (bits : ℕ) {C : Type} [SampleableType C] :
    Pr{let x ← $ᵗ (PowWord bits × C)}[x.1 = 0] = ((2 : ℝ≥0∞) ^ bits)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_fst (fun w : PowWord bits => w = 0),
    SampleableType.prEvent_uniformSample_eq_singleton]
  simp [PowWord]

variable {p : ProtocolSpec} {b : ChallengeNode plainRoles p → ℕ}
  {Nonce : ChallengeNode plainRoles p → Type}
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.withGrinding b Nonce) c)]
  {ε : ChallengeNode plainRoles p → ℝ≥0∞}

/-- The uniform bound behind grinding: if an event `E` has probability at most `ε c` for a uniform
challenge of `p` at `c`, then a uniform pair of a word of `b c` bits and a challenge has a zero
word and a challenge in `E` with probability at most `ε c * (2 ^ b c)⁻¹`. -/
theorem prEvent_powWord_eq_zero_and_le (c : ChallengeNode plainRoles p)
    (E : challengeSpec plainRoles p c → Prop)
    (hE : Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c) :
    Pr{let x ← $ᵗ (PowWord (b c) × challengeSpec plainRoles p c)}[x.1 = 0 ∧ E x.2] ≤
      ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ :=
  (prEvent_powWord_eq_zero_and (b c) E).trans_le (mul_le_mul_left hE _)

/-- **Uniform draws meet `ProtocolSpec.InsertBound` for grinding.** The gate is "the word is
zero", and the error at each challenge node `c` of `p.withGrinding b Nonce` is
`ε c.original * (2 ^ b c.original)⁻¹`. -/
theorem ProtocolSpec.InsertBound.withGrinding :
    ProtocolSpec.InsertBound (S := Nonce) (fun _ x => x.2) (fun _ x => x.1 = 0)
      (challengeQueryImpl plainRoles p) ε (challengeQueryImpl plainRoles (p.withGrinding b Nonce))
      fun c => ε c.original * ((2 : ℝ≥0∞) ^ b c.original)⁻¹ :=
  ProtocolSpec.InsertBound.of_uniform prEvent_powWord_eq_zero_and_le

/-- `ProtocolSpec.InsertBound.withGrinding` with the Boolean check of the verifier
`V.withGrinding b Nonce`. -/
theorem ProtocolSpec.InsertBound.withGrinding_decide :
    ProtocolSpec.InsertBound (S := Nonce) (fun _ x => x.2) (fun _ x => decide (x.1 = 0) = true)
      (challengeQueryImpl plainRoles p) ε (challengeQueryImpl plainRoles (p.withGrinding b Nonce))
      fun c => ε c.original * ((2 : ℝ≥0∞) ^ b c.original)⁻¹ := by
  have hgate : (fun (c : ChallengeNode plainRoles p)
      (x : PowWord (b c) × challengeSpec plainRoles p c) => decide (x.1 = 0) = true) =
      fun _ x => x.1 = 0 :=
    funext₂ fun _ _ => propext decide_eq_true_iff
  rw [hgate]
  exact ProtocolSpec.InsertBound.withGrinding

/-! ### Protocols -/

/-- **Round-by-round soundness with grinding.** If `p` is round-by-round sound from `language`
for the accepting condition `accepts` with uniform challenges and error `ε c` at each challenge
node `c`, then `p.withGrinding b Nonce` is round-by-round sound from `language` for the condition
"every word is zero and `accepts` holds on the transcript without grinding". Its error at a
challenge node `c` is `ε c.original * (2 ^ b c.original)⁻¹`. -/
theorem rbrSoundness_withGrinding {StmtIn : Type} {language : Set StmtIn}
    {accepts : StmtIn → Transcript p → Prop}
    (h : rbrSoundness plainRoles p language accepts (challengeQueryImpl plainRoles p) ε) :
    rbrSoundness plainRoles (p.withGrinding b Nonce) language
      (fun stmt tr => Transcript.PowPasses tr ∧ accepts stmt (Transcript.dropGrinding tr))
      (challengeQueryImpl plainRoles (p.withGrinding b Nonce))
      fun c => ε c.original * ((2 : ℝ≥0∞) ^ b c.original)⁻¹ :=
  rbrSoundness_insertMessages h _ _ ProtocolSpec.InsertBound.withGrinding

/-- **Round-by-round knowledge soundness with grinding.** If `p` is round-by-round knowledge sound
from `relIn` to `validOutput` with uniform challenges and error `ε c` at each challenge node `c`,
then `p.withGrinding b Nonce` is round-by-round knowledge sound from `relIn` to "every word is zero
and `validOutput` holds on the transcript without grinding". Its error at a challenge node `c` is
`ε c.original * (2 ^ b c.original)⁻¹`. The extractor is the extractor of `p`, run on the
transcript without grinding: the construction is `KnowledgeStateFunction.insertMessages`, and
`KnowledgeStateFunction.extractAlong_insertMessages` computes its extractor. -/
theorem rbrKnowledgeSoundnessOfNodes_withGrinding {StmtIn : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Transcript p) → W stmt tr → Prop}
    (h : rbrKnowledgeSoundnessOfNodes plainRoles p relIn validOutput
      (challengeQueryImpl plainRoles p) ε) :
    rbrKnowledgeSoundnessOfNodes plainRoles (p.withGrinding b Nonce)
      (W := fun stmt tr => W stmt (Transcript.dropGrinding tr)) relIn
      (fun stmt tr w => Transcript.PowPasses tr ∧ validOutput stmt (Transcript.dropGrinding tr) w)
      (challengeQueryImpl plainRoles (p.withGrinding b Nonce))
      fun c => ε c.original * ((2 : ℝ≥0∞) ^ b c.original)⁻¹ :=
  rbrKnowledgeSoundnessOfNodes_insertMessages h _ _ ProtocolSpec.InsertBound.withGrinding

/-! ### Verifiers -/

variable {ι σ : Type} [Nonempty σ] {ambient : OracleSpec ι} {StmtIn StmtOut : Type}
  {V : Verifier ambient p StmtIn StmtOut} {impl : QueryImpl ambient (StateT σ ProbComp)}

/-- **Round-by-round soundness of the verifier with grinding.** If `V` is round-by-round sound
with uniform challenges and error `ε c` at each challenge node `c`, then `V.withGrinding b Nonce`
is round-by-round sound with error `ε c.original * (2 ^ b c.original)⁻¹` at each challenge node
`c` of `p.withGrinding b Nonce`. -/
theorem Verifier.rbrSoundness_withGrinding {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut}
    (h : V.rbrSoundness impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε) :
    (V.withGrinding b Nonce).rbrSoundness impl inputLanguage outputLanguage
      (challengeQueryImpl plainRoles (p.withGrinding b Nonce))
      fun c => ε c.original * ((2 : ℝ≥0∞) ^ b c.original)⁻¹ :=
  V.rbrSoundness_ofInserted h _ _ ProtocolSpec.InsertBound.withGrinding_decide

/-- **Round-by-round knowledge soundness of the verifier with grinding.** If `V` is round-by-round
knowledge sound from `relIn` to `relOut` with uniform challenges and error `ε c` at each challenge
node `c`, then `V.withGrinding b Nonce` is round-by-round knowledge sound from `relIn` to `relOut`
on the transcript without grinding, with error `ε c.original * (2 ^ b c.original)⁻¹` at each
challenge node `c`. The extractor is the extractor of `V`, run on the transcript without
grinding: the construction is `KnowledgeStateFunction.ofInserted`, and
`KnowledgeStateFunction.extractAlong_ofInserted` computes its extractor. -/
theorem Verifier.rbrKnowledgeSoundnessOfNodes_withGrinding {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    (h : V.rbrKnowledgeSoundnessOfNodes impl relIn relOut (challengeQueryImpl plainRoles p) ε) :
    (V.withGrinding b Nonce).rbrKnowledgeSoundnessOfNodes impl
      (W := fun stmt tr => W stmt (Transcript.dropGrinding tr)) relIn
      (fun stmt tr stmtOut w => relOut stmt (Transcript.dropGrinding tr) stmtOut w)
      (challengeQueryImpl plainRoles (p.withGrinding b Nonce))
      fun c => ε c.original * ((2 : ℝ≥0∞) ^ b c.original)⁻¹ :=
  V.rbrKnowledgeSoundnessOfNodes_ofInserted h _ _ ProtocolSpec.InsertBound.withGrinding_decide

end Interactive
