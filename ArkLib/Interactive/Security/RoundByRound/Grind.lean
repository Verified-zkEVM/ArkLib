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
round-by-round knowledge soundness, and scales the error at each challenge node `c` by the pass
probability of the check `g c`: the probability `Pr[(g c).pass w]` that a uniform word `w` passes
the test. The protocol with grinding `p.withGrinding g Nonce` has the error
`ε c.original * Pr[(g c.original).pass w]` at its challenge node `c`, where `ε` is the error of
`p`. For the check `GrindingCheck.powWord bits` the factor is `(2 ^ bits)⁻¹`
(`GrindingCheck.prEvent_powWord_pass`), and for `GrindingCheck.off` it is `1`. Both protocols draw
every challenge uniformly.

The proof is one probability fact. A uniform pair of a word and a challenge has a passing word
and a challenge in an event `E` with probability `Pr[E] * Pr[pass w]`, because the word and the
challenge are independent (`GrindingCheck.prEvent_pass_and`). The rest is the transfer through
inserted messages (`ArkLib.Interactive.Security.RoundByRound.Insert`). The knowledge state
function at a node with grinding holds when every earlier word passes and the knowledge state
function of `p` holds on the transcript without grinding. A bad step at `c` with grinding is a bad
step of `p` at `c.original` together with a passing word, when all earlier words passed. An earlier
word that failed keeps the state false. The extractor is the extractor of `p`, run on the transcript
without grinding.

## Main statements

* `GrindingCheck.prEvent_pass_and`, `GrindingCheck.prEvent_pass_fst`: the word of a uniform pair
  passes with the pass probability of the check, independently of the challenge.
* `GrindingCheck.prEvent_powWord_pass`, `GrindingCheck.prEvent_threshold_pass`,
  `GrindingCheck.prEvent_off_pass`: the pass probabilities `(2 ^ bits)⁻¹`, `t / N` (for `t ≤ N`,
  with `N ≠ 0`) and `1`.
* `GrindingCheck.prEvent_powWord_pass_le`: a word of at least `bits` bits passes with probability
  at most `(2 ^ bits)⁻¹`.
* `ProtocolSpec.InsertBound.withGrinding`: uniform draws meet the hypothesis of the transfer with
  the error `ε c.original * Pr[(g c.original).pass w]`.
* `rbrSoundness_withGrinding`, `rbrKnowledgeSoundnessOfNodes_withGrinding`: round-by-round
  soundness and round-by-round knowledge soundness of `p.withGrinding g Nonce`, from those of `p`.
* `Verifier.rbrSoundness_withGrinding`, `Verifier.rbrKnowledgeSoundnessOfNodes_withGrinding`: the
  same for the verifier `V.withGrinding g Nonce`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### The pass probability -/

namespace GrindingCheck

/-- **The word and the challenge are independent.** For a uniform pair of a word of the check `g`
and a challenge, the probability that the word passes and the challenge lies in `E` is the
probability of `E` times the probability that a uniform word passes. -/
theorem prEvent_pass_and (g : GrindingCheck) {C : Type} [SampleableType C] (E : C → Prop) :
    Pr{let x ← $ᵗ (g.Word × C)}[g.pass x.1 = true ∧ E x.2] =
      Pr{let y ← $ᵗ C}[E y] * Pr{let w ← $ᵗ g.Word}[g.pass w = true] := by
  rw [SampleableType.prEvent_uniformSample_prod]
  exact (prEvent_bind_bind_and ($ᵗ g.Word) ($ᵗ C) (fun w => g.pass w = true) E).trans
    (mul_comm _ _)

/-- The word of a uniform pair passes with the probability that a uniform word passes. -/
theorem prEvent_pass_fst (g : GrindingCheck) {C : Type} [SampleableType C] :
    Pr{let x ← $ᵗ (g.Word × C)}[g.pass x.1 = true] = Pr{let w ← $ᵗ g.Word}[g.pass w = true] :=
  SampleableType.prEvent_uniformSample_fst fun w => g.pass w = true

/-- A uniform word of `bits` bits is zero with probability `(2 ^ bits)⁻¹`. -/
theorem prEvent_powWord_pass (bits : ℕ) :
    Pr{let w ← $ᵗ (powWord bits).Word}[(powWord bits).pass w = true] =
      ((2 : ℝ≥0∞) ^ bits)⁻¹ := by
  simp only [powWord, decide_eq_true_eq]
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp [PowWord]

/-- A uniform word below `N` is below `t` with probability `t / N`, when `t ≤ N`. The instance
`NeZero N` gives `N ≠ 0`. For `t > N` every word passes and the probability is `1`, not `t / N`. -/
theorem prEvent_threshold_pass (N t : ℕ) [NeZero N] (ht : t ≤ N) :
    Pr{let w ← $ᵗ (threshold N t).Word}[(threshold N t).pass w = true] =
      (t : ℝ≥0∞) / N := by
  simp only [threshold, decide_eq_true_eq]
  rw [SampleableType.prEvent_uniformSample, Fin.card_filter_val_lt, min_eq_right ht,
    Fintype.card_fin]

/-- A uniform word of `b` bits passes with probability at most `(2 ^ bits)⁻¹` when
`bits ≤ b`. This discharges the bit-count hypothesis of the `_of_le_bits` theorems for
`GrindingCheck.powWord`. -/
theorem prEvent_powWord_pass_le {b bits : ℕ} (h : bits ≤ b) :
    Pr{let w ← $ᵗ (powWord b).Word}[(powWord b).pass w = true] ≤ ((2 : ℝ≥0∞) ^ bits)⁻¹ := by
  rw [prEvent_powWord_pass]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)

/-- The word of the check that is off always passes. -/
theorem prEvent_off_pass : Pr{let w ← $ᵗ off.Word}[off.pass w = true] = 1 :=
  (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr fun _ => rfl

end GrindingCheck

/-- The word of a uniform pair of a word of `bits` bits and a challenge is zero and the challenge
lies in `E` with probability `Pr[E] * (2 ^ bits)⁻¹`. This is `GrindingCheck.prEvent_pass_and`
for `GrindingCheck.powWord bits`. -/
theorem prEvent_powWord_eq_zero_and (bits : ℕ) {C : Type} [SampleableType C] (E : C → Prop) :
    Pr{let x ← $ᵗ (PowWord bits × C)}[x.1 = 0 ∧ E x.2] =
      Pr{let y ← $ᵗ C}[E y] * ((2 : ℝ≥0∞) ^ bits)⁻¹ := by
  have h := (GrindingCheck.powWord bits).prEvent_pass_and E
  rw [GrindingCheck.prEvent_powWord_pass] at h
  simpa only [GrindingCheck.powWord, decide_eq_true_eq] using h

/-- The word of a uniform pair of a word of `bits` bits and a challenge is zero with probability
`(2 ^ bits)⁻¹`. -/
theorem prEvent_powWord_eq_zero (bits : ℕ) {C : Type} [SampleableType C] :
    Pr{let x ← $ᵗ (PowWord bits × C)}[x.1 = 0] = ((2 : ℝ≥0∞) ^ bits)⁻¹ := by
  have h := (GrindingCheck.powWord bits).prEvent_pass_fst (C := C)
  rw [GrindingCheck.prEvent_powWord_pass] at h
  simpa only [GrindingCheck.powWord, decide_eq_true_eq] using h

variable {p : ProtocolSpec} {g : ChallengeNode plainRoles p → GrindingCheck}
  {Nonce : ChallengeNode plainRoles p → Type}
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.withGrinding g Nonce) c)]
  {ε : ChallengeNode plainRoles p → ℝ≥0∞}

/-- The uniform bound behind grinding: if an event `E` has probability at most `ε c` for a uniform
challenge of `p` at `c`, then a uniform pair of a word of `g c` and a challenge has a passing word
and a challenge in `E` with probability at most `ε c` times the pass probability of `g c`. -/
theorem prEvent_pass_and_le (c : ChallengeNode plainRoles p)
    (E : challengeSpec plainRoles p c → Prop)
    (hE : Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c) :
    Pr{let x ← $ᵗ ((g c).Word × challengeSpec plainRoles p c)}[
      (g c).pass x.1 = true ∧ E x.2] ≤
      ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] :=
  ((g c).prEvent_pass_and E).trans_le (mul_le_mul_left hE _)

/-- **Uniform draws meet `ProtocolSpec.InsertBound` for grinding.** The gate is "the word passes
the test of its node", and the error at each challenge node `c` of `p.withGrinding g Nonce` is
`ε c.original` times the pass probability of `g c.original`. The gate is also the Boolean check
of the verifier `V.withGrinding g Nonce`. -/
theorem ProtocolSpec.InsertBound.withGrinding :
    ProtocolSpec.InsertBound (S := Nonce) (fun _ x => x.2) (fun c x => (g c).pass x.1 = true)
      (challengeQueryImpl plainRoles p) ε (challengeQueryImpl plainRoles (p.withGrinding g Nonce))
      fun c => ε c.original *
        Pr{let w ← $ᵗ (g c.original).Word}[(g c.original).pass w = true] :=
  ProtocolSpec.InsertBound.of_uniform prEvent_pass_and_le

/-! ### Protocols -/

/-- **Round-by-round soundness with grinding.** If `p` is round-by-round sound from `language`
for the accepting condition `accepts` with uniform challenges and error `ε c` at each challenge
node `c`, then `p.withGrinding g Nonce` is round-by-round sound from `language` for the condition
"every word passes and `accepts` holds on the transcript without grinding". Its error at a
challenge node `c` is `ε c.original` times the pass probability of `g c.original`. -/
theorem rbrSoundness_withGrinding {StmtIn : Type} {language : Set StmtIn}
    {accepts : StmtIn → Transcript p → Prop}
    (h : rbrSoundness plainRoles p language accepts (challengeQueryImpl plainRoles p) ε) :
    rbrSoundness plainRoles (p.withGrinding g Nonce) language
      (fun stmt tr => Transcript.GrindPasses tr ∧ accepts stmt (Transcript.dropGrinding tr))
      (challengeQueryImpl plainRoles (p.withGrinding g Nonce))
      fun c => ε c.original *
        Pr{let w ← $ᵗ (g c.original).Word}[(g c.original).pass w = true] :=
  rbrSoundness_insertMessages h _ _ ProtocolSpec.InsertBound.withGrinding

/-- **Round-by-round knowledge soundness with grinding.** If `p` is round-by-round knowledge sound
from `relIn` to `validOutput` with uniform challenges and error `ε c` at each challenge node `c`,
then `p.withGrinding g Nonce` is round-by-round knowledge sound from `relIn` to "every word passes
and `validOutput` holds on the transcript without grinding". Its error at a challenge node `c` is
`ε c.original` times the pass probability of `g c.original`. The extractor is the extractor of
`p`, run on the transcript without grinding: the construction is
`KnowledgeStateFunction.insertMessages`, and `KnowledgeStateFunction.extractAlong_insertMessages`
computes its extractor. -/
theorem rbrKnowledgeSoundnessOfNodes_withGrinding {StmtIn : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Transcript p) → W stmt tr → Prop}
    (h : rbrKnowledgeSoundnessOfNodes plainRoles p relIn validOutput
      (challengeQueryImpl plainRoles p) ε) :
    rbrKnowledgeSoundnessOfNodes plainRoles (p.withGrinding g Nonce)
      (W := fun stmt tr => W stmt (Transcript.dropGrinding tr)) relIn
      (fun stmt tr w =>
        Transcript.GrindPasses tr ∧ validOutput stmt (Transcript.dropGrinding tr) w)
      (challengeQueryImpl plainRoles (p.withGrinding g Nonce))
      fun c => ε c.original *
        Pr{let w ← $ᵗ (g c.original).Word}[(g c.original).pass w = true] :=
  rbrKnowledgeSoundnessOfNodes_insertMessages h _ _ ProtocolSpec.InsertBound.withGrinding

/-! ### Verifiers -/

variable {ι σ : Type} [Nonempty σ] {ambient : OracleSpec ι} {StmtIn StmtOut : Type}
  {V : Verifier ambient p StmtIn StmtOut} {impl : QueryImpl ambient (StateT σ ProbComp)}

/-- **Round-by-round soundness of the verifier with grinding.** If `V` is round-by-round sound
with uniform challenges and error `ε c` at each challenge node `c`, then `V.withGrinding g Nonce`
is round-by-round sound with error `ε c.original` times the pass probability of `g c.original` at
each challenge node `c` of `p.withGrinding g Nonce`. -/
theorem Verifier.rbrSoundness_withGrinding {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut}
    (h : V.rbrSoundness impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε) :
    (V.withGrinding g Nonce).rbrSoundness impl inputLanguage outputLanguage
      (challengeQueryImpl plainRoles (p.withGrinding g Nonce))
      fun c => ε c.original *
        Pr{let w ← $ᵗ (g c.original).Word}[(g c.original).pass w = true] :=
  V.rbrSoundness_ofInserted h _ _ ProtocolSpec.InsertBound.withGrinding

/-- **Round-by-round knowledge soundness of the verifier with grinding.** If `V` is round-by-round
knowledge sound from `relIn` to `relOut` with uniform challenges and error `ε c` at each challenge
node `c`, then `V.withGrinding g Nonce` is round-by-round knowledge sound from `relIn` to `relOut`
on the transcript without grinding, with error `ε c.original` times the pass probability of
`g c.original` at each challenge node `c`. The extractor is the extractor of `V`, run on the
transcript without grinding: the construction is `KnowledgeStateFunction.ofInserted`, and
`KnowledgeStateFunction.extractAlong_ofInserted` computes its extractor. -/
theorem Verifier.rbrKnowledgeSoundnessOfNodes_withGrinding {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    (h : V.rbrKnowledgeSoundnessOfNodes impl relIn relOut (challengeQueryImpl plainRoles p) ε) :
    (V.withGrinding g Nonce).rbrKnowledgeSoundnessOfNodes impl
      (W := fun stmt tr => W stmt (Transcript.dropGrinding tr)) relIn
      (fun stmt tr stmtOut w => relOut stmt (Transcript.dropGrinding tr) stmtOut w)
      (challengeQueryImpl plainRoles (p.withGrinding g Nonce))
      fun c => ε c.original *
        Pr{let w ← $ᵗ (g c.original).Word}[(g c.original).pass w = true] :=
  V.rbrKnowledgeSoundnessOfNodes_ofInserted h _ _ ProtocolSpec.InsertBound.withGrinding

end Interactive
