/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.Notation
import ArkLib.Interactive.Choreo.Completeness
import ArkLib.Interactive.Choreo.Soundness

/-!
# Tests for the `run` and `repeat` lines

1. `run` as the last line is the script itself. `run pat ← e` is `Choreo.bind`, also with the
   `oracles` and `witness` clauses and with `using M` after an oracle message.
2. The FRI block: `repeat` over fold rounds, then the final fold and the query round. The test
   uses stand-in rounds of FRI's types. The block elaborates and equals `Choreo.repeatUp` of the
   rounds.
3. A Sum-check-like loop whose body is written inline: it equals the loop over the same round
   written as its own script. A loop with `from` and every clause expands to `Choreo.repeatUp`
   with each clause as a family over the index.
4. A small loop whose perfect completeness and round-by-round soundness follow from those of its
   rounds through `Choreo.PerfectlyComplete.repeatUp` and `Choreo.rbrSoundness_repeatUp_uniform`.
   The rounds' soundness bound is the trivial one from the language of all inputs. The test checks
   how the loop theorem assembles the rounds' samplers and errors, not a protocol's security.
   Section 4c does the same for loops that count down (`repeat downward`, `Choreo.repeatDown`).
   Section 4d checks the types that the `protocol` clause of a `repeat` line accepts.
5. Blocks that must not elaborate. A `repeat` line that gives its statement family as a type
   ascription after the bound, `repeat i < n : T`, does not parse.
6. The new theorems use only the standard axioms.

Section 1a checks that a public line may reuse the name of the statement that a later `run` or
`repeat` line reads. Section 4a runs a loop of two rounds and a tail, with an update that depends
on the order of the challenges. It checks the error that the loop theorem puts at each challenge.
Section 4b builds the uniform sampler of a loop from evidence for its rounds only. It also builds
the uniform sampler of a loop of zero rounds over any family from the tail's evidence. Section 4c
checks that `repeat downward` lines expand to `Choreo.repeatDown`, and runs a loop that counts
down. It unfolds the loop by `rfl` and applies `Choreo.PerfectlyComplete.repeatDown`,
`Choreo.rbrSoundness_repeatDown_uniform` and `Choreo.soundness_repeatDown` to it. Section 4d
checks that the `protocol` clause of a `repeat` line accepts a family of `OracleProtocolSpec`s or of
`ProtocolSpec`s as it is, and still accepts a family of `Mode.oracle.Tree`s or of
`Mode.plain.Tree`s.
-/

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

namespace Choreo.RunRepeatTests

variable {F : Type} [Field F] [DecidableEq F]

/-- A stand-in for FRI's history slot: the words `w 0, …, w i`. -/
abbrev slot (F : Type) (i : ℕ) : OracleSlot :=
  ⟨Fin (i + 1) → F → F, OracleInterface.instFunction⟩

/-- One oracle word, queried pointwise. -/
abbrev wordSlot (F : Type) : OracleSlot :=
  ⟨F → F, OracleInterface.instFunction⟩

/-! ### 1. `run` lines -/

section run

variable (s₁ : OracleScript F (wordSlot F).bundle (F × F) (wordSlot F).bundle
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done))
  (s₂ : OracleScript (F × F) (wordSlot F).bundle F (wordSlot F).bundle
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done))

/-- A block whose only line after the input is `run e` is the script `e`. -/
example : (protocol
    input x
    run s₁ : OracleScript F (wordSlot F).bundle (F × F) (wordSlot F).bundle _) = s₁ :=
  rfl

/-- `run y ← s₁` followed by `run s₂` is `Choreo.bind`, and the tail `run` is `s₂` itself. -/
example : (protocol
    input x
    run y ← s₁
    run s₂ : OracleScript F (wordSlot F).bundle F (wordSlot F).bundle _) =
      fun x => (s₁ x).bind fun y => s₂ y :=
  rfl

/-- The clauses of `run` name the output oracles and the prover's state, and the lines below read
them. -/
example : (protocol
    input x
    run (a, b), oracles g, witness w ← s₁
    verifier queries v := g a
    verifier checks "v" : v = b
    output a + b, oracles g, witness w :
      OracleScript F (wordSlot F).bundle F (wordSlot F).bundle _) =
      fun x => (s₁ x).bind fun (a, b) => withInputOracles fun g =>
        Choreo.proverUpdate (fun w _ => pure w) (Choreo.finish (OracleMap.weaken g) (do
          let v ← VerifierComp.query g a
          VerifierComp.check "v" (decide (v = b))
          pure (a + b))) :=
  rfl

/-- After an oracle message, `run … using M` runs the script on the oracles that `M` selects. -/
example : (protocol
    input x, oracles f
    prover sends oracle _g : F → F := fun z => z + x
    run y, oracles h ← s₁ using f
    output y.1, oracles h : OracleScript F (wordSlot F).bundle F (wordSlot F).bundle _) =
      fun x => withInputOracles fun f =>
        Choreo.sendOracle (F → F) inferInstance (fun w _ => pure (fun z => z + x, w)) fun _ =>
          (Choreo.mapBundle (s₁ x) (OracleMap.weaken f)).bind fun y => withInputOracles fun h =>
            Choreo.finish (OracleMap.weaken h) (pure y.1) :=
  rfl

end run

/-! ### 1a. A public name that reuses the name of the current statement

A `run` or `repeat` line reads the current statement through a fresh name. A public line before
it may therefore reuse the name of the statement. Each script below shadows that name with a
challenge of the same type and checks the challenge. On the statement `12` and the challenge `3`,
each still passes `12` to the script it runs. -/

section shadow

/-- A script with no moves that outputs its input. -/
def pass : OracleScript ℕ .empty ℕ .empty OracleProtocolSpec.done :=
  protocol
    input y
    output y

/-- A script with no moves that adds one to its input. -/
def addOne : OracleScript ℕ .empty ℕ .empty OracleProtocolSpec.done :=
  protocol
    input y
    output y + 1

/-- The protocol of the scripts below: one challenge of type `ℕ`. -/
abbrev oneChallenge : OracleProtocolSpec := OracleProtocolSpec.challenge ℕ OracleProtocolSpec.done

/-- The input `x`, shadowed by the challenge `x` before `run pass`. -/
def shadowInput : OracleScript ℕ .empty ℕ .empty oneChallenge :=
  protocol
    input x
    verifier checks "input" : x = x
    verifier sends challenge x : ℕ
    verifier checks "challenge" : x = x
    run pass

/-- The result `y` of a `run` line, shadowed by the challenge `y` before `run pass`. -/
def shadowRunResult : OracleScript ℕ .empty ℕ .empty oneChallenge :=
  protocol
    input x
    run y ← pass
    verifier sends challenge y : ℕ
    verifier checks "challenge" : y = y
    run pass

/-- A script in which the challenge `x` shadows the input `x` before a loop without `from`. The
loop starts from the current statement and adds one in each of its two rounds. -/
def shadowRepeatSeed : OracleScript ℕ .empty ℕ .empty oneChallenge :=
  protocol
    input x
    verifier sends challenge x : ℕ
    verifier checks "challenge" : x = x
    repeat _i < 2, statement ℕ
      run addOne
    run pass

/-- The transcript with the challenge `3`. -/
abbrev challengeThree : OracleTranscript oneChallenge := ⟨(3 : ℕ), ⟨⟩⟩

/-- info: (12, 12, 14) -/
#guard_msgs in
#eval (((shadowInput 12).eval () challengeThree).2.1,
  ((shadowRunResult 12).eval () challengeThree).2.1,
  ((shadowRepeatSeed 12).eval () challengeThree).2.1)

example : ((shadowInput 12).eval () challengeThree).2.1 = 12 := by decide
example : ((shadowRunResult 12).eval () challengeThree).2.1 = 12 := by decide
example : ((shadowRepeatSeed 12).eval () challengeThree).2.1 = 14 := by decide

end shadow

/-! ### 2. The FRI block -/

section fri

/-- The protocol of a stand-in fold round: a challenge, then an oracle word. -/
abbrev foldProtocolSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge F (OracleProtocolSpec.oracle (F → F) OracleInterface.instFunction
    OracleProtocolSpec.done)

/-- The protocol of the stand-in final fold: a challenge, then a message. -/
abbrev finalProtocolSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge F (OracleProtocolSpec.message (List F) fun _ =>
    OracleProtocolSpec.done)

/-- The protocol of the stand-in query round: one challenge. -/
abbrev queryProtocolSpec (n l : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin l → Fin (2 ^ n)) OracleProtocolSpec.done

variable {k n : ℕ} (d : ℕ) (l : ℕ)
  (foldRound : (i : Fin k) → OracleScript (Fin i → F) (slot F i).bundle (Fin (i + 1) → F)
    (slot F (i + 1)).bundle (foldProtocolSpec F) (List F) (List F))
  (finalFold : ℕ → OracleScript (Fin k → F) (slot F k).bundle ((Fin (k + 1) → F) × List F)
    (slot F k).bundle (finalProtocolSpec F) (List F) (List F))
  (queryRound : ℕ → OracleScript ((Fin (k + 1) → F) × List F) (slot F k).bundle
    ((Fin (k + 1) → F) × List F) (slot F k).bundle (queryProtocolSpec n l) (List F) (List F))

/-- The FRI block. The loop runs the fold rounds from the empty list of challenges. The last two
lines run the final fold and the query round on the loop's output. -/
def fri : OracleScript (Fin 0 → F) (slot F 0).bundle ((Fin (k + 1) → F) × List F)
    (slot F k).bundle
    (repeatProtocolSpec (fun _ => foldProtocolSpec F) k
      (FreeM.append (finalProtocolSpec F) fun _ => queryProtocolSpec n l))
    (List F) (List F) :=
  protocol
    input α, witness p
    repeat i < k from α, statement (Fin i → F), oracles (slot F i).bundle
      run foldRound i
    run finalFold d
    run queryRound l

/-- The FRI block is the loop over the fold rounds, in front of the final fold and the query
round. The last line is the query round itself. -/
example : fri d l foldRound finalFold queryRound =
    fun α => Choreo.repeatUp (T := fun i => Fin i → F) (B := fun i => (slot F i).bundle)
      (W := Function.const ℕ _) (p := Function.const ℕ _) k (fun i x => foldRound i x)
      (fun x => (finalFold d x).bind fun y => queryRound l y) α :=
  rfl

end fri

/-! ### 3. A Sum-check-like loop -/

section sumLoop

/-- The oracle of the Sum-check-like loop: a function of `n` field elements. -/
abbrev polySlot (F : Type) (n : ℕ) : OracleSlot :=
  ⟨(Fin n → F) → F, OracleInterface.instFunction⟩

/-- The protocol of a round: a message, then a challenge. -/
abbrev roundProtocolSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message F fun _ => OracleProtocolSpec.challenge F OracleProtocolSpec.done

/-- One round, written as its own script. -/
def sumRound (n : ℕ) (honest : (Fin n → F) → F) (i : ℕ) :
    OracleScript (F × (Fin i → F)) (polySlot F n).bundle (F × (Fin (i + 1) → F))
      (polySlot F n).bundle (roundProtocolSpec F) :=
  protocol
    input (c, rs), oracles f
    prover sends g : F := c + honest (fun _ => 0)
    verifier checks "sum" : g - honest (fun _ => 0) = c
    verifier sends challenge r : F
    output (g * r, Fin.snoc rs r), oracles f

/-- The final check, written as its own script. -/
def sumFinal (n : ℕ) : OracleScript (F × (Fin n → F)) (polySlot F n).bundle Unit
    OracleBundle.empty OracleProtocolSpec.done :=
  protocol
    input (c, rs), oracles f
    verifier queries v := f rs
    verifier checks "final" : v = c
    output ()

/-- The loop with its body inline. -/
def sumLoop (n : ℕ) (honest : (Fin n → F) → F) :
    OracleScript F (polySlot F n).bundle Unit OracleBundle.empty
      (repeatProtocolSpec (fun _ => roundProtocolSpec F) n OracleProtocolSpec.done) :=
  protocol
    input t
    repeat i < n from (t, Fin.elim0), statement (F × (Fin i → F))
      input (c, rs), oracles f
      prover sends g : F := c + honest (fun _ => 0)
      verifier checks "sum" : g - honest (fun _ => 0) = c
      verifier sends challenge r : F
      output (g * r, Fin.snoc rs r), oracles f
    input (c, rs), oracles f
    verifier queries v := f rs
    verifier checks "final" : v = c
    output ()

/-- The inline loop is the loop over the round written as its own script. -/
example (n : ℕ) (honest : (Fin n → F) → F) :
    sumLoop n honest = fun t =>
      Choreo.repeatUp (T := fun i => F × (Fin i → F)) (B := Function.const ℕ _)
        (W := Function.const ℕ _) (p := Function.const ℕ _) n
        (fun i => sumRound n honest i) (sumFinal n) (t, Fin.elim0) :=
  rfl

/-- A loop that counts up, with `from` and every clause. The macro passes each clause to
`Choreo.repeatUp` as a family over the index. -/
example (n : ℕ) (p : ℕ → OracleProtocolSpec) (q : OracleProtocolSpec)
    (round : (i : ℕ) → OracleScript (F × (Fin i → F)) (polySlot F n).bundle
      (F × (Fin (i + 1) → F)) (polySlot F n).bundle (p i) (Fin i → ℕ) (Fin (i + 1) → ℕ))
    (tail : OracleScript (F × (Fin n → F)) (polySlot F n).bundle Unit OracleBundle.empty q
      (Fin n → ℕ) ℕ) :
    (protocol
      input t
      repeat i < n from (t, Fin.elim0), statement (F × (Fin i → F)),
          oracles (polySlot F n).bundle, witness (Fin i → ℕ), protocol p i
        run round i
      run tail : OracleScript F (polySlot F n).bundle Unit OracleBundle.empty
        (repeatProtocolSpec p n q) (Fin 0 → ℕ) ℕ) = fun t =>
      Choreo.repeatUp (T := fun i => F × (Fin i → F)) (B := fun _ => (polySlot F n).bundle)
        (W := fun i => Fin i → ℕ) (p := p) n (fun i y => round i y) (fun y => tail y)
        (t, Fin.elim0) :=
  rfl

end sumLoop

/-! ### 4. Completeness and soundness of a loop from its rounds -/

section security

/-- A round of the echo loop: the prover repeats the claim, the verifier checks it and adds a
challenge. -/
def echoRound (_i : ℕ) : OracleScript F (wordSlot F).bundle F (wordSlot F).bundle
    (roundProtocolSpec F) :=
  protocol
    input c, oracles f
    prover sends g : F := c
    verifier checks "echo" : g = c
    verifier sends challenge r : F
    output g + r, oracles f

/-- The tail of the echo loop outputs the claim. -/
def echoTail : OracleScript F (wordSlot F).bundle F (wordSlot F).bundle OracleProtocolSpec.done :=
  protocol
    input c, oracles f
    output c, oracles f

/-- The echo loop: `n` rounds, then the tail by a `run` line. -/
def echoLoop (n : ℕ) : OracleScript F (wordSlot F).bundle F (wordSlot F).bundle
    (repeatProtocolSpec (fun _ => roundProtocolSpec F) n OracleProtocolSpec.done) :=
  protocol
    input t
    repeat i < n, statement F
      run echoRound i
    run echoTail

/-- The echo loop is the loop over `echoRound`, with `echoTail` as its tail. -/
theorem echoLoop_eq (n : ℕ) :
    echoLoop (F := F) n = fun t =>
      Choreo.repeatUp (T := fun _ => F) (B := Function.const ℕ _)
        (W := Function.const ℕ _) (p := Function.const ℕ _) n (fun i x => echoRound i x)
        (fun x => echoTail x) t :=
  rfl

/-- Every honest run of a round accepts. -/
theorem echoRound_perfectlyComplete (i : ℕ) :
    PerfectlyComplete (echoRound (F := F) i) Set.univ Set.univ := by
  intro stmt w _ obs hobs
  simp only [jointRun, echoRound, withInputOracles, jointRunAux_send, jointRunAux_check,
    jointRunAux_challenge, jointRunAux_finish, liftUnif_pure, pure_bind, simulateQ_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff, simulateQ_bind] at hobs
  obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hobs
  simp

omit [Field F] [DecidableEq F] in
/-- Every honest run of the tail accepts. -/
theorem echoTail_perfectlyComplete :
    PerfectlyComplete (echoTail (F := F)) Set.univ Set.univ := by
  intro stmt w _ obs hobs
  simp only [jointRun, echoTail, withInputOracles, jointRunAux_finish, support_pure,
    Set.mem_singleton_iff] at hobs
  subst hobs
  simp

/-- **Completeness of the echo loop**, from that of its rounds. -/
theorem echoLoop_perfectlyComplete (n : ℕ) :
    PerfectlyComplete (echoLoop (F := F) n) Set.univ Set.univ := by
  rw [echoLoop_eq]
  exact PerfectlyComplete.repeatUp (m := .oracle) (T := fun _ => F)
    (B := fun _ => (wordSlot F).bundle) (W := fun _ => Unit) (p := fun _ => roundProtocolSpec F) n
    (fun _ => Set.univ) (fun i => echoRound_perfectlyComplete i) echoTail_perfectlyComplete

/-- The oracle reduction of the echo loop is complete with error `0`. -/
example (n : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles
      (repeatProtocolSpec (fun _ => roundProtocolSpec F) n OracleProtocolSpec.done))) :
    (oracleReduction (echoLoop (F := F) n)).completeness oracle Set.univ Set.univ 0 :=
  (echoLoop_perfectlyComplete n).completeness oracle

variable [SampleableType F]

/-- Every verifier is round-by-round sound from the language of all inputs, with any errors. The
test below uses it for the rounds, to check how the loop theorem assembles their bounds. -/
theorem rbrSoundness_univ {p : OracleProtocolSpec} {StmtIn StmtOut : Type} {In Out : OracleBundle}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞) :
    V.rbrSoundness Set.univ outputLanguage draw ε := by
  rw [OracleVerifier.rbrSoundness_iff]
  exact ⟨⟨fun _ _ _ => True, fun _ _ => Set.mem_univ _, fun _ _ _ _ hn _ => absurd trivial hn,
    fun _ _ _ hn => absurd trivial hn⟩, fun stmt h => absurd (Set.mem_univ stmt) h⟩

/-- **Round-by-round soundness of the echo loop**, with the uniform sampler of its protocol, from
that of its rounds. -/
example (n : ℕ) :
    (oracleVerifier (echoLoop (F := F) n)).rbrSoundness Set.univ Set.univ
      ⟨uniformDraw (repeatProtocolSpec (fun _ => roundProtocolSpec F) n OracleProtocolSpec.done)⟩
      (repeatNodes (M := fun _ => ℝ≥0∞) n OracleProtocolSpec.done (fun _ _ => 0) fun _ => 0) := by
  rw [echoLoop_eq]
  exact rbrSoundness_repeatUp_uniform (T := fun _ => F) (B := fun _ => (wordSlot F).bundle)
    (W := fun _ => Unit) (p := fun _ => roundProtocolSpec F) n (fun i x => echoRound (F := F) i x)
    (fun x => echoTail x)
    (fun _ => Set.univ) _ (fun _ => rbrSoundness_univ _ _ _ _) (rbrSoundness_univ _ _ _ _)

/-- The uniform sampler draws the root challenge of a round by `$ᵗ F`. -/
example (h) : uniformDraw (OracleProtocolSpec.challenge F OracleProtocolSpec.done)
    ⟨.inl ⟨⟩, h⟩ = ($ᵗ F) :=
  rfl

end security

/-! ### 4a. A loop whose rounds and tail have different errors

Two rounds and a tail, each with one challenge, a digit `r : Fin 8`. Each appends its digit to the
claim, `c ↦ 10 * c + r`, an update whose result depends on the order of the digits. The test
checks the value of a run. It also checks the error that `Choreo.rbrSoundness_repeatUp_uniform`
puts at each of the three challenges: `10` and `11` at the rounds and `20` at the tail. -/

section digits

/-- The protocol of a round and of the tail: one digit. -/
abbrev digitProtocolSpec : OracleProtocolSpec :=
    OracleProtocolSpec.challenge (Fin 8) OracleProtocolSpec.done

/-- A round, and the tail: the verifier draws a digit `r` and appends it to the claim `c`. -/
def digitRound (_i : ℕ) : OracleScript ℕ .empty ℕ .empty digitProtocolSpec :=
  protocol
    input c
    verifier sends challenge r : Fin 8
    output 10 * c + r.val

/-- The loop: two rounds, then the tail. -/
def digitLoop : OracleScript ℕ .empty ℕ .empty
    (repeatProtocolSpec (fun _ => digitProtocolSpec) 2 digitProtocolSpec) :=
  protocol
    input c
    repeat i < 2, statement ℕ
      run digitRound i
    run digitRound 2

/-- The protocol of the loop, unfolded: three digits. -/
abbrev threeDigits : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin 8) (OracleProtocolSpec.challenge (Fin 8) digitProtocolSpec)

/-- The transcript with the digits `2`, `3` and `4`, in this order. -/
abbrev digits234 : OracleTranscript threeDigits :=
  ⟨(2 : Fin 8), ⟨(3 : Fin 8), ⟨(4 : Fin 8), ⟨⟩⟩⟩⟩

-- From `1`, the rounds append `2` and `3` and the tail appends `4`.
/-- info: 1234 -/
#guard_msgs in
#eval (digitLoop 1).eval () digits234 |>.2.1

example : ((digitLoop 1).eval () digits234).2.1 = 1234 := by decide

/-- The errors at the three challenges, in the order of the run: `10` at round `0`, `11` at
round `1` and `20` at the tail. -/
def digitError : ChallengeNode oracleRoles threeDigits → ℝ≥0∞
  | ⟨.inl _, _⟩ => 10
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => 11
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => 20
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- `digitError` is what the loop theorem assembles from the errors `10` and `11` at the rounds
and `20` at the tail. Each challenge gets the error of the round or tail that draws it. -/
theorem repeatNodes_digitError :
    repeatNodes (M := fun _ => ℝ≥0∞) (p := fun _ => digitProtocolSpec) 2 digitProtocolSpec
        (fun i _ => ![10, 11] i) (fun _ => 20) =
      digitError := by
  funext c
  rcases c with ⟨(_ | ⟨_, (_ | ⟨_, (_ | ⟨_, n⟩)⟩)⟩), h⟩
  · rfl
  · rfl
  · rfl
  · exact n.elim

/-- **Round-by-round soundness of the digit loop** with the uniform sampler and the errors
`digitError`, from round-by-round soundness of each round with its own error. The languages are
all inputs: the test checks where the errors go, not a protocol's security. -/
example :
    (oracleVerifier digitLoop).rbrSoundness Set.univ Set.univ
      ⟨uniformDraw (repeatProtocolSpec (fun _ => digitProtocolSpec) 2 digitProtocolSpec)⟩
      digitError := by
  rw [← repeatNodes_digitError]
  exact rbrSoundness_repeatUp_uniform (T := fun _ => ℕ) (B := fun _ => .empty)
    (W := fun _ => Unit) (p := fun _ => digitProtocolSpec) 2 (fun i x => digitRound i x)
    (digitRound 2)
    (fun _ => Set.univ) _ (fun _ => rbrSoundness_univ _ _ _ _) (rbrSoundness_univ _ _ _ _)

/-- The uniform sampler draws each digit uniformly from `Fin 8`. -/
example (h) : uniformDraw threeDigits ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, h⟩ = ($ᵗ Fin 8) :=
  rfl

end digits

/-! ### 4b. Uniform samplers for the rounds of the loop only

The family `partialRounds` draws from `Fin 2` in round `0` and from the empty type `Fin 0` in every
later round. A loop of one round uses round `0` only. Its uniform sampler exists, and it splits
like the loop, with evidence for round `0` alone. -/

section partialRounds

/-- Round `0` draws from `Fin 2`, every later round from `Fin 0`. -/
def partialRounds (i : ℕ) : OracleProtocolSpec :=
  if i = 0 then OracleProtocolSpec.challenge (Fin 2) OracleProtocolSpec.done
  else OracleProtocolSpec.challenge (Fin 0) OracleProtocolSpec.done

/-- Uniform challenges in the one round of the loop. -/
instance partialRounds_uniform : ∀ i : Fin 1, HasUniformChallenges (partialRounds i) := fun i => by
  obtain rfl := Fin.fin_one_eq_zero i
  exact inferInstanceAs (HasUniformChallenges (OracleProtocolSpec.challenge (Fin 2) .done))

example : uniformDraw (repeatProtocolSpec partialRounds 1 OracleProtocolSpec.done) =
    repeatNodes 1 OracleProtocolSpec.done (fun i => uniformDraw (partialRounds i))
      (uniformDraw OracleProtocolSpec.done) :=
  uniformDraw_repeatProtocolSpec _ _ _

/-- A loop of zero rounds over any family has uniform challenges, and its uniform sampler is that
of the tail. -/
example (p : ℕ → OracleProtocolSpec) (q : OracleProtocolSpec) [HasUniformChallenges q] :
    uniformDraw (repeatProtocolSpec p 0 q) = uniformDraw q :=
  rfl

/-- At `n = 0` instance search picks the zero-round instance, and `uniformDraw_repeatProtocolSpec`
states its equation with the general one. The two agree, and the equation applies. -/
example : uniformDraw (repeatProtocolSpec (fun _ => digitProtocolSpec) 0 digitProtocolSpec) =
    repeatNodes 0 digitProtocolSpec (fun _ => uniformDraw digitProtocolSpec)
      (uniformDraw digitProtocolSpec) :=
  uniformDraw_repeatProtocolSpec _ _ _

end partialRounds

/-! ### 4c. Loops that count down

`repeat downward k < n` expands to `Choreo.repeatDown`. Round `k` goes from a statement indexed by
`k + 1` to one indexed by `k`, and the loop starts from the index `n`. The first test writes a
Sum-check-like body inline, with every clause of the line. It compares the block with the loop
over the round written as its own script. The worked example `evalLoop` evaluates a function of
`n` digits at the challenges, one variable per round. Round `k` fixes the first of the `k + 1`
variables left. The test unfolds the loop by `rfl` and runs it. It proves the loop's perfect
completeness and round-by-round soundness from those of its rounds. -/

section repeatDown

/-- The claim of the counting-down loop with `k` variables left: a value and a function of `k`
field elements. -/
abbrev DownClaim (F : Type) (k : ℕ) : Type := F × ((Fin k → F) → F)

/-- One round of the counting-down loop, written as its own script. It takes a claim about a
function of `k + 1` variables to a claim about the function with its first variable fixed to the
challenge. -/
def downRound (k : ℕ) :
    OracleScript (DownClaim F (k + 1)) (wordSlot F).bundle (DownClaim F k) (wordSlot F).bundle
      (roundProtocolSpec F) :=
  protocol
    input (c, f), oracles h
    prover sends g : F := c
    verifier checks "claim" : g = c
    verifier sends challenge r : F
    output (g + r, fun xs => f (Fin.cons r xs)), oracles h

/-- The final check of the counting-down loop, written as its own script. -/
def downTail : OracleScript (DownClaim F 0) (wordSlot F).bundle Unit OracleBundle.empty
    OracleProtocolSpec.done :=
  protocol
    input (c, f), oracles h
    verifier queries v := h c
    verifier checks "final" : v = f Fin.elim0
    output ()

/-- The counting-down loop with its body inline, and every clause of the `repeat downward` line.
The header of the line continues on a second line. The `protocol` clause takes the
`OracleProtocolSpec` family `roundProtocolSpec F` as it is. -/
def downLoop (n : ℕ) : OracleScript ((Fin n → F) → F) (wordSlot F).bundle Unit OracleBundle.empty
    (repeatDownProtocolSpec (fun _ => roundProtocolSpec F) n OracleProtocolSpec.done) :=
  protocol
    input f
    repeat downward k < n from (0, f), statement DownClaim F k, oracles (wordSlot F).bundle,
        witness Unit, protocol roundProtocolSpec F
      input (c, f), oracles h
      prover sends g : F := c
      verifier checks "claim" : g = c
      verifier sends challenge r : F
      output (g + r, fun xs => f (Fin.cons r xs)), oracles h
    input (c, f), oracles h
    verifier queries v := h c
    verifier checks "final" : v = f Fin.elim0
    output ()

/-- The inline loop is `Choreo.repeatDown` over the round written as its own script, started from
the claim `(0, f)` with `n` variables left. -/
example (n : ℕ) :
    downLoop (F := F) n = fun f =>
      Choreo.repeatDown (m := .oracle) (T := fun k => DownClaim F k)
        (B := fun _ => (wordSlot F).bundle)
        (W := fun _ => Unit) (p := fun _ => roundProtocolSpec F) n (fun k => downRound k) downTail
        (0, f) :=
  rfl

/-- Round `k` of the evaluation loop: the verifier draws a digit `r` and fixes the first of the
`k + 1` variables left to it. -/
def evalRound (k : ℕ) :
    OracleScript ((Fin (k + 1) → ℕ) → ℕ) .empty ((Fin k → ℕ) → ℕ) .empty digitProtocolSpec :=
  protocol
    input f
    verifier sends challenge r : Fin 8
    output fun xs => f (Fin.cons r.val xs)

/-- The tail of the evaluation loop: the value of the function of no variables. -/
def evalTail : OracleScript ((Fin 0 → ℕ) → ℕ) .empty ℕ .empty OracleProtocolSpec.done :=
  protocol
    input f
    output f Fin.elim0

/-- The evaluation loop. The rounds `n - 1, …, 0` fix the variables of `f` to the challenges, in
the order the verifier draws them. The tail outputs the value. -/
def evalLoop (n : ℕ) : OracleScript ((Fin n → ℕ) → ℕ) .empty ℕ .empty
    (repeatDownProtocolSpec (fun _ => digitProtocolSpec) n OracleProtocolSpec.done) :=
  protocol
    input f
    repeat downward k < n, statement ((Fin k → ℕ) → ℕ)
      run evalRound k
    run evalTail

/-- The evaluation loop is `Choreo.repeatDown` over `evalRound`, with `evalTail` as its tail. -/
theorem evalLoop_eq (n : ℕ) :
    evalLoop n = fun f =>
      Choreo.repeatDown (T := fun k => (Fin k → ℕ) → ℕ) (B := Function.const ℕ _)
        (W := Function.const ℕ _) (p := Function.const ℕ _) n (fun k x => evalRound k x)
        (fun x => evalTail x) f :=
  rfl

/-- **The evaluation loop peels its first round off the front**, by definition. The loop of
`n + 1` rounds is round `n` followed by the loop of `n` rounds, with no cast. -/
theorem evalLoop_succ (n : ℕ) :
    evalLoop (n + 1) = fun f => (evalRound n f).bind (evalLoop n) :=
  rfl

/-- The function `100 * x₀ + 10 * x₁ + x₂` of three digits. -/
def threeDigitValue (xs : Fin 3 → ℕ) : ℕ := 100 * xs 0 + 10 * xs 1 + xs 2

-- The rounds fix `x₀ := 2`, `x₁ := 3` and `x₂ := 4`, in the order of the challenges.
/-- info: 234 -/
#guard_msgs in
#eval (evalLoop 3 threeDigitValue).eval () digits234 |>.2.1

example : ((evalLoop 3 threeDigitValue).eval () digits234).2.1 = 234 := by decide

/-- Every honest run of a round of the evaluation loop accepts. -/
theorem evalRound_perfectlyComplete (k : ℕ) :
    PerfectlyComplete (evalRound k) Set.univ Set.univ := by
  intro stmt w _ obs hobs
  simp only [jointRun, evalRound, jointRunAux_challenge, jointRunAux_finish, simulateQ_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hobs
  obtain ⟨_, -, _, rfl, rfl⟩ := hobs
  simp

/-- Every honest run of the tail of the evaluation loop accepts. -/
theorem evalTail_perfectlyComplete : PerfectlyComplete evalTail Set.univ Set.univ := by
  intro stmt w _ obs hobs
  simp only [jointRun, evalTail, jointRunAux_finish, support_pure, Set.mem_singleton_iff] at hobs
  subst hobs
  simp

/-- **Completeness of the evaluation loop**, from that of its rounds, by
`Choreo.PerfectlyComplete.repeatDown`. -/
theorem evalLoop_perfectlyComplete (n : ℕ) :
    PerfectlyComplete (evalLoop n) Set.univ Set.univ := by
  rw [evalLoop_eq]
  exact PerfectlyComplete.repeatDown (m := .oracle) (T := fun k => (Fin k → ℕ) → ℕ)
    (B := fun _ => .empty) (W := fun _ => Unit) (p := fun _ => digitProtocolSpec) n
    (fun _ => Set.univ) (fun k => evalRound_perfectlyComplete k) evalTail_perfectlyComplete

/-- **Round-by-round soundness of the evaluation loop**, with the uniform sampler of its protocol,
from that of its rounds, by `Choreo.rbrSoundness_repeatDown_uniform`. The languages are all
inputs: the test checks how the theorem assembles the rounds, not a protocol's security. -/
example (n : ℕ) :
    (oracleVerifier (evalLoop n)).rbrSoundness Set.univ Set.univ
      ⟨uniformDraw (repeatDownProtocolSpec (fun _ => digitProtocolSpec) n OracleProtocolSpec.done)⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n OracleProtocolSpec.done (fun _ _ => 0)
        fun _ => 0) := by
  rw [evalLoop_eq]
  exact rbrSoundness_repeatDown_uniform (T := fun k => (Fin k → ℕ) → ℕ) (B := fun _ => .empty)
    (W := fun _ => Unit) (p := fun _ => digitProtocolSpec) n (fun k x => evalRound k x)
    (fun x => evalTail x) (fun _ => Set.univ) _ (fun _ => rbrSoundness_univ _ _ _ _)
    (rbrSoundness_univ _ _ _ _)

/-- **Soundness of the evaluation loop with summed errors**, by `Choreo.soundness_repeatDown`.
The errors are `0`, and so is their sum. -/
example (n : ℕ) :
    (oracleVerifier (evalLoop n)).soundness
      (.ofStateless ⟨repeatDownNodes n OracleProtocolSpec.done
        (fun _ => uniformDraw digitProtocolSpec) (uniformDraw OracleProtocolSpec.done)⟩)
      Set.univ Set.univ ((∑ _ : Fin n, 0) + 0) := by
  rw [evalLoop_eq]
  exact soundness_repeatDown (T := fun k => (Fin k → ℕ) → ℕ) (B := fun _ => .empty)
    (W := fun _ => Unit) (p := fun _ => digitProtocolSpec) n (fun k x => evalRound k x)
    (fun x => evalTail x) (fun _ => Set.univ) (fun _ => ⟨uniformDraw digitProtocolSpec⟩)
    (drawTail := ⟨uniformDraw OracleProtocolSpec.done⟩) (fun _ _ => 0) (fun _ => 0) 0
    (fun _ => rbrSoundness_univ _ _ _ _) (rbrSoundness_univ _ _ _ (fun _ => 0))
    (fun _ _ => by simp) fun _ => by simp

/-- A loop of zero rounds that counts down, over any family, has the tail's uniform sampler. -/
example (p : ℕ → OracleProtocolSpec) (q : OracleProtocolSpec) [HasUniformChallenges q] :
    uniformDraw (repeatDownProtocolSpec p 0 q) = uniformDraw q :=
  rfl

/-- A loop index may be named `downward`. `repeat downward < 2` is then a loop that counts up. -/
def upNamedDownward : OracleScript ℕ .empty ℕ .empty
    (repeatProtocolSpec (fun _ => OracleProtocolSpec.done) 2 OracleProtocolSpec.done) :=
  protocol
    input x
    repeat downward < 2, statement ℕ
      run fun y => addOne (y + downward)
    run pass

example : upNamedDownward = fun x =>
    Choreo.repeatUp (T := fun _ => ℕ) (B := Function.const ℕ _) (W := Function.const ℕ _)
      (p := Function.const ℕ _) 2 (fun i y => addOne (y + i)) (fun y => pass y) x :=
  rfl

end repeatDown

/-! ### 4d. The type of the `protocol` clause

The macro passes the family of a `protocol` clause to `Choreo.repeatUp` or `Choreo.repeatDown`
before Lean knows the mode of the script. Lean infers the mode from the type of the family, through
the unification hints `Mode.treeOracle` and `Mode.treePlain`. The tests below give the clause a
family of `OracleProtocolSpec`s, of `Mode.oracle.Tree`s, of `ProtocolSpec`s and of
`Mode.plain.Tree`s. Each loop equals the corresponding combinator, `Choreo.repeatUp` or
`Choreo.repeatDown`, over the round family that the clause supplies. -/

section protocolClause

/-- A family of `OracleProtocolSpec`s. -/
example (p : ℕ → OracleProtocolSpec) (q : OracleProtocolSpec) (n : ℕ)
    (round : (i : ℕ) → OracleScript ℕ .empty ℕ .empty (p i))
    (tail : OracleScript ℕ .empty ℕ .empty q) :
    (protocol
      input x
      repeat i < n, statement ℕ, protocol p i
        run round i
      run tail : OracleScript ℕ .empty ℕ .empty (repeatProtocolSpec p n q)) = fun x =>
      Choreo.repeatUp (T := fun _ => ℕ) (B := Function.const ℕ _) (W := Function.const ℕ _)
        (p := p) n (fun i y => round i y) (fun y => tail y) x :=
  rfl

/-- A family of `Mode.oracle.Tree`s, the type of the family in `Choreo.repeatUp`. -/
example (p : ℕ → Mode.oracle.Tree) (q : OracleProtocolSpec) (n : ℕ)
    (round : (i : ℕ) → OracleScript ℕ .empty ℕ .empty (p i))
    (tail : OracleScript ℕ .empty ℕ .empty q) :
    (protocol
      input x
      repeat i < n, statement ℕ, protocol p i
        run round i
      run tail : OracleScript ℕ .empty ℕ .empty (repeatProtocolSpec p n q)) = fun x =>
      Choreo.repeatUp (T := fun _ => ℕ) (B := Function.const ℕ _) (W := Function.const ℕ _)
        (p := p) n (fun i y => round i y) (fun y => tail y) x :=
  rfl

/-- A family of `ProtocolSpec`s, in a plain script. -/
example (p : ℕ → ProtocolSpec) (q : ProtocolSpec) (n : ℕ)
    (round : (i : ℕ) → PlainScript ℕ ℕ (p i)) (tail : PlainScript ℕ ℕ q) :
    (protocol
      input x
      repeat i < n, statement ℕ, protocol p i
        run round i
      run tail : PlainScript ℕ ℕ (repeatProtocolSpec p n q)) = fun x =>
      Choreo.repeatUp (T := fun _ => ℕ) (B := Function.const ℕ _) (W := Function.const ℕ _)
        (p := p) n (fun i y => round i y) (fun y => tail y) x :=
  rfl

/-- A family of `Mode.plain.Tree`s, in a plain script that counts down. -/
example (p : ℕ → Mode.plain.Tree) (q : ProtocolSpec) (n : ℕ)
    (round : (k : ℕ) → PlainScript ℕ ℕ (p k)) (tail : PlainScript ℕ ℕ q) :
    (protocol
      input x
      repeat downward k < n, statement ℕ, protocol p k
        run round k
      run tail : PlainScript ℕ ℕ (repeatDownProtocolSpec p n q)) = fun x =>
      Choreo.repeatDown (T := fun _ => ℕ) (B := Function.const ℕ _) (W := Function.const ℕ _)
        (p := p) n (fun k y => round k y) (fun y => tail y) x :=
  rfl

end protocolClause

/-! ### 5. Blocks that must not elaborate -/

section errors

variable (s₁ : OracleScript F (wordSlot F).bundle (F × F) (wordSlot F).bundle
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done))

/--
error: a `run` line after an oracle message of the block needs `using M`, an oracle map from the
oracles in scope to the input oracles of the script
-/
#guard_msgs (whitespace := lax) in
example : OracleScript F (wordSlot F).bundle (F × F) (wordSlot F).bundle
    (OracleProtocolSpec.oracle (F → F) inferInstance
      (OracleProtocolSpec.challenge F OracleProtocolSpec.done)) :=
  protocol
    input x, oracles f
    prover sends oracle g : F → F := fun z => z + x
    run s₁

/--
error: `f` names an oracle before a `run` or `repeat` line. After such a line, the oracles in scope
are the output oracles of the script it runs, and the prover's state is the state at its end. Name
them with the `oracles` and `witness` clauses of the line, or of an `input` line after a loop.
-/
#guard_msgs (whitespace := lax) in
example : OracleScript F (wordSlot F).bundle F (wordSlot F).bundle
    (FreeM.append (OracleProtocolSpec.challenge F OracleProtocolSpec.done) fun _ =>
      OracleProtocolSpec.done) :=
  protocol
    input x, oracles f
    run y ← s₁
    verifier queries v := f 0
    output v, oracles f

/-- error: the last line of a block is its output and names nothing: write `run e` -/
#guard_msgs in
example : OracleScript F (wordSlot F).bundle (F × F) (wordSlot F).bundle
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done) :=
  protocol
    input x, oracles f
    run y ← s₁

open Lean Elab Command in
/-- Parse `s` as a line of the `protocol` notation. Log `parsed` if it parses, and the parse error
otherwise. -/
def reportLineParse (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `protocolLine s with
  | .ok _ => logInfo "parsed"
  | .error e => logError e

/-- info: parsed -/
#guard_msgs in
run_cmd reportLineParse "repeat i < 2, statement ℕ\n  run pass"

-- The removed form `repeat i < n : T` gives the statement family as a type ascription. It no
-- longer parses.
/-- error: <input>:1:13: expected ',' -/
#guard_msgs in
run_cmd reportLineParse "repeat i < 2 : ℕ\n  run pass"

end errors

end Choreo.RunRepeatTests

/-! ### 6. Axioms -/

run_cmd do
  for decl in [``Interactive.Choreo.repeatUp_succ,
      ``Interactive.Choreo.repeatNodes_le,
      ``Interactive.Choreo.UniformChallenges.draw_append,
      ``Interactive.Choreo.UniformChallenges.draw_repeat,
      ``Interactive.Choreo.uniformDraw_append,
      ``Interactive.Choreo.uniformDraw_repeatProtocolSpec,
      ``Interactive.Choreo.jointRunAux_mapBundle,
      ``Interactive.Choreo.support_jointRunAux_bindPath,
      ``Interactive.Choreo.PerfectlyComplete.completeness,
      ``Interactive.Choreo.PerfectlyComplete.bindPath,
      ``Interactive.Choreo.PerfectlyComplete.bind,
      ``Interactive.Choreo.PerfectlyComplete.repeatUp,
      ``Interactive.Choreo.rbrSoundness_bindPath,
      ``Interactive.Choreo.rbrSoundness_bind,
      ``Interactive.Choreo.rbrSoundness_repeatUp,
      ``Interactive.Choreo.rbrSoundness_repeatUp_uniform,
      ``Interactive.Choreo.sum_challengeNodesOn_repeatNodes_le,
      ``Interactive.Choreo.card_challengeNodesOn_repeatProtocolSpec_le,
      ``Interactive.Choreo.soundness_of_rbrSoundness_le,
      ``Interactive.Choreo.soundness_repeatUp,
      ``Interactive.Choreo.repeatDown_succ,
      ``Interactive.Choreo.repeatDownNodes_le,
      ``Interactive.Choreo.UniformChallenges.draw_repeatDown,
      ``Interactive.Choreo.uniformDraw_repeatDownProtocolSpec,
      ``Interactive.Choreo.PerfectlyComplete.repeatDown,
      ``Interactive.Choreo.rbrSoundness_repeatDown,
      ``Interactive.Choreo.rbrSoundness_repeatDown_uniform,
      ``Interactive.Choreo.sum_challengeNodesOn_repeatDownNodes_le,
      ``Interactive.Choreo.card_challengeNodesOn_repeatDownProtocolSpec_le,
      ``Interactive.Choreo.soundness_repeatDown,
      ``Choreo.RunRepeatTests.evalLoop_eq,
      ``Choreo.RunRepeatTests.evalLoop_succ,
      ``Choreo.RunRepeatTests.evalLoop_perfectlyComplete,
      ``Choreo.RunRepeatTests.echoLoop_eq,
      ``Choreo.RunRepeatTests.echoLoop_perfectlyComplete,
      ``Choreo.RunRepeatTests.repeatNodes_digitError] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
