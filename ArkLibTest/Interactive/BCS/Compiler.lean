/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/

import ArkLib.Interactive.BCS.Completeness

/-!
# Public choices and exact replay in the interactive BCS compiler

The prover chooses between a branch with no oracle messages and a branch with two. On the
second branch, the verifier reads a bit from the first oracle message at the challenge,
consults the clear input and queries the second oracle message at that bit. It then repeats
the first read. The selected bit determines whether the response and the proof for the
second oracle message have type `Bool` or `ℕ`.

A separate test uses the clear commitment scheme to check completeness for both bits and
the witness that the compiled prover returns at the leaf. A two-entry batch checks that
`protocolSampleable` selects the right Boolean sampler for each opening.

## Main definitions

* `echo` commits to the data itself. Each check makes one observable ambient query.
* `source` implements the two branches. Its input statement requests an optional extra read.
* `check` records the compiled verifier's verdict and the exact sequence of checks.

## Implementation notes

These tests adapt the missing and surplus answer cases of #1866. Changing the claims
also changes the opening protocol. Running the honest opening strategy on each modified
list supplies well-typed proofs, including for duplicates and unread positions.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.BCS.CompilerTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- A verification query records the oracle node and the position within its message. -/
abbrev audit : OracleSpec (Bool × Bool) := (Bool × Bool) →ₒ Unit

/-- Commit to the full data, open by sending the selected value, and record each check. -/
def echo {X : Type} (tag : Bool) (R : Bool → Type) [∀ i, DecidableEq (R i)]
    (read : X → (i : Bool) → R i) :
    FunctionalCommitment audit X ⟨Bool, R, read⟩ where
  PP := Unit
  Cm := X
  Aux := Unit
  setup := pure ()
  commit _ x := pure (x, ())
  openProtocolSpec i := .message (R i) fun _ => .done
  prover i _ _ _ data _ := pure ⟨read data i, pure ⟨⟩⟩
  verifier i := ⟨fun stmt tr => OptionT.mk do
    let _ ← QueryImpl.id' audit (tag, i)
    return if read stmt.2.1 i = tr.1 ∧ tr.1 = stmt.2.2 then some PUnit.unit else none⟩

/-- The second oracle message has a Boolean on the left and a number on the right. -/
abbrev Response : Bool → Type
  | false => Bool
  | true => ℕ

local instance (i : Bool) : DecidableEq (Response i) := by
  cases i <;> simp only [Response] <;> infer_instance

/-- Read either projection of the second oracle message. -/
def readPair (x : Bool × ℕ) : (i : Bool) → Response i
  | false => x.1
  | true => x.2

/-- Compare values of different response types using their numerical codes. -/
def code : (i : Bool) → Response i → ℕ
  | false, b => if b then 1 else 0
  | true, n => n

/-- The first oracle message is an ordinary bit-valued function. -/
abbrev first : OracleInterface (Bool → Bool) := OracleInterface.instFunction

/-- Dependent queries select the two components of the second oracle message. -/
abbrev second : OracleInterface (Bool × ℕ) := ⟨Bool, Response, readPair⟩

/-- The input is a single bit that enables acceptance. -/
abbrev inputs := OracleBundle.of Bool OracleInterface.instDefault

/-- Only the true branch contains any oracle messages. -/
abbrev spec : OracleProtocolSpec := .message Bool fun
  | false => .done
  | true => .oracle (Bool → Bool) first (.challenge Bool (.oracle (Bool × ℕ) second .done))

/-- The two checks use different tags, even at the same query. -/
def schemes : Schemes audit spec
  | false => ⟨⟩
  | true => (⟨echo false (fun _ => Bool) (fun f => f), (), inferInstanceAs (DecidableEq Bool)⟩,
      ⟨echo true Response readPair, (), inferInstanceAs (DecidableEq Bool)⟩, ⟨⟩)

/-- The true branch records the challenge between the two oracle markers. -/
abbrev view (c : Bool) : ViewTranscript spec := ⟨true, (), c, (), ⟨⟩⟩

/-- The clear input gates acceptance. An extra read makes first-read order observable. -/
def decision : OracleVerifier spec Bool ℕ inputs .empty where
  verify extra v := match v with
    | ⟨false, _⟩ => pure 0
    | ⟨true, (), c, (), _⟩ =>
      let o := (pathBundle inputs spec (view c).path).spec
      OptionT.mk do
        let a ← (liftM (o.query (.inr (.inl c))) : OracleComp o Bool)
        let ok ← (liftM (o.query (.inl ())) : OracleComp o Bool)
        let b ← (liftM (o.query (.inr (.inr (.inl a)))) : OracleComp o (Response a))
        let again ← (liftM (o.query (.inr (.inl c))) : OracleComp o Bool)
        if extra then
          let _ ← (liftM (o.query (.inr (.inr (.inl (!a))))) : OracleComp o (Response (!a)))
        return if ok && a == again then some (code a b) else none
  outputMap _ _ := OracleMap.toEmpty _

/-- The witness chooses the public branch. Negation redirects the second read. -/
def source : OracleReduction spec Bool inputs Bool ℕ .empty Unit where
  prover _ _ branch := match branch with
    | false => pure ⟨false, pure ((0, ()), ())⟩
    | true => pure ⟨true, pure ⟨Bool.not, pure fun c =>
        pure ⟨(true, 7), pure ((if (show Bool from c) then 1 else 7, ()), ())⟩⟩⟩
  verifier := decision

/-- Deterministic prover steps make no ambient calls or draws. -/
def step {α : Type} (p : OracleComp (unifSpec + audit) α) : α :=
  simulateQ (r := Id) (⟨fun
    | .inl n => (0 : Fin (n + 1))
    | .inr _ => ()⟩ : QueryImpl (unifSpec + audit) Id) p

/-- Collect every remaining message and fail if the suffix requests a challenge. -/
def collect {α : Type} : (p : ProtocolSpec) →
    ProverStrategy (unifSpec + audit) p (fun _ => α) → Option (Transcript p)
  | .pure _, _ => some ⟨⟩
  | .liftBind (.message _) next, P => do
    let ⟨x, more⟩ := step P
    return ⟨x, ← collect (next x) more⟩
  | .liftBind (.challenge _) _, _ => none

/-- Supply the sole challenge to the compiled prover on the branch that requests it. -/
def honest (branch c extra : Bool) : Option (Transcript (protocol schemes)) := do
  match step ((compile schemes source).prover (extra, true) branch) with
  | ⟨false, rest⟩ =>
    let ⟨claim, _⟩ := step rest
    return ⟨false, claim, ⟨⟩⟩
  | ⟨true, rest⟩ =>
    let ⟨a, receive⟩ := step rest
    let ⟨b, suffix⟩ := step ((step receive) c)
    let ⟨claims, proofs⟩ := step suffix
    return ⟨true, a, c, b, claims, ← collect (openings schemes (view c).path claims) proofs⟩

/-- Simulate the compiled verifier and log the positions passed to the opening verifiers. -/
def check (extra enabled : Bool) (wire : Transcript (protocol schemes)) :
    Option ℕ × List (Bool × Bool) :=
  let handler : QueryImpl audit (StateM (List (Bool × Bool))) :=
    ⟨fun q calls => ((), calls ++ [q])⟩
  (simulateQ handler ((verifier schemes decision).verify (extra, enabled) wire).run).run []

/-- On the empty branch the claims message is a unit and the protocol ends immediately. -/
example : openingPhase schemes ⟨false, ⟨⟩⟩ = .message Unit (fun _ => .done) := rfl

/-- Inspect both commitments and the ordered query lists actually sent by the prover. -/
def inspect (wire : Transcript (protocol schemes)) :
    Option ((Bool × Bool) × (Bool × ℕ) × List Bool × List Bool) :=
  match wire with
  | ⟨false, (), ⟨⟩⟩ => none
  | ⟨true, a, _, b, claims, _⟩ => some ((a false, a true), b, claims.1.1, claims.2.1.1)

/-- Exercise the empty branch, both challenges and an extra read of the second oracle message. -/
def casesToRun := [(false, false, false), (true, false, false), (true, true, false),
  (true, false, true)]

/--
info: [some none, some (some ((true, false), (true, 7), [false], [true])),
  some (some ((true, false), (true, 7), [true], [false])),
  some (some ((true, false), (true, 7), [false], [true, false]))]
-/
#guard_msgs in
#eval casesToRun.map fun (branch, c, extra) => (honest branch c extra).map inspect

-- Two reads at the same position in the first oracle message trigger just one opening.
/--
info: [some (some 0, []), some (some 7, [(false, false), (true, true)]),
  some (some 1, [(false, true), (true, false)]),
  some (some 7, [(false, false), (true, true), (true, false)])]
-/
#guard_msgs (whitespace := lax) in
#eval casesToRun.map fun (branch, c, extra) => (honest branch c extra).map (check extra true)

/-- The source read order includes the clear input and a repeat, before deduplication. -/
example : (decision.verifyWithLog false (view false) (true, Bool.not, (true, 7), ())).2 =
    [⟨.inr (.inl false), true⟩, ⟨.inl (), true⟩, ⟨.inr (.inr (.inl true)), (7 : ℕ)⟩,
      ⟨.inr (.inl false), true⟩] := rfl

/-- Submit arbitrary query lists, optionally flipping the answers for the first oracle message. -/
def submission (as bs : List Bool) (flip : Bool := false) :
    Claims schemes (view false).path :=
  let a : Bool → Bool := if flip then id else Bool.not
  (⟨as, first.batch.answer a as⟩, ⟨bs, second.batch.answer (true, 7) bs⟩, ())

/-- A selected right entry needs a numerical opening after the bit opening. -/
example : openings schemes (view false).path (submission [false] [true]) =
    .message Bool (fun _ => .message ℕ fun _ => .done) := rfl

/-- A selected left entry needs a Boolean opening instead. -/
example : openings schemes (view true).path (submission [true] [false]) =
    .message Bool (fun _ => .message Bool fun _ => .done) := rfl

/-- Run the honest opening strategy with both original commitments on the submitted queries. -/
def rebuild (c : Bool) (claims : Claims schemes (view false).path) :
    Option (Transcript (protocol schemes)) := do
  let cms : Commitments schemes (view c).path := (Bool.not, (true, 7), ())
  let P := openProver schemes (view c).path claims cms ((), (), ())
    (Bool.not, (true, 7), ())
  return ⟨true, Bool.not, c, (true, 7), claims,
    ← collect (openings schemes (view c).path claims) P⟩

/-- Missing data interrupts replay. -/
example : decision.replay false (view false) true
    (answers schemes (view false).path (submission [false] [])) = none := by decide

/-- A false input bit completes replay with a rejection. -/
example : decision.replay false (view false) false
    (answers schemes (view false).path (submission [false] [true])) = some none := by decide

/-- Flipping the first answer and redirecting the second read passes checked replay. -/
example : replay schemes decision (false, true) (view false) (submission [false] [false] true) =
    some 1 := by decide

/-- Modify the claims and record the result of the entire verifier, including authentication. -/
def attempt (as bs : List Bool) (flip c extra : Bool := false) (enabled : Bool := true) :=
  (rebuild c (submission as bs flip)).map (check extra enabled)

-- Missing, redirected, repeated, reordered and surplus entries all fail before any check.
-- The same holds when the clear input disables acceptance.
/-- info: true -/
#guard_msgs in
#eval [attempt [] [true], attempt [false] [], attempt [false] [true] (flip := true),
  attempt [false] [true] (c := true), attempt [false, false] [true], attempt [false] [true, true],
  attempt [false] [false, true] (extra := true), attempt [false, true] [true],
  attempt [false] [true, false], attempt [false] [true] (enabled := false)].all
    (· == some (none, []))

-- The wrong first answer redirects the read to a covered entry. Replay then succeeds,
-- but the first check fails. Both controls reach the second check.
/--
info: [some (none, [(false, false)]), some (some 7, [(false, false), (true, true)]),
  some (some 7, [(false, false), (true, true), (true, false)])]
-/
#guard_msgs in
#eval [attempt [false] [false] (flip := true), attempt [false] [true],
  attempt [false] [true, false] (extra := true)]

/-- Bypassing replay confirms that each proof would verify on its own. -/
def authentic (wire : Transcript (protocol schemes)) : Bool :=
  let ⟨v, cms, claims, proofs⟩ := parse schemes (openingPhase schemes) wire
  let verify := (openVerifier schemes v.path claims cms).verify ⟨⟩ proofs
  (simulateQ (r := Id) (⟨fun _ => ()⟩ : QueryImpl audit Id) verify.run : Option PUnit).isSome

-- These proofs authenticate the duplicate, the permuted list and the two surplus positions.
/-- info: [some true, some true, some true, some true] -/
#guard_msgs in
#eval [submission [false, false] [true], submission [false] [false, true],
  submission [false, true] [true], submission [false] [true, false]].map
  fun claims => (rebuild false claims).map authentic

end Interactive.BCS.CompilerTests

namespace Interactive.BCS.CompletenessTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec FunctionalCommitment

private abbrev ambient : OracleSpec Unit := Unit →ₒ Bool
private abbrev bit : OracleInterface Bool := ⟨Unit, Unit →ₒ Bool, fun b _ => b⟩
private abbrev p : OracleProtocolSpec := .oracle Bool bit .done

private def source : OracleReduction p Unit .empty Bool Bool .empty Bool where
  prover _ _ b := pure ⟨b, pure ((b, ()), !b)⟩
  verifier := {
    verify _ v := match v with
      | ⟨(), ⟨⟩⟩ =>
        let o := (pathBundle .empty p ⟨(), ⟨⟩⟩).spec
        OptionT.mk do
          let b ← (liftM (o.query (.inr (.inl ()))) : OracleComp o Bool)
          return some b
    outputMap _ _ := OracleMap.toEmpty _ }

local instance (u : bit.Query) : DecidableEq (bit.spec u) := inferInstanceAs (DecidableEq Bool)

private abbrev s : Schemes ambient p :=
  (⟨clear bit, (), inferInstanceAs (DecidableEq Unit)⟩, ⟨⟩)

local instance src (c : ChallengeNode oracleRoles p) :
    SampleableType (challengeSpec oracleRoles p c) := by
  rcases c with ⟨_ | ⟨_, i⟩, h⟩
  · contradiction
  · exact i.elim

local instance (c : ChallengeNode plainRoles (protocol s)) :
    SampleableType (challengeSpec plainRoles (protocol s) c) :=
  protocolSampleable s src (fun
    | .inl _ => fun _ i => i.val.elim
    | .inr i => nomatch i) c

private def output : Set (Bool × Bool) := {z | z.2 = !z.1}

private theorem source_complete :
    source.completeness Set.univ {z | (z.1.1, z.2) ∈ output} 0 := by
  let : MeasurableSpace (Outcome oracleRoles p (fun _ => (Bool × Unit) × Bool) (Bool × Unit)) := ⊤
  rintro ⟨⟨⟩, ⟨⟩⟩ b _
  change 1 - 0 ≤ 𝒟[(StatefulOracle.fresh _).experiment (source.runOutcome () () b)] _
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro z hz
    have h := StatefulOracle.support_experiment_subset _ _ hz
    change z ∈ support (pure ⟨⟨b, ⟨⟩⟩, ((b, ()), !b), some (b, ())⟩ :
      OracleComp (unifSpec + challengeSpec oracleRoles p) _) at h
    rw [mem_support_pure_iff] at h
    subst z
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨(b, ()), rfl, rfl, rfl⟩

private theorem perfectlyCorrect : PerfectlyCorrect s :=
  ⟨⟨rfl, fun _ i => i.val.elim, clear_fixedOracleCorrectness bit _⟩, trivial⟩

/-- Both input witnesses give completeness error zero starting with an empty cache. -/
example : (compile s source).completeness (.ofHandler ambient.randomOracle ∅)
    Set.univ output 0 :=
  compile_completeness_of_perfectlyCorrect s source Set.univ output 0 ∅ source_complete
    perfectlyCorrect

/-- Observe the actual leaf action and verdict. Any unexpected draw or world call fails. -/
private def result (b : Bool) : Option ((Bool × Bool) × Option Bool) :=
  match (compile s source).runOutcome ((), ()) b with
  | .pure z => some z.2
  | .liftBind _ _ => none

/-- info: [some ((false, true), some false), some ((true, false), some true)] -/
#guard_msgs in
#eval [result false, result true]

example (b : Bool) : ∃ w, result b = some ((b, w), some b) ∧
    (b, w) ∈ output ∧ (b, b) ∉ output := by
  cases b <;> exact ⟨_, rfl, rfl, by simp [output]⟩

end Interactive.BCS.CompletenessTests

namespace Interactive.BCS.SamplerTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec CompilerTests

private abbrev bit : OracleInterface Bool := ⟨Bool, Bool →ₒ Bool, fun b _ => b⟩

/-- Both positions open the same bit by echoing a Boolean challenge. -/
private abbrev echoBit : FunctionalCommitment audit Bool bit where
  PP := Unit
  Cm := Bool
  Aux := Unit
  setup := pure ()
  commit _ b := pure (b, ())
  openProtocolSpec _ := .challenge Bool (.message Bool fun _ => .done)
  prover _ _ _ _ _ _ := pure fun b => pure ⟨b, pure ⟨⟩⟩
  verifier _ := ⟨fun stmt tr => OptionT.mk (pure
    (if BEq.beq (α := Bool) tr.1 tr.2.1 && BEq.beq (α := Bool) stmt.2.1 stmt.2.2
      then some ⟨⟩ else none))⟩

private abbrev p : OracleProtocolSpec := .oracle Bool bit .done
private abbrev s : Schemes audit p := (⟨echoBit, (), inferInstanceAs (DecidableEq Bool)⟩, ⟨⟩)

private abbrev src (c : ChallengeNode oracleRoles p) :
    SampleableType (challengeSpec oracleRoles p c) := by
  rcases c with ⟨_ | ⟨_, i⟩, h⟩
  · contradiction
  · exact i.elim

/-- Negating the draw at position `true` preserves uniformity and distinguishes the two
samplers when the test supplies identical coins. -/
private abbrev openingSampleable : OpeningSampleable s
  | .inl _ => fun q => fun
    | ⟨.inl _, _⟩ => show SampleableType Bool from
        if (show Bool from q) then SampleableType.ofEquiv (α := Bool)
          ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
        else inferInstance
  | .inr i => nomatch i

private def draw (sampler : SampleableType Bool) : Bool :=
  simulateQ (r := Id) (⟨fun n => (0 : Fin (n + 1))⟩ : QueryImpl unifSpec Id) sampler.selectElem

/-- Follow the first echo to the second challenge in the compiled protocol. -/
private def echoes (q : Bool) : Bool × Bool :=
  let claims : Claims s ⟨(), ⟨⟩⟩ := (⟨[q, !q], fun _ => true⟩, ())
  let sampleable := protocolSampleable s src openingSampleable
  let first := draw (sampleable ⟨.inr ⟨true, .inr ⟨claims, .inl ⟨⟩⟩⟩, rfl⟩)
  let play := echoBit.sequentialBatch.prover claims.1.1 () true claims.1.2 true ()
  let ⟨a, rest⟩ := step ((step play) first)
  let second := draw (sampleable
    ⟨.inr ⟨true, .inr ⟨claims, .inr ⟨(), .inr ⟨a, .inl ⟨⟩⟩⟩⟩⟩, rfl⟩)
  (a, (step ((step rest) second)).1)

/-- info: [(true, false), (false, true)] -/
#guard_msgs in
#eval [echoes false, echoes true]

end Interactive.BCS.SamplerTests
