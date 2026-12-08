/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Composition.ChainCompleteness

/-!
# Composed stage chains

A step stage draws a challenge `c` below 10, receives a message `m`, and accepts `m`
when `m` is the statement plus `c`. The first tests iterate it with
`StageChain.Composed.ofFinThen` and with `StageChain.Composed.iterate` over two-stage blocks, and
run the composed decisions on concrete transcripts.

The next tests compose two oracle lookups with `StageChain.Composed.cons` and with
`StageChain.Composed.consFree`, and count the input queries that one output query makes. A lifted
chain runs one step stage through `StageChain.Composed.lift` with a lens that keeps the input
oracles, then looks up the kept oracle.

The last tests prove completeness at symbolic length. An even stage has no messages: it accepts
an even statement `n` with the output `n + 2`. `StageChain.Provers.iterate` gives provers for `n`
even stages, `StageChain.Provers.iterate_induction` proves them complete with error `0`, and
`StageChain.Provers.completeness` gives completeness of the whole chain.

The count-down tests build chains with `StageChain.Composed.iterateDownFree` from segments that
each append one digit to the statement, and check that the segment added last runs first.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp MeasureTheory
open scoped ENNReal

namespace Interactive.ComposedChainTests

/-- The empty oracle bundle. -/
@[instance_reducible] def noOracles : OracleBundle :=
  OracleBundle.ofIndexed (fun i : PEmpty => PEmpty.elim i) fun i => i.elim

/-- A challenge, then a message. -/
def stepProtocol : OracleProtocol :=
  .liftBind (.challenge ℕ) fun _ => .liftBind (.message ℕ) fun _ => .pure ⟨⟩

/-- The step stage's challenge is a uniform number below 10. -/
def stepDraw : (c : ChallengeNode oracleRoles stepProtocol) →
    ProbComp (challengeSpec oracleRoles stepProtocol c)
  | ⟨.inl _, _⟩ => Fin.val <$> (liftM (unifSpec.query 9) : ProbComp (Fin 10))
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- Accept the message `m` when it is the statement plus the challenge, and forward the inputs. -/
def stepVerifier (B : OracleBundle) :
    OracleVerifier stepProtocol ℕ ℕ B B where
  verify stmt v := OptionT.mk do
    let c : ℕ := v.1
    let m : ℕ := v.2.1
    pure (if m = stmt + c then some m else none)
  outputMap _ _ := OracleMap.fst _ _

/-- The message of a step view. -/
def stepMessage (v : ViewTranscript stepProtocol) : ℕ := v.2.1

/-- The step decision accepts only its message. -/
def stepAccepts (B : OracleBundle) : OracleVerifier.Accepts (stepVerifier B) where
  out _ v _ := stepMessage v
  outQ _ v := pure (stepMessage v)
  simulateQ_outQ _ _ _ := rfl
  accepted stmt v data t h := by
    simp only [OracleVerifier.verifyWith, stepVerifier, OptionT.run_mk, simulateQ_pure] at h
    split at h
    · exact (Option.some.inj h).symm
    · exact absurd h (by simp)

/-! ## Iteration -/

/-- The step stage at every boundary of a chain with natural-number statements and no oracles. -/
def step {n : ℕ} (i : Fin n) : StageChain.UniformStage (fun _ => ℕ) (fun _ => noOracles) i :=
  ⟨stepProtocol, stepVerifier noOracles, stepDraw, stepAccepts noOracles⟩

/-- `n` step stages. -/
def steps (n : ℕ) : StageChain.Composed ℕ noOracles ℕ noOracles :=
  StageChain.Composed.ofFinThen n (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) step
    (.nil noOracles)

/-- Two step stages, then `t`. -/
def block (t : StageChain.Composed ℕ noOracles ℕ noOracles) :
    StageChain.Composed ℕ noOracles ℕ noOracles :=
  .cons stepProtocol (stepVerifier noOracles) stepDraw (stepAccepts noOracles) fun _ =>
    .cons stepProtocol (stepVerifier noOracles) stepDraw (stepAccepts noOracles) fun _ => t

/-- `n` blocks of two step stages. -/
def blocks (n : ℕ) : StageChain.Composed ℕ noOracles ℕ noOracles :=
  StageChain.Composed.iterate n (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) (fun _ => block)
    (.nil noOracles)

/-- Two step stages are two blocks of one stage each. -/
example : (steps 2).chain.protocol =
    stepProtocol.append fun _ => stepProtocol.append fun _ => (.pure ⟨⟩ : OracleProtocol) := rfl

/-- One block is two step stages. -/
example : (blocks 1).chain.protocol = (steps 2).chain.protocol := rfl

/-- The composed decision of `steps n` on a transcript, from the statement `stmt`. -/
def runSteps (n : ℕ) (stmt : ℕ) (tr : OracleTranscript (steps n).chain.protocol) :
    Option ℕ :=
  (steps n).verifier.verifyOn stmt (fun i => i.elim) tr

/-- The composed decision of `blocks n` on a transcript. -/
def runBlocks (n : ℕ) (stmt : ℕ) (tr : OracleTranscript (blocks n).chain.protocol) : Bool :=
  ((blocks n).verifier.verifyOn stmt (fun i => i.elim) tr).isSome

-- From 10, challenges 3 and 4 and messages 13 and 17: both checks pass.
example : (runSteps 2 10 ⟨(3 : ℕ), (13 : ℕ), (4 : ℕ), (17 : ℕ), ⟨⟩⟩ == some 17) = true := by decide

-- The second message is wrong, so the composite rejects.
example : (runSteps 2 10 ⟨(3 : ℕ), (13 : ℕ), (4 : ℕ), (18 : ℕ), ⟨⟩⟩ == none) = true := by decide

-- The first message is wrong. The second check passes from the wrong message, but the composite
-- still rejects.
example : (runSteps 2 10 ⟨(3 : ℕ), (14 : ℕ), (4 : ℕ), (18 : ℕ), ⟨⟩⟩ == none) = true := by decide

-- No stages: the chain accepts its input statement.
example : (runSteps 0 10 ⟨⟩ == some 10) = true := by decide

-- Two blocks, four checks that pass.
example : runBlocks 2 1
    ⟨(1 : ℕ), (2 : ℕ), (1 : ℕ), (3 : ℕ), (2 : ℕ), (5 : ℕ), (0 : ℕ), (5 : ℕ), ⟨⟩⟩ = true := by
  decide

-- Two blocks, with the last check failing.
example : (!runBlocks 2 1
    ⟨(1 : ℕ), (2 : ℕ), (1 : ℕ), (3 : ℕ), (2 : ℕ), (5 : ℕ), (0 : ℕ), (6 : ℕ), ⟨⟩⟩) = true := by
  decide

/-! ## Statement-free boundaries -/

/-- One function oracle `ℕ → ℕ`. -/
abbrev cellSlot (_ : PUnit) : OracleBundle :=
  OracleBundle.of (ℕ → ℕ) OracleInterface.instFunction

/-- The input bundle: one function oracle. -/
@[instance_reducible] def cells : OracleBundle := OracleBundle.indexed cellSlot

/-- The prover sends an index. -/
def lookupProtocol : OracleProtocol := .liftBind (.message ℕ) fun _ => .pure ⟨⟩

/-- The index of a lookup view. -/
def lookupIndex (v : ViewTranscript lookupProtocol) : ℕ := v.1

/-- Read the input oracle at the index the prover sent, accept the answer, and forward the
inputs. -/
def lookupVerifier (StmtIn : Type) :
    OracleVerifier lookupProtocol StmtIn ℕ cells cells where
  verify _ v := OptionT.mk do
    let y : ℕ ← liftM ((pathBundle cells lookupProtocol v.path).spec.query
      (.inl ⟨⟨⟩, lookupIndex v⟩))
    pure (some y)
  outputMap _ _ := OracleMap.fst _ _

/-- The lookup protocol has no challenges. -/
def lookupDraw : (c : ChallengeNode oracleRoles lookupProtocol) →
    ProbComp (challengeSpec oracleRoles lookupProtocol c)
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The lookup decision accepts the oracle's answer at the index, which takes one query to
compute. -/
def lookupAccepts (StmtIn : Type) : OracleVerifier.Accepts (lookupVerifier StmtIn) where
  out _ v data := data.1 ⟨⟩ (lookupIndex v)
  outQ _ v := liftM ((pathBundle cells lookupProtocol v.path).spec.query (.inl ⟨⟨⟩,
    lookupIndex v⟩))
  simulateQ_outQ _ _ _ := rfl
  accepted _ _ _ t h := by
    simp only [OracleVerifier.verifyWith, lookupVerifier, OptionT.run_mk] at h
    exact (Option.some.inj h).symm

/-- Two lookups composed with `StageChain.Composed.cons`. -/
def queriedLookups : StageChain.Composed ℕ cells ℕ cells :=
  .cons lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ) fun _ =>
    .cons lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ) fun _ => .nil cells

/-- The same two lookups composed with `StageChain.Composed.consFree`. -/
def freeLookups : StageChain.Composed ℕ cells ℕ cells :=
  .consFree lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ)
    (fun _ => OracleMap.fst _ _) (fun _ => rfl)
    (fun _ => .consFree lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ)
      (fun _ => OracleMap.fst _ _) (fun _ => rfl) (fun _ => .nil cells)
      fun _ => StageChain.Composed.nil_free _)
    fun _ => StageChain.Composed.consFree_free _ _ _ _ _ _ _ _

/-- The number of input-oracle queries that the query `q` to the oracle map `m` makes, with the
inputs answered from `data`. -/
def queryCount {B : OracleBundle} (data : B.Data) (m : OracleMap B cells)
    (q : cells.spec.Domain) : ℕ :=
  let count : QueryImpl B.spec (StateM ℕ) := ⟨fun q => do
    modify (· + 1)
    pure (B.answer data q)⟩
  ((simulateQ count (m.impl q)).run 0).2

/-- The transcript with indices 2 and 3. -/
def lookupTranscript : OracleTranscript queriedLookups.chain.protocol :=
  ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩

/-- The input oracle answers `n + 100`. -/
def lookupData :
    (pathBundle cells queriedLookups.chain.protocol (toView _ lookupTranscript).path).Data :=
  (fun _ n => n + 100, viewMessages _ lookupTranscript)

-- Through `cons`, each boundary first recomputes the earlier stage's accepted statement, so one
-- query to the output oracle makes three input queries.
example : (queryCount lookupData
    (queriedLookups.verifier.outputMap 0 (toView _ lookupTranscript))
    ⟨⟨⟩, (0 : ℕ)⟩ == 3) = true := by decide

-- Through `consFree`, it makes one.
example : (queryCount lookupData
    (freeLookups.verifier.outputMap 0 (toView _ lookupTranscript))
    ⟨⟨⟩, (0 : ℕ)⟩ == 1) = true := by decide

-- Both chains decide alike: the second lookup accepts the answer at index 3.
example : (queriedLookups.verifier.verifyOn 0 (fun _ n => n + 100)
    ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩).isSome = true := by decide
example : (freeLookups.verifier.verifyOn 0 (fun _ n => n + 100)
    ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩).isSome = true := by decide

/-! ## A lifted chain that keeps its input oracles -/

/-- One step stage over the function oracle, as a chain. -/
def innerStep : StageChain.Composed ℕ cells ℕ cells :=
  .cons stepProtocol (stepVerifier cells) stepDraw (stepAccepts cells) fun _ => .nil cells

/-- The lens answers the inner inputs with the outer ones, keeps the outer inputs as the outputs,
and pairs the outer statement with the inner output statement. -/
def keepLens : OracleStatementLens innerStep.chain.protocol ℕ ℕ (ℕ × ℕ) ℕ cells cells cells
    cells :=
  OracleStatementLens.virtual id fun _ => OracleMap.id cells

/-- The lifted step, then a lookup into the kept oracle. -/
def lifted : StageChain.Composed ℕ cells ℕ cells :=
  innerStep.lift keepLens fun _ =>
    .cons lookupProtocol (lookupVerifier (ℕ × ℕ)) lookupDraw
      (lookupAccepts _) fun _ => .nil cells

-- From 10 with challenge 3, the lifted step accepts the message 13, and the lookup at index 4
-- accepts.
example : (lifted.verifier.verifyOn 10 (fun _ n => n + 100)
    ⟨(3 : ℕ), (13 : ℕ), (4 : ℕ), ⟨⟩⟩).isSome = true := by decide

-- The message 14 is wrong, so the lifted step rejects and the composite rejects.
example : (!(lifted.verifier.verifyOn 10 (fun _ n => n + 100)
    ⟨(3 : ℕ), (14 : ℕ), (4 : ℕ), ⟨⟩⟩).isSome) = true := by decide

/-! ## Completeness at symbolic length -/

/-- The empty protocol. -/
abbrev zero : OracleProtocol := .pure ⟨⟩

/-- The empty protocol has no challenges. -/
def zeroDraw : (c : ChallengeNode oracleRoles zero) →
    ProbComp (challengeSpec oracleRoles zero c) :=
  fun c => c.val.elim

/-- Accept an even statement `n` with the output `n + 2`, and forward the inputs. -/
def evenVerifier : OracleVerifier zero ℕ ℕ noOracles noOracles where
  verify stmt _ := OptionT.mk (pure (if stmt % 2 = 0 then some (stmt + 2) else none))
  outputMap _ _ := OracleMap.fst _ _

/-- The even decision accepts only the statement plus 2. -/
def evenAccepts : OracleVerifier.Accepts evenVerifier where
  out stmt _ _ := stmt + 2
  outQ stmt _ := pure (stmt + 2)
  simulateQ_outQ _ _ _ := rfl
  accepted stmt v data t h := by
    simp only [OracleVerifier.verifyWith, evenVerifier, OptionT.run_mk, simulateQ_pure] at h
    split at h
    · exact (Option.some.inj h).symm
    · exact absurd h (by simp)

/-- The even stage at every boundary. -/
def even {n : ℕ} (i : Fin n) : StageChain.UniformStage (fun _ => ℕ) (fun _ => noOracles) i :=
  ⟨zero, evenVerifier, zeroDraw, evenAccepts⟩

/-- `n` even stages. -/
def evens (n : ℕ) : StageChain.Composed ℕ noOracles ℕ noOracles :=
  StageChain.Composed.ofFinThen n (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) even
    (.nil noOracles)

/-- The relation at every boundary: the statement is even. The witness carries nothing. -/
def isEven : Set ((ℕ × noOracles.Data) × Unit) := {x | x.1.1 % 2 = 0}

/-- The honest even prover hands over the statement plus 2 and the input data. -/
def evenProver : OracleProver zero ℕ noOracles Unit ℕ noOracles Unit :=
  fun stmt data _ => show OracleComp unifSpec _ from pure ((stmt + 2, data), ())

/-- On an even statement, the even stage runs to one accepted outcome. -/
theorem even_runOutcome (stmt : ℕ) (data : noOracles.Data) (h : stmt % 2 = 0) :
    (StageChain.Provers.stage evenVerifier evenProver).runOutcome stmt data () =
      pure ⟨⟨⟩, ((stmt + 2, data), ()), some (stmt + 2, data)⟩ := by
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq_verifyOn]
  simp only [TwoParty.Lens.run, Generic.ProverStrategy.simulate]
  erw [Interaction.TwoParty.Lens.runWith_pure
    (m := OracleComp (unifSpec + challengeSpec oracleRoles zero))]
  simp only [OracleVerifier.verifyOn, OracleVerifier.verifyWith, evenVerifier, h, ↓reduceIte,
    OptionT.run_mk, simulateQ_pure]
  rfl

/-- The even stage is complete with error `0` from `isEven` to `isEven`. -/
theorem even_completeness (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles zero)) :
    (StageChain.Provers.stage evenVerifier evenProver).completeness oracle
      isEven isEven 0 := by
  let : MeasurableSpace (Outcome oracleRoles zero
    (fun _ => OracleVerifier.Output ℕ noOracles × Unit)
    (OracleVerifier.Output ℕ noOracles)) := ⊤
  refine fun stmt w (h : stmt.1 % 2 = 0) => ?_
  change 1 - 0 ≤ 𝒟[oracle.experiment
    ((StageChain.Provers.stage evenVerifier evenProver).runOutcome stmt.1 stmt.2 w)] _
  rw [even_runOutcome stmt.1 stmt.2 h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact OutputJudgement.ofPair_honest_iff.mpr
      ⟨(stmt.1 + 2, stmt.2), rfl, rfl, show (stmt.1 + 2) % 2 = 0 by omega⟩

/-- Provers for `evens n`: the honest even prover at every stage, with `isEven` at every
boundary. -/
def evensProvers (n : ℕ) : StageChain.Provers isEven (evens n).chain Unit isEven :=
  StageChain.Provers.iterate n (S := fun _ => ℕ) (B := fun _ => noOracles) (W := fun _ => Unit)
    (R := fun _ => isEven) (fun i => (even i).seg)
    (fun _ _ Pt => .cons isEven evenProver 0 fun _ => Pt) (.nil noOracles) .nil

/-- The provers of `evens n` are complete, start from `isEven` and have error `0`, at symbolic
`n`. -/
theorem evensProvers_spec (n : ℕ) :
    (evensProvers n).Complete ∧ (evensProvers n).relIn = isEven ∧
      (evensProvers n).error = 0 :=
  StageChain.Provers.iterate_induction n (S := fun _ => ℕ) (B := fun _ => noOracles)
    (W := fun _ => Unit) (R := fun _ => isEven) (fun i => (even i).seg)
    (fun _ _ Pt => .cons isEven evenProver 0 fun _ => Pt)
    (fun _ _ Pt => Pt.Complete ∧ Pt.relIn = isEven ∧ Pt.error = 0)
    (fun _ _ Pt ⟨hc, _, herr⟩ => by
      refine ⟨StageChain.Provers.complete_cons _ _ _ _ (fun _ => even_completeness _)
        fun _ => hc, rfl, ?_⟩
      refine (StageChain.Provers.error_cons _ _ _ _).trans ?_
      simp [herr])
    (.nil noOracles) .nil ⟨trivial, rfl, rfl⟩

/-- Perfect completeness of `n` even stages, at symbolic `n`, for every challenge sampler. -/
example (n : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (evens n).chain.protocol) ProbComp) :
    ((evensProvers n).reduction (evens n).compatibility).completeness
      (.ofStateless challenges) isEven (evensProvers n).output 0 := by
  obtain ⟨hc, -, herr⟩ := evensProvers_spec n
  have h := StageChain.Provers.completeness (evensProvers n)
    (evens n).compatibility hc challenges
  rw [herr] at h
  exact h

/-! ## Count-down iteration -/

/-- Accept every statement `n` with the output `10 * n + t`, and forward the inputs. -/
def tagVerifier (t : ℕ) : OracleVerifier zero ℕ ℕ noOracles noOracles where
  verify stmt _ := OptionT.mk (pure (some (10 * stmt + t)))
  outputMap _ _ := OracleMap.fst _ _

/-- The tag decision accepts the statement with the digit `t` appended. -/
def tagAccepts (t : ℕ) : OracleVerifier.Accepts (tagVerifier t) where
  out stmt _ _ := 10 * stmt + t
  outQ stmt _ := pure (10 * stmt + t)
  simulateQ_outQ _ _ _ := rfl
  accepted stmt v data t' h := by
    simp only [OracleVerifier.verifyWith, tagVerifier, OptionT.run_mk, simulateQ_pure] at h
    exact (Option.some.inj h).symm

/-- Segment `k` puts the stage that appends the digit `k + 1` in front of the chain. -/
def tagSeg (k : ℕ) (t : StageChain.Composed ℕ noOracles ℕ noOracles) (ht : t.Free) :
    (c : StageChain.Composed ℕ noOracles ℕ noOracles) × c.Free :=
  StageChain.Composed.consFreeSeg zero (tagVerifier (k + 1)) zeroDraw (tagAccepts (k + 1))
    (fun _ => OracleMap.fst _ _) (fun _ => rfl) t ht

/-- The chain after `k` tag segments in front of the empty chain. -/
def tags (k : ℕ) : StageChain.Composed ℕ noOracles ℕ noOracles :=
  (StageChain.Composed.iterateDownFree (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) tagSeg
    (.nil noOracles) (StageChain.Composed.nil_free noOracles) k).1

-- The segment added last runs first: from 0, the three-segment chain appends 3, then 2, then 1.
example : ((tags 3).verifier.verifyOn 0 (fun i => i.elim) ⟨⟩ == some 321) = true := by decide

-- With no segments, the chain is the empty chain and accepts its input statement.
example : ((tags 0).verifier.verifyOn 7 (fun i => i.elim) ⟨⟩ == some 7) = true := by decide

end Interactive.ComposedChainTests
