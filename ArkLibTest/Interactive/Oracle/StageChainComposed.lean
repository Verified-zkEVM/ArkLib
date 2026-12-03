/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Composition.ChainCompleteness

/-!
# Composed stage chains

A step stage draws a challenge `c` from an ambient coin, receives a message `m`, and accepts `m`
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
`StageChain.Provers.completeness_of_stateless` gives completeness of the whole chain.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interactive.Oracle Interaction.TwoParty.Lens
  OracleComp MeasureTheory
open scoped ENNReal

namespace Interactive.ComposedChainTests

/-- One coin with natural-number answers. -/
abbrev coin : OracleSpec.{0, 0} Unit := Unit →ₒ ℕ

instance coin_nonempty : ∀ t, Nonempty (coin.Range t) := fun _ => ⟨(0 : ℕ)⟩

/-- The empty oracle bundle. -/
@[instance_reducible] def noOracles : OracleBundle :=
  OracleBundle.ofIndexed (fun i : PEmpty => PEmpty.elim i) fun i => i.elim

/-- A challenge, then a message. -/
def stepProtocol : OracleProtocol :=
  .liftBind (.challenge ℕ) fun _ => .liftBind (.message ℕ) fun _ => .pure ⟨⟩

/-- The step stage's challenge is one coin flip. -/
def stepDraw : (c : ChallengeNode oracleRoles stepProtocol) →
    OracleComp coin (challengeSpec oracleRoles stepProtocol c)
  | ⟨.inl _, _⟩ => liftM (coin.query ())
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- Accept the message `m` when it is the statement plus the challenge, and forward the inputs. -/
def stepVerifier (B : OracleBundle) :
    OracleVerifier coin stepProtocol ℕ (fun _ => ℕ) B (fun _ => B) where
  decide stmt _ v := OptionT.mk do
    let c : ℕ := v.val.1
    let m : ℕ := v.val.2.1
    pure (if m = stmt + c then some m else none)
  outputMap _ _ _ := OracleMap.fst _ _

/-- The message of a step view. -/
def stepMessage {path : Path stepProtocol} (v : View stepProtocol path) : ℕ := v.val.2.1

/-- The step decision accepts only its message. -/
def stepAccepts (B : OracleBundle) : OracleVerifier.Accepts (stepVerifier B) where
  out _ _ v _ := stepMessage v
  outQ _ _ v := pure (stepMessage v)
  simulateQ_outQ _ _ _ _ := rfl
  accepted stmt path v data t h := by
    simp only [OracleVerifier.decideWith, stepVerifier, OptionT.run_mk, simulateQ_pure] at h
    split at h
    · exact Option.some.inj (eq_of_mem_support_pure _ h)
    · exact absurd (eq_of_mem_support_pure _ h) (by simp)

/-! ## Iteration -/

/-- The step stage at every boundary of a chain with natural-number statements and no oracles. -/
def step {n : ℕ} (i : Fin n) : StageChain.UniformStage coin (fun _ => ℕ) (fun _ => noOracles) i :=
  ⟨stepProtocol, stepVerifier noOracles, stepDraw, stepAccepts noOracles⟩

/-- `n` step stages. -/
def steps (n : ℕ) : StageChain.Composed coin ℕ noOracles :=
  StageChain.Composed.ofFinThen n (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) step
    (.nil noOracles)

/-- Two step stages, then `t`. -/
def block (t : StageChain.Composed coin ℕ noOracles) : StageChain.Composed coin ℕ noOracles :=
  .cons stepProtocol (stepVerifier noOracles) stepDraw (stepAccepts noOracles) fun _ =>
    .cons stepProtocol (stepVerifier noOracles) stepDraw (stepAccepts noOracles) fun _ => t

/-- `n` blocks of two step stages. -/
def blocks (n : ℕ) : StageChain.Composed coin ℕ noOracles :=
  StageChain.Composed.iterate n (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) (fun _ => block)
    (.nil noOracles)

/-- Two step stages are two blocks of one stage each. -/
example : (steps 2).chain.protocol =
    stepProtocol.append fun _ => stepProtocol.append fun _ => (.pure ⟨⟩ : OracleProtocol) := rfl

/-- One block is two step stages. -/
example : (blocks 1).chain.protocol = (steps 2).chain.protocol := rfl

/-- Every coin answers zero. The step decisions make no coin queries. -/
def zeroCoin : QueryImpl coin Id := ⟨fun _ => (0 : ℕ)⟩

/-- The accepted statement of `steps n` has type `ℕ` at every path. -/
theorem steps_Out (n : ℕ) (path : Path (steps n).chain.protocol) : (steps n).chain.Out path = ℕ :=
  StageChain.Composed.ofFinThen_Out n (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) step _
    (fun _ => rfl) path

/-- The composed decision of `steps n` on a transcript, from the statement `stmt`. -/
def runSteps (n : ℕ) (stmt : ℕ) (tr : Transcript oracleRoles (steps n).chain.protocol) :
    Option ℕ :=
  (simulateQ zeroCoin ((steps n).verifier.decideOn stmt (fun i => i.elim) tr)).map
    (cast (steps_Out n tr.path))

/-- The composed decision of `blocks n` on a transcript. -/
def runBlocks (n : ℕ) (stmt : ℕ) (tr : Transcript oracleRoles (blocks n).chain.protocol) : Bool :=
  (simulateQ zeroCoin ((blocks n).verifier.decideOn stmt (fun i => i.elim) tr)).isSome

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
def lookupIndex {path : Path lookupProtocol} (v : View lookupProtocol path) : ℕ := v.val.1

/-- Read the input oracle at the index the prover sent, accept the answer, and forward the
inputs. -/
def lookupVerifier (StmtIn : Type) :
    OracleVerifier coin lookupProtocol StmtIn (fun _ => ℕ) cells (fun _ => cells) where
  decide _ path v := OptionT.mk do
    let y : ℕ ← liftM ((coin + (pathBundle cells lookupProtocol path).spec).query
      (.inr (.inl ⟨⟨⟩, lookupIndex v⟩)))
    pure (some y)
  outputMap _ _ _ := OracleMap.fst _ _

/-- The lookup protocol has no challenges. -/
def lookupDraw : (c : ChallengeNode oracleRoles lookupProtocol) →
    OracleComp coin (challengeSpec oracleRoles lookupProtocol c)
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The lookup decision accepts the oracle's answer at the index, which takes one query to
compute. -/
def lookupAccepts (StmtIn : Type) : OracleVerifier.Accepts (lookupVerifier StmtIn) where
  out _ _ v data := data.1 ⟨⟩ (lookupIndex v)
  outQ _ path v := liftM ((pathBundle cells lookupProtocol path).spec.query (.inl ⟨⟨⟩,
    lookupIndex v⟩))
  simulateQ_outQ _ _ _ _ := rfl
  accepted _ _ _ _ t h := by
    simp only [OracleVerifier.decideWith, lookupVerifier, OptionT.run_mk] at h
    exact Option.some.inj (eq_of_mem_support_pure _ h)

/-- Two lookups composed with `StageChain.Composed.cons`. -/
def queriedLookups : StageChain.Composed coin ℕ cells :=
  .cons lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ) fun _ =>
    .cons lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ) fun _ => .nil cells

/-- The same two lookups composed with `StageChain.Composed.consFree`. -/
def freeLookups : StageChain.Composed coin ℕ cells :=
  .consFree lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ)
    (fun _ _ => OracleMap.fst _ _) (fun _ => rfl)
    (fun _ => .consFree lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ)
      (fun _ _ => OracleMap.fst _ _) (fun _ => rfl) (fun _ => .nil cells)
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
def lookupTranscript : Transcript oracleRoles queriedLookups.chain.protocol :=
  ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩

/-- The input oracle answers `n + 100`. -/
def lookupData : (pathBundle cells queriedLookups.chain.protocol lookupTranscript.path).Data :=
  (fun _ n => n + 100, oracleMessages _ lookupTranscript)

-- Through `cons`, each boundary first recomputes the earlier stage's accepted statement, so one
-- query to the output oracle makes three input queries.
example : (queryCount lookupData
    (queriedLookups.verifier.outputMap 0 lookupTranscript.path (toView _ lookupTranscript))
    ⟨⟨⟩, (0 : ℕ)⟩ == 3) = true := by decide

-- Through `consFree`, it makes one.
example : (queryCount lookupData
    (freeLookups.verifier.outputMap 0 lookupTranscript.path (toView _ lookupTranscript))
    ⟨⟨⟩, (0 : ℕ)⟩ == 1) = true := by decide

-- Both chains decide alike: the second lookup accepts the answer at index 3.
example : ((simulateQ zeroCoin (queriedLookups.verifier.decideOn 0 (fun _ n => n + 100)
    ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩)).isSome) = true := by decide
example : ((simulateQ zeroCoin (freeLookups.verifier.decideOn 0 (fun _ n => n + 100)
    ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩)).isSome) = true := by decide

/-! ## A lifted chain that keeps its input oracles -/

/-- One step stage over the function oracle, as a chain. -/
def innerStep : StageChain.Composed coin ℕ cells :=
  .cons stepProtocol (stepVerifier cells) stepDraw (stepAccepts cells) fun _ => .nil cells

/-- The lens answers the inner inputs with the outer ones, keeps the outer inputs as the outputs,
and pairs the outer statement with the inner output statement. -/
def keepLens : OracleStatementLens innerStep.chain.protocol ℕ ℕ
    (fun path => ℕ × innerStep.chain.Out path) innerStep.chain.Out cells cells (fun _ => cells)
    innerStep.chain.outputs :=
  OracleStatementLens.virtual id fun _ => OracleMap.id cells

/-- The lifted step, then a lookup into the kept oracle. -/
def lifted : StageChain.Composed coin ℕ cells :=
  innerStep.lift keepLens fun path =>
    .cons lookupProtocol (lookupVerifier (ℕ × innerStep.chain.Out path)) lookupDraw
      (lookupAccepts _) fun _ => .nil cells

-- From 10 with challenge 3, the lifted step accepts the message 13, and the lookup at index 4
-- accepts.
example : ((simulateQ zeroCoin (lifted.verifier.decideOn 10 (fun _ n => n + 100)
    ⟨(3 : ℕ), (13 : ℕ), (4 : ℕ), ⟨⟩⟩)).isSome) = true := by decide

-- The message 14 is wrong, so the lifted step rejects and the composite rejects.
example : (!(simulateQ zeroCoin (lifted.verifier.decideOn 10 (fun _ n => n + 100)
    ⟨(3 : ℕ), (14 : ℕ), (4 : ℕ), ⟨⟩⟩)).isSome) = true := by decide

/-! ## Completeness at symbolic length -/

/-- The empty protocol. -/
abbrev zero : OracleProtocol := .pure ⟨⟩

/-- The empty protocol has no challenges. -/
def zeroDraw : (c : ChallengeNode oracleRoles zero) →
    OracleComp coin (challengeSpec oracleRoles zero c) :=
  fun c => c.val.elim

/-- Accept an even statement `n` with the output `n + 2`, and forward the inputs. -/
def evenVerifier : OracleVerifier coin zero ℕ (fun _ => ℕ) noOracles (fun _ => noOracles) where
  decide stmt _ _ := OptionT.mk (pure (if stmt % 2 = 0 then some (stmt + 2) else none))
  outputMap _ _ _ := OracleMap.fst _ _

/-- The even decision accepts only the statement plus 2. -/
def evenAccepts : OracleVerifier.Accepts evenVerifier where
  out stmt _ _ _ := stmt + 2
  outQ stmt _ _ := pure (stmt + 2)
  simulateQ_outQ _ _ _ _ := rfl
  accepted stmt path v data t h := by
    simp only [OracleVerifier.decideWith, evenVerifier, OptionT.run_mk, simulateQ_pure] at h
    split at h
    · exact Option.some.inj (eq_of_mem_support_pure _ h)
    · exact absurd (eq_of_mem_support_pure _ h) (by simp)

/-- The even stage at every boundary. -/
def even {n : ℕ} (i : Fin n) : StageChain.UniformStage coin (fun _ => ℕ) (fun _ => noOracles) i :=
  ⟨zero, evenVerifier, zeroDraw, evenAccepts⟩

/-- `n` even stages. -/
def evens (n : ℕ) : StageChain.Composed coin ℕ noOracles :=
  StageChain.Composed.ofFinThen n (StmtIn := fun _ => ℕ) (B := fun _ => noOracles) even
    (.nil noOracles)

/-- The relation at every boundary: the statement is even. The witness carries nothing. -/
def isEven (x : ℕ × noOracles.Data) (_ : Unit) : Prop := x.1 % 2 = 0

/-- The honest even prover hands over the statement plus 2 and the input data. -/
def evenProver (stmt : ℕ) (data : noOracles.Data) (_ : Unit) :
    OracleProver (unifSpec + coin) zero fun tr =>
      (_ : OracleVerifier.Output (fun _ => ℕ) (fun _ => noOracles) tr.path) × Unit :=
  show OracleComp (unifSpec + coin) _ from pure ⟨(stmt + 2, data), ()⟩

/-- On an even statement, the even stage runs to one accepted outcome. -/
theorem even_runOutcome (stmt : ℕ) (data : noOracles.Data) (h : stmt % 2 = 0) :
    (StageChain.Provers.stage evenVerifier evenProver).runOutcome stmt data () =
      pure ⟨⟨⟩, ⟨(stmt + 2, data), ()⟩, some (stmt + 2, data)⟩ := by
  rw [OracleReduction.runOutcome, OracleVerifier.runWithCoins_eq_decideOn]
  simp only [TwoParty.Lens.run, Prover.simulate]
  erw [Interaction.TwoParty.Lens.runWith_pure
    (m := OracleComp (unifSpec + (coin + challengeSpec oracleRoles zero)))]
  simp only [OracleVerifier.decideOn, OracleVerifier.decideWith, evenVerifier, h, ↓reduceIte,
    OptionT.run_mk, simulateQ_pure]
  rfl

/-- The even stage is complete with error `0` from `isEven` to `isEven`. -/
theorem even_completeness (oracle : StatefulOracle unifSpec (coin + challengeSpec oracleRoles
    zero)) :
    (StageChain.Provers.stage evenVerifier evenProver).completeness oracle
      (PromiseRelation.ofRel isEven) (fun _ => PromiseRelation.ofRel isEven) (fun _ o => some o.1)
      (fun obs _ _ => some obs.2.1.2) (fun _ w => w) 0 := by
  let : MeasurableSpace (Outcome oracleRoles zero
    (fun tr => (_ : OracleVerifier.Output (fun _ => ℕ) (fun _ => noOracles) tr.path) × Unit)
    (OracleVerifier.Output (fun _ => ℕ) (fun _ => noOracles))) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun stmt w (h : stmt.1 % 2 = 0) => ?_⟩
  change 1 - 0 ≤ 𝒟[oracle.experiment
    ((StageChain.Provers.stage evenVerifier evenProver).runOutcome stmt.1 stmt.2 w)] _
  rw [even_runOutcome stmt.1 stmt.2 h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨(stmt.1 + 2, stmt.2), rfl, rfl, (), rfl, show (stmt.1 + 2) % 2 = 0 by omega⟩

/-- Provers for `evens n`: the honest even prover at every stage, with `isEven` at every
boundary. -/
def evensProvers (n : ℕ) : StageChain.Provers (evens n).chain Unit Unit :=
  StageChain.Provers.iterate n (S := fun _ => ℕ) (B := fun _ => noOracles) (W := fun _ => Unit)
    (fun i => (even i).seg) (fun _ _ Pt => .cons isEven evenProver 0 fun _ => Pt)
    (.nil noOracles) (.nil isEven)

/-- The provers of `evens n` are complete, start from `isEven` and have error `0`, at symbolic
`n`. -/
theorem evensProvers_spec {σ : Type} (impl : QueryImpl coin (StateT σ ProbComp)) (n : ℕ) :
    (evensProvers n).Complete impl ∧ (evensProvers n).relIn = isEven ∧
      (evensProvers n).error = 0 :=
  StageChain.Provers.iterate_induction n (S := fun _ => ℕ) (B := fun _ => noOracles)
    (W := fun _ => Unit) (fun i => (even i).seg)
    (fun _ _ Pt => .cons isEven evenProver 0 fun _ => Pt)
    (fun _ _ Pt => Pt.Complete impl ∧ Pt.relIn = isEven ∧ Pt.error = 0)
    (fun _ _ Pt ⟨hc, hrel, herr⟩ => by
      refine ⟨StageChain.Provers.complete_cons impl _ _ _ _ (fun init challenges => ?_)
        fun _ => hc, rfl, ?_⟩
      · simp only [StageChain.Provers.input]
        rw [hrel]
        exact even_completeness _
      · refine (StageChain.Provers.error_cons _ _ _ _).trans ?_
        simp [herr])
    (.nil noOracles) (.nil isEven) ⟨trivial, rfl, rfl⟩

/-- Perfect completeness of `n` even stages, at symbolic `n`, for a stateless ambient
implementation and every challenge sampler. -/
example (n : ℕ) {σ : Type} (init : ProbComp σ) (g : QueryImpl coin ProbComp)
    (challenges : QueryImpl (challengeSpec oracleRoles (evens n).chain.protocol) ProbComp) :
    ((evensProvers n).reduction (evens n).compatibility).completeness
      ((StatefulOracle.mk _ init (g.liftTarget (StateT σ ProbComp))).prod (.ofStateless challenges))
      (PromiseRelation.ofRel isEven)
      (evensProvers n).output (evensProvers n).readStatement (evensProvers n).readWitness
      (fun _ w => w) 0 := by
  obtain ⟨hc, hrel, herr⟩ := evensProvers_spec (g.liftTarget (StateT σ ProbComp)) n
  have h := StageChain.Provers.completeness_of_stateless g (evensProvers n)
    (evens n).compatibility hc init challenges
  simp only [StageChain.Provers.input] at h
  rw [herr, hrel] at h
  exact h

end Interactive.ComposedChainTests
