/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interaction.Security.ChainCompleteness

/-!
# Certified stage chains

A step stage draws a challenge `c` from an ambient coin, receives a message `m`, and accepts `m`
when `m` is the statement plus `c`. The tests iterate it with `CertifiedChain.ofFinThen` and with
`CertifiedChain.iterate` over two-stage blocks, run the composed decisions on concrete
transcripts, and prove perfect completeness at symbolic length.
-/

open PFunctor PFunctor.FreeM Interaction Interaction.Oracle Interaction.TwoParty.Lens OracleComp

namespace Interaction.CertifiedChainTests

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
def stepDraw : (c : ChallengeNode oracleSig stepProtocol) →
    OracleComp coin (challengeSpec oracleSig stepProtocol c)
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
def stepMessage {p : Path stepProtocol} (v : View stepProtocol p) : ℕ := v.val.2.1

/-- The step decision accepts only its message. -/
def stepAccepts (B : OracleBundle) : OracleVerifier.Accepts (stepVerifier B) where
  out _ _ v _ := stepMessage v
  outQ _ _ v := pure (stepMessage v)
  law _ _ _ _ := rfl
  accepted stmt p v data t h := by
    simp only [OracleVerifier.decideWith, stepVerifier, OptionT.run_mk, simulateQ_pure] at h
    split at h
    · exact Option.some.inj (eq_of_mem_support_pure _ h)
    · exact absurd (eq_of_mem_support_pure _ h) (by simp)


/-! ## Iteration -/

/-- The step stage at every boundary of a chain with natural-number statements and no oracles. -/
def step {n : ℕ} (i : Fin n) : UniformStage coin (fun _ => ℕ) (fun _ => noOracles) i :=
  ⟨stepProtocol, stepVerifier noOracles, stepDraw, stepAccepts noOracles⟩

/-- `n` step stages. -/
def steps (n : ℕ) : CertifiedChain coin ℕ noOracles :=
  CertifiedChain.ofFinThen n (S := fun _ => ℕ) (B := fun _ => noOracles) step (.nil noOracles)

/-- Two step stages, then `t`. -/
def block (t : CertifiedChain coin ℕ noOracles) : CertifiedChain coin ℕ noOracles :=
  .cons stepProtocol (stepVerifier noOracles) stepDraw (stepAccepts noOracles) fun _ =>
    .cons stepProtocol (stepVerifier noOracles) stepDraw (stepAccepts noOracles) fun _ => t

/-- `n` blocks of two step stages. -/
def blocks (n : ℕ) : CertifiedChain coin ℕ noOracles :=
  CertifiedChain.iterate n (S := fun _ => ℕ) (B := fun _ => noOracles) (fun _ => block)
    (.nil noOracles)

/-- Two step stages are two blocks of one stage each. -/
example : (steps 2).chain.protocol =
    stepProtocol.append fun _ => stepProtocol.append fun _ => (.pure ⟨⟩ : OracleProtocol) := rfl

/-- One block is two step stages. -/
example : (blocks 1).chain.protocol = (steps 2).chain.protocol := rfl

/-- Every coin answers zero. The step decisions make no coin queries. -/
def zeroCoin : QueryImpl coin Id := fun _ => (0 : ℕ)

/-- The accepted statement of `steps n` has type `ℕ` at every path. -/
theorem steps_Out (n : ℕ) (p : Path (steps n).chain.protocol) : (steps n).chain.Out p = ℕ :=
  CertifiedChain.ofFinThen_Out n (S := fun _ => ℕ) (B := fun _ => noOracles) step _
    (fun _ => rfl) p

/-- The composed decision of `steps n` on a transcript, from the statement `stmt`. -/
def runSteps (n : ℕ) (stmt : ℕ) (tr : Transcript oracleSig (steps n).chain.protocol) :
    Option ℕ :=
  (simulateQ zeroCoin ((steps n).verifier.decideOn stmt (fun i => i.elim) tr)).map
    (cast (steps_Out n tr.path))

/-- The composed decision of `blocks n` on a transcript. -/
def runBlocks (n : ℕ) (stmt : ℕ) (tr : Transcript oracleSig (blocks n).chain.protocol) : Bool :=
  (simulateQ zeroCoin ((blocks n).verifier.decideOn stmt (fun i => i.elim) tr)).isSome

-- From 10, challenges 3 and 4 and messages 13 and 17: both checks pass.
/-- info: true -/
#guard_msgs in
#eval runSteps 2 10 ⟨(3 : ℕ), (13 : ℕ), (4 : ℕ), (17 : ℕ), ⟨⟩⟩ == some 17

-- The second message is wrong, so the composite rejects.
/-- info: true -/
#guard_msgs in
#eval runSteps 2 10 ⟨(3 : ℕ), (13 : ℕ), (4 : ℕ), (18 : ℕ), ⟨⟩⟩ == none

-- The first message is wrong. The second check passes from the wrong message, but the composite
-- still rejects.
/-- info: true -/
#guard_msgs in
#eval runSteps 2 10 ⟨(3 : ℕ), (14 : ℕ), (4 : ℕ), (18 : ℕ), ⟨⟩⟩ == none

-- No stages: the chain accepts its input statement.
/-- info: true -/
#guard_msgs in
#eval runSteps 0 10 ⟨⟩ == some 10

-- Two blocks, four checks that pass.
/-- info: true -/
#guard_msgs in
#eval runBlocks 2 1 ⟨(1 : ℕ), (2 : ℕ), (1 : ℕ), (3 : ℕ), (2 : ℕ), (5 : ℕ), (0 : ℕ), (5 : ℕ), ⟨⟩⟩

-- Two blocks, with the last check failing.
/-- info: true -/
#guard_msgs in
#eval !runBlocks 2 1
  ⟨(1 : ℕ), (2 : ℕ), (1 : ℕ), (3 : ℕ), (2 : ℕ), (5 : ℕ), (0 : ℕ), (6 : ℕ), ⟨⟩⟩

/-! ## Statement-free boundaries -/

/-- One function oracle `ℕ → ℕ`. -/
abbrev cellSlot (_ : PUnit) : OracleBundle :=
  OracleBundle.of (ℕ → ℕ) OracleInterface.instFunction

/-- The input bundle: one function oracle. -/
@[instance_reducible] def cells : OracleBundle := OracleBundle.indexed cellSlot

/-- The prover sends an index. -/
def lookupProtocol : OracleProtocol := .liftBind (.message ℕ) fun _ => .pure ⟨⟩

/-- The index of a lookup view. -/
def lookupIndex {p : Path lookupProtocol} (v : View lookupProtocol p) : ℕ := v.val.1

/-- Read the input oracle at the index the prover sent, accept the answer, and forward the
inputs. -/
def lookupVerifier (S : Type) :
    OracleVerifier coin lookupProtocol S (fun _ => ℕ) cells (fun _ => cells) where
  decide _ p v := OptionT.mk do
    let y : ℕ ← liftM ((coin + (pathBundle cells lookupProtocol p).spec).query
      (.inr (.inl ⟨⟨⟩, lookupIndex v⟩)))
    pure (some y)
  outputMap _ _ _ := OracleMap.fst _ _

/-- The lookup protocol has no challenges. -/
def lookupDraw : (c : ChallengeNode oracleSig lookupProtocol) →
    OracleComp coin (challengeSpec oracleSig lookupProtocol c)
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The lookup decision accepts the oracle's answer at the index, which takes one query to
compute. -/
def lookupAccepts (S : Type) : OracleVerifier.Accepts (lookupVerifier S) where
  out _ _ v data := data.1 ⟨⟩ (lookupIndex v)
  outQ _ p v := liftM ((pathBundle cells lookupProtocol p).spec.query (.inl ⟨⟨⟩, lookupIndex v⟩))
  law _ _ _ _ := rfl
  accepted _ _ _ _ t h := by
    simp only [OracleVerifier.decideWith, lookupVerifier, OptionT.run_mk] at h
    exact Option.some.inj (eq_of_mem_support_pure _ h)

/-- Two lookups composed with `CertifiedChain.cons`. -/
def queriedLookups : CertifiedChain coin ℕ cells :=
  .cons lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ) fun _ =>
    .cons lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ) fun _ => .nil cells

/-- The same two lookups composed with `CertifiedChain.consFree`. -/
def freeLookups : CertifiedChain coin ℕ cells :=
  .consFree lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ)
    (fun _ _ => OracleMap.fst _ _) (fun _ => rfl)
    (fun _ => .consFree lookupProtocol (lookupVerifier ℕ) lookupDraw (lookupAccepts ℕ)
      (fun _ _ => OracleMap.fst _ _) (fun _ => rfl) (fun _ => .nil cells)
      fun _ => CertifiedChain.nil_free _)
    fun _ => CertifiedChain.consFree_free _ _ _ _ _ _ _ _

/-- The number of input-oracle queries that the query `q` to the oracle map `m` makes, with the
inputs answered from `data`. -/
def queryCount {B : OracleBundle} (data : B.Data) (m : OracleMap B cells)
    (q : cells.spec.Domain) : ℕ :=
  let count : QueryImpl B.spec (StateM ℕ) := fun q => do
    modify (· + 1)
    pure (B.answer data q)
  ((simulateQ count (m.impl q)).run 0).2

/-- The transcript with indices 2 and 3. -/
def lookupTranscript : Transcript oracleSig queriedLookups.chain.protocol :=
  ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩

/-- The input oracle answers `n + 100`. -/
def lookupData : (pathBundle cells queriedLookups.chain.protocol lookupTranscript.path).Data :=
  (fun _ n => n + 100, oracleMessages _ lookupTranscript)

-- Through `cons`, each boundary first recomputes the earlier stage's accepted statement, so one
-- query to the output oracle makes three input queries.
/-- info: true -/
#guard_msgs in
#eval queryCount lookupData
  (queriedLookups.verifier.outputMap 0 lookupTranscript.path (toView _ lookupTranscript))
  ⟨⟨⟩, (0 : ℕ)⟩ == 3

-- Through `consFree`, it makes one.
/-- info: true -/
#guard_msgs in
#eval queryCount lookupData
  (freeLookups.verifier.outputMap 0 lookupTranscript.path (toView _ lookupTranscript))
  ⟨⟨⟩, (0 : ℕ)⟩ == 1

-- Both chains decide alike: the second lookup accepts the answer at index 3.
/-- info: true -/
#guard_msgs in
#eval (simulateQ zeroCoin (queriedLookups.verifier.decideOn 0 (fun _ n => n + 100)
  ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩)).isSome
/-- info: true -/
#guard_msgs in
#eval (simulateQ zeroCoin (freeLookups.verifier.decideOn 0 (fun _ n => n + 100)
  ⟨(2 : ℕ), (3 : ℕ), ⟨⟩⟩)).isSome

/-! ## Completeness at symbolic length -/

/-- The witness tracks the statement. -/
def tracks {B : OracleBundle} (x : ℕ × B.Data) (w : ℕ) : Prop := x.1 = w

/-- The honest step prover: answer the challenge `c` with the statement plus `c`, and keep that as
the witness. -/
def stepProver {B : OracleBundle} (x : ℕ × B.Data) (_ : ℕ) :
    Prover oracleSig coin stepProtocol (fun _ => ℕ) :=
  pure fun (c : ℕ) => pure ⟨x.1 + c, pure (x.1 + c)⟩

/-- The step stage is complete in the support form for `tracks`. -/
theorem step_reachComplete (B : OracleBundle) :
    OracleVerifier.ReachComplete (stepAccepts B) ⟨tracks, fun _ => tracks⟩ stepProver := by
  rintro x w - r ⟨f, hf, c, r', ⟨v, hv, ⟨⟨⟩, w'⟩, hw', rfl⟩, rfl⟩
  obtain rfl := eq_of_mem_support_pure _ hf
  obtain rfl := eq_of_mem_support_pure _ hv
  obtain rfl := eq_of_mem_support_pure (spec := coin) _ hw'
  refine ⟨fun o ho => ?_, rfl⟩
  simp only [OracleVerifier.decideOn, OracleVerifier.decideWith, stepVerifier, OptionT.run_mk,
    simulateQ_pure] at ho
  rw [eq_of_mem_support_pure _ ho]
  split
  · rfl
  · rename_i h
    exact absurd rfl h

/-- Provers for `steps n`: the honest step prover at every stage, with `tracks` at every
boundary. -/
def stepsProvers (n : ℕ) : StageChain.Provers (steps n).chain ℕ ℕ :=
  StageChain.Provers.ofFinThen n (S := fun _ => ℕ) (B := fun _ => noOracles) (W := fun _ => ℕ)
    step (.nil noOracles) (fun _ => tracks) (fun _ => stepProver) (.nil tracks)

/-- The provers of `steps n` are complete, at symbolic `n`. -/
theorem stepsProvers_complete (n : ℕ) : (stepsProvers n).Complete :=
  (StageChain.Provers.ofFinThen_complete n (S := fun _ => ℕ) (B := fun _ => noOracles)
    (W := fun _ => ℕ) step (.nil noOracles) (fun _ => tracks) (fun _ => stepProver) (.nil tracks)
    (fun _ => step_reachComplete noOracles) (fun _ _ h => h) trivial).1

/-- Perfect completeness of `n` step stages in the classical model, for every challenge
sampler. -/
example (n : ℕ) {σ : Type} (init : ProbComp σ) (impl : QueryImpl coin (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig (steps n).chain.protocol) ProbComp) :=
  StageChain.Provers.perfectCompleteness (steps n) (stepsProvers n) (stepsProvers_complete n)
    init impl challenges

/-- Every run of `n` step stages against the honest provers accepts. -/
example (n : ℕ) (x : ℕ × noOracles.Data) :
    ∀ obs ∈ support (((steps n).verifier).run x.1 x.2 ((stepsProvers n).prover x x.1)),
      obs.2.2.isSome :=
  (stepsProvers n).run_accepts _ (stepsProvers_complete n) x x.1 (by cases n <;> rfl)

/-- Provers for a block: the honest step prover twice, then `pt`. -/
def blockProvers (t : CertifiedChain coin ℕ noOracles) (pt : StageChain.Provers t.chain ℕ ℕ) :
    StageChain.Provers (block t).chain ℕ ℕ :=
  .cons (stepAccepts noOracles) ⟨tracks, fun _ => tracks⟩ stepProver fun _ =>
    .cons (stepAccepts noOracles) ⟨tracks, fun _ => tracks⟩ stepProver fun _ => pt

/-- Provers for `blocks n`. -/
def blocksProvers (n : ℕ) : StageChain.Provers (blocks n).chain ℕ ℕ :=
  StageChain.Provers.iterate n (S := fun _ => ℕ) (B := fun _ => noOracles) (W := fun _ => ℕ)
    (fun _ => block) (fun _ => blockProvers) (.nil noOracles) (.nil tracks)

/-- The provers of `blocks n` are complete, at symbolic `n`. -/
theorem blocksProvers_complete (n : ℕ) : (blocksProvers n).Complete :=
  (StageChain.Provers.iterate_complete n (S := fun _ => ℕ) (B := fun _ => noOracles)
    (W := fun _ => ℕ) (fun _ => block) (fun _ => blockProvers) (fun _ => tracks)
    (fun _ _ _ hc hin => ⟨⟨step_reachComplete _, fun _ =>
      ⟨fun _ _ h => h, step_reachComplete _, fun _ => ⟨hin, hc⟩⟩⟩, fun _ _ h => h⟩)
    (.nil noOracles) (.nil tracks) trivial (fun _ _ h => h)).1

/-- Perfect completeness of `n` blocks in the classical model. -/
example (n : ℕ) {σ : Type} (init : ProbComp σ) (impl : QueryImpl coin (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig (blocks n).chain.protocol) ProbComp) :=
  StageChain.Provers.perfectCompleteness (blocks n) (blocksProvers n) (blocksProvers_complete n)
    init impl challenges

/-! ## A lifted chain that keeps its input oracles -/

/-- One step stage over the function oracle, as a chain. -/
def innerStep : CertifiedChain coin ℕ cells :=
  .cons stepProtocol (stepVerifier cells) stepDraw (stepAccepts cells) fun _ => .nil cells

/-- The lens answers the inner inputs with the outer ones, keeps the outer inputs as the outputs,
and pairs the outer statement with the inner output statement. -/
def keepLens : OracleStatementLens innerStep.chain.protocol ℕ ℕ
    (fun p => ℕ × innerStep.chain.Out p) innerStep.chain.Out cells cells (fun _ => cells)
    innerStep.chain.outputs :=
  OracleStatementLens.virtual id fun _ => OracleMap.id cells

/-- The lifted step, then a lookup into the kept oracle. -/
def lifted : CertifiedChain coin ℕ cells :=
  innerStep.lift keepLens fun p =>
    .cons lookupProtocol (lookupVerifier (ℕ × innerStep.chain.Out p)) lookupDraw
      (lookupAccepts _) fun _ => .nil cells

/-- The honest lookup prover sends index 0 and keeps its witness. -/
def lookupProver {S : Type} (_ : S × cells.Data) (w : ℕ) :
    Prover oracleSig coin lookupProtocol (fun _ => ℕ) :=
  pure ⟨(0 : ℕ), pure w⟩

/-- The lookup stage is complete in the support form for any relations whose output relation
holds everywhere. -/
theorem lookup_reachComplete (S : Type) (relIn : S × cells.Data → ℕ → Prop) :
    OracleVerifier.ReachComplete (lookupAccepts S) ⟨relIn, fun _ _ _ => True⟩ lookupProver := by
  rintro x w - r ⟨v, hv, ⟨⟨⟩, w'⟩, -, rfl⟩
  refine ⟨fun o ho => ?_, trivial⟩
  simp only [OracleVerifier.decideOn, OracleVerifier.decideWith, lookupVerifier,
    OptionT.run_mk] at ho
  rw [eq_of_mem_support_pure _ ho]
  rfl

/-- Provers for `innerStep`. -/
def innerProvers : StageChain.Provers innerStep.chain ℕ ℕ :=
  .cons (stepAccepts cells) ⟨tracks, fun _ => tracks⟩ stepProver fun _ => .nil tracks

/-- The outer claims of the lifted step: the witness tracks the outer statement on input, and the
inner output statement on output. -/
def liftedClaims : OracleVerifier.RelClaims (innerStep.verifier.liftContext keepLens) ℕ ℕ :=
  ⟨tracks, fun _ t w => t.1.2 = w⟩

/-- Provers for `lifted`. -/
def liftedProvers : StageChain.Provers lifted.chain ℕ ℕ :=
  StageChain.Provers.ofLift innerStep keepLens innerProvers liftedClaims fun _ =>
    .cons (lookupAccepts _) ⟨fun _ _ => True, fun _ _ _ => True⟩ lookupProver fun _ =>
      .nil fun _ _ => True

/-- The provers of the lifted chain are complete. -/
theorem liftedProvers_complete : liftedProvers.Complete :=
  ⟨StageChain.Provers.ofLift_reachComplete innerStep keepLens innerProvers
      ⟨step_reachComplete cells, fun _ => ⟨fun _ _ h => h, trivial⟩⟩ liftedClaims
      (fun _ _ h => h) (fun _ _ _ _ _ _ _ h => h),
    fun _ => ⟨fun _ _ _ => trivial, lookup_reachComplete _ _, fun _ => ⟨fun _ _ _ => trivial,
      trivial⟩⟩⟩

/-- Perfect completeness of the lifted chain in the classical model. -/
example {σ : Type} (init : ProbComp σ) (impl : QueryImpl coin (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig lifted.chain.protocol) ProbComp) :=
  StageChain.Provers.perfectCompleteness lifted liftedProvers liftedProvers_complete
    init impl challenges

end Interaction.CertifiedChainTests
