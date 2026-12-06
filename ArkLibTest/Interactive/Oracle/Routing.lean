/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Routing
import ArkLibTest.Interactive.Oracle.DependentRouting

/-! The prefix exports `input false + sent.1` and hides input slot `true`. The suffix samples a
challenge, sends one oracle, and sees only the export and its own message. The composed run keeps
the prover's private memory and ambient order, and its output data is the export of the same run.
A prefix-slot query routed by `prefixRoute` is answered from the prefix oracle message. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interactive.Oracle Interaction.TwoParty.Lens
  OracleComp

namespace Interactive.RoutingTests

/-- Ambient queries carry tags; the trace handler records each tag and answers with it. -/
abbrev ambient : OracleSpec Nat := Nat →ₒ Nat

/-- Two scalar input slots; slot `true` is never exported. -/
@[instance_reducible] def inputs : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Bool => Nat) fun _ => OracleInterface.instDefault

/-- Input data: slot `false` holds 3, slot `true` holds the hidden value. -/
def inputData (hidden : Nat) : ∀ _ : Bool, Nat
  | false => 3
  | true => hidden

/-- Only the first coordinate of a sent pair is observable. -/
@[reducible] def firstInterface : OracleInterface (Nat × Nat) where
  Query := Unit
  spec := fun _ => Nat
  answer m _ := m.1

/-- The prefix sends one pair oracle. -/
@[instance_reducible] def firstProtocol : OracleProtocol :=
  .liftBind (.oracle (Nat × Nat) firstInterface) (fun _ => .pure ⟨⟩)

/-- The suffix samples a challenge, then sends one scalar oracle. -/
@[instance_reducible] def secondProtocol : OracleProtocol :=
  .liftBind (.challenge Nat) (fun _ =>
    .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ => .pure ⟨⟩))

/-- The prefix oracle send followed by the challenged suffix. -/
abbrev combined : OracleProtocol := firstProtocol.append (fun _ => secondProtocol)

/-- One exported scalar oracle. -/
@[instance_reducible] def exported : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : PUnit => Nat) fun _ => OracleInterface.instDefault

/-- The prefix bundle on its only path. -/
abbrev prefixBundle := pathBundle inputs firstProtocol ⟨⟨⟩, ⟨⟩⟩

/-- Export input slot `false` plus the observable coordinate of the prefix message. -/
def exportMap : OracleMap prefixBundle exported where
  f x _ := (show Nat from x.1 false) + (show Nat × Nat from x.2.1).1
  impl.toFun _ := do
    let a : Nat ←
      (OracleMap.fst inputs (oracleMessageBundle firstProtocol ⟨⟨⟩, ⟨⟩⟩)).impl ⟨false, ()⟩
    let b : Nat ←
      (OracleMap.snd inputs (oracleMessageBundle firstProtocol ⟨⟨⟩, ⟨⟩⟩)).impl (.inl ())
    pure (a + b)
  law x q := by
    rfl

/-- Interpret the raw bundle signature, recording visible input, hidden input and sent-slot
requests distinctly. The hidden slot is present and would be recorded if it were queried. -/
def exportTraceHandler (old hidden visible secret : Nat) :
    QueryImpl prefixBundle.spec (StateM (List Nat)) where
  toFun q := do
    let label := match q with
      | .inl ⟨false, _⟩ => 0
      | .inl ⟨true, _⟩ => 1
      | .inr _ => 2
    modify (· ++ [label])
    pure (prefixBundle.answer
      ((fun b => if b then hidden else old),
        oracleMessages firstProtocol ⟨(visible, secret), ⟨⟩⟩) q)

/-- Every exported request reads the visible input followed by the sent oracle, exactly once.
The complete trace omits label 1, so the hidden input is never queried, even and in particular
when its value equals a visible answer. -/
theorem exportMap_raw_trace (old hidden visible secret : Nat) :
    (simulateQ (exportTraceHandler old hidden visible secret) (exportMap.impl ⟨⟨⟩, ()⟩)).run [] =
      (old + visible, [0, 2]) := rfl

/-- The hidden request is absent from the actual raw trace for every realization. -/
theorem exportMap_hidden_not_queried (old hidden visible secret : Nat) :
    1 ∉ ((simulateQ (exportTraceHandler old hidden visible secret)
      (exportMap.impl ⟨⟨⟩, ()⟩)).run []).2 := by
  rw [exportMap_raw_trace]
  change 1 ∉ ([0, 2] : List Nat)
  decide

/-- The prefix decision records 10 and returns the observable coordinate of its message. -/
def prefixVerifier :
    OracleVerifier ambient firstProtocol Unit (fun _ => Nat) inputs (fun _ => exported) where
  decide _ path' _ := by
    rcases path' with ⟨⟨⟩, ⟨⟩⟩
    exact do
      let _ ← liftM ((ambient + prefixBundle.spec).query (.inl 10))
      let n : Nat ← pathLift ambient inputs (protocol := firstProtocol) ⟨⟨⟩, ⟨⟩⟩ (.inl ())
      pure n
  outputMap _ path' _ := by
    rcases path' with ⟨⟨⟩, ⟨⟩⟩
    exact exportMap

/-- The suffix bundle on its only shape path. -/
abbrev suffixBundle := pathBundle exported secondProtocol ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

/-- The suffix records 30, reads the export and its own message, records 40 and 60, and accepts
when the export and the message agree. On acceptance it claims the prefix's returned value
together with its own message. -/
def suffixVerifier : OracleVerifier ambient secondProtocol Nat (fun _ => Nat × Nat) exported
    (fun _ => exported) where
  decide stmt path _ := by
    rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
    exact OptionT.mk do
      let _ ← liftM ((ambient + suffixBundle.spec).query (.inl 30))
      let e : Nat ← liftM ((ambient + suffixBundle.spec).query (.inr (.inl ⟨⟨⟩, ()⟩)))
      let m : Nat ← pathLift ambient exported (protocol := secondProtocol) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ())
      let _ ← liftM ((ambient + suffixBundle.spec).query (.inl 40))
      let _ ← liftM ((ambient + suffixBundle.spec).query (.inl 60))
      pure (if e = m then some (stmt, m) else none)
  outputMap _ path _ := OracleMap.fst _ _

/-- The composite output map is the suffix output map after `suffixRoute`. -/
def compatible : OracleVerifier.OutputCompatibility prefixVerifier (fun _ => suffixVerifier) where
  outputMap stmt path v :=
    (suffixVerifier.outputMap 0 (Path.split firstProtocol (fun _ => secondProtocol) path).2
      (View.split firstProtocol (fun _ => secondProtocol) path v).2).comp
      (OracleVerifier.suffixRoute prefixVerifier stmt path v)
  agrees _ _ _ _ _ _ := rfl

/-- Compose the prefix and suffix verifiers with the routed output map. -/
def composed := prefixVerifier.append (fun _ => suffixVerifier) compatible

/-- The prefix prover records 1, sends `(20, secret)`, and keeps `secret` as private memory. -/
def prefixProver (secret : Nat) :
    Generic.Prover oracleRoles ambient firstProtocol (fun _ => Nat) := do
  let _ ← liftM (ambient.query 1)
  pure ⟨(20, secret), pure secret⟩

/-- The suffix prover records 20 at the seam. After the challenge it queries 50, echoes the
challenge, and keeps `memory + challenge + answer` as private output. -/
def suffixProver (memory : Nat) :
    OracleComp ambient (Generic.Prover oracleRoles ambient secondProtocol (fun _ => Nat)) := do
  let _ ← liftM (ambient.query 20)
  pure (pure fun c => do
    let answer : Nat ← liftM (ambient.query 50)
    pure ⟨c, pure (memory + (show Nat from c) + answer)⟩)

/-- The whole prover, built by `Generic.Prover.append`. -/
def prover (secret : Nat) : Generic.Prover oracleRoles ambient combined (fun _ => Nat) :=
  Generic.Prover.append (prefixProver secret) (fun _ memory => suffixProver memory)

/-- Record ambient tags and answer each with its tag; answer the suffix challenge with 23. -/
def traceHandler : QueryImpl (ambient + challengeSpec oracleRoles combined) (StateM
    (List Nat)) where
  toFun
  | .inl n => do modify (· ++ [n]); pure n
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, _⟩ => pure (23 : Nat)
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- Run the composed verifier and retain the ambient query history. -/
def observed (hidden secret : Nat) :=
  (simulateQ traceHandler (composed.run () (inputData hidden) (prover secret))).run []

/-- The private output, the claim with its output data, and the ambient history of one run. -/
def resultSummary (hidden secret : Nat) : Nat × Option ((Nat × Nat) × Nat) × List Nat :=
  let result := observed hidden secret
  (result.1.2.1, result.1.2.2.map (fun z => (z.1, z.2 ⟨⟩)), result.2)

/-! Additional passive composition coverage. Both verifier decisions follow the whole
interaction. The challenge is sampled independently of the bundles. The port table records
explicitly the export-derived message that P1 excludes, together with its former schedule. It
does not identify this example with that contract, or with a proof that an oracle was sent at a
produced transcript prefix. -/
example (hidden secret : Nat) : resultSummary hidden secret =
    (secret + 23 + 50, some ((20, 23), 23), [1, 20, 50, 10, 30, 40, 60]) := by
  unfold resultSummary observed composed
  rw [OracleVerifier.run_append]
  rfl

/-- A fresh pair is sent before the suffix's public-coin challenge. -/
@[instance_reducible] def closingSuffix : OracleProtocol :=
  .liftBind (.oracle (Nat × Nat) firstInterface) (fun _ =>
    .liftBind (.challenge Nat) (fun _ => .pure ⟨⟩))

/-- The prefix send followed by the fresh send and challenge, in that order. -/
abbrev closingProtocol := firstProtocol.append (fun _ => closingSuffix)

/-- OracleBundle after the fresh pair and challenge. -/
abbrev closingBundle := pathBundle exported closingSuffix ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

/-- The final export adds the prefix export to the fresh observable coordinate. -/
def closingMap : OracleMap closingBundle exported where
  f x _ := x.1 ⟨⟩ + (show Nat × Nat from x.2.1).1
  impl.toFun _ := do
    let old : Nat ← (OracleMap.fst exported
      (oracleMessageBundle closingSuffix ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩)).impl ⟨⟨⟩, ()⟩
    let fresh : Nat ← (OracleMap.snd exported
      (oracleMessageBundle closingSuffix ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩)).impl (.inl ())
    pure (old + fresh)
  law _ _ := by
    rfl

/-- The suffix decides from its export and its fresh pair after the whole interaction. -/
def closingVerifier : OracleVerifier ambient closingSuffix Nat (fun _ => Nat) exported
    (fun _ => exported) where
  decide _ path _ := by
    rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
    exact do
      let _ ← liftM ((ambient + closingBundle.spec).query (.inl 30))
      let old : Nat ← liftM ((ambient + closingBundle.spec).query (.inr (.inl ⟨⟨⟩, ()⟩)))
      let fresh : Nat ← pathLift ambient exported (protocol := closingSuffix)
        ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ())
      let _ ← liftM ((ambient + closingBundle.spec).query (.inl 40))
      let _ ← liftM ((ambient + closingBundle.spec).query (.inl 60))
      pure (old + fresh)
  outputMap _ path _ := by
    rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
    exact closingMap

/-- The composite export is computed from the same prefix and suffix bundles. -/
def closingCompatible :
    OracleVerifier.OutputCompatibility prefixVerifier (fun _ => closingVerifier) where
  outputMap stmt path view :=
    (closingVerifier.outputMap 0 (Path.split firstProtocol (fun _ => closingSuffix) path).2
      (View.split firstProtocol (fun _ => closingSuffix) path view).2).comp
        (OracleVerifier.suffixRoute prefixVerifier stmt path view)
  agrees _ _ _ _ _ _ := rfl

/-- Both concrete pairs are sent before the challenge is received; private memory survives. -/
def closingProver (secret : Nat) : Generic.Prover oracleRoles ambient closingProtocol (fun _ => Nat)
    :=
  Generic.Prover.append (s₂ := fun _ => closingSuffix)
    (do
      let _ ← liftM (ambient.query 1)
      pure ⟨(11, secret), pure secret⟩)
    (fun _ memory => do
      let _ ← liftM (ambient.query 20)
      pure (pure ⟨(5, secret), pure fun challenge => do
        let answer : Nat ← liftM (ambient.query 50)
        pure (memory + (show Nat from challenge) + answer)⟩))

/-- The challenge service answers 23 without querying the input or either sent pair. -/
def closingHandler : QueryImpl (ambient + challengeSpec oracleRoles closingProtocol)
    (StateM (List Nat)) where
  toFun
  | .inl tag => do modify (· ++ [tag]); pure tag
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => pure (23 : Nat)
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- The final claim and export both use input 7, prefix message 11 and fresh message 5.
The hidden input and both private coordinates remain arbitrary; no bundle query selects a draw. -/
theorem closing_source_contract (hidden secret : Nat) :
    (fun z => (z.1.2.1, z.1.2.2.map (fun c => (c.1, c.2 ⟨⟩)), z.2))
      ((simulateQ closingHandler
        ((prefixVerifier.append (fun _ => closingVerifier) closingCompatible).run ()
          (fun b => if b then hidden else 7) (closingProver secret))).run []) =
      (secret + 23 + 50, some (23, 23), [1, 20, 50, 10, 30, 40, 60]) := by
  rw [OracleVerifier.run_append]
  rfl

-- Executable samples of the same summary.
run_cmd do
  for hidden in [0, 1000] do
    for secret in [0, 7] do
      unless resultSummary hidden secret ==
          (secret + 23 + 50, some ((20, 23), 23), [1, 20, 50, 10, 30, 40, 60]) do
        throwError "the composed run summary is wrong: {resultSummary hidden secret}"

-- SourceRoutingExample SR3: the routing theorem instantiated at the ordinary whole prover.
/-- The routing theorem accepts the ordinary whole prover, built by `Generic.Prover.append`, and the
actual input data. -/
example (hidden secret : Nat) :=
  OracleVerifier.run_append prefixVerifier (fun _ => suffixVerifier) compatible ()
    (inputData hidden) (prover secret)

/-! Additional prefix-routing coverage: on an appended transcript built from separate
prefix and suffix transcripts, the routed prefix data is the prefix transcript's own oracle
message. -/

/-- The prefix transcript with observable value 20 and a private second coordinate. -/
def prefixTranscript (secret : Nat) : Generic.Transcript oracleRoles firstProtocol := ⟨(20, secret),
    ⟨⟩⟩

/-- The suffix transcript with challenge 23 and scalar message 23. -/
def suffixTranscript : Generic.Transcript oracleRoles secondProtocol :=
  ⟨(23 : Nat), ⟨(23 : Nat), ⟨⟩⟩⟩

example (hidden secret : Nat) :
    (⟨(Path.split firstProtocol (fun _ => secondProtocol)
        (Generic.Transcript.path (Generic.Transcript.append firstProtocol (fun _ => secondProtocol)
            (prefixTranscript secret) suffixTranscript))).1,
      (OracleVerifier.prefixRoute (inputOracles := inputs)
        (Generic.Transcript.path (Generic.Transcript.append firstProtocol (fun _ => secondProtocol)
            (prefixTranscript secret) suffixTranscript))).f
        (inputData hidden, oracleMessages combined
          (Generic.Transcript.append firstProtocol (fun _ => secondProtocol)
            (prefixTranscript secret) suffixTranscript))⟩ :
      (path : FreeM.Path firstProtocol) ×
        (pathBundle inputs firstProtocol path).Data) =
      ⟨Generic.Transcript.path (prefixTranscript secret),
        (inputData hidden, oracleMessages firstProtocol (prefixTranscript secret))⟩ :=
  OracleVerifier.prefixRoute_oracleMessages (inputOracles := inputs) (protocol₂ := fun _ =>
    secondProtocol)
    (inputData hidden)
    (prefixTranscript secret) suffixTranscript

end Interactive.RoutingTests

/-! SourceRoutingExample SR4: the routing declarations stay axiom-clean. -/
run_cmd do
  for decl in [``Interactive.OracleVerifier.run_append,
      ``Interactive.OracleVerifier.prefixRoute_oracleMessages,
      ``Interactive.splitOracleMessages_oracleMessages, ``Interactive.sampler_append_eq,
      ``Interactive.OracleMap.simulate_withAmbient_addLift] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

namespace Interactive.DependentRoutingTests

/-- The zero branch of the split-run lemma retains the unit statement and scalar oracle. -/
example : observed 0 = (true, 13, some (0, 0)) := by
  unfold observed composite
  rw [OracleVerifier.run_append]
  rfl

/-- The nonzero branch of the split-run lemma retains the natural statement and pair oracle. -/
example : observed 7 = (false, 29, some (7, 7)) := by
  unfold observed composite
  rw [OracleVerifier.run_append]
  rfl

end Interactive.DependentRoutingTests

universe v

/-- Ambient routing permits distinct input and output bundles and a larger lawful target
monad. -/
example {ι : Type}
    {ambient : OracleSpec ι} {m : Type → Type v} [Monad m] [LawfulMonad m]
    {inputOracles outputOracles : OracleBundle}
    (handler : QueryImpl ambient m) (route : OracleMap inputOracles outputOracles)
      (data : inputOracles.Data)
    {α : Type} (program : OracleComp (ambient + outputOracles.spec) α) :
    simulateQ (QueryImpl.addLift handler (inputOracles.answer data) :
        QueryImpl (ambient + inputOracles.spec) m)
        (simulateQ (route.withAmbient ambient) program) =
      simulateQ (QueryImpl.addLift handler (outputOracles.answer (route.f data)) :
        QueryImpl (ambient + outputOracles.spec) m) program :=
  OracleMap.simulate_withAmbient_addLift handler route data program

/-- Split execution uses input bundles, statements and output oracle bundles in `Type`. Both
output bundles may depend on their paths. -/
example {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol}
    {inputOracles : OracleBundle} {StmtIn : Type}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    {middle : Path protocol₁ → OracleBundle}
    {outputOracles : (path : Path protocol₁) → Path (protocol₂ path) → OracleBundle}
    {ambient : OracleSpec Nat}
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OracleVerifier.OutputCompatibility V₁ V₂) (stmt : StmtIn)
      (data : inputOracles.Data)
    {ProverOut : Generic.Transcript oracleRoles (protocol₁.append protocol₂) → Type}
    (prover : Generic.Prover oracleRoles ambient (protocol₁.append protocol₂) ProverOut) :=
  OracleVerifier.run_append V₁ V₂ compatible stmt data prover



/-- Ambient routing preserves distinct bundle indices and data. -/
example {ι : Type} {ambient : OracleSpec ι}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    (handler : QueryImpl ambient m) (route : OracleMap inputOracles outputOracles)
      (data : inputOracles.Data)
    {α : Type} (program : OracleComp (ambient + outputOracles.spec) α) :
    simulateQ (QueryImpl.addLift handler (inputOracles.answer data) :
        QueryImpl (ambient + inputOracles.spec) m)
        (simulateQ (route.withAmbient ambient) program) =
      simulateQ (QueryImpl.addLift handler (outputOracles.answer (route.f data)) :
        QueryImpl (ambient + outputOracles.spec) m) program :=
  OracleMap.simulate_withAmbient_addLift handler route data program
