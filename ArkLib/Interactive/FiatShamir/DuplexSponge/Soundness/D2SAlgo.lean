/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TraceTransform
public import VCVio.OracleComp.Constructions.UniformPreimage

/-!
# The concrete duplex-to-standard prover transformation

**[CO25, §5.4, Eq. (19)]** `d2sAlgo` runs an oracle program through `D2SQuery`, then interprets each
recovered verifier-message key by querying the canonical FS oracle and sampling a uniform encoded
preimage. The source word memo retains that preimage on repeated keys. The FS query is still
issued on a memo hit, preserving the query occurrences used by the trace theorem.

The implementation uses VCVio's finite-fiber sampler `UniformPreimage.sampleUniformPreimage`.
That sampler enumerates a finite decoder fiber and samples an index; it is noncomputable in Lean
because `SampleableType.ofFintype` chooses an enumeration. No transcript, extractor or witness is
selected by an unbounded existence test.

## Main definitions

* `codecBridge` implements `ψ⁻¹ ∘ f` on the keys already recovered and parsed by BackTrack.
* `d2sAlgo` composes that bridge with the concrete `D2SQuery.transform`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq (ChallengeNode plainRoles protocol)] [Fintype U]
  [∀ node : ChallengeNode plainRoles protocol,
    DecidableEq (Move plainRoles (node.val.position protocol))]

/-- Query the FS oracle at every occurrence, sampling an encoded preimage only on a memo miss.
The ideal FS oracle must answer repeated keys consistently; the memo never resamples its word. -/
noncomputable def codecBridge (codec : Codec protocol U) :
    QueryImpl (challengeWordSpec StmtIn U δ codec)
      (StateT (TraceTransform.Memo StmtIn U δ codec)
        (OracleComp (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec))) :=
  ⟨fun key => do
    let answer ← StateT.lift
      (query (spec := TraceTransform.targetSpec StmtIn U δ protocol + unifSpec) (.inl key))
    let memo ← get
    match memo.dlookup key with
    | some word => pure (answer, word)
    | none =>
      let word ← StateT.lift <| liftComp
        (UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
          (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)) _
      set (memo ++ [⟨key, word⟩])
      pure (answer, word)⟩

/-- **[CO25, §5.4]** Run an adversarial oracle program through the concrete query wrapper and
memoized codec bridge. The result and ambient queries are preserved; wrapper aborts propagate. -/
noncomputable def d2sAlgo [∀ n, SampleableType (Vector U n)]
    (codec : Codec protocol U) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OptionT (OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)))
      α := do
  let source : QueryImpl (TraceTransform.targetSpec StmtIn U δ protocol + unifSpec)
      (OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol))) :=
    ⟨fun
      | .inl key => query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inr (.inr key))
      | .inr n => query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inl n)⟩
  let handler : QueryImpl (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
      (StateT (TraceTransform.Memo StmtIn U δ codec)
        (OracleComp (unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)))) :=
    ⟨fun
      | .inl n => StateT.lift (query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inl n))
      | .inr (.inl q) => StateT.lift (query (spec := unifSpec +
          (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) (.inr (.inl q)))
      | .inr (.inr key) => StateT.mk fun memo =>
        simulateQ source ((codecBridge codec key).run memo)⟩
  OptionT.mk (Prod.fst <$>
    (simulateQ handler (D2SQuery.transform codec program).run).run [])

end Interactive.DuplexSponge
