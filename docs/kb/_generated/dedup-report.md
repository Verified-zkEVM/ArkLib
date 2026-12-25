# ArkLib dedup-candidate report

Generated from `docs/kb/_generated/declarations.json`. **Eyeball, do not auto-rewrite.** The point is to surface name collisions and doc-string overlap that *might* indicate an opportunity to consolidate.

## Stats

- `ArkLib` — 1660 files, 25016 declarations

## Same short-name across multiple files (705 groups)

Each group lists declarations sharing a short name across ≥2 files. Most are legitimate (overloaded interface, paper-shape vs general form), but the list is the right anchor to look for duplicates.

### `verifier` (26 declarations, 24 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.verifier` [ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean:433](../../../ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean#L433) — The reduction's verifier (Hachi §4.2, Figure 3) is a **pure pass-through**: it re-emits the statemen
- `abbrev Interactive.Choreo.verifier` [ArkLib/Interactive/Choreo/Basic.lean:413](../../../ArkLib/Interactive/Choreo/Basic.lean#L413) — **The verifier of a plain choreography**: the verifier of its public part (`Choreo.Public.verifier`)
- `def Interactive.Choreo.Public.verifier` [ArkLib/Interactive/Choreo/Public.lean:232](../../../ArkLib/Interactive/Choreo/Public.lean#L232) — **The verifier of a plain public script.** On input statement `stmt` and transcript `tr` it evaluate
- `def Interactive.StageChain.verifier` [ArkLib/Interactive/StageChain.lean:299](../../../ArkLib/Interactive/StageChain.lean#L299) — The composed passive oracle verifier of a chain with its compatibility evidence.
- `abbrev Interactive.StageChain.Composed.verifier` [ArkLib/Interactive/StageChain/Composed.lean:122](../../../ArkLib/Interactive/StageChain/Composed.lean#L122) — The composed verifier of a composed chain.
- `def NARGSerialization.verifier` [ArkLib/NonInteractiveArgument/Serialization/Legacy.lean:38](../../../ArkLib/NonInteractiveArgument/Serialization/Legacy.lean#L38) — Parse a whole NARG string, returning the supplied rejecting result on malformed bytes.
- `def CoordinateWise.CommittedScalar.verifier` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:137](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L137) — Pure statement-extending verifier shared by committed scalar phases.
- `def Binius.FRIBinius.RingSwitch.verifier` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:57](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L57) — The frontend verifier is defined through the shared prefix protocol.
- `def CheckClaim.verifier` [ArkLib/ProofSystem/Component/CheckClaim.lean:72](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L72) — The verifier for the `CheckClaim` reduction.
- `def DoNothing.verifier` [ArkLib/ProofSystem/Component/DoNothing.lean:40](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L40) — The verifier for the `DoNothing` reduction.
- `def NoInteraction.verifier` [ArkLib/ProofSystem/Component/NoInteraction.lean:57](../../../ArkLib/ProofSystem/Component/NoInteraction.lean#L57) — The verifier in a no-interaction reduction takes an empty transcript, and hence reduces to a functio
- `def ReduceClaim.verifier` [ArkLib/ProofSystem/Component/ReduceClaim.lean:63](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L63) — The verifier for the `ReduceClaim` reduction.
- `def SendWitness.verifier` [ArkLib/ProofSystem/Component/SendWitness.lean:87](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L87) — (no docstring)
- `def RingSwitching.Lift.verifier` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:142](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L142) — The switch's pure statement-extending verifier, from the committed-scalar shell.
- `def RingSwitching.Packing.Head.verifier` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:171](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L171) — Reject a failed reconstruction and otherwise return the derived batched claim.
- `def RingSwitching.Packing.ProductSumcheck.Round.verifier` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:84](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L84) — A failed Boolean sum check aborts; acceptance extends the original challenge prefix.
- `def RingSwitching.Packing.ProductSumcheck.verifier` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean:88](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean#L88) — The complete-tail verifier ends at the packed evaluation point and value.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.verifier` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:66](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L66) — A failed product check aborts the oracle verifier.
- `def RingSwitching.Packing.RingSwitch.verifier` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:81](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L81) — The oracle verifier preserving the commitment through the final evaluation claim.
- `def RingSwitching.Packing.TensorPrefix.verifier` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:91](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L91) — The verifier is an instance of the shared ring-switching verifier.
- `def Sumcheck.Spec.verifier` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:156](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L156) — The ordinary sum-check verifier materializes its polynomial oracles using mathematical evaluation, w
- `def Sumcheck.Spec.SingleRound.Simple.verifier` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:262](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L262) — The verifier for the simple description of a single round of sum-check
- `def Sumcheck.Spec.SingleRound.verifier` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:873](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L873) — The verifier for the `i`-th round of the sum-check protocol
- `def Sumcheck.Spec.SingleRound.Unfolded.verifier` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1269](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1269) — The (non-oracle) verifier of the sum-check protocol for the `i`-th round, where `i < n + 1`
- `def ToyProblem.Spec.verifier` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:402](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L402) — Honest verifier for the toy protocol. Takes the bundled input `(stmt, oStmt) = ((v, μ₁, μ₂), (f₁, f₂
- `def ToyProblem.SimplifiedIOR.verifier` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:217](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L217) — Honest verifier for the simplified IOR. Reads `γ` from the transcript and produces the new statement

### `reduction` (25 declarations, 24 files)

- `def KZG.AGM.reduction` [ArkLib/Commitments/Functional/KZG/AGM/Reduction.lean:63](../../../ArkLib/Commitments/Functional/KZG/AGM/Reduction.lean#L63) — A plain scalar-output program, suitable for composition with generic-to-algebraic translation.
- `def Interactive.Choreo.reduction` [ArkLib/Interactive/Choreo/Projection.lean:146](../../../ArkLib/Interactive/Choreo/Projection.lean#L146) — The plain reduction of a script family: the honest prover `Choreo.prover s` with the verifier `Chore
- `def Interactive.StageChain.Provers.reduction` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:152](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L152) — The chain as one oracle reduction: the chain prover and the composed verifier.
- `def CoordinateWise.CommittedScalar.reduction` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:312](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L312) — **The committed scalar phase as a protocol object**: the honest prover shell paired with the stateme
- `def Binius.FRIBinius.RingSwitch.reduction` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:61](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L61) — The frontend reduction is defined through the shared prefix protocol.
- `def CheckClaim.reduction` [ArkLib/ProofSystem/Component/CheckClaim.lean:77](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L77) — The reduction for the `CheckClaim` reduction.
- `def DoNothing.reduction` [ArkLib/ProofSystem/Component/DoNothing.lean:49](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L49) — The reduction for the `DoNothing` reduction. - Prover simply returns the statement and witness. - Ve
- `def NoInteraction.reduction` [ArkLib/ProofSystem/Component/NoInteraction.lean:70](../../../ArkLib/ProofSystem/Component/NoInteraction.lean#L70) — The no-interaction reduction can be specified by a tuple of functions: - `mapStmt : StmtIn → StmtOut
- `def ReduceClaim.reduction` [ArkLib/ProofSystem/Component/ReduceClaim.lean:67](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L67) — The reduction for the `ReduceClaim` reduction.
- `def SendWitness.reduction` [ArkLib/ProofSystem/Component/SendWitness.lean:91](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L91) — (no docstring)
- `def Fri.Spec.reduction` [ArkLib/ProofSystem/Fri/Spec/General.lean:104](../../../ArkLib/ProofSystem/Fri/Spec/General.lean#L104) — The complete FRI reduction, including the final query checks.
- `def RingSwitching.Lift.reduction` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:258](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L258) — **The switch as a protocol object**: the honest prover at `honestWitness` paired with the statement-
- `def RingSwitching.Packing.Head.reduction` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:181](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L181) — The reusable scalar-claim reduction, parameterized by both algebras, the message encoding and the ba
- `def RingSwitching.Packing.OpeningAdapter.reduction` [ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean:125](../../../ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean#L125) — A general multilinear opening accepting contextual evaluation inputs.
- `def RingSwitching.Packing.ProductSumcheck.Round.reduction` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:89](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L89) — The scalar-round reduction preserving the commitment oracle.
- `def RingSwitching.Packing.ProductSumcheck.reduction` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean:95](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean#L95) — The product-sumcheck tail preserving the commitment oracle and ending with an opening message.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.reduction` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:71](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L71) — The terminal reduction ends at the original commitment's evaluation relation over C.
- `def RingSwitching.Packing.RingSwitch.reduction` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:87](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L87) — The prover packs the source and preserves the packed polynomial through the tail.
- `def RingSwitching.Packing.TensorPrefix.reduction` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:95](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L95) — The prover and verifier are an instance of the shared reduction.
- `def Sumcheck.Spec.reduction` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:442](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L442) — The sum-check reduction with semantic polynomial projection in its honest prover.
- `def Sumcheck.Spec.SingleRound.Simple.reduction` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:281](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L281) — The reduction for the simple description of a single round of sum-check
- `def Sumcheck.Spec.SingleRound.reduction` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:969](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L969) — The sum-check reduction for the `i`-th round of the sum-check protocol
- `def ToyProblem.Impl.IRS.reduction` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:262](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L262) — The honest toy-problem reduction instantiated with the executable interleaved-RS encoder.
- `def ToyProblem.Spec.reduction` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:416](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L416) — Honest reduction for the toy protocol: the package `{prover, verifier}` over the bundled-input `Redu
- `def ToyProblem.SimplifiedIOR.reduction` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:228](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L228) — Honest reduction for the simplified IOR.

### `pSpec` (24 declarations, 22 files)

- `def CoordinateWise.SingleRound.pSpec` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:57](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L57) — The two-round single-challenge-round protocol (instantiated by Hachi's `QuadEval` reduction): the pr
- `abbrev Binius.FRIBinius.RingSwitch.pSpec` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:85](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L85) — The original carrier wire and product sumcheck followed by the opening wire.
- `abbrev Binius.FRIBinius.Unrolled.pSpec` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean:50](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean#L50) — The batching head followed by the Binary Basefold opening wire.
- `def GeneratorBatch.pSpec` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:33](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L33) — One verifier challenge, with no prover messages.
- `def QuotientZeroTest.pSpec` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:41](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L41) — The quotient is fixed in the first round, before the uniform evaluation challenge.
- `abbrev RandomEvaluation.pSpec` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:51](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L51) — One uniformly sampled point.
- `def RandomQuery.pSpec` [ArkLib/ProofSystem/Component/RandomQuery.lean:68](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L68) — One uniformly sampled query from `Q`.
- `def SendChallenge.pSpec` [ArkLib/ProofSystem/Component/SendChallenge.lean:53](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L53) — One `V_to_P` challenge round carrying the fold challenge vector `c : Fin ℓ → C`.
- `def SendClaim.pSpec` [ArkLib/ProofSystem/Component/SendClaim.lean:62](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L62) — One prover→verifier message carrying the claim of type `Message`.
- `def SendWitness.pSpec` [ArkLib/ProofSystem/Component/SendWitness.lean:64](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L64) — (no docstring)
- `def Fri.Spec.pSpec` [ArkLib/ProofSystem/Fri/Spec/General.lean:61](../../../ArkLib/ProofSystem/Fri/Spec/General.lean#L61) — The complete FRI schedule: folding commitments, final polynomial, and query vector.
- `def Fri.Spec.FoldPhase.pSpec` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:246](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L246) — Each round of the FRI protocol begins with the verifier sending a random field element as the challe
- `def Fri.Spec.FinalFoldPhase.pSpec` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:442](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L442) — One field challenge followed by a polynomial message.
- `def Fri.Spec.QueryRound.pSpec` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:661](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L661) — One verifier challenge containing `l` initial-domain query positions.
- `def RingSwitching.Packing.Head.pSpec` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:66](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L66) — One component-value message followed by one batching challenge.
- `def RingSwitching.Packing.ProductSumcheck.Round.pSpec` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:32](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L32) — One clear degree-two polynomial followed by a scalar challenge over C.
- `def RingSwitching.Packing.ProductSumcheck.pSpec` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean:77](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean#L77) — All scalar challenges followed by the final packed-value message.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.pSpec` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:32](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L32) — The packed C-evaluation is sent as one clear message.
- `def RingSwitching.Packing.RingSwitch.pSpec` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:69](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L69) — The generic head followed by the scalar-round sequence and terminal opening message.
- `abbrev RingSwitching.Packing.TensorPrefix.pSpec` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:87](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L87) — The unchanged carrier/challenge wire followed by the shared scalar rounds.
- `def Sumcheck.Spec.pSpec` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:130](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L130) — The protocol specification for the general sum-check protocol, which is the composition of the singl
- `def Sumcheck.Spec.SingleRound.pSpec` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:168](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L168) — The protocol specification for a single round of sum-check. Has the form `⟨!v[.P_to_V, .V_to_P], !v[
- `def ToyProblem.Spec.pSpec` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:217](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L217) — Protocol specification for the toy protocol: three rounds, in the order V → P  (γ : F)            --
- `def ToyProblem.SimplifiedIOR.pSpec` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:164](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L164) — Protocol specification for the simplified IOR: a single `V → P` round sending the combination random

### `prover` (18 declarations, 17 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.prover` [ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean:459](../../../ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean#L459) — The honest prover (Hachi §4.2, Figure 3; completeness is out of scope for Lemma 8): round 0 sends th
- `def Interactive.Choreo.prover` [ArkLib/Interactive/Choreo/Projection.lean:136](../../../ArkLib/Interactive/Choreo/Projection.lean#L136) — The honest prover of a plain script family, as an `Interactive.Prover` with no shared oracles (the a
- `def Interactive.StageChain.Provers.prover` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:140](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L140) — The chain prover: each stage's prover, then the provers of the rest from the claim and the witness t
- `def NARGSerialization.prover` [ArkLib/NonInteractiveArgument/Serialization/Legacy.lean:56](../../../ArkLib/NonInteractiveArgument/Serialization/Legacy.lean#L56) — Convert a byte-producing adversary into a typed adversary without adding queries.
- `def CoordinateWise.CommittedScalar.prover` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:147](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L147) — Honest prover shell for a committed scalar phase. The commitment is derived from `computeW`; the API
- `def CheckClaim.prover` [ArkLib/ProofSystem/Component/CheckClaim.lean:57](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L57) — The prover for the `CheckClaim` reduction.
- `def DoNothing.prover` [ArkLib/ProofSystem/Component/DoNothing.lean:33](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L33) — The prover for the `DoNothing` reduction.
- `def NoInteraction.prover` [ArkLib/ProofSystem/Component/NoInteraction.lean:46](../../../ArkLib/ProofSystem/Component/NoInteraction.lean#L46) — The prover in a no-interaction reduction can be specified by a tuple of functions: - `mapStmt : Stmt
- `def ReduceClaim.prover` [ArkLib/ProofSystem/Component/ReduceClaim.lean:51](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L51) — The prover for the `ReduceClaim` reduction.
- `def SendWitness.prover` [ArkLib/ProofSystem/Component/SendWitness.lean:73](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L73) — (no docstring)
- `def RingSwitching.Lift.prover` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:148](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L148) — Honest prover shell. Its commitment is definitionally derived from the output opening.
- `def RingSwitching.Packing.Head.prover` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:167](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L167) — Send component values while retaining the same packed polynomial and oracle collection.
- `def RingSwitching.Packing.ProductSumcheck.Round.prover` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:80](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L80) — Send the exact product-sum polynomial while retaining the packed witness and oracles.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.prover` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:62](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L62) — Send the packed evaluation with unchanged oracle values.
- `def Sumcheck.Spec.SingleRound.Simple.prover` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:236](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L236) — The prover in the simple description of a single round of sum-check. Takes in input `target : R` and
- `def Sumcheck.Spec.SingleRound.Unfolded.prover` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1259](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1259) — The overall prover for the `i`-th round of the sum-check protocol, where `i < n`. This is only well-
- `def ToyProblem.Spec.prover` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:358](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L358) — Honest prover for the toy protocol. After receiving the combination randomness `γ`, the prover sends
- `def ToyProblem.SimplifiedIOR.prover` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:186](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L186) — Honest prover for the simplified IOR. After receiving `γ`, sets the new witness `M_new := M₀ + γ·M₁`

### `oracleReduction` (18 declarations, 16 files)

- `def Interactive.Choreo.oracleReduction` [ArkLib/Interactive/Choreo/Projection.lean:160](../../../ArkLib/Interactive/Choreo/Projection.lean#L160) — The oracle reduction of a script family: the honest prover `Choreo.oracleProver s` with the oracle v
- `def CheckClaim.oracleReduction` [ArkLib/ProofSystem/Component/CheckClaim.lean:214](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L214) — The oracle reduction for the `CheckClaim` oracle reduction.
- `def DoNothing.oracleReduction` [ArkLib/ProofSystem/Component/DoNothing.lean:93](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L93) — The oracle reduction for the `DoNothing` oracle reduction. - Prover simply returns the (non-oracle a
- `def GeneratorBatch.oracleReduction` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:147](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L147) — Generator batching as a one-challenge oracle reduction.
- `def QuotientZeroTest.oracleReduction` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:137](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L137) — The finite-domain zero test as an oracle reduction.
- `abbrev RandomEvaluation.oracleReduction` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:60](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L60) — The random-evaluation reduction.
- `def RandomQuery.oracleReduction` [ArkLib/ProofSystem/Component/RandomQuery.lean:102](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L102) — The random-query reduction, with no oracle queries and no checks.
- `def ReduceClaim.oracleReduction` [ArkLib/ProofSystem/Component/ReduceClaim.lean:265](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L265) — The oracle reduction for the `ReduceClaim` oracle reduction.
- `def SendChallenge.oracleReduction` [ArkLib/ProofSystem/Component/SendChallenge.lean:106](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L106) — The oracle reduction for `SendChallenge`.
- `def SendClaim.oracleReduction` [ArkLib/ProofSystem/Component/SendClaim.lean:125](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L125) — The oracle reduction for `SendClaim`.
- `def SendSingleWitness.Adapter.oracleReduction` [ArkLib/ProofSystem/Component/SendWitness.lean:272](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L272) — The one-message oracle reduction induced by an adapter.
- `def SendSingleWitness.oracleReduction` [ArkLib/ProofSystem/Component/SendWitness.lean:437](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L437) — (no docstring)
- `def Sumcheck.Spec.oracleReduction` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:455](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L455) — The oracle sum-check reduction. Its semantic honest prover materializes polynomial projections.
- `def Sumcheck.Spec.SingleRound.Simple.oracleReduction` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:316](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L316) — (no docstring)
- `def Sumcheck.Spec.SingleRound.oracleReduction` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:988](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L988) — The sum-check oracle reduction for the `i`-th round of the sum-check protocol
- `def ToyProblem.Impl.IRS.oracleReduction` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:273](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L273) — Oracle-flavoured honest toy-problem reduction instantiated with the executable interleaved-RS encode
- `def ToyProblem.Spec.oracleReduction` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:530](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L530) — Honest oracle reduction for the toy protocol: the `OracleProver` / `OracleVerifier` pair packaged as
- `def ToyProblem.SimplifiedIOR.oracleReduction` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:313](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L313) — The simplified protocol as a genuine interactive oracle reduction.

### `oracleVerifier` (18 declarations, 16 files)

- `abbrev Interactive.Choreo.oracleVerifier` [ArkLib/Interactive/Choreo/Basic.lean:459](../../../ArkLib/Interactive/Choreo/Basic.lean#L459) — **The oracle verifier of an oracle choreography**: the oracle verifier of its public part (`Choreo.P
- `def Interactive.Choreo.Public.oracleVerifier` [ArkLib/Interactive/Choreo/Public.lean:447](../../../ArkLib/Interactive/Choreo/Public.lean#L447) — **The oracle verifier of an oracle public script.** On input statement `stmt` and view `v`, its deci
- `def CheckClaim.oracleVerifier` [ArkLib/ProofSystem/Component/CheckClaim.lean:194](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L194) — (no docstring)
- `def DoNothing.oracleVerifier` [ArkLib/ProofSystem/Component/DoNothing.lean:83](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L83) — The oracle verifier for the `DoNothing` oracle reduction.
- `def GeneratorBatch.oracleVerifier` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:115](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L115) — Forward the uniform challenge and expose the virtual batch without additional checks.
- `def QuotientZeroTest.oracleVerifier` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:69](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L69) — Query the dividend and quotient, guard their evaluation identity, then return acceptance.
- `abbrev RandomEvaluation.oracleVerifier` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:57](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L57) — The verifier forwards the point and retains every input oracle.
- `def RandomQuery.oracleVerifier` [ArkLib/ProofSystem/Component/RandomQuery.lean:85](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L85) — The verifier forwards its query and retains every input oracle.
- `def ReduceClaim.oracleVerifier` [ArkLib/ProofSystem/Component/ReduceClaim.lean:255](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L255) — The oracle verifier for the `ReduceClaim` oracle reduction.
- `def SendChallenge.oracleVerifier` [ArkLib/ProofSystem/Component/SendChallenge.lean:86](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L86) — (no docstring)
- `def SendClaim.oracleVerifier` [ArkLib/ProofSystem/Component/SendClaim.lean:117](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L117) — (no docstring)
- `def SendSingleWitness.Adapter.oracleVerifier` [ArkLib/ProofSystem/Component/SendWitness.lean:267](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L267) — The verifier never rejects and exposes the adapter's oracle representation.
- `def SendSingleWitness.oracleVerifier` [ArkLib/ProofSystem/Component/SendWitness.lean:414](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L414) — The oracle verifier for the `SendSingleWitness` oracle reduction. The verifier receives the input st
- `def Sumcheck.Spec.oracleVerifier` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:373](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L373) — The oracle verifier for the full sum-check protocol. It computes only with the sent messages.
- `def Sumcheck.Spec.SingleRound.Simple.oracleVerifier` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:295](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L295) — (no docstring)
- `def Sumcheck.Spec.SingleRound.oracleVerifier` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:894](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L894) — The oracle verifier for the `i`-th round of the sum-check protocol.
- `def ToyProblem.Spec.oracleVerifier` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:508](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L508) — Oracle verifier for the toy protocol. Queries the prover's message `g` once and the two oracle codew
- `def ToyProblem.SimplifiedIOR.oracleVerifier` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:302](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L302) — Oracle verifier for the simplified IOR. The explicit output is the combined linear claim; the output

### `append` (18 declarations, 15 files)

- `def Interactive.Choreo.UniformChallenges.append` [ArkLib/Interactive/Choreo/Draw.lean:125](../../../ArkLib/Interactive/Choreo/Draw.lean#L125) — **Evidence for an appended protocol**, from evidence for the first protocol and for the second after
- `def Interactive.OracleVerifier.append` [ArkLib/Interactive/Composition.lean:699](../../../ArkLib/Interactive/Composition.lean#L699) — The oracle verifier of `protocol₁.append protocol₂`. Its decision splits the view with `Generic.Tran
- `def Interactive.StageChain.Provers.append` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:312](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L312) — **Provers for an appended chain.** The provers `Ps₁` of `c₁`, which end at the relation `relMid`, th
- `def Interactive.KnowledgeStateFunction.append` [ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean:603](../../../ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean#L603) — Sequential composition of knowledge state functions. The suffix state functions are indexed by the p
- `def Interactive.KnowledgeStateFunction.MeasuredStages.append` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:707](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L707) — The stage programs of `KnowledgeStateFunction.append F₁ F₂ seam`, composed from the stage programs `
- `def Interactive.StateFunction.append` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:404](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L404) — Sequential composition of round-by-round soundness state functions over any role assignment `roles :
- `def Interactive.StageChain.RbrSoundnessStages.append` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1186](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1186) — **RBR soundness stages of an appended chain.** The stages `S₁` of `c₁`, which end at the language `L
- `def Interactive.StageChain.RbrKnowledgeStages.append` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1436](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1436) — **RBR knowledge-soundness stages of an appended chain.** The stages `K₁` of `c₁`, which end at the r
- `def Interactive.BadEventTree.append` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:235](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L235) — **Appended bad events.** The bad events of `b₁` on the prefix `p₁`, followed by the bad events `b₂ t
- `def Interactive.StageChain.Composed.append` [ArkLib/Interactive/StageChain/Composed.lean:369](../../../ArkLib/Interactive/StageChain/Composed.lean#L369) — **One composed chain, then another.** The chain `c₁`, run as one stage, then the chain `c₂` at every
- `def Interactive.Generic.Transcript.append` [ArkLib/Interactive/Transcript.lean:99](../../../ArkLib/Interactive/Transcript.lean#L99) — Join a transcript of `s₁` with a transcript of the continuation that its path selects.
- `abbrev ProtocolSpec.append` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:39](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L39) — Appending two `ProtocolSpec`s
- `def ProtocolSpec.FullTranscript.append` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:171](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L171) — Appending two transcripts for two `ProtocolSpec`s
- `def BlockCWSSStructure.append` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean:64](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean#L64) — Binary append of structures with layouts: the layouts of `D₁` on the left challenge rounds and those
- `def CoordinateWise.GCWSSPackage.append` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Guarded.lean:500](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Guarded.lean#L500) — **Compose two guarded packages along a matching seam** — the guarded canonical `▷`. The seam verdict
- `def CoordinateWise.Layout.append` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:169](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L169) — The blocks of `L₁` followed by the blocks of `L₂`, for several vector challenges returned in one ans
- `def CoordinateWise.CWSSPackage.append` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Package.lean:105](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Package.lean#L105) — **Compose two packages along a matching seam** — the `▷` of pure packages. Every composed field is *
- `def ProtocolSpec.ChallengeTreeShape.append` [ArkLib/OracleReduction/Security/TranscriptTree/Composition.lean:117](../../../ArkLib/OracleReduction/Security/TranscriptTree/Composition.lean#L117) — Append two protocol-generic tree shapes along sequential protocol append.

### `oracleProver` (15 declarations, 13 files)

- `def Interactive.Choreo.oracleProver` [ArkLib/Interactive/Choreo/Projection.lean:153](../../../ArkLib/Interactive/Choreo/Projection.lean#L153) — The honest prover of an oracle script family, as an `Interactive.OracleProver`.
- `def CheckClaim.oracleProver` [ArkLib/ProofSystem/Component/CheckClaim.lean:164](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L164) — The oracle prover for the `CheckClaim` oracle reduction: it forwards the statement and all oracle st
- `def DoNothing.oracleProver` [ArkLib/ProofSystem/Component/DoNothing.lean:73](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L73) — The oracle prover for the `DoNothing` oracle reduction.
- `def GeneratorBatch.oracleProver` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:136](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L136) — The honest prover records the received challenge and computes the output polynomial.
- `def QuotientZeroTest.oracleProver` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:122](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L122) — The honest prover sends the computable monic quotient and has no output witness.
- `abbrev RandomEvaluation.oracleProver` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:54](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L54) — The prover retains the context and receives the point.
- `def RandomQuery.oracleProver` [ArkLib/ProofSystem/Component/RandomQuery.lean:71](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L71) — The prover retains the context and receives the query.
- `def ReduceClaim.oracleProver` [ArkLib/ProofSystem/Component/ReduceClaim.lean:240](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L240) — The oracle prover for the `ReduceClaim` oracle reduction.
- `def SendChallenge.oracleProver` [ArkLib/ProofSystem/Component/SendChallenge.lean:58](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L58) — The oracle prover receives the challenge `c` and appends it to the statement (the oracle statements
- `def SendClaim.oracleProver` [ArkLib/ProofSystem/Component/SendClaim.lean:78](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L78) — The oracle prover for `SendClaim`: it computes the claim `f stmt oStmt` and sends it as the only ora
- `def SendWitness.oracleProver` [ArkLib/ProofSystem/Component/SendWitness.lean:173](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L173) — The oracle prover for the `SendWitness` oracle reduction. For each round `i : Fin (FinEnum.card ιw)`
- `def SendSingleWitness.Adapter.oracleProver` [ArkLib/ProofSystem/Component/SendWitness.lean:255](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L255) — Send the encoded witness and materialize the same output as the verifier.
- `def SendSingleWitness.oracleProver` [ArkLib/ProofSystem/Component/SendWitness.lean:397](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L397) — Send the witness unchanged and expose it alongside the input oracles.
- `def ToyProblem.Spec.oracleProver` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:460](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L460) — Same as `prover` but exposed at the `OracleProver` signature. The underlying `Prover` is identical (
- `def ToyProblem.SimplifiedIOR.oracleProver` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:293](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L293) — Honest prover at the oracle-reduction signature.

### `perfectCompleteness` (13 declarations, 10 files)

- `theorem CanonicalFS.perfectCompleteness` [ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Completeness/SingleSalt.lean:197](../../../ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Completeness/SingleSalt.lean#L197) — Stateful perfect completeness with an independent salt and a shared fixed challenge table.
- `def Reduction.perfectCompleteness` [ArkLib/OracleReduction/Security/Basic.lean:102](../../../ArkLib/OracleReduction/Security/Basic.lean#L102) — A reduction satisfies **perfect completeness** if it satisfies completeness with error `0`.
- `def OracleReduction.perfectCompleteness` [ArkLib/OracleReduction/Security/Basic.lean:557](../../../ArkLib/OracleReduction/Security/Basic.lean#L557) — Perfect completeness of an oracle reduction is the same as for non-oracle reductions.
- `def Proof.perfectCompleteness` [ArkLib/OracleReduction/Security/Basic.lean:640](../../../ArkLib/OracleReduction/Security/Basic.lean#L640) — (no docstring)
- `def OracleProof.perfectCompleteness` [ArkLib/OracleReduction/Security/Basic.lean:687](../../../ArkLib/OracleReduction/Security/Basic.lean#L687) — Perfect completeness of an oracle reduction is the same as for non-oracle reductions.
- `theorem SendSingleWitness.Adapter.perfectCompleteness` [ArkLib/ProofSystem/Component/SendWitness.lean:342](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L342) — Honest relation transfer gives perfect completeness of the actual one-message run.
- `theorem RingSwitching.Packing.Head.perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:280](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L280) — Perfect completeness at every initial oracle state, for every challenge sampled by the phase.
- `theorem RingSwitching.Packing.OpeningAdapter.perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean:131](../../../ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean#L131) — A complete general opening yields a complete contextual opening.
- `theorem RingSwitching.Packing.ProductSumcheck.Round.perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean:87](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean#L87) — Every challenge preserves completeness over a commutative ring, at every oracle state.
- `theorem RingSwitching.Packing.ProductSumcheck.perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean:134](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean#L134) — Perfect completeness of the complete tail on the same commitment opening relation.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:172](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L172) — Perfect completeness for arbitrary initial state distributions, over commutative rings.
- `theorem RingSwitching.Packing.RingSwitch.perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:121](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L121) — Perfect completeness for a challenge-algebra evaluation on the same commitment, from every initial s
- `theorem RingSwitching.Packing.TensorPrefix.perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:105](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L105) — Every valid initial claim completes on the same commitment, at every oracle state.

### `oracleVerifier_rbrKnowledgeSoundness` (11 declarations, 10 files)

- `theorem DoNothing.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/DoNothing.lean:109](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L109) — The `DoNothing` oracle verifier is perfectly round-by-round knowledge sound.
- `theorem GeneratorBatch.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:236](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L236) — Existential form of the named fixed-prefix knowledge certificate.
- `theorem QuotientZeroTest.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:234](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L234) — Existential form of the named fixed-prefix knowledge certificate.
- `theorem RandomEvaluation.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:145](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L145) — Fixed-prefix round-by-round knowledge soundness, with error `d / \|F\|`.
- `theorem RandomQuery.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/RandomQuery.lean:211](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L211) — Fixed-prefix round-by-round knowledge soundness with error `ε`.
- `theorem ReduceClaim.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/ReduceClaim.lean:366](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L366) — The `ReduceClaim` oracle reduction satisfies perfect round-by-round knowledge soundness: the existen
- `theorem Sumcheck.Spec.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:523](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L523) — Knowledge soundness with error `deg / \|R\|` at every challenge.
- `theorem Sumcheck.Spec.SingleRound.Simple.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:597](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L597) — Round-by-round knowledge soundness for the oracle verifier.
- `theorem Sumcheck.Spec.SingleRound.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1199](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1199) — Round-by-round knowledge soundness for the lifted oracle verifier.
- `theorem ToyProblem.Impl.IRS.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:943](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L943) — Existential RBR knowledge soundness, retained as a compatibility corollary of the exact-object theor
- `theorem ToyProblem.Spec.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:1369](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L1369) — Round-by-round knowledge soundness of the toy protocol in the alphabet-generic classical-extractor f

### `check` (10 declarations, 10 files)

- `def ArkLib.Lattices.Hachi.TraceHead.check` [ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean:93](../../../ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean#L93) — The scaled trace equality checked in the quotient ring.
- `def FunctionalCommitment.Merkle.check` [ArkLib/Commitments/FunctionalCommitment/Merkle.lean:78](../../../ArkLib/Commitments/FunctionalCommitment/Merkle.lean#L78) — The Merkle check: recompute the root from the leaf value and the authentication path with hash queri
- `def Interactive.Choreo.check` [ArkLib/Interactive/Choreo/Basic.lean:269](../../../ArkLib/Interactive/Choreo/Basic.lean#L269) — **A named check.** The verifier checks the Boolean `ok`, computed from the values in its scope, unde
- `def Interactive.Choreo.VerifierComp.check` [ArkLib/Interactive/Choreo/Context.lean:258](../../../ArkLib/Interactive/Choreo/Context.lean#L258) — The named check `ok` as a program that returns `()`: `checkThen name ok (pure ())`. A verifier that
- `def Interactive.Choreo.Public.check` [ArkLib/Interactive/Choreo/Public.lean:174](../../../ArkLib/Interactive/Choreo/Public.lean#L174) — **A named check in a public script.** The verifier checks the Boolean `ok` under the name `name`, re
- `def QuotientZeroTest.check` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:83](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L83) — The deterministic equation on a fully materialized transcript.
- `def RingSwitching.Packing.Head.check` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:88](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L88) — The message must reconstruct the claimed scalar value under the chosen layout.
- `def RingSwitching.Packing.ProductSumcheck.Round.check` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:47](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L47) — The local sumcheck equation.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.check` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:41](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L41) — The only verifier equation, valid also when the multiplier is zero.
- `def Spartan.Evaluation.check` [ArkLib/ProofSystem/Spartan/Evaluation/Relation.lean:37](../../../ArkLib/ProofSystem/Spartan/Evaluation/Relation.lean#L37) — The scalar equation checked when the three values are sent.

### `guardedForm` (10 declarations, 10 files)

- `def GeneratorBatch.guardedForm` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:130](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L130) — The forwarding stage has an always-true guard.
- `def QuotientZeroTest.guardedForm` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:114](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L114) — Named guard and output data for guarded composition and knowledge bridges.
- `abbrev RandomEvaluation.guardedForm` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:63](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L63) — The verifier's always-true guard.
- `def RandomQuery.guardedForm` [ArkLib/ProofSystem/Component/RandomQuery.lean:111](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L111) — The verifier has the always-true guard and deterministic query-forwarding verdict.
- `def SendSingleWitness.Adapter.guardedForm` [ArkLib/ProofSystem/Component/SendWitness.lean:302](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L302) — The stage has a constantly true guard.
- `def RingSwitching.Packing.Head.guardedForm` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:187](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L187) — The exact guard and accepted output of the verifier.
- `def RingSwitching.Packing.ProductSumcheck.Round.guardedForm` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:95](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L95) — The round's exact guarded form supports state-aware composition.
- `def RingSwitching.Packing.ProductSumcheck.guardedForm` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean:110](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean#L110) — The complete tail preserves failure from every scalar round and the terminal check.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.guardedForm` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:77](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L77) — The deterministic guarded form required by checked sequential composition.
- `def RingSwitching.Packing.RingSwitch.guardedForm` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:101](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L101) — Guarded form of the generic head followed by the tail.

### `knowledgeStateFunction` (10 declarations, 10 files)

- `def CheckClaim.knowledgeStateFunction` [ArkLib/ProofSystem/Component/CheckClaim.lean:111](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L111) — The knowledge state function for the `CheckClaim` reduction, mirroring the trivial-verifier template
- `def GeneratorBatch.knowledgeStateFunction` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:162](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L162) — Knowledge means all inputs vanish before the challenge, and the batch vanishes afterwards.
- `def QuotientZeroTest.knowledgeStateFunction` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:153](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L153) — Before the challenge, knowledge means the input vanishes on the domain; afterwards it means the samp
- `abbrev RandomEvaluation.knowledgeStateFunction` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:97](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L97) — Before sampling, knowledge means `P = 0`; afterwards it means `P` vanishes at the point.
- `def RandomQuery.knowledgeStateFunction` [ArkLib/ProofSystem/Component/RandomQuery.lean:154](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L154) — Before the query, knowledge means the identity `f = g`; afterwards it means agreement at the sampled
- `def ReduceClaim.knowledgeStateFunction` [ArkLib/ProofSystem/Component/ReduceClaim.lean:142](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L142) — The knowledge state function for the `ReduceClaim` reduction.
- `def SendSingleWitness.Adapter.knowledgeStateFunction` [ArkLib/ProofSystem/Component/SendWitness.lean:317](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L317) — Decoded relation membership is the knowledge predicate before and after the send.
- `def RingSwitching.Packing.Head.knowledgeStateFunction` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:340](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L340) — Knowledge states retain the scalar guard, with the committed source at each round.
- `def RingSwitching.Packing.ProductSumcheck.Round.knowledgeStateFunction` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:87](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L87) — Knowledge states with message and output extraction obligations.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.knowledgeStateFunction` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:214](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L214) — The knowledge states retain the accepted product guard and exact same-commitment opening.

### `knowledgeSoundness` (13 declarations, 9 files)

- `theorem Interactive.NARG.Verifier.knowledgeSoundnessWithResources.knowledgeSoundness` [ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean:170](../../../ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean#L170) — Forgetting the cost leaves knowledge soundness with one extractor for every query budget.
- `def Interactive.NARG.Verifier.knowledgeSoundness` [ArkLib/Interactive/NonInteractive/Security.lean:104](../../../ArkLib/Interactive/NonInteractive/Security.lean#L104) — One straight-line extractor achieves the given error bound at every adversary query budget. The exis
- `abbrev Interactive.Verifier.knowledgeSoundness` [ArkLib/Interactive/Security/Adaptive.lean:325](../../../ArkLib/Interactive/Security/Adaptive.lean#L325) — One straight-line extractor achieves error at most `ε` for every prover in the given adaptive class,
- `theorem Interactive.Verifier.srKnowledgeSoundnessWithResources.knowledgeSoundness` [ArkLib/Interactive/Security/StateRestoration/Measured.lean:199](../../../ArkLib/Interactive/Security/StateRestoration/Measured.lean#L199) — Forgetting the extractor and its cost leaves state-restoration knowledge soundness at each query bud
- `def Verifier.StateRestoration.knowledgeSoundness` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:353](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L353) — SR knowledge soundness with error `ε`: `∃ E, ∀ P, Pr[valid verifier output ∧ extraction failure] ≤ ε
- `def Verifier.knowledgeSoundness` [ArkLib/OracleReduction/Security/Basic.lean:434](../../../ArkLib/OracleReduction/Security/Basic.lean#L434) — A reduction satisfies **(straightline) knowledge soundness** with error `knowledgeError ≥ 0` and wit
- `def OracleVerifier.knowledgeSoundness` [ArkLib/OracleReduction/Security/Basic.lean:588](../../../ArkLib/OracleReduction/Security/Basic.lean#L588) — Knowledge soundness of an oracle reduction is the same as for non-oracle reductions.
- `def Proof.knowledgeSoundness` [ArkLib/OracleReduction/Security/Basic.lean:651](../../../ArkLib/OracleReduction/Security/Basic.lean#L651) — (no docstring)
- `def OracleProof.knowledgeSoundness` [ArkLib/OracleReduction/Security/Basic.lean:705](../../../ArkLib/OracleReduction/Security/Basic.lean#L705) — Knowledge soundness of an oracle reduction is the same as for non-oracle reductions.
- `theorem Verifier.knowledgeSoundnessWithResources.knowledgeSoundness` [ArkLib/OracleReduction/Security/Resources.lean:107](../../../ArkLib/OracleReduction/Security/Resources.lean#L107) — Forget the measured program and the extractor's identity.
- `theorem OracleVerifier.knowledgeSoundnessWithResources.knowledgeSoundness` [ArkLib/OracleReduction/Security/Resources.lean:164](../../../ArkLib/OracleReduction/Security/Resources.lean#L164) — Forget the measured program and the extractor's identity.
- `theorem RingSwitching.Packing.RingSwitch.knowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:236](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L236) — The whole reduction is knowledge sound with error `bat.error + 2m/\|C\|`.
- `theorem RingSwitching.Packing.TensorPrefix.knowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:343](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L343) — Prefix packing is knowledge sound with error `κ/\|L\| + 2ℓ'/\|L\|`.

### `relIn` (9 declarations, 9 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.relIn` [ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean:387](../../../ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean#L387) — **`relIn` — the ordinary input relation of `QuadEval`**: a weak `VerifiedOpening` for `u` under the
- `abbrev Interactive.StageChain.Provers.relIn` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:125](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L125) — The relation the chain starts from: the first stage's, or the final relation for no stages.
- `def CheckClaim.relIn` [ArkLib/ProofSystem/Component/CheckClaim.lean:82](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L82) — (no docstring)
- `def GeneratorBatch.relIn` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:48](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L48) — The input relation requires each polynomial to vanish on the domain.
- `def QuotientZeroTest.relIn` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:60](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L60) — The input relation has no private witness beyond the polynomial oracle.
- `abbrev RandomEvaluation.relIn` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:71](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L71) — The input relation: `P = 0`.
- `def RandomQuery.relIn` [ArkLib/ProofSystem/Component/RandomQuery.lean:53](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L53) — The input relation: the two values are equal.
- `def RingSwitching.Packing.Head.relIn` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:97](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L97) — The input anchors the scalar claim to this commitment's packed source.
- `abbrev RingSwitching.Packing.TensorPrefix.relIn` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:67](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L67) — The scalar relation on the original query and source polynomial.

### `run` (9 declarations, 9 files)

- `def KZG.AGM.run` [ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean:73](../../../ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean#L73) — Execute the adversary with its original uniform coins.
- `def Matrix.ReadOnce.run` [ArkLib/Data/Matrix/ReadOnce.lean:33](../../../ArkLib/Data/Matrix/ReadOnce.lean#L33) — Apply each matrix to the state, reading the layers from first to last.
- `def Interactive.Choreo.VerifierComp.run` [ArkLib/Interactive/Choreo/Context.lean:285](../../../ArkLib/Interactive/Choreo/Context.lean#L285) — **The oracle interpreter.** `prog.run route` is the oracle computation of the verifier over a larger
- `def Interactive.StageChain.run` [ArkLib/Interactive/StageChain.lean:328](../../../ArkLib/Interactive/StageChain.lean#L328) — Run every stage's interaction against a prover of the composed protocol, then fold the decisions. Th
- `def Prover.run` [ArkLib/OracleReduction/Execution.lean:107](../../../ArkLib/OracleReduction/Execution.lean#L107) — Run the prover in an interactive reduction. Returns the output statement and witness, and the transc
- `def AdaptiveProver.run` [ArkLib/OracleReduction/InteractiveProof/Soundness.lean:69](../../../ArkLib/OracleReduction/InteractiveProof/Soundness.lean#L69) — Run both adversarial phases, drawing verifier messages through the challenge interface.
- `def DuplexSpongeFS.CompletenessError.TaggedExecution.run` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean:158](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean#L158) — Run a prefix from a supplied initial sponge.
- `def Whir.CandidateSearch.run` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:346](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L346) — Run the search with the deterministic answers of the specified fold.
- `def AdaptiveGame.run` [ArkLib/Security/Game.lean:36](../../../ArkLib/Security/Game.lean#L36) — Initialize the shared oracle once and read the outcome of the execution.

### `inputRelation` (10 declarations, 8 files)

- `abbrev BatchedFri.Spec.inputRelation` [ArkLib/ProofSystem/BatchedFri/Spec/General.lean:60](../../../ArkLib/ProofSystem/BatchedFri/Spec/General.lean#L60) — The composite protocol starts with the batching round's correlated-agreement relation.
- `def BatchedFri.Spec.BatchingRound.inputRelation` [ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean:96](../../../ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean#L96) — The words agree with their degree-bounded polynomial witnesses on one common set of relative size at
- `def Binius.BinaryBasefold.Opening.inputRelation` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:80](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L80) — Evaluation and unique-radius compatibility with the supplied first oracle.
- `def Binius.BinaryBasefold.ProductClaim.inputRelation` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:169](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L169) — The product claim of a statement for the polynomial of a witness, with that polynomial unique-radius
- `def Fri.Spec.inputRelation` [ArkLib/ProofSystem/Fri/Spec/General.lean:38](../../../ArkLib/ProofSystem/Fri/Spec/General.lean#L38) — The initial word is within relative Hamming distance `δ` of its polynomial witness.
- `def Fri.Spec.FoldPhase.inputRelation` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:223](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L223) — The latest oracle word before non-final folding round `i` is within relative Hamming distance `δ` of
- `def Fri.Spec.FinalFoldPhase.inputRelation` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:416](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L416) — Proximity of the last oracle word to the polynomial witness before the final fold.
- `def Fri.Spec.QueryRound.inputRelation` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:645](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L645) — (no docstring)
- `def Spartan.Evaluation.inputRelation` [ArkLib/ProofSystem/Spartan/Evaluation/Relation.lean:31](../../../ArkLib/ProofSystem/Spartan/Evaluation/Relation.lean#L31) — The first virtual polynomial has the claimed terminal value.
- `def Sumcheck.Spec.SingleRound.Simple.inputRelation` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:221](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L221) — (no docstring)

### `Statement` (9 declarations, 8 files)

- `structure ArkLib.Lattices.Hachi.TraceHead.Statement` [ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean:49](../../../ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean#L49) — A scalar query with retained variables split into low/high blocks, followed by the packed suffix.
- `abbrev CoordinateWise.CommittedScalar.Statement` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:125](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L125) — Output statement of a committed scalar phase: input statement, commitment, challenge.
- `def R1CS.Statement` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:49](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L49) — (no docstring)
- `def Fri.Spec.Statement` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:71](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L71) — The folding challenges received before stage `i`.
- `structure RingSwitching.Packing.ProductSumcheck.Statement` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Basic.lean:46](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Basic.lean#L46) — Public context, previously sampled coordinates, and the remaining cube sum claim.
- `structure Spartan.Evaluation.Statement` [ArkLib/ProofSystem/Spartan/Context.lean:29](../../../ArkLib/ProofSystem/Spartan/Context.lean#L29) — The first sumcheck's terminal claim and retained public input.
- `structure Spartan.Batching.Statement` [ArkLib/ProofSystem/Spartan/Context.lean:43](../../../ArkLib/ProofSystem/Spartan/Context.lean#L43) — The independent coefficients, claimed sum, and retained row claims.
- `structure Sumcheck.Structured.Statement` [ArkLib/ProofSystem/Sumcheck/Structured.lean:181](../../../ArkLib/ProofSystem/Sumcheck/Structured.lean#L181) — Statement per iterated sumcheck round
- `def ToyProblem.Spec.Statement` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:175](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L175) — Input (explicit) statement of the toy protocol: the linear-constraint vector `v ∈ F^k` and the two c

### `OracleStatement` (8 declarations, 8 files)

- `def BatchedFri.Spec.OracleStatement` [ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean:52](../../../ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean#L52) — An oracle for each batched polynomial.
- `def Binius.BinaryBasefold.OracleStatement` [ArkLib/ProofSystem/Binius/BinaryBasefold/Basic.lean:78](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Basic.lean#L78) — The committed codeword oracles available at state `i`, indexed by their frontier positions.
- `def R1CS.OracleStatement` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:52](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L52) — (no docstring)
- `def Fri.Spec.OracleStatement` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:79](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L79) — The initial word and the `i` subsequent committed words, each on its folding domain.
- `def Spartan.Realization.OracleStatement` [ArkLib/ProofSystem/Spartan/Algebra/Realization.lean:110](../../../ArkLib/ProofSystem/Spartan/Algebra/Realization.lean#L110) — The retained matrix and witness table family.
- `def StirIOP.OracleStatement` [ArkLib/ProofSystem/Stir/MainThm.lean:140](../../../ArkLib/ProofSystem/Stir/MainThm.lean#L140) — `OracleStatement` defines the oracle message type for a multi-indexed setting: given base input type
- `def Sumcheck.Spec.OracleStatement` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:142](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L142) — Oracle statement for sum-check, which is a multivariate polynomial over `n` variables of individual
- `def ToyProblem.Spec.OracleStatement` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:181](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L181) — Oracle statements of the toy protocol: the two purported codewords `f₁, f₂ : ι → A`. The verifier on

### `relOut` (8 declarations, 8 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.relOut` [ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean:263](../../../ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean#L263) — **`relOut` — Hachi Eq. (20) (rows c1–c5 verbatim) plus a symmetric-`ℓ∞`-ball model of the `S_b` rang
- `def CheckClaim.relOut` [ArkLib/ProofSystem/Component/CheckClaim.lean:85](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L85) — (no docstring)
- `def GeneratorBatch.relOut` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:52](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L52) — The output relation is the quotient zero test's relation on the batched oracle.
- `def QuotientZeroTest.relOut` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:64](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L64) — All returned outputs are accepting; a failed equation aborts the verifier.
- `abbrev RandomEvaluation.relOut` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:74](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L74) — The output relation: `P` vanishes at the sampled point.
- `def RandomQuery.relOut` [ArkLib/ProofSystem/Component/RandomQuery.lean:57](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L57) — The output relation: the two values give the same answer at the sampled query.
- `def RingSwitching.Lift.relOut` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:134](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L134) — The anchored output relation of the switch, from the committed-scalar shell: commitment consistency,
- `abbrev RingSwitching.Packing.Head.relOut` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:110](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L110) — The output is the initial sumcheck relation on the same committed polynomial.

### `mono` (9 declarations, 7 files)

- `theorem Interactive.NARG.Verifier.knowledgeSoundnessWithResources.mono` [ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean:177](../../../ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean#L177) — The same extractor and program meet a larger error and a larger budget.
- `theorem Interactive.Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mono` [ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean:187](../../../ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean#L187) — Knowledge soundness with a measured extractor holds for every larger budget.
- `theorem Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources.mono` [ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean:261](../../../ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean#L261) — Knowledge soundness of an oracle verifier with a measured extractor holds for every larger budget.
- `theorem Interactive.Verifier.srKnowledgeSoundnessWithResources.mono` [ArkLib/Interactive/Security/StateRestoration/Measured.lean:216](../../../ArkLib/Interactive/Security/StateRestoration/Measured.lean#L216) — The same extractor and program meet a larger error and a larger budget.
- `theorem Verifier.knowledgeSoundnessWithResources.mono` [ArkLib/OracleReduction/Security/Resources.lean:114](../../../ArkLib/OracleReduction/Security/Resources.lean#L114) — A resource certificate remains valid for any larger budget.
- `theorem OracleVerifier.knowledgeSoundnessWithResources.mono` [ArkLib/OracleReduction/Security/Resources.lean:171](../../../ArkLib/OracleReduction/Security/Resources.lean#L171) — A resource certificate remains valid for any larger budget.
- `theorem NatCastNeZeroUpTo.mono` [ArkLib/ToMathlib/Algebra/CharP/NatCast.lean:36](../../../ArkLib/ToMathlib/Algebra/CharP/NatCast.lean#L36) — A smaller bound inherits the property.
- `theorem MvPolynomial.CoeffNatDegreeLE.mono` [ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean:298](../../../ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean#L298) — The degree bound can be increased.
- `theorem MvPolynomial.SupportWeightOffset.mono` [ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean:55](../../../ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean#L55) — The allowance can be increased.

### `relation` (8 declarations, 7 files)

- `def ArkLib.Lattices.ModuleSIS.relation` [ArkLib/Data/Lattices/ModuleSIS.lean:89](../../../ArkLib/Data/Lattices/ModuleSIS.lean#L89) — The kernel-form Module-SIS relation for a fixed matrix `A`: `z` is nonzero, short, and lies in the k
- `def Lookup.relation` [ArkLib/ProofSystem/ConstraintSystem/Lookup.lean:28](../../../ArkLib/ProofSystem/ConstraintSystem/Lookup.lean#L28) — The lookup relation. Takes in a collection of values and a table, both containers for elements of ty
- `def MemoryChecking.ReadOnly.relation` [ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean:131](../../../ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean#L131) — The read-only memory checking relation. It takes a memory `mem` and a list of read operations `ops`.
- `def MemoryChecking.ReadWrite.relation` [ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean:164](../../../ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean#L164) — The read-write memory checking relation. It takes an initial memory `startMem`, a final memory `fina
- `def Plonk.relation` [ArkLib/ProofSystem/ConstraintSystem/Plonk.lean:214](../../../ArkLib/ProofSystem/ConstraintSystem/Plonk.lean#L214) — To define a relation based on the constraint system, we extend it with: - A natural number `ℓ ≤ m` r
- `def R1CS.relation` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:65](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L65) — The R1CS relation: `(A *ᵥ 𝕫) * (B *ᵥ 𝕫) = (C *ᵥ 𝕫)`, where `*` is understood to mean component-wise
- `def Sumcheck.Summand.relation` [ArkLib/ProofSystem/Sumcheck/Summand.lean:242](../../../ArkLib/ProofSystem/Sumcheck/Summand.lean#L242) — **The true claims about `S` with `k` variables left, together with a prover state that satisfies `in
- `def Sumcheck.WeightedSummand.relation` [ArkLib/ProofSystem/Sumcheck/Weighted.lean:153](../../../ArkLib/ProofSystem/Sumcheck/Weighted.lean#L153) — **The true weighted claims with `k` variables left, together with a prover state that satisfies `inv

### `rbrExtractor` (7 declarations, 7 files)

- `def GeneratorBatch.rbrExtractor` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:152](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L152) — Extraction retains the unique witness; the oracle family is fixed in the statement.
- `def QuotientZeroTest.rbrExtractor` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:142](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L142) — Each backward extraction step returns the unique input witness.
- `abbrev RandomEvaluation.rbrExtractor` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:66](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L66) — The round-by-round extractor retains the unique witness.
- `def RandomQuery.rbrExtractor` [ArkLib/ProofSystem/Component/RandomQuery.lean:120](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L120) — The round-by-round extractor retains the unique witness.
- `def SendSingleWitness.Adapter.rbrExtractor` [ArkLib/ProofSystem/Component/SendWitness.lean:308](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L308) — Read the message from the transcript and decode only at the input boundary.
- `def ToyProblem.Impl.IRS.rbrExtractor` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:358](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L358) — Named executable round-by-round extractor for interleaved RS.
- `def ToyProblem.Spec.rbrExtractor` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:1203](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L1203) — The round-by-round extractor: round 0 extracts a relaxed-relation witness by choice, round 1 passes

### `rbrKnowledgeSoundness` (10 declarations, 6 files)

- `abbrev Interactive.rbrKnowledgeSoundness` [ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean:302](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L302) — **Round-by-round knowledge soundness** with fresh uniform challenges and one error per challenge nod
- `abbrev Interactive.OracleVerifier.rbrKnowledgeSoundness` [ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean:873](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L873) — **Round-by-round knowledge soundness of an oracle verifier**, with fresh uniform challenges (`challe
- `def Verifier.rbrKnowledgeSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:487](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L487) — **Round-by-round knowledge soundness** with respect to input relation `relIn`, output relation `relO
- `def OracleVerifier.rbrKnowledgeSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:605](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L605) — Round-by-round knowledge soundness (`Verifier.rbrKnowledgeSoundness`) of an oracle verifier: that of
- `def Proof.rbrKnowledgeSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:649](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L649) — Round-by-round knowledge soundness (`Verifier.rbrKnowledgeSoundness`) of a proof: the output relatio
- `def OracleProof.rbrKnowledgeSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:682](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L682) — Round-by-round knowledge soundness (`Verifier.rbrKnowledgeSoundness`) of an oracle proof: that of it
- `theorem RingSwitching.Packing.OpeningAdapter.rbrKnowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean:147](../../../ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean#L147) — Security of a general opening transports to its contextual adapter.
- `theorem RingSwitching.Packing.ProductSumcheck.rbrKnowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Knowledge.lean:73](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Knowledge.lean#L73) — Round-by-round knowledge soundness on the original commitment opening.
- `theorem RingSwitching.Packing.RingSwitch.rbrKnowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:165](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L165) — The concrete reduction is round-by-round knowledge sound on the original opening.
- `theorem RingSwitching.Packing.TensorPrefix.rbrKnowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:285](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L285) — The verifier inherits the shared round-by-round security proof.

### `soundness` (9 declarations, 6 files)

- `def Interactive.NARG.Verifier.soundness` [ArkLib/Interactive/NonInteractive/Security.lean:78](../../../ArkLib/Interactive/NonInteractive/Security.lean#L78) — For every adaptive prover within the query budget, the probability that the prover chooses a stateme
- `abbrev Interactive.Verifier.soundness` [ArkLib/Interactive/Security/Adaptive.lean:244](../../../ArkLib/Interactive/Security/Adaptive.lean#L244) — Soundness of a plain verifier against every adaptive prover: `AdversaryModel.soundness` for the adap
- `def Verifier.StateRestoration.soundness` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:312](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L312) — SR soundness with error `ε`: every prover satisfies `Pr[𝕩 ∉ langIn ∧ y ≠ ⊥ ∧ y ∈ langOut] ≤ ε`, with
- `def Verifier.soundness` [ArkLib/OracleReduction/Security/Basic.lean:347](../../../ArkLib/OracleReduction/Security/Basic.lean#L347) — A reduction satisfies **soundness** with error `soundnessError ≥ 0` and with respect to input langua
- `def OracleVerifier.soundness` [ArkLib/OracleReduction/Security/Basic.lean:569](../../../ArkLib/OracleReduction/Security/Basic.lean#L569) — Soundness of an oracle reduction is the same as for non-oracle reductions.
- `def Proof.soundness` [ArkLib/OracleReduction/Security/Basic.lean:645](../../../ArkLib/OracleReduction/Security/Basic.lean#L645) — (no docstring)
- `def OracleProof.soundness` [ArkLib/OracleReduction/Security/Basic.lean:696](../../../ArkLib/OracleReduction/Security/Basic.lean#L696) — Soundness of an oracle reduction is the same as for non-oracle reductions.
- `theorem BatchedFri.Spec.BatchingRound.soundness` [ArkLib/ProofSystem/BatchedFri/Security.lean:294](../../../ArkLib/ProofSystem/BatchedFri/Security.lean#L294) — Ordinary soundness against any prover, with any bound on the generator-indexed CA error.
- `theorem Fri.Spec.soundness` [ArkLib/ProofSystem/Fri/Spec/Soundness.lean:81](../../../ArkLib/ProofSystem/Fri/Spec/Soundness.lean#L81) — Soundness of the specified FRI oracle reduction, with its existing input and output relations. In fa

### `instIsPure` (8 declarations, 6 files)

- `instance CheckClaim.instIsPure` [ArkLib/ProofSystem/Component/CheckClaim.lean:237](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L237) — The `CheckClaim` oracle verifier is pure: its underlying verifier deterministically returns the comb
- `instance NoInteraction.instIsPure` [ArkLib/ProofSystem/Component/NoInteraction.lean:61](../../../ArkLib/ProofSystem/Component/NoInteraction.lean#L61) — The no-interaction verifier deterministically recomputes the output statement.
- `instance ReduceClaim.instIsPure` [ArkLib/ProofSystem/Component/ReduceClaim.lean:185](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L185) — The `ReduceClaim` verifier is pure: it deterministically returns `mapStmt stmt`. This discharges the
- `instance SendChallenge.instIsPure` [ArkLib/ProofSystem/Component/SendChallenge.lean:130](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L130) — The `SendChallenge` oracle verifier is pure: it deterministically appends the (transcript-read) chal
- `instance SendClaim.instIsPure` [ArkLib/ProofSystem/Component/SendClaim.lean:166](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L166) — The `SendClaim` oracle verifier is pure, discharging the deterministic-left hypothesis of the CWSS b
- `instance SendWitness.instIsPure` [ArkLib/ProofSystem/Component/SendWitness.lean:106](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L106) — The `SendWitness` verifier is pure: it deterministically returns `⟨stmt, transcript 0⟩`. This discha
- `instance SendSingleWitness.Adapter.instIsPure` [ArkLib/ProofSystem/Component/SendWitness.lean:298](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L298) — Every adapter verifier is deterministic.
- `instance SendSingleWitness.instIsPure` [ArkLib/ProofSystem/Component/SendWitness.lean:479](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L479) — The `SendSingleWitness` oracle verifier is pure: its underlying (non-oracle) verifier deterministica

### `instOutputIsPure` (8 declarations, 6 files)

- `instance CheckClaim.instOutputIsPure` [ArkLib/ProofSystem/Component/CheckClaim.lean:66](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L66) — The `CheckClaim` prover has pure output: it reads its statement off the state, with no oracle query.
- `instance DoNothing.instOutputIsPure` [ArkLib/ProofSystem/Component/DoNothing.lean:36](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L36) — The `DoNothing` prover has pure output: it is `Prover.id`, whose `output` is `pure`.
- `instance ReduceClaim.instOutputIsPure` [ArkLib/ProofSystem/Component/ReduceClaim.lean:60](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L60) — The `ReduceClaim` prover has pure output: it applies the two plain maps `mapStmt` / `mapWit`, with n
- `instance SendChallenge.instOutputIsPure` [ArkLib/ProofSystem/Component/SendChallenge.lean:71](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L71) — The `SendChallenge` oracle prover has pure output: it appends the received challenge to the statemen
- `instance SendClaim.instOutputIsPure` [ArkLib/ProofSystem/Component/SendClaim.lean:90](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L90) — The `SendClaim` oracle prover has pure output: it exposes the claim it already computed alongside th
- `instance SendWitness.instOutputIsPure` [ArkLib/ProofSystem/Component/SendWitness.lean:84](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L84) — The `SendWitness` prover has pure output: it pairs up the state it already holds, with no oracle que
- `instance SendSingleWitness.Adapter.instOutputIsPure` [ArkLib/ProofSystem/Component/SendWitness.lean:264](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L264) — Materialization needs no oracle query.
- `instance SendSingleWitness.instOutputIsPure` [ArkLib/ProofSystem/Component/SendWitness.lean:404](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L404) — The fixed-output sender has pure output.

### `knowledgeSoundnessWith` (8 declarations, 6 files)

- `theorem Interactive.NARG.Verifier.knowledgeSoundnessWithResources.knowledgeSoundnessWith` [ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean:162](../../../ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean#L162) — Forgetting the cost leaves knowledge soundness for the same extractor at each query budget.
- `def Interactive.NARG.Verifier.knowledgeSoundnessWith` [ArkLib/Interactive/NonInteractive/Security.lean:92](../../../ArkLib/Interactive/NonInteractive/Security.lean#L92) — For each adaptive prover within the query budget, `E` preserves the joint distribution of the statem
- `abbrev Interactive.Verifier.knowledgeSoundnessWith` [ArkLib/Interactive/Security/Adaptive.lean:308](../../../ArkLib/Interactive/Security/Adaptive.lean#L308) — A fixed straight-line extractor preserves the joint distribution of statement and outcome for the gi
- `theorem Interactive.Verifier.srKnowledgeSoundnessWithResources.knowledgeSoundnessWith` [ArkLib/Interactive/Security/StateRestoration/Measured.lean:190](../../../ArkLib/Interactive/Security/StateRestoration/Measured.lean#L190) — Forgetting the cost leaves state-restoration knowledge soundness for the same extractor at each quer
- `def Verifier.knowledgeSoundnessWith` [ArkLib/OracleReduction/Security/Basic.lean:379](../../../ArkLib/OracleReduction/Security/Basic.lean#L379) — The straightline knowledge-soundness game for one specified extractor. Unlike `knowledgeSoundness`,
- `def OracleVerifier.knowledgeSoundnessWith` [ArkLib/OracleReduction/Security/Basic.lean:577](../../../ArkLib/OracleReduction/Security/Basic.lean#L577) — Knowledge soundness of an oracle reduction is the same as for non-oracle reductions.
- `theorem Verifier.knowledgeSoundnessWithResources.knowledgeSoundnessWith` [ArkLib/OracleReduction/Security/Resources.lean:100](../../../ArkLib/OracleReduction/Security/Resources.lean#L100) — Forget the measured program, keeping the game for the same named extractor.
- `theorem OracleVerifier.knowledgeSoundnessWithResources.knowledgeSoundnessWith` [ArkLib/OracleReduction/Security/Resources.lean:157](../../../ArkLib/OracleReduction/Security/Resources.lean#L157) — Forget the measured program, keeping the game for the same named extractor.

### `oracleReduction_perfectCompleteness` (8 declarations, 6 files)

- `theorem DoNothing.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/Component/DoNothing.lean:103](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L103) — The `DoNothing` oracle reduction satisfies perfect completeness for any relation.
- `theorem GeneratorBatch.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:174](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L174) — Perfect completeness for every ambient oracle implementation and initial state.
- `theorem QuotientZeroTest.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:176](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L176) — Perfect completeness for every ambient oracle implementation and initial state.
- `theorem Sumcheck.Spec.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:505](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L505) — Perfect completeness of the full oracle sum-check protocol.
- `theorem Sumcheck.Spec.SingleRound.Simple.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:503](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L503) — Perfect completeness for the oracle reduction
- `theorem Sumcheck.Spec.SingleRound.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1180](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1180) — Completeness theorem for single-round of sum-check, obtained by transporting the completeness proof
- `theorem ToyProblem.Spec.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/ToyProblem/Spec/Completeness.lean:120](../../../ArkLib/ProofSystem/ToyProblem/Spec/Completeness.lean#L120) — **Honest completeness of the three-round toy protocol** (protocol-level form). The honest oracle red
- `theorem ToyProblem.SimplifiedIOR.oracleReduction_perfectCompleteness` [ArkLib/ProofSystem/ToyProblem/Spec/Completeness.lean:336](../../../ArkLib/ProofSystem/ToyProblem/Spec/Completeness.lean#L336) — **Perfect completeness of the simplified IOR** (protocol-level form). For every verifier challenge,

### `outputRelation` (8 declarations, 6 files)

- `def BatchedFri.Spec.BatchingRound.outputRelation` [ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean:103](../../../ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean#L103) — The batching output relation is exactly the initial FRI relation at the same radius.
- `def Fri.Spec.outputRelation` [ArkLib/ProofSystem/Fri/Spec/General.lean:46](../../../ArkLib/ProofSystem/Fri/Spec/General.lean#L46) — The final polynomial's evaluations are within distance `δ` of the final witness.
- `def Fri.Spec.FoldPhase.outputRelation` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:233](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L233) — The latest oracle word after non-final folding round `i` is within relative Hamming distance `δ` of
- `def Fri.Spec.FinalFoldPhase.outputRelation` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:430](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L430) — Proximity of the transmitted final polynomial's evaluations to the final witness. The witness type e
- `def Fri.Spec.QueryRound.outputRelation` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:652](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L652) — (no docstring)
- `def Spartan.Batching.outputRelation` [ArkLib/ProofSystem/Spartan/Batching/Relation.lean:45](../../../ArkLib/ProofSystem/Spartan/Batching/Relation.lean#L45) — The second virtual polynomial's Boolean sum equals the public claimed sum.
- `def Spartan.Evaluation.outputRelation` [ArkLib/ProofSystem/Spartan/Evaluation/Relation.lean:44](../../../ArkLib/ProofSystem/Spartan/Evaluation/Relation.lean#L44) — Each sent value is the evaluation of its original row-product polynomial.
- `def Sumcheck.Spec.SingleRound.Simple.outputRelation` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:224](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L224) — (no docstring)

### `bind` (7 declarations, 6 files)

- `theorem Interactive.Choreo.PerfectlyComplete.bind` [ArkLib/Interactive/Choreo/Completeness.lean:295](../../../ArkLib/Interactive/Choreo/Completeness.lean#L295) — **Perfect completeness of `bind`.** If `s₁` is perfectly complete from `relIn` to `relMid` and `s₂`
- `theorem Interactive.Choreo.CompleteOutside.bind` [ArkLib/Interactive/Choreo/CompletenessError.lean:244](../../../ArkLib/Interactive/Choreo/CompletenessError.lean#L244) — **Completeness outside bad events of a composition.** Suppose `s₁` is complete outside `bad₁` from `
- `def Interactive.Choreo.bind` [ArkLib/Interactive/Choreo/Composition.lean:116](../../../ArkLib/Interactive/Choreo/Composition.lean#L116) — **Sequential composition** where the second script does not depend on the path of the first: `s₁.bin
- `def Interactive.Choreo.VerifierComp.bind` [ArkLib/Interactive/Choreo/Context.lean:213](../../../ArkLib/Interactive/Choreo/Context.lean#L213) — Bind for `VerifierComp`, enabling standard `do` notation.
- `theorem Interactive.Legacy.DistEqFrom.bind` [ArkLib/Interactive/Legacy/Execution.lean:332](../../../ArkLib/Interactive/Legacy/Execution.lean#L332) — Binding programs that agree in distribution to continuations that agree pointwise gives programs tha
- `theorem Interactive.Legacy.RunEq.bind` [ArkLib/Interactive/Legacy/Execution.lean:1021](../../../ArkLib/Interactive/Legacy/Execution.lean#L1021) — `RunEq` is preserved by binding to continuations that satisfy `RunEq` pointwise.
- `theorem ProtocolSpec.OrderedChallenges.bind` [ArkLib/OracleReduction/Security/ChallengePresampling.lean:45](../../../ArkLib/OracleReduction/Security/ChallengePresampling.lean#L45) — Ordered computations compose on adjacent intervals.

### `batch` (6 declarations, 6 files)

- `abbrev GeneratorBatch.batch` [ArkLib/Data/Polynomial/GeneratorBatch.lean:193](../../../ArkLib/Data/Polynomial/GeneratorBatch.lean#L193) — The weighted sum `∑ i, w i • f i` of polynomials of degree less than `d`, computed with computable p
- `def Batching.batch` [ArkLib/ProofSystem/Batching/Knowledge.lean:386](../../../ArkLib/ProofSystem/Batching/Knowledge.lean#L386) — **Batching by powers with any output map.** The statement `s` claims the values `value s : Fin k → F
- `def Plonk.Batch.batch` [ArkLib/ProofSystem/Plonk/Batch/Data.lean:27](../../../ArkLib/ProofSystem/Plonk/Batch/Data.lean#L27) — Repackage the component's actual batch with the exact inclusive residual budget.
- `def Spartan.Batching.batch` [ArkLib/ProofSystem/Spartan/Batching/Relation.lean:41](../../../ArkLib/ProofSystem/Spartan/Batching/Relation.lean#L41) — Form the second sumcheck statement from the sampled coefficients.
- `def Spartan.batch` [ArkLib/ProofSystem/Spartan/RowValues.lean:161](../../../ArkLib/ProofSystem/Spartan/RowValues.lean#L161) — **Step 5 of Spartan: batching.** On the claim `(x, v)`, the verifier draws the coefficients `ρ : R1C
- `def Whir.ACFY24.batch` [ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean:175](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean#L175) — The linear combination with successive powers of the batching seed.

### `message` (6 declarations, 6 files)

- `def Interactive.Choreo.Mode.message` [ArkLib/Interactive/Choreo/Context.lean:622](../../../ArkLib/Interactive/Choreo/Context.lean#L622) — A public prover message of type `X`, followed by `rest`, as a protocol of mode `m`.
- `def Interactive.OracleProtocolSpec.message` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:95](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L95) — The prover sends a public message of type `X`, and the protocol continues as `rest x`.
- `def Interactive.ProtocolSpec.message` [ArkLib/Interactive/ProtocolSpec.lean:94](../../../ArkLib/Interactive/ProtocolSpec.lean#L94) — The prover sends a message of type `X`, and the protocol continues as `rest x`.
- `abbrev Interactive.BadEventTree.message` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:126](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L126) — A public prover message of an oracle protocol (`OraclePoly`, `oracleRoles`).
- `abbrev Interactive.RBRKnowledgeTree.message` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:211](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L211) — Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`).
- `abbrev Interactive.RBRSoundnessTree.message` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:213](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L213) — Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`).

### `oracleVerifier_materializeOutput` (6 declarations, 6 files)

- `theorem CheckClaim.oracleVerifier_materializeOutput` [ArkLib/ProofSystem/Component/CheckClaim.lean:200](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L200) — (no docstring)
- `theorem RandomQuery.oracleVerifier_materializeOutput` [ArkLib/ProofSystem/Component/RandomQuery.lean:94](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L94) — (no docstring)
- `theorem SendChallenge.oracleVerifier_materializeOutput` [ArkLib/ProofSystem/Component/SendChallenge.lean:92](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L92) — (no docstring)
- `theorem SendClaim.oracleVerifier_materializeOutput` [ArkLib/ProofSystem/Component/SendClaim.lean:135](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L135) — (no docstring)
- `theorem SendSingleWitness.oracleVerifier_materializeOutput` [ArkLib/ProofSystem/Component/SendWitness.lean:420](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L420) — (no docstring)
- `theorem Sumcheck.Spec.oracleVerifier_materializeOutput` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:423](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L423) — Sum-check retains its original input polynomial as its output oracle.

### `lift` (10 declarations, 5 files)

- `def Interactive.OracleVerifier.Accepts.lift` [ArkLib/Interactive/Oracle/Accepts.lean:180](../../../ArkLib/Interactive/Oracle/Accepts.lean#L180) — What a lifted verifier accepts: the lens's lift of the statement that the inner verifier accepts on
- `def Interactive.PartialTranscript.SentOracleMessageIndex.lift` [ArkLib/Interactive/Oracle/SentOracles.lean:202](../../../ArkLib/Interactive/Oracle/SentOracles.lean#L202) — Include the oracle messages sent in the shorter partial transcript among those sent in the longer on
- `abbrev Interactive.StageChain.Composed.lift` [ArkLib/Interactive/StageChain/Composed.lean:189](../../../ArkLib/Interactive/StageChain/Composed.lean#L189) — **Lifting.** A composed chain, treated as one stage and lifted through an oracle statement lens with
- `def Statement.Lens.lift` [ArkLib/OracleReduction/LiftContext/Lens.lean:57](../../../ArkLib/OracleReduction/LiftContext/Lens.lean#L57) — Transport output statements from the inner context to the outer context, additionally relying on the
- `def OracleStatement.Lens.lift` [ArkLib/OracleReduction/LiftContext/Lens.lean:99](../../../ArkLib/OracleReduction/LiftContext/Lens.lean#L99) — Transport output statements from the inner context to the outer context, additionally relying on the
- `def Witness.Lens.lift` [ArkLib/OracleReduction/LiftContext/Lens.lean:215](../../../ArkLib/OracleReduction/LiftContext/Lens.lean#L215) — Transport output witness from the inner context to the outer context, additionally relying on the in
- `def Context.Lens.lift` [ArkLib/OracleReduction/LiftContext/Lens.lean:241](../../../ArkLib/OracleReduction/LiftContext/Lens.lean#L241) — Lifting of the context.
- `def OracleContext.Lens.lift` [ArkLib/OracleReduction/LiftContext/Lens.lean:279](../../../ArkLib/OracleReduction/LiftContext/Lens.lean#L279) — Lifting of the context.
- `def Witness.InvLens.lift` [ArkLib/OracleReduction/LiftContext/Lens.lean:365](../../../ArkLib/OracleReduction/LiftContext/Lens.lean#L365) — Lifting of the witness.
- `theorem ProtocolSpec.OrderedChallenges.lift` [ArkLib/OracleReduction/Security/ChallengePresampling.lean:70](../../../ArkLib/OracleReduction/Security/ChallengePresampling.lean#L70) — Lifting ambient queries adds no challenge calls.

### `completeness` (8 declarations, 5 files)

- `theorem Interactive.Choreo.PerfectlyComplete.completeness` [ArkLib/Interactive/Choreo/Completeness.lean:265](../../../ArkLib/Interactive/Choreo/Completeness.lean#L265) — **Perfect completeness gives completeness of the oracle reduction.** A perfectly complete oracle scr
- `theorem Interactive.Choreo.CompleteOutside.completeness` [ArkLib/Interactive/Choreo/CompletenessError.lean:200](../../../ArkLib/Interactive/Choreo/CompletenessError.lean#L200) — **Completeness from bounded bad events.** Suppose `s` is complete outside the bad events `bad`, and
- `def Interactive.completeness` [ArkLib/Interactive/Security/Completeness.lean:79](../../../ArkLib/Interactive/Security/Completeness.lean#L79) — Completeness bounds the success probability of the honest run below by `1 - ε`. For every pair `(stm
- `theorem Interactive.StageChain.Provers.completeness` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:275](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L275) — **Chain completeness.** If the provers are complete with error `ε`, the chain reduction is complete
- `def Reduction.completeness` [ArkLib/OracleReduction/Security/Basic.lean:88](../../../ArkLib/OracleReduction/Security/Basic.lean#L88) — A reduction satisfies **completeness** with regards to: - an initialization function `init : ProbCom
- `def OracleReduction.completeness` [ArkLib/OracleReduction/Security/Basic.lean:548](../../../ArkLib/OracleReduction/Security/Basic.lean#L548) — Completeness of an oracle reduction is the same as for non-oracle reductions.
- `def Proof.completeness` [ArkLib/OracleReduction/Security/Basic.lean:635](../../../ArkLib/OracleReduction/Security/Basic.lean#L635) — (no docstring)
- `def OracleProof.completeness` [ArkLib/OracleReduction/Security/Basic.lean:678](../../../ArkLib/OracleReduction/Security/Basic.lean#L678) — Completeness of an oracle reduction is the same as for non-oracle reductions.

### `rbrKnowledgeSoundnessWith` (6 declarations, 5 files)

- `def Verifier.rbrKnowledgeSoundnessWith` [ArkLib/OracleReduction/Security/RoundByRound.lean:509](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L509) — `rbrKnowledgeSoundness` for one exact intermediate-witness family, extractor, and knowledge state fu
- `def OracleVerifier.rbrKnowledgeSoundnessWith` [ArkLib/OracleReduction/Security/RoundByRound.lean:615](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L615) — Extractor-specific round-by-round knowledge soundness (`Verifier.rbrKnowledgeSoundnessWith`) of an o
- `theorem SendSingleWitness.Adapter.rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/Component/SendWitness.lean:333](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L333) — With no verifier challenges, the fixed-prefix knowledge error is zero.
- `theorem RingSwitching.Packing.Head.rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:477](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L477) — Functional compatibility implies round-by-round knowledge soundness for the concrete extractor and k
- `theorem RingSwitching.Packing.ProductSumcheck.Round.rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:110](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L110) — Round-by-round knowledge soundness at every fixed transcript prefix, with the round extractor.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:232](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L232) — Exact round-by-round knowledge soundness with no challenge error, including when m is zero.

### `reduction_perfectCompleteness` (6 declarations, 5 files)

- `theorem CoordinateWise.CommittedScalar.reduction_perfectCompleteness` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:413](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L413) — **Perfect completeness of a committed scalar phase**, at error exactly `0`. The two hypotheses are p
- `theorem DoNothing.reduction_perfectCompleteness` [ArkLib/ProofSystem/Component/DoNothing.lean:57](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L57) — The `DoNothing` reduction satisfies perfect completeness for any relation.
- `theorem RingSwitching.Lift.reduction_perfectCompleteness` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:312](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L312) — **Perfect completeness at the plain linear relation `relLin`.** The specialization of `reduction_per
- `theorem Sumcheck.Spec.reduction_perfectCompleteness` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:494](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L494) — Perfect completeness for the (full) sum-check protocol
- `theorem Sumcheck.Spec.SingleRound.Simple.reduction_perfectCompleteness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:472](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L472) — Perfect completeness for the (non-oracle) reduction
- `theorem Sumcheck.Spec.SingleRound.reduction_perfectCompleteness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1154](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1154) — (no docstring)

### `verifier_rbrKnowledgeSoundness` (6 declarations, 5 files)

- `theorem Binius.FRIBinius.RingSwitch.verifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:160](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L160) — The frontend is round-by-round knowledge sound for first-oracle compatibility.
- `theorem CheckClaim.verifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/CheckClaim.lean:148](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L148) — The `CheckClaim` reduction satisfies perfect round-by-round knowledge soundness.
- `theorem DoNothing.verifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/DoNothing.lean:63](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L63) — The `DoNothing` verifier is perfectly round-by-round knowledge sound.
- `theorem ReduceClaim.verifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/ReduceClaim.lean:176](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L176) — The `ReduceClaim` oracle reduction satisfies perfect round-by-round knowledge soundness. Note that s
- `theorem Sumcheck.Spec.SingleRound.Simple.verifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:578](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L578) — At every fixed prefix, a false sum becomes valid with probability at most `deg / \|R\|`.
- `theorem Sumcheck.Spec.SingleRound.verifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1165](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1165) — Round-by-round knowledge soundness for the lifted round verifier.

### `Opening` (5 declarations, 5 files)

- `structure Commitment.Opening` [ArkLib/Commitments/Functional/Basic.lean:62](../../../ArkLib/Commitments/Functional/Basic.lean#L62) — The opening protocol used to prove a claimed oracle response for committed data.
- `structure ArkLib.Lattices.Ajtai.InnerOuter.Opening` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean:118](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean#L118) — A Hachi/Greyhound *weak opening* `(sᵢ, t̂ᵢ, cᵢ)ᵢ`: the decomposition data `(sᵢ, t̂ᵢ)` (`Decomp`) ext
- `abbrev KZG.FunctionBinding.Opening` [ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean:73](../../../ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean#L73) — An opening `(q, r, π)`: a point, a claimed value and an opening proof.
- `abbrev FunctionalCommitment.JointBinding.Opening` [ArkLib/Commitments/FunctionalCommitment/JointBinding.lean:80](../../../ArkLib/Commitments/FunctionalCommitment/JointBinding.lean#L80) — Each completed opening records the claim and its protocol transcript.
- `abbrev ArkLib.Lattices.Ajtai.Simple.Opening` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean:47](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean#L47) — The simple Ajtai commitment has no auxiliary opening data.

### `Verifier` (5 declarations, 5 files)

- `abbrev Interactive.NARG.Verifier` [ArkLib/Interactive/NonInteractive/Basic.lean:121](../../../ArkLib/Interactive/NonInteractive/Basic.lean#L121) — A non-interactive verifier over `ambient`. It reads one proof and outputs a statement of type `StmtO
- `structure Interactive.Verifier` [ArkLib/Interactive/Verifier.lean:41](../../../ArkLib/Interactive/Verifier.lean#L41) — A verifier of the plain protocol `protocol`. It makes one decision, after the interaction: on the in
- `abbrev NARG.Verifier` [ArkLib/NonInteractiveArgument/NARG.lean:123](../../../ArkLib/NonInteractiveArgument/NARG.lean#L123) — A NARG verifier reads a statement and a NARG string, queries the public oracles, and either rejects
- `structure Verifier` [ArkLib/OracleReduction/Basic.lean:257](../../../ArkLib/OracleReduction/Basic.lean#L257) — A verifier of an interactive protocol is a function that takes in the input statement and the transc
- `abbrev IP.Verifier` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:1168](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L1168) — An ordinary public-coin verifier's statement and full transcript determine its final decision. Both

### `Witness` (5 declarations, 5 files)

- `def BatchedFri.Spec.Witness` [ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean:60](../../../ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean#L60) — The Batched FRI protocol has as witness for each batched polynomial that is supposed to correspond t
- `structure Binius.BinaryBasefold.Witness` [ArkLib/ProofSystem/Binius/BinaryBasefold/Basic.lean:120](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Basic.lean#L120) — A multilinear source, its degree-two partial sum-check polynomial, and its folded codeword at the cu
- `def R1CS.Witness` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:55](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L55) — (no docstring)
- `def Fri.Spec.Witness` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:106](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L106) — A computational polynomial witness with the degree bound of stage `i`.
- `def ToyProblem.Spec.Witness` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:189](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L189) — Honest witness: the underlying messages `M₁, M₂ : Fin k → F` whose encodings are the oracle codeword

### `commit` (5 declarations, 5 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.commit` [ArkLib/Commitments/Functional/Hachi/Commitment.lean:113](../../../ArkLib/Commitments/Functional/Hachi/Commitment.lean#L113) — **The honest Hachi commitment**, at the paper's balanced base-`b` digits. Reshape `p` into its `2^r
- `def KZG.commit` [ArkLib/Commitments/Functional/KZG/Basic.lean:96](../../../ArkLib/Commitments/Functional/KZG/Basic.lean#L96) — Commit to the coefficient vector `c`: `∑ i, c i • ck i`.
- `def ArkLib.Lattices.Ajtai.Simple.commit` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean:42](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean#L42) — Deterministically commit by multiplying the public matrix by the message vector.
- `def SimpleRO.commit` [ArkLib/Commitments/Ordinary/SimpleRO.lean:50](../../../ArkLib/Commitments/Ordinary/SimpleRO.lean#L50) — Commit to message `v` under the random oracle `ro` and randomness `r` by hashing `(v, r)`.
- `def Whir.commit` [ArkLib/ProofSystem/Whir/Stage/Commit.lean:92](../../../ArkLib/ProofSystem/Whir/Stage/Commit.lean#L92) — **The commit stage.** The prover sends the interleaved word `C'.interleavedWord k' m` of its message

### `eval` (5 declarations, 5 files)

- `def FiniteDomainQuotient.eval` [ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:170](../../../ArkLib/Data/Polynomial/FiniteDomainQuotient.lean#L170) — Horner evaluation of a bounded polynomial.
- `def Interactive.Choreo.eval` [ArkLib/Interactive/Choreo/Basic.lean:310](../../../ArkLib/Interactive/Choreo/Basic.lean#L310) — Pure computable evaluation of checks, output statement, and output oracle data on a full transcript.
- `def Interactive.Choreo.VerifierComp.eval` [ArkLib/Interactive/Choreo/Context.lean:272](../../../ArkLib/Interactive/Choreo/Context.lean#L272) — **The pure interpreter.** `prog.eval d` answers each query of `prog` from the concrete oracle data `
- `def Interactive.Choreo.Public.eval` [ArkLib/Interactive/Choreo/Public.lean:185](../../../ArkLib/Interactive/Choreo/Public.lean#L185) — **Evaluation of a public script on a full transcript.** Given the concrete data `d : c.bundle.Data`
- `def Plonk.Gate.eval` [ArkLib/ProofSystem/ConstraintSystem/Plonk.lean:58](../../../ArkLib/ProofSystem/ConstraintSystem/Plonk.lean#L58) — Evaluate a gate on a given input vector.

### `extractor` (5 declarations, 5 files)

- `def NARGSerialization.extractor` [ArkLib/NonInteractiveArgument/Serialization/Legacy.lean:46](../../../ArkLib/NonInteractiveArgument/Serialization/Legacy.lean#L46) — Parsing before extraction preserves oracle permissions; malformed inputs return no witness.
- `def ReduceClaim.extractor` [ArkLib/ProofSystem/Component/ReduceClaim.lean:133](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L133) — The round-by-round extractor for the `ReduceClaim` (oracle) reduction. Requires a mapping `mapWitInv
- `def RingSwitching.Packing.Head.extractor` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:317](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L317) — Read back the original source through both the packing and layout equivalences.
- `def RingSwitching.Packing.ProductSumcheck.Round.extractor` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:78](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L78) — No witness replacement is needed at a sumcheck message or at the output.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.extractor` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:204](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L204) — The terminal extractor preserves the original packed polynomial.

### `honestMessage` (5 declarations, 5 files)

- `def BitZ.honestMessage` [ArkLib/Commitments/Functional/BitZ/Round1.lean:72](../../../ArkLib/Commitments/Functional/BitZ/Round1.lean#L72) — The tensor polynomial `⟨a ⊗ b, f⟩ = ∑ₚ a(p₁) * b(p₂) * f(p)` that an honest prover sends as its firs
- `def ArkLib.Lattices.Hachi.TraceHead.honestMessage` [ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean:133](../../../ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean#L133) — Evaluate the ring polynomial extracted from the weak opening at the retained point.
- `def Binius.BinaryBasefold.honestMessage` [ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean:353](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean#L353) — **The honest round polynomial** `hᵢ(X) = ∑_{w ∈ B_{ℓ-i-1}} h(r'₀, …, r'_{i-1}, X, w)` of [DP24], Con
- `def RingSwitching.Packing.ProductSumcheck.Round.honestMessage` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:43](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L43) — The honest message is the exact remaining product sum as a polynomial in the next variable.
- `def Sumcheck.WeightedSummand.honestMessage` [ArkLib/ProofSystem/Sumcheck/Weighted.lean:266](../../../ArkLib/ProofSystem/Sumcheck/Weighted.lean#L266) — **The honest round message** on the statement `x` with oracle data `o`: `h(X) = ∑ y, (∏ j, S.weight

### `oracle` (5 declarations, 5 files)

- `def KZG.AGM.oracle` [ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean:63](../../../ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean#L63) — Coins are forwarded to `unifSpec`; no group elements are returned.
- `def Interactive.OracleProtocolSpec.oracle` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:101](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L101) — The prover sends an oracle message of type `X` with query interface `I`, and the protocol continues
- `abbrev Interactive.BadEventTree.oracle` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:132](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L132) — An oracle message of an oracle protocol (`OraclePoly`, `oracleRoles`).
- `abbrev Interactive.RBRKnowledgeTree.oracle` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:240](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L240) — Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`).
- `abbrev Interactive.RBRSoundnessTree.oracle` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:237](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L237) — Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`).

### `oracleReduction_completeness` (5 declarations, 5 files)

- `theorem CheckClaim.oracleReduction_completeness` [ArkLib/ProofSystem/Component/CheckClaim.lean:259](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L259) — **Perfect completeness of the pure pass-through `CheckClaim` oracle reduction.** Because the verifie
- `theorem RandomEvaluation.oracleReduction_completeness` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:90](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L90) — Perfect completeness: the zero polynomial vanishes everywhere.
- `theorem RandomQuery.oracleReduction_completeness` [ArkLib/ProofSystem/Component/RandomQuery.lean:134](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L134) — The random-query reduction is perfectly complete: equal values agree at every query.
- `theorem ReduceClaim.oracleReduction_completeness` [ArkLib/ProofSystem/Component/ReduceClaim.lean:281](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L281) — The `ReduceClaim` oracle reduction satisfies perfect completeness for any relation. Proof strategy m
- `theorem SendSingleWitness.oracleReduction_completeness` [ArkLib/ProofSystem/Component/SendWitness.lean:494](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L494) — The `SendSingleWitness` oracle reduction satisfies perfect completeness.

### `oracleVerifier_rbrKnowledgeSoundnessWith` (5 declarations, 5 files)

- `theorem GeneratorBatch.oracleVerifier_rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:222](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L222) — A zero-evading generator hides each fixed false family with probability at most `ε`.
- `theorem QuotientZeroTest.oracleVerifier_rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:206](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L206) — At every fixed prefix, a false domain-vanishing claim passes with probability at most `d / \|F\|`. The
- `theorem RandomEvaluation.oracleVerifier_rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:133](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L133) — Fixed-prefix knowledge soundness, with error `d / \|F\|` when every polynomial has total degree at mos
- `theorem RandomQuery.oracleVerifier_rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/Component/RandomQuery.lean:182](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L182) — Fixed-prefix knowledge soundness for the named extractor and knowledge state, with error `ε` when ev
- `theorem ReduceClaim.oracleVerifier_rbrKnowledgeSoundnessWith` [ArkLib/ProofSystem/Component/ReduceClaim.lean:355](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L355) — The `ReduceClaim` oracle verifier is round-by-round knowledge sound at the extractor `extractor mapW

### `oracleVerifier_toVerifier_run` (5 declarations, 5 files)

- `theorem CheckClaim.oracleVerifier_toVerifier_run` [ArkLib/ProofSystem/Component/CheckClaim.lean:223](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L223) — The pure pass-through oracle verifier's underlying non-oracle verifier returns the combined input st
- `theorem ReduceClaim.oracleVerifier_toVerifier_run` [ArkLib/ProofSystem/Component/ReduceClaim.lean:376](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L376) — The `ReduceClaim` oracle verifier's underlying non-oracle verifier deterministically returns the map
- `theorem SendChallenge.oracleVerifier_toVerifier_run` [ArkLib/ProofSystem/Component/SendChallenge.lean:119](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L119) — The pure verifier's underlying non-oracle verifier returns the statement together with the sampled c
- `theorem SendClaim.oracleVerifier_toVerifier_run` [ArkLib/ProofSystem/Component/SendClaim.lean:153](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L153) — The pure pass-through oracle verifier's underlying non-oracle verifier returns the statement togethe
- `theorem SendSingleWitness.oracleVerifier_toVerifier_run` [ArkLib/ProofSystem/Component/SendWitness.lean:468](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L468) — (no docstring)

### `rbrError` (5 declarations, 5 files)

- `def RingSwitching.Packing.Head.rbrError` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:452](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L452) — The single fresh challenge incurs exactly the strategy's separation bound.
- `def RingSwitching.Packing.ProductSumcheck.rbrError` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Knowledge.lean:55](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Knowledge.lean#L55) — The scalar challenges retain their component error; the terminal contributes none.
- `def RingSwitching.Packing.ProductSumcheck.Round.rbrError` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:105](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L105) — The scalar challenge carries the degree-two collision bound.
- `def RingSwitching.Packing.RingSwitch.rbrError` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:142](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L142) — The error function on appended challenge indices, with no terminal loss.
- `abbrev RingSwitching.Packing.TensorPrefix.rbrError` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:281](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L281) — The shared strategy assigns the original batching loss to the carrier wire.

### `reduction_completeness` (5 declarations, 5 files)

- `theorem CheckClaim.reduction_completeness` [ArkLib/ProofSystem/Component/CheckClaim.lean:92](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L92) — The `CheckClaim` reduction satisfies perfect completeness with respect to the predicate as the input
- `theorem NoInteraction.reduction_completeness` [ArkLib/ProofSystem/Component/NoInteraction.lean:77](../../../ArkLib/ProofSystem/Component/NoInteraction.lean#L77) — (no docstring)
- `theorem ReduceClaim.reduction_completeness` [ArkLib/ProofSystem/Component/ReduceClaim.lean:125](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L125) — The `ReduceClaim` reduction satisfies perfect completeness for any relation. The `↔` form of `reduct
- `theorem SendWitness.reduction_completeness` [ArkLib/ProofSystem/Component/SendWitness.lean:112](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L112) — The `SendWitness` reduction satisfies perfect completeness.
- `theorem Fri.Spec.reduction_completeness` [ArkLib/ProofSystem/Fri/Spec/Completeness.lean:156](../../../ArkLib/ProofSystem/Fri/Spec/Completeness.lean#L156) — The complete reduction accepts noisy inputs with the clipped first-fold completeness error, and its

### `Adversary` (5 declarations, 4 files)

- `abbrev ArkLib.Lattices.Ajtai.InnerOuter.WeakBinding.Adversary` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Security.lean:111](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Security.lean#L111) — A weak-binding adversary outputs two weak openings for the same commitment.
- `abbrev KZG.AGM.Adversary` [ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean:50](../../../ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean#L50) — An algebraic KZG adversary: a `GroupModel.Interaction.Adversary` over the two source groups whose on
- `abbrev KZG.Generic.Adversary` [ArkLib/Commitments/Functional/KZG/Generic/Adversary.lean:48](../../../ArkLib/Commitments/Functional/KZG/Generic/Adversary.lean#L48) — A KZG handle program has no game requests.
- `abbrev ArkLib.Lattices.SIS.Adversary` [ArkLib/Data/Lattices/ModuleSIS.lean:61](../../../ArkLib/Data/Lattices/ModuleSIS.lean#L61) — A search adversary for a SIS-style problem.
- `abbrev ArkLib.Lattices.ModuleSIS.Adversary` [ArkLib/Data/Lattices/ModuleSIS.lean:104](../../../ArkLib/Data/Lattices/ModuleSIS.lean#L104) — A Module-SIS adversary.

### `equiv` (5 declarations, 4 files)

- `def Interactive.Readable.OracleTranscript.equiv` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:232](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L232) — The readable full transcripts are the library's full transcripts.
- `def Interactive.Readable.ViewTranscript.equiv` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:284](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L284) — The readable views are the library's views.
- `def Interactive.Readable.OracleReduction.equiv` [ArkLib/Interactive/Oracle/Reduction.lean:159](../../../ArkLib/Interactive/Oracle/Reduction.lean#L159) — The readable oracle reductions are the library's oracle reductions.
- `def Interactive.Readable.Transcript.equiv` [ArkLib/Interactive/ProtocolSpec.lean:190](../../../ArkLib/Interactive/ProtocolSpec.lean#L190) — The readable transcripts are the library's transcripts.
- `def Interactive.Readable.Reduction.equiv` [ArkLib/Interactive/Reduction.lean:113](../../../ArkLib/Interactive/Reduction.lean#L113) — The readable reductions are the library's reductions.

### `interpolate` (5 declarations, 4 files)

- `def ReedSolomon.interpolate` [ArkLib/Data/CodingTheory/ReedSolomon.lean:617](../../../ArkLib/Data/CodingTheory/ReedSolomon.lean#L617) — The linear map that maps a codeword `f : ι → F` to a degree < \|ι\| polynomial p, such that `p(x) = f(
- `def Matrix.ReadOnce.interpolate` [ArkLib/Data/Matrix/ReadOnce.lean:51](../../../ArkLib/Data/Matrix/ReadOnce.lean#L51) — The affine interpolation of a two-branch matrix layer.
- `def EvaluationDomain.interpolate` [ArkLib/Data/Polynomial/EvaluationDomain.lean:134](../../../ArkLib/Data/Polynomial/EvaluationDomain.lean#L134) — The unique polynomial of degree less than `n` that takes the value `v i` at the node of each row `i`
- `def EvaluationDomain.Computable.interpolate` [ArkLib/Data/Polynomial/EvaluationDomain.lean:263](../../../ArkLib/Data/Polynomial/EvaluationDomain.lean#L263) — The interpolant of a table of node values, computed with CompPoly's coefficient arrays.
- `def CompPoly.Arithmetic.interpolate` [ArkLib/ToCompPoly/Univariate/ArithmeticInterpolation.lean:72](../../../ArkLib/ToCompPoly/Univariate/ArithmeticInterpolation.lean#L72) — Interpolate explicit cached nodes and values in their finite index order.

### `path` (5 declarations, 4 files)

- `def MerkleTree.path` [ArkLib/Data/Hash/MerkleLevels.lean:111](../../../ArkLib/Data/Hash/MerkleLevels.lean#L111) — The authentication path of leaf `i` of `2 ^ k` leaves: the sibling digests from the leaf level up to
- `def Interactive.Readable.OracleTranscript.path` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:241](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L241) — The path of the protocol spec of a readable full transcript: the prover's public messages.
- `def Interactive.Readable.ViewTranscript.path` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:293](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L293) — The path of the protocol spec of a readable view: the prover's public messages.
- `def Interactive.Readable.Transcript.path` [ArkLib/Interactive/ProtocolSpec.lean:200](../../../ArkLib/Interactive/ProtocolSpec.lean#L200) — The path of the protocol spec of a readable transcript: the prover's messages, without the challenge
- `def Interactive.Generic.Transcript.path` [ArkLib/Interactive/Transcript.lean:94](../../../ArkLib/Interactive/Transcript.lean#L94) — The path of the protocol spec of a transcript: the branch of the protocol tree that the run followed

### `Accepts` (4 declarations, 4 files)

- `def ReedSolomon.ListDecoding.Accepts` [ArkLib/Data/CodingTheory/ReedSolomon/ListSpecification.lean:45](../../../ArkLib/Data/CodingTheory/ReedSolomon/ListSpecification.lean#L45) — The Reed–Solomon acceptance predicate at an absolute agreement threshold.
- `structure Interactive.OracleVerifier.Accepts` [ArkLib/Interactive/Oracle/Accepts.lean:131](../../../ArkLib/Interactive/Oracle/Accepts.lean#L131) — **What a verifier accepts.** The accepted statement `out` as a function of the input statement, the
- `def Fri.FoldTrace.Accepts` [ArkLib/ProofSystem/Fri/QuerySoundness.lean:93](../../../ArkLib/ProofSystem/Fri/QuerySoundness.lean#L93) — Acceptance of a fixed query vector, including the final code-membership check.
- `def ToyProblem.Spec.Accepts` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:250](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L250) — The decision predicate, factored out so completeness proofs and the verifier object share the same s

### `Message` (4 declarations, 4 files)

- `abbrev ArkLib.Lattices.Ajtai.InnerOuter.Message` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean:142](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean#L142) — Messages: block vectors over the message row space.
- `abbrev ArkLib.Lattices.Ajtai.Simple.Message` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean:36](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean#L36) — Messages: column vectors over `Rq Φ`.
- `def ProtocolSpec.Message` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:80](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L80) — The type of the `i`-th message in a protocol specification. This does not distinguish between messag
- `abbrev Sumcheck.Impl.Representation.Message` [ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean:52](../../../ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean#L52) — A bounded computable univariate polynomial, including the zero polynomial.

### `Prover` (4 declarations, 4 files)

- `def Interactive.Readable.Prover` [ArkLib/Interactive/Prover.lean:128](../../../ArkLib/Interactive/Prover.lean#L128) — The prover of a plain protocol, by recursion on the protocol. After the readable transcript `tr` (`R
- `abbrev Interactive.Prover` [ArkLib/Interactive/Reduction.lean:55](../../../ArkLib/Interactive/Reduction.lean#L55) — An honest prover of the plain protocol `protocol`. On an input statement and a witness it plays the
- `abbrev NARG.Prover` [ArkLib/NonInteractiveArgument/NARG.lean:117](../../../ArkLib/NonInteractiveArgument/NARG.lean#L117) — A malicious NARG prover chooses a statement and NARG string and has private coins.
- `structure Prover` [ArkLib/OracleReduction/Basic.lean:232](../../../ArkLib/OracleReduction/Basic.lean#L232) — The type of honest provers for an interactive reduction with `n` messages. This consists of: - `PrvS

### `Source` (4 declarations, 4 files)

- `abbrev Interactive.DuplexSponge.D2SQuery.Source` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean:67](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean#L67) — Source verifier messages and private coins of the oracle wrapper.
- `abbrev Interactive.DuplexSponge.EagerTable.Source` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/EagerTable.lean:76](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/EagerTable.lean#L76) — (no docstring)
- `abbrev Interactive.DuplexSponge.LazyTable.Source` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean:81](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean#L81) — (no docstring)
- `abbrev Interactive.DuplexSponge.ProgrammingRoute.Source` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean:40](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean#L40) — The shared generic source has bidirectional normal and forward programming queries.

### `child` (4 declarations, 4 files)

- `def Interactive.DuplexSponge.Codec.child` [ArkLib/Interactive/FiatShamir/DuplexSponge/Codec.lean:66](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Codec.lean#L66) — Restrict a codec to the subtree selected by one protocol branch.
- `def Interactive.KnowledgeStateFunction.MeasuredStages.child` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:361](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L361) — The stage programs of `F.child x`: the step and leaf programs of `F` below the move `x`, and the roo
- `def Interactive.StateFunction.child` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:244](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L244) — Restrict a `StateFunction` on `.liftBind a cont` to the subtree after move `x`. Its input language i
- `def Interactive.KnowledgeStateFunction.child` [ArkLib/Interactive/Security/RoundByRound/Extraction.lean:346](../../../ArkLib/Interactive/Security/RoundByRound/Extraction.lean#L346) — The state function below a first move. Its input witnesses are the witnesses after that move, and `e

### `combine` (4 declarations, 4 files)

- `def Combine.combine` [ArkLib/ProofSystem/Stir/Combine.lean:58](../../../ArkLib/ProofSystem/Stir/Combine.lean#L58) — Definition 4.11.1: `Combine(d*, r, (f_0, d_0), …, (f_{m-1}, d_{m-1}))(x)` is `sum_{i < m} r_i * f_i(
- `def Whir.BatchSchedule.combine` [ArkLib/ProofSystem/Whir/BatchSchedule.lean:102](../../../ArkLib/ProofSystem/Whir/BatchSchedule.lean#L102) — The combined error `∑ i, coeffs ρ i * v i` of the error vector `v` under the seed `ρ`.
- `def Whir.LinearClaim.combine` [ArkLib/ProofSystem/Whir/Claim.lean:73](../../../ArkLib/ProofSystem/Whir/Claim.lean#L73) — The combination of the claims `cls` with coefficients `γ`: the weight is `∑ i, γ i • (cls i).weight`
- `def CompPoly.GaussJordan.combine` [ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean:114](../../../ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean#L114) — (no docstring)

### `cons` (4 declarations, 4 files)

- `def Interactive.QueriesAt.cons` [ArkLib/Interactive/Oracle/QueriesByMove.lean:98](../../../ArkLib/Interactive/Oracle/QueriesByMove.lean#L98) — Turn an entry of the child protocol reached by the move `x` into an entry of the parent protocol, by
- `def Interactive.StageChain.Composed.cons` [ArkLib/Interactive/StageChain/Composed.lean:147](../../../ArkLib/Interactive/StageChain/Composed.lean#L147) — **A first stage, then a composed chain at each of its paths.** The first stage is a verifier with wh
- `def Interactive.PartialTranscript.cons` [ArkLib/Interactive/Transcript.lean:172](../../../ArkLib/Interactive/Transcript.lean#L172) — The partial transcript that starts with move `x` and continues with the partial transcript `tail` of
- `abbrev ProtocolSpec.cons` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:29](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L29) — Adding a round with direction `dir` and type `Message` to the beginning of a `ProtocolSpec`

### `disagreementSet` (4 declarations, 4 files)

- `def BlockRelDistance.disagreementSet` [ArkLib/Data/CodingTheory/Basic/BlockRelDistance.lean:46](../../../ArkLib/Data/CodingTheory/Basic/BlockRelDistance.lean#L46) — Let C be a smooth ReedSolomon code `C = RS[F, ι^(2ⁱ), φ', m]` and `f,g : ι^(2ⁱ) → F`, then the (i,k)
- `def disagreementSet` [ArkLib/Data/CodingTheory/ProximityGap/DG25/MainResults.lean:60](../../../ArkLib/Data/CodingTheory/ProximityGap/DG25/MainResults.lean#L60) — The set D = Δ^{2m}(U, V), columns where U₀≠V₀ or U₁≠V₁.
- `def Binius.BinaryBasefold.disagreementSet` [ArkLib/ProofSystem/Binius/BinaryBasefold/Code.lean:168](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Code.lean#L168) — Disagreement set Δ : The set of points where two functions disagree. For functions f^(i) and g^(i),
- `def Quotienting.disagreementSet` [ArkLib/ProofSystem/Stir/Quotienting.lean:142](../../../ArkLib/ProofSystem/Stir/Quotienting.lean#L142) — We define the set disagreementSet(f,ι,S,Ans) as the set of all points `x ∈ ι` whose evaluation point

### `draw` (4 declarations, 4 files)

- `def Interactive.Choreo.UniformChallenges.draw` [ArkLib/Interactive/Choreo/Draw.lean:107](../../../ArkLib/Interactive/Choreo/Draw.lean#L107) — **The uniform sampler** of a protocol whose challenges are uniform: the challenge of type `C` at eac
- `def Interactive.Legacy.Layout.draw` [ArkLib/Interactive/Legacy/Prover.lean:112](../../../ArkLib/Interactive/Legacy/Prover.lean#L112) — Draw at a challenge node from a source of legacy challenges, indexed by legacy round.
- `def Interactive.StageChain.draw` [ArkLib/Interactive/StageChain.lean:307](../../../ArkLib/Interactive/StageChain.lean#L307) — The composed challenge implementation, which combines the stages' draws along the path of the earlie
- `def Sumcheck.draw` [ArkLib/ProofSystem/Sumcheck/Basic.lean:109](../../../ArkLib/ProofSystem/Sumcheck/Basic.lean#L109) — The uniform challenge sampler of `roundProtocolSpec`: the one challenge, after the round message, is

### `empty` (4 declarations, 4 files)

- `def Interactive.PartialTranscript.empty` [ArkLib/Interactive/Transcript.lean:168](../../../ArkLib/Interactive/Transcript.lean#L168) — The empty partial transcript, with no moves made yet.
- `def ProtocolSpec.empty` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:46](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L46) — The empty protocol specification, with no messages or challenges, written as `!p[]`.
- `def Interactive.OracleBundle.empty` [ArkLib/Relation/OracleBundle.lean:78](../../../ArkLib/Relation/OracleBundle.lean#L78) — The empty bundle: no queries, and `Unit` data.
- `def DuplexSpongeFS.DSTraceStorage.ListBacked.empty` [ArkLib/Security/DuplexSponge/Trace.lean:771](../../../ArkLib/Security/DuplexSponge/Trace.lean#L771) — The table with no entries.

### `instOutputIsPureOracle` (4 declarations, 4 files)

- `instance CheckClaim.instOutputIsPureOracle` [ArkLib/ProofSystem/Component/CheckClaim.lean:174](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L174) — The `CheckClaim` oracle prover has pure output: it forwards the statement and oracle statements with
- `instance DoNothing.instOutputIsPureOracle` [ArkLib/ProofSystem/Component/DoNothing.lean:78](../../../ArkLib/ProofSystem/Component/DoNothing.lean#L78) — The `DoNothing` oracle prover has pure output: it is `OracleProver.id`, which unfolds to `Prover.id`
- `instance ReduceClaim.instOutputIsPureOracle` [ArkLib/ProofSystem/Component/ReduceClaim.lean:251](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L251) — The `ReduceClaim` oracle prover has pure output: it applies the plain maps `mapStmt`, `mapOStmt`, an
- `instance SendWitness.instOutputIsPureOracle` [ArkLib/ProofSystem/Component/SendWitness.lean:186](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L186) — The `SendWitness` oracle prover has pure output: it exposes the witness alongside the input oracles,

### `instSampleableTypeChallenge` (4 declarations, 4 files)

- `instance BatchedFri.Spec.BatchingRound.instSampleableTypeChallenge` [ArkLib/ProofSystem/BatchedFri/Security.lean:167](../../../ArkLib/ProofSystem/BatchedFri/Security.lean#L167) — The sole challenge samples the generator seed uniformly.
- `instance Fri.Spec.QueryRound.instSampleableTypeChallenge` [ArkLib/ProofSystem/Fri/Spec/Completeness.lean:50](../../../ArkLib/ProofSystem/Fri/Spec/Completeness.lean#L50) — Uniform sampling of the complete vector of initial-domain queries, with replacement.
- `instance Fri.Spec.FinalFoldPhase.instSampleableTypeChallenge` [ArkLib/ProofSystem/Fri/Spec/HonestFinalFolding.lean:35](../../../ArkLib/ProofSystem/Fri/Spec/HonestFinalFolding.lean#L35) — Uniform sampling of the field challenge of the final fold.
- `instance Fri.Spec.FoldPhase.instSampleableTypeChallenge` [ArkLib/ProofSystem/Fri/Spec/HonestFolding.lean:55](../../../ArkLib/ProofSystem/Fri/Spec/HonestFolding.lean#L55) — Uniform sampling of the field challenge of a non-final fold.

### `liftContext_completeness` (4 declarations, 4 files)

- `theorem Interactive.Choreo.liftContext_completeness` [ArkLib/Interactive/Choreo/Lift.lean:729](../../../ArkLib/Interactive/Choreo/Lift.lean#L729) — **Completeness of a lifted script.** Let the oracle reduction of `s` be complete with error `ε`. Let
- `theorem Interactive.OracleVerifier.liftContext_completeness` [ArkLib/Interactive/Oracle/LiftContext.lean:398](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L398) — If `V` with the given honest prover is complete with error `ε` and the context lens on statements wi
- `theorem OracleReduction.liftContext_completeness` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:250](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L250) — (no docstring)
- `theorem Reduction.liftContext_completeness` [ArkLib/OracleReduction/LiftContext/Reduction.lean:612](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L612) — Lifting the reduction preserves completeness, assuming the lens satisfies its completeness condition

### `monomial` (4 declarations, 4 files)

- `def GuruswamiSudan.monomial` [ArkLib/Data/CodingTheory/GuruswamiSudan/Basic.lean:115](../../../ArkLib/Data/CodingTheory/GuruswamiSudan/Basic.lean#L115) — The monomial X^i Y^j as a bivariate polynomial.
- `def Whir.OutOfDomainSample.monomial` [ArkLib/ProofSystem/Whir/OutOfDomainSample.lean:250](../../../ArkLib/ProofSystem/Whir/OutOfDomainSample.lean#L250) — The univariate out-of-domain sample of the monomial encoding over the power factors, where `evalAt m
- `def Whir.ProductEncoding.monomial` [ArkLib/ProofSystem/Whir/ProductEncoding.lean:301](../../../ArkLib/ProofSystem/Whir/ProductEncoding.lean#L301) — The monomial encoding over the power factors: `P_l = X ^ 2 ^ l` and `coeff = 1`, so `enc m x = ∑ w,
- `theorem MvPolynomial.SupportWeightOffset.monomial` [ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean:60](../../../ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean#L60) — A monomial has allowance `d` when its exponent does. The coefficient is arbitrary; a zero coefficien

### `multiplier` (4 declarations, 4 files)

- `def Plonk.CosetLabels.multiplier` [ArkLib/ProofSystem/Plonk/Encoding/Domain.lean:47](../../../ArkLib/ProofSystem/Plonk/Encoding/Domain.lean#L47) — The multiplier `1`, `k₁`, or `k₂` of a wire column.
- `def RingSwitching.Packing.Head.multiplier` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:104](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L104) — The multiplier polynomial and its read-once matrix evaluator.
- `def RingSwitching.Packing.PackingData.multiplier` [ArkLib/ProofSystem/RingSwitching/Packing/Polynomial.lean:141](../../../ArkLib/ProofSystem/RingSwitching/Packing/Polynomial.lean#L141) — The public multilinear multiplier, specified by its Boolean values in a B-algebra C.
- `abbrev RingSwitching.Packing.TensorPrefix.multiplier` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:75](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L75) — The public multiplier of the batched product claim. Its evaluator computes `compute_final_eq_value`

### `oracleVerifier_coordinateWiseSpecialSoundWith` (4 declarations, 4 files)

- `theorem CheckClaim.oracleVerifier_coordinateWiseSpecialSoundWith` [ArkLib/ProofSystem/Component/CheckClaim.lean:285](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L285) — **Coordinate-wise special soundness of `CheckClaim`, named form.** The verifier is a pure pass-throu
- `theorem ReduceClaim.oracleVerifier_coordinateWiseSpecialSoundWith` [ArkLib/ProofSystem/Component/ReduceClaim.lean:419](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L419) — **Coordinate-wise special soundness of the `ReduceClaim` oracle reduction, named form.** As in the n
- `theorem SendClaim.oracleVerifier_coordinateWiseSpecialSoundWith` [ArkLib/ProofSystem/Component/SendClaim.lean:192](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L192) — **Coordinate-wise special soundness of `SendClaim`, named form.** The verifier is a pure pass-throug
- `theorem SendSingleWitness.oracleVerifier_coordinateWiseSpecialSoundWith` [ArkLib/ProofSystem/Component/SendWitness.lean:510](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L510) — **Coordinate-wise special soundness of `SendSingleWitness`, named form.** The oracle verifier has no

### `output` (4 declarations, 4 files)

- `def ArkLib.Lattices.Hachi.TraceHead.output` [ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean:74](../../../ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean#L74) — The ring-level statement drops the suffix and forwards the sent value.
- `abbrev Interactive.StageChain.Provers.output` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:132](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L132) — The final relation of the chain, on the final claims.
- `def GeneratorBatch.output` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:62](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L62) — The materialized batched output, with no extra public data.
- `def SendSingleWitness.Adapter.output` [ArkLib/ProofSystem/Component/SendWitness.lean:250](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L250) — The statement and oracles exposed by a particular sent message.

### `outputEmbedding` (4 declarations, 4 files)

- `def CheckClaim.outputEmbedding` [ArkLib/ProofSystem/Component/CheckClaim.lean:183](../../../ArkLib/ProofSystem/Component/CheckClaim.lean#L183) — The oracle verifier for the `CheckClaim` oracle reduction is a **pure pass-through**: it returns the
- `def SendChallenge.outputEmbedding` [ArkLib/ProofSystem/Component/SendChallenge.lean:76](../../../ArkLib/ProofSystem/Component/SendChallenge.lean#L76) — The oracle verifier samples the challenge `c` (as the `V_to_P` round), reads it off the transcript,
- `def SendClaim.outputEmbedding` [ArkLib/ProofSystem/Component/SendClaim.lean:100](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L100) — (no docstring)
- `def SendSingleWitness.outputEmbedding` [ArkLib/ProofSystem/Component/SendWitness.lean:371](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L371) — (no docstring)

### `quotient` (4 declarations, 4 files)

- `def KZG.quotient` [ArkLib/Commitments/Functional/KZG/Basic.lean:100](../../../ArkLib/Commitments/Functional/KZG/Basic.lean#L100) — The opening quotient `(f - f(q)) / (X - q)` of the polynomial `f` with coefficients `c`.
- `def Polynomial.Bivariate.quotient` [ArkLib/Data/Polynomial/Bivariate.lean:134](../../../ArkLib/Data/Polynomial/Bivariate.lean#L134) — The bivariate quotient polynomial.
- `def FiniteDomainQuotient.quotient` [ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:197](../../../ArkLib/Data/Polynomial/FiniteDomainQuotient.lean#L197) — The quotient of `f` by the nodal polynomial of `S`, computed by monic division. Its degree is at mos
- `def RingSwitching.Lift.Presentation.quotient` [ArkLib/ProofSystem/RingSwitching/Lift/Presentation.lean:297](../../../ArkLib/ProofSystem/RingSwitching/Lift/Presentation.lean#L297) — The **honest quotient** of row `i`: the explicit polynomial `ρ := (rowSum − rep yᵢ) /ₘ φ` that witne

### `sum` (4 declarations, 4 files)

- `def Sumcheck.Summand.sum` [ArkLib/ProofSystem/Sumcheck/Sum.lean:75](../../../ArkLib/ProofSystem/Sumcheck/Sum.lean#L75) — **The linear combination `∑ i, a i • S i` of the summands `S` with fixed weights `a`.** The statemen
- `def Whir.EvaluableWeight.sum` [ArkLib/ProofSystem/Whir/Weight.lean:221](../../../ArkLib/ProofSystem/Whir/Weight.lean#L221) — The sum of a finite family of weights: tables and evaluators add.
- `def Interactive.OracleBundle.sum` [ArkLib/Relation/OracleBundle.lean:86](../../../ArkLib/Relation/OracleBundle.lean#L86) — A sum bundle: each query goes to one side and is answered from that side's data. Their data stays a
- `theorem MvPolynomial.SupportWeightOffset.sum` [ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean:97](../../../ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean#L97) — Finite sums keep a common allowance.

### `treeExtractor` (4 declarations, 4 files)

- `def CoordinateWise.CommittedScalar.treeExtractor` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:207](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L207) — The committed-scalar named extractor: `mkWitness` transported along `ScalarRound.treeExtractorScalar
- `def CoordinateWise.SingleRound.treeExtractor` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:426](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L426) — **The single-round tree extractor**, generic over separate witness types: read the shared message an
- `def ReduceClaim.treeExtractor` [ArkLib/ProofSystem/Component/ReduceClaim.lean:196](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L196) — **The `ReduceClaim` tree extractor**, witness-only: the zero-round tree has a single root-to-leaf pa
- `def RingSwitching.Lift.treeExtractor` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:226](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L226) — The switch's named extractor: the committed-scalar assembler, projecting the common opening to its `

### `rbrSoundness` (7 declarations, 3 files)

- `abbrev Interactive.rbrSoundness` [ArkLib/Interactive/Security/RoundByRound/Soundness.lean:147](../../../ArkLib/Interactive/Security/RoundByRound/Soundness.lean#L147) — **Round-by-round soundness** with fresh uniform challenges (`challengeQueryImpl`) and one error per
- `abbrev Interactive.OracleVerifier.rbrSoundness` [ArkLib/Interactive/Security/RoundByRound/Soundness.lean:366](../../../ArkLib/Interactive/Security/RoundByRound/Soundness.lean#L366) — **Round-by-round soundness of an oracle verifier**, with fresh uniform challenges (`challengeQueryIm
- `def Verifier.rbrSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:464](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L464) — **Round-by-round soundness** with respect to input language `langIn`, output language `langOut`, and
- `def OracleVerifier.rbrSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:596](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L596) — Round-by-round soundness (`Verifier.rbrSoundness`) of an oracle verifier: that of the verifier it in
- `def Proof.rbrSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:640](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L640) — Round-by-round soundness (`Verifier.rbrSoundness`) of a proof: the output language is the accepting
- `def OracleProof.rbrSoundness` [ArkLib/OracleReduction/Security/RoundByRound.lean:673](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L673) — Round-by-round soundness (`Verifier.rbrSoundness`) of an oracle proof, with the empty output-oracle
- `theorem Batching.IsGeneratorBatch.rbrSoundness` [ArkLib/ProofSystem/Batching/Generator.lean:123](../../../ArkLib/ProofSystem/Batching/Generator.lean#L123) — **Round-by-round soundness of a generator batch**, with error `ε` at the seed. The hypothesis `hG` b

### `KnowledgeStateFunction` (5 declarations, 3 files)

- `abbrev Interactive.OracleVerifier.KnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/Extraction.lean:562](../../../ArkLib/Interactive/Security/RoundByRound/Extraction.lean#L562) — A knowledge state function for the oracle verifier `V` on the oracle protocol: its valid output witn
- `structure Interactive.KnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean:176](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L176) — A knowledge state function: a predicate on intermediate witnesses at every partial transcript, with
- `structure Verifier.KnowledgeStateFunction` [ArkLib/OracleReduction/Security/RoundByRound.lean:217](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L217) — A generalized extractor-aware knowledge state function for a verifier, with respect to input relatio
- `def OracleVerifier.KnowledgeStateFunction` [ArkLib/OracleReduction/Security/RoundByRound.lean:585](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L585) — (no docstring)
- `def OracleProof.KnowledgeStateFunction` [ArkLib/OracleReduction/Security/RoundByRound.lean:661](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L661) — A knowledge state function for an IOP verifier, with its empty output-oracle family discharged expli

### `error` (5 declarations, 3 files)

- `def Interactive.StageChain.RbrSoundnessStages.error` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1058](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1058) — **The errors of the chain.** Each challenge of the composed protocol belongs to one stage, and its e
- `def Interactive.StageChain.RbrKnowledgeStages.error` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1316](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1316) — **The errors of the chain.** Each challenge of the composed protocol belongs to one stage, and its e
- `def CoordinateWise.Block.error` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:86](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L86) — The sum `∑ u, (k u - 1) / \|X u\|` over the coordinates of a block. The block finder gives this sum it
- `def CoordinateWise.Layout.error` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:127](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L127) — The sum of the errors of the blocks.
- `def Whir.LinearClaim.error` [ArkLib/ProofSystem/Whir/Claim.lean:68](../../../ArkLib/ProofSystem/Whir/Claim.lean#L68) — The error `cl.weight.inner m - cl.value` of the claim `cl` on `m`.

### `Admissible` (4 declarations, 3 files)

- `def ReedSolomon.Folded.Admissible` [ArkLib/Data/CodingTheory/ReedSolomon/Folded.lean:94](../../../ArkLib/Data/CodingTheory/ReedSolomon/Folded.lean#L94) — An element `ω : F` is `(L, s)`-**admissible** when every evaluation point appears in only one fold,
- `def BlockCWSSStructure.Admissible` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean:108](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean#L108) — Every block of every round is admissible.
- `def CoordinateWise.Block.Admissible` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:93](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L93) — Admissible thresholds: `1 ≤ k u ≤ \|X u\|` on finite alphabets. A threshold of `0` gives the same arit
- `def CoordinateWise.Layout.Admissible` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:130](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L130) — Every block is admissible.

### `Reduction` (4 declarations, 3 files)

- `abbrev Interactive.NARG.Reduction` [ArkLib/Interactive/NonInteractive/Basic.lean:128](../../../ArkLib/Interactive/NonInteractive/Basic.lean#L128) — A reduction in which the honest prover uses private coins and `ambient` to send one proof, then outp
- `structure Interactive.Reduction` [ArkLib/Interactive/Reduction.lean:66](../../../ArkLib/Interactive/Reduction.lean#L66) — A reduction of the plain protocol `protocol`: an honest prover and a verifier. On an input statement
- `structure Interactive.Readable.Reduction` [ArkLib/Interactive/Reduction.lean:85](../../../ArkLib/Interactive/Reduction.lean#L85) — A reduction of a plain protocol, built from the readable prover. `Readable.Reduction.equiv` identifi
- `structure Reduction` [ArkLib/OracleReduction/Basic.lean:673](../../../ArkLib/OracleReduction/Basic.lean#L673) — An **interactive reduction** for a given protocol specification `pSpec`, and relative to oracles def

### `Transcript` (4 declarations, 3 files)

- `abbrev Interactive.Transcript` [ArkLib/Interactive/ProtocolSpec.lean:115](../../../ArkLib/Interactive/ProtocolSpec.lean#L115) — The transcript of a run of the plain protocol `protocol`: every message and challenge in order. It i
- `def Interactive.Readable.Transcript` [ArkLib/Interactive/ProtocolSpec.lean:151](../../../ArkLib/Interactive/ProtocolSpec.lean#L151) — The transcript of a run of the plain protocol `protocol`, defined by recursion on `protocol`. `Reada
- `def Interactive.Generic.Transcript` [ArkLib/Interactive/Transcript.lean:76](../../../ArkLib/Interactive/Transcript.lean#L76) — The transcript of a run of the protocol `s`: every move in order, presented by the role assignment `
- `def ProtocolSpec.Transcript` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:273](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L273) — A (partial) transcript of a protocol specification, indexed by some `k : Fin (n + 1)`, is a list of

### `arity_pos` (4 declarations, 3 files)

- `theorem BlockCWSSStructure.arity_pos` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean:83](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean#L83) — Every round branches at least once.
- `theorem CWSSStructure.arity_pos` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean:76](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean#L76) — **Every coordinate-wise structure branches at least once**: the arity `ℓᵢ·(kᵢ−1)+1` is positive what
- `theorem CoordinateWise.Block.arity_pos` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:89](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L89) — (no docstring)
- `theorem CoordinateWise.Layout.arity_pos` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:132](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L132) — (no docstring)

### `coordinateWiseSpecialSoundWithEscape` (4 declarations, 3 files)

- `def Verifier.coordinateWiseSpecialSoundWithEscape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Basic.lean:157](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Basic.lean#L157) — **Escape-threaded CWSS, named form**: `Verifier.treeSpecialSoundWithEscape` at the CWSS shape `D.toS
- `def OracleVerifier.coordinateWiseSpecialSoundWithEscape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Basic.lean:302](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Basic.lean#L302) — Escape-threaded CWSS of an oracle reduction, **named form**: the non-oracle escape notion of the und
- `theorem CoordinateWise.CommittedScalar.coordinateWiseSpecialSoundWithEscape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:254](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L254) — **Generic escape-threaded CWSS certificate for committed scalar phases.** All protocol-independent e
- `theorem RingSwitching.Lift.coordinateWiseSpecialSoundWithEscape` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:237](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L237) — **CWSS of `Lift`**, escape-threaded, at plain `k = 2d` special soundness: on every structured accept

### `drop` (4 declarations, 3 files)

- `def Fin.drop` [ArkLib/Data/Fin/Tuple/Defs.lean:63](../../../ArkLib/Data/Fin/Tuple/Defs.lean#L63) — Drop the first `m` elements of an `n`-tuple where `m ≤ n`, returning an `(n - m)`-tuple.
- `def ProtocolSpec.drop` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:132](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L132) — Drop the first `m ≤ n` rounds of a `ProtocolSpec n`
- `abbrev ProtocolSpec.FullTranscript.drop` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:189](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L189) — (no docstring)
- `def SumcheckDomain.drop` [ArkLib/ProofSystem/Sumcheck/Domain.lean:119](../../../ArkLib/ProofSystem/Sumcheck/Domain.lean#L119) — Drop the first `j` coordinates, leaving the domain on the remaining `k - j` coordinates: coordinate

### `extract` (4 declarations, 3 files)

- `def Fin.extract` [ArkLib/Data/Fin/Tuple/Defs.lean:76](../../../ArkLib/Data/Fin/Tuple/Defs.lean#L76) — Extract a sub-tuple from a `Fin`-tuple, from index `start` to `stop - 1`.
- `def ProtocolSpec.extract` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:140](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L140) — Extract the slice of the rounds of a `ProtocolSpec n` from `start` to `stop - 1`.
- `abbrev ProtocolSpec.FullTranscript.extract` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:197](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L197) — (no docstring)
- `def Fri.Spec.Extractor.extract` [ArkLib/ProofSystem/Fri/Spec/Extraction/Program.lean:79](../../../ArkLib/ProofSystem/Fri/Spec/Extraction/Program.lean#L79) — Extract from the retained prefix of a full transcript.

### `honestAccumulator` (4 declarations, 3 files)

- `def CyclicAccumulator.honestAccumulator` [ArkLib/Data/Polynomial/CyclicAccumulator.lean:105](../../../ArkLib/Data/Polynomial/CyclicAccumulator.lean#L105) — The honest accumulator: the polynomial of degree less than `n` whose value at `ω ^ i` is the prefix
- `def CyclicAccumulator.Computable.honestAccumulator` [ArkLib/Data/Polynomial/CyclicAccumulator.lean:283](../../../ArkLib/Data/Polynomial/CyclicAccumulator.lean#L283) — The honest accumulator, computed by executable interpolation of the ratio prefix products.
- `def Plonk.GrandProduct.honestAccumulator` [ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean:198](../../../ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean#L198) — Compute the honest normalized accumulator by interpolating ratio prefixes.
- `def VanishingCheck.Univariate.GrandProduct.honestAccumulator` [ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean:147](../../../ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean#L147) — **The honest accumulator** of the claim with statement `s` and oracle data `o`. Let `num = G.num s o

### `iterate` (4 declarations, 3 files)

- `def Interactive.StageChain.Provers.iterate` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:355](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L355) — Provers for `StageChain.Composed.iterate n seg tail`. The segment provers `segP i` extend provers of
- `def Interactive.StageChain.RbrSoundnessStages.iterate` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1106](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1106) — Iterated RBR soundness stages for `StageChain.Composed.iterate n seg tail`.
- `def Interactive.StageChain.RbrKnowledgeStages.iterate` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1385](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1385) — Iterated RBR knowledge-soundness stages for `StageChain.Composed.iterate n seg tail`.
- `def Interactive.StageChain.Composed.iterate` [ArkLib/Interactive/StageChain/Composed.lean:260](../../../ArkLib/Interactive/StageChain/Composed.lean#L260) — `n` chain segments, then the chain `tail`. Segment `i` turns a chain from boundary `i.succ` into a c

### `map` (4 declarations, 3 files)

- `def Fin.map` [ArkLib/Data/Fin/Sigma.lean:500](../../../ArkLib/Data/Fin/Sigma.lean#L500) — (no docstring)
- `def PolynomialDifferential.JetPrefixPresentation.map` [ArkLib/Data/Polynomial/Differential/JetPrefixPresentation.lean:200](../../../ArkLib/Data/Polynomial/Differential/JetPrefixPresentation.lean#L200) — Mapping coefficients along `φ` maps a presentation of `Q` to a presentation of `Q.map φ`.
- `def PFunctor.FreeM.MeasuredProgram.map` [ArkLib/Interactive/Security/RoundByRound/MeasuredExtraction.lean:121](../../../ArkLib/Interactive/Security/RoundByRound/MeasuredExtraction.lean#L121) — Post-compose a program with an uncharged map on results. The view, the operations, the answers and t
- `def PFunctor.FreeM.BudgetedProgram.map` [ArkLib/Interactive/Security/RoundByRound/MeasuredExtraction.lean:267](../../../ArkLib/Interactive/Security/RoundByRound/MeasuredExtraction.lean#L267) — The budgeted program for `g ∘ f`, with the budget of `M`.

### `ofBadEvents` (4 declarations, 3 files)

- `def Interactive.KnowledgeStateFunction.MeasuredStages.ofBadEvents` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:319](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L319) — The stage programs of `KnowledgeStateFunction.ofBadEvents`. The root map `some` and the identity ste
- `def Interactive.RBRSoundnessTree.ofBadEvents` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:330](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L330) — **The round-by-round soundness tree of bad events.** Let `E` be a bad-event tree whose events are bo
- `def Interactive.RBRKnowledgeTree.ofBadEvents` [ArkLib/Interactive/Security/RoundByRound/KnowledgeBadEvents.lean:99](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeBadEvents.lean#L99) — **The round-by-round knowledge soundness tree of bad events.** Every witness type is `Wit` and every
- `def Interactive.KnowledgeStateFunction.ofBadEvents` [ArkLib/Interactive/Security/RoundByRound/KnowledgeBadEvents.lean:276](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeBadEvents.lean#L276) — **The knowledge state function of bad events.** Every witness has the type `Wit`. The state of a wit

### `ofTranscript` (4 declarations, 3 files)

- `def Interactive.Readable.OracleTranscript.ofTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:203](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L203) — The readable form of a library full transcript.
- `def Interactive.Readable.ViewTranscript.ofTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:257](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L257) — The readable form of a library view, without the oracle markers.
- `def Interactive.Readable.Transcript.ofTranscript` [ArkLib/Interactive/ProtocolSpec.lean:166](../../../ArkLib/Interactive/ProtocolSpec.lean#L166) — The readable form of a library transcript.
- `def Interactive.PartialTranscript.ofTranscript` [ArkLib/Interactive/Transcript.lean:183](../../../ArkLib/Interactive/Transcript.lean#L183) — A completed transcript as a partial transcript. It keeps every move.

### `toFinset` (4 declarations, 3 files)

- `def ReedSolomon.toFinset` [ArkLib/Data/CodingTheory/ReedSolomon.lean:123](../../../ArkLib/Data/CodingTheory/ReedSolomon.lean#L123) — (no docstring)
- `def Domain.CosetFftDomainClass.toFinset` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:343](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L343) — The values of `ω` as a finset. For a domain this is its set of elements; `card_toFinset` uses the do
- `abbrev Domain.CosetFftDomain.toFinset` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:360](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L360) — The finset of elements of a concrete coset FFT domain.
- `abbrev Domain.FftDomain.toFinset` [ArkLib/Data/Domain/FftDomain/Defs.lean:169](../../../ArkLib/Data/Domain/FftDomain/Defs.lean#L169) — The finite set of field elements contained in an FFT domain.

### `BadChallenge` (3 declarations, 3 files)

- `def AffineFactorBadChallenge.BadChallenge` [ArkLib/Data/Polynomial/AffineFactorBadChallenge.lean:25](../../../ArkLib/Data/Polynomial/AffineFactorBadChallenge.lean#L25) — A challenge is bad when one of the affine factors vanishes.
- `def Plonk.BadChallenge` [ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean:108](../../../ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean#L108) — The denominator has a zero column factor at some row.
- `def Plonk.GrandProduct.BadChallenge` [ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean:227](../../../ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean#L227) — The explicit bad challenge set consists of zero denominator factors.

### `Codec` (3 declarations, 3 files)

- `structure Interactive.DuplexSponge.Codec` [ArkLib/Interactive/FiatShamir/DuplexSponge/Codec.lean:35](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Codec.lean#L35) — Fixed-length encodings for prover messages and decodings for verifier challenges.
- `class ProtocolSpec.Codec` [ArkLib/OracleReduction/NARG/FiatShamir/Codec.lean:52](../../../ArkLib/OracleReduction/NARG/FiatShamir/Codec.lean#L52) — **[CO25, Definition 4.1]** Per-round encoding and decoding for duplex-sponge Fiat–Shamir. Each prove
- `structure Sumcheck.Codec` [ArkLib/ProofSystem/Sumcheck/Codec.lean:253](../../../ArkLib/ProofSystem/Sumcheck/Codec.lean#L253) — **A codec for round polynomials of degree at most `deg`**: the type `Msg` of round messages, the mes

### `FinalStatement` (3 declarations, 3 files)

- `abbrev Fri.FinalStatement` [ArkLib/ProofSystem/Fri/Protocol.lean:78](../../../ArkLib/ProofSystem/Fri/Protocol.lean#L78) — The output statement of FRI: the `k + 1` challenges and the final polynomial.
- `def Fri.Spec.FinalStatement` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:75](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L75) — All folding challenges, retained as the statement for the query round.
- `structure Spartan.Realization.FinalStatement` [ArkLib/ProofSystem/Spartan/Context.lean:53](../../../ArkLib/ProofSystem/Spartan/Context.lean#L53) — The final sumcheck evaluation and all retained batching data.

### `Input` (3 declarations, 3 files)

- `abbrev Extractor.Straightline.Input` [ArkLib/OracleReduction/Security/Resources.lean:48](../../../ArkLib/OracleReduction/Security/Resources.lean#L48) — The inputs of a straightline extractor: the input statement, the output witness, the transcript, and
- `abbrev RingSwitching.Packing.Head.Input` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:60](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L60) — The original scalar evaluation query and claimed value.
- `abbrev Sumcheck.Input` [ArkLib/ProofSystem/Sumcheck/Basic.lean:88](../../../ArkLib/ProofSystem/Sumcheck/Basic.lean#L88) — Polynomials in `k` variables over `R` with degree at most `deg` in each variable: the data of the in

### `IsAffineExceptional` (3 declarations, 3 files)

- `def ReedMuller.IsAffineExceptional` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:231](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L231) — `P` is exceptional for the coefficient vector `α` at threshold `A` and loss `s`. Write `L_α = α₀ + α
- `def ReedSolomon.IsAffineExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:155](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L155) — `P` is exceptional for the affine challenge `(α, β)` at threshold `A` and loss `s`. It has degree at
- `def ReedSolomon.Computable.IsAffineExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean:194](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean#L194) — `P` is exceptional for the affine challenge `(α, β)` at threshold `A` and loss `s`. The subtype `deg

### `OStmtIn` (3 declarations, 3 files)

- `abbrev GeneratorBatch.OStmtIn` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:45](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L45) — The fixed family of input polynomial oracles.
- `abbrev QuotientZeroTest.OStmtIn` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:53](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L53) — The sole input oracle is the degree-bounded dividend.
- `def Sumcheck.Spec.SingleRound.Simple.OStmtIn` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:216](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L216) — (no docstring)

### `OracleProver` (3 declarations, 3 files)

- `def Interactive.Readable.OracleProver` [ArkLib/Interactive/Oracle/Prover.lean:115](../../../ArkLib/Interactive/Oracle/Prover.lean#L115) — The prover of an oracle protocol, by recursion on the protocol. After the readable full transcript `
- `abbrev Interactive.OracleProver` [ArkLib/Interactive/Oracle/Reduction.lean:58](../../../ArkLib/Interactive/Oracle/Reduction.lean#L58) — An honest oracle prover of the oracle protocol `protocol`. On an input statement, the data of the in
- `def OracleProver` [ArkLib/OracleReduction/Basic.lean:291](../../../ArkLib/OracleReduction/Basic.lean#L291) — An **(oracle) prover** in an interactive **oracle** reduction is a prover in the non-oracle reductio

### `Output` (3 declarations, 3 files)

- `abbrev KZG.AGM.Output` [ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean:55](../../../ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean#L55) — An explained output: plain data `D` and explained group elements of each sort.
- `structure Interactive.DuplexSponge.KeyLemma.Output` [ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/Games.lean:39](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/Games.lean#L39) — The observation of a completed prover run in the logged hybrids. The proof's salt and path are repre
- `abbrev RingSwitching.Packing.Head.Output` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:63](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L63) — The original query, batching challenge and batched target at the empty prefix.

### `OutputStatement` (3 declarations, 3 files)

- `abbrev Sumcheck.Spec.OutputStatement` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:137](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L137) — (no docstring)
- `def ToyProblem.Spec.OutputStatement` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:194](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L194) — Output statement: the IOR is a yes/no test — accept (return `()`) or short-circuit to `none` via `Op
- `def ToyProblem.SimplifiedIOR.OutputStatement` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:94](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L94) — Output statement for C6.9: the new `(v, μ_new)` pair. The constraint count drops from 2 to 1 (a sing

### `Poly` (3 declarations, 3 files)

- `abbrev FiniteDomainQuotient.Poly` [ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:161](../../../ArkLib/Data/Polynomial/FiniteDomainQuotient.lean#L161) — A computable polynomial of degree at most `d`, the carrier of the quotient zero test. It is `CPolyno
- `abbrev GeneratorBatch.Poly` [ArkLib/Data/Polynomial/GeneratorBatch.lean:170](../../../ArkLib/Data/Polynomial/GeneratorBatch.lean#L170) — A computable polynomial of degree less than `d`, the carrier of the polynomials that a generator bat
- `def Interactive.Choreo.Mode.Poly` [ArkLib/Interactive/Choreo/Context.lean:591](../../../ArkLib/Interactive/Choreo/Context.lean#L591) — Move polynomial functor of a mode. Because `Mode.Poly .plain` reduces to `PlainPoly` and `Mode.Poly

### `Proof` (3 declarations, 3 files)

- `abbrev Interactive.DuplexSponge.Proof` [ArkLib/Interactive/FiatShamir/DuplexSponge/Compiler.lean:43](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Compiler.lean#L43) — The salt and prover-message path sent as one non-interactive proof.
- `abbrev Interactive.Proof` [ArkLib/Interactive/Reduction.lean:75](../../../ArkLib/Interactive/Reduction.lean#L75) — A proof: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
- `def Proof` [ArkLib/OracleReduction/Basic.lean:716](../../../ArkLib/OracleReduction/Basic.lean#L716) — An **interactive proof (IP)** is an interactive reduction where the output statement is a boolean, t

### `ProverState` (3 declarations, 3 files)

- `structure ProverState` [ArkLib/OracleReduction/Basic.lean:134](../../../ArkLib/OracleReduction/Basic.lean#L134) — The type signature for the prover's state at each round. For a protocol with `n` messages exchanged,
- `abbrev RingSwitching.Packing.Head.ProverState` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:164](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L164) — The honest state family at a fixed commitment oracle interface.
- `abbrev RingSwitching.Packing.ProductSumcheck.Round.ProverState` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:77](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L77) — The honest state family at a fixed commitment oracle interface.

### `PublicParams` (3 declarations, 3 files)

- `structure ArkLib.Lattices.Ajtai.InnerOuter.PublicParams` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean:97](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean#L97) — Public parameters: inner Ajtai matrix `A` and outer Ajtai matrix `B`.
- `abbrev ArkLib.Lattices.Ajtai.Simple.PublicParams` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean:33](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean#L33) — Public parameters: the Ajtai matrix `A`.
- `structure Spartan.PublicParams` [ArkLib/ProofSystem/Spartan/Algebra/Layout.lean:33](../../../ArkLib/ProofSystem/Spartan/Algebra/Layout.lean#L33) — The base-two logarithms of the row, column, and witness dimensions.

### `WitMid` (3 declarations, 3 files)

- `def RingSwitching.Packing.Head.WitMid` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:311](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L311) — The source witness before the message and the packed polynomial thereafter.
- `abbrev RingSwitching.Packing.ProductSumcheck.Round.WitMid` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:75](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L75) — The original packed polynomial is retained at all three prefixes.
- `abbrev RingSwitching.Packing.ProductSumcheck.Terminal.WitMid` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:201](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L201) — The original packed polynomial is the witness at every terminal prefix.

### `affineMultiplier` (3 declarations, 3 files)

- `def ReedMuller.affineMultiplier` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:97](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L97) — The affine multiplier `α₀ + α₁ X₁ + ⋯ + αₖ Xₖ`.
- `def ReedSolomon.affineMultiplier` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:85](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L85) — The affine multiplier `α + β X`.
- `def ReedSolomon.Computable.affineMultiplier` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean:115](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean#L115) — The affine multiplier `α + β X` as a computable polynomial.

### `challenge` (3 declarations, 3 files)

- `def Interactive.Choreo.Mode.challenge` [ArkLib/Interactive/Choreo/Context.lean:628](../../../ArkLib/Interactive/Choreo/Context.lean#L628) — A verifier challenge of type `C`, followed by `rest`, as a protocol of mode `m`.
- `def Interactive.OracleProtocolSpec.challenge` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:107](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L107) — The verifier sends a challenge of type `C`, and the protocol continues as `rest`. As for `ProtocolSp
- `def Interactive.ProtocolSpec.challenge` [ArkLib/Interactive/ProtocolSpec.lean:104](../../../ArkLib/Interactive/ProtocolSpec.lean#L104) — The verifier sends a challenge of type `C`, and the protocol continues as `rest`. The rest of the pr

### `code` (3 declarations, 3 files)

- `def ReedSolomon.code` [ArkLib/Data/CodingTheory/ReedSolomon.lean:67](../../../ArkLib/Data/CodingTheory/ReedSolomon.lean#L67) — The Reed-Solomon code for polynomials of degree less than `deg` and evaluation points `domain`.
- `def Binius.BinaryBasefold.code` [ArkLib/ProofSystem/Binius/BinaryBasefold/Code.lean:72](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Code.lean#L72) — The Reed–Solomon evaluation code on `S⁽ⁱ⁾` with degree bound `2 ^ (ℓ - i)`.
- `abbrev Whir.NovelDomain.code` [ArkLib/ProofSystem/Whir/Instances/BinaryAffine/Protocol.lean:166](../../../ArkLib/ProofSystem/Whir/Instances/BinaryAffine/Protocol.lean#L166) — **The novel-basis code** of a domain: the evaluable code of its encoding, the Reed–Solomon code of d

### `comap` (3 declarations, 3 files)

- `def Interactive.KnowledgeStateFunction.MeasuredStages.comap` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:172](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L172) — The stage programs of `F.comap f inputMap outputMap hout`: the stage programs of `F` at `f stmt`, wi
- `def Interactive.KnowledgeStateFunction.comap` [ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean:108](../../../ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean#L108) — Pull back statements and output witnesses, and map the extracted input witnesses.
- `def Interactive.StateFunction.comap` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:214](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L214) — Pull back a `StateFunction` along a statement map `f : StmtIn' → StmtIn`.

### `combinedWord` (3 declarations, 3 files)

- `def ReedMuller.combinedWord` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:166](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L166) — The word `z ↦ f z + L(z) g z` on the grid `K₀ᵏ`.
- `def ReedSolomon.combinedWord` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:81](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L81) — The word `i ↦ f i + L(domain i) g i` on the evaluation domain.
- `def ReedSolomon.Computable.combinedWord` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean:119](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean#L119) — The word `i ↦ f i + L(domain i) g i` for a computable multiplier `L`.

### `commitmentScheme` (3 declarations, 3 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.commitmentScheme` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean:220](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean#L220) — The inner-outer Ajtai commitment as a `CommitmentScheme`, verified with the Hachi/Greyhound weak ver
- `def ArkLib.Lattices.Ajtai.Simple.commitmentScheme` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean:60](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean#L60) — The simple Ajtai commitment as a `CommitmentScheme`. An opening is accepted only when the message sa
- `def SimpleRO.commitmentScheme` [ArkLib/Commitments/Ordinary/SimpleRO.lean:60](../../../ArkLib/Commitments/Ordinary/SimpleRO.lean#L60) — The simple random-oracle commitment as an (ordinary) `CommitmentScheme`. Setup samples a uniformly r

### `condition` (3 declarations, 3 files)

- `def Interactive.KnowledgeStateFunction.MeasuredStages.condition` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:152](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L152) — The stage programs of `F.condition gate hout`, which are the stage programs of `F`.
- `def Interactive.KnowledgeStateFunction.condition` [ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean:86](../../../ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean#L86) — Conjoin a statement predicate to all states and to the extracted input relation. The output obligati
- `def Interactive.StateFunction.condition` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:185](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L185) — Conjoin a statement predicate `gate` to every state and to the language.

### `decode` (3 declarations, 3 files)

- `abbrev Interactive.Legacy.decode` [ArkLib/Interactive/Legacy/Protocol.lean:184](../../../ArkLib/Interactive/Legacy/Protocol.lean#L184) — Read the legacy full transcript off a completed plain run.
- `abbrev Interactive.Legacy.Layout.decode` [ArkLib/Interactive/Legacy/Prover.lean:79](../../../ArkLib/Interactive/Legacy/Prover.lean#L79) — Read the legacy full transcript off a completed run.
- `def Whir.CandidateSearch.decode` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:543](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L543) — Decode from an arbitrary set of folded agreements, retaining the witness for checking.

### `domain` (3 declarations, 3 files)

- `abbrev Plonk.Index.domain` [ArkLib/ProofSystem/Plonk/Index.lean:100](../../../ArkLib/ProofSystem/Plonk/Index.lean#L100) — **The evaluation domain**: row `i` sits at `ω ^ i`, for `i < N`.
- `def ToyProblem.Impl.FRS.domain` [ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean:116](../../../ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean#L116) — A neutral `2^16`-point folded-RS evaluation domain in Ext6, given by the geometric progression `j ↦
- `def Whir.ACFY24.ACFY24Params.domain` [ArkLib/ProofSystem/Whir/Instances/ACFY24.lean:245](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24.lean#L245) — The smooth domain of the first word.

### `done` (3 declarations, 3 files)

- `abbrev Interactive.Choreo.done` [ArkLib/Interactive/Choreo/Basic.lean:203](../../../ArkLib/Interactive/Choreo/Basic.lean#L203) — The end of a script whose last step makes no queries or checks: the output statement is `out` and th
- `def Interactive.OracleProtocolSpec.done` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:91](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L91) — The oracle protocol with no moves.
- `def Interactive.ProtocolSpec.done` [ArkLib/Interactive/ProtocolSpec.lean:90](../../../ArkLib/Interactive/ProtocolSpec.lean#L90) — The protocol with no moves.

### `encode` (3 declarations, 3 files)

- `def ReedSolomon.encode` [ArkLib/Data/CodingTheory/ReedSolomon.lean:155](../../../ArkLib/Data/CodingTheory/ReedSolomon.lean#L155) — (no docstring)
- `def Binius.BinaryBasefold.encode` [ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean:296](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean#L296) — **The commitment of `t`** ([DP24], Construction 4.12, step 2): `f(x) = P(x)`, where `P(X) = ∑_{w ∈ B
- `def Whir.CandidateSearch.encode` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:324](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L324) — Evaluate all row inner products, then pass the encoded table to the continuation.

### `erase` (3 declarations, 3 files)

- `def Interactive.Choreo.erase` [ArkLib/Interactive/Choreo/Erase.lean:137](../../../ArkLib/Interactive/Choreo/Erase.lean#L137) — **Oracle erasure.** The plain choreography of the plain reduction of `s`: its input statement is the
- `theorem Interactive.DuplexSponge.LazyTable.erase` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean:51](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean#L51) — Erasing the programmer list recovers exactly the mixed conditional permutation trace.
- `theorem Multiset.IsGenericMultiplicityPattern.erase` [ArkLib/ToMathlib/Combinatorics/SetFamily/GenericZeroPattern.lean:117](../../../ArkLib/ToMathlib/Combinatorics/SetFamily/GenericZeroPattern.lean#L117) — Removing a point common to all multisets lowers the dimension by one.

### `escEvent` (3 declarations, 3 files)

- `def CoordinateWise.CommittedScalar.escEvent` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:193](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L193) — The tree-level escape event of a committed scalar phase: `escLocal` transported along `ScalarRound.e
- `def CoordinateWise.SingleRound.escEvent` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:444](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L444) — The tree-level escape event induced by a **local** (per-star) event `escLocal`: the tree's own messa
- `def RingSwitching.Lift.escEvent` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:213](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L213) — The switch's **escape event**: the committed-scalar collision event at this switch's output relation

### `eval_check` (3 declarations, 3 files)

- `theorem Interactive.Choreo.eval_check` [ArkLib/Interactive/Choreo/Basic.lean:332](../../../ArkLib/Interactive/Choreo/Basic.lean#L332) — `eval` of a check: the check `⟨name, ok⟩` comes first, followed by the checks of the rest `k`, and t
- `theorem Interactive.Choreo.VerifierComp.eval_check` [ArkLib/Interactive/Choreo/Context.lean:393](../../../ArkLib/Interactive/Choreo/Context.lean#L393) — `VerifierComp.check name ok` makes the single check `⟨name, ok⟩` and returns `()`.
- `theorem Interactive.Choreo.Public.eval_check` [ArkLib/Interactive/Choreo/Public.lean:205](../../../ArkLib/Interactive/Choreo/Public.lean#L205) — `eval` of a check: the check `⟨name, ok⟩` comes first, followed by the checks of the rest `k`, and t

### `finalCheck` (3 declarations, 3 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.finalCheck` [ArkLib/Commitments/Functional/Hachi/Sumcheck/FinalEval.lean:103](../../../ArkLib/Commitments/Functional/Hachi/Sumcheck/FinalEval.lean#L103) — The final check: both final sumcheck targets against the public factors evaluated at the challenge p
- `def Sumcheck.Summand.FinalEval.finalCheck` [ArkLib/ProofSystem/Sumcheck/FinalEval.lean:209](../../../ArkLib/ProofSystem/Sumcheck/FinalEval.lean#L209) — **The final check**, as a `Choreo` script on a final claim `(t, x)` about `S` with input oracles `o`
- `def Whir.finalCheck` [ArkLib/ProofSystem/Whir/Stage/Final.lean:133](../../../ArkLib/ProofSystem/Whir/Stage/Final.lean#L133) — **The final check, claim by claim.** The verifier checks that every pending claim holds on the messa

### `fixed` (3 declarations, 3 files)

- `def FunctionalCommitment.fixed` [ArkLib/Commitments/FunctionalCommitment/Security.lean:262](../../../ArkLib/Commitments/FunctionalCommitment/Security.lean#L262) — Embed a fixed data value and a query chooser into the adaptive chooser class.
- `abbrev Interactive.Legacy.fixed` [ArkLib/Interactive/Legacy/Execution.lean:1186](../../../ArkLib/Interactive/Legacy/Execution.lean#L1186) — (no docstring)
- `def AdaptiveProver.fixed` [ArkLib/OracleReduction/InteractiveProof/Soundness.lean:50](../../../ArkLib/OracleReduction/InteractiveProof/Soundness.lean#L50) — Embed a fixed statement and auxiliary input as a chooser that makes no oracle queries.

### `functionBindingExperiment` (3 declarations, 3 files)

- `def Commitment.functionBindingExperiment` [ArkLib/Commitments/Functional/Basic.lean:346](../../../ArkLib/Commitments/Functional/Basic.lean#L346) — The probability of breaking function binding for a specific adversary.
- `def KZG.functionBindingExperiment` [ArkLib/Commitments/Functional/KZG/Security.lean:116](../../../ArkLib/Commitments/Functional/KZG/Security.lean#L116) — The function-binding game: sample the trapdoor, run the adversary on the keys, and check the output
- `def FunctionalCommitment.functionBindingExperiment` [ArkLib/Commitments/FunctionalCommitment/JointBinding.lean:124](../../../ArkLib/Commitments/FunctionalCommitment/JointBinding.lean#L124) — The experiment interprets the game using the shared oracle state that `init` samples.

### `guardedForm_check` (3 declarations, 3 files)

- `theorem RingSwitching.Packing.Head.guardedForm_check` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:195](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L195) — The guard is the scalar reconstruction check on the transmitted message.
- `theorem RingSwitching.Packing.ProductSumcheck.Round.guardedForm_check` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:101](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L101) — The sumcheck guarded form checks the Boolean sum of the clear message.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.guardedForm_check` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:83](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L83) — The terminal guarded form checks the multiplier equation.

### `guardedForm_out` (3 declarations, 3 files)

- `theorem RingSwitching.Packing.Head.guardedForm_out` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:202](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L202) — The accepted output retains the input commitment oracle verbatim.
- `theorem RingSwitching.Packing.ProductSumcheck.Round.guardedForm_out` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:108](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L108) — The sumcheck guarded form retains the input oracles and appends the scalar challenge.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.guardedForm_out` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:90](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L90) — The terminal guarded form forwards the evaluation and the input commitment oracles.

### `honestAccumulator_toPoly` (3 declarations, 3 files)

- `theorem CyclicAccumulator.Computable.honestAccumulator_toPoly` [ArkLib/Data/Polynomial/CyclicAccumulator.lean:291](../../../ArkLib/Data/Polynomial/CyclicAccumulator.lean#L291) — The executable honest accumulator computes the mathematical honest accumulator.
- `theorem Plonk.GrandProduct.honestAccumulator_toPoly` [ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean:206](../../../ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean#L206) — Honest coefficient-array interpolation agrees with the mathematical accumulator.
- `theorem VanishingCheck.Univariate.GrandProduct.honestAccumulator_toPoly` [ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean:155](../../../ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean#L155) — The Mathlib view of the executable honest accumulator is the mathematical honest accumulator `Cyclic

### `interpolant` (3 declarations, 3 files)

- `def KZG.FunctionBinding.interpolant` [ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean:117](../../../ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean#L117) — The interpolant of degree at most `n` through the points and values of `n + 1` openings.
- `def ReedSolomon.HiddenDerivative.SourceColumn.interpolant` [ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/SourceColumn.lean:196](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/SourceColumn.lean#L196) — The differential polynomial `∑_j v j X^(columns j)` assembled from the columns and a coefficient vec
- `abbrev Fri.interpolant` [ArkLib/ProofSystem/Fri/Rounds.lean:336](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L336) — **The interpolant of the values `ys` at the points `xs`**: the polynomial of degree less than `m` th

### `language` (3 declarations, 3 files)

- `def Sumcheck.Summand.language` [ArkLib/ProofSystem/Sumcheck/Summand.lean:162](../../../ArkLib/ProofSystem/Sumcheck/Summand.lean#L162) — **The claims about the summand `S` that hold, with `k` variables left**: the targets `t`, statements
- `def Sumcheck.WeightedSummand.language` [ArkLib/ProofSystem/Sumcheck/Weighted.lean:120](../../../ArkLib/ProofSystem/Sumcheck/Weighted.lean#L120) — **The weighted claims about `S` that hold, with `k` variables left**: the targets `t`, statements `x
- `def VanishingCheck.Univariate.Residual.language` [ArkLib/ProofSystem/VanishingCheck/Univariate/Residual.lean:98](../../../ArkLib/ProofSystem/VanishingCheck/Univariate/Residual.lean#L98) — **The claims whose polynomial vanishes on `H`.** A claim is a statement `s` with oracle data `o`. It

### `mapBundle` (3 declarations, 3 files)

- `def Interactive.Choreo.mapBundle` [ArkLib/Interactive/Choreo/Basic.lean:278](../../../ArkLib/Interactive/Choreo/Basic.lean#L278) — Translate a `Choreo` from oracle scope `c` to `c'` along `m : OracleMap c'.bundle c.bundle`. Taking
- `def Interactive.Choreo.Public.mapBundle` [ArkLib/Interactive/Choreo/Composition.lean:183](../../../ArkLib/Interactive/Choreo/Composition.lean#L183) — Translate a public script from oracle scope `c` to `c'` along `m : OracleMap c'.bundle c.bundle`. It
- `def Interactive.Choreo.VerifierComp.mapBundle` [ArkLib/Interactive/Choreo/Context.lean:263](../../../ArkLib/Interactive/Choreo/Context.lean#L263) — Translate a `VerifierComp c α` into `VerifierComp c' α` along `m : OracleMap c'.bundle c.bundle`.

### `mem_language` (3 declarations, 3 files)

- `theorem Sumcheck.Summand.mem_language` [ArkLib/ProofSystem/Sumcheck/Summand.lean:166](../../../ArkLib/ProofSystem/Sumcheck/Summand.lean#L166) — A claim `((t, x), o)` holds exactly when `∑ y : Fin k → Fin d, (S.poly x o)(D ∘ y) = t`.
- `theorem Sumcheck.WeightedSummand.mem_language` [ArkLib/ProofSystem/Sumcheck/Weighted.lean:126](../../../ArkLib/ProofSystem/Sumcheck/Weighted.lean#L126) — A claim `((t, x), o)` holds exactly when `∑ y, (∏ j, S.weight x j (y j)) · (S.poly x o)(S.grid ∘ y)
- `theorem VanishingCheck.Univariate.Residual.mem_language` [ArkLib/ProofSystem/VanishingCheck/Univariate/Residual.lean:103](../../../ArkLib/ProofSystem/VanishingCheck/Univariate/Residual.lean#L103) — A claim lies in `P.language H` exactly when the polynomial of `P` is zero at every point of `H`.

### `nextStatement` (3 declarations, 3 files)

- `def RingSwitching.Packing.Head.nextStatement` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:92](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L92) — The output is computed from the public transpose, without another prover message.
- `def RingSwitching.Packing.ProductSumcheck.Round.nextStatement` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:51](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L51) — Append the sampled scalar and set the next target to the received polynomial's evaluation.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.nextStatement` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:45](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L45) — Preserve the complete challenge point and forward the packed evaluation itself.

### `novelBasis` (3 declarations, 3 files)

- `def Whir.MulX.novelBasis` [ArkLib/ProofSystem/Whir/Instances/BinaryAffine/MulX.lean:109](../../../ArkLib/ProofSystem/Whir/Instances/BinaryAffine/MulX.lean#L109) — **Multiplication by `X` in the novel basis** of the basis `β`, on `2 ^ c` coefficients. The coeffici
- `def Whir.OutOfDomainSample.novelBasis` [ArkLib/ProofSystem/Whir/OutOfDomainSample.lean:260](../../../ArkLib/ProofSystem/Whir/OutOfDomainSample.lean#L260) — The univariate out-of-domain sample of the monomial encoding over the novel basis `β`, where `evalAt
- `def Whir.ProductEncoding.novelBasis` [ArkLib/ProofSystem/Whir/ProductEncoding.lean:321](../../../ArkLib/ProofSystem/Whir/ProductEncoding.lean#L321) — The monomial encoding over the normalized subspace polynomials `Ŵ_l` of the basis `β`: `P_l = Additi

### `oracleChallenge` (3 declarations, 3 files)

- `abbrev Interactive.BadEventTree.oracleChallenge` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:138](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L138) — A challenge of an oracle protocol (`OraclePoly`, `oracleRoles`) with bad event `bad`.
- `abbrev Interactive.RBRKnowledgeTree.oracleChallenge` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:269](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L269) — Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`).
- `abbrev Interactive.RBRSoundnessTree.oracleChallenge` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:261](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L261) — Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`).

### `outputSimulation` (3 declarations, 3 files)

- `def BatchedFri.Spec.BatchingRound.outputSimulation` [ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean:198](../../../ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean#L198) — Virtual implementation of the random-linear-combination codeword.  Every downstream coordinate query
- `def GeneratorBatch.outputSimulation` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:101](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L101) — Evaluation-only simulation of the batched polynomial oracle.
- `def ToyProblem.SimplifiedIOR.outputSimulation` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:271](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L271) — Virtual implementation of the combined C6.9 output oracle.

### `plainChallenge` (3 declarations, 3 files)

- `abbrev Interactive.BadEventTree.plainChallenge` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:120](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L120) — A challenge of a plain protocol (`PlainPoly`, `plainRoles`) with bad event `bad`.
- `abbrev Interactive.RBRKnowledgeTree.plainChallenge` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:195](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L195) — Challenge node for a plain protocol (`PlainPoly`, `plainRoles`).
- `abbrev Interactive.RBRSoundnessTree.plainChallenge` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:198](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L198) — Challenge node for a plain protocol (`PlainPoly`, `plainRoles`).

### `plainMessage` (3 declarations, 3 files)

- `abbrev Interactive.BadEventTree.plainMessage` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:114](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L114) — A prover message of a plain protocol (`PlainPoly`, `plainRoles`).
- `abbrev Interactive.RBRKnowledgeTree.plainMessage` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:168](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L168) — Prover message node for a plain protocol (`PlainPoly`, `plainRoles`).
- `abbrev Interactive.RBRSoundnessTree.plainMessage` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:174](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L174) — Prover message node for a plain protocol (`PlainPoly`, `plainRoles`).

### `point` (3 declarations, 3 files)

- `def KZG.AGM.point` [ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean:105](../../../ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean#L105) — Read a group output, defaulting to zero when the adversary omits it.
- `def Polynomial.CosetChunks.point` [ArkLib/Data/Polynomial/CosetChunks.lean:62](../../../ArkLib/Data/Polynomial/CosetChunks.lean#L62) — Point `t` of chunk `i`: `s w^(i + c t)`.
- `def Sumcheck.Node.point` [ArkLib/ProofSystem/Sumcheck/CodecEvals.lean:99](../../../ArkLib/ProofSystem/Sumcheck/CodecEvals.lean#L99) — **The point of a finite node**: `x` at the node `pt x`, and `0` at `∞`, where the codecs of this fil

### `points` (3 declarations, 3 files)

- `def EvaluationDomain.points` [ArkLib/Data/Polynomial/EvaluationDomain.lean:178](../../../ArkLib/Data/Polynomial/EvaluationDomain.lean#L178) — The nodes of an evaluation domain as a finite set, the image of the node embedding.
- `abbrev Plonk.Index.points` [ArkLib/ProofSystem/Plonk/Index.lean:108](../../../ArkLib/ProofSystem/Plonk/Index.lean#L108) — **The subgroup `H`** of the `N`-th roots of unity, the points `ω ^ i` for `i < N`. The vanishing cla
- `def SumcheckDomain.points` [ArkLib/ProofSystem/Sumcheck/Domain.lean:66](../../../ArkLib/ProofSystem/Sumcheck/Domain.lean#L66) — The evaluation points of coordinate `i`, as a `Finset R`.

### `program` (3 declarations, 3 files)

- `def KZG.Generic.program` [ArkLib/Commitments/Functional/KZG/Generic/Program.lean:68](../../../ArkLib/Commitments/Functional/KZG/Generic/Program.lean#L68) — The explicit generic `(n, 1)`-PairingDLog program implementing first-claim recovery.
- `def Interactive.DuplexSponge.TraceTransform.Replay.program` [ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/SimulatorReplay.lean:583](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/SimulatorReplay.lean#L583) — Chronological replay, retaining aborts, ambient entries, tags and repeated word requests.
- `def Whir.CandidateSearch.program` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:601](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L601) — The first decoded message passing agreement and folding, or zero on failure, beside the weight table

### `proverForOracles` (3 declarations, 3 files)

- `def RingSwitching.Packing.Head.proverForOracles` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:147](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L147) — The honest round algorithm depends only on the oracle family, independently of compatibility.
- `def RingSwitching.Packing.ProductSumcheck.Round.proverForOracles` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:62](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L62) — The honest round algorithm depends only on the oracle family, independently of compatibility.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.proverForOracles` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:49](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L49) — The honest prover preserves the packed polynomial and commitment oracle.

### `prover_run` (3 declarations, 3 files)

- `theorem RingSwitching.Packing.Head.prover_run` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:247](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L247) — Exact honest execution of the two-round prover, before materializing its fresh challenge.
- `theorem RingSwitching.Packing.ProductSumcheck.Round.prover_run` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean:30](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean#L30) — The honest prover samples one challenge and records the round transcript.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.prover_run` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:140](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L140) — Honest execution sends the challenge-algebra evaluation and preserves the packed witness.

### `publicInputPolynomial` (3 declarations, 3 files)

- `def Plonk.Assembly.publicInputPolynomial` [ArkLib/ProofSystem/Plonk/Assembly/Data.lean:35](../../../ArkLib/ProofSystem/Plonk/Assembly/Data.lean#L35) — The public-input contribution encoded in executable coefficients.
- `def Plonk.publicInputPolynomial` [ArkLib/ProofSystem/Plonk/Encoding/Basic.lean:98](../../../ArkLib/ProofSystem/Plonk/Encoding/Basic.lean#L98) — The public-input polynomial is negative input on reserved rows and zero elsewhere. It uses Mathlib's
- `def Plonk.Computable.publicInputPolynomial` [ArkLib/ProofSystem/Plonk/Encoding/Computable.lean:46](../../../ArkLib/ProofSystem/Plonk/Encoding/Computable.lean#L46) — Encode the public-input contribution on the reserved rows.

### `queryInput` (3 declarations, 3 files)

- `def BatchedFri.Spec.BatchingRound.queryInput` [ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean:131](../../../ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean#L131) — Query one batched input codeword in the verifier's full oracle context.
- `def GeneratorBatch.queryInput` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:67](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L67) — Query one member of the fixed input family.
- `def ToyProblem.SimplifiedIOR.queryInput` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:250](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L250) — Query an input codeword at one coordinate in the full verifier oracle context.

### `readWord` (3 declarations, 3 files)

- `def Fri.readWord` [ArkLib/ProofSystem/Fri/Rounds.lean:290](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L290) — **Word `i` at the points `xs`**: the values of word `i` of the history `f` at `xs 0, …, xs (m - 1)`,
- `def Fri.Spec.Extractor.readWord` [ArkLib/ProofSystem/Fri/Spec/Extraction/Readers.lean:28](../../../ArkLib/ProofSystem/Fri/Spec/Extraction/Readers.lean#L28) — Read one committed-word value at its actual domain point.
- `def Fri.Spec.readWord` [ArkLib/ProofSystem/Fri/Spec/Transcript.lean:196](../../../ArkLib/ProofSystem/Fri/Spec/Transcript.lean#L196) — Read the word committed before a folding challenge. The first word is the input; every later word is

### `reduction_run` (3 declarations, 3 files)

- `theorem Fri.Spec.reduction_run` [ArkLib/ProofSystem/Fri/Spec/VerifierExecution.lean:161](../../../ArkLib/ProofSystem/Fri/Spec/VerifierExecution.lean#L161) — Exact rejection semantics of the existing complete FRI reduction.
- `theorem RingSwitching.Packing.ProductSumcheck.Round.reduction_run` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean:52](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean#L52) — The whole reduction preserves the checked verdict and the original oracle collection.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.reduction_run` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:158](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L158) — Complete execution retains failure and the true forwarded value.

### `reindex` (3 declarations, 3 files)

- `def DuplexSpongeFS.CompletenessError.TaggedGame.reindex` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean:533](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean#L533) — Explicitly reindex the tagged oracle without changing any answers.
- `def RingSwitching.Packing.BatchingStrategy.reindex` [ArkLib/ProofSystem/RingSwitching/Packing/Batching.lean:129](../../../ArkLib/ProofSystem/RingSwitching/Packing/Batching.lean#L129) — Transport a batching strategy along an equivalence of claim indices.
- `def Interactive.OracleMap.reindex` [ArkLib/Relation/OracleBundle.lean:244](../../../ArkLib/Relation/OracleBundle.lean#L244) — Retain, project or alias the slots of an indexed bundle. Output slot `j` reads input slot `rename j`

### `repeatDown` (3 declarations, 3 files)

- `theorem Interactive.Choreo.PerfectlyComplete.repeatDown` [ArkLib/Interactive/Choreo/Completeness.lean:340](../../../ArkLib/Interactive/Choreo/Completeness.lean#L340) — **Perfect completeness of `repeatDown`.** Let round `k` be perfectly complete from the relation `rel
- `def Interactive.Choreo.UniformChallenges.repeatDown` [ArkLib/Interactive/Choreo/Draw.lean:178](../../../ArkLib/Interactive/Choreo/Draw.lean#L178) — **Evidence for the protocol of a loop that counts down**, `repeatDownProtocolSpec p n q`, from evide
- `def Interactive.Choreo.repeatDown` [ArkLib/Interactive/Choreo/Repeat.lean:245](../../../ArkLib/Interactive/Choreo/Repeat.lean#L245) — **A loop of rounds that counts down.** `repeatDown n body tail` runs round `body (n - 1)` on its inp

### `route` (3 declarations, 3 files)

- `def Interactive.DuplexSponge.FixedWorld.route` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/FixedWorld.lean:159](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/FixedWorld.lean#L159) — Carry the actual ambient state through a source program without making the shared auxiliary law stat
- `def Interactive.DuplexSponge.ProgrammingRoute.route` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean:46](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean#L46) — Preserve every query answer while relabeling its tag for the generic dual-table game.
- `def Interactive.DuplexSponge.TaggedProver.route` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/TaggedProver.lean:40](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/TaggedProver.lean#L40) — Interpret exactly the compiler's forward calls as honest normal exposures.

### `runWithLog` (3 declarations, 3 files)

- `def Interactive.OracleVerifier.runWithLog` [ArkLib/Interactive/Security/Extractor.lean:660](../../../ArkLib/Interactive/Security/Extractor.lean#L660) — Execute an oracle verifier against a prover with private coins, and log the decision's queries to th
- `abbrev NARG.Verifier.runWithLog` [ArkLib/NonInteractiveArgument/NARG.lean:155](../../../ArkLib/NonInteractiveArgument/NARG.lean#L155) — Run a NARG verifier and record its public queries, including on rejection.
- `def Prover.runWithLog` [ArkLib/OracleReduction/Execution.lean:119](../../../ArkLib/OracleReduction/Execution.lean#L119) — Run the prover in an interactive reduction, logging all the queries made by the prover. Returns the

### `sample` (3 declarations, 3 files)

- `def KoalaBear.Ext6.sample` [ArkLib/Data/Probability/KoalaBear.lean:34](../../../ArkLib/Data/Probability/KoalaBear.lean#L34) — Sample `Ext6` by sampling its six base-field coefficients independently.
- `def Interactive.DuplexSponge.D2SQuery.sample` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean:82](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean#L82) — Draw a vector through the private-coin slot.
- `def Whir.OodSampleKind.sample` [ArkLib/ProofSystem/Whir/Instances/BinaryAffine/Protocol.lean:329](../../../ArkLib/ProofSystem/Whir/Instances/BinaryAffine/Protocol.lean#L329) — **The out-of-domain sample of a kind** on the domain `N`: the novel-basis sample `N.ood`, or the mul

### `simulateQ_queryInput` (3 declarations, 3 files)

- `theorem BatchedFri.Spec.BatchingRound.simulateQ_queryInput` [ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean:139](../../../ArkLib/ProofSystem/BatchedFri/Spec/SingleRound.lean#L139) — (no docstring)
- `theorem GeneratorBatch.simulateQ_queryInput` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:75](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L75) — Input simulation evaluates the corresponding computable polynomial.
- `theorem ToyProblem.SimplifiedIOR.simulateQ_queryInput` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:259](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L259) — (no docstring)

### `source` (3 declarations, 3 files)

- `def DuplexSpongeFS.CompletenessError.source` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean:444](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean#L444) — Salted honest execution retaining the final message prefix, sponge, and private prover state.
- `abbrev DuplexSpongeFS.CompletenessError.TaggedGame.source` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean:528](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean#L528) — Oracle layout consumed by the permutation comparison.
- `abbrev OracleComp.PermutationProgramming.KilledProgramming.source` [ArkLib/Security/PermutationProgramming/KilledProgramming.lean:65](../../../ArkLib/Security/PermutationProgramming/KilledProgramming.lean#L65) — Distinguish public permutation queries from honest squeezing/programming queries.

### `tail` (3 declarations, 3 files)

- `def Rewinding.VecTree.tail` [ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean:42](../../../ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean#L42) — The subtree of a challenge tree below the branch `j` of its first round: the later rounds, with the
- `def SumcheckDomain.tail` [ArkLib/ProofSystem/Sumcheck/Domain.lean:109](../../../ArkLib/ProofSystem/Sumcheck/Domain.lean#L109) — Drop the first coordinate of a `(k+1)`-coordinate domain family.
- `def Whir.tail` [ArkLib/ProofSystem/Whir/Stage/Final.lean:304](../../../ArkLib/ProofSystem/Whir/Stage/Final.lean#L304) — **The Sum-check tail.** It is the Sum-check loop `Summand.sumcheckWith` under another name: the loop

### `transcript` (3 declarations, 3 files)

- `def ProtocolSpec.ChallengeTree.LeafPath.transcript` [ArkLib/OracleReduction/Security/TranscriptTree/Basic.lean:195](../../../ArkLib/OracleReduction/Security/TranscriptTree/Basic.lean#L195) — Read the full transcript selected by a leaf path, extending an already-accumulated prefix.
- `def SendSingleWitness.Adapter.transcript` [ArkLib/ProofSystem/Component/SendWitness.lean:247](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L247) — The full transcript consisting of one sent message.
- `def RingSwitching.Packing.ProductSumcheck.Terminal.transcript` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:137](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L137) — The sole-message transcript.

### `transcriptEquiv` (3 declarations, 3 files)

- `def Interactive.Legacy.transcriptEquiv` [ArkLib/Interactive/Legacy/Protocol.lean:179](../../../ArkLib/Interactive/Legacy/Protocol.lean#L179) — Legacy full transcripts are the runtime paths of the plain tree.
- `def Interactive.OracleProtocolSpec.transcriptEquiv` [ArkLib/Interactive/Oracle/ToPlain.lean:143](../../../ArkLib/Interactive/Oracle/ToPlain.lean#L143) — The full transcripts of an oracle protocol are the transcripts of its plain protocol.
- `def Whir.ACFY24.transcriptEquiv` [ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean:363](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean#L363) — A bijection on complete transcripts, including arbitrary oracle and ordinary messages. It keeps all

### `withQueryLog_map` (3 declarations, 3 files)

- `theorem Interactive.DuplexSponge.D2SQuery.withQueryLog_map` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/RateCache.lean:989](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/RateCache.lean#L989) — (no docstring)
- `theorem withQueryLog_map` [ArkLib/OracleReduction/InteractiveProof/Soundness.lean:993](../../../ArkLib/OracleReduction/InteractiveProof/Soundness.lean#L993) — (no docstring)
- `theorem withQueryLog_map` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:885](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L885) — (no docstring)

### `cast_id` (11 declarations, 2 files)

- `theorem Prover.cast_id` [ArkLib/OracleReduction/Cast.lean:63](../../../ArkLib/OracleReduction/Cast.lean#L63) — (no docstring)
- `theorem OracleProver.cast_id` [ArkLib/OracleReduction/Cast.lean:95](../../../ArkLib/OracleReduction/Cast.lean#L95) — (no docstring)
- `theorem Verifier.cast_id` [ArkLib/OracleReduction/Cast.lean:117](../../../ArkLib/OracleReduction/Cast.lean#L117) — (no docstring)
- `theorem OracleVerifier.cast_id` [ArkLib/OracleReduction/Cast.lean:164](../../../ArkLib/OracleReduction/Cast.lean#L164) — Casting an oracle verifier along reflexive equalities leaves it unchanged.
- `theorem Reduction.cast_id` [ArkLib/OracleReduction/Cast.lean:201](../../../ArkLib/OracleReduction/Cast.lean#L201) — (no docstring)
- `theorem OracleReduction.cast_id` [ArkLib/OracleReduction/Cast.lean:230](../../../ArkLib/OracleReduction/Cast.lean#L230) — Casting an oracle reduction along reflexive equalities leaves it unchanged.
- `theorem ProtocolSpec.cast_id` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:39](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L39) — (no docstring)
- `theorem ProtocolSpec.MessageIdx.cast_id` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:83](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L83) — (no docstring)
- `theorem ProtocolSpec.ChallengeIdx.cast_id` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:121](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L121) — (no docstring)
- `theorem ProtocolSpec.Transcript.cast_id` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:164](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L164) — (no docstring)
- `theorem ProtocolSpec.FullTranscript.cast_id` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:207](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L207) — (no docstring)

### `with` (3 declarations, 3 files)

- `structure with` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Basic.lean:32](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Basic.lean#L32) — (no docstring)
- `structure with` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Composition.lean:24](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Composition.lean#L24) — (no docstring)
- `instance with` [ArkLib/ProofSystem/Spartan/FirstSumcheck.lean:67](../../../ArkLib/ProofSystem/Spartan/FirstSumcheck.lean#L67) — (no docstring)

### `seqCompose` (9 declarations, 2 files)

- `def Prover.seqCompose` [ArkLib/OracleReduction/Composition/Sequential/General.lean:47](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L47) — Sequential composition of provers, defined via iteration of the composition (append) of two provers.
- `def Verifier.seqCompose` [ArkLib/OracleReduction/Composition/Sequential/General.lean:115](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L115) — Sequential composition of verifiers, defined via iteration of the composition (append) of two verifi
- `def Extractor.RoundByRound.seqCompose` [ArkLib/OracleReduction/Composition/Sequential/General.lean:185](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L185) — Fold round-by-round extractors along the guarded outputs, with the identity at the end.
- `def Reduction.seqCompose` [ArkLib/OracleReduction/Composition/Sequential/General.lean:234](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L234) — Sequential composition of reductions, defined via sequential composition of provers and verifiers (o
- `def OracleProver.seqCompose` [ArkLib/OracleReduction/Composition/Sequential/General.lean:265](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L265) — Sequential composition of provers in oracle reductions, defined via sequential composition of prover
- `def OracleVerifier.seqCompose` [ArkLib/OracleReduction/Composition/Sequential/General.lean:312](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L312) — Sequential composition of oracle verifiers (in oracle reductions), defined via iteration of the comp
- `def OracleReduction.seqCompose` [ArkLib/OracleReduction/Composition/Sequential/General.lean:483](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L483) — Sequential composition of oracle reductions, defined via sequential composition of oracle provers an
- `def ProtocolSpec.seqCompose` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:362](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L362) — Sequential composition of a family of `ProtocolSpec`s, indexed by `i : Fin m`. Defined for definitio
- `def ProtocolSpec.FullTranscript.seqCompose` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:420](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L420) — Sequential composition of a family of `FullTranscript`s, indexed by `i : Fin m`. Defined for definit

### `seqCompose_zero` (7 declarations, 2 files)

- `lemma Prover.seqCompose_zero` [ArkLib/OracleReduction/Composition/Sequential/General.lean:58](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L58) — (no docstring)
- `lemma Verifier.seqCompose_zero` [ArkLib/OracleReduction/Composition/Sequential/General.lean:123](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L123) — (no docstring)
- `lemma Reduction.seqCompose_zero` [ArkLib/OracleReduction/Composition/Sequential/General.lean:243](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L243) — (no docstring)
- `lemma OracleVerifier.seqCompose_zero` [ArkLib/OracleReduction/Composition/Sequential/General.lean:326](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L326) — (no docstring)
- `lemma OracleReduction.seqCompose_zero` [ArkLib/OracleReduction/Composition/Sequential/General.lean:499](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L499) — (no docstring)
- `theorem ProtocolSpec.seqCompose_zero` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:378](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L378) — (no docstring)
- `theorem ProtocolSpec.FullTranscript.seqCompose_zero` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:425](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L425) — (no docstring)

### `concat` (5 declarations, 2 files)

- `def ProtocolSpec.MessagesUpTo.concat` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:445](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L445) — Concatenate the `k`-th message to the end of the tuple of messages up to round `k`, assuming round `
- `def ProtocolSpec.ChallengesUpTo.concat` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:504](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L504) — Concatenate the `k`-th challenge to the end of the tuple of challenges up to round `k`, assuming rou
- `abbrev ProtocolSpec.Transcript.concat` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:565](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L565) — Concatenate a message to the end of a partial transcript. This is definitionally equivalent to `Fin.
- `abbrev ProtocolSpec.concat` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:34](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L34) — Concatenate a round with direction `dir` and type `Message` to the end of a `ProtocolSpec`
- `def ProtocolSpec.FullTranscript.concat` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:179](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L179) — Adding a message with a given direction and type to the end of a `Transcript`

### `cast_eq_dcast₂` (4 declarations, 2 files)

- `theorem Verifier.cast_eq_dcast₂` [ArkLib/OracleReduction/Cast.lean:125](../../../ArkLib/OracleReduction/Cast.lean#L125) — (no docstring)
- `theorem ProtocolSpec.MessageIdx.cast_eq_dcast₂` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:94](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L94) — (no docstring)
- `theorem ProtocolSpec.ChallengeIdx.cast_eq_dcast₂` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:132](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L132) — (no docstring)
- `theorem ProtocolSpec.FullTranscript.cast_eq_dcast₂` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:213](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L213) — (no docstring)

### `instDCast₂` (4 declarations, 2 files)

- `instance Prover.instDCast₂` [ArkLib/OracleReduction/Cast.lean:77](../../../ArkLib/OracleReduction/Cast.lean#L77) — (no docstring)
- `instance ProtocolSpec.MessageIdx.instDCast₂` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:90](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L90) — (no docstring)
- `instance ProtocolSpec.ChallengeIdx.instDCast₂` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:128](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L128) — (no docstring)
- `instance ProtocolSpec.FullTranscript.instDCast₂` [ArkLib/OracleReduction/ProtocolSpec/Cast.lean:209](../../../ArkLib/OracleReduction/ProtocolSpec/Cast.lean#L209) — (no docstring)

### `subdomain` (4 declarations, 2 files)

- `def Domain.CosetFftDomainClass.subdomain` [ArkLib/Data/Domain/CosetFftDomain/Subdomain.lean:127](../../../ArkLib/Data/Domain/CosetFftDomain/Subdomain.lean#L127) — Given a smooth coset FFT domain `ω` of log-order `n`, return its subdomain of log-order `n - i`. The
- `abbrev Domain.CosetFftDomain.subdomain` [ArkLib/Data/Domain/CosetFftDomain/Subdomain.lean:567](../../../ArkLib/Data/Domain/CosetFftDomain/Subdomain.lean#L567) — Concrete notation for taking the `i`th subdomain of a smooth coset FFT domain.
- `def Domain.FftDomainClass.subdomain` [ArkLib/Data/Domain/FftDomain/Subdomain.lean:65](../../../ArkLib/Data/Domain/FftDomain/Subdomain.lean#L65) — The `i`th subdomain of a smooth FFT domain, obtained by taking the corresponding coset subdomain and
- `abbrev Domain.FftDomain.subdomain` [ArkLib/Data/Domain/FftDomain/Subdomain.lean:143](../../../ArkLib/Data/Domain/FftDomain/Subdomain.lean#L143) — Concrete notation for the `i`th subdomain of a smooth FFT domain.

### `OracleReduction` (3 declarations, 2 files)

- `structure Interactive.OracleReduction` [ArkLib/Interactive/Oracle/Reduction.lean:71](../../../ArkLib/Interactive/Oracle/Reduction.lean#L71) — An honest oracle reduction. The prover reads the input statement, the data of the input oracles and
- `structure Interactive.Readable.OracleReduction` [ArkLib/Interactive/Oracle/Reduction.lean:122](../../../ArkLib/Interactive/Oracle/Reduction.lean#L122) — An oracle reduction, built from the readable oracle prover and the oracle verifier. `OracleReduction
- `structure OracleReduction` [ArkLib/OracleReduction/Basic.lean:690](../../../ArkLib/OracleReduction/Basic.lean#L690) — An **interactive oracle reduction** for a given protocol specification `pSpec`, and relative to orac

### `StateFunction` (3 declarations, 2 files)

- `structure Interactive.StateFunction` [ArkLib/Interactive/Security/RoundByRound/Soundness.lean:101](../../../ArkLib/Interactive/Security/RoundByRound/Soundness.lean#L101) — A state function: a predicate on the input statement at every partial transcript, with the three obl
- `structure Verifier.StateFunction` [ArkLib/OracleReduction/Security/RoundByRound.lean:188](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L188) — A (deterministic) state function for a verifier, with respect to input language `langIn` and output
- `def OracleVerifier.StateFunction` [ArkLib/OracleReduction/Security/RoundByRound.lean:578](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L578) — (no docstring)

### `advantage` (3 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.WeakBinding.advantage` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Security.lean:433](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Security.lean#L433) — Weak-binding advantage.
- `def ArkLib.Lattices.SIS.advantage` [ArkLib/Data/Lattices/ModuleSIS.lean:70](../../../ArkLib/Data/Lattices/ModuleSIS.lean#L70) — Search advantage for a SIS-style problem.
- `def ArkLib.Lattices.ModuleSIS.advantage` [ArkLib/Data/Lattices/ModuleSIS.lean:116](../../../ArkLib/Data/Lattices/ModuleSIS.lean#L116) — The Module-SIS advantage.

### `bindPath` (3 declarations, 2 files)

- `theorem Interactive.Choreo.PerfectlyComplete.bindPath` [ArkLib/Interactive/Choreo/Completeness.lean:276](../../../ArkLib/Interactive/Choreo/Completeness.lean#L276) — **Perfect completeness of `bindPath`.** Suppose `s₁` is perfectly complete from `relIn` to `relMid`.
- `def Interactive.Choreo.bindPath` [ArkLib/Interactive/Choreo/Composition.lean:87](../../../ArkLib/Interactive/Choreo/Composition.lean#L87) — **Sequential composition.** `s₁.bindPath s₂` runs `s₁`, and then `s₂ path mid`, where `path` is the
- `def Interactive.Choreo.Public.bindPath` [ArkLib/Interactive/Choreo/Composition.lean:203](../../../ArkLib/Interactive/Choreo/Composition.lean#L203) — **Sequential composition of public scripts.** `s₁.bindPath s₂` runs `s₁`, and then `s₂ path mid` on

### `concat_apply_last` (3 declarations, 2 files)

- `lemma ProtocolSpec.Transcript.concat_apply_last` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:612](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L612) — At the last round, `Transcript.concat` returns the newly appended message. `ℕ`-indexed, `HEq`-valued
- `lemma ProtocolSpec.MessagesUpTo.concat_apply_last` [ArkLib/OracleReduction/ProtocolSpec/PrefixLemmas.lean:46](../../../ArkLib/OracleReduction/ProtocolSpec/PrefixLemmas.lean#L46) — Evaluating a concatenated message tuple at the appended round.
- `lemma ProtocolSpec.ChallengesUpTo.concat_apply_last` [ArkLib/OracleReduction/ProtocolSpec/PrefixLemmas.lean:142](../../../ArkLib/OracleReduction/ProtocolSpec/PrefixLemmas.lean#L142) — Evaluating a concatenated challenge tuple at the appended round.

### `experiment` (3 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.WeakBinding.experiment` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Security.lean:420](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Security.lean#L420) — The Hachi/Greyhound weak-binding experiment. ## Ordinary vs. weak binding *Ordinary (exact) binding*
- `def ArkLib.Lattices.SIS.experiment` [ArkLib/Data/Lattices/ModuleSIS.lean:64](../../../ArkLib/Data/Lattices/ModuleSIS.lean#L64) — The SIS experiment: sample a challenge, run the adversary, check validity.
- `def ArkLib.Lattices.ModuleSIS.experiment` [ArkLib/Data/Lattices/ModuleSIS.lean:110](../../../ArkLib/Data/Lattices/ModuleSIS.lean#L110) — The Module-SIS experiment.

### `fst` (3 declarations, 2 files)

- `def ProtocolSpec.Transcript.fst` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:134](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L134) — The first half of a partial transcript for a concatenated protocol, up to round `k < m + n + 1`. Thi
- `def ProtocolSpec.FullTranscript.fst` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:208](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L208) — The first half of a transcript for a concatenated protocol
- `def Interactive.OracleMap.fst` [ArkLib/Relation/OracleBundle.lean:181](../../../ArkLib/Relation/OracleBundle.lean#L181) — Keep the left side of a sum bundle. Inlining erases the unused bundle interpreters when a computable

### `insertMessages` (3 declarations, 2 files)

- `def Interactive.ProtocolSpec.insertMessages` [ArkLib/Interactive/ProtocolSpec/Insert.lean:106](../../../ArkLib/Interactive/ProtocolSpec/Insert.lean#L106) — Insert a prover message before each challenge node, and change the challenge types. Before each chal
- `def Interactive.RBRKnowledgeTree.insertMessages` [ArkLib/Interactive/Security/RoundByRound/Insert.lean:229](../../../ArkLib/Interactive/Security/RoundByRound/Insert.lean#L229) — **The tree after inserting prover messages.** From a tree of `p`, the tree of `p.insertMessages S Ch
- `def Interactive.KnowledgeStateFunction.insertMessages` [ArkLib/Interactive/Security/RoundByRound/Insert.lean:363](../../../ArkLib/Interactive/Security/RoundByRound/Insert.lean#L363) — **The knowledge state function after inserting prover messages.** From a knowledge state function `F

### `instIsEmptyChallengeIdx` (3 declarations, 2 files)

- `instance SendClaim.instIsEmptyChallengeIdx` [ArkLib/ProofSystem/Component/SendClaim.lean:70](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L70) — `SendClaim` is a single `P_to_V` message, so it has no challenge rounds. This makes its coordinate-w
- `instance SendWitness.instIsEmptyChallengeIdx` [ArkLib/ProofSystem/Component/SendWitness.lean:70](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L70) — The `SendWitness` protocol is a single `P_to_V` message, so it has no challenge rounds. This is what
- `instance SendSingleWitness.instIsEmptyChallengeIdx` [ArkLib/ProofSystem/Component/SendWitness.lean:213](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L213) — The `SendSingleWitness` protocol is a single `P_to_V` message, so it has no challenge rounds. This i

### `knowledgeSoundnessWithResources` (3 declarations, 2 files)

- `def Interactive.NARG.Verifier.knowledgeSoundnessWithResources` [ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean:136](../../../ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean#L136) — **Knowledge soundness with a measured extractor.** One straight-line extractor `E` works for every q
- `def Verifier.knowledgeSoundnessWithResources` [ArkLib/OracleReduction/Security/Resources.lean:80](../../../ArkLib/OracleReduction/Security/Resources.lean#L80) — Knowledge soundness of a named extractor together with an operation-count bound for a measured progr
- `def OracleVerifier.knowledgeSoundnessWithResources` [ArkLib/OracleReduction/Security/Resources.lean:132](../../../ArkLib/OracleReduction/Security/Resources.lean#L132) — Measured knowledge soundness of an oracle verifier is that of its non-oracle verifier.

### `liftContext` (3 declarations, 2 files)

- `def Interactive.Choreo.liftContext` [ArkLib/Interactive/Choreo/Lift.lean:547](../../../ArkLib/Interactive/Choreo/Lift.lean#L547) — **Lift a script family into a larger context.** On the outer input statement `x`, the lifted script
- `theorem Interactive.Choreo.PerfectlyComplete.liftContext` [ArkLib/Interactive/Choreo/Lift.lean:800](../../../ArkLib/Interactive/Choreo/Lift.lean#L800) — **Perfect completeness of a lifted script.** Let `s` be perfectly complete from `relIn` to `relOut`.
- `def Interactive.OracleVerifier.liftContext` [ArkLib/Interactive/Oracle/LiftContext.lean:205](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L205) — The oracle verifier `V`, lifted along `lens`. The lifted decision runs the decision of `V` on the pr

### `liftContext_run` (3 declarations, 2 files)

- `theorem Interactive.OracleVerifier.liftContext_run` [ArkLib/Interactive/Oracle/LiftContext.lean:270](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L270) — The run of a lifted oracle verifier against any prover is the run of `V` on the projected statement
- `theorem Prover.liftContext_run` [ArkLib/OracleReduction/LiftContext/Reduction.lean:337](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L337) — Running the lifted outer prover is equivalent to running the inner prover on the projected input, an
- `theorem Reduction.liftContext_run` [ArkLib/OracleReduction/LiftContext/Reduction.lean:420](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L420) — (no docstring)

### `mem_toFinset_iff_mem` (3 declarations, 2 files)

- `lemma Domain.CosetFftDomainClass.mem_toFinset_iff_mem` [ArkLib/Data/Domain/CosetFftDomain/Mem.lean:92](../../../ArkLib/Data/Domain/CosetFftDomain/Mem.lean#L92) — Membership in the finset of elements is the same as membership in the coset FFT domain.
- `lemma Domain.CosetFftDomain.mem_toFinset_iff_mem` [ArkLib/Data/Domain/CosetFftDomain/Mem.lean:155](../../../ArkLib/Data/Domain/CosetFftDomain/Mem.lean#L155) — Membership in the finset of elements is the same as membership in the concrete coset FFT domain.
- `lemma Domain.FftDomain.mem_toFinset_iff_mem` [ArkLib/Data/Domain/FftDomain/Mem.lean:90](../../../ArkLib/Data/Domain/FftDomain/Mem.lean#L90) — Membership in the finset of elements is the same as membership in the FFT domain.

### `nonAdaptiveKnowledgeSoundness` (3 declarations, 2 files)

- `abbrev Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundness` [ArkLib/Interactive/Security/KnowledgeSoundness.lean:271](../../../ArkLib/Interactive/Security/KnowledgeSoundness.lean#L271) — Non-adaptive knowledge soundness with one straight-line extractor for every tagged prover: `Verifier
- `theorem Interactive.Verifier.nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundness` [ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean:179](../../../ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean#L179) — Knowledge soundness with a measured extractor gives knowledge soundness.
- `theorem Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundness` [ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean:253](../../../ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean#L253) — Knowledge soundness of an oracle verifier with a measured extractor gives its knowledge soundness.

### `nonAdaptiveKnowledgeSoundnessWith` (3 declarations, 2 files)

- `abbrev Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWith` [ArkLib/Interactive/Security/KnowledgeSoundness.lean:253](../../../ArkLib/Interactive/Security/KnowledgeSoundness.lean#L253) — Non-adaptive knowledge soundness for a given straight-line oracle extractor: `Verifier.nonAdaptiveKn
- `theorem Interactive.Verifier.nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundnessWith` [ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean:171](../../../ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean#L171) — Knowledge soundness with a measured extractor gives knowledge soundness for the same extractor.
- `theorem Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundnessWith` [ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean:245](../../../ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean#L245) — Knowledge soundness of an oracle verifier with a measured extractor gives its knowledge soundness fo

### `ofFinThen` (3 declarations, 2 files)

- `def Interactive.StageChain.RbrSoundnessStages.ofFinThen` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1125](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1125) — RBR soundness stages for `StageChain.Composed.ofFinThen n st tail` from per-stage RBR soundness proo
- `def Interactive.StageChain.RbrKnowledgeStages.ofFinThen` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1405](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1405) — RBR knowledge-soundness stages for `StageChain.Composed.ofFinThen n st tail` from per-stage RBR know
- `abbrev Interactive.StageChain.Composed.ofFinThen` [ArkLib/Interactive/StageChain/Composed.lean:539](../../../ArkLib/Interactive/StageChain/Composed.lean#L539) — `n` uniform stages, then the chain `tail`.

### `ofTranscript_toTranscript` (3 declarations, 2 files)

- `theorem Interactive.Readable.OracleTranscript.ofTranscript_toTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:213](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L213) — Converting a readable full transcript to the library form and back gives the same transcript.
- `theorem Interactive.Readable.ViewTranscript.ofTranscript_toTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:266](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L266) — Converting a readable view to the library form and back gives the same view.
- `theorem Interactive.Readable.Transcript.ofTranscript_toTranscript` [ArkLib/Interactive/ProtocolSpec.lean:174](../../../ArkLib/Interactive/ProtocolSpec.lean#L174) — Converting a readable transcript to the library form and back returns it.

### `rbrKnowledgeSoundnessUsing` (3 declarations, 2 files)

- `theorem Interactive.StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1358](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1358) — **Chain RBR knowledge soundness.** Any `StageChain` whose stages satisfy `RbrKnowledgeStages` is rou
- `abbrev Interactive.rbrKnowledgeSoundnessUsing` [ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean:270](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L270) — Round-by-round knowledge soundness with the challenge draw `draw`: the challenge at each challenge n
- `abbrev Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing` [ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean:854](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L854) — Round-by-round knowledge soundness of an oracle verifier with the challenge draw `draw`, which draws

### `rbrSoundnessUsing` (3 declarations, 2 files)

- `theorem Interactive.StageChain.RbrSoundnessStages.rbrSoundnessUsing` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1088](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1088) — **Chain RBR soundness.** Any `StageChain` whose stages satisfy `RbrSoundnessStages` is round-by-roun
- `def Interactive.rbrSoundnessUsing` [ArkLib/Interactive/Security/RoundByRound/Soundness.lean:124](../../../ArkLib/Interactive/Security/RoundByRound/Soundness.lean#L124) — Round-by-round soundness for any role assignment `roles`, with the challenge draw `draw` and one err
- `abbrev Interactive.OracleVerifier.rbrSoundnessUsing` [ArkLib/Interactive/Security/RoundByRound/Soundness.lean:332](../../../ArkLib/Interactive/Security/RoundByRound/Soundness.lean#L332) — Round-by-round soundness of an oracle verifier with the challenge draw `draw`: `Verifier.rbrSoundnes

### `rdrop` (3 declarations, 2 files)

- `abbrev Fin.rdrop` [ArkLib/Data/Fin/Tuple/Defs.lean:71](../../../ArkLib/Data/Fin/Tuple/Defs.lean#L71) — Drop the last `m` elements of an `n`-tuple where `m ≤ n`, returning an `(n - m)`-tuple. This is defi
- `def ProtocolSpec.rdrop` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:136](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L136) — Drop the last `m ≤ n` rounds of a `ProtocolSpec n`
- `abbrev ProtocolSpec.FullTranscript.rdrop` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:193](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L193) — (no docstring)

### `realImpl` (3 declarations, 2 files)

- `def DuplexSpongeFS.CompletenessError.TaggedExecution.realImpl` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean:82](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean#L82) — In the real execution both permutation tags use the original forward oracle.
- `def DuplexSpongeFS.CompletenessError.TaggedGame.realImpl` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean:548](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean#L548) — Real interpretation of the common source: both tags use one fixed permutation.
- `def OracleComp.PermutationProgramming.KilledProgramming.realImpl` [ArkLib/Security/PermutationProgramming/KilledProgramming.lean:155](../../../ArkLib/Security/PermutationProgramming/KilledProgramming.lean#L155) — Real dual-table oracle, with both directions available to normal queries.

### `rtake` (3 declarations, 2 files)

- `def Fin.rtake` [ArkLib/Data/Fin/Tuple/Defs.lean:58](../../../ArkLib/Data/Fin/Tuple/Defs.lean#L58) — Take the last `m` elements of a finite vector
- `def ProtocolSpec.rtake` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:128](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L128) — Take the last `m ≤ n` rounds of a `ProtocolSpec n`
- `abbrev ProtocolSpec.FullTranscript.rtake` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:185](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L185) — Take the last `m ≤ n` rounds of a (full) transcript for a protocol specification `pSpec`

### `snd` (3 declarations, 2 files)

- `def ProtocolSpec.Transcript.snd` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:142](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L142) — The second half of a partial transcript for a concatenated protocol.
- `def ProtocolSpec.FullTranscript.snd` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:214](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L214) — The second half of a transcript for a concatenated protocol
- `def Interactive.OracleMap.snd` [ArkLib/Relation/OracleBundle.lean:188](../../../ArkLib/Relation/OracleBundle.lean#L188) — Keep the right side of a sum bundle.

### `toPlain` (3 declarations, 2 files)

- `def Interactive.KnowledgeStateFunction.toPlain` [ArkLib/Interactive/Choreo/KnowledgeToPlain.lean:293](../../../ArkLib/Interactive/Choreo/KnowledgeToPlain.lean#L293) — **The plain knowledge state function of `K`.** Let the extraction of `K` along every oracle transcri
- `def Interactive.OracleProtocolSpec.toPlain` [ArkLib/Interactive/Oracle/ToPlain.lean:77](../../../ArkLib/Interactive/Oracle/ToPlain.lean#L77) — The plain protocol of an oracle protocol: each oracle message of type `X` becomes a public message o
- `def Interactive.OracleVerifier.toPlain` [ArkLib/Interactive/Oracle/ToPlain.lean:664](../../../ArkLib/Interactive/Oracle/ToPlain.lean#L664) — The plain verifier of `protocol.toPlain` that makes the decision of `V`. Its input is a statement wi

### `toTranscript` (3 declarations, 2 files)

- `def Interactive.Readable.OracleTranscript.toTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:195](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L195) — The library form of a readable full transcript.
- `def Interactive.Readable.ViewTranscript.toTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:249](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L249) — The library form of a readable view, with the marker `()` at each oracle message.
- `def Interactive.Readable.Transcript.toTranscript` [ArkLib/Interactive/ProtocolSpec.lean:159](../../../ArkLib/Interactive/ProtocolSpec.lean#L159) — The library form of a readable transcript. Both forms list the same moves.

### `toTranscript_ofTranscript` (3 declarations, 2 files)

- `theorem Interactive.Readable.OracleTranscript.toTranscript_ofTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:224](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L224) — Converting a library full transcript to the readable form and back gives the same transcript.
- `theorem Interactive.Readable.ViewTranscript.toTranscript_ofTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:276](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L276) — Converting a library view to the readable form and back gives the same view.
- `theorem Interactive.Readable.Transcript.toTranscript_ofTranscript` [ArkLib/Interactive/ProtocolSpec.lean:182](../../../ArkLib/Interactive/ProtocolSpec.lean#L182) — Converting a library transcript to the readable form and back returns it.

### `value` (3 declarations, 2 files)

- `def Interactive.Choreo.VerifierComp.value` [ArkLib/Interactive/Choreo/Context.lean:298](../../../ArkLib/Interactive/Choreo/Context.lean#L298) — **The oracle interpreter without checks.** `prog.value route` answers queries as `VerifierComp.run`
- `def MemoryRead.value` [ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean:53](../../../ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean#L53) — (no docstring)
- `def MemoryWrite.value` [ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean:69](../../../ArkLib/ProofSystem/ConstraintSystem/MemoryChecking.lean#L69) — (no docstring)

### `AdaptiveProver` (2 declarations, 2 files)

- `structure Interactive.AdaptiveProver` [ArkLib/Interactive/Security/Adaptive.lean:64](../../../ArkLib/Interactive/Security/Adaptive.lean#L64) — A prover that chooses the input statement before interacting.
- `structure AdaptiveProver` [ArkLib/OracleReduction/InteractiveProof/Soundness.lean:38](../../../ArkLib/OracleReduction/InteractiveProof/Soundness.lean#L38) — The statement chooser and interactive prover share an oracle interface. The continuation receives th

### `Auxiliary` (2 declarations, 2 files)

- `abbrev Interactive.DuplexSponge.FixedWorld.Auxiliary` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/FixedWorld.lean:152](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/FixedWorld.lean#L152) — (no docstring)
- `abbrev Interactive.DuplexSponge.ProgrammingRoute.Auxiliary` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean:37](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean#L37) — Private draws, ambient queries, and the public statement hash share one auxiliary slot.

### `Bounded` (2 declarations, 2 files)

- `def Interactive.BadEventTree.Bounded` [ArkLib/Interactive/Security/RoundByRound/BadEvents.lean:159](../../../ArkLib/Interactive/Security/RoundByRound/BadEvents.lean#L159) — **The bad events are bounded by `ε`.** At every challenge node `c` and every transcript prefix compa
- `def AdaptiveGame.Bounded` [ArkLib/Security/Game.lean:107](../../../ArkLib/Security/Game.lean#L107) — Bound a failure event for each admissible adversary. Admissibility does not truncate runs.

### `BoundedAt` (2 declarations, 2 files)

- `def Interactive.StateFunction.BoundedAt` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:136](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L136) — Per-statement local challenge bound for a `StateFunction`. `rbrSoundnessUsing` holds iff some `State
- `abbrev Interactive.KnowledgeStateFunction.BoundedAt` [ArkLib/Interactive/Security/RoundByRound/Extraction.lean:501](../../../ArkLib/Interactive/Security/RoundByRound/Extraction.lean#L501) — `BoundedAtPrefixDraw` for a draw and an error per challenge node, which ignore the history.

### `BoundedAt.append` (2 declarations, 2 files)

- `theorem Interactive.KnowledgeStateFunction.BoundedAt.append` [ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean:349](../../../ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean#L349) — Bounds at one statement indexed by challenge node compose: if the prefix state function is bounded a
- `theorem Interactive.StateFunction.BoundedAt.append` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:422](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L422) — `BoundedAt` composes along `StateFunction.append` using `combineDraw` for both challenge distributio

### `CandidateCertificate` (2 declarations, 2 files)

- `structure ReedSolomon.ListDecoding.CandidateCertificate` [ArkLib/Data/CodingTheory/ReedSolomon/ListSpecification.lean:75](../../../ArkLib/Data/CodingTheory/ReedSolomon/ListSpecification.lean#L75) — A certified ambient polynomial candidate generator. It may return false positives, but it contains e
- `structure Finset.CandidateCertificate` [ArkLib/Data/Finset/Enumeration.lean:48](../../../ArkLib/Data/Finset/Enumeration.lean#L48) — A finite ambient candidate generator containing every embedded accepted output.

### `CapacityFresh` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.AbsorbTraceProof.CapacityFresh` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/AbsorbTrace.lean:111](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/AbsorbTrace.lean#L111) — A capacity has not occurred at either endpoint of the preceding trace.
- `def DuplexSpongeFS.CapacityBounds.CapacityFresh` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean:132](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean#L132) — A capacity has not occurred at either endpoint of the preceding trace.

### `ChallengeIdx` (2 declarations, 2 files)

- `def ProtocolSpec.ChallengeIdx` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:68](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L68) — Subtype of `Fin n` for the indices corresponding to challenges in a protocol specification
- `def ProtocolSpec.VectorSpec.ChallengeIdx` [ArkLib/OracleReduction/VectorIOR.lean:57](../../../ArkLib/OracleReduction/VectorIOR.lean#L57) — The type of indices for challenges in a `VectorSpec`.

### `ChallengeSampler` (2 declarations, 2 files)

- `abbrev FunctionalCommitment.ChallengeSampler` [ArkLib/Commitments/FunctionalCommitment/Security.lean:184](../../../ArkLib/Commitments/FunctionalCommitment/Security.lean#L184) — A challenge sampler draws the challenges of each opening protocol.
- `structure Interactive.DuplexSponge.ChallengeSampler` [ArkLib/Interactive/FiatShamir/DuplexSponge/Simulator.lean:30](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Simulator.lean#L30) — Executable conditional samplers for the decoder fibers at challenge nodes.

### `ChallengeSampler.uniform` (2 declarations, 2 files)

- `def FunctionalCommitment.ChallengeSampler.uniform` [ArkLib/Commitments/FunctionalCommitment/Security.lean:189](../../../ArkLib/Commitments/FunctionalCommitment/Security.lean#L189) — Sample fresh challenges with the uniform sampler from `Interactive.challengeQueryImpl` for each open
- `def Interactive.DuplexSponge.ChallengeSampler.uniform` [ArkLib/Interactive/FiatShamir/DuplexSponge/Simulator.lean:43](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Simulator.lean#L43) — Uniformly choose an encoded preimage at each challenge node using concrete enumerations.

### `Commitment` (2 declarations, 2 files)

- `abbrev ArkLib.Lattices.Ajtai.InnerOuter.Commitment` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean:146](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Scheme.lean#L146) — Inner-outer commitments live in the outer row space.
- `abbrev ArkLib.Lattices.Ajtai.Simple.Commitment` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean:39](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean#L39) — Commitments: row vectors over `Rq Φ`.

### `Complete` (2 declarations, 2 files)

- `def Interactive.StageChain.Provers.Complete` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:194](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L194) — **The provers are complete with error `ε`.** The chain of no stages is complete with every error. A
- `structure Whir.FoldingRound.Complete` [ArkLib/ProofSystem/Whir/FoldingRound.lean:272](../../../ArkLib/ProofSystem/Whir/FoldingRound.lean#L272) — The completeness identity for the first round of a level, for a product encoding `E`. * `column`: if

### `Consistent` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.BacktrackReplay.Consistent` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackReplay.lean:330](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackReplay.lean#L330) — The unanswered final input follows recorded input/output pairs.
- `def Whir.FoldingRound.Consistent` [ArkLib/ProofSystem/Whir/FoldingRound.lean:416](../../../ArkLib/ProofSystem/Whir/FoldingRound.lean#L416) — The word `f` is consistent with the message `m` under the challenges `hist`: folding the column of `

### `ConstraintSystem` (2 declarations, 2 files)

- `structure ConstraintSystem` [ArkLib/ProofSystem/ConstraintSystem/Basic.lean:47](../../../ArkLib/ProofSystem/ConstraintSystem/Basic.lean#L47) — An indexed relation whose statements are split into clear and oracle data.
- `def Plonk.ConstraintSystem` [ArkLib/ProofSystem/ConstraintSystem/Plonk.lean:116](../../../ArkLib/ProofSystem/ConstraintSystem/Plonk.lean#L116) — A Plonk constraint system is a vector of `numGates` gates, each parametrized by the underlying ring

### `Domain` (2 declarations, 2 files)

- `structure FiniteDomainQuotient.Domain` [ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:240](../../../ArkLib/Data/Polynomial/FiniteDomainQuotient.lean#L240) — A finite domain whose nodal polynomial has a certified evaluation function. A verifier uses `evalNod
- `inductive Air.Domain` [ArkLib/ProofSystem/ConstraintSystem/Air.lean:149](../../../ArkLib/ProofSystem/ConstraintSystem/Air.lean#L149) — The rows a constraint applies to.

### `Draw` (2 declarations, 2 files)

- `abbrev FunctionalCommitment.JointBinding.Draw` [ArkLib/Commitments/FunctionalCommitment/JointBinding.lean:62](../../../ArkLib/Commitments/FunctionalCommitment/JointBinding.lean#L62) — The sampler draws a value for each challenge occurrence in the protocol spec.
- `abbrev Interactive.Choreo.Draw` [ArkLib/Interactive/Choreo/Draw.lean:83](../../../ArkLib/Interactive/Choreo/Draw.lean#L83) — **A challenge sampler for the protocol `p`**: a program that draws the challenge at each challenge n

### `FunctionBindingAdversary` (2 declarations, 2 files)

- `structure Commitment.FunctionBindingAdversary` [ArkLib/Commitments/Functional/Basic.lean:298](../../../ArkLib/Commitments/Functional/Basic.lean#L298) — An adversary in the function binding game returns a commitment `cm`, and for each index in `Fin L`,
- `abbrev KZG.FunctionBindingAdversary` [ArkLib/Commitments/Functional/KZG/Security.lean:104](../../../ArkLib/Commitments/Functional/KZG/Security.lean#L104) — A function-binding adversary receives the committer and verifier keys and returns a commitment and a

### `Generator` (2 declarations, 2 files)

- `abbrev CoreDefinitions.Generator` [ArkLib/Data/CodingTheory/ProximityGenerator/Basic.lean:65](../../../ArkLib/Data/CodingTheory/ProximityGenerator/Basic.lean#L65) — The type of generators, where a generator `G` over a field `F` with output size `ℓ` is a function th
- `structure Fri.Spec.Extractor.Generator` [ArkLib/ProofSystem/Fri/Spec/Extraction/Generator.lean:61](../../../ArkLib/ProofSystem/Fri/Spec/Extraction/Generator.lean#L61) — The two field values used to generate a smooth coset domain.

### `HonestVerifierSimulator` (2 declarations, 2 files)

- `abbrev Interactive.HonestVerifierSimulator` [ArkLib/Interactive/Security/ZeroKnowledge.lean:40](../../../ArkLib/Interactive/Security/ZeroKnowledge.lean#L40) — A simulator samples an honest-verifier view from the input statement alone, or returns `none`. Its t
- `abbrev Reduction.HonestVerifierSimulator` [ArkLib/OracleReduction/InteractiveProof/ZeroKnowledge.lean:78](../../../ArkLib/OracleReduction/InteractiveProof/ZeroKnowledge.lean#L78) — **[CO25, Definition 7.3]** The simulator `S(𝕩)` takes a statement and returns a verifier view.

### `InputStatement` (2 declarations, 2 files)

- `abbrev Spartan.Batching.InputStatement` [ArkLib/ProofSystem/Spartan/Context.lean:40](../../../ArkLib/ProofSystem/Spartan/Context.lean#L40) — The row claims and first sumcheck terminal statement, fixed before batching.
- `def Sumcheck.Spec.InputStatement` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:123](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L123) — The input statement for sum-check, which just consists of the target value for the sum

### `Invariant` (2 declarations, 2 files)

- `structure Interactive.DuplexSponge.HonestFreshness.Invariant` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestFreshness.lean:40](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestFreshness.lean#L40) — The post-warmup invariant needed for fresh permutation installation.
- `structure DuplexSpongeFS.CapacityBounds.Invariant` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean:230](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean#L230) — The established invariant after the first fresh answer or programming call.

### `Invariant.of_capacity_eq` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.HonestFreshness.Invariant.of_capacity_eq` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestFreshness.lean:44](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestFreshness.lean#L44) — (no docstring)
- `theorem DuplexSpongeFS.CapacityBounds.Invariant.of_capacity_eq` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean:236](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean#L236) — In particular, rate overwrites between calls do not affect the established invariant.

### `IsAffineExceptional.anti_loss` (2 declarations, 2 files)

- `theorem ReedMuller.IsAffineExceptional.anti_loss` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:329](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L329) — An exceptional candidate stays exceptional for a smaller agreement loss.
- `theorem ReedSolomon.IsAffineExceptional.anti_loss` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:283](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L283) — An affine exceptional candidate stays exceptional for a smaller agreement loss.

### `IsAffineExceptional.anti_threshold` (2 declarations, 2 files)

- `theorem ReedMuller.IsAffineExceptional.anti_threshold` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:336](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L336) — An exceptional candidate stays exceptional for a smaller agreement threshold.
- `theorem ReedSolomon.IsAffineExceptional.anti_threshold` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:289](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L289) — An affine exceptional candidate stays exceptional for a smaller agreement threshold.

### `IsAffinePersistent` (2 declarations, 2 files)

- `def ReedMuller.IsAffinePersistent` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean:90](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean#L90) — `P` is persistent at threshold `B` for the coefficient vector `α`. That is, a rational function `G =
- `def ReedSolomon.IsAffinePersistent` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean:89](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean#L89) — `P` is persistent at threshold `B` for challenge `(α, β)` if a rational function `G = H / L` agrees

### `IsEqualDegreeExceptional` (2 declarations, 2 files)

- `def ReedSolomon.Computable.IsEqualDegreeExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean:302](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean#L302) — `P` is exceptional for the equal-degree challenge `(θ, α, β)` at threshold `A` and loss `s`. The sub
- `def ReedSolomon.IsEqualDegreeExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegree.lean:82](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegree.lean#L82) — The challenge `(θ, α, β)` makes `P` exceptional for the equal-degree combiner. `P` has degree at mos

### `IsLinearClaimExceptional` (2 declarations, 2 files)

- `def ReedSolomon.IsLinearClaimExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaims.lean:110](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaims.lean#L110) — `P` is exceptional for the linear-claim combiner at `(θ, α, β)` with prover message `c`. `P` has deg
- `def ReedSolomon.Computable.IsLinearClaimExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsExact.lean:56](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsExact.lean#L56) — A bounded candidate is exceptional if it agrees, satisfies the combined claim, and every bounded wit

### `IsLossWitness` (2 declarations, 2 files)

- `def ReedMuller.IsLossWitness` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:218](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L218) — `P = F₀ + L G₀`, with at most `s` points of agreement loss.
- `def ReedSolomon.IsLossWitness` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:148](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L148) — `P = F₀ + L G₀`, with at most `s` points of agreement loss.

### `IsScalarExceptional` (2 declarations, 2 files)

- `def ReedSolomon.IsScalarExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:166](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L166) — `P` is exceptional for the scalar challenge `α` at threshold `A` and loss `s`. It has degree at most
- `def ReedSolomon.Computable.IsScalarExceptional` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean:232](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean#L232) — `P` is exceptional for the scalar challenge `α` at threshold `A` and loss `s`. The subtype `degreeLT

### `Layout` (2 declarations, 2 files)

- `structure Interactive.Legacy.Layout` [ArkLib/Interactive/Legacy/Prover.lean:56](../../../ArkLib/Interactive/Legacy/Prover.lean#L56) — A legacy protocol laid out as a chain of interaction-layer nodes, one per round: round `j` is the no
- `structure CoordinateWise.Layout` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean:104](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean#L104) — The layout of one vector challenge: a sequence of blocks. The extractor branches as a nested tree ac

### `LiftedWitness` (2 declarations, 2 files)

- `abbrev ArkLib.Lattices.Ajtai.InnerOuter.LiftedWitness` [ArkLib/Commitments/Functional/Hachi/RingSwitch/Reduction.lean:140](../../../ArkLib/Commitments/Functional/Hachi/RingSwitch/Reduction.lean#L140) — Hachi Eq. (21)'s lifted witness: the `R^lin` witness `z ∈ Rq^μ` and one quotient polynomial per row
- `structure RingSwitching.Lift.LiftedWitness` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:84](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L84) — The lifted witness of `Lift`: the `S`-witness `z` of the linear relation and one **computable** quot

### `MLE` (2 declarations, 2 files)

- `def MvPolynomial.MLE` [ArkLib/Data/MvPolynomial/Multilinear.lean:158](../../../ArkLib/Data/MvPolynomial/Multilinear.lean#L158) — Multilinear extension of evaluations on the `σ`-indexed hypercube, where the evaluations are represe
- `def CPoly.CMvPolynomial.MLE` [ArkLib/ToCompPoly/Multivariate/Eq.lean:114](../../../ArkLib/ToCompPoly/Multivariate/Eq.lean#L114) — **The multilinear extension of a table on the Boolean cube**, as a computable polynomial: the sum ov

### `MessageIdx` (2 declarations, 2 files)

- `def ProtocolSpec.MessageIdx` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:52](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L52) — Subtype of `Fin n` for the indices corresponding to messages in a protocol specification
- `def ProtocolSpec.VectorSpec.MessageIdx` [ArkLib/OracleReduction/VectorIOR.lean:53](../../../ArkLib/OracleReduction/VectorIOR.lean#L53) — The type of indices for messages in a `VectorSpec`.

### `Msg` (2 declarations, 2 files)

- `abbrev Whir.ACFY24.Msg` [ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean:72](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean#L72) — A message with one field element per Boolean input of length `b`.
- `abbrev Whir.CandidateSearch.Msg` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:73](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L73) — The input message of fold round `j`.

### `N_pos` (2 declarations, 2 files)

- `theorem Plonk.Index.N_pos` [ArkLib/ProofSystem/Plonk/Index.lean:103](../../../ArkLib/ProofSystem/Plonk/Index.lean#L103) — The domain has at least one row. The nodal polynomial of the rows is then `X ^ N - 1`.
- `lemma SpongeSize.N_pos` [ArkLib/Security/DuplexSponge/Sponge.lean:71](../../../ArkLib/Security/DuplexSponge/Sponge.lean#L71) — (no docstring)

### `Node` (2 declarations, 2 files)

- `def Interactive.Node` [ArkLib/Interactive/ProtocolSpec.lean:217](../../../ArkLib/Interactive/ProtocolSpec.lean#L217) — The nodes of a protocol tree. A node is the root or a node of the subtree after one branch of the ro
- `inductive Sumcheck.Node` [ArkLib/ProofSystem/Sumcheck/Codec.lean:88](../../../ArkLib/ProofSystem/Sumcheck/Codec.lean#L88) — **A node of a round rule**: a point `x` of `R`, where a polynomial takes its value `g(x)`, or `∞`, w

### `NondegenerateRounds` (2 declarations, 2 files)

- `structure Interactive.DuplexSponge.NondegenerateRounds` [ArkLib/Interactive/FiatShamir/DuplexSponge/Nondegeneracy.lean:60](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Nondegeneracy.lean#L60) — Moves alternate along every path, and each prover message occupies at least one encoded unit, ensuri
- `structure DuplexSpongeFS.NondegenerateRounds` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Nondegeneracy.lean:57](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Nondegeneracy.lean#L57) — A schedule whose encoded prover messages are nonempty and whose verifier messages are never adjacent

### `OStmtOut` (2 declarations, 2 files)

- `abbrev QuotientZeroTest.OStmtOut` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:55](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L55) — No polynomial oracles remain after the acceptance check.
- `def Sumcheck.Spec.SingleRound.Simple.OStmtOut` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:219](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L219) — (no docstring)

### `OracleMessage` (2 declarations, 2 files)

- `def Interactive.OracleMessage` [ArkLib/Interactive/Oracle/Message.lean:79](../../../ArkLib/Interactive/Oracle/Message.lean#L79) — The type of the oracle message at each oracle node of a completed path: the type `X` of the node `or
- `def ProtocolSpec.OracleMessage` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:739](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L739) — The type of messages that are received as oracles

### `OracleProof` (2 declarations, 2 files)

- `abbrev Interactive.OracleProof` [ArkLib/Interactive/Oracle/Reduction.lean:81](../../../ArkLib/Interactive/Oracle/Reduction.lean#L81) — An oracle proof: an oracle reduction whose verifier only accepts or rejects, has no output oracles,
- `def OracleProof` [ArkLib/OracleReduction/Basic.lean:726](../../../ArkLib/OracleReduction/Basic.lean#L726) — An **interactive oracle proof (IOP)** is an interactive oracle reduction where the output statement

### `OracleReduction.append` (2 declarations, 2 files)

- `def Interactive.OracleReduction.append` [ArkLib/Interactive/Composition/Reduction.lean:284](../../../ArkLib/Interactive/Composition/Reduction.lean#L284) — Sequential composition of oracle reductions. The prefix reduction `R₁` ends with its prover outputti
- `def OracleReduction.append` [ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean:712](../../../ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean#L712) — Sequential composition of oracle reductions is just the sequential composition of the oracle provers

### `OracleReduction.run` (2 declarations, 2 files)

- `def Interactive.OracleReduction.run` [ArkLib/Interactive/Oracle/Reduction.lean:101](../../../ArkLib/Interactive/Oracle/Reduction.lean#L101) — `OracleReduction.runOutcome` with rejection as failure of `OptionT`: an accepted run returns the tra
- `def OracleReduction.run` [ArkLib/OracleReduction/Execution.lean:409](../../../ArkLib/OracleReduction/Execution.lean#L409) — Run an interactive oracle reduction. Returns the full transcript, the output statement and witness,

### `OracleState` (2 declarations, 2 files)

- `def RingSwitching.Packing.Head.OracleState` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:139](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L139) — The original source before the message, its packed polynomial afterwards, then the challenge.
- `def RingSwitching.Packing.ProductSumcheck.Round.OracleState` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:55](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L55) — The first two states keep the original input and polynomial; the last also records c.

### `OracleVerifier` (2 declarations, 2 files)

- `structure Interactive.OracleVerifier` [ArkLib/Interactive/Oracle/Verifier.lean:94](../../../ArkLib/Interactive/Oracle/Verifier.lean#L94) — An oracle verifier of the oracle protocol `protocol`. It acts only after the interaction: its decisi
- `structure OracleVerifier` [ArkLib/OracleReduction/Basic.lean:358](../../../ArkLib/OracleReduction/Basic.lean#L358) — An **(oracle) verifier** of an interactive **oracle** reduction consists of: - an oracle computation

### `OracleVerifier.run` (2 declarations, 2 files)

- `def Interactive.OracleVerifier.run` [ArkLib/Interactive/Oracle/Verifier.lean:196](../../../ArkLib/Interactive/Oracle/Verifier.lean#L196) — Run the oracle verifier `V` on the input statement `stmt` and input oracle data `data` against `prov
- `def OracleVerifier.run` [ArkLib/OracleReduction/Execution.lean:145](../../../ArkLib/OracleReduction/Execution.lean#L145) — Run the oracle verifier in the interactive protocol. Returns the verifier's output, including both t

### `OutputOracleStatement` (2 declarations, 2 files)

- `def ToyProblem.Spec.OutputOracleStatement` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:198](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L198) — Output oracle statement: the IOR has no output oracle component.
- `def ToyProblem.SimplifiedIOR.OutputOracleStatement` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:99](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L99) — Output oracle statement: the single combined codeword `f_new := f₁ + γ • f₂ : ι → A`.

### `OutputWitness` (2 declarations, 2 files)

- `def ToyProblem.Spec.OutputWitness` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:205](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L205) — Output witness: empty.
- `def ToyProblem.SimplifiedIOR.OutputWitness` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:109](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L109) — Output witness for C6.9: the combined message `M_new := M₁ + γ·M₂`.

### `Params` (2 declarations, 2 files)

- `structure Poseidon2.Params` [ArkLib/Data/Hash/Poseidon2.lean:420](../../../ArkLib/Data/Hash/Poseidon2.lean#L420) — Parameters for the Poseidon2 round function over the KoalaBear field. The size and round-count condi
- `structure StirIOP.Params` [ArkLib/ProofSystem/Stir/MainThm.lean:82](../../../ArkLib/ProofSystem/Stir/MainThm.lean#L82) — **Per‑round protocol parameters:** For a fixed depth `M`, the reduction runs `M + 1` rounds. In roun

### `ProtocolSpec` (2 declarations, 2 files)

- `abbrev Interactive.ProtocolSpec` [ArkLib/Interactive/ProtocolSpec.lean:84](../../../ArkLib/Interactive/ProtocolSpec.lean#L84) — A plain protocol spec: the order in which an interaction's moves happen and the type of each move. A
- `structure ProtocolSpec` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:31](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L31) — A protocol specification for an interactive protocol with `n` steps consists of: - A vector of direc

### `Records` (2 declarations, 2 files)

- `inductive Interactive.DuplexSponge.SpongeTable.Records` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackChain.lean:471](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackChain.lean#L471) — The full occurrence log and sampled table arise from the same sequence of queries. Both lists store
- `def Interactive.DuplexSponge.BacktrackReplay.Records` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackReplay.lean:102](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackReplay.lean#L102) — The replay holds exactly the permutation inputs and answers of the remaining operations. The final i

### `Reduction.append` (2 declarations, 2 files)

- `def Interactive.Reduction.append` [ArkLib/Interactive/Composition/Reduction.lean:129](../../../ArkLib/Interactive/Composition/Reduction.lean#L129) — Sequential composition of reductions. The prefix reduction `R₁` ends with its prover outputting an i
- `def Reduction.append` [ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean:243](../../../ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean#L243) — Compose the component provers and verifiers of two reductions.

### `Reduction.fiatShamir` (2 declarations, 2 files)

- `def Interactive.Reduction.fiatShamir` [ArkLib/Interactive/FiatShamir/Compiler.lean:57](../../../ArkLib/Interactive/FiatShamir/Compiler.lean#L57) — Compile a reduction by running its prover against the keyed challenge oracle and sending the resulti
- `def Reduction.fiatShamir` [ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Construction.lean:209](../../../ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Construction.lean#L209) — Basic Fiat–Shamir for a reduction, keyed by the input statement.

### `Reduction.liftContext` (2 declarations, 2 files)

- `def Interactive.Reduction.liftContext` [ArkLib/Interactive/LiftContext.lean:123](../../../ArkLib/Interactive/LiftContext.lean#L123) — Lift both parties of a reduction along a context lens.
- `def Reduction.liftContext` [ArkLib/OracleReduction/LiftContext/Reduction.lean:94](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L94) — The outer reduction after lifting is the combination of the lifting of the prover and verifier

### `Reduction.run` (2 declarations, 2 files)

- `def Interactive.Reduction.run` [ArkLib/Interactive/Execution.lean:253](../../../ArkLib/Interactive/Execution.lean#L253) — `Reduction.runOutcome` with rejection as failure of `OptionT`: an accepted run returns the transcrip
- `def Reduction.run` [ArkLib/OracleReduction/Execution.lean:167](../../../ArkLib/OracleReduction/Execution.lean#L167) — An execution of an interactive reduction on a given initial statement and witness. Consists of first

### `SRExtractor` (2 declarations, 2 files)

- `structure Interactive.SRExtractor` [ArkLib/Interactive/Security/StateRestoration/Game.lean:240](../../../ArkLib/Interactive/Security/StateRestoration/Game.lean#L240) — A straight-line extractor takes the statement, selected path, completed transcript, converted output
- `abbrev IP.SRExtractor` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:1194](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L1194) — An ordinary non-rewinding SR extractor computes `E(𝕩, τ, T, tr_sr)` from the original statement, cho

### `SRProver` (2 declarations, 2 files)

- `abbrev Interactive.SRProver` [ArkLib/Interactive/Security/StateRestoration/Game.lean:164](../../../ArkLib/Interactive/Security/StateRestoration/Game.lean#L164) — A prover that chooses the input statement, the path of prover messages and its output.
- `abbrev IP.SRProver` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:1179](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L1179) — An SR adversary returns `((𝕩, τ), α)`: the statement, chosen salt, and prover messages. It queries t

### `Safe` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.ReplayWarmup.Safe` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ReplayWarmup.lean:379](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ReplayWarmup.lean#L379) — No replay error remains at the end of the tagged traversal.
- `def Fri.FoldTrace.Safe` [ArkLib/ProofSystem/Fri/QuerySoundness.lean:76](../../../ArkLib/ProofSystem/Fri/QuerySoundness.lean#L76) — None of the folding challenges has lost the ability to lift large agreement sets.

### `Slot` (2 declarations, 2 files)

- `def CubicStaircase.Slot` [ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean:57](../../../ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean#L57) — A slot is a total degree `s < ⌈L⌉₊`, a first weight-`D` exponent `b₀ ≤ s`, and a weight-one exponent
- `def QuadraticStaircase.Slot` [ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean:55](../../../ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean#L55) — A slot is a weight-`D` exponent `u < ⌈L⌉₊` and a weight-one exponent `x < ⌈D * (L - u)⌉₊`.

### `Slot.exponents` (2 declarations, 2 files)

- `def CubicStaircase.Slot.exponents` [ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean:73](../../../ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean#L73) — The exponent triple `(x, b₀, s - b₀)` of a slot.
- `def QuadraticStaircase.Slot.exponents` [ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean:70](../../../ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean#L70) — The exponent pair `(x, u)` of a slot, weight-one exponent first.

### `Slot.exponents_injective` (2 declarations, 2 files)

- `theorem CubicStaircase.Slot.exponents_injective` [ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean:77](../../../ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean#L77) — Distinct slots have distinct exponent triples: `s` is recovered as `b₀ + b₁`.
- `theorem QuadraticStaircase.Slot.exponents_injective` [ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean:74](../../../ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean#L74) — Distinct slots have distinct exponent pairs.

### `Slot.weighted_degree_lt` (2 declarations, 2 files)

- `theorem CubicStaircase.Slot.weighted_degree_lt` [ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean:90](../../../ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean#L90) — The exponent triple `(x, b₀, b₁)` of a slot satisfies `x + D * (b₀ + b₁) < D * L`.
- `theorem QuadraticStaircase.Slot.weighted_degree_lt` [ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean:82](../../../ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean#L82) — The exponent pair `(x, u)` of a slot satisfies `x + D * u < D * L`.

### `State` (2 declarations, 2 files)

- `structure Interactive.DuplexSponge.D2SQuery.State` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean:58](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean#L58) — All public query occurrences, newest first, together with unrealized rate tails.
- `abbrev Interactive.DuplexSponge.LazyTable.State` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean:35](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean#L35) — (no docstring)

### `StmtIn` (2 declarations, 2 files)

- `def Sumcheck.Spec.StmtIn` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:149](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L149) — The input statement for the (full) sum-check protocol, which contains only the target sum value
- `def Sumcheck.Spec.SingleRound.Simple.StmtIn` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:210](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L210) — (no docstring)

### `Target` (2 declarations, 2 files)

- `abbrev Interactive.DuplexSponge.FixedWorld.Target` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/FixedWorld.lean:154](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/FixedWorld.lean#L154) — (no docstring)
- `abbrev Interactive.DuplexSponge.ProgrammingRoute.Target` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean:43](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammingRoute.lean#L43) — (no docstring)

### `Vanishes` (2 declarations, 2 files)

- `def NestedEvaluationTree.Vanishes` [ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean:81](../../../ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean#L81) — An evaluation function vanishes at every leaf point of an evaluation tree. At a node, the selected c
- `def EvaluationDomain.Vanishes` [ArkLib/Data/Polynomial/EvaluationDomain.lean:160](../../../ArkLib/Data/Polynomial/EvaluationDomain.lean#L160) — The polynomial `p` vanishes at every node of the domain.

### `Verifier.append` (2 declarations, 2 files)

- `def Interactive.Verifier.append` [ArkLib/Interactive/Composition.lean:142](../../../ArkLib/Interactive/Composition.lean#L142) — The plain verifier of `protocol₁.append protocol₂`. It decides once the whole interaction has finish
- `def Verifier.append` [ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean:236](../../../ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean#L236) — Run the first verifier on the transcript prefix, then pass its output statement to the second verifi

### `Verifier.duplexSpongeFiatShamir` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir` [ArkLib/Interactive/FiatShamir/DuplexSponge/Compiler.lean:118](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Compiler.lean#L118) — Expose the same verifier in the full public hash and forward/inverse permutation interface used by a
- `def Verifier.duplexSpongeFiatShamir` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean:216](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean#L216) — **[CO25, Construction 4.3]** Embed the forward-only verifier in the shared oracle specification used

### `Verifier.duplexSpongeFiatShamirForward` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward` [ArkLib/Interactive/FiatShamir/DuplexSponge/Compiler.lean:105](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Compiler.lean#L105) — The verifier uses the forward hash/permutation interface and the source verifier's decision on the r
- `def Verifier.duplexSpongeFiatShamirForward` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean:204](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean#L204) — **[CO25, Construction 4.3]** Salted DSFS verifier with forward-only sponge access. Lives at `oSpec +

### `Verifier.liftContext` (2 declarations, 2 files)

- `def Interactive.Verifier.liftContext` [ArkLib/Interactive/LiftContext.lean:115](../../../ArkLib/Interactive/LiftContext.lean#L115) — Decide with the inner verifier on the projected statement and lift an accepted output.
- `def Verifier.liftContext` [ArkLib/OracleReduction/LiftContext/Reduction.lean:83](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L83) — The outer verifier after lifting invokes the inner verifier on the projected input, and lifts the ou

### `Verifier.run` (2 declarations, 2 files)

- `def Interactive.Verifier.run` [ArkLib/Interactive/Execution.lean:138](../../../ArkLib/Interactive/Execution.lean#L138) — Run the verifier `V` on the input statement `stmt` against the prover `p`. The prover plays the prot
- `def Verifier.run` [ArkLib/OracleReduction/Execution.lean:137](../../../ArkLib/OracleReduction/Execution.lean#L137) — Run the (non-oracle) verifier in an interactive reduction. It takes in the input statement and the t

### `Word` (2 declarations, 2 files)

- `abbrev Code.Word` [ArkLib/Data/CodingTheory/InterleavedCode.lean:107](../../../ArkLib/Data/CodingTheory/InterleavedCode.lean#L107) — A word is a vector (ι → A)
- `abbrev Whir.ACFY24.Word` [ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean:75](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean#L75) — A committed word with `2 ^ n` columns of height `2 ^ k`.

### `absorb` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.BacktrackReplay.absorb` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/Backtrack.lean:90](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/Backtrack.lean#L90) — Recover an absorb's units from the recorded inputs, advancing the actual absorb cursor. Empty input
- `def DuplexSponge.absorb` [ArkLib/Security/DuplexSponge/Sponge.lean:225](../../../ArkLib/Security/DuplexSponge/Sponge.lean#L225) — **[CO25, Construction 3.3]** Absorb a list of symbols by overwriting the rate. Permute whenever the

### `absorb_squeezePos` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.BacktrackReplay.absorb_squeezePos` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackReplay.lean:315](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackReplay.lean#L315) — An absorb leaves a full squeeze cursor if it writes any units, or the cursor was full already. This
- `theorem Interactive.DuplexSponge.ProgrammedHonestSponge.absorb_squeezePos` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedHonestSponge.lean:144](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedHonestSponge.lean#L144) — Absorption leaves the squeeze cursor exhausted when the input is nonempty or the cursor was already

### `accumulatorDenominator` (2 declarations, 2 files)

- `def Plonk.accumulatorDenominator` [ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean:37](../../../ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean#L37) — The denominator product, using Mathlib's noncomputable polynomial arithmetic.
- `def Plonk.Computable.accumulatorDenominator` [ArkLib/ProofSystem/Plonk/Accumulator/Computable.lean:33](../../../ArkLib/ProofSystem/Plonk/Accumulator/Computable.lean#L33) — Compute the denominator product from the wire and permutation polynomials.

### `accumulatorNumerator` (2 declarations, 2 files)

- `def Plonk.accumulatorNumerator` [ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean:32](../../../ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean#L32) — The numerator product, using Mathlib's noncomputable polynomial arithmetic.
- `def Plonk.Computable.accumulatorNumerator` [ArkLib/ProofSystem/Plonk/Accumulator/Computable.lean:28](../../../ArkLib/ProofSystem/Plonk/Accumulator/Computable.lean#L28) — Compute the numerator product from the three wire polynomials.

### `aeval_optionEquivRight_symm` (2 declarations, 2 files)

- `theorem ReedSolomon.aeval_optionEquivRight_symm` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/ComponentDimension.lean:374](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/ComponentDimension.lean#L374) — Evaluating a flattened source polynomial first evaluates its polynomial coefficients at the challeng
- `theorem MvPolynomial.aeval_optionEquivRight_symm` [ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean:169](../../../ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean#L169) — Evaluating the inverse flattened-variable equivalence first evaluates the distinguished polynomial v

### `affineMcaError` (2 declarations, 2 files)

- `def ReedMuller.affineMcaError` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:253](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L253) — The worst-case probability that some candidate is exceptional for a uniform `α ∈ F^{k+1}`. The worst
- `def ReedSolomon.affineMcaError` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:179](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L179) — The supremum over received word pairs `(f, g)` of the probability that some candidate is exceptional

### `affineMcaError_eq_iSup_prob` (2 declarations, 2 files)

- `theorem ReedMuller.affineMcaError_eq_iSup_prob` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Probability.lean:60](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Probability.lean#L60) — The Reed–Muller counting error is the worst-case native probability of exceptionality.
- `theorem ReedSolomon.affineMcaError_eq_iSup_prob` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean:164](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean#L164) — The affine counting error is the worst-case native probability of exceptionality.

### `affineMcaError_le` (2 declarations, 2 files)

- `theorem ReedMuller.affineMcaError_le` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean:330](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean#L330) — The Reed–Muller error is at most `4 / (η qᵏ) + 2⁶ᵏ⁺⁸ nᵏ⁺¹ / (ρᵏ⁺² η⁴ᵏ⁺⁶ qᵏ⁺¹)`. Let `K₀ ⊆ F` be fini
- `theorem ReedSolomon.affineMcaError_le` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean:392](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean#L392) — With one point of loss, the affine MCA error is at most `4 / (η q) + 2¹⁴ n² / (ρ³ η¹⁰ q²)`. Here `n`

### `affineMcaError_le_of_forall_exists` (2 declarations, 2 files)

- `theorem ReedMuller.affineMcaError_le_of_forall_exists` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:288](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L288) — A uniform count of exceptional coefficient vectors bounds the error. Suppose every word pair has a s
- `theorem ReedSolomon.affineMcaError_le_of_forall_exists` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:224](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L224) — If every word pair has a set of at most `B` challenges containing every affine exceptional challenge

### `affineMcaError_le_of_interpolation` (2 declarations, 2 files)

- `theorem ReedMuller.affineMcaError_le_of_interpolation` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean:171](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean#L171) — The Reed–Muller error at loss `e` is at most `(ℓ max q (n choose (k + 1)) + K) / qᵏ⁺¹`. Let `K₀ ⊆ F`
- `theorem ReedSolomon.affineMcaError_le_of_interpolation` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean:243](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean#L243) — The affine error at loss one and threshold `A = ⌈(√ρ + η)n⌉` is at most `ENNReal.ofReal ((J max q (n

### `affineMcaError_le_one` (2 declarations, 2 files)

- `theorem ReedMuller.affineMcaError_le_one` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:315](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L315) — The Reed–Muller error is at most one.
- `theorem ReedSolomon.affineMcaError_le_one` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:261](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L261) — The affine error is at most one.

### `affineMultiplier_injective` (2 declarations, 2 files)

- `theorem ReedMuller.affineMultiplier_injective` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:121](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L121) — Distinct coefficient vectors give distinct multipliers.
- `theorem ReedSolomon.affineMultiplier_injective` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:89](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L89) — Distinct pairs `(α, β)` give distinct lines `α + β X`.

### `affinePersistenceSet` (2 declarations, 2 files)

- `def ReedMuller.affinePersistenceSet` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean:63](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean#L63) — The agreement points of `P` with `f + L_α g` where `L_σ` does not vanish and `H = L_σ g`.
- `def ReedSolomon.affinePersistenceSet` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean:70](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean#L70) — The agreement points of `P` where `L` does not vanish and `H = L g`.

### `afterChallenge` (2 declarations, 2 files)

- `def RingSwitching.Packing.Head.afterChallenge` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:334](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L334) — After the challenge, retain acceptance and the derived product-sumcheck relation.
- `def RingSwitching.Packing.ProductSumcheck.Round.afterChallenge` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:40](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L40) — After sampling, the local guard and next residual-sum relation hold.

### `agree` (2 declarations, 2 files)

- `def Code.agree` [ArkLib/Data/CodingTheory/Basic/Distance.lean:177](../../../ArkLib/Data/CodingTheory/Basic/Distance.lean#L177) — The number of positions at which the two words `u` and `v` agree.
- `def ProximityGap.WeightedAgreement.agree` [ArkLib/Data/CodingTheory/ProximityGap/Basic.lean:268](../../../ArkLib/Data/CodingTheory/ProximityGap/Basic.lean#L268) — Relative `μ`-agreement between words `u` and `v`.

### `agreementLoss` (2 declarations, 2 files)

- `def ReedMuller.agreementLoss` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:203](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L203) — The agreement points of `P` with `f + L g` where `F₀ ≠ f` or `G₀ ≠ g`.
- `def ReedSolomon.agreementLoss` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:133](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L133) — The agreement points of `P` with `f + L g` where `F₀ ≠ f` or `G₀ ≠ g`.

### `answer_eq_eval` (2 declarations, 2 files)

- `theorem RandomEvaluation.answer_eq_eval` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:38](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L38) — An evaluation query to a polynomial is answered by its value at the query point.
- `theorem CompPoly.CPolynomial.DegreeLT.answer_eq_eval` [ArkLib/Relation/OracleInterface/CPolynomial.lean:65](../../../ArkLib/Relation/OracleInterface/CPolynomial.lean#L65) — The answer of a polynomial of degree less than `d` to the query `z` is the value at `z` of its Mathl

### `appendProgramAlong` (2 declarations, 2 files)

- `def Interactive.OracleVerifier.appendProgramAlong` [ArkLib/Interactive/Choreo/MeasuredKnowledge.lean:206](../../../ArkLib/Interactive/Choreo/MeasuredKnowledge.lean#L206) — **The composed program along a fixed transcript `tr₁ ++ tr₂`** of `appendKnowledgeStateFunction`: `M
- `def Interactive.KnowledgeStateFunction.MeasuredStages.appendProgramAlong` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:716](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L716) — **The composed program along a fixed transcript `tr₁ ++ tr₂`**: the stage programs of `S₂ tr₁` along

### `appendProgramAlong_budget` (2 declarations, 2 files)

- `theorem Interactive.OracleVerifier.appendProgramAlong_budget` [ArkLib/Interactive/Choreo/MeasuredKnowledge.lean:220](../../../ArkLib/Interactive/Choreo/MeasuredKnowledge.lean#L220) — **The budget of `appendProgramAlong`** is the budget of `S₁` along `tr₁` plus the budget of `S₂ tr₁.
- `theorem Interactive.KnowledgeStateFunction.MeasuredStages.appendProgramAlong_budget` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:736](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L736) — **The budget of `appendProgramAlong`** is the budget of `S₁` along `tr₁` plus the budget of `S₂ tr₁`

### `appendRoute` (2 declarations, 2 files)

- `def Interactive.Legacy.appendRoute` [ArkLib/Interactive/Legacy/SpecAppend.lean:64](../../../ArkLib/Interactive/Legacy/SpecAppend.lean#L64) — Route the message queries of an appended spec to the handlers of its two halves.
- `def Whir.ACFY24.appendRoute` [ArkLib/ProofSystem/Whir/Instances/ACFY24.lean:346](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24.lean#L346) — Compose two routing rules at the path boundary between two stages.

### `appendToFun` (2 declarations, 2 files)

- `def Interactive.KnowledgeStateFunction.appendToFun` [ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean:275](../../../ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean#L275) — Before the seam the composite state requires a prefix witness with true state. After the seam it is
- `def Interactive.StateFunction.appendToFun` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:279](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L279) — The predicate of `StateFunction.append`: uses `F₁` strictly inside the prefix, and switches to `F₂ t

### `appendToFun_root` (2 declarations, 2 files)

- `theorem Interactive.KnowledgeStateFunction.appendToFun_root` [ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean:465](../../../ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean#L465) — If a true suffix root state extracts a valid prefix output witness, the composite root state implies
- `theorem Interactive.StateFunction.appendToFun_root` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:311](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L311) — A true composite root state implies a true prefix root state (using the seam condition at a `.pure (

### `append_completeness_of_guarded_verifiers` (2 declarations, 2 files)

- `theorem Reduction.append_completeness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/GuardedCompleteness.lean:153](../../../ArkLib/OracleReduction/Composition/Sequential/GuardedCompleteness.lean#L153) — Sequential composition preserves completeness for guarded verifiers when the prover execution factor
- `theorem OracleReduction.append_completeness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean:39](../../../ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean#L39) — Oracle reductions with guarded ordinary verifiers compose with the sum of their errors when prover e

### `append_left_injective` (2 declarations, 2 files)

- `theorem Fin.append_left_injective` [ArkLib/Data/Fin/Basic.lean:250](../../../ArkLib/Data/Fin/Basic.lean#L250) — (no docstring)
- `theorem ProtocolSpec.append_left_injective` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:58](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L58) — (no docstring)

### `append_perfectCompleteness_of_guarded_verifiers` (2 declarations, 2 files)

- `theorem Reduction.append_perfectCompleteness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/GuardedCompleteness.lean:169](../../../ArkLib/OracleReduction/Composition/Sequential/GuardedCompleteness.lean#L169) — Guarded verifiers compose perfectly when prover execution factors at the seam and the suffix is perf
- `theorem OracleReduction.append_perfectCompleteness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean:56](../../../ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean#L56) — Oracle reductions with guarded ordinary verifiers compose perfectly when prover execution factors at

### `append_right_injective` (2 declarations, 2 files)

- `theorem Fin.append_right_injective` [ArkLib/Data/Fin/Basic.lean:258](../../../ArkLib/Data/Fin/Basic.lean#L258) — (no docstring)
- `theorem ProtocolSpec.append_right_injective` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:68](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L68) — (no docstring)

### `bad` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.D2SQuery.bad` [ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/NativeCollision.lean:307](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/NativeCollision.lean#L307) — (no docstring)
- `def Interactive.bad` [ArkLib/Interactive/FiatShamir/KnowledgeSoundness.lean:166](../../../ArkLib/Interactive/FiatShamir/KnowledgeSoundness.lean#L166) — (no docstring)

### `bad_event_le` (2 declarations, 2 files)

- `theorem RingSwitching.Packing.Head.bad_event_le` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:423](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L423) — A fixed commitment fixes the candidate before the challenge; only a batching collision survives.
- `theorem RingSwitching.Packing.ProductSumcheck.Round.bad_event_le` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:54](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L54) — Fixing the input oracle collection fixes the witness before the random challenge.

### `batchProtocolSpec` (2 declarations, 2 files)

- `abbrev Fri.batchProtocolSpec` [ArkLib/ProofSystem/Fri/Batched/Protocol.lean:144](../../../ArkLib/ProofSystem/Fri/Batched/Protocol.lean#L144) — The protocol spec of the batching round: one challenge, the seed in `S`.
- `abbrev Spartan.batchProtocolSpec` [ArkLib/ProofSystem/Spartan/RowValues.lean:105](../../../ArkLib/ProofSystem/Spartan/RowValues.lean#L105) — **The protocol spec of `batch`**: the verifier sends one challenge, the coefficients `ρ : R1CS.Matri

### `batch_perfectlyComplete` (2 declarations, 2 files)

- `theorem Batching.batch_perfectlyComplete` [ArkLib/ProofSystem/Batching/Knowledge.lean:407](../../../ArkLib/ProofSystem/Batching/Knowledge.lean#L407) — **Completeness of batching by powers with any output map.** Suppose that every claim `(s, o)` in the
- `theorem Spartan.batch_perfectlyComplete` [ArkLib/ProofSystem/Spartan/RowValues.lean:253](../../../ArkLib/ProofSystem/Spartan/RowValues.lean#L253) — **Perfect completeness of `batch`.** From a claim `(x, v)` whose vector `v` is the vector of true ro

### `beforeChallenge` (2 declarations, 2 files)

- `def RingSwitching.Packing.Head.beforeChallenge` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:328](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L328) — Before the fresh challenge, the sent family must equal the committed component evaluations.
- `def RingSwitching.Packing.ProductSumcheck.Round.beforeChallenge` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean:35](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundSecurity.lean#L35) — Before sampling, the received polynomial equals the residual polynomial of the committed witness.

### `block` (2 declarations, 2 files)

- `def Domain.CosetFftDomainClass.block` [ArkLib/Data/Domain/CosetFftDomain/Block.lean:52](../../../ArkLib/Data/Domain/CosetFftDomain/Block.lean#L52) — The `2^k`th roots of `x` from the domain `ω`. This is the definition 4.16 from [ACFY24]. Note, we do
- `def Whir.OutOfDomainSample.block` [ArkLib/ProofSystem/Whir/OutOfDomainSample.lean:330](../../../ArkLib/ProofSystem/Whir/OutOfDomainSample.lean#L330) — A block of `s` out-of-domain samples drawn together. The challenge is a tuple `z : Fin s → Chal` and

### `branchPath` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.branchPath` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:224](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L224) — The root-to-leaf path through `tree2` selecting branch `j` of the challenge node.
- `def CoordinateWise.SingleRound.branchPath` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:193](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L193) — The root-to-leaf path through `tree2` selecting branch `j` of the challenge node. Defined separately

### `branchPathOf` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.branchPathOf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:297](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L297) — The root-to-leaf path of branch `j` of an **arbitrary** full scalar-round tree — the index at which
- `def CoordinateWise.SingleRound.branchPathOf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:268](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L268) — The root-to-leaf path of branch `j` of an **arbitrary** full single-round tree — the index at which

### `branchTr` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.branchTr` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:231](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L231) — The full transcript of branch `j` of the star tree: message `v`, challenge `challenges j`.
- `def CoordinateWise.SingleRound.branchTr` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:200](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L200) — The full transcript of branch `j` of the star tree: message `v`, challenge `challenges j`.

### `branch_challenge` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.branch_challenge` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:237](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L237) — Branch `j`'s transcript carries challenge `challenges j` at round 1.
- `theorem CoordinateWise.SingleRound.branch_challenge` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:206](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L206) — Branch `j`'s transcript carries challenge `challenges j` at round 1.

### `branch_mem` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.branch_mem` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:264](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L264) — Branch `j`'s transcript is one of the star tree's leaf transcripts.
- `theorem CoordinateWise.SingleRound.branch_mem` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:233](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L233) — Branch `j`'s transcript is one of the star tree's leaf transcripts.

### `branch_pre` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.branch_pre` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:249](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L249) — Branch `j`'s transcript carries the shared message `v` at round 0.
- `theorem CoordinateWise.SingleRound.branch_pre` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:218](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L218) — Branch `j`'s transcript carries the shared message `v` at round 0.

### `branch_relOut_language` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.branch_relOut_language` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:361](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L361) — Acceptance of the star tree specializes, per branch `j`, to membership of the branch's verifier outp
- `theorem CoordinateWise.SingleRound.branch_relOut_language` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:386](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L386) — Acceptance of the star tree specializes, per branch `j`, to membership of the branch's verifier outp

### `candidates` (2 declarations, 2 files)

- `def KZG.AGM.candidates` [ArkLib/Commitments/Functional/KZG/AGM/Reduction.lean:48](../../../ArkLib/Commitments/Functional/KZG/AGM/Reduction.lean#L48) — Collect roots of every opening equation, without testing acceptance.
- `def Whir.candidates` [ArkLib/ProofSystem/Whir/Security/Candidates.lean:101](../../../ArkLib/ProofSystem/Whir/Security/Candidates.lean#L101) — **The candidates for a word.** The messages `m` whose interleaved word `C.interleavedWord k m` agree

### `capacitySegment_modify_set` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.AbsorbTraceProof.capacitySegment_modify_set` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/AbsorbTrace.lean:445](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/AbsorbTrace.lean#L445) — Updating a rate coordinate of the canonical state preserves the entire capacity.
- `theorem DuplexSpongeFS.CompletenessError.TaggedFreshness.capacitySegment_modify_set` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean:157](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean#L157) — Updating a rate coordinate of the canonical state preserves the entire capacity.

### `card_inter_affinePersistenceSet_le` (2 declarations, 2 files)

- `theorem ReedMuller.card_inter_affinePersistenceSet_le` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean:106](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean#L106) — Take two candidates of total degree at most `d` with distinct rational pairs. Their persistence sets
- `theorem ReedSolomon.card_inter_affinePersistenceSet_le` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean:102](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean#L102) — Persistence sets for candidates of degree at most `d` with distinct rational pairs have at most `d +

### `card_points` (2 declarations, 2 files)

- `theorem EvaluationDomain.card_points` [ArkLib/Data/Polynomial/EvaluationDomain.lean:188](../../../ArkLib/Data/Polynomial/EvaluationDomain.lean#L188) — An evaluation domain of size `n` has `n` points.
- `lemma SumcheckDomain.card_points` [ArkLib/ProofSystem/Sumcheck/Domain.lean:141](../../../ArkLib/ProofSystem/Sumcheck/Domain.lean#L141) — Coordinate `i` has exactly `size i` evaluation points.

### `card_slot` (2 declarations, 2 files)

- `theorem CubicStaircase.card_slot` [ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean:65](../../../ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean#L65) — The number of slots is `count D L`.
- `theorem QuadraticStaircase.card_slot` [ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean:63](../../../ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean#L63) — The number of slots is `count D L`.

### `certifiedExtractorError` (2 declarations, 2 files)

- `def ToyProblem.Impl.IRS.certifiedExtractorError` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:693](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L693) — Full extractor-certified error: the spot-check failure probability combined sharply with the executa
- `def ToyProblem.certifiedExtractorError` [ArkLib/ProofSystem/ToyProblem/SoundnessBounds.lean:1362](../../../ArkLib/ProofSystem/ToyProblem/SoundnessBounds.lean#L1362) — The executable extractor's full fixed-radius certificate.  Unlike `winningSetUpperBound`, its combin

### `certifiedGammaError` (2 declarations, 2 files)

- `def ToyProblem.Impl.IRS.certifiedGammaError` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:671](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L671) — The certified combination-round error for the executable interleaved-RS extractor.  This is the fini
- `def ToyProblem.certifiedGammaError` [ArkLib/ProofSystem/ToyProblem/SoundnessBounds.lean:1275](../../../ArkLib/ProofSystem/ToyProblem/SoundnessBounds.lean#L1275) — The finite nonnegative-real reflection of the executable extractor's canonical affine-line MCA-plus-

### `chain` (2 declarations, 2 files)

- `def Interactive.Legacy.chain` [ArkLib/Interactive/Legacy/Protocol.lean:39](../../../ArkLib/Interactive/Legacy/Protocol.lean#L39) — The chain of rounds `k, k + 1, …, n - 1`, where `h` records that `m` rounds remain. The node for rou
- `def chain` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Package.lean:30](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Package.lean#L30) — (no docstring)

### `chalPathAux` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.chalPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:285](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L285) — Index-generic round-1 branch path: descend into sibling `j` of the challenge node.
- `def CoordinateWise.SingleRound.chalPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:256](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L256) — Index-generic round-1 branch path: descend into sibling `j` of the challenge node.

### `chal_shape` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.chal_shape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:182](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L182) — Shape recovery, level 1: every subtree at round 1 is a `chalNode` over leaves.
- `theorem CoordinateWise.SingleRound.chal_shape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:147](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L147) — Shape recovery, level 1: every subtree at round 1 is a `chalNode` over leaves.

### `challengeQueryImpl` (2 declarations, 2 files)

- `def Interactive.challengeQueryImpl` [ArkLib/Interactive/Security/Model.lean:184](../../../ArkLib/Interactive/Security/Model.lean#L184) — Specialize `uniformSampleImpl` to protocol challenges. `StatefulOracle.fresh` uses the same uniform
- `def ProtocolSpec.challengeQueryImpl` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:792](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L792) — Define the query implementation for the verifier's challenge in terms of `ProbComp`. This is a rando

### `chalsAux` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.chalsAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:125](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L125) — Index-generic round-1 reader: peel the sibling-challenge family off a `chalNode` at any index `a` to
- `def CoordinateWise.SingleRound.chalsAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:90](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L90) — Index-generic round-1 reader: peel the sibling-challenge family off a `chalNode` at any index `a` to

### `charge_le` (2 declarations, 2 files)

- `theorem Interactive.NARG.Verifier.knowledgeSoundnessWithResources.charge_le` [ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean:206](../../../ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean#L206) — **The cost at a query budget.** Let the budget be monotone in the number of counted queries. Take a
- `theorem Interactive.Verifier.srKnowledgeSoundnessWithResources.charge_le` [ArkLib/Interactive/Security/StateRestoration/Measured.lean:244](../../../ArkLib/Interactive/Security/StateRestoration/Measured.lean#L244) — **The cost at a query budget.** Let the budget be monotone in the number of counted queries. For a p

### `check_and_mem_of_prEvent_pos` (2 declarations, 2 files)

- `theorem RingSwitching.Packing.ProductSumcheck.Round.check_and_mem_of_prEvent_pos` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean:71](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/RoundExecution.lean#L71) — A positive-probability related output determines the accepted guard and next residual relation.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.check_and_mem_of_prEvent_pos` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:187](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L187) — A positive-probability related output determines the accepted product check and opening.

### `check_iff_layout_weight` (2 declarations, 2 files)

- `theorem ArkLib.Lattices.Hachi.TraceHead.check_iff_layout_weight` [ArkLib/Commitments/Functional/Hachi/TraceHead/Conformance.lean:116](../../../ArkLib/Commitments/Functional/Hachi/TraceHead/Conformance.lean#L116) — The trace check says that the claimed scalar is the layout-weighted sum of the `ψ`-coordinates of th
- `theorem RingSwitching.Packing.Conformance.check_iff_layout_weight` [ArkLib/ProofSystem/RingSwitching/Packing/Conformance.lean:74](../../../ArkLib/ProofSystem/RingSwitching/Packing/Conformance.lean#L74) — The column check says that the claim is the layout-weighted sum of the carrier's column family.

### `check_roundWith_of_determines` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.check_roundWith_of_determines` [ArkLib/ProofSystem/Sumcheck/CodecRound.lean:130](../../../ArkLib/ProofSystem/Sumcheck/CodecRound.lean#L130) — **The check of a round with a codec that determines the grid rule always passes.** If every message
- `theorem Sumcheck.WeightedSummand.check_roundWith_of_determines` [ArkLib/ProofSystem/Sumcheck/WeightedRound.lean:130](../../../ArkLib/ProofSystem/Sumcheck/WeightedRound.lean#L130) — **The check of a round with a codec that determines the round's rule always passes.** If every messa

### `coe_certifiedGammaError` (2 declarations, 2 files)

- `theorem ToyProblem.Impl.IRS.coe_certifiedGammaError` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:678](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L678) — The certified combination-round error coerces back to its defining MCA-plus-list expression.
- `theorem ToyProblem.coe_certifiedGammaError` [ArkLib/ProofSystem/ToyProblem/SoundnessBounds.lean:1285](../../../ArkLib/ProofSystem/ToyProblem/SoundnessBounds.lean#L1285) — `certifiedGammaError` coerces to the exact MCA-plus-list certificate.

### `collect` (2 declarations, 2 files)

- `def FunctionalCommitment.JointBinding.collect` [ArkLib/Commitments/FunctionalCommitment/JointBinding.lean:92](../../../ArkLib/Commitments/FunctionalCommitment/JointBinding.lean#L92) — The joint prover runs once and supplies the transcript of every opening.
- `def CoordinateWise.SingleRound.collect` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:405](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L405) — `Option`-valued sequencing of a finite family: `some` of the pointwise values when every one of them

### `collect_branch_data` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.collect_branch_data` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:445](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L445) — **Extraction core, scalar round.** Validity at the pure verdicts yields the `k` per-branch responses
- `theorem CoordinateWise.SingleRound.collect_branch_data` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:467](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L467) — **Extraction core.** A leaf witnessing that is valid *at the verifier's verdicts* yields the per-bra

### `commitKnowledgeStateFunction` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.CoreInteraction.commitKnowledgeStateFunction` [ArkLib/ProofSystem/Binius/BinaryBasefold/Steps/Commit.lean:274](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Steps/Commit.lean#L274) — The knowledge-state function of the commit step, `CommitKnowledgeState`, with its obligations.
- `def Whir.commitKnowledgeStateFunction` [ArkLib/ProofSystem/Whir/Security/Commit.lean:103](../../../ArkLib/ProofSystem/Whir/Security/Commit.lean#L103) — **The state function of `commit`**: the bad-event state function with no bad event. It carries the w

### `comp_id` (2 declarations, 2 files)

- `theorem ConstraintSystem.Hom.comp_id` [ArkLib/ProofSystem/ConstraintSystem/Basic.lean:154](../../../ArkLib/ProofSystem/ConstraintSystem/Basic.lean#L154) — (no docstring)
- `theorem Interactive.OracleMap.comp_id` [ArkLib/Relation/OracleBundle.lean:173](../../../ArkLib/Relation/OracleBundle.lean#L173) — Composing an oracle map with the identity map of its input bundle gives the same map.

### `component` (2 declarations, 2 files)

- `def ProtocolSpec.FullTranscript.component` [ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean:442](../../../ArkLib/OracleReduction/ProtocolSpec/SeqCompose.lean#L442) — Recover one component transcript from a sequentially composed transcript.
- `def Interactive.OracleMap.component` [ArkLib/Relation/OracleBundle.lean:267](../../../ArkLib/Relation/OracleBundle.lean#L267) — Project one component out of an indexed bundle.

### `concreteError` (2 declarations, 2 files)

- `def Binius.FRIBinius.RingSwitch.concreteError` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:144](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L144) — The batching loss `κ/\|L\|`, the separate sum-check loss `2ℓ'/\|L\|`, and the Binary Basefold bound with
- `def Binius.FRIBinius.Unrolled.concreteError` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean:63](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean#L63) — The closed-form bound with block-size coefficient `ϑ / (2^ϑ - 1)`.

### `constrainedCode` (2 declarations, 2 files)

- `def ReedSolomon.constrainedCode` [ArkLib/Data/CodingTheory/ReedSolomon/Constrained.lean:55](../../../ArkLib/Data/CodingTheory/ReedSolomon/Constrained.lean#L55) — Definition 4.5, WHIR[ACFY24] Constrained Reed-Solomon codes are smooth codes whose decoded `m`-varia
- `def ToyProblem.constrainedCode` [ArkLib/ProofSystem/ToyProblem/ConstrainedCode.lean:138](../../../ArkLib/ProofSystem/ToyProblem/ConstrainedCode.lean#L138) — **The constrained code** (scalar alphabet `A = F`). Adjoin the linear-constraint value `⟨m, v⟩ = ∑ j

### `correctness` (2 declarations, 2 files)

- `def Commitment.correctness` [ArkLib/Commitments/Functional/Basic.lean:93](../../../ArkLib/Commitments/Functional/Basic.lean#L93) — A commitment scheme satisfies **correctness** with error `correctnessError` if for all `data : Data`
- `theorem FunctionalCommitment.Merkle.correctness` [ArkLib/Commitments/FunctionalCommitment/Merkle.lean:98](../../../ArkLib/Commitments/FunctionalCommitment/Merkle.lean#L98) — The Merkle functional commitment satisfies adaptive evaluation correctness with error `0` under the

### `count` (2 declarations, 2 files)

- `def CubicStaircase.count` [ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean:52](../../../ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean#L52) — The number of natural triples `(x, b₀, b₁)` with `x + D * (b₀ + b₁) < D * L`, written as a sum over
- `def QuadraticStaircase.count` [ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean:50](../../../ArkLib/ToMathlib/Combinatorics/QuadraticStaircase.lean#L50) — The number of natural pairs `(x, u)` with `x + D * u < D * L`, written as a sum over `u`: there are

### `decision` (2 declarations, 2 files)

- `def FunctionalCommitment.JointBinding.decision` [ArkLib/Commitments/FunctionalCommitment/JointBinding.lean:99](../../../ArkLib/Commitments/FunctionalCommitment/JointBinding.lean#L99) — The verifier checks a single recorded opening.
- `def Interactive.OracleVerifier.QueriesByMove.decision` [ArkLib/Interactive/Oracle/QueriesByMove.lean:344](../../../ArkLib/Interactive/Oracle/QueriesByMove.lean#L344) — The verifier's decision as an entry. Its partial transcript is the whole transcript of the run, and

### `decodeTranscript` (2 declarations, 2 files)

- `def Sumcheck.Codec.decodeTranscript` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:92](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L92) — **The transcript of the plain loop that a transcript with the codec decodes to**, from the input tar
- `def Sumcheck.WeightedSummand.decodeTranscript` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:95](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L95) — **The transcript of the loop with the plain codec that a transcript with the codec `C` decodes to**,

### `decoder` (2 declarations, 2 files)

- `def BerlekampWelch.decoder` [ArkLib/Data/CodingTheory/BerlekampWelch/BerlekampWelch.lean:55](../../../ArkLib/Data/CodingTheory/BerlekampWelch/BerlekampWelch.lean#L55) — Berlekamp-Welch decoder for Reed-Solomon codes. Given received codeword evaluations with potential e
- `def GuruswamiSudan.decoder` [ArkLib/Data/CodingTheory/GuruswamiSudan/GuruswamiSudan.lean:114](../../../ArkLib/Data/CodingTheory/GuruswamiSudan/GuruswamiSudan.lean#L114) — Guruswami-Sudan decoder.  Returns all roots of the GS interpolation polynomial whose evaluation is w

### `discreteTVDist_uniform_deserialize_le` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.Codec.discreteTVDist_uniform_deserialize_le` [ArkLib/Interactive/FiatShamir/DuplexSponge/DecoderBias.lean:98](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/DecoderBias.lean#L98) — A `Deserialize.CloseToUniform` decoder is `ε / 2`-close to uniform in total variation. The class bou
- `theorem ProtocolSpec.Codec.discreteTVDist_uniform_deserialize_le` [ArkLib/OracleReduction/NARG/FiatShamir/DecoderBias.lean:55](../../../ArkLib/OracleReduction/NARG/FiatShamir/DecoderBias.lean#L55) — A `Deserialize.CloseToUniform` decoder is `ε / 2`-close to uniform in total variation. The class bou

### `domain_implies_2_ne_0` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomainClass.domain_implies_2_ne_0` [ArkLib/Data/Domain/CosetFftDomain/Ops.lean:118](../../../ArkLib/Data/Domain/CosetFftDomain/Ops.lean#L118) — (no docstring)
- `lemma Domain.FftDomainClass.domain_implies_2_ne_0` [ArkLib/Data/Domain/FftDomain/Ops.lean:190](../../../ArkLib/Data/Domain/FftDomain/Ops.lean#L190) — (no docstring)

### `domain_implies_char_ne_2` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomainClass.domain_implies_char_ne_2` [ArkLib/Data/Domain/CosetFftDomain/Ops.lean:115](../../../ArkLib/Data/Domain/CosetFftDomain/Ops.lean#L115) — The existence of a nontrivial smooth coset FFT domain rules out characteristic `2`.
- `lemma Domain.FftDomainClass.domain_implies_char_ne_2` [ArkLib/Data/Domain/FftDomain/Ops.lean:165](../../../ArkLib/Data/Domain/FftDomain/Ops.lean#L165) — The existence of a nontrivial smooth FFT domain rules out characteristic `2`.

### `domain_implies_neg_x_ne_x_dep` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomainClass.domain_implies_neg_x_ne_x_dep` [ArkLib/Data/Domain/CosetFftDomain/Ops.lean:131](../../../ArkLib/Data/Domain/CosetFftDomain/Ops.lean#L131) — (no docstring)
- `lemma Domain.FftDomainClass.domain_implies_neg_x_ne_x_dep` [ArkLib/Data/Domain/FftDomain/Ops.lean:206](../../../ArkLib/Data/Domain/FftDomain/Ops.lean#L206) — (no docstring)

### `domain_implies_x_ne_neg_x` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomainClass.domain_implies_x_ne_neg_x` [ArkLib/Data/Domain/CosetFftDomain/Ops.lean:121](../../../ArkLib/Data/Domain/CosetFftDomain/Ops.lean#L121) — (no docstring)
- `lemma Domain.FftDomainClass.domain_implies_x_ne_neg_x` [ArkLib/Data/Domain/FftDomain/Ops.lean:194](../../../ArkLib/Data/Domain/FftDomain/Ops.lean#L194) — (no docstring)

### `domain_implies_x_ne_neg_x_dep` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomainClass.domain_implies_x_ne_neg_x_dep` [ArkLib/Data/Domain/CosetFftDomain/Ops.lean:125](../../../ArkLib/Data/Domain/CosetFftDomain/Ops.lean#L125) — (no docstring)
- `lemma Domain.FftDomainClass.domain_implies_x_ne_neg_x_dep` [ArkLib/Data/Domain/FftDomain/Ops.lean:200](../../../ArkLib/Data/Domain/FftDomain/Ops.lean#L200) — (no docstring)

### `draw_append` (2 declarations, 2 files)

- `theorem Interactive.Choreo.UniformChallenges.draw_append` [ArkLib/Interactive/Choreo/Draw.lean:136](../../../ArkLib/Interactive/Choreo/Draw.lean#L136) — **The uniform sampler of an appended protocol** is `combineDraw` of the uniform samplers of the part
- `theorem Interactive.StageChain.Composed.draw_append` [ArkLib/Interactive/StageChain/Composed.lean:412](../../../ArkLib/Interactive/StageChain/Composed.lean#L412) — The draws of an appended chain combine the draws of `c₁` with those of `c₂`.

### `duplex_sponge_fiat_shamir_bytes_perfect_completeness` (2 declarations, 2 files)

- `theorem DuplexSpongeFS.duplex_sponge_fiat_shamir_bytes_perfect_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean:94](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean#L94) — Serializing the DSFS payload preserves perfect completeness.
- `theorem DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_bytes_perfect_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean:83](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean#L83) — Serializing the DSFS payload preserves perfect completeness.

### `duplex_sponge_fiat_shamir_completeness` (2 declarations, 2 files)

- `theorem DuplexSpongeFS.duplex_sponge_fiat_shamir_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean:146](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean#L146) — The serialized salted DSFS argument has the same completeness error bound `ε + min 1 (L² / \|U\|^C) +
- `theorem DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean:138](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean#L138) — The serialized salted DSFS argument has the same completeness error bound `ε + min 1 (L² / \|U\|^C) +

### `duplex_sponge_fiat_shamir_payload_completeness` (2 declarations, 2 files)

- `theorem DuplexSpongeFS.duplex_sponge_fiat_shamir_payload_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean:133](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean#L133) — For an interactive protocol with completeness error `ε`, the salted duplex-sponge Fiat–Shamir payloa
- `theorem DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_payload_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean:123](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean#L123) — For an interactive protocol with completeness error `ε`, the salted duplex-sponge Fiat–Shamir payloa

### `duplex_sponge_fiat_shamir_perfect_completeness` (2 declarations, 2 files)

- `theorem DuplexSpongeFS.duplex_sponge_fiat_shamir_perfect_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean:85](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean#L85) — **[CO25, Construction 4.3]** — Perfect completeness for ArkLib's default salted DSFS. The prover ada
- `theorem DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_perfect_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean:72](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean#L72) — **[CO25, Construction 4.3]** — Perfect completeness of the salted DSFS argument. The ideal oracle sa

### `edge` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.SpongeTableEntry.edge` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/SpongeTable.lean:77](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/SpongeTable.lean#L77) — The permutation edge of a forward or inverse entry.
- `def OracleComp.RandomPermutation.edge` [ArkLib/Security/PermutationProgramming/Conditioning.lean:40](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L40) — Normalize either query direction to a forward edge.

### `embedMatrices` (2 declarations, 2 files)

- `def R1CS.embedMatrices` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:103](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L103) — Enlarge each of the three constraint matrices using the same column layout.
- `def Spartan.embedMatrices` [ArkLib/ProofSystem/Spartan/Algebra/Layout.lean:114](../../../ArkLib/ProofSystem/Spartan/Algebra/Layout.lean#L114) — Embed an arbitrary matrix family into the chosen Spartan row and column layout.

### `embedStatement` (2 declarations, 2 files)

- `def R1CS.embedStatement` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:75](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L75) — Pad the public coordinates independently of the witness coordinates.
- `def Spartan.embedStatement` [ArkLib/ProofSystem/Spartan/Algebra/Layout.lean:109](../../../ArkLib/ProofSystem/Spartan/Algebra/Layout.lean#L109) — Embed an arbitrary public input into the chosen Spartan public block.

### `embedWitness` (2 declarations, 2 files)

- `def R1CS.embedWitness` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:79](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L79) — Pad the witness coordinates independently of the public coordinates.
- `def Spartan.embedWitness` [ArkLib/ProofSystem/Spartan/Algebra/Layout.lean:119](../../../ArkLib/ProofSystem/Spartan/Algebra/Layout.lean#L119) — Embed an arbitrary witness into the chosen Spartan witness block.

### `emptyChallengeImpl` (2 declarations, 2 files)

- `def Verifier.emptyChallengeImpl` [ArkLib/OracleReduction/Composition/Sequential/Append/NoAmbient.lean:32](../../../ArkLib/OracleReduction/Composition/Sequential/Append/NoAmbient.lean#L32) — (no docstring)
- `def ProtocolSpec.emptyChallengeImpl` [ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Completeness/SingleSalt.lean:45](../../../ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Completeness/SingleSalt.lean#L45) — The challenge handler of a one-message, prover-only protocol.

### `encoder` (2 declarations, 2 files)

- `def ToyProblem.Impl.FRS.encoder` [ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean:161](../../../ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean#L161) — The neutral `s = 32` folded encoder: the degree-`< 2^20` folded Reed–Solomon evaluation map on the `
- `def ToyProblem.Impl.IRS.encoder` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:116](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L116) — Executable `s`-interleaved Reed--Solomon encoder.  Its public alphabet is `Fin s → F`; interleaving

### `encoder_injective` (2 declarations, 2 files)

- `theorem ToyProblem.Impl.FRS.encoder_injective` [ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean:184](../../../ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean#L184) — **Injectivity of the folded encoder** (the "code as the injective map"). Mathematically this would f
- `theorem ToyProblem.Impl.IRS.encoder_injective` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:179](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L179) — Below scalar-row saturation, the executable interleaved encoder is injective.

### `encoder_range` (2 declarations, 2 files)

- `theorem ToyProblem.Impl.FRS.encoder_range` [ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean:198](../../../ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean#L198) — **The folded encoder's image is exactly the folded RS code** `FRS[domain, 2^20, 32, foldOmega]`. The
- `theorem ToyProblem.Impl.IRS.encoder_range` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:145](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L145) — The executable encoder has exactly the canonical interleaved Reed--Solomon code as its range.

### `eqPolynomial` (2 declarations, 2 files)

- `abbrev MvPolynomial.eqPolynomial` [ArkLib/Data/MvPolynomial/Multilinear.lean:84](../../../ArkLib/Data/MvPolynomial/Multilinear.lean#L84) — (no docstring)
- `def CPoly.CMvPolynomial.eqPolynomial` [ArkLib/ToCompPoly/Multivariate/Eq.lean:63](../../../ArkLib/ToCompPoly/Multivariate/Eq.lean#L63) — **The equality polynomial** `eq(τ, ·)` in `k` variables, the product over `i` of the affine polynomi

### `eqTilde` (2 declarations, 2 files)

- `def MvPolynomial.eqTilde` [ArkLib/Data/MvPolynomial/Multilinear.lean:91](../../../ArkLib/Data/MvPolynomial/Multilinear.lean#L91) — The equality polynomial value `eq̃(r, r') := eval r' (eqPolynomial r)` — the multilinear extension o
- `def Binius.BinaryBasefold.eqTilde` [ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean:322](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean#L322) — **The value** `eq̃(r, r') = ∏_i (rᵢ · r'ᵢ + (1 - rᵢ) · (1 - r'ᵢ))` ([DP24], §2.1), which the verifie

### `eqWeighted` (2 declarations, 2 files)

- `def Sumcheck.Summand.FinalEval.eqWeighted` [ArkLib/ProofSystem/Sumcheck/FinalEval.lean:183](../../../ArkLib/ProofSystem/Sumcheck/FinalEval.lean#L183) — **The program of `G.eqWeighted`.** With no variables left, the weight `eq(τ, ·)` is the empty produc
- `def Sumcheck.Summand.eqWeighted` [ArkLib/ProofSystem/Sumcheck/Summand.lean:363](../../../ArkLib/ProofSystem/Sumcheck/Summand.lean#L363) — **The summand `G` weighted by `c · eq(τ, ·)`.** The statement with `k` variables left is a triple `(

### `eq_leaf` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.eq_leaf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:172](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L172) — Shape recovery, level 2: every subtree at the last round is a leaf.
- `theorem CoordinateWise.SingleRound.eq_leaf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:137](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L137) — Shape recovery, level 2: every subtree at the last round is a leaf.

### `evalAt` (2 declarations, 2 files)

- `def RingSwitching.evalAt` [ArkLib/ProofSystem/RingSwitching/Transport/Eval.lean:50](../../../ArkLib/ProofSystem/RingSwitching/Transport/Eval.lean#L50) — Evaluation of a base-ring polynomial at a point `a` of a target carrier `F`, through the ring homomo
- `def Whir.ProductEncoding.evalAt` [ArkLib/ProofSystem/Whir/ProductEncoding.lean:141](../../../ArkLib/ProofSystem/Whir/ProductEncoding.lean#L141) — The message polynomial of `m`, the polynomial of degree less than `2 ^ c` whose coefficients in the

### `evalDist_repair_subtype` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.CapacityMonitor.evalDist_repair_subtype` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:55](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L55) — Keeping a uniform sample when it satisfies `P`, otherwise resampling uniformly on `P`, has exactly t
- `theorem OracleComp.UniformRestriction.evalDist_repair_subtype` [ArkLib/Security/PermutationProgramming/UniformRestriction.lean:49](../../../ArkLib/Security/PermutationProgramming/UniformRestriction.lean#L49) — Keeping a uniform sample when it satisfies `P`, otherwise resampling uniformly on `P`, has exactly t

### `evalDist_uniform_vector_append` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.evalDist_uniform_vector_append` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:89](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L89) — Independently sampled vector pieces concatenate to a uniform vector of the total length.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.evalDist_uniform_vector_append` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:92](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L92) — Independently sampled vector pieces concatenate to a uniform vector of the total length.

### `evalDist_uniform_vector_complete` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.evalDist_uniform_vector_complete` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:148](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L148) — Completing a fresh prefix with fresh padding is uniform jointly with that prefix.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.evalDist_uniform_vector_complete` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:106](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L106) — Completing a fresh prefix with fresh padding is uniform jointly with that prefix.

### `evalDist_uniform_vector_zero` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.evalDist_uniform_vector_zero` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:69](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L69) — Sampling a zero-length vector is deterministic.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.evalDist_uniform_vector_zero` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:82](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L82) — Sampling a zero-length vector is deterministic.

### `evalSplit` (2 declarations, 2 files)

- `def ArkLib.Lattices.Hachi.evalSplit` [ArkLib/Commitments/Functional/Hachi/EvalSplit.lean:169](../../../ArkLib/Commitments/Functional/Hachi/EvalSplit.lean#L169) — Multilinear evaluation as the split bilinear form `splitForm` (monomial representation): the outer/`
- `theorem Whir.ACFY24.evalSplit` [ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean:372](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean#L372) — (no docstring)

### `eval_affineMultiplier` (2 declarations, 2 files)

- `theorem ReedMuller.eval_affineMultiplier` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:102](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L102) — The multiplier evaluates to `α₀ + α₁ x₁ + ⋯ + αₖ xₖ` at `x`.
- `theorem ReedSolomon.eval_affineMultiplier` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:100](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L100) — Evaluate the affine multiplier using field operations.

### `eval_affineMultiplier_eq_of_mem_agreementLoss` (2 declarations, 2 files)

- `theorem ReedMuller.eval_affineMultiplier_eq_of_mem_agreementLoss` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/RationalPair.lean:70](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/RationalPair.lean#L70) — Fix polynomials `F₀, G₀` and received words `f, g` on the grid `K₀ᵏ`. Suppose the candidates `F₀ + L
- `theorem ReedSolomon.eval_affineMultiplier_eq_of_mem_agreementLoss` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/RationalPair.lean:63](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/RationalPair.lean#L63) — Two challenges that both lose the point `i` take the same multiplier value there.

### `eval_bind` (2 declarations, 2 files)

- `theorem Interactive.Choreo.eval_bind` [ArkLib/Interactive/Choreo/Composition.lean:164](../../../ArkLib/Interactive/Choreo/Composition.lean#L164) — `eval` of `s₁.bind s₂` on `Generic.Transcript.append tr₁ tr₂` runs `s₁.eval` on `tr₁`, then `s₂.eval
- `theorem Interactive.Choreo.VerifierComp.eval_bind` [ArkLib/Interactive/Choreo/Context.lean:348](../../../ArkLib/Interactive/Choreo/Context.lean#L348) — `VerifierComp.eval` distributes over `VerifierComp.bind`.

### `eval_bind_oracle` (2 declarations, 2 files)

- `theorem Plonk.eval_bind_oracle` [ArkLib/ProofSystem/Plonk/Protocol.lean:180](../../../ArkLib/ProofSystem/Plonk/Protocol.lean#L180) — `Choreo.eval_bind` for oracle protocols, with projections in place of the pattern matches. After a r
- `theorem Spartan.eval_bind_oracle` [ArkLib/ProofSystem/Spartan/Protocol.lean:205](../../../ArkLib/ProofSystem/Spartan/Protocol.lean#L205) — `Choreo.eval_bind` for oracle protocols, with projections in place of the pattern matches. After a r

### `eval_finalCheck` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.FinalEval.eval_finalCheck` [ArkLib/ProofSystem/Sumcheck/FinalEval.lean:220](../../../ArkLib/ProofSystem/Sumcheck/FinalEval.lean#L220) — The final check makes the one check `"final"`, that the constant summand `S.poly x o` is the target
- `theorem Whir.eval_finalCheck` [ArkLib/ProofSystem/Whir/Stage/Final.lean:144](../../../ArkLib/ProofSystem/Whir/Stage/Final.lean#L144) — `finalCheck` makes one check, that every pending claim holds on the message, and outputs the message

### `eval_foldRound` (2 declarations, 2 files)

- `theorem Fri.eval_foldRound` [ArkLib/ProofSystem/Fri/Rounds.lean:446](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L446) — On the transcript `(β, g)`, fold round `i` makes no checks, appends `β` to the challenges and append
- `theorem Whir.eval_foldRound` [ArkLib/ProofSystem/Whir/Stage/Fold.lean:133](../../../ArkLib/ProofSystem/Whir/Stage/Fold.lean#L133) — On the transcript `(pre, msg, ch)`, a folding round makes no check, updates the claim with the chall

### `eval_mapBundle` (2 declarations, 2 files)

- `theorem Interactive.Choreo.eval_mapBundle` [ArkLib/Interactive/Choreo/Basic.lean:341](../../../ArkLib/Interactive/Choreo/Basic.lean#L341) — `eval` of `s.mapBundle m` on `d'` equals `eval` of `s` on `m.f d'`.
- `theorem Interactive.Choreo.VerifierComp.eval_mapBundle` [ArkLib/Interactive/Choreo/Context.lean:307](../../../ArkLib/Interactive/Choreo/Context.lean#L307) — Evaluating `prog.mapBundle m` on `d'` equals evaluating `prog` on `m.f d'`.

### `eval_ofFn` (2 declarations, 2 files)

- `theorem Polynomial.eval_ofFn` [ArkLib/Data/Polynomial/CoefficientAgreement.lean:71](../../../ArkLib/Data/Polynomial/CoefficientAgreement.lean#L71) — The polynomial with coefficient vector `c` evaluates at `x` to `∑ i, c i * x ^ i`.
- `theorem Interactive.Choreo.VerifierComp.eval_ofFn` [ArkLib/Interactive/Choreo/Context.lean:413](../../../ArkLib/Interactive/Choreo/Context.lean#L413) — **Evaluating verifier computations indexed by `Fin n`.** Under `eval`, `ofFn n f` returns the checks

### `eval_roundWith` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.eval_roundWith` [ArkLib/ProofSystem/Sumcheck/CodecRound.lean:118](../../../ArkLib/ProofSystem/Sumcheck/CodecRound.lean#L118) — **A codec changes only the wire.** On the transcript `⟨msg, r, ⟨⟩⟩`, the round with the codec `C` ma
- `theorem Sumcheck.WeightedSummand.eval_roundWith` [ArkLib/ProofSystem/Sumcheck/WeightedRound.lean:109](../../../ArkLib/ProofSystem/Sumcheck/WeightedRound.lean#L109) — **The check and the output of a round.** On the transcript `⟨msg, r, ⟨⟩⟩`, with `g = C.decode (S.rul

### `eval_sumcheckWith` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.eval_sumcheckWith` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:218](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L218) — **A codec changes only the wire of the loop.** On every transcript `tr`, also a rejected one, the lo
- `theorem Sumcheck.WeightedSummand.eval_sumcheckWith` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:167](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L167) — **A codec changes only the wire of the weighted loop.** On every transcript `tr`, also a rejected on

### `evaluate` (2 declarations, 2 files)

- `def KZG.evaluate` [ArkLib/Commitments/Functional/KZG/Basic.lean:92](../../../ArkLib/Commitments/Functional/KZG/Basic.lean#L92) — Evaluate the polynomial with coefficient vector `c` at `x`.
- `def Sumcheck.Impl.Representation.evaluate` [ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean:55](../../../ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean#L55) — Evaluation of the actual coefficient array by Horner's algorithm.

### `evaluate_eq_eval_toPoly` (2 declarations, 2 files)

- `theorem KZG.evaluate_eq_eval_toPoly` [ArkLib/Commitments/Functional/KZG/Basic.lean:136](../../../ArkLib/Commitments/Functional/KZG/Basic.lean#L136) — Evaluation of a coefficient vector is Mathlib evaluation of the corresponding polynomial.
- `theorem Sumcheck.Impl.Representation.evaluate_eq_eval_toPoly` [ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean:175](../../../ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean#L175) — **Evaluation of a message is evaluation of its Mathlib polynomial**: `g(x)` is `g.val.toPoly.eval x`

### `evaluate_honestMessage` (2 declarations, 2 files)

- `theorem Binius.BinaryBasefold.evaluate_honestMessage` [ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean:581](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean#L581) — **The next honest claim**: the honest round polynomial `hᵢ` at the challenge `x` is the honest claim
- `theorem Sumcheck.WeightedSummand.evaluate_honestMessage` [ArkLib/ProofSystem/Sumcheck/Weighted.lean:270](../../../ArkLib/ProofSystem/Sumcheck/Weighted.lean#L270) — The honest message at `a` is `∑ y, (∏ j, S.weight x j.succ (y j)) · F(a, S.grid ∘ y)`.

### `evaluate_ofFn` (2 declarations, 2 files)

- `theorem KZG.AGM.evaluate_ofFn` [ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean:113](../../../ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean#L113) — (no docstring)
- `theorem Sumcheck.Impl.Representation.evaluate_ofFn` [ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean:162](../../../ArkLib/ProofSystem/Sumcheck/Impl/Representation.lean#L162) — **Evaluation of `Message.ofFn c`** at `x` is `∑ j, c j * x ^ j`.

### `exists_affineExceptional_finset_card_le` (2 declarations, 2 files)

- `theorem ReedMuller.exists_affineExceptional_finset_card_le` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean:199](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean#L199) — With loss `q₀ᵏ⁻¹`, few coefficient vectors carry an exceptional candidate. Let `K₀ ⊆ F` be finite fi
- `theorem ReedSolomon.exists_affineExceptional_finset_card_le` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean:377](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean#L377) — With one point of agreement loss, few challenges are exceptional. Here `n` is the domain size, `q` i

### `exists_affineExceptional_finset_card_le_of_interpolation` (2 declarations, 2 files)

- `theorem ReedMuller.exists_affineExceptional_finset_card_le_of_interpolation` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean:89](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean#L89) — Few coefficient vectors carry an exceptional candidate, for any interpolation parameters. Let `K₀ ⊆
- `theorem ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean:209](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean#L209) — At loss one and threshold `A = ⌈(√ρ + η)n⌉`, a finite set contains every exceptional challenge. Here

### `exists_frobeniusContraction_fractionRing` (2 declarations, 2 files)

- `theorem MvPolynomial.exists_frobeniusContraction_fractionRing` [ArkLib/Data/MvPolynomial/FrobeniusContraction.lean:160](../../../ArkLib/Data/MvPolynomial/FrobeniusContraction.lean#L160) — Over a unique factorization domain of characteristic `p`, the terminal polynomial `G` of `exists_irr
- `theorem Polynomial.exists_frobeniusContraction_fractionRing` [ArkLib/Data/Polynomial/FrobeniusContraction.lean:149](../../../ArkLib/Data/Polynomial/FrobeniusContraction.lean#L149) — Over a GCD domain of characteristic `p`, the terminal polynomial `G` of the Frobenius contraction of

### `exists_irreducible_frobeniusContraction` (2 declarations, 2 files)

- `theorem MvPolynomial.exists_irreducible_frobeniusContraction` [ArkLib/Data/MvPolynomial/FrobeniusContraction.lean:82](../../../ArkLib/Data/MvPolynomial/FrobeniusContraction.lean#L82) — In characteristic `p` without zero divisors, an irreducible polynomial `F` of positive degree in `no
- `theorem Polynomial.exists_irreducible_frobeniusContraction` [ArkLib/Data/Polynomial/FrobeniusContraction.lean:87](../../../ArkLib/Data/Polynomial/FrobeniusContraction.lean#L87) — If `P` is irreducible of positive degree, the terminal polynomial `G` of `exists_frobeniusContractio

### `exists_irreducible_frobeniusContraction_expChar` (2 declarations, 2 files)

- `theorem MvPolynomial.exists_irreducible_frobeniusContraction_expChar` [ArkLib/Data/MvPolynomial/FrobeniusContraction.lean:105](../../../ArkLib/Data/MvPolynomial/FrobeniusContraction.lean#L105) — In exponential characteristic `p` without zero divisors, an irreducible polynomial `F` of positive d
- `theorem Polynomial.exists_irreducible_frobeniusContraction_expChar` [ArkLib/Data/Polynomial/FrobeniusContraction.lean:125](../../../ArkLib/Data/Polynomial/FrobeniusContraction.lean#L125) — In exponential characteristic `p` without zero divisors, an irreducible positive-degree polynomial `

### `exists_separantChain` (2 declarations, 2 files)

- `theorem ReedSolomon.HiddenDerivative.SymbolicReceivedCurve.Certificate.exists_separantChain` [ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/CurveCertificate.lean:94](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/CurveCertificate.lean#L94) — A certificate equation has a separant chain when its jet degrees satisfy the characteristic bound.
- `theorem PolynomialDifferential.exists_separantChain` [ArkLib/Data/Polynomial/Differential/SeparantChain.lean:87](../../../ArkLib/Data/Polynomial/Differential/SeparantChain.lean#L87) — A nonzero equation over a commutative semiring without zero divisors has a separant chain when it sa

### `exists_weightedSupport_certificate_of_rate` (2 declarations, 2 files)

- `theorem ReedSolomon.HiddenDerivative.SymbolicReceivedCurve.exists_weightedSupport_certificate_of_rate` [ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/CurveSupportCertificate.lean:108](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/CurveSupportCertificate.lean#L108) — The prescribed rate interval constructs a polynomial-curve certificate.
- `theorem ReedSolomon.HiddenDerivative.exists_weightedSupport_certificate_of_rate` [ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/WeightedSupportCertificate.lean:73](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/WeightedSupportCertificate.lean#L73) — The prescribed rate interval constructs a certificate with challenge degree below `12 (2 m - 1)` and

### `extractAlong` (2 declarations, 2 files)

- `def Interactive.KnowledgeStateFunction.extractAlong` [ArkLib/Interactive/Security/RoundByRound/Extraction.lean:206](../../../ArkLib/Interactive/Security/RoundByRound/Extraction.lean#L206) — Backward extraction along a completed transcript: the leaf map, then the step maps from the last mov
- `def Interactive.RBRKnowledgeTree.extractAlong` [ArkLib/Interactive/Security/RoundByRound/ToKnowledgeTree.lean:95](../../../ArkLib/Interactive/Security/RoundByRound/ToKnowledgeTree.lean#L95) — **Backward extraction along a transcript, node by node.** From an output witness at the completed tr

### `extractAlong_toKnowledgeStateFunction` (2 declarations, 2 files)

- `theorem Interactive.StateFunction.extractAlong_toKnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean:116](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean#L116) — **Extraction along a transcript returns `()`.** Backward extraction applies the root extractor to th
- `theorem Interactive.RBRKnowledgeCert.extractAlong_toKnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/ToKnowledgeTree.lean:250](../../../ArkLib/Interactive/Security/RoundByRound/ToKnowledgeTree.lean#L250) — **Extraction with the knowledge state function of certificates.** Backward extraction along a transc

### `extractProgram` (2 declarations, 2 files)

- `def Fri.extractProgram` [ArkLib/ProofSystem/Fri/ExtractionCost.lean:384](../../../ArkLib/ProofSystem/Fri/ExtractionCost.lean#L384) — **The FRI extractor as a program.** It runs the scan (`scanProgram`) and interpolates the input word
- `def Fri.Spec.Extractor.extractProgram` [ArkLib/ProofSystem/Fri/Spec/Extraction/Program.lean:61](../../../ArkLib/ProofSystem/Fri/Spec/Extraction/Program.lean#L61) — The complete extraction algorithm over the charged immutable-input backend.

### `fiberCoeff` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.fiberCoeff` [ArkLib/ProofSystem/Binius/BinaryBasefold/Prelude/Fibers.lean:390](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Prelude/Fibers.lean#L390) — Helper for the fiber coefficients used in `quotientFiber`. It computes the coefficient of the `j`-th
- `def Whir.FiberChart.fiberCoeff` [ArkLib/ProofSystem/Whir/Instances/FiberChart.lean:193](../../../ArkLib/ProofSystem/Whir/Instances/FiberChart.lean#L193) — **Coefficient `w` of the fiber polynomial** over `y`: the coefficient of `X ^ w` of the polynomial o

### `fiberPoint` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.fiberPoint` [ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean:196](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Algebra.lean#L196) — **The point `u` of the fiber of `v` over `m` levels from level `i`**: the point of `S⁽ⁱ⁾` with the c
- `def Fri.fiberPoint` [ArkLib/ProofSystem/Fri/Rounds.lean:269](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L269) — **The points that the query `z` reads from word `i`**: the `2 ^ s i` points of the domain `ω.subdoma

### `finalCheck_perfectlyComplete` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.FinalEval.finalCheck_perfectlyComplete` [ArkLib/ProofSystem/Sumcheck/FinalEval.lean:247](../../../ArkLib/ProofSystem/Sumcheck/FinalEval.lean#L247) — **Perfect completeness of the final check**, for every type `W` of prover state and every invariant
- `theorem Whir.finalCheck_perfectlyComplete` [ArkLib/ProofSystem/Whir/Stage/Final.lean:154](../../../ArkLib/ProofSystem/Whir/Stage/Final.lean#L154) — **Perfect completeness of `finalCheck`.** If every pending claim holds on the message that the prove

### `finalMessage` (2 declarations, 2 files)

- `def Fri.Spec.finalMessage` [ArkLib/ProofSystem/Fri/Spec/Transcript.lean:47](../../../ArkLib/ProofSystem/Fri/Spec/Transcript.lean#L47) — The final polynomial message.
- `def Whir.finalMessage` [ArkLib/ProofSystem/Whir/Stage/Final.lean:76](../../../ArkLib/ProofSystem/Whir/Stage/Final.lean#L76) — **The final message.** The prover sends its message of `c` bits in the clear. The statement grows by

### `finalProtocolSpec` (2 declarations, 2 files)

- `abbrev Binius.BinaryBasefold.finalProtocolSpec` [ArkLib/ProofSystem/Binius/BinaryBasefold/Protocol.lean:191](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Protocol.lean#L191) — The protocol spec of the last block: `ϑ` Sum-check rounds, then the final value `c` in the clear.
- `abbrev Fri.finalProtocolSpec` [ArkLib/ProofSystem/Fri/Rounds.lean:393](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L393) — The protocol spec of the final fold: a challenge in `F`, then the final polynomial in the clear.

### `finalRel` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.finalRel` [ArkLib/ProofSystem/Binius/BinaryBasefold/Completeness.lean:205](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Completeness.lean#L205) — **The relation after the last block.** The statement is the final claim `s_ℓ`, the challenges `r'` a
- `def Fri.finalRel` [ArkLib/ProofSystem/Fri/Completeness.lean:176](../../../ArkLib/ProofSystem/Fri/Completeness.lean#L176) — **The relation after the final fold**, between the statement `(α, q)`, the words `w` and the prover'

### `finite_regularHighCutJets_card_le_dimensionSensitive_of_exponent` (2 declarations, 2 files)

- `theorem ReedSolomon.finite_regularHighCutJets_card_le_dimensionSensitive_of_exponent` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedIncidence.lean:278](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedIncidence.lean#L278) — A finite family of regular jets satisfying all high Taylor cuts and enough agreement cuts is bounded
- `theorem PolynomialDifferential.finite_regularHighCutJets_card_le_dimensionSensitive_of_exponent` [ArkLib/Data/Polynomial/Differential/TaylorChartIncidence.lean:379](../../../ArkLib/Data/Polynomial/Differential/TaylorChartIncidence.lean#L379) — A finite family of regular jets satisfying all high Taylor cuts and enough agreement cuts is bounded

### `firstVirtual` (2 declarations, 2 files)

- `def Spartan.Computable.firstVirtual` [ArkLib/ProofSystem/Spartan/Algebra/Computable.lean:77](../../../ArkLib/ProofSystem/Spartan/Algebra/Computable.lean#L77) — Construct the first virtual polynomial `eq(τ, ·) · (L_A L_B - L_C)` from the computable equality pol
- `def Spartan.Algebra.firstVirtual` [ArkLib/ProofSystem/Spartan/Algebra/Identities.lean:57](../../../ArkLib/ProofSystem/Spartan/Algebra/Identities.lean#L57) — The first sumcheck polynomial `G_τ(X) = eq(τ,X) F(X)`.

### `fixTape` (2 declarations, 2 files)

- `def Prover.fixTape` [ArkLib/OracleReduction/Execution.lean:519](../../../ArkLib/OracleReduction/Execution.lean#L519) — Give a prover a fixed tape for its private coins. Its state carries the tape position across all rou
- `def OracleComp.fixTape` [ArkLib/Security/PrivateCoins.lean:485](../../../ArkLib/Security/PrivateCoins.lean#L485) — Read the tape at the current position and advance it by one private draw.

### `fold` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.fold` [ArkLib/ProofSystem/Binius/BinaryBasefold/Prelude/Folding.lean:144](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Prelude/Folding.lean#L144) — Single-step fold : Given `f : S⁽ⁱ⁾ → L` and challenge `r`, produce `S⁽ⁱ⁺¹⁾ → L`, where `f⁽ⁱ⁺¹⁾ = fol
- `abbrev Fri.fold` [ArkLib/ProofSystem/Fri/Rounds.lean:331](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L331) — **The honest fold of round `j`**: `cpolyFold p (2 ^ s j) β`. If `y` has `2 ^ s j` distinct `2 ^ s j`

### `foldOracleReduction` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.CoreInteraction.foldOracleReduction` [ArkLib/ProofSystem/Binius/BinaryBasefold/Steps/Fold/Protocol.lean:123](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Steps/Fold/Protocol.lean#L123) — The oracle reduction of the `i`-th fold step.
- `def Fri.Spec.FoldPhase.foldOracleReduction` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:399](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L399) — The oracle reduction that is the `i`-th round of the FRI protocol.

### `foldPolynomials` (2 declarations, 2 files)

- `def ReedSolomon.foldPolynomials` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean:109](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean#L109) — The single polynomial left after `r` folding rounds of `2^r` polynomials. Round `j`, counted from ze
- `def ReedSolomon.Computable.foldPolynomials` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingComputable.lean:44](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingComputable.lean#L44) — Fold `2^r` computable polynomials to one using the `r` shared challenges in order.

### `foldRel` (2 declarations, 2 files)

- `def Fri.foldRel` [ArkLib/ProofSystem/Fri/Completeness.lean:93](../../../ArkLib/ProofSystem/Fri/Completeness.lean#L93) — **The relation at boundary `i`**, after `i` fold rounds, between the challenges `α`, the words `w` a
- `abbrev Whir.foldRel` [ArkLib/ProofSystem/Whir/Security/Fold.lean:339](../../../ArkLib/ProofSystem/Whir/Security/Fold.lean#L339) — **The candidate relation of a statement with one claim.** The message is a candidate with threshold

### `foldRound` (2 declarations, 2 files)

- `def Fri.foldRound` [ArkLib/ProofSystem/Fri/Rounds.lean:406](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L406) — **Fold round `i`**, for `i < k`, from the history of `i + 1` words to the history of `i + 2`. The st
- `abbrev Whir.foldRound` [ArkLib/ProofSystem/Whir/Stage/Fold.lean:104](../../../ArkLib/ProofSystem/Whir/Stage/Fold.lean#L104) — **One folding round** from `j + c + 1` bits to `j + c` bits, the round of `foldRoundOf` with no cast

### `foldRoundKnowledgeStateFunction` (2 declarations, 2 files)

- `def Fri.foldRoundKnowledgeStateFunction` [ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean:196](../../../ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean#L196) — **The state function of fold round `i`**, from `boundaryRelationNat i` to `boundaryRelationNat (i +
- `def Whir.foldRoundKnowledgeStateFunction` [ArkLib/ProofSystem/Whir/Security/Fold.lean:674](../../../ArkLib/ProofSystem/Whir/Security/Fold.lean#L674) — **The state function of a folding round**, from `foldRel R E (j + 1) (A - R.loss) word` to `foldRel

### `foldRoundPolynomials` (2 declarations, 2 files)

- `def ReedSolomon.foldRoundPolynomials` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean:97](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean#L97) — One folding round of `2^(m+1)` polynomials with the challenge `c = (θ, α, β)`. The new row `i` is `P
- `def ReedSolomon.Computable.foldRoundPolynomials` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingComputable.lean:30](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingComputable.lean#L30) — Combine every even-odd pair with the same equal-degree challenge.

### `foldRound_knowledgeTerminal` (2 declarations, 2 files)

- `theorem Fri.foldRound_knowledgeTerminal` [ArkLib/ProofSystem/Fri/Knowledge.lean:244](../../../ArkLib/ProofSystem/Fri/Knowledge.lean#L244) — **The terminal condition of fold round `i`.** If the output of the round satisfies `boundaryRelation
- `theorem Whir.foldRound_knowledgeTerminal` [ArkLib/ProofSystem/Whir/Security/Fold.lean:639](../../../ArkLib/ProofSystem/Whir/Security/Fold.lean#L639) — **The terminal condition of a folding round.** Let `d` bound the output row degrees, with `d + 1 = 2

### `foldRound_perfectlyComplete` (2 declarations, 2 files)

- `theorem Fri.foldRound_perfectlyComplete` [ArkLib/ProofSystem/Fri/Completeness.lean:153](../../../ArkLib/ProofSystem/Fri/Completeness.lean#L153) — **Perfect completeness of fold round `i`**: every honest run of the round accepts. The round takes t
- `theorem Whir.foldRound_perfectlyComplete` [ArkLib/ProofSystem/Whir/Stage/Fold.lean:209](../../../ArkLib/ProofSystem/Whir/Stage/Fold.lean#L209) — **Perfect completeness of one folding round**, for a folding round that satisfies the completeness i

### `foldRound_rbrKnowledgeSoundness` (2 declarations, 2 files)

- `theorem Fri.foldRound_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Fri/Knowledge.lean:268](../../../ArkLib/ProofSystem/Fri/Knowledge.lean#L268) — **Round-by-round knowledge soundness of fold round `i`**, from `boundaryRelation i` to `boundaryRela
- `theorem Whir.foldRound_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Whir/Security/Fold.lean:830](../../../ArkLib/ProofSystem/Whir/Security/Fold.lean#L830) — **Round-by-round knowledge soundness of one folding round**, from `foldRel R E (j + 1) (A - R.loss)

### `foldRows` (2 declarations, 2 files)

- `def ReedSolomon.foldRows` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean:61](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean#L61) — Apply `r` rounds of a row operation, reducing `2^r` input rows to one.
- `def Whir.foldRows` [ArkLib/ProofSystem/Whir/EvaluableCode.lean:101](../../../ArkLib/ProofSystem/Whir/EvaluableCode.lean#L101) — The rows of `m` combined by the multilinear weights at `r`: entry `w` is the multilinear extension o

### `foldRows_succ` (2 declarations, 2 files)

- `theorem ReedSolomon.foldRows_succ` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean:77](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean#L77) — A fold with a remaining round uses the first challenge before folding the resulting rows.
- `theorem Whir.foldRows_succ` [ArkLib/ProofSystem/Whir/EvaluableCode.lean:168](../../../ArkLib/ProofSystem/Whir/EvaluableCode.lean#L168) — Folding by `k + 1` challenges is fixing the lowest variable to `r 0` with `partialEvalLow`, then fol

### `foldState` (2 declarations, 2 files)

- `def Fri.Spec.foldState` [ArkLib/ProofSystem/Fri/Spec/FoldExecution.lean:30](../../../ArkLib/ProofSystem/Fri/Spec/FoldExecution.lean#L30) — The accumulated statement at a non-final folding boundary.
- `def Whir.foldState` [ArkLib/ProofSystem/Whir/Protocol/CloseSecurity.lean:508](../../../ArkLib/ProofSystem/Whir/Protocol/CloseSecurity.lean#L508) — Supported folding searches only rows with the prescribed width at each round.

### `foldWord` (2 declarations, 2 files)

- `def ProximityGap.foldWord` [ArkLib/Data/CodingTheory/ProximityGap/Folding.lean:216](../../../ArkLib/Data/CodingTheory/ProximityGap/Folding.lean#L216) — Fold a word. Takes a word `f` over `Fin (2 ^ n)` and randomness `a`, and returns a word over `Fin (2
- `def Whir.foldWord` [ArkLib/ProofSystem/Whir/Protocol/LevelSecurity.lean:115](../../../ArkLib/ProofSystem/Whir/Protocol/LevelSecurity.lean#L115) — **The word of fold level `j`**: the word of the oracle with every column folded by the history of th

### `foldWords` (2 declarations, 2 files)

- `def ReedSolomon.foldWords` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean:103](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean#L103) — The single word left after `r` folding rounds of `2^r` received words. Round `j`, counted from zero,
- `def Fri.Spec.foldWords` [ArkLib/ProofSystem/Fri/Spec/FoldExecution.lean:91](../../../ArkLib/ProofSystem/Fri/Spec/FoldExecution.lean#L91) — Recover the arbitrary committed words from the non-final folding transcript.

### `foldedDomain` (2 declarations, 2 files)

- `def ReedSolomon.Folded.foldedDomain` [ArkLib/Data/CodingTheory/ReedSolomon/Folded.lean:192](../../../ArkLib/Data/CodingTheory/ReedSolomon/Folded.lean#L192) — The `s * \|ι\|` folded evaluation points as an embedding `ι × Fin s ↪ F`, with injectivity supplied by
- `def Whir.FiberChart.foldedDomain` [ArkLib/ProofSystem/Whir/Instances/FiberChart.lean:148](../../../ArkLib/ProofSystem/Whir/Instances/FiberChart.lean#L148) — **The folded domain** `D ^ (2 ^ k)` of a smooth domain `D` of size `2 ^ (k + n)`: the subdomain of `

### `foldedDomain_apply` (2 declarations, 2 files)

- `lemma ReedSolomon.Folded.foldedDomain_apply` [ArkLib/Data/CodingTheory/ReedSolomon/Folded.lean:198](../../../ArkLib/Data/CodingTheory/ReedSolomon/Folded.lean#L198) — (no docstring)
- `theorem Whir.FiberChart.foldedDomain_apply` [ArkLib/ProofSystem/Whir/Instances/FiberChart.lean:160](../../../ArkLib/ProofSystem/Whir/Instances/FiberChart.lean#L160) — **Position `y` of the folded domain** is the `2 ^ k`-th power of every point of the fiber over `y`.

### `forwardMonitor` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.HonestTraversal.forwardMonitor` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestTraversal.lean:72](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestTraversal.lean#L72) — The capacity monitor restricted to one tag on the forward permutation slot. A proof device, noncompu
- `def DuplexSpongeFS.CompletenessError.TaggedFreshness.forwardMonitor` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean:59](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean#L59) — Restrict the actual mixed monitor to one honest forward tag.

### `fst_map_withQueryLog` (2 declarations, 2 files)

- `theorem NARG.Verifier.fst_map_withQueryLog` [ArkLib/NonInteractiveArgument/NARG.lean:318](../../../ArkLib/NonInteractiveArgument/NARG.lean#L318) — (no docstring)
- `theorem fst_map_withQueryLog` [ArkLib/OracleReduction/InteractiveProof/Soundness.lean:95](../../../ArkLib/OracleReduction/InteractiveProof/Soundness.lean#L95) — (no docstring)

### `fullError` (2 declarations, 2 files)

- `def Binius.FRIBinius.RingSwitch.fullError` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:122](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L122) — Each full-protocol challenge keeps its component's error bound.
- `def Binius.FRIBinius.Unrolled.fullError` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean:56](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean#L56) — The batching loss on the head's challenge, then the errors of the Binary Basefold opening.

### `fullError_sum` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullError_sum` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:131](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L131) — The full challenge-error sum is the frontend loss plus the opening's challenge sum.
- `theorem Binius.FRIBinius.Unrolled.fullError_sum` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean:92](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/Spec.lean#L92) — The challenge-error sum is the batching loss plus the opening's sum.

### `fullReduction` (2 declarations, 2 files)

- `def Binius.FRIBinius.RingSwitch.fullReduction` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:115](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L115) — The frontend and opening provers share the same packed-polynomial witness.
- `def Binius.FRIBinius.Unrolled.fullReduction` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:110](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L110) — The unrolled FRI-Binius reduction: the honest head, then `tailReduction`. Its verifier is `fullVerif

### `fullReduction_perfectCompleteness` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullReduction_perfectCompleteness` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:192](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L192) — Exact first-codeword encodings give perfect completeness of the full protocol.
- `theorem Binius.FRIBinius.Unrolled.fullReduction_perfectCompleteness` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:241](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L241) — Perfect completeness of unrolled FRI-Binius for exact packed encodings.

### `fullReduction_perfectCompleteness_and_knowledgeSoundness` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullReduction_perfectCompleteness_and_knowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:316](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L316) — The prefix followed by Binary Basefold is perfectly complete on exact encodings and ordinarily knowl
- `theorem Binius.FRIBinius.Unrolled.fullReduction_perfectCompleteness_and_knowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:267](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L267) — Unrolled FRI-Binius is perfectly complete for exact packed encodings and knowledge sound at the sum

### `fullTranscript_branchPathOf` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.fullTranscript_branchPathOf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:312](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L312) — The branch path's transcript **is** the branch transcript — definitional on the star tree.
- `theorem CoordinateWise.SingleRound.fullTranscript_branchPathOf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:284](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L284) — The branch path's transcript **is** the branch transcript — definitional on the star tree, since the

### `fullVerifier` (2 declarations, 2 files)

- `def Binius.FRIBinius.RingSwitch.fullVerifier` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:108](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L108) — The frontend followed by the concrete opening verifier.
- `def Binius.FRIBinius.Unrolled.fullVerifier` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:102](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L102) — The unrolled FRI-Binius verifier: the tensor batching head, then `tailVerifier`.

### `fullVerifier_knowledgeSoundness` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullVerifier_knowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:268](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L268) — Ordinary knowledge soundness at the sum of the frontend and opening challenge errors.
- `theorem Binius.FRIBinius.Unrolled.fullVerifier_knowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:189](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L189) — Ordinary knowledge soundness at the sum of the challenge errors.

### `fullVerifier_knowledgeSoundness_concrete` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullVerifier_knowledgeSoundness_concrete` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:292](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L292) — Ordinary knowledge soundness with the block-size coefficient on the folding term.
- `theorem Binius.FRIBinius.Unrolled.fullVerifier_knowledgeSoundness_concrete` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:214](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L214) — Knowledge soundness with the error bound retaining the folding block size.

### `fullVerifier_rbrKnowledgeSoundness` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:172](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L172) — The full verifier is round-by-round knowledge sound.
- `theorem Binius.FRIBinius.Unrolled.fullVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:171](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L171) — Round-by-round knowledge soundness of unrolled FRI-Binius, with error `fullError`.

### `fullVerifier_soundness` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullVerifier_soundness` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:280](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L280) — Ordinary soundness for the input language at the same challenge-error sum.
- `theorem Binius.FRIBinius.Unrolled.fullVerifier_soundness` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:201](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L201) — Soundness for the language of the input relation at the sum of the challenge errors.

### `fullVerifier_soundness_concrete` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.fullVerifier_soundness_concrete` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:304](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L304) — Ordinary soundness for the input language with the block-size-dependent bound.
- `theorem Binius.FRIBinius.Unrolled.fullVerifier_soundness_concrete` [ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean:227](../../../ArkLib/ProofSystem/Binius/FRIBinius/Unrolled/General.lean#L227) — Soundness for the language of the input relation with the error bound retaining the folding block si

### `functionBindingGame` (2 declarations, 2 files)

- `abbrev Commitment.functionBindingGame` [ArkLib/Commitments/Functional/Basic.lean:319](../../../ArkLib/Commitments/Functional/Basic.lean#L319) — The function-binding game for a specific adversary.
- `def FunctionalCommitment.functionBindingGame` [ArkLib/Commitments/FunctionalCommitment/JointBinding.lean:116](../../../ArkLib/Commitments/FunctionalCommitment/JointBinding.lean#L116) — The adversary runs its prover once. After the full transcript is available, the verifier checks ever

### `functionalCommitment` (2 declarations, 2 files)

- `abbrev KZG.functionalCommitment` [ArkLib/Commitments/Functional/KZG/FunctionalCommitment.lean:221](../../../ArkLib/Commitments/Functional/KZG/FunctionalCommitment.lean#L221) — KZG as a functional commitment with the trapdoor sampler `sdhTrapdoorSampler F` of VCVio's `SDH.samp
- `abbrev FunctionalCommitment.Merkle.functionalCommitment` [ArkLib/Commitments/FunctionalCommitment/Merkle.lean:84](../../../ArkLib/Commitments/FunctionalCommitment/Merkle.lean#L84) — The Merkle tree as a functional commitment over the hash oracle. Commit builds the hash tree, return

### `gamma` (2 declarations, 2 files)

- `def RationalFunctions.HenselNumerators.gamma` [ArkLib/Data/Polynomial/RationalFunctions/HenselNumerators/Sequence.lean:350](../../../ArkLib/Data/Polynomial/RationalFunctions/HenselNumerators/Sequence.lean#L350) — The chosen power series `γ = ∑ α_t (X - x₀)^t`, induced by the selected regular numerator sequence f
- `def ToyProblem.Impl.FRS.gamma` [ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean:85](../../../ArkLib/ProofSystem/ToyProblem/Impl/FRS.lean#L85) — The shared high-order generator `γ` of `gamma_exists`.

### `gammaAgreementSet` (2 declarations, 2 files)

- `def ToyProblem.Impl.IRS.gammaAgreementSet` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:210](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L210) — Maximal column agreement set computed from the fresh challenge and the prover's post-challenge messa
- `def ToyProblem.Spec.gammaAgreementSet` [ArkLib/ProofSystem/ToyProblem/Spec/ErasureDecoder.lean:265](../../../ArkLib/ProofSystem/ToyProblem/Spec/ErasureDecoder.lean#L265) — The source-faithful maximal agreement set computed after `γ` and `g` are known.

### `gammaAgreementSet_card_of_gammaState` (2 declarations, 2 files)

- `theorem ToyProblem.Impl.IRS.gammaAgreementSet_card_of_gammaState` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:226](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L226) — A post-`γ` knowledge state makes the computed maximal interleaved agreement set large.
- `theorem ToyProblem.Spec.gammaAgreementSet_card_of_gammaState` [ArkLib/ProofSystem/ToyProblem/Spec/ErasureDecoder.lean:289](../../../ArkLib/ProofSystem/ToyProblem/Spec/ErasureDecoder.lean#L289) — A `GammaState` witness makes the computed maximal agreement set large.

### `gate` (2 declarations, 2 files)

- `def Plonk.GrandProduct.gate` [ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean:68](../../../ArkLib/ProofSystem/Plonk/GrandProduct/Data.lean#L68) — Compute the gate residual within the common degree budget.
- `def OracleComp.Subdistribution.gate` [ArkLib/Security/PermutationProgramming/Subdistribution.lean:131](../../../ArkLib/Security/PermutationProgramming/Subdistribution.lean#L131) — Draw an answer, kill rejected draws, and retain the answer with its deterministic state.

### `gatePolynomial` (2 declarations, 2 files)

- `def Plonk.gatePolynomial` [ArkLib/ProofSystem/Plonk/Encoding/Basic.lean:131](../../../ArkLib/ProofSystem/Plonk/Encoding/Basic.lean#L131) — The gate residual, using Mathlib's noncomputable polynomial arithmetic.
- `def Plonk.Computable.gatePolynomial` [ArkLib/ProofSystem/Plonk/Encoding/Computable.lean:51](../../../ArkLib/ProofSystem/Plonk/Encoding/Computable.lean#L51) — Assemble the gate residual from executable polynomials.

### `generatorBatch` (2 declarations, 2 files)

- `abbrev Polynomial.generatorBatch` [ArkLib/Data/Polynomial/GeneratorBatch.lean:32](../../../ArkLib/Data/Polynomial/GeneratorBatch.lean#L32) — Combine a polynomial family with a vector of scalar weights. `GeneratorBatch.batch` implements the s
- `def VanishingCheck.Univariate.generatorBatch` [ArkLib/ProofSystem/VanishingCheck/Univariate/GeneratorBatch.lean:106](../../../ArkLib/ProofSystem/VanishingCheck/Univariate/GeneratorBatch.lean#L106) — **Generator batching**, as a `Choreo` script on a statement `s` with input oracles `o`. The only mes

### `grid` (2 declarations, 2 files)

- `def NestedEvaluationTree.grid` [ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean:138](../../../ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean#L138) — The tree whose level `i` carries the labels `label i` below every node.
- `def Sumcheck.Rule.grid` [ArkLib/ProofSystem/Sumcheck/Codec.lean:149](../../../ArkLib/ProofSystem/Sumcheck/Codec.lean#L149) — **The rule of the plain round over the grid `D`**: one term for each point `D i`, with weight `1`. I

### `guruswami_sudan_for_proximity_gap_existence` (2 declarations, 2 files)

- `lemma GuruswamiSudan.guruswami_sudan_for_proximity_gap_existence` [ArkLib/Data/CodingTheory/GuruswamiSudan/GuruswamiSudan.lean:895](../../../ArkLib/Data/CodingTheory/GuruswamiSudan/GuruswamiSudan.lean#L895) — Constructive witness extraction for the Guruswami–Sudan system. When the computable `hasWitnessC` ch
- `lemma ProximityGap.guruswami_sudan_for_proximity_gap_existence` [ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ListDecoding/Guruswami.lean:57](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ListDecoding/Guruswami.lean#L57) — The first part of BCIKS20 Lemma 5.3: for messages of degree at most `k`, a nonzero multiplicity-`m`

### `guruswami_sudan_for_proximity_gap_property` (2 declarations, 2 files)

- `lemma GuruswamiSudan.guruswami_sudan_for_proximity_gap_property` [ArkLib/Data/CodingTheory/GuruswamiSudan/GuruswamiSudan.lean:934](../../../ArkLib/Data/CodingTheory/GuruswamiSudan/GuruswamiSudan.lean#L934) — Constructive witness property for the Guruswami–Sudan system. When `m > 0` and the codeword polynomi
- `lemma ProximityGap.guruswami_sudan_for_proximity_gap_property` [ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ListDecoding/Guruswami.lean:71](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ListDecoding/Guruswami.lean#L71) — The second part of BCIKS20 Lemma 5.3: for messages of degree at most `k`, weighted degree strictly b

### `harmonic_eq_sum_fin` (2 declarations, 2 files)

- `theorem ReedSolomon.HiddenDerivative.harmonic_eq_sum_fin` [ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/WeightedSupport/Moments.lean:67](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/WeightedSupport/Moments.lean#L67) — The harmonic number as a sum over `Fin n`.
- `theorem ReedSolomon.HiddenDerivative.RatePartition.harmonic_eq_sum_fin` [ArkLib/Data/CodingTheory/HiddenDerivative/Parameters/RatePartition/Moment.lean:77](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Parameters/RatePartition/Moment.lean#L77) — The harmonic number as a sum over `Fin n`.

### `hash` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.D2SQuery.hash` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean:101](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean#L101) — Hash lookup or fresh uniform capacity, recording repeated queries as well.
- `def DuplexSpongeFS.CompletenessError.TaggedExecution.hash` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean:65](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean#L65) — Explicit injection of the initial hash query.

### `historyImpl` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.D2SQuery.historyImpl` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/HistoryGame.lean:217](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/HistoryGame.lean#L217) — The proof game answers queries by the sampled-table handler and records their histories.
- `def Interactive.DuplexSponge.LazyTable.historyImpl` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean:39](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean#L39) — Track programmer targets alongside the actual lazy conditional permutation trace. A proof device, no

### `honestHistory` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.honestHistory` [ArkLib/ProofSystem/Binius/BinaryBasefold/Completeness.lean:110](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Completeness.lean#L110) — **The honest history of `b + 1` words** after the challenges `r'`: word `j` is the honest word `f⁽ϑʲ
- `def Fri.Spec.honestHistory` [ArkLib/ProofSystem/Fri/Spec/HonestExecution.lean:99](../../../ArkLib/ProofSystem/Fri/Spec/HonestExecution.lean#L99) — The actual final verifier's materialization of all honest commitments.

### `honestVerifierErrorEnvelope` (2 declarations, 2 files)

- `def Interactive.Reduction.honestVerifierErrorEnvelope` [ArkLib/Interactive/Security/ZeroKnowledge.lean:149](../../../ArkLib/Interactive/Security/ZeroKnowledge.lean#L149) — The supremum of `error stmt` over statements in `inputRelation.language` with size at most `n`, equa
- `def Reduction.honestVerifierErrorEnvelope` [ArkLib/OracleReduction/InteractiveProof/ZeroKnowledge.lean:137](../../../ArkLib/OracleReduction/InteractiveProof/ZeroKnowledge.lean#L137) — **[CO25, Definition 7.3; ChiesaYogev2024, Definition 13.1.7]** The size-dependent HVZK error envelop

### `honestVerifierView` (2 declarations, 2 files)

- `def Interactive.Reduction.honestVerifierView` [ArkLib/Interactive/Security/ZeroKnowledge.lean:90](../../../ArkLib/Interactive/Security/ZeroKnowledge.lean#L90) — Sample the honest verifier's view, as in [CO25, Definition 7.2], with the verifier's world queries a
- `def Reduction.honestVerifierView` [ArkLib/OracleReduction/InteractiveProof/ZeroKnowledge.lean:65](../../../ArkLib/OracleReduction/InteractiveProof/ZeroKnowledge.lean#L65) — The public-coin honest-verifier view: the statement and complete transcript. Each verifier message i

### `honest_check` (2 declarations, 2 files)

- `theorem QuotientZeroTest.honest_check` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:170](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L170) — The honest quotient passes at every point, including points inside the domain.
- `theorem RingSwitching.Packing.CheckedObservation.honest_check` [ArkLib/ProofSystem/RingSwitching/Packing/CheckedObservation.lean:45](../../../ArkLib/ProofSystem/RingSwitching/Packing/CheckedObservation.lean#L45) — Every correct original claim passes the observation check on its honest message.

### `hypercubePoint` (2 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.hypercubePoint` [ArkLib/Commitments/Functional/Hachi/ZeroCheck/Constraints.lean:866](../../../ArkLib/Commitments/Functional/Hachi/ZeroCheck/Constraints.lean#L866) — Assemble a point from a fixed prefix and a Boolean suffix.
- `def MvPolynomial.hypercubePoint` [ArkLib/Data/MvPolynomial/Hypercube.lean:35](../../../ArkLib/Data/MvPolynomial/Hypercube.lean#L35) — Assemble a full point from a fixed prefix and a Boolean suffix.

### `hypercubeSum` (2 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.hypercubeSum` [ArkLib/Commitments/Functional/Hachi/ZeroCheck/Constraints.lean:900](../../../ArkLib/Commitments/Functional/Hachi/ZeroCheck/Constraints.lean#L900) — Partial sum of `H` over the trailing cube coordinates: `hypercubeSum H i cs = ∑_{x ∈ {0,1}^{m₀ − i}}
- `def MvPolynomial.hypercubeSum` [ArkLib/Data/MvPolynomial/Hypercube.lean:39](../../../ArkLib/Data/MvPolynomial/Hypercube.lean#L39) — Sum a polynomial over Boolean completions of a fixed challenge prefix.

### `hypercubeSum_zero` (2 declarations, 2 files)

- `theorem ArkLib.Lattices.Ajtai.InnerOuter.hypercubeSum_zero` [ArkLib/Commitments/Functional/Hachi/ZeroCheck/Constraints.lean:1116](../../../ArkLib/Commitments/Functional/Hachi/ZeroCheck/Constraints.lean#L1116) — The full-cube sum, with the empty challenge prefix unfolded: `hypercubeSum … 0` ranges over every Bo
- `theorem MvPolynomial.hypercubeSum_zero` [ArkLib/Data/MvPolynomial/Hypercube.lean:44](../../../ArkLib/Data/MvPolynomial/Hypercube.lean#L44) — The initial sum is the ordinary Boolean sum.

### `injOn` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomain.injOn` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:329](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L329) — A concrete coset FFT domain is injective on every set.
- `lemma Domain.FftDomain.injOn` [ArkLib/Data/Domain/FftDomain/Defs.lean:157](../../../ArkLib/Data/Domain/FftDomain/Defs.lean#L157) — An FFT domain is injective on every set.

### `injective` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomain.injective` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:324](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L324) — A concrete coset FFT domain is injective as a function.
- `lemma Domain.FftDomain.injective` [ArkLib/Data/Domain/FftDomain/Defs.lean:153](../../../ArkLib/Data/Domain/FftDomain/Defs.lean#L153) — An FFT domain is injective as a function.

### `input` (2 declarations, 2 files)

- `def KZG.Generic.input` [ArkLib/Commitments/Functional/KZG/Generic/Adversary.lean:55](../../../ArkLib/Commitments/Functional/KZG/Generic/Adversary.lean#L55) — Initial handles index the committer and verifier keys, with no target inputs.
- `def Sumcheck.input` [ArkLib/ProofSystem/Sumcheck/Basic.lean:94](../../../ArkLib/ProofSystem/Sumcheck/Basic.lean#L94) — **The input oracle with `k` variables left.** It holds a polynomial in `Input R deg k` and answers a

### `instChallengeSampleable` (2 declarations, 2 files)

- `instance Binius.BinaryBasefold.ProductClaim.instChallengeSampleable` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:221](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L221) — (no docstring)
- `instance RingSwitching.Packing.OpeningAdapter.instChallengeSampleable` [ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean:120](../../../ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean#L120) — Challenge samplers of the context projection followed by the opening.

### `instMessageInterface` (2 declarations, 2 files)

- `instance Binius.BinaryBasefold.ProductClaim.instMessageInterface` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:216](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L216) — (no docstring)
- `instance RingSwitching.Packing.OpeningAdapter.instMessageInterface` [ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean:115](../../../ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean#L115) — Message interfaces of the context projection followed by the opening.

### `instOracleInterfaceMessagePSpec` (2 declarations, 2 files)

- `instance Sumcheck.Spec.instOracleInterfaceMessagePSpec` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:134](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L134) — Every sent sum-check polynomial uses the univariate evaluation interface.
- `instance Sumcheck.Spec.SingleRound.instOracleInterfaceMessagePSpec` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:186](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L186) — (no docstring)

### `instOutputOracleInterface` (2 declarations, 2 files)

- `instance SendClaim.instOutputOracleInterface` [ArkLib/ProofSystem/Component/SendClaim.lean:64](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L64) — (no docstring)
- `instance SendSingleWitness.instOutputOracleInterface` [ArkLib/ProofSystem/Component/SendWitness.lean:203](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L203) — (no docstring)

### `instSampleableTypeChallengePSpec` (2 declarations, 2 files)

- `instance Fri.Spec.instSampleableTypeChallengePSpec` [ArkLib/ProofSystem/Fri/Spec/Completeness.lean:150](../../../ArkLib/ProofSystem/Fri/Spec/Completeness.lean#L150) — Uniform challenge sampling for the complete folding and query schedule.
- `instance Sumcheck.Spec.SingleRound.instSampleableTypeChallengePSpec` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:196](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L196) — (no docstring)

### `interact` (2 declarations, 2 files)

- `def FunctionalCommitment.interact` [ArkLib/Commitments/FunctionalCommitment/Security.lean:197](../../../ArkLib/Commitments/FunctionalCommitment/Security.lean#L197) — Run the opening interaction for the query `q` and return the verifier's decision on `stmt` and the t
- `def Interactive.DuplexSponge.HonestInteraction.interact` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestInteraction.lean:30](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestInteraction.lean#L30) — Run the source prover against independently drawn challenges, executing every prover step and its te

### `inverseAnswer` (2 declarations, 2 files)

- `def OracleComp.RandomPermutation.inverseAnswer` [ArkLib/Security/PermutationProgramming/Conditioning.lean:141](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L141) — A fresh inverse answer must be an unused input.
- `def OracleComp.PermutationTrace.inverseAnswer` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:63](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L63) — A fresh inverse answer must be an unused input.

### `isAffinePersistent_of_commonAgreement` (2 declarations, 2 files)

- `theorem ReedMuller.isAffinePersistent_of_commonAgreement` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/PersistenceDescent.lean:153](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/PersistenceDescent.lean#L153) — Let `K₀ ⊆ F` be finite fields, with `q₀ = \|K₀\|`. Suppose `H = L_σ g` on a set `T` of at least `B + q
- `theorem ReedSolomon.isAffinePersistent_of_commonAgreement` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/PersistenceDescent.lean:155](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/PersistenceDescent.lean#L155) — If `H = L g` on at least `B + 1` candidate agreement points, then `P` is persistent at `B`. The boun

### `isAffinePersistent_of_mem_chartExcluded` (2 declarations, 2 files)

- `theorem ReedMuller.isAffinePersistent_of_mem_chartExcluded` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/NonpersistentCount.lean:81](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/NonpersistentCount.lean#L81) — A transported candidate whose chart point is excluded is persistent. Let `b` be a basis of `L` over
- `theorem ReedSolomon.isAffinePersistent_of_mem_chartExcluded` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/ChartIncidence.lean:424](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/ChartIncidence.lean#L424) — A regular root whose chart point is excluded is persistent. Let `p` be the exponential characteristi

### `iterateDown` (2 declarations, 2 files)

- `def Interactive.StageChain.Provers.iterateDown` [ArkLib/Interactive/Security/Composition/ChainCompleteness.lean:413](../../../ArkLib/Interactive/Security/Composition/ChainCompleteness.lean#L413) — **Provers for a count-down family of chains.** `c k` is the chain with `k` segments left, as in `Sta
- `def Interactive.StageChain.RbrSoundnessStages.iterateDown` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1248](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1248) — **RBR soundness stages for a count-down family of chains.** `c k` is the chain with `k` segments lef

### `jetDegree` (2 declarations, 2 files)

- `def ReedSolomon.HiddenDerivative.FirstOrderFiniteRateParameters.jetDegree` [ArkLib/Data/CodingTheory/HiddenDerivative/Parameters/FirstOrder/FiniteRateParameters.lean:94](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Parameters/FirstOrder/FiniteRateParameters.lean#L94) — The total jet-degree cap belonging to a finite rate parameter certificate.
- `def PolynomialDifferential.jetDegree` [ArkLib/Data/Polynomial/Differential/JetDegree.lean:57](../../../ArkLib/Data/Polynomial/Differential/JetDegree.lean#L57) — The individual degree in the formal Hasse variable `Y_j`.

### `jointRun` (2 declarations, 2 files)

- `def Interactive.Choreo.jointRun` [ArkLib/Interactive/Choreo/Projection.lean:277](../../../ArkLib/Interactive/Choreo/Projection.lean#L277) — **Joint execution of a script.** `jointRun s stmt inData wit` runs the script `s stmt` as one progra
- `def Reduction.jointRun` [ArkLib/OracleReduction/LiftContext/Reduction.lean:487](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L487) — Run the outer prover and inner verifier on their respective inputs.

### `keygen` (2 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.keygen` [ArkLib/Commitments/Functional/Hachi/Commitment.lean:86](../../../ArkLib/Commitments/Functional/Hachi/Commitment.lean#L86) — Honest **key generation**: sample the inner/outer/short Ajtai matrices `(A, B, D)` uniformly (matchi
- `def KZG.keygen` [ArkLib/Commitments/Functional/KZG/Basic.lean:86](../../../ArkLib/Commitments/Functional/KZG/Basic.lean#L86) — Key generation samples a uniform nonzero trapdoor and returns both keys. It is noncomputable only be

### `knowledgeSoundnessQueryBounded` (2 declarations, 2 files)

- `theorem NARGSerialization.knowledgeSoundnessQueryBounded` [ArkLib/NonInteractiveArgument/Serialization/Legacy.lean:175](../../../ArkLib/NonInteractiveArgument/Serialization/Legacy.lean#L175) — One parsed extractor works for every public-query budget.
- `def Verifier.StateRestoration.knowledgeSoundnessQueryBounded` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:382](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L382) — One non-rewinding extractor for all query budgets: `∃ E, ∀ t, ∀ P with ≤ t selected queries, Pr[vali

### `knowledgeSoundnessQueryBoundedWithExtractor` (2 declarations, 2 files)

- `theorem NARGSerialization.knowledgeSoundnessQueryBoundedWithExtractor` [ArkLib/NonInteractiveArgument/Serialization/Legacy.lean:156](../../../ArkLib/NonInteractiveArgument/Serialization/Legacy.lean#L156) — The parsed extractor preserves knowledge soundness with exactly the same error and budget.
- `def Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:364](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L364) — For the fixed extractor `E` and budget `t`, require `Pr[valid verifier output ∧ extraction failure]

### `knowledgeSoundness_iff_relationSoundness` (2 declarations, 2 files)

- `theorem Verifier.StateRestoration.knowledgeSoundness_iff_relationSoundness` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:546](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L546) — Unrestricted SR knowledge soundness is SR relation soundness for the input language, with the same e
- `theorem Verifier.knowledgeSoundness_iff_relationSoundness` [ArkLib/OracleReduction/Security/UnboundedExtraction.lean:194](../../../ArkLib/OracleReduction/Security/UnboundedExtraction.lean#L194) — Knowledge soundness, which places no resource bound on its extractor, is equivalent to relation soun

### `lastPathAux` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.lastPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:278](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L278) — Index-generic: at the last round every tree is a leaf, so its only path is the empty one.
- `def CoordinateWise.SingleRound.lastPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:249](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L249) — Index-generic: at the last round every tree is a leaf, so its only path is the empty one.

### `le_affineMcaError` (2 declarations, 2 files)

- `theorem ReedMuller.le_affineMcaError` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:276](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L276) — One pair of received words bounds the Reed–Muller error from below.
- `theorem ReedSolomon.le_affineMcaError` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:206](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L206) — One pair of received words bounds the affine error from below.

### `leftpad` (2 declarations, 2 files)

- `def Fin.leftpad` [ArkLib/Data/Fin/Tuple/Defs.lean:99](../../../ArkLib/Data/Fin/Tuple/Defs.lean#L99) — Pad a `Fin`-indexed vector on the left with an element `a`. This becomes truncation if `n < m`.
- `def Matrix.leftpad` [ArkLib/Data/Matrix/Basic.lean:28](../../../ArkLib/Data/Matrix/Basic.lean#L28) — (no docstring)

### `length` (2 declarations, 2 files)

- `def LinearCode.length` [ArkLib/Data/CodingTheory/Basic/LinearCode.lean:246](../../../ArkLib/Data/CodingTheory/Basic/LinearCode.lean#L246) — The length of a linear code.
- `def Interactive.PartialTranscript.length` [ArkLib/Interactive/Transcript.lean:177](../../../ArkLib/Interactive/Transcript.lean#L177) — The number of moves already made.

### `liftContext_knowledgeSoundness` (2 declarations, 2 files)

- `theorem OracleVerifier.liftContext_knowledgeSoundness` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:290](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L290) — Lift knowledge soundness, using a default inner witness if inner extraction fails.
- `theorem Verifier.liftContext_knowledgeSoundness` [ArkLib/OracleReduction/LiftContext/Reduction.lean:703](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L703) — Lifting preserves knowledge soundness. A default inner input witness lets the lifted extractor use t

### `liftContext_nonAdaptiveSoundness` (2 declarations, 2 files)

- `theorem Interactive.Choreo.liftContext_nonAdaptiveSoundness` [ArkLib/Interactive/Choreo/Lift.lean:652](../../../ArkLib/Interactive/Choreo/Lift.lean#L652) — **Soundness of a lifted script.** Let the oracle verifier of `s` be sound with error `ε`. Let the st
- `theorem Interactive.OracleVerifier.liftContext_nonAdaptiveSoundness` [ArkLib/Interactive/Oracle/LiftContext.lean:363](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L363) — If `V` is sound with error `ε` and the statement lens on statements with oracle data is sound for `V

### `liftContext_perfectCompleteness` (2 declarations, 2 files)

- `theorem OracleReduction.liftContext_perfectCompleteness` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:258](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L258) — (no docstring)
- `theorem Reduction.liftContext_perfectCompleteness` [ArkLib/OracleReduction/LiftContext/Reduction.lean:645](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L645) — (no docstring)

### `liftContext_rbrKnowledgeSoundness` (2 declarations, 2 files)

- `theorem OracleVerifier.liftContext_rbrKnowledgeSoundness` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:390](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L390) — Lifting preserves the round-by-round knowledge soundness bound.
- `theorem Verifier.liftContext_rbrKnowledgeSoundness` [ArkLib/OracleReduction/LiftContext/Reduction.lean:824](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L824) — Context lifting preserves round-by-round knowledge soundness at every fixed prefix with the same err

### `liftContext_rbrKnowledgeSoundnessPrefixDraw` (2 declarations, 2 files)

- `theorem Interactive.Choreo.liftContext_rbrKnowledgeSoundnessPrefixDraw` [ArkLib/Interactive/Choreo/Lift.lean:697](../../../ArkLib/Interactive/Choreo/Lift.lean#L697) — **Round-by-round knowledge soundness of a lifted script.** Let the oracle verifier of `s` be round-b
- `theorem Interactive.OracleVerifier.liftContext_rbrKnowledgeSoundnessPrefixDraw` [ArkLib/Interactive/Oracle/LiftContext.lean:480](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L480) — If `V` is round-by-round knowledge sound with error `ε` and the extractor lens on statements with or

### `liftContext_rbrKnowledgeSoundnessWith` (2 declarations, 2 files)

- `theorem OracleVerifier.liftContext_rbrKnowledgeSoundnessWith` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:360](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L360) — Lifting preserves the named certificate and its error function.
- `theorem Verifier.liftContext_rbrKnowledgeSoundnessWith` [ArkLib/OracleReduction/LiftContext/Reduction.lean:796](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L796) — Context lifting preserves the named extractor and knowledge state at every fixed prefix, with the sa

### `liftContext_rbrSoundness` (2 declarations, 2 files)

- `theorem OracleVerifier.liftContext_rbrSoundness` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:312](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L312) — Lifting preserves the round-by-round soundness bound.
- `theorem Verifier.liftContext_rbrSoundness` [ArkLib/OracleReduction/LiftContext/Reduction.lean:775](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L775) — Context lifting preserves round-by-round soundness at every fixed prefix with the same error.

### `liftContext_rbrSoundnessUsing` (2 declarations, 2 files)

- `theorem Interactive.Choreo.liftContext_rbrSoundnessUsing` [ArkLib/Interactive/Choreo/Lift.lean:671](../../../ArkLib/Interactive/Choreo/Lift.lean#L671) — **Round-by-round soundness of a lifted script.** Let the oracle verifier of `s` be round-by-round so
- `theorem Interactive.OracleVerifier.liftContext_rbrSoundnessUsing` [ArkLib/Interactive/Oracle/LiftContext.lean:453](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L453) — If `V` is round-by-round sound with error `ε` and the statement lens on statements with oracle data

### `liftContext_soundness` (2 declarations, 2 files)

- `theorem OracleVerifier.liftContext_soundness` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:275](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L275) — Lifting the reduction preserves soundness, assuming the lens satisfies its soundness conditions
- `theorem Verifier.liftContext_soundness` [ArkLib/OracleReduction/LiftContext/Reduction.lean:668](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L668) — Lifting the reduction preserves soundness, assuming the lens satisfies its soundness conditions

### `linearClaim` (2 declarations, 2 files)

- `def ReedSolomon.linearClaim` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaims.lean:59](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaims.lean#L59) — The claim value `⟨coef(U), v⟩ = ∑_{j ≤ d} [X^j] U · v_j`. The weight vector `v` has length `d + 1`.
- `def ReedSolomon.Computable.linearClaim` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsExact.lean:43](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsExact.lean#L43) — Evaluate the weighted sum of the first `d + 1` coefficients of a computable polynomial.

### `locallyBounded_toKnowledgeStateFunction` (2 declarations, 2 files)

- `theorem Interactive.StateFunction.locallyBounded_toKnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean:89](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean#L89) — **The local bound of `toKnowledgeStateFunction`.** Suppose that the state function `F` has the bound
- `theorem Interactive.RBRKnowledgeCert.locallyBounded_toKnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/ToKnowledgeTree.lean:263](../../../ArkLib/Interactive/Security/RoundByRound/ToKnowledgeTree.lean#L263) — The knowledge state function of a family of certificates meets the local bounds of the trees: at eve

### `logImpl` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.LazyTable.logImpl` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean:90](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/LazyTable.lean#L90) — The lazy trace with a log of the programmer's targets. A proof device, noncomputable through `Permut
- `def Interactive.Legacy.logImpl` [ArkLib/Interactive/Legacy/Execution.lean:774](../../../ArkLib/Interactive/Legacy/Execution.lean#L774) — Record each shared-oracle query and its answer in the state, beside the shared state.

### `mapCost` (2 declarations, 2 files)

- `theorem Interactive.NARG.Verifier.knowledgeSoundnessWithResources.mapCost` [ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean:193](../../../ArkLib/Interactive/NonInteractive/MeasuredSecurity.lean#L193) — **Change of cost model.** Map every price of the program and the budget by a monotone additive map `
- `theorem Interactive.Verifier.srKnowledgeSoundnessWithResources.mapCost` [ArkLib/Interactive/Security/StateRestoration/Measured.lean:232](../../../ArkLib/Interactive/Security/StateRestoration/Measured.lean#L232) — **Change of cost model.** Map every price of the program and the budget by a monotone additive map `

### `map_affineMultiplier` (2 declarations, 2 files)

- `theorem ReedMuller.map_affineMultiplier` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:155](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L155) — A ring homomorphism `φ` maps the multiplier of `α` to the multiplier of `φ ∘ α`.
- `theorem ReedSolomon.map_affineMultiplier` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:114](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L114) — A ring map sends the multiplier `α + β X` to `φ α + φ β X`.

### `map_inverseAnswer_uniformExtensions` (2 declarations, 2 files)

- `theorem OracleComp.RandomPermutation.map_inverseAnswer_uniformExtensions` [ArkLib/Security/PermutationProgramming/Conditioning.lean:154](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L154) — A uniform compatible permutation answers a fresh inverse query with a uniform unused input.
- `theorem OracleComp.PermutationTrace.map_inverseAnswer_uniformExtensions` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:76](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L76) — A uniform compatible permutation answers a fresh inverse query with a uniform unused input.

### `map_step` (2 declarations, 2 files)

- `theorem Interactive.Legacy.map_step` [ArkLib/Interactive/Legacy/OracleExecution.lean:104](../../../ArkLib/Interactive/Legacy/OracleExecution.lean#L104) — Mapping the result of a local exchange moves inside the exchange.
- `theorem Interactive.MoveInstrumentation.map_step` [ArkLib/Interactive/Oracle/QueriesByMove.lean:115](../../../ArkLib/Interactive/Oracle/QueriesByMove.lean#L115) — A monad morphism applied to PolyFun's exchange `step` equals `step` of the morphism applied to each

### `materializeOutput` (2 declarations, 2 files)

- `def OracleVerifier.materializeOutput` [ArkLib/OracleReduction/Basic.lean:418](../../../ArkLib/OracleReduction/Basic.lean#L418) — Materialize the semantic output family, using a virtual simulation when present and the legacy embed
- `def OracleReduction.LogicStep.materializeOutput` [ArkLib/OracleReduction/LogicStep.lean:79](../../../ArkLib/OracleReduction/LogicStep.lean#L79) — Materialize the output oracles from their embedded or simulated representation.

### `mem_affinePersistenceSet` (2 declarations, 2 files)

- `theorem ReedMuller.mem_affinePersistenceSet` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean:71](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean#L71) — A persistence point is a candidate agreement where `L_σ` is nonzero and `H = L_σ g`.
- `theorem ReedSolomon.mem_affinePersistenceSet` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean:77](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean#L77) — A persistence point is a candidate agreement where `L` is nonzero and `H = L g`.

### `mem_gammaAgreementSet` (2 declarations, 2 files)

- `theorem ToyProblem.Impl.IRS.mem_gammaAgreementSet` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:217](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L217) — (no docstring)
- `theorem ToyProblem.Spec.mem_gammaAgreementSet` [ArkLib/ProofSystem/ToyProblem/Spec/ErasureDecoder.lean:271](../../../ArkLib/ProofSystem/ToyProblem/Spec/ErasureDecoder.lean#L271) — (no docstring)

### `mem_points` (2 declarations, 2 files)

- `theorem EvaluationDomain.mem_points` [ArkLib/Data/Polynomial/EvaluationDomain.lean:183](../../../ArkLib/Data/Polynomial/EvaluationDomain.lean#L183) — A point lies in `D.points` exactly when some row sits at it.
- `lemma SumcheckDomain.mem_points` [ArkLib/ProofSystem/Sumcheck/Domain.lean:137](../../../ArkLib/ProofSystem/Sumcheck/Domain.lean#L137) — A point lies in coordinate `i`'s domain iff it is the image of some index under `embed i`.

### `mem_relIn_iff` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.Conformance.mem_relIn_iff` [ArkLib/ProofSystem/Binius/FRIBinius/Conformance.lean:34](../../../ArkLib/ProofSystem/Binius/FRIBinius/Conformance.lean#L34) — The scalar source claim and the packed first oracle are the shared input relation.
- `theorem RandomEvaluation.mem_relIn_iff` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:77](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L77) — (no docstring)

### `memoWordCache` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.TraceTransform.memoWordCache` [ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/SimulatorReplay.lean:445](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/SimulatorReplay.lean#L445) — The decoded word cache represented by the trace translator's memo. This is a proof view of the memo;
- `def Interactive.DuplexSponge.memoWordCache` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/DecoderBiasHop.lean:328](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/DecoderBiasHop.lean#L328) — The encoded-word cache determined by the bridge memo.

### `memoWordCache_append` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.TraceTransform.memoWordCache_append` [ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/SimulatorReplay.lean:455](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/SimulatorReplay.lean#L455) — Appending the first word at a key has precisely the effect of caching that decoded word.
- `theorem Interactive.DuplexSponge.memoWordCache_append` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/DecoderBiasHop.lean:335](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/DecoderBiasHop.lean#L335) — Appending a new word records its encoded answer without changing any other key.

### `messageKeep` (2 declarations, 2 files)

- `abbrev Interactive.RBRKnowledgeTree.messageKeep` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:227](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L227) — Public prover message node for an oracle protocol that keeps the witness type, the predicate and the
- `abbrev Interactive.RBRSoundnessTree.messageKeep` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:226](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L226) — Public prover message node for an oracle protocol that preserves `curState`.

### `messages` (2 declarations, 2 files)

- `def Interactive.NARG.messages` [ArkLib/Interactive/NonInteractive/Composition.lean:66](../../../ArkLib/Interactive/NonInteractive/Composition.lean#L66) — (no docstring)
- `def ProtocolSpec.FullTranscript.messages` [ArkLib/OracleReduction/ProtocolSpec/Basic.lean:679](../../../ArkLib/OracleReduction/ProtocolSpec/Basic.lean#L679) — (no docstring)

### `mk'` (2 declarations, 2 files)

- `abbrev ProximityGap.FoldingContext.mk'` [ArkLib/Data/CodingTheory/ProximityGap/Folding/FoldingContext.lean:98](../../../ArkLib/Data/CodingTheory/ProximityGap/Folding/FoldingContext.lean#L98) — Build a `FoldingContext` from the three inequalities `1 ≤ k`, `k ≤ d` and `d ≤ n`.
- `def ProtocolSpec.Codec.mk'` [ArkLib/OracleReduction/NARG/FiatShamir/Codec.lean:81](../../../ArkLib/OracleReduction/NARG/FiatShamir/Codec.lean#L81) — Assemble the codec in **[CO25, Definition 4.1]** from `Serialize` and `Deserialize` instances and th

### `natDegree_degreeLT_le` (2 declarations, 2 files)

- `theorem CyclicAccumulator.natDegree_degreeLT_le` [ArkLib/Data/Polynomial/CyclicAccumulator.lean:235](../../../ArkLib/Data/Polynomial/CyclicAccumulator.lean#L235) — (no docstring)
- `theorem Plonk.natDegree_degreeLT_le` [ArkLib/ProofSystem/Plonk/Accumulator/Residual.lean:29](../../../ArkLib/ProofSystem/Plonk/Accumulator/Residual.lean#L29) — (no docstring)

### `natDegree_det_le_sum_of_natDegree_le` (2 declarations, 2 files)

- `theorem ProximityGap.natDegree_det_le_sum_of_natDegree_le` [ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineLines/BWMatrix.lean:121](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineLines/BWMatrix.lean#L121) — The determinant of a square polynomial matrix has natural degree at most the sum of column-wise boun
- `theorem ProximityGap.CurveBW.natDegree_det_le_sum_of_natDegree_le` [ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/CurveBWMatrix.lean:46](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/CurveBWMatrix.lean#L46) — (no docstring)

### `ne_zero` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomainClass.ne_zero` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:82](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L82) — Every point of a coset FFT domain is nonzero.
- `theorem PolynomialDifferential.SeparantChain.ne_zero` [ArkLib/Data/Polynomial/Differential/SeparantChain.lean:115](../../../ArkLib/Data/Polynomial/Differential/SeparantChain.lean#L115) — The starting equation of a separant chain is nonzero.

### `nextValue` (2 declarations, 2 files)

- `def Fri.nextValue` [ArkLib/ProofSystem/Fri/Rounds.lean:308](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L308) — **The value after level `i` on the path of the query `z`**: one query to word `i + 1` at `foldPoint
- `def Fri.Spec.Extractor.nextValue` [ArkLib/ProofSystem/Fri/Spec/Extraction/NextValue.lean:29](../../../ArkLib/ProofSystem/Fri/Spec/Extraction/NextValue.lean#L29) — Read the next word value, or evaluate the cached final coefficients after the last fold.

### `nodeOk` (2 declarations, 2 files)

- `def BlockCWSSStructure.nodeOk` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean:87](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean#L87) — The node predicate at a challenge round: the children form a tree of the round's layout.
- `def CWSSStructure.nodeOk` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean:87](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean#L87) — The coordinate-wise node predicate at a challenge round.

### `nonAdaptiveKnowledgeSoundnessWith_iff` (2 declarations, 2 files)

- `theorem Interactive.Legacy.nonAdaptiveKnowledgeSoundnessWith_iff` [ArkLib/Interactive/Legacy/Security.lean:560](../../../ArkLib/Interactive/Legacy/Security.lean#L560) — Equivalence between the coin-enabled legacy knowledge-soundness predicate for a named extractor and
- `theorem Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_iff` [ArkLib/Interactive/Security/KnowledgeSoundness.lean:286](../../../ArkLib/Interactive/Security/KnowledgeSoundness.lean#L286) — Non-adaptive knowledge soundness of an oracle verifier for a given extractor is `AdversaryModel.know

### `nonAdaptiveKnowledgeSoundness_iff` (2 declarations, 2 files)

- `theorem Interactive.Legacy.nonAdaptiveKnowledgeSoundness_iff` [ArkLib/Interactive/Legacy/Security.lean:601](../../../ArkLib/Interactive/Legacy/Security.lean#L601) — Equivalence between the coin-enabled legacy knowledge-soundness predicate and the non-adaptive strai
- `theorem Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundness_iff` [ArkLib/Interactive/Security/KnowledgeSoundness.lean:318](../../../ArkLib/Interactive/Security/KnowledgeSoundness.lean#L318) — Non-adaptive knowledge soundness of an oracle verifier is `AdversaryModel.knowledgeSoundness` for th

### `nonAdaptiveSoundness` (2 declarations, 2 files)

- `theorem Interactive.StageChain.RbrSoundnessStages.nonAdaptiveSoundness` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1165](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1165) — **Soundness of a chain from round-by-round soundness of its stages.** If every stage's error is at m
- `abbrev Interactive.OracleVerifier.nonAdaptiveSoundness` [ArkLib/Interactive/Security/Soundness.lean:363](../../../ArkLib/Interactive/Security/Soundness.lean#L363) — Non-adaptive soundness of an oracle verifier against every prover: `Verifier.nonAdaptiveSoundness` f

### `nonAdaptiveSoundness_iff` (2 declarations, 2 files)

- `theorem Interactive.Legacy.nonAdaptiveSoundness_iff` [ArkLib/Interactive/Legacy/Security.lean:323](../../../ArkLib/Interactive/Legacy/Security.lean#L323) — Under the reindexed legacy challenge implementation, soundness of the embedded verifier is equivalen
- `theorem Interactive.OracleVerifier.nonAdaptiveSoundness_iff` [ArkLib/Interactive/Security/Soundness.lean:375](../../../ArkLib/Interactive/Security/Soundness.lean#L375) — Non-adaptive soundness bounds the outcome distribution separately for every statement outside the in

### `normalizePrivateCoins` (2 declarations, 2 files)

- `def AdaptiveProver.normalizePrivateCoins` [ArkLib/OracleReduction/InteractiveProof/Soundness.lean:354](../../../ArkLib/OracleReduction/InteractiveProof/Soundness.lean#L354) — Compile an adversary's custom private sampler to uniform private coins. Each private request runs `s
- `def OracleComp.normalizePrivateCoins` [ArkLib/Security/PrivateCoins.lean:166](../../../ArkLib/Security/PrivateCoins.lean#L166) — Express a computation using standard private coins instead of a custom sampling interface.

### `not_isAffineExceptional_of_eval` (2 declarations, 2 files)

- `theorem ReedMuller.not_isAffineExceptional_of_eval` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:347](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L347) — Let `g` evaluate a polynomial `G₀` on the grid, with `G₀ = 0` or `deg G₀ < d`. Then no candidate is
- `theorem ReedSolomon.not_isAffineExceptional_of_eval` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:311](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L311) — If `g` evaluates a polynomial `G₀` of degree below `d`, no candidate is exceptional for any first re

### `observation` (2 declarations, 2 files)

- `def ArkLib.Lattices.Hachi.TraceHead.observation` [ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean:145](../../../ArkLib/Commitments/Functional/Hachi/TraceHead/Protocol.lean#L145) — Checked observation of the ring evaluation, using the coefficient packing equivalence and preserving
- `def Interactive.ExtractionInterface.observation` [ArkLib/Interactive/Security/Extractor.lean:83](../../../ArkLib/Interactive/Security/Extractor.lean#L83) — Project the chosen statement and the run's outcome from an extraction result.

### `occurrences` (2 declarations, 2 files)

- `def Plonk.Assembly.occurrences` [ArkLib/ProofSystem/Plonk/Assembly/Data.lean:49](../../../ArkLib/ProofSystem/Plonk/Assembly/Data.lean#L49) — Evaluate an executable table at each wire position.
- `def Plonk.ConstraintSystem.occurrences` [ArkLib/ProofSystem/Plonk/Relation/Basic.lean:26](../../../ArkLib/ProofSystem/Plonk/Relation/Basic.lean#L26) — The occurrence values induced by a full variable assignment.

### `ofIsEmpty` (2 declarations, 2 files)

- `def BlockCWSSStructure.ofIsEmpty` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean:147](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean#L147) — The structure of a protocol without challenge rounds.
- `def Extractor.RoundByRound.ofIsEmpty` [ArkLib/OracleReduction/Security/RoundByRound.lean:129](../../../ArkLib/OracleReduction/Security/RoundByRound.lean#L129) — The extractor with empty intermediate witnesses, available when no input statement, full transcript

### `ofQuery` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.SpongeTableEntry.ofQuery` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/SpongeTable.lean:53](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/SpongeTable.lean#L53) — The table entry of one public sponge query and its answer.
- `def Interactive.PartialTranscript.SentOracleMessageIndex.ofQuery` [ArkLib/Interactive/Oracle/SentOracles.lean:141](../../../ArkLib/Interactive/Oracle/SentOracles.lean#L141) — The sent oracle message that a query to the sent oracle message bundle asks.

### `ofSpecialSound` (2 declarations, 2 files)

- `def BlockCWSSStructure.ofSpecialSound` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean:142](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean#L142) — Plain `k`-special soundness: one coordinate per round, over the challenge itself. Marked `@[reducibl
- `def CWSSStructure.ofSpecialSound` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean:114](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean#L114) — The canonical coordinate-wise structure underlying plain `k`-special soundness: every challenge has

### `ofVerify` (2 declarations, 2 files)

- `def Interactive.OracleVerifier.Accepts.ofVerify` [ArkLib/Interactive/Oracle/Accepts.lean:156](../../../ArkLib/Interactive/Oracle/Accepts.lean#L156) — Transfer `Accepts` to a verifier `V'` with the same decision as `V` (`verifyWith`). What a verifier
- `def OracleProofVerifier.ofVerify` [ArkLib/OracleReduction/Basic.lean:751](../../../ArkLib/OracleReduction/Basic.lean#L751) — Construct the verifier of an interactive oracle proof. The empty output family is discharged locally

### `oneMessage` (2 declarations, 2 files)

- `abbrev FunctionalCommitment.oneMessage` [ArkLib/Commitments/FunctionalCommitment/OneMessage.lean:180](../../../ArkLib/Commitments/FunctionalCommitment/OneMessage.lean#L180) — The functional commitment whose opening for `q` is one proof of type `Proof q`, computed by `prove`
- `abbrev ProtocolSpec.oneMessage` [ArkLib/OracleReduction/Composition/Sequential/Append/OneMessage.lean:29](../../../ArkLib/OracleReduction/Composition/Sequential/Append/OneMessage.lean#L29) — A protocol consisting of one message from the prover.

### `openingReduction` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.Opening.openingReduction` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:137](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L137) — The honest evaluation-claim opening.
- `def Binius.BinaryBasefold.ProductClaim.openingReduction` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:235](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L235) — The honest front end followed by the full Binary Basefold reduction at `multiplier`.

### `openingReduction_perfectCompleteness` (2 declarations, 2 files)

- `theorem Binius.BinaryBasefold.Opening.openingReduction_perfectCompleteness` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:154](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L154) — Perfect completeness of the evaluation-claim opening on exact first encodings.
- `theorem Binius.BinaryBasefold.ProductClaim.openingReduction_perfectCompleteness` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:379](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L379) — The opening is perfectly complete for any input relation contained in `strictInputRelation`.

### `openingVerifier` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.Opening.openingVerifier` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:132](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L132) — The evaluation-claim opening: Binary Basefold at `evalMultiplier`.
- `def Binius.BinaryBasefold.ProductClaim.openingVerifier` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:227](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L227) — The front end followed by the full Binary Basefold verifier at `multiplier`.

### `openingVerifier_knowledgeSoundness` (2 declarations, 2 files)

- `theorem Binius.BinaryBasefold.Opening.openingVerifier_knowledgeSoundness` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:253](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L253) — Knowledge soundness of evaluation opening at the sum of its challenge errors. The theorem gives no r
- `theorem Binius.BinaryBasefold.ProductClaim.openingVerifier_knowledgeSoundness` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:335](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L335) — Ordinary knowledge soundness at the sum of the challenge errors, for any relation containing `inputR

### `openingVerifier_rbrKnowledgeSoundness` (2 declarations, 2 files)

- `theorem Binius.BinaryBasefold.Opening.openingVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:142](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L142) — Round-by-round knowledge soundness of the evaluation-claim opening.
- `theorem Binius.BinaryBasefold.ProductClaim.openingVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:316](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L316) — The opening is round-by-round knowledge sound, with the errors `openingError`, for any input relatio

### `openings` (2 declarations, 2 files)

- `def KZG.AGM.openings` [ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean:144](../../../ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean#L144) — Pair ordinary claims with the corresponding explained proof points.
- `def FunctionalCommitment.JointBinding.openings` [ArkLib/Commitments/FunctionalCommitment/JointBinding.lean:84](../../../ArkLib/Commitments/FunctionalCommitment/JointBinding.lean#L84) — The claim messages and opening transcripts partition the chain transcript in index order.

### `oracleAccepts` (2 declarations, 2 files)

- `abbrev Interactive.Choreo.oracleAccepts` [ArkLib/Interactive/Choreo/Basic.lean:466](../../../ArkLib/Interactive/Choreo/Basic.lean#L466) — **The acceptance certificate of `oracleVerifier s`** (`Choreo.Public.oracleAccepts` of the public pa
- `def Interactive.Choreo.Public.oracleAccepts` [ArkLib/Interactive/Choreo/Public.lean:458](../../../ArkLib/Interactive/Choreo/Public.lean#L458) — **The acceptance certificate of `oracleVerifier s`.** The accepted statement is the value of the com

### `oracleAccepts_claim` (2 declarations, 2 files)

- `theorem Interactive.Choreo.oracleAccepts_claim` [ArkLib/Interactive/Choreo/Basic.lean:531](../../../ArkLib/Interactive/Choreo/Basic.lean#L531) — **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript `tr`,
- `theorem Interactive.Choreo.Public.oracleAccepts_claim` [ArkLib/Interactive/Choreo/Public.lean:476](../../../ArkLib/Interactive/Choreo/Public.lean#L476) — **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript `tr`,

### `oracleKeep` (2 declarations, 2 files)

- `abbrev Interactive.RBRKnowledgeTree.oracleKeep` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:256](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L256) — Oracle message node for an oracle protocol that keeps the witness type, the predicate and the witnes
- `abbrev Interactive.RBRSoundnessTree.oracleKeep` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:250](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L250) — Oracle message node for an oracle protocol that preserves `curState`.

### `oracleReduction_toReduction` (2 declarations, 2 files)

- `theorem Sumcheck.Spec.oracleReduction_toReduction` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:479](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L479) — Materializing the oracle protocol gives the ordinary sum-check reduction.
- `theorem Sumcheck.Spec.SingleRound.oracleReduction_toReduction` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1009](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1009) — Materializing the oracle round gives its ordinary context-lifted reduction.

### `oracleSummand` (2 declarations, 2 files)

- `def Sumcheck.Summand.FinalEval.oracleSummand` [ArkLib/ProofSystem/Sumcheck/FinalEval.lean:132](../../../ArkLib/ProofSystem/Sumcheck/FinalEval.lean#L132) — **The final check of plain Sum-check.** The oracle of a final claim holds the constant summand, a po
- `def Sumcheck.oracleSummand` [ArkLib/ProofSystem/Sumcheck/Summand.lean:280](../../../ArkLib/ProofSystem/Sumcheck/Summand.lean#L280) — **Plain Sum-check as a summand: the oracle holds the summand itself.** The oracle with `k` variables

### `oracleVerifierGuardedForm` (2 declarations, 2 files)

- `def ReduceClaim.oracleVerifierGuardedForm` [ArkLib/ProofSystem/Component/ReduceClaim.lean:393](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L393) — The `ReduceClaim` oracle verifier is guarded by the trivially-true check.
- `def Sumcheck.Spec.oracleVerifierGuardedForm` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:514](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L514) — The full oracle verifier retains the checks of every sum-check round. This semantic guarded form use

### `oracleVerifier_decisionOn_eq` (2 declarations, 2 files)

- `theorem Interactive.Choreo.oracleVerifier_decisionOn_eq` [ArkLib/Interactive/Choreo/Basic.lean:489](../../../ArkLib/Interactive/Choreo/Basic.lean#L489) — The decision of `oracleVerifier s` on a full transcript (`OracleVerifier.decisionOn`) is the output
- `theorem Interactive.Choreo.Public.oracleVerifier_decisionOn_eq` [ArkLib/Interactive/Choreo/Public.lean:507](../../../ArkLib/Interactive/Choreo/Public.lean#L507) — The decision of `oracleVerifier s` on a full transcript (`OracleVerifier.decisionOn`) is the output

### `oracleVerifier_knowledgeSoundness` (2 declarations, 2 files)

- `theorem Sumcheck.Spec.oracleVerifier_knowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:538](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L538) — Ordinary knowledge soundness with the sum of the per-challenge errors.
- `theorem ToyProblem.Impl.IRS.oracleVerifier_knowledgeSoundness` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:999](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L999) — Existential knowledge soundness is retained as a corollary of the public exact-extractor theorem. Th

### `oracleVerifier_roundWith` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.oracleVerifier_roundWith` [ArkLib/ProofSystem/Sumcheck/CodecRound.lean:141](../../../ArkLib/ProofSystem/Sumcheck/CodecRound.lean#L141) — **The verifier of a round with a codec does not depend on the prover state.** The script of `S.round
- `theorem Sumcheck.WeightedSummand.oracleVerifier_roundWith` [ArkLib/ProofSystem/Sumcheck/WeightedRound.lean:141](../../../ArkLib/ProofSystem/Sumcheck/WeightedRound.lean#L141) — **The verifier of a weighted round does not depend on the prover state.** The script of `S.roundWith

### `oracleVerifier_sumcheckWith` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.oracleVerifier_sumcheckWith` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:204](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L204) — **The verifier of the loop with a codec does not depend on the prover state.** The security theorems
- `theorem Sumcheck.WeightedSummand.oracleVerifier_sumcheckWith` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:156](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L156) — **The verifier of the weighted loop does not depend on the prover state.** The security theorems abo

### `oracleVerifier_toVerifier` (2 declarations, 2 files)

- `theorem GeneratorBatch.oracleVerifier_toVerifier` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:121](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L121) — Materialization returns exactly the computable batch at the transcript challenge.
- `theorem QuotientZeroTest.oracleVerifier_toVerifier` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:90](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L90) — Materialization performs exactly the pure check, with failure when the equation is false.

### `oracleVerifier_validAcceptance_iff` (2 declarations, 2 files)

- `theorem Interactive.Choreo.oracleVerifier_validAcceptance_iff` [ArkLib/Interactive/Choreo/Basic.lean:516](../../../ArkLib/Interactive/Choreo/Basic.lean#L516) — `oracleVerifier s` accepts a full transcript validly into `outputLanguage` exactly when every check
- `theorem Interactive.Choreo.Public.oracleVerifier_validAcceptance_iff` [ArkLib/Interactive/Choreo/Public.lean:533](../../../ArkLib/Interactive/Choreo/Public.lean#L533) — `oracleVerifier s` accepts a full transcript validly into `outputLanguage` exactly when every check

### `oracleVerifier_verifyWith_eq` (2 declarations, 2 files)

- `theorem Interactive.Choreo.oracleVerifier_verifyWith_eq` [ArkLib/Interactive/Choreo/Basic.lean:474](../../../ArkLib/Interactive/Choreo/Basic.lean#L474) — **The oracle verifier on a full transcript.** On input oracle data `inData` and full transcript `tr`
- `theorem Interactive.Choreo.Public.oracleVerifier_verifyWith_eq` [ArkLib/Interactive/Choreo/Public.lean:488](../../../ArkLib/Interactive/Choreo/Public.lean#L488) — **The oracle verifier on a full transcript.** On input oracle data `inData` and full transcript `tr`

### `oracleVerifier_verifyWith_eq_some_iff` (2 declarations, 2 files)

- `theorem Interactive.Choreo.oracleVerifier_verifyWith_eq_some_iff` [ArkLib/Interactive/Choreo/Basic.lean:502](../../../ArkLib/Interactive/Choreo/Basic.lean#L502) — `oracleVerifier s` outputs `out` on a full transcript exactly when every check of `eval` holds and t
- `theorem Interactive.Choreo.Public.oracleVerifier_verifyWith_eq_some_iff` [ArkLib/Interactive/Choreo/Public.lean:521](../../../ArkLib/Interactive/Choreo/Public.lean#L521) — `oracleVerifier s` outputs `out` on a full transcript exactly when every check of `eval` holds and t

### `outputIndexEmbedding` (2 declarations, 2 files)

- `def SendClaim.outputIndexEmbedding` [ArkLib/ProofSystem/Component/SendClaim.lean:96](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L96) — The oracle verifier for `SendClaim` is a **pure pass-through**: it returns the statement and exposes
- `def SendSingleWitness.outputIndexEmbedding` [ArkLib/ProofSystem/Component/SendWitness.lean:367](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L367) — The index embedding that exposes every input oracle and the single witness message as output oracles

### `outputRelationFor` (2 declarations, 2 files)

- `def ToyProblem.Spec.outputRelationFor` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:286](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L286) — The IOR-shaped **fixed-encoding** *relaxed* output relation. The soundness statement of L6.6/6.8 is
- `def ToyProblem.SimplifiedIOR.outputRelationFor` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:122](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L122) — The 1-arity relaxed relation `R̃¹_{C,δ}` — the output relation of the simplified IOR. Bundles the po

### `pSpecFold` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.pSpecFold` [ArkLib/ProofSystem/Binius/BinaryBasefold/Spec.lean:217](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Spec.lean#L217) — One round polynomial message followed by one scalar challenge.
- `def Fri.Spec.pSpecFold` [ArkLib/ProofSystem/Fri/Spec/General.lean:56](../../../ArkLib/ProofSystem/Fri/Spec/General.lean#L56) — The sequence of non-final folding rounds.

### `package` (2 declarations, 2 files)

- `def CoordinateWise.CommittedScalar.package` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:278](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L278) — Bundled committed scalar phase, ready for CWSS composition. This lands in the **pure, escape-aware**
- `def RingSwitching.Lift.package` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:327](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L327) — `Lift` as a composable escape-aware CWSS package. Computable: the purity field carries the verdict f

### `path_ofTranscript` (2 declarations, 2 files)

- `theorem Interactive.Readable.ViewTranscript.path_ofTranscript` [ArkLib/Interactive/Oracle/ProtocolSpec.lean:298](../../../ArkLib/Interactive/Oracle/ProtocolSpec.lean#L298) — Converting a library view to the readable form keeps its path of the protocol spec.
- `theorem Interactive.Readable.Transcript.path_ofTranscript` [ArkLib/Interactive/ProtocolSpec.lean:205](../../../ArkLib/Interactive/ProtocolSpec.lean#L205) — Converting a library transcript to the readable form keeps its path of the protocol spec.

### `payload_perfectCompleteness_fixed` (2 declarations, 2 files)

- `theorem DuplexSpongeFS.payload_perfectCompleteness_fixed` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean:58](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean#L58) — At a fixed salt and fixed sponge answers, full-walk DSFS preserves perfect completeness with any sta
- `theorem DuplexSpongeFS.Optimized.Completeness.payload_perfectCompleteness_fixed` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Completeness.lean:393](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Completeness.lean#L393) — The fixed-salt optimized argument is perfectly complete for any sponge answers whenever the interact

### `perfectCompleteness_and_knowledgeSoundness` (2 declarations, 2 files)

- `theorem RingSwitching.Packing.RingSwitch.perfectCompleteness_and_knowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:249](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L249) — The whole reduction is perfectly complete and knowledge sound with error `bat.error + 2m/\|C\|`.
- `theorem RingSwitching.Packing.TensorPrefix.perfectCompleteness_and_knowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:353](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L353) — Prefix packing is perfectly complete and knowledge sound with error `κ/\|L\| + 2ℓ'/\|L\|`.

### `perfectCompleteness_and_rbrKnowledgeSoundness` (2 declarations, 2 files)

- `theorem RingSwitching.Packing.RingSwitch.perfectCompleteness_and_rbrKnowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:220](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L220) — Completeness and round-by-round knowledge soundness with total challenge error `ε + 2m/\|C\|`.
- `theorem RingSwitching.Packing.TensorPrefix.perfectCompleteness_and_rbrKnowledgeSoundness` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:327](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L327) — Prefix packing is complete and round-by-round knowledge sound, with total challenge error `κ / card

### `perfect_completeness` (2 declarations, 2 files)

- `theorem BatchedFri.Spec.BatchingRound.perfect_completeness` [ArkLib/ProofSystem/BatchedFri/Security.lean:190](../../../ArkLib/ProofSystem/BatchedFri/Security.lean#L190) — The honest execution preserves the relation with probability one for every radius.
- `theorem Fri.Spec.perfect_completeness` [ArkLib/ProofSystem/Fri/Spec/Completeness.lean:189](../../../ArkLib/ProofSystem/Fri/Spec/Completeness.lean#L189) — Exact input evaluations give perfect completeness for every query count.

### `perfectlyCorrect` (2 declarations, 2 files)

- `theorem ArkLib.Lattices.Ajtai.InnerOuter.perfectlyCorrect` [ArkLib/Commitments/Functional/Hachi/InnerOuter/Correctness.lean:191](../../../ArkLib/Commitments/Functional/Hachi/InnerOuter/Correctness.lean#L191) — **Unconditional perfect correctness with Hachi's balanced decomposition.** Both message and inner de
- `theorem ArkLib.Lattices.Ajtai.Simple.perfectlyCorrect` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Correctness.lean:37](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Correctness.lean#L37) — Simple Ajtai commitments are correct on short messages: an honest commitment to a message accepted b

### `permutationPolynomials` (2 declarations, 2 files)

- `def Plonk.permutationPolynomials` [ArkLib/ProofSystem/Plonk/Encoding/Basic.lean:85](../../../ArkLib/ProofSystem/Plonk/Encoding/Basic.lean#L85) — The three columns of successor labels, using noncomputable interpolation.
- `def Plonk.Computable.permutationPolynomials` [ArkLib/ProofSystem/Plonk/Encoding/Computable.lean:41](../../../ArkLib/ProofSystem/Plonk/Encoding/Computable.lean#L41) — Encode the position labels reached by the wiring permutation.

### `permute` (2 declarations, 2 files)

- `def Poseidon2.permute` [ArkLib/Data/Hash/Poseidon2.lean:664](../../../ArkLib/Data/Hash/Poseidon2.lean#L664) — Full Poseidon2 round function on a state vector. This is a permutation when its linear layers are in
- `def Interactive.DuplexSponge.BacktrackReplay.permute` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/Backtrack.lean:63](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/Backtrack.lean#L63) — Consume one recorded permutation edge, checking its entire input state.

### `persistentPair` (2 declarations, 2 files)

- `def ReedMuller.persistentPair` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean:96](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean#L96) — The rational pair `(P - L_α H / L_σ, H / L_σ)`.
- `def ReedSolomon.persistentPair` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean:94](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean#L94) — The rational pair `(P - (α + β X) H / L, H / L)`.

### `plainMessageKeep` (2 declarations, 2 files)

- `abbrev Interactive.RBRKnowledgeTree.plainMessageKeep` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:183](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L183) — Prover message node for a plain protocol that keeps the witness type, the predicate and the witness.
- `abbrev Interactive.RBRSoundnessTree.plainMessageKeep` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:187](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L187) — Prover message node for a plain protocol that preserves `curState`.

### `plainSRExtractor` (2 declarations, 2 files)

- `def Interactive.KnowledgeStateFunction.plainSRExtractor` [ArkLib/Interactive/Choreo/MeasuredFiatShamir.lean:147](../../../ArkLib/Interactive/Choreo/MeasuredFiatShamir.lean#L147) — **The completed-view extractor of `K` on the plain protocol.** It converts the output witness along
- `def Interactive.Legacy.plainSRExtractor` [ArkLib/Interactive/Legacy/SRPlainExtractor.lean:55](../../../ArkLib/Interactive/Legacy/SRPlainExtractor.lean#L55) — Run an empty-world reduction extractor as an IP extractor, using the unit output witness, the challe

### `polynomial` (2 declarations, 2 files)

- `def ReedSolomon.HiddenDerivative.SourceColumn.polynomial` [ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/SourceColumn.lean:181](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Symbolic/SourceColumn.lean#L181) — The source monomial of a column, with coefficient `1`.
- `def PermutationFingerprint.polynomial` [ArkLib/Data/Polynomial/PermutationFingerprint.lean:37](../../../ArkLib/Data/Polynomial/PermutationFingerprint.lean#L37) — The formal fingerprint in the two challenge variables. Mathlib's finitely supported polynomial arith

### `pow` (2 declarations, 2 files)

- `theorem MvPolynomial.CoeffNatDegreeLE.pow` [ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean:318](../../../ArkLib/ToMathlib/MvPolynomial/PolynomialCoefficients.lean#L318) — The `n`-th power multiplies the coefficient degree bound by `n`.
- `theorem MvPolynomial.SupportWeightOffset.pow` [ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean:90](../../../ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean#L90) — The `n`-th power multiplies the allowance by `n`.

### `powMultilinear` (2 declarations, 2 files)

- `def Whir.OutOfDomainSample.powMultilinear` [ArkLib/ProofSystem/Whir/OutOfDomainSample.lean:255](../../../ArkLib/ProofSystem/Whir/OutOfDomainSample.lean#L255) — The univariate out-of-domain sample of the multilinear encoding over the power factors, where `evalA
- `def Whir.ProductEncoding.powMultilinear` [ArkLib/ProofSystem/Whir/ProductEncoding.lean:310](../../../ArkLib/ProofSystem/Whir/ProductEncoding.lean#L310) — The multilinear encoding over the power factors: `P_l = X ^ 2 ^ l`, `b 0 l = 1 - P_l` and `b 1 l = P

### `power` (2 declarations, 2 files)

- `def Whir.BatchSchedule.power` [ArkLib/ProofSystem/Whir/BatchSchedule.lean:144](../../../ArkLib/ProofSystem/Whir/BatchSchedule.lean#L144) — The powers of one challenge. The seed is `ρ : F`, claim `i` has the coefficient `ρ ^ i`, and every e
- `def CompPoly.Arithmetic.power` [ArkLib/ToCompPoly/Univariate/Arithmetic.lean:135](../../../ArkLib/ToCompPoly/Univariate/Arithmetic.lean#L135) — Linear repeated multiplication, with an exact count of one multiplication per step.

### `powerBatch` (2 declarations, 2 files)

- `def Polynomial.powerBatch` [ArkLib/Data/Polynomial/GeneratorBatch.lean:122](../../../ArkLib/Data/Polynomial/GeneratorBatch.lean#L122) — Combine a polynomial family using successive powers of a scalar challenge. Mathlib polynomial arithm
- `abbrev VanishingCheck.Univariate.powerBatch` [ArkLib/ProofSystem/VanishingCheck/Univariate/GeneratorBatch.lean:118](../../../ArkLib/ProofSystem/VanishingCheck/Univariate/GeneratorBatch.lean#L118) — **Batching with the powers** `1, α, …, α ^ (k - 1)` of one field element `α`, the seed.

### `prEvent_uniformSubtype_le_of_contains_complement` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.CapacityMonitor.prEvent_uniformSubtype_le_of_contains_complement` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:83](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L83) — Restricting a uniform sample cannot increase an event containing every rejected value. The repair co
- `theorem OracleComp.UniformRestriction.prEvent_uniformSubtype_le_of_contains_complement` [ArkLib/Security/PermutationProgramming/UniformRestriction.lean:77](../../../ArkLib/Security/PermutationProgramming/UniformRestriction.lean#L77) — Restricting a uniform sample cannot increase an event containing every rejected value. The repair co

### `preparedGatePolynomial` (2 declarations, 2 files)

- `def Plonk.preparedGatePolynomial` [ArkLib/ProofSystem/Plonk/Encoding/Basic.lean:187](../../../ArkLib/ProofSystem/Plonk/Encoding/Basic.lean#L187) — The prepared gate residual uses fixed selectors with cleared public constants. Its mathematical poly
- `def Plonk.Computable.preparedGatePolynomial` [ArkLib/ProofSystem/Plonk/Encoding/Computable.lean:100](../../../ArkLib/ProofSystem/Plonk/Encoding/Computable.lean#L100) — The executable prepared residual uses cleared fixed selectors and the public input once.

### `probEvent_uniform_capacity_eq` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.CapacityMonitor.probEvent_uniform_capacity_eq` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:106](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L106) — Every capacity has the same number of rate realizations under a uniform full-state draw.
- `theorem DuplexSpongeFS.CapacityBounds.probEvent_uniform_capacity_eq` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean:63](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean#L63) — Every capacity has the same number of rate realizations under a uniform full-state draw.

### `prob_badChallenge_le` (2 declarations, 2 files)

- `theorem AffineFactorBadChallenge.prob_badChallenge_le` [ArkLib/Data/Polynomial/AffineFactorBadChallenge.lean:65](../../../ArkLib/Data/Polynomial/AffineFactorBadChallenge.lean#L65) — The chance of a zero factor among `\|U\|` factors is at most `\|U\| / \|F\|`.
- `theorem Plonk.prob_badChallenge_le` [ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean:123](../../../ArkLib/ProofSystem/Plonk/Accumulator/Basic.lean#L123) — At most `3n / \|F\|` of joint uniform challenges have a zero denominator factor.

### `prob_fingerprint_eq_zero_le` (2 declarations, 2 files)

- `theorem PermutationFingerprint.prob_fingerprint_eq_zero_le` [ArkLib/Data/Polynomial/PermutationFingerprint.lean:146](../../../ArkLib/Data/Polynomial/PermutationFingerprint.lean#L146) — A false permutation claim passes a joint uniform challenge with probability at most `(\|U\| - 1) / \|F\|
- `theorem Plonk.ConstraintSystem.prob_fingerprint_eq_zero_le` [ArkLib/ProofSystem/Plonk/Relation/PermutationFingerprint.lean:55](../../../ArkLib/ProofSystem/Plonk/Relation/PermutationFingerprint.lean#L55) — A false copy claim passes a joint uniform challenge with probability at most `(3n - 1) / \|F\|`.

### `prob_isAffineExceptional_eq` (2 declarations, 2 files)

- `theorem ReedMuller.prob_isAffineExceptional_eq` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Probability.lean:50](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Probability.lean#L50) — A uniform Reed–Muller exceptional-event probability equals its counting fraction.
- `theorem ReedSolomon.prob_isAffineExceptional_eq` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean:144](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean#L144) — A uniform affine exceptional-event probability equals its counting fraction.

### `prob_isAffineExceptional_le` (2 declarations, 2 files)

- `theorem ReedMuller.prob_isAffineExceptional_le` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Probability.lean:67](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Probability.lean#L67) — The Reed–Muller error bounds the exceptional-event probability for each pair of words.
- `theorem ReedSolomon.prob_isAffineExceptional_le` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean:178](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean#L178) — The affine error bounds the exceptional-event probability for each pair of words.

### `prod` (2 declarations, 2 files)

- `def Interactive.ProgrammableOracle.prod` [ArkLib/Interactive/Security/ProgrammableOracle.lean:143](../../../ArkLib/Interactive/Security/ProgrammableOracle.lean#L143) — Run two oracles independently. Each optional program updates its own factor. If any requested update
- `theorem MvPolynomial.SupportWeightOffset.prod` [ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean:109](../../../ArkLib/ToMathlib/MvPolynomial/SupportWeightOffset.lean#L109) — A finite product has the sum of the allowances of its factors.

### `project` (2 declarations, 2 files)

- `def RingSwitching.Packing.OpeningAdapter.project` [ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean:33](../../../ArkLib/ProofSystem/RingSwitching/Packing/OpeningAdapter.lean#L33) — The contextual evaluation statement with its query context projected away.
- `def Whir.BatchSchedule.project` [ArkLib/ProofSystem/Whir/Protocol/Level.lean:551](../../../ArkLib/ProofSystem/Whir/Protocol/Level.lean#L551) — Project a common seed to the schedule's seed space. Each target seed has `d` preimages under a unifo

### `protocol` (2 declarations, 2 files)

- `abbrev Interactive.Legacy.protocol` [ArkLib/Interactive/Legacy/Protocol.lean:165](../../../ArkLib/Interactive/Legacy/Protocol.lean#L165) — The legacy protocol as a plain tree.
- `abbrev Interactive.Legacy.Layout.protocol` [ArkLib/Interactive/Legacy/Prover.lean:76](../../../ArkLib/Interactive/Legacy/Prover.lean#L76) — The tree of the whole protocol.

### `proverRound` (2 declarations, 2 files)

- `def DuplexSpongeFS.CompletenessError.proverRound` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:650](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L650) — (no docstring)
- `def Sumcheck.Spec.SingleRound.Unfolded.proverRound` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:1233](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L1233) — Prover interaction for the `i`-th round of the sum-check protocol, where `i < n`.

### `prover_runToRound_last` (2 declarations, 2 files)

- `lemma ArkLib.Lattices.Ajtai.InnerOuter.prover_runToRound_last` [ArkLib/Commitments/Functional/Hachi/QuadEval/Completeness.lean:341](../../../ArkLib/Commitments/Functional/Hachi/QuadEval/Completeness.lean#L341) — **Honest execution of both rounds.** Running the Figure-3 prover to the last round draws the challen
- `lemma CoordinateWise.CommittedScalar.prover_runToRound_last` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:337](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L337) — **Honest execution of both rounds.** Running the prover shell to the last round appends the commitme

### `prover_run_eq` (2 declarations, 2 files)

- `lemma ArkLib.Lattices.Ajtai.InnerOuter.prover_run_eq` [ArkLib/Commitments/Functional/Hachi/QuadEval/Completeness.lean:385](../../../ArkLib/Commitments/Functional/Hachi/QuadEval/Completeness.lean#L385) — **The honest prover's run in closed form.** `prover_runToRound_last` followed by `output`: the prove
- `lemma CoordinateWise.CommittedScalar.prover_run_eq` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:371](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L371) — **The honest prover's run in closed form**: draw `c`, then emit the transcript `⟨K.com w, c⟩`, the o

### `proximityLanguage` (2 declarations, 2 files)

- `def Fri.proximityLanguage` [ArkLib/ProofSystem/Fri/Soundness.lean:100](../../../ArkLib/ProofSystem/Fri/Soundness.lean#L100) — **The inputs close to the initial code.** The input word, read on the domain `ω`, has relative dista
- `def Fri.Spec.proximityLanguage` [ArkLib/ProofSystem/Fri/Spec/InputRelation.lean:40](../../../ArkLib/ProofSystem/Fri/Spec/InputRelation.lean#L40) — Words at relative distance strictly less than `δ` from the initial Reed–Solomon code.

### `publicInputPolynomial_toPoly` (2 declarations, 2 files)

- `theorem Plonk.Assembly.publicInputPolynomial_toPoly` [ArkLib/ProofSystem/Plonk/Assembly/Data.lean:43](../../../ArkLib/ProofSystem/Plonk/Assembly/Data.lean#L43) — Executable public-input coefficients represent the mathematical public polynomial.
- `theorem Plonk.Computable.publicInputPolynomial_toPoly` [ArkLib/ProofSystem/Plonk/Encoding/Computable.lean:82](../../../ArkLib/ProofSystem/Plonk/Encoding/Computable.lean#L82) — Executable public-input encoding agrees with the mathematical public-input encoding.

### `pullbackWitness` (2 declarations, 2 files)

- `def R1CS.pullbackWitness` [ArkLib/ProofSystem/ConstraintSystem/R1CS.lean:83](../../../ArkLib/ProofSystem/ConstraintSystem/R1CS.lean#L83) — Recover the original witness coordinates from a witness for the enlarged instance.
- `def Spartan.pullbackWitness` [ArkLib/ProofSystem/Spartan/Algebra/Layout.lean:124](../../../ArkLib/ProofSystem/Spartan/Algebra/Layout.lean#L124) — Restrict an enlarged Spartan witness to the original private coordinates.

### `queryCodeword` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.QueryPhase.queryCodeword` [ArkLib/ProofSystem/Binius/BinaryBasefold/QueryPhase/Protocol.lean:83](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/QueryPhase/Protocol.lean#L83) — The oracle computation that queries the committed oracle at position `j` at a point of its domain.
- `def Fri.Spec.QueryRound.queryCodeword` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:720](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L720) — Query committed word `i` at a point of its evaluation domain.

### `queryOracleReduction` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.QueryPhase.queryOracleReduction` [ArkLib/ProofSystem/Binius/BinaryBasefold/QueryPhase/Protocol.lean:299](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/QueryPhase/Protocol.lean#L299) — The oracle reduction for the final query phase.
- `def Fri.Spec.QueryRound.queryOracleReduction` [ArkLib/ProofSystem/Fri/Spec/SingleRound.lean:827](../../../ArkLib/ProofSystem/Fri/Spec/SingleRound.lean#L827) — The query reduction with its unchanged final polynomial witness.

### `queryProtocolSpec` (2 declarations, 2 files)

- `abbrev Binius.BinaryBasefold.queryProtocolSpec` [ArkLib/ProofSystem/Binius/BinaryBasefold/Protocol.lean:196](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Protocol.lean#L196) — The protocol spec of the query step: one challenge, `γ` points of `B_n`.
- `abbrev Fri.queryProtocolSpec` [ArkLib/ProofSystem/Fri/Rounds.lean:399](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L399) — The protocol spec of the query round: one challenge, `l` positions of the initial domain.

### `rateBlocks` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.D2SQuery.rateBlocks` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean:87](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/D2SQuery.lean#L87) — Split a verifier message into rate blocks, sampling only the missing final-block units.
- `def Interactive.DuplexSponge.rateBlocks` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestBudget.lean:32](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestBudget.lean#L32) — The number of rate blocks covering `n` units, `⌈n / R⌉`.

### `rbrError_sum` (2 declarations, 2 files)

- `theorem RingSwitching.Packing.RingSwitch.rbrError_sum` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:183](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L183) — The sum of the challenge errors is `ε + 2m/\|C\|`.
- `theorem RingSwitching.Packing.TensorPrefix.rbrError_sum` [ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean:320](../../../ArkLib/ProofSystem/RingSwitching/Packing/TensorPrefix.lean#L320) — The challenge-index sum is `κ/\|L\| + 2ℓ'/\|L\|`.

### `rbrKnowledgeSoundnessUsing_append` (2 declarations, 2 files)

- `theorem Interactive.rbrKnowledgeSoundnessUsing_append` [ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean:456](../../../ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean#L456) — `rbrKnowledgeSoundnessPrefixDraw_append_prefix` for draws and errors indexed by challenge node: the
- `theorem Interactive.StageChain.RbrKnowledgeStages.rbrKnowledgeSoundnessUsing_append` [ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean:1453](../../../ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean#L1453) — **Round-by-round knowledge soundness of an appended chain**, from the stages of its two parts, with

### `rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` (2 declarations, 2 files)

- `theorem Interactive.Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` [ArkLib/Interactive/Choreo/Knowledge.lean:966](../../../ArkLib/Interactive/Choreo/Knowledge.lean#L966) — **Round-by-round knowledge soundness of a script from its round-by-round soundness, for witness `Uni
- `theorem Interactive.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` [ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean:135](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean#L135) — **Round-by-round knowledge soundness from round-by-round soundness, for witness `Unit`.** If the pro

### `rbrKnowledgeStateFunction` (2 declarations, 2 files)

- `def ToyProblem.Impl.IRS.rbrKnowledgeStateFunction` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:853](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L853) — Knowledge-state function paired with the executable interleaved-RS round-by-round extractor.  This i
- `def ToyProblem.Spec.rbrKnowledgeStateFunction` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:1221](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L1221) — The round-by-round knowledge state function: relaxed-relation membership at round 0, `GammaState` af

### `rbrWitMid` (2 declarations, 2 files)

- `def ToyProblem.Impl.IRS.rbrWitMid` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:351](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L351) — Intermediate witness types for the executable round-by-round extractor.
- `def ToyProblem.Spec.rbrWitMid` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:1096](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L1096) — L6.8 intermediate witness types: input witness at round 0, the γ-round candidate message during roun

### `read` (2 declarations, 2 files)

- `def ProtocolSpec.Transcript.read` [ArkLib/OracleReduction/Security/BadEvents.lean:30](../../../ArkLib/OracleReduction/Security/BadEvents.lean#L30) — Read a round known to be present in a partial transcript.
- `structure read` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness.lean:36](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness.lean#L36) — (no docstring)

### `readBlock` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.readBlock` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/WordIntertwining.lean:48](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/WordIntertwining.lean#L48) — Block `block` of a word, completed by a pad past the end of the word, as `challengeWordBlock` reads
- `def CompPoly.GaussJordan.readBlock` [ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean:80](../../../ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean#L80) — Read a materialized block by column and row index.

### `readChallenges` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.readChallenges` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:137](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L137) — Read the round-1 sibling-challenge family off a full tree: a two-level peel — the round-0 helper str
- `def CoordinateWise.SingleRound.readChallenges` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:102](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L102) — Read the round-1 sibling-challenge family off a full tree: a two-level peel — the round-0 helper str

### `readChallenges_tree2` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.readChallenges_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:167](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L167) — The round-1 reader computes on the star tree.
- `theorem CoordinateWise.SingleRound.readChallenges_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:132](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L132) — The round-1 reader computes on the star tree.

### `readFinalPolynomial` (2 declarations, 2 files)

- `def Fri.Spec.Extractor.readFinalPolynomial` [ArkLib/ProofSystem/Fri/Spec/Extraction/Readers.lean:39](../../../ArkLib/ProofSystem/Fri/Spec/Extraction/Readers.lean#L39) — Read the final polynomial without traversing its coefficients.
- `def Fri.Spec.readFinalPolynomial` [ArkLib/ProofSystem/Fri/Spec/Transcript.lean:267](../../../ArkLib/ProofSystem/Fri/Spec/Transcript.lean#L267) — The final polynomial is a prover message fixed before the query vector.

### `readPre` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.readPre` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:119](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L119) — Read the round-0 message (the pre-challenge prover message) off a full tree.
- `def CoordinateWise.SingleRound.readPre` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:83](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L83) — Read the round-0 message (the pre-challenge carrier commitment) off a full tree.

### `readPre_tree2` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.readPre_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:162](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L162) — The round-0 reader computes on the star tree.
- `theorem CoordinateWise.SingleRound.readPre_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:127](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L127) — The round-0 reader computes on the star tree.

### `record` (2 declarations, 2 files)

- `def Whir.ACFY24.record` [ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean:444](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean#L444) — (no docstring)
- `def OracleComp.RandomPermutation.record` [ArkLib/Security/PermutationProgramming/Conditioning.lean:63](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L63) — Recording an answer from a compatible completion preserves compatibility.

### `recordChallenges` (2 declarations, 2 files)

- `def Sumcheck.Summand.FinalEval.recordChallenges` [ArkLib/ProofSystem/Sumcheck/FinalEval.lean:141](../../../ArkLib/ProofSystem/Sumcheck/FinalEval.lean#L141) — **The program of `S.recordChallenges`.** The summand and the oracles are those of `S`, and the progr
- `def Sumcheck.Summand.recordChallenges` [ArkLib/ProofSystem/Sumcheck/Summand.lean:225](../../../ArkLib/ProofSystem/Sumcheck/Summand.lean#L225) — **Record the challenges in the statement.** The statement of `S.recordChallenges` is a statement of

### `recordNormal` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.HonestFreshness.recordNormal` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestFreshness.lean:122](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/HonestFreshness.lean#L122) — Record one compatible normal answer in the original permutation trace.
- `def OracleComp.DualTable.recordNormal` [ArkLib/Security/PermutationProgramming/Conditioning.lean:351](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L351) — Record either query direction by appending its normalized forward edge.

### `recover` (2 declarations, 2 files)

- `def KZG.AGM.recover` [ArkLib/Commitments/Functional/KZG/AGM/Reduction.lean:56](../../../ArkLib/Commitments/Functional/KZG/AGM/Reduction.lean#L56) — Select the first root matching the second verifier-key entry, or zero if none matches.
- `theorem RingSwitching.Lift.recover` [ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean:196](../../../ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean#L196) — **The generic recovery theorem** (the [NOZ26] Lemma 9 obligation, discharged once): a short opening

### `reduce` (2 declarations, 2 files)

- `def ArkLib.Lattices.CyclotomicModulus.reduce` [ArkLib/Data/Lattices/CyclotomicRing/Core/Basic.lean:71](../../../ArkLib/Data/Lattices/CyclotomicRing/Core/Basic.lean#L71) — Computable reduction of a polynomial modulo the cyclotomic modulus `φ`, implemented by CompPoly's `m
- `def CompPoly.GaussJordan.reduce` [ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean:93](../../../ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean#L93) — Swap the pivot row into slot `k`, normalize it and clear the column.

### `reduction_run_support` (2 declarations, 2 files)

- `lemma CoordinateWise.CommittedScalar.reduction_run_support` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:390](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L390) — **Honest-run characterization.** Every element of the support of an honest run is a success determin
- `theorem ReduceClaim.reduction_run_support` [ArkLib/ProofSystem/Component/ReduceClaim.lean:109](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L109) — **The `ReduceClaim` reduction's honest run, in closed form.** A zero-round reduction draws nothing a

### `reduction_verifier_eq_verifier` (2 declarations, 2 files)

- `lemma Sumcheck.Spec.reduction_verifier_eq_verifier` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:466](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L466) — (no docstring)
- `lemma Sumcheck.Spec.SingleRound.reduction_verifier_eq_verifier` [ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean:996](../../../ArkLib/ProofSystem/Sumcheck/Spec/SingleRound.lean#L996) — (no docstring)

### `refl` (2 declarations, 2 files)

- `theorem Interactive.Legacy.DistEqFrom.refl` [ArkLib/Interactive/Legacy/Execution.lean:318](../../../ArkLib/Interactive/Legacy/Execution.lean#L318) — Every program agrees in distribution with itself.
- `def ProtocolSpec.Equiv.refl` [ArkLib/OracleReduction/Equiv.lean:39](../../../ArkLib/OracleReduction/Equiv.lean#L39) — (no docstring)

### `rel` (2 declarations, 2 files)

- `def CoordinateWise.CommittedScalar.rel` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:132](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L132) — The anchored output relation for a committed scalar phase. The framework fixes commitment consistenc
- `def RingSwitching.Packing.ProductSumcheck.rel` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Basic.lean:56](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Basic.lean#L56) — The exact residual-sum relation at a fixed challenge prefix.

### `relationSoundness` (2 declarations, 2 files)

- `def Verifier.StateRestoration.relationSoundness` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:423](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L423) — SR relation soundness with error `ε`: every SR knowledge-soundness prover satisfies `Pr[𝕩 ∉ langIn ∧
- `def Verifier.relationSoundness` [ArkLib/OracleReduction/Security/UnboundedExtraction.lean:126](../../../ArkLib/OracleReduction/Security/UnboundedExtraction.lean#L126) — **Relation soundness** with error `soundnessError`: for every private input type `Aux`, input statem

### `relation_top` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.relation_top` [ArkLib/ProofSystem/Sumcheck/Summand.lean:265](../../../ArkLib/ProofSystem/Sumcheck/Summand.lean#L265) — **With the trivial invariant, the relation is the true claims.** `S.relation D ⊤ k` holds for a clai
- `theorem Sumcheck.WeightedSummand.relation_top` [ArkLib/ProofSystem/Sumcheck/Weighted.lean:158](../../../ArkLib/ProofSystem/Sumcheck/Weighted.lean#L158) — **With the trivial invariant, the relation is the true claims.**

### `relaxedRelationFor_iff_exists_outputRelationFor` (2 declarations, 2 files)

- `theorem ToyProblem.Spec.relaxedRelationFor_iff_exists_outputRelationFor` [ArkLib/ProofSystem/ToyProblem/Spec/General.lean:312](../../../ArkLib/ProofSystem/ToyProblem/Spec/General.lean#L312) — The language-level relaxed relation `RelaxedRelationFor` is precisely the existential closure of the
- `theorem ToyProblem.SimplifiedIOR.relaxedRelationFor_iff_exists_outputRelationFor` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:132](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L132) — The language-level one-word relaxed relation is precisely the existential closure of the witness-bea

### `repairSubtypeEquiv` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.CapacityMonitor.repairSubtypeEquiv` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:42](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L42) — Repair a sample outside a predicate using an independent sample satisfying it, retaining information
- `def OracleComp.UniformRestriction.repairSubtypeEquiv` [ArkLib/Security/PermutationProgramming/UniformRestriction.lean:37](../../../ArkLib/Security/PermutationProgramming/UniformRestriction.lean#L37) — Repair a sample outside a predicate using an independent sample satisfying it, retaining information

### `repeatUp` (2 declarations, 2 files)

- `theorem Interactive.Choreo.PerfectlyComplete.repeatUp` [ArkLib/Interactive/Choreo/Completeness.lean:323](../../../ArkLib/Interactive/Choreo/Completeness.lean#L323) — **Perfect completeness of `repeatUp`.** Let round `i` be perfectly complete from the relation `rels
- `def Interactive.Choreo.repeatUp` [ArkLib/Interactive/Choreo/Repeat.lean:127](../../../ArkLib/Interactive/Choreo/Repeat.lean#L127) — **A loop of rounds.** `repeatUp n body tail` runs round `body 0` on its input statement, then `body

### `restrictOutput` (2 declarations, 2 files)

- `def Interactive.KnowledgeStateFunction.MeasuredStages.restrictOutput` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:199](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L199) — The stage programs of `F.restrictOutput hout`, which are the stage programs of `F`.
- `def Interactive.KnowledgeStateFunction.restrictOutput` [ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean:133](../../../ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean#L133) — Require valid output witnesses that give valid output witnesses of `F`. The witnesses, the states an

### `result` (2 declarations, 2 files)

- `def Whir.ACFY24.result` [ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean:425](../../../ArkLib/ProofSystem/Whir/Instances/ACFY24Reschedule.lean#L425) — (no docstring)
- `def Whir.CandidateSearch.result` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:96](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L96) — The result type of each instruction.

### `reversedInput` (2 declarations, 2 files)

- `def OracleComp.RandomPermutation.reversedInput` [ArkLib/Security/PermutationProgramming/Conditioning.lean:134](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L134) — A fresh inverse query as a fresh forward query to the reversed trace.
- `def OracleComp.PermutationTrace.reversedInput` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:56](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L56) — A fresh inverse query as a fresh forward query to the reversed trace.

### `reversedUnusedEquiv` (2 declarations, 2 files)

- `def OracleComp.RandomPermutation.reversedUnusedEquiv` [ArkLib/Security/PermutationProgramming/Conditioning.lean:123](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L123) — The unused output space of the reversed trace is the original unused input space.
- `def OracleComp.PermutationTrace.reversedUnusedEquiv` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:45](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L45) — The unused output space of the reversed trace is the original unused input space.

### `rightpad` (2 declarations, 2 files)

- `def Fin.rightpad` [ArkLib/Data/Fin/Tuple/Defs.lean:93](../../../ArkLib/Data/Fin/Tuple/Defs.lean#L93) — Pad a `Fin`-indexed vector on the right with an element `a`. This becomes truncation if `n < m`.
- `def Matrix.rightpad` [ArkLib/Data/Matrix/Basic.lean:24](../../../ArkLib/Data/Matrix/Basic.lean#L24) — (no docstring)

### `root` (2 declarations, 2 files)

- `def MerkleTree.root` [ArkLib/Data/Hash/MerkleLevels.lean:85](../../../ArkLib/Data/Hash/MerkleLevels.lean#L85) — The Merkle root of `2 ^ k` leaves: the root above the level of leaf hashes.
- `def Rewinding.VecTree.root` [ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean:53](../../../ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean#L53) — The challenge of the first round on the branch `j`: it does not depend on the later choices, which a

### `round` (2 declarations, 2 files)

- `def DuplexSpongeFS.CompletenessError.TaggedExecution.round` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean:144](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/TaggedExecution.lean#L144) — In a `P → V` round, absorb the encoded message `encodeᵢ(mᵢ)` using the normal tag. In a `V → P` roun
- `def Sumcheck.Summand.round` [ArkLib/ProofSystem/Sumcheck/Round.lean:98](../../../ArkLib/ProofSystem/Sumcheck/Round.lean#L98) — **One round of Sum-check over the summand `S`**, as a `Choreo` script on the claim `(t, x)` with `k

### `roundCost` (2 declarations, 2 files)

- `def DuplexSpongeFS.CompletenessError.TaggedBounds.roundCost` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/ErrorBound.lean:37](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/ErrorBound.lean#L37) — Conservative cost of one protocol round, using the codec's exact unit length.
- `def Whir.CandidateSearch.roundCost` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:625](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L625) — Each round encodes the witness once over the weight table of its level. Each discarded subset costs

### `roundMessage` (2 declarations, 2 files)

- `def RingSwitching.Packing.ProductSumcheck.roundMessage` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Basic.lean:88](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Basic.lean#L88) — The degree-two honest message for any round, without an arity typeclass.
- `def Sumcheck.roundMessage` [ArkLib/ProofSystem/Sumcheck/Basic.lean:176](../../../ArkLib/ProofSystem/Sumcheck/Basic.lean#L176) — **The honest round message**: `roundPolynomial D f` with its degree bound, the message that the hone

### `roundProtocolSpec` (2 declarations, 2 files)

- `abbrev Binius.BinaryBasefold.roundProtocolSpec` [ArkLib/ProofSystem/Binius/BinaryBasefold/Protocol.lean:179](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Protocol.lean#L179) — The protocol spec of a Sum-check round: the round polynomial, a message of degree at most `2`, then
- `abbrev Sumcheck.roundProtocolSpec` [ArkLib/ProofSystem/Sumcheck/Basic.lean:103](../../../ArkLib/ProofSystem/Sumcheck/Basic.lean#L103) — **The protocol spec of one round**: the prover sends a public message in `Message R deg`, a univaria

### `roundWith` (2 declarations, 2 files)

- `def Sumcheck.Summand.roundWith` [ArkLib/ProofSystem/Sumcheck/CodecRound.lean:98](../../../ArkLib/ProofSystem/Sumcheck/CodecRound.lean#L98) — **One round of Sum-check over the summand `S` with the codec `C`**, as a `Choreo` script on the clai
- `def Sumcheck.WeightedSummand.roundWith` [ArkLib/ProofSystem/Sumcheck/WeightedRound.lean:92](../../../ArkLib/ProofSystem/Sumcheck/WeightedRound.lean#L92) — **One round of weighted Sum-check over `S` with the codec `C`**, as a `Choreo` script on the claim `

### `roundWith_completeness` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.roundWith_completeness` [ArkLib/ProofSystem/Sumcheck/CodecRound.lean:200](../../../ArkLib/ProofSystem/Sumcheck/CodecRound.lean#L200) — **Perfect completeness of one round with a codec as an oracle reduction**, when the codec is lawful
- `theorem Sumcheck.WeightedSummand.roundWith_completeness` [ArkLib/ProofSystem/Sumcheck/WeightedRound.lean:179](../../../ArkLib/ProofSystem/Sumcheck/WeightedRound.lean#L179) — **Perfect completeness of one weighted round as an oracle reduction**, when the codec is lawful for

### `roundWith_perfectlyComplete` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.roundWith_perfectlyComplete` [ArkLib/ProofSystem/Sumcheck/CodecRound.lean:172](../../../ArkLib/ProofSystem/Sumcheck/CodecRound.lean#L172) — **Perfect completeness of one round with a codec**, when the codec is lawful for the grid rule, for
- `theorem Sumcheck.WeightedSummand.roundWith_perfectlyComplete` [ArkLib/ProofSystem/Sumcheck/WeightedRound.lean:151](../../../ArkLib/ProofSystem/Sumcheck/WeightedRound.lean#L151) — **Perfect completeness of one weighted round with a codec**, when the codec is lawful for the rule o

### `roundWith_rbrSoundness` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.roundWith_rbrSoundness` [ArkLib/ProofSystem/Sumcheck/CodecRound.lean:222](../../../ArkLib/ProofSystem/Sumcheck/CodecRound.lean#L222) — **Round-by-round soundness of one round with a codec**, with error `deg / \|R\|` at its challenge, for
- `theorem Sumcheck.WeightedSummand.roundWith_rbrSoundness` [ArkLib/ProofSystem/Sumcheck/WeightedRound.lean:223](../../../ArkLib/ProofSystem/Sumcheck/WeightedRound.lean#L223) — **Round-by-round soundness of one weighted round with a codec**, with error `deg / \|R\|` at its chall

### `rowProduct` (2 declarations, 2 files)

- `def Spartan.Computable.rowProduct` [ArkLib/ProofSystem/Spartan/Algebra/Computable.lean:32](../../../ArkLib/ProofSystem/Spartan/Algebra/Computable.lean#L32) — Construct the row-product polynomial directly from the matrix-vector product table.
- `def Spartan.Algebra.rowProduct` [ArkLib/ProofSystem/Spartan/Algebra/Identities.lean:35](../../../ArkLib/ProofSystem/Spartan/Algebra/Identities.lean#L35) — The multilinear row-product polynomial `L_M = MLE(Mz)`.

### `rowSum` (2 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.rowSum` [ArkLib/Commitments/Functional/Hachi/RingSwitch/Reduction.lean:452](../../../ArkLib/Commitments/Functional/Hachi/RingSwitch/Reduction.lean#L452) — Mathlib view of `cRowSum`, retained for degree and root-counting proofs.
- `def RingSwitching.Lift.Presentation.rowSum` [ArkLib/ProofSystem/RingSwitching/Lift/Presentation.lean:246](../../../ArkLib/ProofSystem/RingSwitching/Lift/Presentation.lean#L246) — The `i`-th lifted row's left-hand side `∑ⱼ rep(Mᵢⱼ)·rep(zⱼ) ∈ R[X]`, on the semantics of canonical r

### `saltedProtocol` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.saltedProtocol` [ArkLib/Interactive/FiatShamir/DuplexSponge/SaltedVerifier.lean:24](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/SaltedVerifier.lean#L24) — Add a public salt as the first prover message.
- `abbrev Interactive.Legacy.saltedProtocol` [ArkLib/Interactive/Legacy/Protocol.lean:168](../../../ArkLib/Interactive/Legacy/Protocol.lean#L168) — The prover sends a single salt before the first legacy round.

### `secondVirtual` (2 declarations, 2 files)

- `def Spartan.Computable.secondVirtual` [ArkLib/ProofSystem/Spartan/Algebra/Computable.lean:104](../../../ArkLib/ProofSystem/Spartan/Algebra/Computable.lean#L104) — Construct the second virtual polynomial from the three matrix slices and assignment.
- `def Spartan.Algebra.secondVirtual` [ArkLib/ProofSystem/Spartan/Algebra/Identities.lean:67](../../../ArkLib/ProofSystem/Spartan/Algebra/Identities.lean#L67) — The second sumcheck polynomial `H_{ρ,r_x}`, with three independent coefficients.

### `selectorPolynomials` (2 declarations, 2 files)

- `def Plonk.selectorPolynomials` [ArkLib/ProofSystem/Plonk/Encoding/Basic.lean:76](../../../ArkLib/ProofSystem/Plonk/Encoding/Basic.lean#L76) — The five selector columns, using noncomputable interpolation.
- `def Plonk.Computable.selectorPolynomials` [ArkLib/ProofSystem/Plonk/Encoding/Computable.lean:27](../../../ArkLib/ProofSystem/Plonk/Encoding/Computable.lean#L27) — Encode the five fixed selector columns.

### `seqCompose_completeness_of_guarded_verifiers` (2 declarations, 2 files)

- `theorem Reduction.seqCompose_completeness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/GuardedNary.lean:84](../../../ArkLib/OracleReduction/Composition/Sequential/GuardedNary.lean#L84) — Pure prover outputs and guarded verifiers compose with the sum of the component errors when every co
- `theorem OracleReduction.seqCompose_completeness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean:77](../../../ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean#L77) — Pure prover outputs and guarded ordinary verifiers compose with the sum of the component errors when

### `seqCompose_materializeOutput` (2 declarations, 2 files)

- `theorem OracleVerifier.seqCompose_materializeOutput` [ArkLib/OracleReduction/Composition/Sequential/General.lean:408](../../../ArkLib/OracleReduction/Composition/Sequential/General.lean#L408) — Sequential composition retains an oracle family when every component materializes it unchanged.
- `theorem Sumcheck.Spec.seqCompose_materializeOutput` [ArkLib/ProofSystem/Sumcheck/Spec/General.lean:410](../../../ArkLib/ProofSystem/Sumcheck/Spec/General.lean#L410) — Sum-check retains the original input polynomial as its output oracle.

### `seqCompose_perfectCompleteness_of_guarded_verifiers` (2 declarations, 2 files)

- `theorem Reduction.seqCompose_perfectCompleteness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/GuardedNary.lean:117](../../../ArkLib/OracleReduction/Composition/Sequential/GuardedNary.lean#L117) — Pure prover outputs and guarded verifiers preserve perfect completeness of a finite sequence when ev
- `theorem OracleReduction.seqCompose_perfectCompleteness_of_guarded_verifiers` [ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean:103](../../../ArkLib/OracleReduction/Composition/Sequential/OracleCompleteness.lean#L103) — Pure prover outputs and guarded ordinary verifiers preserve perfect completeness of a finite oracle-

### `simulateQ_queryAlongHEq` (2 declarations, 2 files)

- `theorem Interactive.Legacy.simulateQ_queryAlongHEq` [ArkLib/Interactive/Legacy/SpecAppend.lean:82](../../../ArkLib/Interactive/Legacy/SpecAppend.lean#L82) — Answering a transported query agrees with answering the original data.
- `theorem simulateQ_queryAlongHEq` [ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean:33](../../../ArkLib/OracleReduction/Composition/Sequential/Append/Basic.lean#L33) — (no docstring)

### `six_mul_sum` (2 declarations, 2 files)

- `theorem Polynomial.SymbolicInterpolation.six_mul_sum` [ArkLib/Data/Polynomial/SymbolicInterpolationSupport.lean:77](../../../ArkLib/Data/Polynomial/SymbolicInterpolationSupport.lean#L77) — (no docstring)
- `theorem CubicStaircase.six_mul_sum` [ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean:100](../../../ArkLib/ToMathlib/Combinatorics/CubicStaircase.lean#L100) — The unrounded sum has the closed form `6 * ∑ s < n, (s + 1) * (L - s) = n * (n + 1) * (3 * L - 2 * n

### `soundnessQueryBounded` (2 declarations, 2 files)

- `theorem NARGSerialization.soundnessQueryBounded` [ArkLib/NonInteractiveArgument/Serialization/Legacy.lean:141](../../../ArkLib/NonInteractiveArgument/Serialization/Legacy.lean#L141) — Whole-input parsing preserves adaptive soundness and its public-query budget.
- `def Verifier.StateRestoration.soundnessQueryBounded` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:323](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L323) — SR soundness with error `error` for every prover making at most `t` queries selected by `queryBoundS

### `squeeze` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.BacktrackReplay.squeeze` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/Backtrack.lean:100](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/Backtrack.lean#L100) — Find the unanswered permutation call within a verifier message, or finish replaying the message. The
- `def DuplexSponge.squeeze` [ArkLib/Security/DuplexSponge/Sponge.lean:270](../../../ArkLib/Security/DuplexSponge/Sponge.lean#L270) — **[CO25, Construction 3.3]** Squeeze the requested number of rate symbols, one `squeezeOne` step at

### `squeezeList` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:211](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L211) — List-valued view of the actual squeeze, avoiding irrelevant output-vector casts.
- `def DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:136](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L136) — List-valued view of the actual squeeze, avoiding irrelevant output-vector casts.

### `squeezeList_add` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_add` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:230](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L230) — Splitting a squeeze into consecutive lengths preserves all oracle operations.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_add` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:156](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L156) — Splitting a squeeze into consecutive lengths preserves all oracle operations.

### `squeezeList_full` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_full` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:268](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L268) — A positive squeeze at the exhausted cursor first requests the next full state.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_full` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:192](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L192) — A positive squeeze at the exhausted cursor first requests the next full state.

### `squeezeList_full_block` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_full_block` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:296](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L296) — A complete rate block followed by a suffix exposes exactly one new full state first.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_full_block` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:220](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L220) — A complete rate block followed by a suffix exposes exactly one new full state first.

### `squeezeList_full_short` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_full_short` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:281](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L281) — A short positive squeeze from an exhausted cursor reads a prefix of one fresh state.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_full_short` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:205](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L205) — A short positive squeeze from an exhausted cursor reads a prefix of one fresh state.

### `squeezeList_succ` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_succ` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:222](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L222) — A positive squeeze is its first operational step followed by the remaining output.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_succ` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:147](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L147) — A positive squeeze is its first operational step followed by the remaining output.

### `squeezeList_within_rate` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_within_rate` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:241](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L241) — Reading within a single rate segment makes no forward query.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_within_rate` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:167](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L167) — Reading within a single rate segment makes no forward query.

### `squeezeList_zero` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_zero` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:217](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L217) — Empty squeezing has no operational effect.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_zero` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:142](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L142) — Empty squeezing has no operational effect.

### `srGame` (2 declarations, 2 files)

- `def Interactive.srGame` [ArkLib/Interactive/Security/StateRestoration/Game.lean:224](../../../ArkLib/Interactive/Security/StateRestoration/Game.lean#L224) — Run the prover, complete its selected path and record the verifier's decision.
- `def IP.srGame` [ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean:1201](../../../ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean#L1201) — Run an ordinary SR adversary and reconstruct its final transcript using the same verifier-message fu

### `start_squeezePos` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.SecondHybridStatement.start_squeezePos` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/SecondHybridStatement.lean:35](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/SecondHybridStatement.lean#L35) — The started sponge has an exhausted squeeze cursor.
- `theorem DuplexSponge.start_squeezePos` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/QueryBounds.lean:185](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/QueryBounds.lean#L185) — Initialization arms the squeeze cursor. This is what lets the salt absorb preserve alignment without

### `stateAt` (2 declarations, 2 files)

- `def Interactive.RBRKnowledgeTree.stateAt` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:328](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L328) — The state predicate of a tree at the cursor `pathPrefix` and the partial transcript `history`, on wi
- `def Interactive.RBRSoundnessTree.stateAt` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:301](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L301) — **The state function of a tree.** `T.stateAt pathPrefix history` is the state of `T` after the moves

### `stateAt_challengeBound` (2 declarations, 2 files)

- `theorem Interactive.RBRKnowledgeTree.stateAt_challengeBound` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:448](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L448) — At every challenge cursor, the drawn challenge is bad with probability at most the error of its node
- `theorem Interactive.RBRSoundnessTree.stateAt_challengeBound` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:440](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L440) — Every receiver cursor satisfies its challenge probability bound.

### `stateAt_fullTranscript` (2 declarations, 2 files)

- `theorem Interactive.RBRKnowledgeTree.stateAt_fullTranscript` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:419](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L419) — A valid output witness gives a true state at the leaf, at the witness that `extractLeafAt` gives. Th
- `theorem Interactive.RBRSoundnessTree.stateAt_fullTranscript` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:413](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L413) — A complete transcript with false `stateAt` cannot accept.

### `stateAt_proverMove` (2 declarations, 2 files)

- `theorem Interactive.RBRKnowledgeTree.stateAt_proverMove` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:388](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L388) — A true state after a prover move is true before it, at the witness that `extractStepAt` gives. This
- `theorem Interactive.RBRSoundnessTree.stateAt_proverMove` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:376](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L376) — Every prover move preserves falsity of `stateAt`.

### `stateEquiv` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.ProgrammedSqueeze.stateEquiv` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:470](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L470) — A rate segment and a capacity segment together are exactly one full state.
- `def DuplexSpongeFS.CompletenessError.stateEquiv` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean:451](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean#L451) — A rate segment and a capacity segment together are exactly one full state.

### `step` (2 declarations, 2 files)

- `def Interactive.DuplexSponge.CapacityMonitor.step` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:214](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L214) — Answer one honest call and retain every exposed edge for counting subsequent capacities. A proof dev
- `def CompPoly.GaussJordan.step` [ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean:99](../../../ArkLib/ToCompPoly/LinearAlgebra/GaussJordan.lean#L99) — Apply the same pivot operation to each column of a block.

### `strictInputRelation` (2 declarations, 2 files)

- `def Binius.BinaryBasefold.Opening.strictInputRelation` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:102](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L102) — Evaluation and exact first-codeword encoding for honest completeness.
- `def Binius.BinaryBasefold.ProductClaim.strictInputRelation` [ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean:181](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/ProductClaim.lean#L181) — The product claim of a statement for the polynomial of a witness, with the first oracle its exact en

### `subgroupDomain` (2 declarations, 2 files)

- `def FiniteDomainQuotient.subgroupDomain` [ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:259](../../../ArkLib/Data/Polynomial/FiniteDomainQuotient.lean#L259) — A finite multiplicative subgroup `H` of `Fˣ` as a domain, which evaluates its nodal polynomial as `z
- `abbrev Plonk.Index.subgroupDomain` [ArkLib/ProofSystem/Plonk/Index.lean:112](../../../ArkLib/ProofSystem/Plonk/Index.lean#L112) — **The certified domain of the zero test**: the points `H`, with the nodal polynomial `X ^ N - 1` eva

### `subgroupUnit` (2 declarations, 2 files)

- `def Domain.CosetFftDomain.subgroupUnit` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:102](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L102) — The subgroup element of a concrete coset domain at an additive index.
- `def Domain.FftDomain.subgroupUnit` [ArkLib/Data/Domain/FftDomain/Defs.lean:64](../../../ArkLib/Data/Domain/FftDomain/Defs.lean#L64) — The subgroup element of an FFT domain at an additive index.

### `subgroupUnit_add` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomain.subgroupUnit_add` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:110](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L110) — (no docstring)
- `lemma Domain.FftDomain.subgroupUnit_add` [ArkLib/Data/Domain/FftDomain/Defs.lean:72](../../../ArkLib/Data/Domain/FftDomain/Defs.lean#L72) — (no docstring)

### `subgroupUnit_neg` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomain.subgroupUnit_neg` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:116](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L116) — (no docstring)
- `lemma Domain.FftDomain.subgroupUnit_neg` [ArkLib/Data/Domain/FftDomain/Defs.lean:77](../../../ArkLib/Data/Domain/FftDomain/Defs.lean#L77) — (no docstring)

### `subgroupUnit_zero` (2 declarations, 2 files)

- `lemma Domain.CosetFftDomain.subgroupUnit_zero` [ArkLib/Data/Domain/CosetFftDomain/Defs.lean:106](../../../ArkLib/Data/Domain/CosetFftDomain/Defs.lean#L106) — (no docstring)
- `lemma Domain.FftDomain.subgroupUnit_zero` [ArkLib/Data/Domain/FftDomain/Defs.lean:68](../../../ArkLib/Data/Domain/FftDomain/Defs.lean#L68) — (no docstring)

### `suffix` (2 declarations, 2 files)

- `abbrev Interactive.Legacy.suffix` [ArkLib/Interactive/Legacy/Protocol.lean:161](../../../ArkLib/Interactive/Legacy/Protocol.lean#L161) — The legacy protocol from round `k` onwards, as a plain tree.
- `def Interactive.NARG.suffix` [ArkLib/Interactive/NonInteractive/Composition.lean:172](../../../ArkLib/Interactive/NonInteractive/Composition.lean#L172) — (no docstring)

### `sum_challengeNodesOn_challenge` (2 declarations, 2 files)

- `theorem Plonk.sum_challengeNodesOn_challenge` [ArkLib/ProofSystem/Plonk/Security.lean:333](../../../ArkLib/ProofSystem/Plonk/Security.lean#L333) — A path through one challenge and no other move meets that challenge once.
- `theorem Spartan.sum_challengeNodesOn_challenge` [ArkLib/ProofSystem/Spartan/Security.lean:155](../../../ArkLib/ProofSystem/Spartan/Security.lean#L155) — A path through one challenge and no other move meets that challenge once.

### `sum_challengeNodesOn_queryProtocolSpec_le` (2 declarations, 2 files)

- `theorem Binius.BinaryBasefold.sum_challengeNodesOn_queryProtocolSpec_le` [ArkLib/ProofSystem/Binius/BinaryBasefold/Knowledge.lean:130](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Knowledge.lean#L130) — The sum of a constant error `e` along a path of the query step is at most `e`: the path meets one ch
- `theorem Fri.sum_challengeNodesOn_queryProtocolSpec_le` [ArkLib/ProofSystem/Fri/Soundness.lean:293](../../../ArkLib/ProofSystem/Fri/Soundness.lean#L293) — The sum of a constant error `e` along a path of the query round is at most `e`: the path meets one c

### `sum_challengeNodesOn_roundProtocolSpec_le` (2 declarations, 2 files)

- `theorem Sumcheck.Codec.sum_challengeNodesOn_roundProtocolSpec_le` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:102](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L102) — Every path of one round with a codec meets its one challenge: the sum of a constant `e` over the cha
- `theorem Sumcheck.sum_challengeNodesOn_roundProtocolSpec_le` [ArkLib/ProofSystem/Sumcheck/Loop.lean:213](../../../ArkLib/ProofSystem/Sumcheck/Loop.lean#L213) — Every path of one round meets its one challenge: the sum of a constant `e` over the challenges on a

### `sum_challengeNodesOn_sumcheckRbrError_le` (2 declarations, 2 files)

- `theorem Sumcheck.Codec.sum_challengeNodesOn_sumcheckRbrError_le` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:131](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L131) — **The error along a path of the loop with a codec.** Every path meets the `n` challenges of the roun
- `theorem Sumcheck.sum_challengeNodesOn_sumcheckRbrError_le` [ArkLib/ProofSystem/Sumcheck/Loop.lean:238](../../../ArkLib/ProofSystem/Sumcheck/Loop.lean#L238) — **The error along a path of the loop.** Every path meets the `n` challenges of the rounds once each,

### `sumcheckProtocolSpec` (2 declarations, 2 files)

- `abbrev Sumcheck.Codec.sumcheckProtocolSpec` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:84](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L84) — **The protocol spec of the `n`-round loop with the codec `C`**: `n` copies of `C.roundProtocolSpec`,
- `abbrev Sumcheck.sumcheckProtocolSpec` [ArkLib/ProofSystem/Sumcheck/Loop.lean:122](../../../ArkLib/ProofSystem/Sumcheck/Loop.lean#L122) — **The protocol spec of the `n`-round Sum-check loop**: `n` copies of `roundProtocolSpec R deg`, in t

### `sumcheckRbrError` (2 declarations, 2 files)

- `def Sumcheck.Codec.sumcheckRbrError` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:113](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L113) — **The round-by-round error of the loop with the codec `C`**: `deg / \|R\|` at the challenge of every r
- `def Sumcheck.sumcheckRbrError` [ArkLib/ProofSystem/Sumcheck/Loop.lean:226](../../../ArkLib/ProofSystem/Sumcheck/Loop.lean#L226) — **The round-by-round error of the loop**: `deg / \|R\|` at the challenge of every round. It combines t

### `sumcheckRbrError_le` (2 declarations, 2 files)

- `theorem Sumcheck.Codec.sumcheckRbrError_le` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:125](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L125) — The round-by-round error of the loop with a codec is at most `deg / \|R\|` at every challenge.
- `theorem Sumcheck.sumcheckRbrError_le` [ArkLib/ProofSystem/Sumcheck/Loop.lean:232](../../../ArkLib/ProofSystem/Sumcheck/Loop.lean#L232) — The round-by-round error of the loop is at most `deg / \|R\|` at every challenge.

### `sumcheckWith` (2 declarations, 2 files)

- `def Sumcheck.Summand.sumcheckWith` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:156](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L156) — **The `n`-round Sum-check over the summand `S` with the codec `C`**, from claims with `n` variables
- `def Sumcheck.WeightedSummand.sumcheckWith` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:112](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L112) — **The `n`-round weighted Sum-check over `S` with the codec `C`**, from weighted claims with `n` vari

### `sumcheckWith_completeness` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_completeness` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:263](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L263) — **Completeness of the loop with a codec as an oracle reduction**, when the codec is lawful for the g
- `theorem Sumcheck.WeightedSummand.sumcheckWith_completeness` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:290](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L290) — **Completeness of the weighted loop with a codec as an oracle reduction**, when the codec is lawful

### `sumcheckWith_eq_repeatDown` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_eq_repeatDown` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:173](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L173) — **The loop with a codec is `Choreo.repeatDown` over the rounds with the codec.** Its tail is the loo
- `theorem Sumcheck.WeightedSummand.sumcheckWith_eq_repeatDown` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:125](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L125) — **The weighted loop is `Choreo.repeatDown` over the weighted rounds.** Its tail is the loop of no ro

### `sumcheckWith_nonAdaptiveSoundness` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_nonAdaptiveSoundness` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:295](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L295) — **Soundness of the loop with a codec**, with error `n * deg / \|R\|`, for every codec, when `R` is a f
- `theorem Sumcheck.WeightedSummand.sumcheckWith_nonAdaptiveSoundness` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:334](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L334) — **Soundness of the weighted loop with a codec**, with error `n * deg / \|R\|`, for every codec, when `

### `sumcheckWith_perfectlyComplete` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_perfectlyComplete` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:251](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L251) — **Perfect completeness of the loop with a codec**, when the codec is lawful for the grid rule, for e
- `theorem Sumcheck.WeightedSummand.sumcheckWith_perfectlyComplete` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:278](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L278) — **Perfect completeness of the weighted loop with a codec**, when the codec is lawful for the rule of

### `sumcheckWith_rbrKnowledgeSoundness` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:306](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L306) — **Round-by-round knowledge soundness of the loop with a codec**, with witness `Unit` and the errors
- `theorem Sumcheck.WeightedSummand.sumcheckWith_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:345](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L345) — **Round-by-round knowledge soundness of the weighted loop with a codec**, with witness `Unit` and th

### `sumcheckWith_rbrSoundness` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_rbrSoundness` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:283](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L283) — **Round-by-round soundness of the loop with a codec**, with the error `C.sumcheckRbrError n`, which
- `theorem Sumcheck.WeightedSummand.sumcheckWith_rbrSoundness` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:321](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L321) — **Round-by-round soundness of the weighted loop with a codec**, with the error `C.sumcheckRbrError n

### `sumcheckWith_succ` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_succ` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:181](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L181) — **The loop with a codec peels its first round off the front**, by definition.
- `theorem Sumcheck.WeightedSummand.sumcheckWith_succ` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:133](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L133) — **The weighted loop peels its first round off the front**, by definition.

### `sumcheckWith_zero_perfectlyComplete` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.sumcheckWith_zero_perfectlyComplete` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:242](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L242) — The loop of no rounds with a codec passes every claim, its oracle data and the prover's state on unc
- `theorem Sumcheck.WeightedSummand.sumcheckWith_zero_perfectlyComplete` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:268](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L268) — The weighted loop of no rounds passes every claim, its oracle data and the prover's state on unchang

### `tableEval` (2 declarations, 2 files)

- `def Spartan.Realization.tableEval` [ArkLib/ProofSystem/Spartan/Algebra/Realization.lean:32](../../../ArkLib/ProofSystem/Spartan/Algebra/Realization.lean#L32) — Evaluate the multilinear interpolation of a finite table.
- `def Whir.tableEval` [ArkLib/ProofSystem/Whir/Weight.lean:72](../../../ArkLib/ProofSystem/Whir/Weight.lean#L72) — The multilinear extension of the table `T` at `r`: `∑ j, eqKernel (bitsOf j) r * T j`.

### `terminalValue` (2 declarations, 2 files)

- `def Spartan.Realization.terminalValue` [ArkLib/ProofSystem/Spartan/Algebra/Realization.lean:104](../../../ArkLib/ProofSystem/Spartan/Algebra/Realization.lean#L104) — The executable terminal arithmetic on the four oracle answers.
- `def Spartan.terminalValue` [ArkLib/ProofSystem/Spartan/SecondSumcheck.lean:605](../../../ArkLib/ProofSystem/Spartan/SecondSumcheck.lean#L605) — **The terminal value** `(∑ᵢ ρᵢ values_i) · Z̃(r_y)` of the second summand at the column point `r_y`,

### `toKnowledgeStateFunction` (2 declarations, 2 files)

- `def Interactive.StateFunction.toKnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean:68](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean#L68) — **The knowledge state function of a soundness state function**, for witness `Unit`. Every witness ty
- `def Interactive.RBRKnowledgeCert.toKnowledgeStateFunction` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:525](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L525) — The knowledge state function of a family of certificates, one for each input statement. Its witness

### `toORelOut` (2 declarations, 2 files)

- `def SendClaim.toORelOut` [ArkLib/ProofSystem/Component/SendClaim.lean:180](../../../ArkLib/ProofSystem/Component/SendClaim.lean#L180) — The output relation of `SendClaim`: the input relation (read off the pass-through oracles at `inl`)
- `def SendSingleWitness.toORelOut` [ArkLib/ProofSystem/Component/SendWitness.lean:487](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L487) — (no docstring)

### `toPolynomial` (2 declarations, 2 files)

- `def ArkLib.Lattices.Hachi.toPolynomial` [ArkLib/Commitments/Functional/Hachi/EvalSplit.lean:202](../../../ArkLib/Commitments/Functional/Hachi/EvalSplit.lean#L202) — Inverse reshape of `toMatrix`: read the `2 ^ nl × 2 ^ nh` matrix back into the `2 ^ (nl + nh)` coeff
- `def ReedSolomon.toPolynomial` [ArkLib/Data/CodingTheory/ReedSolomon.lean:621](../../../ArkLib/Data/CodingTheory/ReedSolomon.lean#L621) — The linear map that maps a Reed-Solomon codeword to its associated polynomial.

### `toPublic_sumcheckWith` (2 declarations, 2 files)

- `theorem Sumcheck.Summand.toPublic_sumcheckWith` [ArkLib/ProofSystem/Sumcheck/CodecLoop.lean:187](../../../ArkLib/ProofSystem/Sumcheck/CodecLoop.lean#L187) — **The public part of the loop with a codec does not depend on the prover state.** Each round has the
- `theorem Sumcheck.WeightedSummand.toPublic_sumcheckWith` [ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean:139](../../../ArkLib/ProofSystem/Sumcheck/WeightedLoop.lean#L139) — **The public part of the weighted loop does not depend on the prover state.** Each round has the sam

### `toShape` (2 declarations, 2 files)

- `def BlockCWSSStructure.toShape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean:91](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean#L91) — The generic challenge-tree shape induced by the structure.
- `def CWSSStructure.toShape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean:94](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean#L94) — The generic challenge-tree shape induced by a CWSS structure.

### `toShape_arity_pos` (2 declarations, 2 files)

- `theorem BlockCWSSStructure.toShape_arity_pos` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean:95](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean#L95) — (no docstring)
- `theorem CWSSStructure.toShape_arity_pos` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean:103](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Homogeneous.lean#L103) — Every CWSS shape branches: the arity `ℓᵢ·(kᵢ-1)+1` is positive at every challenge round. The generic

### `toVerifier` (2 declarations, 2 files)

- `def NonInteractiveArgument.toVerifier` [ArkLib/NonInteractiveArgument/Serialization/Security.lean:30](../../../ArkLib/NonInteractiveArgument/Serialization/Security.lean#L30) — Embed a decision algorithm in the adaptive NARG security games; rejection remains a bit.
- `def OracleVerifier.toVerifier` [ArkLib/OracleReduction/Basic.lean:519](../../../ArkLib/OracleReduction/Basic.lean#L519) — An oracle verifier can be seen as a (non-oracle) verifier by providing the oracle interface using it

### `topMsgAux` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.topMsgAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:108](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L108) — Index-generic round-0 message reader: peel the top `msgNode` of a tree at any index `a` together wit
- `def CoordinateWise.SingleRound.topMsgAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:72](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L72) — Index-generic round-0 message reader: peel the top `msgNode` of a tree at any index `a` together wit

### `transitionStraightlineExtractor` (2 declarations, 2 files)

- `def ToyProblem.Spec.transitionStraightlineExtractor` [ArkLib/ProofSystem/ToyProblem/Spec/KnowledgeSoundness.lean:44](../../../ArkLib/ProofSystem/ToyProblem/Spec/KnowledgeSoundness.lean#L44) — Turn a deterministic transition algorithm reading `(statement, γ, g)` into the straightline extracto
- `def ToyProblem.SimplifiedIOR.transitionStraightlineExtractor` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:335](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L335) — Turn a deterministic C6.9 transition algorithm into the straightline extractor shape used by ArkLib'

### `tree2` (2 declarations, 2 files)

- `def CoordinateWise.ScalarRound.tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:156](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L156) — The star tree: one message node carrying `v`, one challenge node carrying the sibling family, leaves
- `def CoordinateWise.SingleRound.tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:121](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L121) — The star tree: one message node carrying `v`, one challenge node carrying the sibling family, leaves

### `tree_shape` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.tree_shape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:216](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L216) — **Shape recovery.** Every full tree of the two-round scalar `pSpecScalar` is a star tree — one messa
- `theorem CoordinateWise.SingleRound.tree_shape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:183](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L183) — **Shape recovery.** Every full tree of the two-round `pSpec` is a star tree. This is the rewrite tha

### `tree_shape_aux` (2 declarations, 2 files)

- `theorem CoordinateWise.ScalarRound.tree_shape_aux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:200](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L200) — Shape recovery, level 0: every tree at round 0 is a `tree2`.
- `theorem CoordinateWise.SingleRound.tree_shape_aux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:165](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L165) — Shape recovery, level 0: every tree at round 0 is a `tree2`.

### `trial` (2 declarations, 2 files)

- `def Interactive.NARG.trial` [ArkLib/Interactive/NonInteractive/Composition.lean:60](../../../ArkLib/Interactive/NonInteractive/Composition.lean#L60) — (no docstring)
- `def Whir.CandidateSearch.trial` [ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean:494](../../../ArkLib/ProofSystem/Whir/Protocol/SupportedProgram.lean#L494) — A trial uses the same ordered points for every right-hand side.

### `unflatten` (2 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.unflatten` [ArkLib/Commitments/Functional/Hachi/RingSwitch/Rlin.lean:117](../../../ArkLib/Commitments/Functional/Hachi/RingSwitch/Rlin.lean#L117) — Un-flatten a row-major block vector into blocks — the inverse of `PolyVec.flattenBlocks`.
- `def ToyProblem.Impl.IRS.unflatten` [ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean:83](../../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean#L83) — Split a length-`k` scalar message into `s` rows of length `k / s`.

### `uniformUnusedInputs` (2 declarations, 2 files)

- `def OracleComp.RandomPermutation.uniformUnusedInputs` [ArkLib/Security/PermutationProgramming/Conditioning.lean:147](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L147) — Uniform sampling of the inputs still available to a fresh inverse query.
- `def OracleComp.PermutationTrace.uniformUnusedInputs` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:69](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L69) — Uniform sampling of the inputs still available to a fresh inverse query.

### `uniform_prod` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.ProgrammedSqueeze.uniform_prod` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:57](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L57) — The canonical product sampler draws its two components independently.
- `theorem DuplexSpongeFS.CompletenessError.IIDSqueeze.uniform_prod` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:70](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L70) — The canonical product sampler draws its two components independently.

### `vecL2NormSq` (2 declarations, 2 files)

- `def ArkLib.Lattices.CyclotomicModulus.vecL2NormSq` [ArkLib/Data/Lattices/CyclotomicRing/NormBounds/Basic.lean:120](../../../ArkLib/Data/Lattices/CyclotomicRing/NormBounds/Basic.lean#L120) — Centered squared-`ℓ₂` norm of a vector: the sum of entrywise norms.
- `def ArkLib.Lattices.CenteredCoeffView.vecL2NormSq` [ArkLib/Data/Lattices/CyclotomicRing/Norms.lean:84](../../../ArkLib/Data/Lattices/CyclotomicRing/Norms.lean#L84) — Vector squared `ℓ₂` norm: the sum of entrywise squared `ℓ₂` norms.

### `verifierPureForm` (2 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.InnerOuter.verifierPureForm` [ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean:447](../../../ArkLib/Commitments/Functional/Hachi/QuadEval/Reduction.lean#L447) — **The pass-through verifier's purity as data** (`Verifier.PureForm`): the verdict is the pass-throug
- `def CoordinateWise.CommittedScalar.verifierPureForm` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean:246](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean#L246) — The committed-scalar verifier's purity **as data**: its verdict is the input statement extended by t

### `verifier_coordinateWiseSpecialSoundWith` (2 declarations, 2 files)

- `theorem ReduceClaim.verifier_coordinateWiseSpecialSoundWith` [ArkLib/ProofSystem/Component/ReduceClaim.lean:210](../../../ArkLib/ProofSystem/Component/ReduceClaim.lean#L210) — **Coordinate-wise special soundness of `ReduceClaim`, named form.** The verifier is pure with no cha
- `theorem SendWitness.verifier_coordinateWiseSpecialSoundWith` [ArkLib/ProofSystem/Component/SendWitness.lean:137](../../../ArkLib/ProofSystem/Component/SendWitness.lean#L137) — **Coordinate-wise special soundness of `SendWitness`, named form.** The verifier has no challenge ro

### `verifier_knowledgeSoundness` (2 declarations, 2 files)

- `theorem Binius.FRIBinius.RingSwitch.verifier_knowledgeSoundness` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:255](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L255) — The frontend is ordinarily knowledge sound for first-oracle compatibility.
- `theorem ToyProblem.SimplifiedIOR.verifier_knowledgeSoundness` [ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean:557](../../../ArkLib/ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean#L557) — Legacy alphabet-generic straightline knowledge-soundness existence theorem for C6.9. It uses the non

### `verifier_toVerifier` (2 declarations, 2 files)

- `theorem RingSwitching.Packing.ProductSumcheck.verifier_toVerifier` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean:103](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/SeqCompose.lean#L103) — Materialization commutes with loop-to-terminal composition.
- `theorem RingSwitching.Packing.RingSwitch.verifier_toVerifier` [ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean:95](../../../ArkLib/ProofSystem/RingSwitching/Packing/RingSwitch.lean#L95) — Materialization commutes with oracle-verifier append.

### `verifier_validAcceptance_iff` (2 declarations, 2 files)

- `theorem Interactive.Choreo.verifier_validAcceptance_iff` [ArkLib/Interactive/Choreo/Basic.lean:441](../../../ArkLib/Interactive/Choreo/Basic.lean#L441) — The plain verifier accepts `tr` validly into `outputLanguage` exactly when every check of `eval` hol
- `theorem Interactive.Choreo.Public.verifier_validAcceptance_iff` [ArkLib/Interactive/Choreo/Public.lean:260](../../../ArkLib/Interactive/Choreo/Public.lean#L260) — The plain verifier accepts `tr` validly into `outputLanguage` exactly when every check of `eval` hol

### `verifier_verify` (2 declarations, 2 files)

- `theorem RingSwitching.Packing.ProductSumcheck.Round.verifier_verify` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:117](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L117) — Round verification with a clear polynomial message and preserved input oracles.
- `theorem RingSwitching.Packing.ProductSumcheck.Terminal.verifier_verify` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean:99](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Terminal.lean#L99) — Exact materialized execution, including absorbing rejection and oracle forwarding.

### `verifier_verify_eq` (2 declarations, 2 files)

- `theorem Interactive.Choreo.verifier_verify_eq` [ArkLib/Interactive/Choreo/Basic.lean:419](../../../ArkLib/Interactive/Choreo/Basic.lean#L419) — The plain verifier's decision on `tr` is the check outcome and output statement of `eval`.
- `theorem Interactive.Choreo.Public.verifier_verify_eq` [ArkLib/Interactive/Choreo/Public.lean:239](../../../ArkLib/Interactive/Choreo/Public.lean#L239) — The plain verifier's decision on `tr` is the check outcome and output statement of `eval`.

### `verifier_verify_eq_some_iff` (2 declarations, 2 files)

- `theorem Interactive.Choreo.verifier_verify_eq_some_iff` [ArkLib/Interactive/Choreo/Basic.lean:430](../../../ArkLib/Interactive/Choreo/Basic.lean#L430) — The plain verifier outputs `out` on `tr` exactly when every check of `eval` holds and the output sta
- `theorem Interactive.Choreo.Public.verifier_verify_eq_some_iff` [ArkLib/Interactive/Choreo/Public.lean:249](../../../ArkLib/Interactive/Choreo/Public.lean#L249) — The plain verifier outputs `out` on `tr` exactly when every check of `eval` holds and the output sta

### `verify` (2 declarations, 2 files)

- `def ArkLib.Lattices.Ajtai.Simple.verify` [ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean:50](../../../ArkLib/Commitments/Ordinary/Ajtai/Simple/Scheme.lean#L50) — Verify a simple Ajtai opening by checking the matrix product.
- `def SimpleRO.verify` [ArkLib/Commitments/Ordinary/SimpleRO.lean:53](../../../ArkLib/Commitments/Ordinary/SimpleRO.lean#L53) — Verify an opening `r` of the commitment `cm` to message `v` by recomputing the hash.

### `viewProgram` (2 declarations, 2 files)

- `def Interactive.FiatShamir.viewProgram` [ArkLib/Interactive/FiatShamir/MeasuredKnowledgeSoundness.lean:201](../../../ArkLib/Interactive/FiatShamir/MeasuredKnowledgeSoundness.lean#L201) — **The reading program.** At the statement `stmt` and path `path`, read the completed view from the v
- `def Interactive.Reduction.viewProgram` [ArkLib/Interactive/Security/ZeroKnowledge.lean:54](../../../ArkLib/Interactive/Security/ZeroKnowledge.lean#L54) — Run the honest prover against the verifier and keep the verifier's view: the path, the public transc

### `weaken` (2 declarations, 2 files)

- `def Interactive.RBRKnowledgeTree.weaken` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:290](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L290) — Weaken the root predicate (`good w → good' w`) and strengthen the output validity predicate (`validO
- `def Interactive.RBRSoundnessTree.weaken` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:279](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L279) — Weaken the root state (`¬ curState' → ¬ curState`) and strengthen the leaf acceptance predicate (`∀

### `weakenInput` (2 declarations, 2 files)

- `def Interactive.KnowledgeStateFunction.MeasuredStages.weakenInput` [ArkLib/Interactive/Security/Composition/MeasuredStages.lean:216](../../../ArkLib/Interactive/Security/Composition/MeasuredStages.lean#L216) — The stage programs of `F.weakenInput hin`, which are the stage programs of `F`.
- `def Interactive.KnowledgeStateFunction.weakenInput` [ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean:148](../../../ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean#L148) — Accept a weaker input relation. The witnesses, the states and the maps stay those of `F`.

### `weight` (2 declarations, 2 files)

- `def KZG.FunctionBinding.weight` [ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean:113](../../../ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean#L113) — The nodal weight `∏ j ≠ i, (v i - v j)⁻¹`; it is Mathlib's `Lagrange.nodalWeight univ v i`, which is
- `def RationalFunctions.weight` [ArkLib/Data/Polynomial/RationalFunctions/Weight.lean:51](../../../ArkLib/Data/Polynomial/RationalFunctions/Weight.lean#L51) — `Λ` is a weight function on the ring of bivariate polynomials `F[X][Y]`. The weight of a polynomial

### `wirePolynomials` (2 declarations, 2 files)

- `def Plonk.wirePolynomials` [ArkLib/ProofSystem/Plonk/Encoding/Basic.lean:32](../../../ArkLib/ProofSystem/Plonk/Encoding/Basic.lean#L32) — Three degree-bounded witness columns, obtained by noncomputable interpolation.
- `def Plonk.Computable.wirePolynomials` [ArkLib/ProofSystem/Plonk/Encoding/Computable.lean:36](../../../ArkLib/ProofSystem/Plonk/Encoding/Computable.lean#L36) — Encode the three occurrence columns.

### `wordSlot` (2 declarations, 2 files)

- `def Fri.wordSlot` [ArkLib/ProofSystem/Fri/Rounds.lean:156](../../../ArkLib/ProofSystem/Fri/Rounds.lean#L156) — One committed word `F → F`, queried pointwise.
- `def Whir.wordSlot` [ArkLib/ProofSystem/Whir/Stage/State.lean:78](../../../ArkLib/ProofSystem/Whir/Stage/State.lean#L78) — The oracle slot of a word with `k` row bits over the positions `ι`, queried one column at a time thr

### `aeval_monomialLift_iff` (2 declarations, 2 files)

- `theorem MvPolynomial.aeval_monomialLift_iff` [ArkLib/ToMathlib/RingTheory/Nullstellensatz/CappedBidegreeIncidence.lean:42](../../../ArkLib/ToMathlib/RingTheory/Nullstellensatz/CappedBidegreeIncidence.lean#L42) — (no docstring)
- `theorem MvPolynomial.aeval_monomialLift_iff` [ArkLib/ToMathlib/RingTheory/Nullstellensatz/CappedDegreeIncidence.lean:42](../../../ArkLib/ToMathlib/RingTheory/Nullstellensatz/CappedDegreeIncidence.lean#L42) — (no docstring)

### `block_lt_numBlocks_iff` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.D2SQuery.block_lt_numBlocks_iff` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/HistoryExecution.lean:371](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/HistoryExecution.lean#L371) — (no docstring)
- `theorem Interactive.DuplexSponge.D2SQuery.block_lt_numBlocks_iff` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/RateCache.lean:224](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/RateCache.lean#L224) — (no docstring)

### `boolean_comp` (2 declarations, 2 files)

- `theorem Spartan.boolean_comp` [ArkLib/ProofSystem/Spartan/FirstSumcheck.lean:221](../../../ArkLib/ProofSystem/Spartan/FirstSumcheck.lean#L221) — The grid `![0, 1]` sends a point of the cube to the point with the cast coordinates.
- `theorem Spartan.boolean_comp` [ArkLib/ProofSystem/Spartan/SecondSumcheck.lean:513](../../../ArkLib/ProofSystem/Spartan/SecondSumcheck.lean#L513) — The grid `![0, 1]` sends a point of the cube to the point with the cast coordinates.

### `for` (2 declarations, 2 files)

- `lemma for` [ArkLib/Data/CodingTheory/ListDecodability/Bounds/RandomLinear/BerP.lean:16](../../../ArkLib/Data/CodingTheory/ListDecodability/Bounds/RandomLinear/BerP.lean#L16) — (no docstring)
- `theorem for` [ArkLib/ProofSystem/Whir/Protocol/Overflow.lean:22](../../../ArkLib/ProofSystem/Whir/Protocol/Overflow.lean#L22) — (no docstring)

### `run_lifted_coins` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.D2SQuery.run_lifted_coins` [ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/NativeCollision.lean:103](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/NativeCollision.lean#L103) — (no docstring)
- `theorem Interactive.DuplexSponge.D2SQuery.run_lifted_coins` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/NativeQueryCoupling.lean:70](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/NativeQueryCoupling.lean#L70) — (no docstring)

### `run_sample_reply` (2 declarations, 2 files)

- `theorem Interactive.DuplexSponge.D2SQuery.run_sample_reply` [ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/NativeCollision.lean:117](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/NativeCollision.lean#L117) — (no docstring)
- `theorem Interactive.DuplexSponge.D2SQuery.run_sample_reply` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/NativeQueryCoupling.lean:83](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/NativeQueryCoupling.lean#L83) — (no docstring)

### `search.` (2 declarations, 2 files)

- `instance search.` [ArkLib/Relation/OracleBundle.lean:26](../../../ArkLib/Relation/OracleBundle.lean#L26) — (no docstring)
- `instance search.` [ArkLib/ToMathlib/FieldTheory/Finite/Extension.lean:19](../../../ArkLib/ToMathlib/FieldTheory/Finite/Extension.lean#L19) — (no docstring)

### `two_mul_ncard_cast` (2 declarations, 2 files)

- `theorem MvPolynomial.two_mul_ncard_cast` [ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertCappedBidegree.lean:79](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertCappedBidegree.lean#L79) — For `C ≤ B`, twice the number of capped exponents on `Fin 2` with bounds `(B, C)`, cast to `ℚ`.
- `theorem MvPolynomial.two_mul_ncard_cast` [ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertCappedDegree.lean:74](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertCappedDegree.lean#L74) — For `C ≤ B`, twice the number of capped exponents on `Fin 2` with bounds `(B, C)`, cast to `ℚ`.

## Near-duplicate docstrings (Jaccard ≥ 0.85, 141 cross-file pairs)

Each pair has docstrings sharing a high fraction of (4+-letter) words, in different files. Most are unrelated coincidences in boilerplate; look for pairs where the *concept* matches.

- **1.00** `Binius.BinaryBasefold.FullBinaryBasefold.fullOracleVerifier_knowledgeSoundness_concrete` [ArkLib/ProofSystem/Binius/BinaryBasefold/General.lean:328](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/General.lean#L328) vs `Binius.FRIBinius.RingSwitch.fullVerifier_knowledgeSoundness_concrete` [ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean:292](../../../ArkLib/ProofSystem/Binius/FRIBinius/RingSwitch.lean#L292)
    - a: Ordinary knowledge soundness with the block-size coefficient on the folding term.
    - b: Ordinary knowledge soundness with the block-size coefficient on the folding term.
- **1.00** `Binius.BinaryBasefold.firstOracleInterface_functional` [ArkLib/ProofSystem/Binius/BinaryBasefold/Commitment.lean:185](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Commitment.lean#L185) vs `Binius.BinaryBasefold.Opening.abstractInput_functional` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:170](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L170)
    - a: Unique-radius compatibility determines the committed polynomial.
    - b: Unique-radius compatibility determines the committed polynomial.
- **1.00** `Binius.BinaryBasefold.firstOracleInterface_strictInitialCompatibility_honest` [ArkLib/ProofSystem/Binius/BinaryBasefold/Commitment.lean:192](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Commitment.lean#L192) vs `Binius.BinaryBasefold.Opening.abstractInput_strictInitialCompatibility_honest` [ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean:176](../../../ArkLib/ProofSystem/Binius/BinaryBasefold/Opening.lean#L176)
    - a: Every source has an exact first-oracle encoding in this interface.
    - b: Every source has an exact first-oracle encoding in this interface.
- **1.00** `CoordinateWise.ScalarRound.branch_mem` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:264](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L264) vs `CoordinateWise.SingleRound.branch_mem` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:233](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L233)
    - a: Branch `j`'s transcript is one of the star tree's leaf transcripts.
    - b: Branch `j`'s transcript is one of the star tree's leaf transcripts.
- **1.00** `CoordinateWise.ScalarRound.branch_pre` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:249](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L249) vs `CoordinateWise.SingleRound.branch_pre` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:218](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L218)
    - a: Branch `j`'s transcript carries the shared message `v` at round 0.
    - b: Branch `j`'s transcript carries the shared message `v` at round 0.
- **1.00** `CoordinateWise.ScalarRound.branch_relOut_language` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:361](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L361) vs `CoordinateWise.SingleRound.branch_relOut_language` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:386](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L386)
    - a: Acceptance of the star tree specializes, per branch `j`, to membership of the branch's verifier outp
    - b: Acceptance of the star tree specializes, per branch `j`, to membership of the branch's verifier outp
- **1.00** `CoordinateWise.ScalarRound.chalPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:285](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L285) vs `CoordinateWise.SingleRound.chalPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:256](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L256)
    - a: Index-generic round-1 branch path: descend into sibling `j` of the challenge node.
    - b: Index-generic round-1 branch path: descend into sibling `j` of the challenge node.
- **1.00** `CoordinateWise.ScalarRound.chal_shape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:182](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L182) vs `CoordinateWise.SingleRound.chal_shape` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:147](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L147)
    - a: Shape recovery, level 1: every subtree at round 1 is a `chalNode` over leaves.
    - b: Shape recovery, level 1: every subtree at round 1 is a `chalNode` over leaves.
- **1.00** `CoordinateWise.ScalarRound.eq_leaf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:172](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L172) vs `CoordinateWise.SingleRound.eq_leaf` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:137](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L137)
    - a: Shape recovery, level 2: every subtree at the last round is a leaf.
    - b: Shape recovery, level 2: every subtree at the last round is a leaf.
- **1.00** `CoordinateWise.ScalarRound.lastPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:278](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L278) vs `CoordinateWise.SingleRound.lastPathAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:249](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L249)
    - a: Index-generic: at the last round every tree is a leaf, so its only path is the empty one.
    - b: Index-generic: at the last round every tree is a leaf, so its only path is the empty one.
- **1.00** `CoordinateWise.ScalarRound.readChallenges` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:137](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L137) vs `CoordinateWise.SingleRound.readChallenges` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:102](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L102)
    - a: Read the round-1 sibling-challenge family off a full tree: a two-level peel — the round-0 helper str
    - b: Read the round-1 sibling-challenge family off a full tree: a two-level peel — the round-0 helper str
- **1.00** `CoordinateWise.ScalarRound.readChallenges_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:167](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L167) vs `CoordinateWise.SingleRound.readChallenges_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:132](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L132)
    - a: The round-1 reader computes on the star tree.
    - b: The round-1 reader computes on the star tree.
- **1.00** `CoordinateWise.ScalarRound.readPre_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:162](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L162) vs `CoordinateWise.SingleRound.readPre_tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:127](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L127)
    - a: The round-0 reader computes on the star tree.
    - b: The round-0 reader computes on the star tree.
- **1.00** `CoordinateWise.ScalarRound.topMsgAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:108](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L108) vs `CoordinateWise.SingleRound.topMsgAux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:72](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L72)
    - a: Index-generic round-0 message reader: peel the top `msgNode` of a tree at any index `a` together wit
    - b: Index-generic round-0 message reader: peel the top `msgNode` of a tree at any index `a` together wit
- **1.00** `CoordinateWise.ScalarRound.tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:156](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L156) vs `CoordinateWise.SingleRound.tree2` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:121](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L121)
    - a: The star tree: one message node carrying `v`, one challenge node carrying the sibling family, leaves
    - b: The star tree: one message node carrying `v`, one challenge node carrying the sibling family, leaves
- **1.00** `CoordinateWise.ScalarRound.tree_shape_aux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean:200](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/ScalarRound.lean#L200) vs `CoordinateWise.SingleRound.tree_shape_aux` [ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean:165](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/SingleRound.lean#L165)
    - a: Shape recovery, level 0: every tree at round 0 is a `tree2`.
    - b: Shape recovery, level 0: every tree at round 0 is a `tree2`.
- **1.00** `DuplexSpongeFS.duplex_sponge_fiat_shamir_bytes_perfect_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean:94](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean#L94) vs `DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_bytes_perfect_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean:83](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean#L83)
    - a: Serializing the DSFS payload preserves perfect completeness.
    - b: Serializing the DSFS payload preserves perfect completeness.
- **1.00** `DuplexSpongeFS.duplex_sponge_fiat_shamir_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean:146](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness.lean#L146) vs `DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_completeness` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean:138](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized.lean#L138)
    - a: The serialized salted DSFS argument has the same completeness error bound `ε + min 1 (L² / |U|^C) +
    - b: The serialized salted DSFS argument has the same completeness error bound `ε + min 1 (L² / |U|^C) +
- **1.00** `Fri.Spec.Extractor.profile_eq_charge` [ArkLib/ProofSystem/Fri/Spec/Extraction/Access.lean:124](../../../ArkLib/ProofSystem/Fri/Spec/Extraction/Access.lean#L124) vs `CompPoly.profileArithmetic_eq_charge` [ArkLib/ToCompPoly/Univariate/Primitive.lean:112](../../../ArkLib/ToCompPoly/Univariate/Primitive.lean#L112)
    - a: A profile is the output and the charge of the completed path selected by the handler.
    - b: A profile is the output and the charge of the completed path selected by the handler.
- **1.00** `GeneratorBatch.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/GeneratorBatch.lean:236](../../../ArkLib/ProofSystem/Component/GeneratorBatch.lean#L236) vs `QuotientZeroTest.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/QuotientZeroTest.lean:234](../../../ArkLib/ProofSystem/Component/QuotientZeroTest.lean#L234)
    - a: Existential form of the named fixed-prefix knowledge certificate.
    - b: Existential form of the named fixed-prefix knowledge certificate.
- **1.00** `Interactive.Choreo.eval_check` [ArkLib/Interactive/Choreo/Basic.lean:332](../../../ArkLib/Interactive/Choreo/Basic.lean#L332) vs `Interactive.Choreo.Public.eval_check` [ArkLib/Interactive/Choreo/Public.lean:205](../../../ArkLib/Interactive/Choreo/Public.lean#L205)
    - a: `eval` of a check: the check `⟨name, ok⟩` comes first, followed by the checks of the rest `k`, and t
    - b: `eval` of a check: the check `⟨name, ok⟩` comes first, followed by the checks of the rest `k`, and t
- **1.00** `Interactive.Choreo.isSome_ite_some_none'` [ArkLib/Interactive/Choreo/BindLaws.lean:66](../../../ArkLib/Interactive/Choreo/BindLaws.lean#L66) vs `Interactive.Choreo.isSome_ite_some_none` [ArkLib/Interactive/Choreo/Completeness.lean:158](../../../ArkLib/Interactive/Choreo/Completeness.lean#L158)
    - a: The verdict `if b then some x else none` is present exactly when `b` holds.
    - b: The verdict `if b then some x else none` is present exactly when `b` holds.
- **1.00** `Interactive.Choreo.oracleAccepts_claim` [ArkLib/Interactive/Choreo/Basic.lean:531](../../../ArkLib/Interactive/Choreo/Basic.lean#L531) vs `Interactive.Choreo.Public.oracleAccepts_claim` [ArkLib/Interactive/Choreo/Public.lean:476](../../../ArkLib/Interactive/Choreo/Public.lean#L476)
    - a: **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript `tr`,
    - b: **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript `tr`,
- **1.00** `Interactive.Choreo.oracleVerifier_decisionOn_eq` [ArkLib/Interactive/Choreo/Basic.lean:489](../../../ArkLib/Interactive/Choreo/Basic.lean#L489) vs `Interactive.Choreo.Public.oracleVerifier_decisionOn_eq` [ArkLib/Interactive/Choreo/Public.lean:507](../../../ArkLib/Interactive/Choreo/Public.lean#L507)
    - a: The decision of `oracleVerifier s` on a full transcript (`OracleVerifier.decisionOn`) is the output
    - b: The decision of `oracleVerifier s` on a full transcript (`OracleVerifier.decisionOn`) is the output
- **1.00** `Interactive.Choreo.oracleVerifier_validAcceptance_iff` [ArkLib/Interactive/Choreo/Basic.lean:516](../../../ArkLib/Interactive/Choreo/Basic.lean#L516) vs `Interactive.Choreo.Public.oracleVerifier_validAcceptance_iff` [ArkLib/Interactive/Choreo/Public.lean:533](../../../ArkLib/Interactive/Choreo/Public.lean#L533)
    - a: `oracleVerifier s` accepts a full transcript validly into `outputLanguage` exactly when every check
    - b: `oracleVerifier s` accepts a full transcript validly into `outputLanguage` exactly when every check
- **1.00** `Interactive.DuplexSponge.AbsorbTraceProof.CapacityFresh` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/AbsorbTrace.lean:111](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/AbsorbTrace.lean#L111) vs `DuplexSpongeFS.CapacityBounds.CapacityFresh` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean:132](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean#L132)
    - a: A capacity has not occurred at either endpoint of the preceding trace.
    - b: A capacity has not occurred at either endpoint of the preceding trace.
- **1.00** `Interactive.DuplexSponge.CapacityMonitor.evalDist_repair_subtype` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:55](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L55) vs `OracleComp.UniformRestriction.evalDist_repair_subtype` [ArkLib/Security/PermutationProgramming/UniformRestriction.lean:49](../../../ArkLib/Security/PermutationProgramming/UniformRestriction.lean#L49)
    - a: Keeping a uniform sample when it satisfies `P`, otherwise resampling uniformly on `P`, has exactly t
    - b: Keeping a uniform sample when it satisfies `P`, otherwise resampling uniformly on `P`, has exactly t
- **1.00** `Interactive.DuplexSponge.CapacityMonitor.prEvent_uniformSubtype_le_of_contains_complement` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:83](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L83) vs `OracleComp.UniformRestriction.prEvent_uniformSubtype_le_of_contains_complement` [ArkLib/Security/PermutationProgramming/UniformRestriction.lean:77](../../../ArkLib/Security/PermutationProgramming/UniformRestriction.lean#L77)
    - a: Restricting a uniform sample cannot increase an event containing every rejected value. The repair co
    - b: Restricting a uniform sample cannot increase an event containing every rejected value. The repair co
- **1.00** `Interactive.DuplexSponge.CapacityMonitor.probEvent_uniform_capacity_eq` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:106](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L106) vs `DuplexSpongeFS.CapacityBounds.probEvent_uniform_capacity_eq` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean:63](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Permutation/CapacityBounds.lean#L63)
    - a: Every capacity has the same number of rate realizations under a uniform full-state draw.
    - b: Every capacity has the same number of rate realizations under a uniform full-state draw.
- **1.00** `Interactive.DuplexSponge.CapacityMonitor.repairSubtypeEquiv` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean:42](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/CapacityMonitor.lean#L42) vs `OracleComp.UniformRestriction.repairSubtypeEquiv` [ArkLib/Security/PermutationProgramming/UniformRestriction.lean:37](../../../ArkLib/Security/PermutationProgramming/UniformRestriction.lean#L37)
    - a: Repair a sample outside a predicate using an independent sample satisfying it, retaining information
    - b: Repair a sample outside a predicate using an independent sample satisfying it, retaining information
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.evalDist_uniform_vector_append` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:89](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L89) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.evalDist_uniform_vector_append` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:92](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L92)
    - a: Independently sampled vector pieces concatenate to a uniform vector of the total length.
    - b: Independently sampled vector pieces concatenate to a uniform vector of the total length.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.evalDist_uniform_vector_complete` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:148](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L148) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.evalDist_uniform_vector_complete` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:106](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L106)
    - a: Completing a fresh prefix with fresh padding is uniform jointly with that prefix.
    - b: Completing a fresh prefix with fresh padding is uniform jointly with that prefix.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:211](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L211) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:136](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L136)
    - a: List-valued view of the actual squeeze, avoiding irrelevant output-vector casts.
    - b: List-valued view of the actual squeeze, avoiding irrelevant output-vector casts.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_add` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:230](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L230) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_add` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:156](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L156)
    - a: Splitting a squeeze into consecutive lengths preserves all oracle operations.
    - b: Splitting a squeeze into consecutive lengths preserves all oracle operations.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_full` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:268](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L268) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_full` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:192](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L192)
    - a: A positive squeeze at the exhausted cursor first requests the next full state.
    - b: A positive squeeze at the exhausted cursor first requests the next full state.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_full_short` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:281](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L281) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_full_short` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:205](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L205)
    - a: A short positive squeeze from an exhausted cursor reads a prefix of one fresh state.
    - b: A short positive squeeze from an exhausted cursor reads a prefix of one fresh state.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_succ` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:222](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L222) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_succ` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:147](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L147)
    - a: A positive squeeze is its first operational step followed by the remaining output.
    - b: A positive squeeze is its first operational step followed by the remaining output.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.squeezeList_within_rate` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:241](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L241) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.squeezeList_within_rate` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:167](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L167)
    - a: Reading within a single rate segment makes no forward query.
    - b: Reading within a single rate segment makes no forward query.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.stateEquiv` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:470](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L470) vs `DuplexSpongeFS.CompletenessError.stateEquiv` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean:451](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/Capacity.lean#L451)
    - a: A rate segment and a capacity segment together are exactly one full state.
    - b: A rate segment and a capacity segment together are exactly one full state.
- **1.00** `Interactive.DuplexSponge.ProgrammedSqueeze.uniform_prod` [ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean:57](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/ProgrammedSqueeze.lean#L57) vs `DuplexSpongeFS.CompletenessError.IIDSqueeze.uniform_prod` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean:70](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Completeness/IIDExecution.lean#L70)
    - a: The canonical product sampler draws its two components independently.
    - b: The canonical product sampler draws its two components independently.
- **1.00** `Interactive.DuplexSponge.challengeWordSource_block_run` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/VerifierCoupling.lean:375](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/VerifierCoupling.lean#L375) vs `Interactive.DuplexSponge.challengeWordSource_block_run_bind` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/WordIntertwining.lean:463](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/WordIntertwining.lean#L463)
    - a: A block of the cached word source: the cached or freshly sampled word at the key, read at the key's
    - b: A block of the cached word source: the cached or freshly sampled word at the key, read at the key's
- **1.00** `Interactive.DuplexSponge.sampledLoggedProverRun` [ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/VerifierHop.lean:193](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KeyLemma/VerifierHop.lean#L193) vs `Interactive.DuplexSponge.nativeLoggedProverRun` [ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/NativeExtractionDirect.lean:143](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/NativeExtractionDirect.lean#L143)
    - a: The logged prover execution keeps the exact source log and the original DSFS log.
    - b: The logged prover execution keeps the exact source log and the original DSFS log.
- **1.00** `Interactive.DuplexSponge.simulateQ_toPartialImpl_wordViewProgram` [ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/ExtractionDirect.lean:164](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/KnowledgeSoundness/ExtractionDirect.lean#L164) vs `Interactive.DuplexSponge.completeWith_of_wordViewProgram` [ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/VerifierCoupling.lean:1023](../../../ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/VerifierCoupling.lean#L1023)
    - a: A word view replayed from a cache completes the path with the cached challenges of the proof's salt.
    - b: A word view replayed from a cache completes the path with the cached challenges of the proof's salt.
- **1.00** `Interactive.Legacy.liftOracleExtractor_lowerOracleExtractor` [ArkLib/Interactive/Legacy/OracleKnowledge.lean:127](../../../ArkLib/Interactive/Legacy/OracleKnowledge.lean#L127) vs `Interactive.Legacy.liftExtractor_lowerExtractor` [ArkLib/Interactive/Legacy/Security.lean:435](../../../ArkLib/Interactive/Legacy/Security.lean#L435)
    - a: Lifting the legacy view of an interaction-layer extractor recovers the extractor.
    - b: Lifting the legacy view of an interaction-layer extractor recovers the extractor.
- **1.00** `Interactive.RBRKnowledgeTree.message` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:211](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L211) vs `Interactive.RBRSoundnessTree.message` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:213](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L213)
    - a: Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`).
    - b: Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`).
- **1.00** `Interactive.RBRKnowledgeTree.oracle` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:240](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L240) vs `Interactive.RBRSoundnessTree.oracle` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:237](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L237)
    - a: Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`).
    - b: Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`).
- **1.00** `Interactive.RBRKnowledgeTree.oracleChallenge` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:269](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L269) vs `Interactive.RBRSoundnessTree.oracleChallenge` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:261](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L261)
    - a: Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`).
    - b: Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`).
- **1.00** `Interactive.RBRKnowledgeTree.plainChallenge` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:195](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L195) vs `Interactive.RBRSoundnessTree.plainChallenge` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:198](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L198)
    - a: Challenge node for a plain protocol (`PlainPoly`, `plainRoles`).
    - b: Challenge node for a plain protocol (`PlainPoly`, `plainRoles`).
- **1.00** `Interactive.RBRKnowledgeTree.plainMessage` [ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean:168](../../../ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean#L168) vs `Interactive.RBRSoundnessTree.plainMessage` [ArkLib/Interactive/Security/RoundByRound/Tree.lean:174](../../../ArkLib/Interactive/Security/RoundByRound/Tree.lean#L174)
    - a: Prover message node for a plain protocol (`PlainPoly`, `plainRoles`).
    - b: Prover message node for a plain protocol (`PlainPoly`, `plainRoles`).
- **1.00** `Interactive.Reduction.appendBoundaryRun_evalDistEq_of_stateless` [ArkLib/Interactive/Security/Composition/Completeness.lean:168](../../../ArkLib/Interactive/Security/Composition/Completeness.lean#L168) vs `Interactive.Verifier.boundaryDecidedRun_evalDistEq_of_stateless` [ArkLib/Interactive/Security/Composition/Soundness.lean:839](../../../ArkLib/Interactive/Security/Composition/Soundness.lean#L839)
    - a: With a stateless ambient implementation the prefix decision may be taken at the boundary: the two ex
    - b: With a stateless ambient implementation the prefix decision may be taken at the boundary: the two ex
- **1.00** `Interactive.Verifier.run_mapOutput` [ArkLib/Interactive/LiftContext.lean:135](../../../ArkLib/Interactive/LiftContext.lean#L135) vs `Interactive.OracleVerifier.run_mapOutput` [ArkLib/Interactive/Oracle/LiftContext.lean:293](../../../ArkLib/Interactive/Oracle/LiftContext.lean#L293)
    - a: Running against a prover with a mapped output maps the prover output of the outcome.
    - b: Running against a prover with a mapped output maps the prover output of the outcome.
- **1.00** `InteractiveProtocol.Core.duplexSpongeFiatShamir` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean:292](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean#L292) vs `InteractiveProtocol.Core.duplexSpongeFiatShamirOptimized` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Construction.lean:95](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Construction.lean#L95)
    - a: Compile an interactive protocol to a non-interactive argument with one public salt.
    - b: Compile an interactive protocol to a non-interactive argument with one public salt.
- **1.00** `InteractiveProtocol.Core.duplexSpongeFiatShamirBytes` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean:334](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean#L334) vs `InteractiveProtocol.Core.duplexSpongeFiatShamirBytesOptimized` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Construction.lean:104](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Construction.lean#L104)
    - a: Compile DSFS with a serialized proof using the supplied serializer.
    - b: Compile DSFS with a serialized proof using the supplied serializer.
- **1.00** `InteractiveProtocol.duplexSpongeFiatShamirUniform` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean:367](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Construction.lean#L367) vs `InteractiveProtocol.duplexSpongeFiatShamirUniformOptimized` [ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Construction.lean:114](../../../ArkLib/OracleReduction/NARG/FiatShamir/DuplexSponge/Optimized/Construction.lean#L114)
    - a: Compile an interactive protocol with a uniform private salt. The compiled interface places private c
    - b: Compile an interactive protocol with a uniform private salt. The compiled interface places private c
- **1.00** `MvPolynomial.cappedBidegreeExponents.finite` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean:166](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean#L166) vs `MvPolynomial.cappedDegreeExponents.finite` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean:122](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean#L122)
    - a: The capped exponents form a finite set when `σ` is finite.
    - b: The capped exponents form a finite set when `σ` is finite.
- **1.00** `MvPolynomial.cappedBidegreeExponents_add_subset` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean:131](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean#L131) vs `MvPolynomial.cappedDegreeExponents_add_subset` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean:104](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean#L104)
    - a: The bounds of capped exponents add under addition.
    - b: The bounds of capped exponents add under addition.
- **1.00** `MvPolynomial.monomialMap_cappedBidegreeExponents_surjective` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean:233](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean#L233) vs `MvPolynomial.monomialMap_cappedDegreeExponents_surjective` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean:158](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean#L158)
    - a: For positive `a`, `b` and `c`, the monomial map of the capped exponents is surjective.
    - b: For positive `b` and `c`, the monomial map of the capped exponents is surjective.
- **1.00** `MvPolynomial.restrictCappedBidegree.moduleFinite` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean:238](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean#L238) vs `MvPolynomial.restrictCappedDegree.moduleFinite` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean:163](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean#L163)
    - a: With finitely many variables, the capped polynomials form a finite module.
    - b: With finitely many variables, the capped polynomials form a finite module.
- **1.00** `MvPolynomial.single_mem_cappedBidegreeExponents` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean:123](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedBidegree.lean#L123) vs `MvPolynomial.single_mem_cappedDegreeExponents` [ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean:96](../../../ArkLib/ToMathlib/RingTheory/MvPolynomial/CappedDegree.lean#L96)
    - a: For positive `a`, `b` and `c`, the exponent `Finsupp.single v 1` is a capped exponent.
    - b: For positive `b` and `c`, the exponent `Finsupp.single v 1` is a capped exponent.
- **1.00** `OracleComp.RandomPermutation.inverseAnswer` [ArkLib/Security/PermutationProgramming/Conditioning.lean:141](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L141) vs `OracleComp.PermutationTrace.inverseAnswer` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:63](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L63)
    - a: A fresh inverse answer must be an unused input.
    - b: A fresh inverse answer must be an unused input.
- **1.00** `OracleComp.RandomPermutation.reversedInput` [ArkLib/Security/PermutationProgramming/Conditioning.lean:134](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L134) vs `OracleComp.PermutationTrace.reversedInput` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:56](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L56)
    - a: A fresh inverse query as a fresh forward query to the reversed trace.
    - b: A fresh inverse query as a fresh forward query to the reversed trace.
- **1.00** `OracleComp.RandomPermutation.reversedUnusedEquiv` [ArkLib/Security/PermutationProgramming/Conditioning.lean:123](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L123) vs `OracleComp.PermutationTrace.reversedUnusedEquiv` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:45](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L45)
    - a: The unused output space of the reversed trace is the original unused input space.
    - b: The unused output space of the reversed trace is the original unused input space.
- **1.00** `OracleComp.RandomPermutation.uniformUnusedInputs` [ArkLib/Security/PermutationProgramming/Conditioning.lean:147](../../../ArkLib/Security/PermutationProgramming/Conditioning.lean#L147) vs `OracleComp.PermutationTrace.uniformUnusedInputs` [ArkLib/Security/PermutationProgramming/PermutationTrace.lean:69](../../../ArkLib/Security/PermutationProgramming/PermutationTrace.lean#L69)
    - a: Uniform sampling of the inputs still available to a fresh inverse query.
    - b: Uniform sampling of the inputs still available to a fresh inverse query.
- **1.00** `OracleVerifier.liftContext_soundness` [ArkLib/OracleReduction/LiftContext/OracleReduction.lean:275](../../../ArkLib/OracleReduction/LiftContext/OracleReduction.lean#L275) vs `Verifier.liftContext_soundness` [ArkLib/OracleReduction/LiftContext/Reduction.lean:668](../../../ArkLib/OracleReduction/LiftContext/Reduction.lean#L668)
    - a: Lifting the reduction preserves soundness, assuming the lens satisfies its soundness conditions
    - b: Lifting the reduction preserves soundness, assuming the lens satisfies its soundness conditions
- **1.00** `Plonk.sum_challengeNodesOn_challenge` [ArkLib/ProofSystem/Plonk/Security.lean:333](../../../ArkLib/ProofSystem/Plonk/Security.lean#L333) vs `Spartan.sum_challengeNodesOn_challenge` [ArkLib/ProofSystem/Spartan/Security.lean:155](../../../ArkLib/ProofSystem/Spartan/Security.lean#L155)
    - a: A path through one challenge and no other move meets that challenge once.
    - b: A path through one challenge and no other move meets that challenge once.
- **1.00** `RandomEvaluation.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:145](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L145) vs `RandomQuery.oracleVerifier_rbrKnowledgeSoundness` [ArkLib/ProofSystem/Component/RandomQuery.lean:211](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L211)
    - a: Fixed-prefix round-by-round knowledge soundness, with error `d / |F|`.
    - b: Fixed-prefix round-by-round knowledge soundness with error `ε`.
- **1.00** `RandomEvaluation.rbrExtractor` [ArkLib/ProofSystem/Component/RandomEvaluation.lean:66](../../../ArkLib/ProofSystem/Component/RandomEvaluation.lean#L66) vs `RandomQuery.rbrExtractor` [ArkLib/ProofSystem/Component/RandomQuery.lean:120](../../../ArkLib/ProofSystem/Component/RandomQuery.lean#L120)
    - a: The round-by-round extractor retains the unique witness.
    - b: The round-by-round extractor retains the unique witness.
- **1.00** `Reduction.append_completeness_of_prover_factorization` [ArkLib/OracleReduction/Composition/Sequential/Append/Completeness.lean:98](../../../ArkLib/OracleReduction/Composition/Sequential/Append/Completeness.lean#L98) vs `Reduction.append_completeness_of_guarded_prover_factorization` [ArkLib/OracleReduction/Composition/Sequential/GuardedCompleteness.lean:116](../../../ArkLib/OracleReduction/Composition/Sequential/GuardedCompleteness.lean#L116)
    - a: Quantitative completeness from equality of simulated prover programs at every input and initial shar
    - b: Quantitative completeness from equality of simulated prover programs at every input and initial shar
- **1.00** `ReedMuller.IsLossWitness` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean:218](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean#L218) vs `ReedSolomon.IsLossWitness` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean:148](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean#L148)
    - a: `P = F₀ + L G₀`, with at most `s` points of agreement loss.
    - b: `P = F₀ + L G₀`, with at most `s` points of agreement loss.
- **1.00** `ReedMuller.mem_affinePersistenceSet` [ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean:71](../../../ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean#L71) vs `ReedSolomon.mem_affinePersistenceSet` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean:77](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean#L77)
    - a: A persistence point is a candidate agreement where `L_σ` is nonzero and `H = L_σ g`.
    - b: A persistence point is a candidate agreement where `L` is nonzero and `H = L g`.
- **1.00** `ReedSolomon.FirstOrder.Squarefree.singularCurveEquation_ne_zero` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FirstOrder/Squarefree/RetainedTail.lean:468](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FirstOrder/Squarefree/RetainedTail.lean#L468) vs `ReedSolomon.FirstOrder.Squarefree.singularEquation_ne_zero` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FirstOrder/Squarefree/TailBound.lean:612](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FirstOrder/Squarefree/TailBound.lean#L612)
    - a: The singular equation is nonzero when the derivative resultant is protected by the characteristic bo
    - b: The singular equation is nonzero when the derivative resultant is protected by the characteristic bo
- **1.00** `ReedSolomon.exists_mathematicalUniformRatePartition_baseCurve_exactPowerAgreement` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Capacity/MathematicalUniformRate.lean:93](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Capacity/MathematicalUniformRate.lean#L93) vs `ReedSolomon.exists_uniformRatePartition_baseCurve_exactPowerAgreement` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Capacity/UniformRate.lean:85](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Capacity/UniformRate.lean#L85)
    - a: The extension-field curve bound descends to challenges and candidates over the base field.
    - b: The extension-field curve bound descends to challenges and candidates over the base field.
- **1.00** `ReedSolomon.frobeniusRetainedPairFamily` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FrobeniusRetainedFamily.lean:44](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FrobeniusRetainedFamily.lean#L44) vs `ReedSolomon.frobeniusRetainedPowerTupleFamily` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedFrobeniusFamily.lean:46](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedFrobeniusFamily.lean#L46)
    - a: The sample interpolants that satisfy the Frobenius graph identities.
    - b: The sample interpolants that satisfy the Frobenius graph identities.
- **1.00** `ReedSolomon.interleavedEqualDegreeAgreementLoss` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean:101](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean#L101) vs `ReedSolomon.interleavedAgreementLoss` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interleaved.lean:89](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interleaved.lean#L89)
    - a: The shared agreement points of `P` where some row of `F₀` or `G₀` fails its received word.
    - b: The shared agreement points of `P` where some row of `F₀` or `G₀` fails its received word.
- **1.00** `ReedSolomon.interleavedEqualDegreeAgreementSet` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean:88](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean#L88) vs `ReedSolomon.interleavedAgreementSet` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interleaved.lean:76](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interleaved.lean#L76)
    - a: The points where every row `P r` agrees with `g r + (α + β x)(f r + θ g r)`.
    - b: The points where every row `P r` agrees with `f r + (α + β x) g r`.
- **1.00** `ReedSolomon.mem_frobeniusRetainedPairFamily_iff` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FrobeniusRetainedFamily.lean:53](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/FrobeniusRetainedFamily.lean#L53) vs `ReedSolomon.mem_frobeniusRetainedPowerTupleFamily_iff` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedFrobeniusFamily.lean:56](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/PowerBatchedFrobeniusFamily.lean#L56)
    - a: Membership in the retained family is equivalent to Frobenius admissibility.
    - b: Membership in the retained family is equivalent to Frobenius admissibility.
- **1.00** `ReedSolomon.mem_interleavedEqualDegreeAgreementLoss` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean:108](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean#L108) vs `ReedSolomon.mem_interleavedAgreementLoss` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interleaved.lean:96](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interleaved.lean#L96)
    - a: An agreeing position is lost if either witness differs from its received word in any row.
    - b: An agreeing position is lost if either witness differs from its received word in any row.
- **1.00** `ReedSolomon.prob_isEqualDegreeExceptional_eq` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegreeSampling.lean:48](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegreeSampling.lean#L48) vs `ReedSolomon.prob_isLinearClaimExceptional_eq` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsSampling.lean:48](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsSampling.lean#L48)
    - a: The uniform exceptional-event probability equals the fraction of exceptional triples.
    - b: The uniform exceptional-event probability equals the fraction of exceptional triples.
- **1.00** `ReedSolomon.prob_isInterleavedEqualDegreeExceptional_eq` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingSampling.lean:58](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingSampling.lean#L58) vs `ReedSolomon.prob_isInterleavedAffineExceptional_eq` [ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/InterleavedSampling.lean:49](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/InterleavedSampling.lean#L49)
    - a: The uniform exceptional-event probability equals the fraction of exceptional challenges.
    - b: The uniform exceptional-event probability equals the fraction of exceptional challenges.
- **1.00** `RingSwitching.Packing.Head.proverForOracles` [ArkLib/ProofSystem/RingSwitching/Packing/Head.lean:147](../../../ArkLib/ProofSystem/RingSwitching/Packing/Head.lean#L147) vs `RingSwitching.Packing.ProductSumcheck.Round.proverForOracles` [ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean:62](../../../ArkLib/ProofSystem/RingSwitching/Packing/ProductSumcheck/Round.lean#L62)
    - a: The honest round algorithm depends only on the oracle family, independently of compatibility.
    - b: The honest round algorithm depends only on the oracle family, independently of compatibility.

