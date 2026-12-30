/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.FiatShamir
public import ArkLib.Interactive.Choreo.KnowledgeToPlain
public import ArkLib.Interactive.FiatShamir.MeasuredKnowledgeSoundness
public import ArkLib.Interactive.Security.StateRestoration.MeasuredOfRoundByRound

/-!
# Named and measured extractors for the plain verifier of an oracle verifier

`Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness` and
`Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness` (`Choreo/FiatShamir`) show that
the plain verifier `V.toPlain` of an oracle verifier `V` is state-restoration and Fiat–Shamir
knowledge sound with some extractor and the error `(Q + k) * e`. This module names the extractor,
proves the sharp error of `StateRestoration/OfRoundByRound` for it, and bounds its cost.

Let `K` be a knowledge state function of `V` that is locally bounded with the uniform sampler of
`p` and the node errors `errorAt`, and whose extraction along every oracle transcript returns
`some` of a leaf map. The extractor `K.plainSRExtractor decode` decodes the output witness with
`decode` and runs the extraction of `K` on the oracle transcript of the completed plain view. At
query budget `Q` it makes `V.toPlain` state-restoration knowledge sound with error

```text
Q * (⨆ c, errorAt c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c
```

(`Choreo.toPlain_srKnowledgeSoundnessWithExtractor`). Its Fiat–Shamir form makes the compiled
verifier knowledge sound with the same error
(`Choreo.toPlain_fiatShamir_knowledgeSoundnessWithExtractor`). The proof applies the theorem for
plain verifiers to the plain state function `K.toPlain` (`Choreo/KnowledgeToPlain`), whose
completed-view extractor is `K.plainSRExtractor decode`
(`KnowledgeStateFunction.toPlain_srExtractor`). That theorem gives the same expression on
`p.toPlain` with the errors of the erased nodes, which is at most the expression above
(`OracleProtocolSpec.toPlain_srError_le`).

For a measured state function `M`, the program `M.plainSRProgram decodeProgram` runs
`decodeProgram` and then the stage programs of `M` along the oracle transcript. The measured forms
`Choreo.toPlain_srKnowledgeSoundnessWithResources` and
`Choreo.toPlain_fiatShamir_knowledgeSoundnessWithResources` bound its cost as
`StateRestoration/MeasuredOfRoundByRound` and `FiatShamir/MeasuredKnowledgeSoundness` do for plain
verifiers. The number of moves and the number of challenges are counted on `p`.

The local error bound belongs to the certified state function `K`. The measured implementation
`M` may group the same work into different stages. The transfer uses `M.extractAlong =
K.extractAlong` only to identify the completed extractor. Take `K := M.toKnowledgeStateFunction`
and `agree := rfl` when one function has both certificates.

The security theorems use an empty ambient oracle. The Fiat–Shamir transfer uses keyed challenges
and counts every keyed query. Its budget charges one `readCost` per log lookup. The cost of
searching for an entry and converting a transcript lies outside this accounting.

FRI can use the transfer with `Fri.friMeasuredKnowledgeStateFunction`. An application must
identify its leaf map on every transcript, supply a compatible decoder and prove the resource
bounds for the measured conclusions.

## Main definitions

* `KnowledgeStateFunction.plainSRExtractor`: the completed-view extractor of a knowledge state
  function of an oracle protocol, on the plain protocol.
* `MeasuredKnowledgeStateFunction.plainSRBudgetedProgram` and
  `MeasuredKnowledgeStateFunction.plainSRProgram`: its program for a measured state function.

## Main statements

* `OracleProtocolSpec.toPlain_srError_le`: the plain error is at most the oracle error.
* `OracleProtocolSpec.srError_le_uniform`: the oracle error is at most `(Q + k) * e`.
* `KnowledgeStateFunction.toPlain_srExtractor`: the completed-view extractor of `K.toPlain` is
  `K.plainSRExtractor`.
* `MeasuredKnowledgeStateFunction.plainSRExtractor_realizedBy` and
  `MeasuredKnowledgeStateFunction.plainSRProgram_costAtMost`: the extractor returns the run of its
  program, and the program costs at most the decoding bound plus the stage bounds.
* `Choreo.toPlain_srKnowledgeSoundnessWithExtractor`,
  `Choreo.toPlain_fiatShamir_knowledgeSoundnessWithExtractor`: state-restoration and Fiat–Shamir
  knowledge soundness of the plain verifier with the named extractor and the error above.
* `Choreo.toPlain_srKnowledgeSoundnessWithResources`,
  `Choreo.toPlain_fiatShamir_knowledgeSoundnessWithResources`: the same with the cost of the
  extractor.

## Implementation notes

* **Total extraction.** `K.toPlain` is a bad-event state function, whose extraction always
  succeeds. The theorems therefore ask that the extraction of `K` return `some` of a leaf map
  along every oracle transcript (`hleaf`).
* **No `world` in the extractor.** The extractor and its program depend on `K` and `decode` only.
  The world enters the proof through the valid outputs of the plain state function.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp OracleSpec Interaction.TwoParty.Lens
open scoped ENNReal

/-! ### The error on the plain protocol -/

namespace OracleProtocolSpec

/-- **The plain error is at most the oracle error.** With the error of the erased node at each
challenge node of `p.toPlain`, the state-restoration error of `p.toPlain` at query budget `Q` is
at most that of `p` with the errors `ε`. A path of `p.toPlain` has the same sum of errors as the
path of `p` it comes from (`sum_challengeNodesOn_pathOfPlain`). -/
theorem toPlain_srError_le (p : OracleProtocolSpec) (ε : ChallengeNode oracleRoles p → ℝ≥0∞)
    (Q : ℕ) :
    Q * (⨆ c : ChallengeNode plainRoles p.toPlain, ε c.erase) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p.toPlain path, ε c.erase ≤
      Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c :=
  add_le_add (mul_le_mul_right
    (iSup_le fun c : ChallengeNode plainRoles p.toPlain => le_iSup ε c.erase) _)
    (iSup_le fun path => (p.sum_challengeNodesOn_pathOfPlain path ε).le.trans
      (le_iSup (fun path => ∑ c ∈ challengeNodesOn oracleRoles p path, ε c)
        (p.pathOfPlain path)))

/-- **The oracle error is at most `(Q + k) * e`** when every node error is at most `e` and every
path of `p` meets at most `k` challenges. -/
theorem srError_le_uniform (p : OracleProtocolSpec) {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    {e : ℝ≥0∞} {k : ℕ} (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) (Q : ℕ) :
    Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c ≤
      (Q + k : ℕ) * e :=
  Interactive.srError_le_uniform (Q := Q) hε hcount

end OracleProtocolSpec

/-! ### The completed-view extractor on the plain protocol -/

variable {ι : Type} {ambient : OracleSpec ι} {X Wit : Type} {p : OracleProtocolSpec}
  {W : X → OracleTranscript p → Type} {relIn : X → Wit → Prop}
  {validOutput : (x : X) → (tr : OracleTranscript p) → W x tr → Prop}
  {WitOut : X → Path p.toPlain → Type}

namespace KnowledgeStateFunction

/-- **The completed-view extractor of `K` on the plain protocol.** It converts the output witness
along the path equation of the completed plain view, decodes it with `decode`, and runs the
extraction of `K` on the oracle transcript of the view. It returns `none` if decoding or
extraction fails. It uses neither the world nor either query log. -/
def plainSRExtractor
    (K : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit) relIn validOutput)
    (decode : ∀ x (tr : Transcript p.toPlain), WitOut x tr.path →
      Option (W x (p.ofPlainTranscript tr))) :
    SRExtractor ambient X p.toPlain Wit WitOut where
  extract x _ view out _ _ := OptionT.mk (pure ((decode x view.val
    (cast (congrArg (WitOut x) view.property.symm) out)).bind
      (K.extractAlong x (p.ofPlainTranscript view.val))))

/-- The completed-view extractor of `K` returns, without queries, the decoded output witness
extracted along the oracle transcript of the view. -/
theorem run_plainSRExtractor
    (K : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit) relIn validOutput)
    (decode : ∀ x (tr : Transcript p.toPlain), WitOut x tr.path →
      Option (W x (p.ofPlainTranscript tr)))
    (x : X) (path : Path p.toPlain) (view : TranscriptAt plainRoles p.toPlain path)
    (out : WitOut x path) (proverLog : QueryLog (ambient + keyedChallengeSpec X p.toPlain))
    (verifierLog : QueryLog ambient) :
    ((K.plainSRExtractor decode).extract x path view out proverLog verifierLog).run =
      pure ((decode x view.val (cast (congrArg (WitOut x) view.property.symm) out)).bind
        (K.extractAlong x (p.ofPlainTranscript view.val))) :=
  rfl

/-- **The completed-view extractor of the plain state function is `K.plainSRExtractor`.** The plain
state function `K.toPlain` extracts as `K` does on the oracle transcript (`extractAlong_toPlain`).
Thus its completed-view extractor (`KnowledgeStateFunction.srExtractor`) is the completed-view
extractor of `K` on the plain protocol. -/
theorem toPlain_srExtractor
    (K : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit) relIn validOutput)
    (leaf : (x : X) → (tr : OracleTranscript p) → W x tr → Wit)
    (hleaf : ∀ x tr w, K.extractAlong x tr w = some (leaf x tr w))
    (validPlain : (x : X) → (tr : Transcript p.toPlain) → W x (p.ofPlainTranscript tr) → Prop)
    (hvalid : ∀ x tr w, validPlain x tr w → validOutput x (p.ofPlainTranscript tr) w)
    (decode : ∀ x (tr : Transcript p.toPlain), WitOut x tr.path →
      Option (W x (p.ofPlainTranscript tr))) :
    (K.toPlain leaf hleaf validPlain hvalid).srExtractor (ambient := ambient) decode =
      K.plainSRExtractor decode := by
  have h : (K.toPlain leaf hleaf validPlain hvalid).extractAlong =
      fun x tr => K.extractAlong x (p.ofPlainTranscript tr) :=
    funext fun x => funext fun tr => funext fun w =>
      K.extractAlong_toPlain leaf hleaf validPlain hvalid x tr w
  unfold KnowledgeStateFunction.srExtractor plainSRExtractor
  rw [h]

end KnowledgeStateFunction

/-! ### The program of the extractor -/

namespace MeasuredKnowledgeStateFunction

variable {Kind : Type} [Finite Kind]
  {decode : ∀ x (tr : Transcript p.toPlain), WitOut x tr.path →
    Option (W x (p.ofPlainTranscript tr))}

/-- The budgeted program of the completed-view extractor of `M` on the plain protocol, at the
statement `x`, path `path` and view `view`. It converts the output witness along the path equation
of `view`, runs `decodeProgram x view.1`, and then the stage programs of `M` along the oracle
transcript of `view.1`. It returns `none` without running the stage programs if decoding fails.
Both logs are ignored. -/
def plainSRBudgetedProgram
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X W (fun _ => Wit) relIn validOutput)
    (decodeProgram : ∀ x tr, BudgetedProgram (decode x tr) (Kind → ℕ)) (x : X)
    (path : Path p.toPlain) (view : TranscriptAt plainRoles p.toPlain path) :
    BudgetedProgram (fun y : SRExtractor.ProgramInput ambient X p.toPlain WitOut x path =>
      (decode x view.val (cast (congrArg (WitOut x) view.property.symm) y.1)).bind
        (M.extractAlong x (p.ofPlainTranscript view.val))) (Kind → ℕ) :=
  (((M.stages.programAlong x (p.ofPlainTranscript view.val)).optionBind
    fun _ => Nat.zero_le _).comp (decodeProgram x view.val)).contramap
    fun y : SRExtractor.ProgramInput ambient X p.toPlain WitOut x path =>
      cast (congrArg (WitOut x) view.property.symm) y.1

/-- The program of the completed-view extractor of `M` on the plain protocol
(`plainSRBudgetedProgram`). -/
def plainSRProgram
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X W (fun _ => Wit) relIn validOutput)
    (decodeProgram : ∀ x tr, BudgetedProgram (decode x tr) (Kind → ℕ)) :
    SRExtractor.Program ambient X p.toPlain Wit WitOut (Kind → ℕ) :=
  fun x path view => (M.plainSRBudgetedProgram decodeProgram x path view).program

/-- The completed-view extractor of `M` on the plain protocol returns the run of its program
`M.plainSRProgram decodeProgram`. -/
theorem plainSRExtractor_realizedBy
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X W (fun _ => Wit) relIn validOutput)
    (decodeProgram : ∀ x tr, BudgetedProgram (decode x tr) (Kind → ℕ)) :
    (M.plainSRExtractor (ambient := ambient) decode).RealizedBy
      (M.plainSRProgram decodeProgram) :=
  fun x path view out proverLog verifierLog =>
    congrArg pure ((M.plainSRBudgetedProgram decodeProgram x path view).realizes
      (out, proverLog, verifierLog))

/-- Under stage bounds, a decoding bound uniform over transcripts and a bound on the number of
moves of every oracle transcript, every completed path of the program costs at most the decoding
bound plus the leaf bound, the step bound once per move and the root bound. -/
theorem plainSRProgram_costAtMost
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X W (fun _ => Wit) relIn validOutput)
    (decodeProgram : ∀ x tr, BudgetedProgram (decode x tr) (Kind → ℕ))
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    {decodeBound : X → Kind → ℕ}
    (hdecode : ∀ x tr, (decodeProgram x tr).budget ≤ decodeBound x) {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript p, (completeSpine oracleRoles tr).length ≤ moves)
    (x : X) (path : Path p.toPlain) (view : TranscriptAt plainRoles p.toPlain path) :
    (M.plainSRProgram (ambient := ambient) decodeProgram x path view).CostAtMost
      (decodeBound x + (leafBound + moves • stepBound + rootBound)) :=
  (M.plainSRBudgetedProgram decodeProgram x path view).costAtMost.mono
    (add_le_add (hdecode x view.val)
      ((M.stages.programAlong_budget_le budget x (p.ofPlainTranscript view.val)).trans
        (add_le_add
          (add_le_add le_rfl (nsmul_le_nsmul_left (fun _ => Nat.zero_le _) (hmoves _)))
          le_rfl)))

end MeasuredKnowledgeStateFunction

/-! ### State restoration and Fiat–Shamir with the named extractor -/

namespace Choreo

variable {p : OracleProtocolSpec} [HasUniformChallenges p]
  [∀ c, SampleableType (challengeSpec plainRoles p.toPlain c)]
  [DecidableEq (ChallengeNode plainRoles p.toPlain)]
  {StmtIn StmtOut : Type} {In Out : OracleBundle} [DecidableEq (StmtIn × In.Data)]
  {WitIn DecodedWit : Type} {W : (StmtIn × In.Data) → OracleTranscript p → Type}
  {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × DecodedWit)}
  {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) →
    OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
  {errorAt : ChallengeNode oracleRoles p → ℝ≥0∞}
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((StmtIn × In.Data) × ChallengeNode plainRoles p.toPlain)) → Prop}
  [DecidablePred counts]

/-- **State-restoration knowledge soundness of the plain verifier with a named extractor.** Let
`K` be a knowledge state function of the oracle verifier `V` of `p`, locally bounded with the
uniform sampler of `p` and the node errors `errorAt`, whose extraction returns `some` of the leaf
map `leaf` along every oracle transcript. Let `decode` turn every valid decoded output witness of
an accepted output into an output witness of `relOut` at the oracle transcript (`hrel`).

Then the extractor `K.plainSRExtractor decode` makes the plain verifier `V.toPlain`
state-restoration knowledge sound over `world` at query budget `Q`, with error `Q` times the
largest node error plus the largest sum of node errors along a path of `p`. All keyed challenge
queries must count toward the budget. -/
theorem toPlain_srKnowledgeSoundnessWithExtractor
    {Payload WitOut : (StmtIn × In.Data) → Path p.toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) (StmtIn × In.Data) p.toPlain Payload
      (OracleVerifier.Output StmtOut Out) → Option (OracleVerifier.Output StmtOut Out)}
    {witness : ∀ stmt path, TranscriptAt plainRoles p.toPlain path →
      OracleVerifier.Output StmtOut Out → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, OracleVerifier.Output StmtOut Out → DecodedWit →
      WitOut stmt path}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (K : KnowledgeStateFunction oracleRoles p (StmtIn × In.Data) W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr w => V.validAcceptance stmt tr {out | relOut stmt tr out w}))
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) → W stmt tr → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    (decode : ∀ stmt (tr : Transcript p.toPlain), WitOut stmt tr.path →
      Option (W stmt (p.ofPlainTranscript tr)))
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt (p.ofPlainTranscript tr) {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (p.ofPlainTranscript tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    V.toPlain.srKnowledgeSoundnessWithExtractor (Out := Payload) world counts inputRelation
      outputRelation statement witness readWitness (K.plainSRExtractor decode) Q
      (Q * (⨆ c, errorAt c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c) := by
  rw [← K.toPlain_srExtractor leaf hleaf
    (fun stmt tr w => V.toPlain.validAcceptance world.impl stmt tr
      (Set.ofPred fun t => relOut stmt (p.ofPlainTranscript tr) t w))
    (fun stmt tr w h =>
      (OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript V world.impl stmt tr _).mp h)
    decode]
  refine V.toPlain.srKnowledgeSoundnessWithExtractor_mono world counts ?_ le_rfl
    (p.toPlain_srError_le errorAt Q)
  exact Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness
    (relOut := fun stmt tr t w => relOut stmt (p.ofPlainTranscript tr) t w) _
    (KnowledgeStateFunction.locallyBounded_of_prEvent_eq _
      (fun c event => (prEvent_challengeQueryImpl_toPlain p c event).symm)
      (K.locallyBounded_toPlain leaf hleaf _ _ bounded))
    decode
    (fun stmt tr t w hacc hw => hrel stmt tr t w
      ((OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript V _ stmt tr _).mp hacc) hw)
    hcounts Q

/-- **Fiat–Shamir knowledge soundness of the plain verifier with a named extractor.** Under the
premises of `toPlain_srKnowledgeSoundnessWithExtractor` for the output witnesses that `D` decodes,
the extractor `(K.plainSRExtractor decode).toNARG` makes the Fiat–Shamir transform of `V.toPlain`
knowledge sound at query budget `Q` with the same error. -/
theorem toPlain_fiatShamir_knowledgeSoundnessWithExtractor
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path p.toPlain)) → Type}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : StmtIn × In.Data → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path p.toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (OracleVerifier.Output StmtOut Out) DecodedWit)
    (K : KnowledgeStateFunction oracleRoles p (StmtIn × In.Data) W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr w => V.validAcceptance stmt tr {out | relOut stmt tr out w}))
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) → W stmt tr → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    (decode : ∀ stmt (tr : Transcript p.toPlain), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (p.ofPlainTranscript tr)))
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt (p.ofPlainTranscript tr) {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (p.ofPlainTranscript tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWithExtractor V.toPlain.fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation Q D
      (K.plainSRExtractor (WitOut := fun _ path => WitOut ⟨path, ()⟩) decode).toNARG
      (Q * (⨆ c, errorAt c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c) := by
  apply (V.toPlain.fiatShamir_knowledgeSoundness_iff_sr world counts Q inputRelation D _ _).mpr
  rw [SRExtractor.toSR_toNARG]
  exact toPlain_srKnowledgeSoundnessWithExtractor (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) (readWitness := FiatShamir.srReadOut D) V world K bounded
    leaf hleaf decode hrel hcounts Q

/-- **Measured state-restoration knowledge soundness of the plain verifier.** Under the premises of
`toPlain_srKnowledgeSoundnessWithExtractor` for `K`, let `M` agree with `K` on completed extraction
and have stage budgets at most `rootBound`, `stepBound` and `leafBound`. Let `decodeProgram` compute
`decode` within `decodeBound stmt` on every transcript, and let every oracle transcript have at most
`moves` moves. Then the extractor `K.plainSRExtractor decode` has the error of
`toPlain_srKnowledgeSoundnessWithExtractor` at every query budget. It returns the run of
`M.plainSRProgram decodeProgram`, and every completed path of that program costs at most
`decodeBound stmt + (leafBound + moves • stepBound + rootBound)`. -/
theorem toPlain_srKnowledgeSoundnessWithResources {Kind : Type} [Finite Kind]
    {Payload WitOut : (StmtIn × In.Data) → Path p.toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) (StmtIn × In.Data) p.toPlain Payload
      (OracleVerifier.Output StmtOut Out) → Option (OracleVerifier.Output StmtOut Out)}
    {witness : ∀ stmt path, TranscriptAt plainRoles p.toPlain path →
      OracleVerifier.Output StmtOut Out → Payload stmt path → Option DecodedWit}
    {readWitness : ∀ stmt path, OracleVerifier.Output StmtOut Out → DecodedWit →
      WitOut stmt path}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (K : KnowledgeStateFunction oracleRoles p (StmtIn × In.Data) W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr w => V.validAcceptance stmt tr {out | relOut stmt tr out w}))
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p (StmtIn × In.Data) W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr w => V.validAcceptance stmt tr {out | relOut stmt tr out w}))
    (agree : M.extractAlong = K.extractAlong)
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) → W stmt tr → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (decode : ∀ stmt (tr : Transcript p.toPlain), WitOut stmt tr.path →
      Option (W stmt (p.ofPlainTranscript tr)))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    {decodeBound : StmtIn × In.Data → Kind → ℕ}
    (hdecode : ∀ stmt tr, (decodeProgram stmt tr).budget ≤ decodeBound stmt) {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript p, (completeSpine oracleRoles tr).length ≤ moves)
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt (p.ofPlainTranscript tr) {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧
        relOut stmt (p.ofPlainTranscript tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.toPlain.srKnowledgeSoundnessWithResources (Out := Payload) world counts inputRelation
      outputRelation statement witness readWitness (K.plainSRExtractor decode)
      (fun Q => Q * (⨆ c, errorAt c) +
        ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c)
      (M.plainSRProgram decodeProgram)
      (fun _ stmt => decodeBound stmt + (leafBound + moves • stepBound + rootBound)) :=
  ⟨fun Q => toPlain_srKnowledgeSoundnessWithExtractor V world K bounded leaf hleaf
      decode hrel hcounts Q,
    by
      have same : K.plainSRExtractor (ambient := ([]ₒ : OracleSpec PEmpty.{1})) decode =
          M.plainSRExtractor decode := by
        unfold KnowledgeStateFunction.plainSRExtractor
        rw [agree]
      rw [same]
      exact M.plainSRExtractor_realizedBy decodeProgram,
    fun stmt path view => (M.plainSRProgram_costAtMost decodeProgram budget hdecode hmoves stmt
      path view).costWithin _⟩

/-- **Measured Fiat–Shamir knowledge soundness of the plain verifier.** Under the premises of
`toPlain_srKnowledgeSoundnessWithResources` for the output witnesses that `D` decodes, and if every
path of `p` meets at most `k` challenges, the extractor `(K.plainSRExtractor decode).toNARG` makes
the Fiat–Shamir transform of `V.toPlain` knowledge sound with the same error at every query
budget. It returns the run of `FiatShamir.extractorProgram readCost (M.plainSRProgram
decodeProgram)`, and every completed path of that program costs at most

```text
k • readCost + (decodeBound stmt + (leafBound + moves • stepBound + rootBound)).
```

The first term reads the `k` or fewer challenge entries from the verifier's log. -/
theorem toPlain_fiatShamir_knowledgeSoundnessWithResources {Kind : Type} [Finite Kind]
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path p.toPlain)) → Type}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : StmtIn × In.Data → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path p.toPlain))
      (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (OracleVerifier.Output StmtOut Out) DecodedWit)
    (K : KnowledgeStateFunction oracleRoles p (StmtIn × In.Data) W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr w => V.validAcceptance stmt tr {out | relOut stmt tr out w}))
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p (StmtIn × In.Data) W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr w => V.validAcceptance stmt tr {out | relOut stmt tr out w}))
    (agree : M.extractAlong = K.extractAlong)
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) → W stmt tr → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (decode : ∀ stmt (tr : Transcript p.toPlain), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (p.ofPlainTranscript tr)))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    {decodeBound : StmtIn × In.Data → Kind → ℕ}
    (hdecode : ∀ stmt tr, (decodeProgram stmt tr).budget ≤ decodeBound stmt) {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript p, (completeSpine oracleRoles tr).length ≤ moves)
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt (p.ofPlainTranscript tr) {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (p.ofPlainTranscript tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) {k : ℕ}
    (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) (readCost : Kind → ℕ) :
    NARG.Verifier.knowledgeSoundnessWithResources V.toPlain.fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation D
      (K.plainSRExtractor (WitOut := fun _ path => WitOut ⟨path, ()⟩) decode).toNARG
      (fun Q => Q * (⨆ c, errorAt c) +
        ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c)
      (FiatShamir.extractorProgram readCost
        (M.plainSRProgram (WitOut := fun _ path => WitOut ⟨path, ()⟩) decodeProgram))
      (fun _ stmt => k • readCost +
        (decodeBound stmt + (leafBound + moves • stepBound + rootBound))) :=
  V.toPlain.fiatShamir_knowledgeSoundnessWithResources_of_sr world counts inputRelation D
    (toPlain_srKnowledgeSoundnessWithResources (statement := FiatShamir.srClaim D)
      (witness := FiatShamir.srWitness D) (readWitness := FiatShamir.srReadOut D)
      V world K M agree bounded leaf hleaf budget decode decodeProgram hdecode hmoves hrel hcounts)
    (fun _ => monotone_const) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain p path).trans_le (hcount _)

end Choreo

end Interactive
