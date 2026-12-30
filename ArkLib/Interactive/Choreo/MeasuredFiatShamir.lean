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
`some` of a leaf map. The game and `K` use the same sets of statement–witness pairs. The extractor
`K.plainSRExtractor` runs backwards from the output witness along the oracle transcript of the
completed plain view. At query budget `Q` it makes `V.toPlain` state-restoration knowledge sound
with error

```text
Q * (⨆ c, errorAt c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c
```

(`Choreo.toPlain_srKnowledgeSoundnessWithExtractor`). Its Fiat–Shamir form makes the compiled
verifier knowledge sound with the same error
(`Choreo.toPlain_fiatShamir_knowledgeSoundnessWithExtractor`). The proof applies the theorem for
plain verifiers to the plain state function `K.toPlain` (`Choreo/KnowledgeToPlain`), whose
completed-view extractor is `K.plainSRExtractor`
(`KnowledgeStateFunction.toPlain_srExtractor`). That theorem gives the same expression on
`p.toPlain` with the errors of the erased nodes, which is at most the expression above
(`OracleProtocolSpec.toPlain_srError_le`).

For a measured state function `M`, the program `M.plainSRProgram` runs the stage programs of
`M` along the oracle transcript. The measured forms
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
identify its leaf map on every transcript and prove the resource bounds for the measured
conclusions.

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
  program, and the stage bounds limit the cost of every execution path.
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
* **No `world` in the extractor.** The extractor depends only on `K` and the program only on `M`.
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
  srError_comap_le Q ε (fun c => c.erase) p.pathOfPlain
    fun path => (p.sum_challengeNodesOn_pathOfPlain path ε).le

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
  {DecodedWit : Type} {relIn : X → Wit → Prop}
  {validOutput : X → OracleTranscript p → DecodedWit → Prop}

namespace KnowledgeStateFunction

/-- The completed-view extractor runs `K` backwards from the output witness along the oracle
transcript of the completed plain view. It returns `none` if extraction fails. It uses neither
the world nor either query log. -/
def plainSRExtractor
    (K : KnowledgeStateFunction oracleRoles p X (fun _ _ => DecodedWit) (fun _ => Wit)
      relIn validOutput) :
    SRExtractor ambient X p.toPlain Wit DecodedWit where
  extract x _ view out _ _ :=
    OptionT.mk (pure (K.extractAlong x (p.ofPlainTranscript view.val) out))

/-- The completed-view extractor returns the result of `K.extractAlong` on the oracle transcript
and the output witness. It makes no queries. -/
theorem run_plainSRExtractor
    (K : KnowledgeStateFunction oracleRoles p X (fun _ _ => DecodedWit) (fun _ => Wit)
      relIn validOutput)
    (x : X) (path : Path p.toPlain) (view : TranscriptAt plainRoles p.toPlain path)
    (out : DecodedWit) (proverLog : QueryLog (ambient + keyedChallengeSpec X p.toPlain))
    (verifierLog : QueryLog ambient) :
    (K.plainSRExtractor.extract x path view out proverLog verifierLog).run =
      pure (K.extractAlong x (p.ofPlainTranscript view.val) out) :=
  rfl

/-- **The completed-view extractor of the plain state function is `K.plainSRExtractor`.** The plain
state function `K.toPlain` extracts as `K` does on the oracle transcript (`extractAlong_toPlain`).
Thus its completed-view extractor (`KnowledgeStateFunction.srExtractor`) is the completed-view
extractor of `K` on the plain protocol. -/
theorem toPlain_srExtractor
    (K : KnowledgeStateFunction oracleRoles p X (fun _ _ => DecodedWit) (fun _ => Wit)
      relIn validOutput)
    (leaf : X → OracleTranscript p → DecodedWit → Wit)
    (hleaf : ∀ x tr w, K.extractAlong x tr w = some (leaf x tr w))
    (validPlain : X → Transcript p.toPlain → DecodedWit → Prop)
    (hvalid : ∀ x tr w, validPlain x tr w → validOutput x (p.ofPlainTranscript tr) w) :
    (K.toPlain leaf hleaf validPlain hvalid).srExtractor (ambient := ambient) =
      K.plainSRExtractor := by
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

/-- The completed-view program runs the stage programs of `M` along the oracle transcript of
`view.val` from the output witness. It ignores both logs. -/
def plainSRBudgetedProgram
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X (fun _ _ => DecodedWit)
      (fun _ => Wit) relIn validOutput)
    (x : X)
    (path : Path p.toPlain) (view : TranscriptAt plainRoles p.toPlain path) :
    BudgetedProgram (fun y : SRExtractor.ProgramInput ambient X p.toPlain DecodedWit =>
      M.extractAlong x (p.ofPlainTranscript view.val) y.1) (Kind → ℕ) :=
  (M.stages.programAlong x (p.ofPlainTranscript view.val)).contramap
    fun y : SRExtractor.ProgramInput ambient X p.toPlain DecodedWit => y.1

/-- The program of the completed-view extractor of `M` on the plain protocol
(`plainSRBudgetedProgram`). -/
def plainSRProgram
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X (fun _ _ => DecodedWit)
      (fun _ => Wit) relIn validOutput) :
    SRExtractor.Program ambient X p.toPlain Wit DecodedWit (Kind → ℕ) :=
  fun x path view => (M.plainSRBudgetedProgram x path view).program

/-- The completed-view extractor of `M` on the plain protocol returns the run of its program
`M.plainSRProgram`. -/
theorem plainSRExtractor_realizedBy
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X (fun _ _ => DecodedWit)
      (fun _ => Wit) relIn validOutput) :
    (M.plainSRExtractor (ambient := ambient)).RealizedBy M.plainSRProgram :=
  fun x path view out proverLog verifierLog =>
    congrArg pure ((M.plainSRBudgetedProgram x path view).realizes
      (out, proverLog, verifierLog))

/-- If every oracle transcript has at most `moves` moves, each completed path costs at most
the leaf bound, `moves` times the step bound and the root bound. -/
theorem plainSRProgram_costAtMost
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p X (fun _ _ => DecodedWit)
      (fun _ => Wit) relIn validOutput)
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript p, (completeSpine oracleRoles tr).length ≤ moves)
    (x : X) (path : Path p.toPlain) (view : TranscriptAt plainRoles p.toPlain path) :
    (M.plainSRProgram (ambient := ambient) x path view).CostAtMost
      (leafBound + moves • stepBound + rootBound) :=
  (M.plainSRBudgetedProgram x path view).costAtMost.mono
    ((M.stages.programAlong_budget_le budget x (p.ofPlainTranscript view.val)).trans
      (add_le_add
        (add_le_add le_rfl (nsmul_le_nsmul_left (fun _ => Nat.zero_le _) (hmoves _)))
        le_rfl))

end MeasuredKnowledgeStateFunction

/-! ### State restoration and Fiat–Shamir with the named extractor -/

namespace Choreo

variable {p : OracleProtocolSpec} [HasUniformChallenges p]
  [∀ c, SampleableType (challengeSpec plainRoles p.toPlain c)]
  [DecidableEq (ChallengeNode plainRoles p.toPlain)]
  {StmtIn StmtOut : Type} {In Out : OracleBundle} [DecidableEq (StmtIn × In.Data)]
  {WitIn DecodedWit : Type}
  {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × DecodedWit)}
  {errorAt : ChallengeNode oracleRoles p → ℝ≥0∞}
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((StmtIn × In.Data) × ChallengeNode plainRoles p.toPlain)) → Prop}
  [DecidablePred counts]

/-- **State-restoration knowledge soundness of the plain verifier with a named extractor.** Let
`K` be a knowledge state function of the oracle verifier `V` of `p`, locally bounded with the
uniform sampler of `p` and the node errors `errorAt`, whose extraction returns `some` of the leaf
map `leaf` along every oracle transcript. The knowledge game and `K` use the same relations.

Then the extractor `K.plainSRExtractor` makes the plain verifier `V.toPlain`
state-restoration knowledge sound over `world` at query budget `Q`, with error `Q` times the
largest node error plus the largest sum of node errors along a path of `p`. All keyed challenge
queries must count toward the budget. -/
theorem toPlain_srKnowledgeSoundnessWithExtractor
    {Payload : (StmtIn × In.Data) → Path p.toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) (StmtIn × In.Data) p.toPlain Payload
      (OracleVerifier.Output StmtOut Out) → Option (OracleVerifier.Output StmtOut Out)}
    {witness : ∀ stmt path, TranscriptAt plainRoles p.toPlain path →
      OracleVerifier.Output StmtOut Out → Payload stmt path → Option DecodedWit}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (K : V.KnowledgeStateFunction inputRelation outputRelation)
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (StmtIn × In.Data) → OracleTranscript p → DecodedWit → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    V.toPlain.srKnowledgeSoundnessWithExtractor (Out := Payload) world counts inputRelation
      outputRelation statement witness K.plainSRExtractor Q
      (Q * (⨆ c, errorAt c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c) := by
  rw [← K.toPlain_srExtractor leaf hleaf
    (fun stmt tr w => V.toPlain.validAcceptance world.impl stmt tr {t | (t, w) ∈ outputRelation})
    (fun stmt tr w h =>
      (OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript V world.impl stmt tr _).mp h)]
  refine V.toPlain.srKnowledgeSoundnessWithExtractor_mono world counts ?_ le_rfl
    (p.toPlain_srError_le errorAt Q)
  exact Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness _
    (KnowledgeStateFunction.locallyBounded_of_prEvent_eq _
      (fun c event => (prEvent_challengeQueryImpl_toPlain p c event).symm)
      (K.locallyBounded_toPlain leaf hleaf _ _ bounded))
    hcounts Q

/-- **Fiat–Shamir knowledge soundness of the plain verifier with a named extractor.** Under the
premises of `toPlain_srKnowledgeSoundnessWithExtractor`, the extractor
`K.plainSRExtractor.toNARG` makes the Fiat–Shamir transform of `V.toPlain` knowledge sound
at query budget `Q` with the same error. -/
theorem toPlain_fiatShamir_knowledgeSoundnessWithExtractor
    {ProverOut : Transcript (ProtocolSpec.narg (Path p.toPlain)) → Type}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : StmtIn × In.Data → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path p.toPlain))
      (roles := plainRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut Out) DecodedWit)
    (K : V.KnowledgeStateFunction inputRelation outputRelation)
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (StmtIn × In.Data) → OracleTranscript p → DecodedWit → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWithExtractor V.toPlain.fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation Q D
      K.plainSRExtractor.toNARG
      (Q * (⨆ c, errorAt c) + ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c) := by
  apply (V.toPlain.fiatShamir_knowledgeSoundnessWithExtractor_iff_sr world counts Q
    inputRelation D _ _).mpr
  rw [SRExtractor.toSR_toNARG]
  exact toPlain_srKnowledgeSoundnessWithExtractor (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) V world K bounded
    leaf hleaf hcounts Q

/-- **Measured state-restoration knowledge soundness of the plain verifier.** Under the premises of
`toPlain_srKnowledgeSoundnessWithExtractor` for `K`, let `M` agree with `K` on completed extraction
and have stage budgets at most `rootBound`, `stepBound` and `leafBound`. Suppose every oracle
transcript has at most `moves` moves. Then the extractor `K.plainSRExtractor` has the error of
`toPlain_srKnowledgeSoundnessWithExtractor` at every query budget. It runs `M.plainSRProgram`.
Each completed path costs at most `leafBound + moves • stepBound + rootBound`. -/
theorem toPlain_srKnowledgeSoundnessWithResources {Kind : Type} [Finite Kind]
    {Payload : (StmtIn × In.Data) → Path p.toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) (StmtIn × In.Data) p.toPlain Payload
      (OracleVerifier.Output StmtOut Out) → Option (OracleVerifier.Output StmtOut Out)}
    {witness : ∀ stmt path, TranscriptAt plainRoles p.toPlain path →
      OracleVerifier.Output StmtOut Out → Payload stmt path → Option DecodedWit}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (K : V.KnowledgeStateFunction inputRelation outputRelation)
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p (StmtIn × In.Data)
      (fun _ _ => DecodedWit) (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr wit => V.validAcceptance stmt tr {t | (t, wit) ∈ outputRelation}))
    (agree : M.extractAlong = K.extractAlong)
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (StmtIn × In.Data) → OracleTranscript p → DecodedWit → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript p, (completeSpine oracleRoles tr).length ≤ moves)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.toPlain.srKnowledgeSoundnessWithResources (Out := Payload) world counts inputRelation
      outputRelation statement witness K.plainSRExtractor
      (fun Q => Q * (⨆ c, errorAt c) +
        ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c)
      M.plainSRProgram
      (fun _ _ => leafBound + moves • stepBound + rootBound) :=
  ⟨fun Q => toPlain_srKnowledgeSoundnessWithExtractor V world K bounded leaf hleaf hcounts Q,
    by
      have same : K.plainSRExtractor (ambient := ([]ₒ : OracleSpec PEmpty.{1})) =
          M.plainSRExtractor := by
        unfold KnowledgeStateFunction.plainSRExtractor
        rw [agree]
      rw [same]
      exact M.plainSRExtractor_realizedBy,
    fun stmt path view => (M.plainSRProgram_costAtMost budget hmoves stmt path view).costWithin _⟩

/-- **Measured Fiat–Shamir knowledge soundness of the plain verifier.** Under the premises of
`toPlain_srKnowledgeSoundnessWithResources`, and if every path of `p` meets at most `k`
challenges, the extractor `K.plainSRExtractor.toNARG` makes the Fiat–Shamir transform of
`V.toPlain` knowledge sound with the same error at every query budget. It returns the run of
`FiatShamir.extractorProgram readCost M.plainSRProgram`, and every completed path
of that program costs at most

```text
k • readCost + (leafBound + moves • stepBound + rootBound)
```

The first term bounds the cost of reading up to `k` challenge entries from the verifier's log. -/
theorem toPlain_fiatShamir_knowledgeSoundnessWithResources {Kind : Type} [Finite Kind]
    {ProverOut : Transcript (ProtocolSpec.narg (Path p.toPlain)) → Type}
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : StmtIn × In.Data → Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path p.toPlain))
      (roles := plainRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut Out) DecodedWit)
    (K : V.KnowledgeStateFunction inputRelation outputRelation)
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p (StmtIn × In.Data)
      (fun _ _ => DecodedWit) (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr wit => V.validAcceptance stmt tr {t | (t, wit) ∈ outputRelation}))
    (agree : M.extractAlong = K.extractAlong)
    (bounded : K.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (leaf : (StmtIn × In.Data) → OracleTranscript p → DecodedWit → WitIn)
    (hleaf : ∀ stmt tr w, K.extractAlong stmt tr w = some (leaf stmt tr w))
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    {moves : ℕ}
    (hmoves : ∀ tr : OracleTranscript p, (completeSpine oracleRoles tr).length ≤ moves)
    (hcounts : ∀ key, counts (.inr (.inr key))) {k : ℕ}
    (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) (readCost : Kind → ℕ) :
    NARG.Verifier.knowledgeSoundnessWithResources V.toPlain.fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation D
      K.plainSRExtractor.toNARG
      (fun Q => Q * (⨆ c, errorAt c) +
        ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, errorAt c)
      (FiatShamir.extractorProgram readCost M.plainSRProgram)
      (fun _ _ => k • readCost + (leafBound + moves • stepBound + rootBound)) :=
  V.toPlain.fiatShamir_knowledgeSoundnessWithResources_of_sr world counts inputRelation D
    (toPlain_srKnowledgeSoundnessWithResources (statement := FiatShamir.srClaim D)
      (witness := FiatShamir.srWitness D)
      V world K M agree bounded leaf hleaf budget hmoves hcounts)
    (fun _ => monotone_const) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain p path).trans_le (hcount _)

end Choreo

end Interactive
