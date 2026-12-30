/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import ArkLib.Interactive.Security.KnowledgeSoundness

/-!
# Round-by-round knowledge soundness implies knowledge soundness

A round-by-round knowledge sound verifier has a knowledge state function `F` whose bad challenges
have small probability at every receiver node (`RoundByRound/KnowledgeSoundness.lean`). This file
shows that such a verifier is knowledge sound in the non-adaptive straight-line sense
(`Security/KnowledgeSoundness.lean`), with the error of
`Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing`:
```text
⨆ path, ∑ c ∈ challengeNodesOn roles protocol path, ε c
```
The extractor does not rewind, draws no coins and makes no queries. After the verifier accepts, it
decodes the prover's output witness into an output witness of `F` and runs the backward maps of `F`
along the transcript (`KnowledgeStateFunction.extractAlong`).

The proof follows the soundness proof in `Implications/RoundByRound.lean` and applies the same run
bounds (`Verifier.prEvent_run_le_of_escape`, `OracleVerifier.prEvent_run_le_of_escape`). Suppose
that the verifier accepts with a valid output and that extraction fails. Then some challenge on
the transcript is bad at the extracted witnesses (`extraction_failure_implies_badChallengeAlong`),
and the prefix event "a bad challenge has been drawn" goes from false to true along the
transcript. The union bound of the soundness proof charges each such first bad challenge its node
error.

## Main definitions

* `KnowledgeStateFunction.straightLineExtractor` and
  `KnowledgeStateFunction.oracleStraightLineExtractor`: the straight-line extractors of a
  knowledge state function, for plain and for oracle verifiers. Each is computable when the
  backward maps of the state function and the map `decode` are. The `With` theorems name the
  extractor built from a given state function. The other forms start from the existential
  round-by-round statement, which supplies no executable state function.
* `KnowledgeStateFunction.extractOutcome`: the input witness that both extractors find at an
  outcome of a run.
* `SeenAlong` and `KnowledgeStateFunction.BadSeen`: the prefix event that some receiver move so
  far lies in the set of bad challenges at its node.

## Main statements

* `Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing`: a locally
  bounded knowledge state function `F` makes a plain verifier non-adaptively knowledge sound with
  the extractor `F.straightLineExtractor decode`.
  `Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing` is the form that starts
  from `Verifier.rbrKnowledgeSoundnessUsing`.
* `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing` and
  `OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing`: the same for oracle
  verifiers, with the extractor `F.oracleStraightLineExtractor decode`.
* The `_uniform` forms bound the error by `k • e` when every node error is at most `e` and every
  path meets at most `k` challenges.
* `Verifier.prEvent_experiment_le_of_escape`: the union bound for the non-adaptive experiment of a
  plain verifier, for any prefix event whose first flip at each challenge is bounded by the node
  error.
* `AdversaryModel.knowledgeSoundnessWithExtractor_mono` and
  `AdversaryModel.knowledgeSoundness_mono`: knowledge soundness holds with every larger error.

## Implementation notes

* **Output witnesses.** The knowledge state function takes output witnesses of type `W stmt tr`,
  and an output witness is valid when `V.validAcceptance` holds for the output relation `relOut`.
  The non-adaptive definition reads the prover's output witness through an output decoder `D` and
  judges it with the output relation `outputRelation`. The map `decode` turns the witness that `D`
  gives into an output witness of `F`. The hypothesis `hrel` asks that the result is valid
  whenever the verifier accepts the output statement, `D` reads the witness from the prover's
  output, and the witness is in `outputRelation`. It concerns only witnesses that `D` can return.
  With `W := fun _ _ => Unit` and `decode := fun _ _ _ => some ()`, `hrel` says that
  `outputRelation` implies `relOut` on accepted outputs, for the witnesses that `D` reads.
* **The world.** For a plain verifier the non-adaptive experiment `world.prod (.ofStateless draw)`
  answers the ambient queries with the world `world` and draws every challenge fresh from `draw`.
  Round-by-round knowledge soundness is stated over `world.impl`, and both notions therefore
  judge acceptance over the same world. An oracle verifier queries only its input and message
  oracles, and its non-adaptive experiment `.ofStateless draw` has no world.
* **The prefix event.** The union bound of `Implications/RoundByRound.lean` needs a family of
  prefix events whose first flip at each challenge has probability at most the node error. The
  set `KnowledgeStateFunction.badChallenge` at a prefix quantifies over all later witnesses. It
  therefore covers every completion of the prefix. `BadSeen` holds once some receiver move of the
  prefix lies in that set. It flips at a challenge only when the challenge is in the set
  (`mem_of_seenAlong_flip`), and `LocallyBounded` bounds that probability. A challenge that
  is bad along the transcript at the extracted witnesses also lies in the set. Failed extraction
  on a valid output therefore makes `BadSeen` flip along the transcript
  (`KnowledgeStateFunction.escapeAlong_of_extractOutcome`).
* **Extraction time.** The extractor runs one backward map per move. The non-adaptive interface
  charges every straight-line extractor cost `0`, and this file bounds no running time.
  `RoundByRound/MeasuredExtraction.lean` attaches stage programs and budgets, and
  `Implications/MeasuredKnowledgeSoundness.lean` bounds the operation counts of the extractor of
  a measured state function with them.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024].
  Definition 23.1.6 defines straight-line knowledge soundness of an IOP, which
  `Security/KnowledgeSoundness.lean` generalizes. Definition 31.1.2 defines round-by-round
  soundness of a public-coin IOP, and Claim 31.1.3 bounds its soundness error by the sum of the
  round errors. The proof here uses the same union bound.
* [Bünz, B., Chiesa, A., Fenzi, G., and Wang, W., *Linear time accumulation
    schemes*][BCFW25]. Definitions 4.1 and 4.2 define the knowledge state function and
  round-by-round knowledge soundness that `KnowledgeStateFunction` generalizes. Theorem B.4, with
  Construction B.5, builds a straight-line extractor that runs the backward steps from the output
  witness, as `extractAlong` does here. That theorem concerns state-restoration security and
  bounds the extraction time (June 2026 revision). The theorems here draw fresh challenges and
  bound no extraction time.
-/

@[expose] public section

universe uA v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

section Escape

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- The sets of bad moves at the receiver nodes of `protocol`: `bad pathPrefix history` is a set
of moves at the node that the cursor `pathPrefix` reaches after the moves `history`. -/
abbrev BadMoves (protocol : FreeM P Unit) :=
  ∀ {a : P.A} {next : P.B a → FreeM P Unit},
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) →
      PartialTranscriptAt roles pathPrefix → Set (Move roles a)

/-- The bad moves below a first move `x`: the sets of `bad` at the cursors that start with `x`. -/
abbrev BadMoves.below {a : P.A} {next : P.B a → FreeM P Unit}
    {b : P.B a} (bad : BadMoves roles (.liftBind a next))
    (x : {x : Move roles a // roles.toFunB a x = b}) : BadMoves roles (next b) :=
  fun pathPrefix history => bad (.down b pathPrefix) ⟨x, history⟩

/-- Some receiver move of the prefix `history` lies in the set of bad moves at the cursor where it
was drawn. -/
def SeenAlong : {protocol t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    PartialTranscriptAt roles pathPrefix → BadMoves roles protocol → Prop
  | _, _, .root _, _, _ => False
  | _, _, .down (a := a) _ tail, history, bad =>
    (owner roles a = .receiver ∧ history.1.val ∈ bad (.root _) ⟨⟩) ∨
      SeenAlong tail history.2 (BadMoves.below roles bad history.1)

/-- No move is seen on the empty prefix. -/
@[simp] theorem seenAlong_root {protocol : FreeM P Unit} (history : PartialTranscriptAt roles
    (.root protocol)) (bad : BadMoves roles protocol) :
    SeenAlong roles (.root protocol) history bad ↔ False := Iff.rfl

/-- A bad move is seen on a nonempty prefix if its first move is a bad receiver move or a bad
move is seen on the rest. -/
theorem seenAlong_down {a : P.A} {next : P.B a → FreeM P Unit} {t : FreeM P Unit} (b : P.B a)
    (tail : Cursor.Spine (next b) t) (history : PartialTranscriptAt roles (.down b tail))
    (bad : BadMoves roles (.liftBind a next)) :
    SeenAlong roles (.down b tail) history bad ↔
      (owner roles a = .receiver ∧ history.1.val ∈ bad (.root _) ⟨⟩) ∨
        SeenAlong roles tail history.2 (BadMoves.below roles bad history.1) := Iff.rfl

/-- Extending a prefix by a move `x` adds the case that `x` is a bad receiver move. -/
theorem seenAlong_snoc {a : P.A} {next : P.B a → FreeM P Unit} : {protocol : FreeM P Unit} →
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) →
    (history : PartialTranscriptAt roles pathPrefix) → (x : Move roles a) →
    (bad : BadMoves roles protocol) →
    (SeenAlong roles (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) bad ↔
      SeenAlong roles pathPrefix history bad ∨ (owner roles a = .receiver ∧ x ∈ bad pathPrefix
        history))
  | _, .root _, _, _, _ =>
    ⟨fun h => Or.inr (h.resolve_right id), fun h => Or.inl (h.resolve_left id)⟩
  | _, .down _ tail, history, x, bad =>
    (or_congr_right (seenAlong_snoc tail history.2 x (BadMoves.below roles bad history.1))).trans
      or_assoc.symm

/-- If no bad move is seen before a receiver move `x` and one is seen after it, then `x` is bad. -/
theorem mem_of_seenAlong_flip {protocol : FreeM P Unit} {a : P.A} {next : P.B a → FreeM P Unit}
    (bad : BadMoves roles protocol) (pathPrefix : Cursor.Spine protocol (.liftBind a next))
    (history : PartialTranscriptAt roles pathPrefix) (x : Move roles a)
    (flip : ¬ SeenAlong roles pathPrefix history bad ∧
      SeenAlong roles (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) bad) :
    x ∈ bad pathPrefix history :=
  (((seenAlong_snoc roles pathPrefix history x bad).mp flip.2).resolve_left flip.1).2

/-- Families that agree at every prefix have the same escapes. -/
theorem escapeAlong_congr (protocol : FreeM P Unit) :
    ∀ {G G' : ∀ {t : FreeM P Unit}, (pathPrefix : Cursor.Spine protocol t) →
        PartialTranscriptAt roles pathPrefix → Prop},
      (∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t) history,
        G pathPrefix history ↔ G' pathPrefix history) →
      ∀ tr, EscapeAlong roles protocol G tr ↔ EscapeAlong roles protocol G' tr := by
  induction protocol using FreeM.rec with
  | pure u => exact fun _ _ => Iff.rfl
  | liftBind a next ih =>
    rintro G G' hG ⟨x, tr⟩
    exact or_congr (and_congr Iff.rfl (and_congr (not_congr (hG _ _)) (hG _ _)))
      (ih _ (fun pathPrefix history => hG _ _) tr)

end Escape

namespace KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- A bad challenge along a transcript, for the witnesses that backward extraction computes, is an
escape of `SeenAlong` for the bad challenge sets of `F`. -/
theorem escapeAlong_of_badChallengeAlong {protocol : FreeM P Unit} {StmtIn : Type}
    {WitIn : StmtIn → Type} {W : StmtIn → Generic.Transcript roles protocol → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (w : W stmt tr) (bad : F.BadChallengeAlong stmt tr w) :
    EscapeAlong roles protocol
      (fun pathPrefix history => SeenAlong roles pathPrefix history
        fun pathPrefix history => F.badChallenge pathPrefix history stmt) tr := by
  induction protocol using FreeM.rec generalizing WitIn with
  | pure u =>
    cases u
    exact bad.elim
  | liftBind a next ih =>
    rcases tr with ⟨x, tr⟩
    rw [badChallengeAlong_liftBind] at bad
    by_cases first : owner roles a = .receiver ∧ x ∈ F.badChallenge (.root _) ⟨⟩ stmt
    · exact Or.inl ⟨first.1, id, Or.inl first⟩
    · right
      rcases bad with bad | bad
      · exact (first ⟨bad.1, _, bad.2.1, bad.2.2⟩).elim
      · exact (escapeAlong_congr roles _ (fun pathPrefix history => (or_iff_right first).symm)
          tr).mp (ih _ (F.child x) tr w bad)

end KnowledgeStateFunction

/-! ### The local bound -/

namespace KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
  {StmtIn : Type} {WitIn : StmtIn → Type} {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

/-- The bad challenges of `F` for the statement `stmt` have been seen on a prefix: some receiver
move of the prefix lies in the set `F.badChallenge` at the cursor where it was drawn. -/
abbrev BadSeen (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
    (stmt : StmtIn) {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
    (history : PartialTranscriptAt roles pathPrefix) : Prop :=
  SeenAlong roles pathPrefix history fun pathPrefix history =>
    F.badChallenge pathPrefix history stmt

/-- At a receiver prefix where no bad challenge has been seen, a challenge drawn from `draw` is the
first bad one with probability at most the error of its node. -/
theorem prEvent_badSeen_flip_le
    {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞} {stmt : StmtIn}
    (bounded : F.BoundedAt draw ε stmt) (a : P.A) (next : P.B a → FreeM P Unit)
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
    (history : PartialTranscriptAt roles pathPrefix) :
    Pr{let x ← sampleAt roles draw pathPrefix h}[¬ F.BadSeen stmt pathPrefix history ∧
      F.BadSeen stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x)] ≤
      ε (spineChallenge roles pathPrefix h) :=
  (prEvent_mono _ _ _ fun x flip => mem_of_seenAlong_flip roles _ pathPrefix history x flip).trans
    (bounded a next pathPrefix h history)

end KnowledgeStateFunction

/-! ### Extraction at an outcome -/

namespace KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
  {StmtIn StmtOut WitIn DecodedWit : Type} {W : StmtIn → Generic.Transcript roles protocol → Type}
  {ProverOut WitOut : Generic.Transcript roles protocol → Type}
  {relIn : StmtIn → WitIn → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

/-- The input witness that straight-line extraction with `F` finds at an outcome `obs` of a run on
`stmt`. If the verifier accepts with an output statement `t`, the decoder `D` reads the prover's
output witness for `t`, `decode` turns it into an output witness of `F`, and backward extraction
(`extractAlong`) runs along the transcript. The result is `none` if the verifier rejects or a step
fails. -/
def extractOutcome
    (F : KnowledgeStateFunction roles protocol StmtIn W (fun _ => WitIn) relIn validOutput)
    (D : Extractor.OutputDecoder (roles := roles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr)) (stmt : StmtIn)
    (obs : Outcome roles protocol ProverOut StmtOut) : Option WitIn :=
  match h : obs.2.2 with
  | none => none
  | some t => (D.reader obs t h).bind fun out =>
      (decode stmt obs.1 out).bind (F.extractAlong stmt obs.1)

/-- Suppose that the verdict `verdict` accepts, the decoder `D` reads an output witness in the
output relation from the prover's output `out`, and `decode` maps it to a valid output witness of
`F`. If extraction at the outcome then finds no valid input witness, the bad challenges of `F`
escape along the transcript. -/
theorem escapeAlong_of_extractOutcome
    (F : KnowledgeStateFunction roles protocol StmtIn W (fun _ => WitIn) relIn validOutput)
    (D : Extractor.OutputDecoder (roles := roles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    {outputRelation : Set (StmtOut × DecodedWit)} (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (out : ProverOut tr) (verdict : Option StmtOut)
    (hrel : ∀ t w, verdict = some t → D.witness ⟨tr, out, some t⟩ t rfl = some w →
      (t, w) ∈ outputRelation → ∃ d, decode stmt tr (D.convert tr t w) = some d ∧
        validOutput stmt tr d)
    (valid : D.judgement.valid outputRelation ⟨tr, out, verdict⟩)
    (fail : ∀ wit ∈ F.extractOutcome D decode stmt ⟨tr, out, verdict⟩, ¬ relIn stmt wit) :
    EscapeAlong roles protocol (fun pathPrefix history => F.BadSeen stmt pathPrefix history)
      tr := by
  obtain ⟨t, ht, w, hw, related⟩ := valid
  cases verdict with
  | none => cases ht
  | some verdict =>
    obtain rfl := Option.some.inj ht
    change D.witness ⟨tr, out, some verdict⟩ verdict rfl = some w at hw
    obtain ⟨d, hd, hout⟩ := hrel verdict w rfl hw related
    refine F.escapeAlong_of_badChallengeAlong stmt tr d
      (F.extraction_failure_implies_badChallengeAlong stmt tr d hout fun wit hwit hin => ?_)
    refine fail wit ?_ hin
    change (Option.map (D.convert tr verdict) (D.witness _ verdict rfl)).bind
      (fun out => (decode stmt tr out).bind (F.extractAlong stmt tr)) = some wit
    rw [hw, Option.map_some, Option.bind_some, hd, Option.bind_some]
    exact hwit

end KnowledgeStateFunction

/-! ### Monotonicity in the error -/

section Mono

variable {StmtIn WitIn Outcome StmtOut WitOut : Type} {M : AdversaryModel StmtIn Outcome}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
  {J : StmtIn → OutputJudgement Outcome StmtOut WitOut} {I : ExtractionInterface M WitIn}
  {ε ε' budget : ℝ≥0∞}

/-- Knowledge soundness for one extractor with error `ε` holds with every larger error. -/
theorem AdversaryModel.knowledgeSoundnessWithExtractor_mono {E : I.Ext}
    (h : M.knowledgeSoundnessWithExtractor inputRelation outputRelation J I E ε budget)
    (hε : ε ≤ ε') :
    M.knowledgeSoundnessWithExtractor inputRelation outputRelation J I E ε' budget :=
  fun adv => ⟨(h adv).1, (h adv).2.1, (h adv).2.2.trans hε⟩

/-- Knowledge soundness with error `ε` holds with every larger error. -/
theorem AdversaryModel.knowledgeSoundness_mono
    (h : M.knowledgeSoundness inputRelation outputRelation J I ε budget) (hε : ε ≤ ε') :
    M.knowledgeSoundness inputRelation outputRelation J I ε' budget :=
  let ⟨E, hE⟩ := h
  ⟨E, knowledgeSoundnessWithExtractor_mono hE hε⟩

end Mono

/-! ### Plain verifiers -/

section Plain

variable {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtIn StmtOut : Type}
  {WitIn DecodedWit : Type} {ProverOut WitOut : Transcript protocol → Type}
  {W : StmtIn → Transcript protocol → Type}

/-- The straight-line extractor of a knowledge state function `F` with the output decoder
`decode`. It decodes the output witness that it receives into an output witness of `F`, and runs
backward extraction (`KnowledgeStateFunction.extractAlong`) along the transcript. It returns `none`
when decoding or extraction fails. It reads neither query log, draws no coins and makes no
queries. -/
def KnowledgeStateFunction.straightLineExtractor
    {relIn : (stmt : StmtIn) → WitIn → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Transcript protocol) → W stmt tr → Prop}
    (F : KnowledgeStateFunction plainRoles protocol StmtIn W (fun _ => WitIn) relIn validOutput)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr)) :
    Extractor.StraightLine ambient protocol StmtIn WitIn WitOut :=
  fun stmt tr out _ _ => OptionT.mk (pure ((decode stmt tr out).bind (F.extractAlong stmt tr)))

/-- A verdict that the decision of `V` returns from some state accepts its own output statement. -/
private theorem Verifier.validAcceptance_of_mem_support
    {V : Verifier ambient protocol StmtIn StmtOut} {σ : Type}
    {impl : QueryImpl ambient (StateT σ ProbComp)} {stmt : StmtIn} {tr : Transcript protocol}
    {st : σ} {t : StmtOut} {outputLanguage : Set StmtOut}
    (h : some t ∈ support ((simulateQ impl (V.verify stmt tr).run).run' st))
    (ht : t ∈ outputLanguage) :
    V.validAcceptance impl stmt tr outputLanguage := by
  rw [StateT.run'_eq, _root_.support_map] at h
  obtain ⟨⟨verdict, final⟩, hz, hv⟩ := h
  cases hv
  exact (V.validAcceptance_iff_support ..).mpr ⟨st, t, final, hz, ht⟩

/-- `Verifier.prEvent_run_le_of_escape` for the non-adaptive experiment. The world `world` answers
the ambient queries, and every challenge is drawn fresh from `draw`. The event may hold only after
an escape of `G` at an outcome whose verdict, if it accepts, is a valid acceptance of `V` over
`world`. -/
theorem Verifier.prEvent_experiment_le_of_escape
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (G : ∀ {t : ProtocolSpec}, (pathPrefix : Cursor.Spine protocol t) →
      PartialTranscriptAt plainRoles pathPrefix → Prop)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (localBound : ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (h : owner plainRoles a = .receiver) (history : PartialTranscriptAt plainRoles pathPrefix),
      Pr{let x ← sampleAt plainRoles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc plainRoles pathPrefix history x)] ≤
        ε (spineChallenge plainRoles pathPrefix h))
    (stmt : StmtIn) (event : Outcome plainRoles protocol ProverOut StmtOut → Prop)
    (escape : ∀ tr out verdict,
      (∀ t, verdict = some t → V.validAcceptance world.impl stmt tr {t}) →
      event ⟨tr, out, verdict⟩ → EscapeAlong plainRoles protocol G tr)
    (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut) :
    Pr{let obs ← (world.prod (.ofStateless draw)).experiment (V.runWithCoins stmt prover)}[
      event obs] ≤
      ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c := by
  rw [V.runWithCoins_eq_reassocRight stmt prover (OracleSpec.SubSpec.identity _),
    Verifier.liftWorld_self]
  change Pr{let obs ← (world.prod (.ofStateless draw)).experiment
              (OracleComp.reassocRight _)}[event obs] ≤ _
  rw [StatefulOracle.experiment_reassocRight, StatefulOracle.experiment_prod_ofStateless]
  unfold StatefulOracle.runGame
  refine prEvent_bind_le_of_forall_le _ _ _ fun st => ?_
  refine Verifier.prEvent_run_le_of_escape (ProverOut := ProverOut)
    (V.liftWorld (inferInstance : ambient ⊂ₒ unifSpec + ambient))
    (world.withImports.impl.addLift draw) (freshChallengesAt_addLift world.withImports.impl draw)
    G ε localBound stmt event ?_ prover st
  intro tr out st hpos
  have ambientHandler : (⟨fun q => world.withImports.impl q⟩ :
      QueryImpl (unifSpec + ambient) (StateT world.State ProbComp)) = world.withImports.impl := rfl
  simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inl, QueryImpl.liftTarget_self,
    ambientHandler] at hpos
  change 0 < Pr{let v ← (simulateQ world.withImports.impl
    (liftComp (V.verify stmt tr).run _)).run' st}[_] at hpos
  simp only [StatefulOracle.withImports, QueryImpl.passthrough_add,
    QueryImpl.simulateQ_add_liftComp_right] at hpos
  obtain ⟨verdict, hverdict, hevent⟩ := (prEvent_pos_iff _ _).mp hpos
  refine escape tr out verdict (fun t ht => ?_) hevent
  subst ht
  exact Verifier.validAcceptance_of_mem_support hverdict (Set.mem_singleton t)

variable {world : StatefulOracle unifSpec ambient} {V : Verifier ambient protocol StmtIn StmtOut}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop}
  {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}

local notation "KState" => KnowledgeStateFunction plainRoles protocol StmtIn W (fun _ => WitIn)
  (fun stmt wit => (stmt, wit) ∈ inputRelation) (fun stmt tr wit =>
    V.validAcceptance world.impl stmt tr (Set.ofPred fun t => relOut stmt tr t wit))

/-- **Round-by-round knowledge soundness implies knowledge soundness, for one extractor.** Let `F`
be a knowledge state function of `V` over the world `world` whose bad challenges at each node `c`
have probability at most `ε c` under `draw`. Suppose that `V` accepts an output statement `t`, that
`D` reads a witness `w` from the prover's output, and that `(t, w)` is in the output relation.
Let `decode` then turn the conversion of `w` into a valid output witness of `F` (`hrel`). Then the
straight-line extractor of `F` and `decode` makes `V` non-adaptively knowledge sound against `world`
with challenges drawn by `draw`, with error the supremum over paths of the protocol spec of the
summed node errors. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
    (F : KState) (bounded : F.LocallyBounded draw ε)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance world.impl stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractor (world.prod (.ofStateless draw)) inputRelation
      outputRelation D (F.straightLineExtractor decode)
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  simp only [Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor, nonAdaptiveStraightLine,
    Verifier.nonAdaptiveModel, AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  intro stmt prover
  have marginal := nonAdaptiveStraightLine_marginal WitIn V (world.prod (.ofStateless draw))
    D.reader (F.straightLineExtractor decode) stmt prover
  refine ⟨?_, le_rfl, ?_⟩
  · exact marginal
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
  have runEq : extractionGame V D.reader (F.straightLineExtractor decode) stmt prover =
      (fun obs => (obs, F.extractOutcome D decode stmt obs)) <$> V.runWithCoins stmt prover := by
    rw [← V.runWithLog_fst, Functor.map_map, map_eq_bind_pure_comp]
    unfold extractionGame
    rw [Verifier.liftWorld_self]
    refine bind_congr fun y => ?_
    rcases y with ⟨⟨tr, out, _ | t⟩, proveLog, verifyLog⟩
    · simp [KnowledgeStateFunction.extractOutcome]
    · cases hw : D.reader ⟨tr, out, some t⟩ t rfl <;>
        simp [KnowledgeStateFunction.extractOutcome, hw,
          KnowledgeStateFunction.straightLineExtractor]
  rw [← prEvent_eq_evalDist_of_discrete, runEq, StatefulOracle.experiment_map, prEvent_map]
  refine V.prEvent_experiment_le_of_escape world draw (fun pathPrefix history =>
    F.BadSeen stmt pathPrefix history) ε (fun a next pathPrefix h history =>
      F.prEvent_badSeen_flip_le (bounded stmt) a next pathPrefix h history) stmt _ ?_ prover
  rintro tr out verdict accepts ⟨valid, fail⟩
  refine F.escapeAlong_of_extractOutcome D decode stmt tr out verdict
    (fun t w ht hw related => ?_) valid fail
  obtain ⟨d, hd, hout⟩ := hrel stmt tr out t w (accepts t ht) hw related
  obtain ⟨state, accepted, final, hv, heq⟩ :=
    (V.validAcceptance_iff_support ..).mp (accepts t ht)
  exact ⟨d, hd, (V.validAcceptance_iff_support ..).mpr ⟨state, accepted, final, hv,
    heq.symm ▸ hout⟩⟩

/-- **Round-by-round knowledge soundness implies knowledge soundness.** If `V` is round-by-round
knowledge sound over the world `world`, with challenges drawn by `draw` and error `ε c` at each
node `c`, and `decode` turns every related witness that `D` reads from an accepted output into a
valid output witness (`hrel`), then `V` is non-adaptively knowledge sound against `world` with
challenges drawn by `draw`. The error is the supremum over paths of the protocol spec of the summed
node errors. -/
theorem Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessUsing world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut draw ε)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance world.impl stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.nonAdaptiveKnowledgeSoundness (world.prod (.ofStateless draw)) inputRelation outputRelation D
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨F.straightLineExtractor decode,
    nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing F bounded D decode
      hrel⟩

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, round-by-round knowledge soundness implies non-adaptive knowledge soundness with
error `k • e`. -/
theorem Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform
    [Nonempty world.State] {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrKnowledgeSoundnessUsing world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut draw ε)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance world.impl stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundness (world.prod (.ofStateless draw)) inputRelation outputRelation D
      (k • e) :=
  AdversaryModel.knowledgeSoundness_mono
    (nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing h D decode hrel)
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end Plain

/-! ### Oracle verifiers -/

section Oracle

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
  {inputOracles outputOracles : OracleBundle} {WitIn DecodedWit : Type}
  {ProverOut WitOut : OracleTranscript protocol → Type}
  {W : StmtIn × inputOracles.Data → OracleTranscript protocol → Type}

/-- The straight-line oracle extractor of a knowledge state function `F` of an oracle protocol,
with the output decoder `decode`. It decodes the output witness that it receives into an output
witness of `F`, and runs backward extraction (`KnowledgeStateFunction.extractAlong`) along the
oracle transcript, which contains the prover's oracle messages. It returns `none` when decoding or
extraction fails. It draws no coins. -/
def KnowledgeStateFunction.oracleStraightLineExtractor
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn → Prop}
    {validOutput : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      W stmt tr → Prop}
    (F : KnowledgeStateFunction oracleRoles protocol (StmtIn × inputOracles.Data) W
      (fun _ => WitIn) relIn validOutput)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr)) :
    Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut :=
  fun stmt tr out => OptionT.mk (pure ((decode stmt tr out).bind (F.extractAlong stmt tr)))

variable {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
  {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit)}
  {relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
    OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}

local notation "OracleKState" => KnowledgeStateFunction oracleRoles protocol
  (StmtIn × inputOracles.Data) W (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
  (fun stmt tr wit => V.validAcceptance stmt tr (Set.ofPred fun t => relOut stmt tr t wit))

/-- **Round-by-round knowledge soundness implies knowledge soundness, for one oracle extractor.**
Let `F` be a knowledge state function of the oracle verifier `V` whose bad challenges at each node
`c` have probability at most `ε c` under `draw`. Suppose that `V` accepts an output `t`, that `D`
reads a witness `w` from the prover's output, and that `(t, w)` is in the output relation. Let
`decode` then turn the conversion of `w` into a valid output witness of `F` (`hrel`). Then the
straight-line oracle extractor of `F` and `decode` makes `V` non-adaptively knowledge sound with
challenges drawn by `draw`, with error the supremum over paths of the protocol spec of the summed
node errors. -/
theorem OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
    (F : OracleKState) (bounded : F.LocallyBounded draw ε)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractor (.ofStateless draw) inputRelation outputRelation D
      (F.oracleStraightLineExtractor decode)
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) := by
  rw [OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff]
  simp only [OracleVerifier.nonAdaptiveStraightLine, OracleVerifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  intro stmt prover
  have marginal := OracleVerifier.nonAdaptiveStraightLine_marginal WitIn V (.ofStateless draw)
    D.reader (F.oracleStraightLineExtractor decode) stmt prover
  refine ⟨?_, le_rfl, ?_⟩
  · exact marginal
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
    (OracleVerifier.Output StmtOut outputOracles) × Option WitIn) := ⊤
  have runEq : V.extractionGame D.reader (F.oracleStraightLineExtractor decode) stmt prover =
      (fun obs => (obs, F.extractOutcome D decode stmt obs)) <$> V.run stmt.1 stmt.2 prover := by
    rw [map_eq_bind_pure_comp]
    unfold OracleVerifier.extractionGame
    refine bind_congr fun obs => ?_
    rcases obs with ⟨tr, out, _ | t⟩
    · simp [KnowledgeStateFunction.extractOutcome]
    · cases hw : D.reader ⟨tr, out, some t⟩ t rfl <;>
        simp [KnowledgeStateFunction.extractOutcome, hw,
          KnowledgeStateFunction.oracleStraightLineExtractor]
  rw [← prEvent_eq_evalDist_of_discrete, runEq, StatefulOracle.experiment_map, prEvent_map]
  refine V.prEvent_run_le_of_escape (fun pathPrefix history => F.BadSeen stmt pathPrefix history)
    (fun a next pathPrefix h history =>
      F.prEvent_badSeen_flip_le (bounded stmt) a next pathPrefix h history) stmt _
    (fun tr out event => ?_) prover
  exact F.escapeAlong_of_extractOutcome D decode stmt tr out (V.decisionOn stmt tr)
    (fun t w ht hw related => (hrel stmt tr out t w ⟨t, ht, rfl⟩ hw related).imp fun d hd =>
      ⟨hd.1, t, ht, hd.2⟩) event.1 event.2

/-- **Round-by-round knowledge soundness of an oracle verifier implies its knowledge soundness.**
If the oracle verifier `V` is round-by-round knowledge sound with challenges drawn by `draw` and
error `ε c` at each node `c`, and `decode` turns every related witness that `D` reads from an
accepted output into a valid output witness (`hrel`), then `V` is non-adaptively knowledge sound
with challenges drawn by `draw`. The error is the supremum over paths of the protocol spec of the
summed node errors. -/
theorem OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing
    (h : V.rbrKnowledgeSoundnessUsing (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      draw ε)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.nonAdaptiveKnowledgeSoundness (.ofStateless draw) inputRelation outputRelation D
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) := by
  obtain ⟨F, bounded⟩ := (V.rbrKnowledgeSoundnessUsing_iff _ relOut draw ε).mp h
  exact (OracleVerifier.nonAdaptiveKnowledgeSoundness_iff V _ inputRelation outputRelation D
    _).mpr ⟨F.oracleStraightLineExtractor decode,
      (OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff V _ inputRelation
        outputRelation D _ _).mp
        (nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing F bounded D
          decode hrel)⟩

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, round-by-round knowledge soundness of an oracle verifier implies its non-adaptive
knowledge soundness with error `k • e`. -/
theorem OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform
    {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrKnowledgeSoundnessUsing (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      draw ε)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles protocol path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundness (.ofStateless draw) inputRelation outputRelation D (k • e) :=
  AdversaryModel.knowledgeSoundness_mono
    (nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing h D decode hrel)
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end Oracle

end Interactive
