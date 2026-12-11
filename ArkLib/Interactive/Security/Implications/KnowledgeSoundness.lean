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
shows that such a verifier is knowledge sound in the classical straight-line sense
(`Security/KnowledgeSoundness.lean`), with the error of `Verifier.soundness_of_rbrSoundness`:
```text
⨆ path, ∑ c ∈ challengeNodesOn roles protocol path, ε c
```
The extractor does not rewind, draws no coins and makes no queries. After the verifier accepts, it
decodes the prover's output witness into an output witness of `F` and runs the backward maps of `F`
along the transcript (`KnowledgeStateFunction.extractAlong`).

The proof follows the soundness proof in `Implications/RoundByRound.lean`. Suppose that the verifier
accepts with a valid output and that extraction fails. Then some challenge on the transcript is
bad at the extracted witnesses (`extraction_failure_implies_badChallengeAlong`), and the prefix
event "a bad challenge has been drawn" goes from false to true along the transcript. The union
bound of the soundness proof charges each such first bad challenge its node error.

## Main definitions

* `KnowledgeStateFunction.straightLineExtractor` and
  `KnowledgeStateFunction.oracleStraightLineExtractor`: the straight-line extractors of a
  knowledge state function, for plain and for oracle verifiers. Both are computable.
* `KnowledgeStateFunction.extractOutcome`: the input witness that both extractors find at an
  outcome of a run.
* `SeenAlong` and `KnowledgeStateFunction.BadSeen`: the prefix event that some receiver move so
  far lies in the set of bad challenges at its node.

## Main statements

* `Verifier.classicalKnowledgeSoundnessWith_of_rbrKnowledgeSoundness`: a locally bounded
  knowledge state function `F` makes a plain verifier classically knowledge sound with the
  extractor `F.straightLineExtractor decode`.
  `Verifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness` is the form that starts from
  `Verifier.rbrKnowledgeSoundnessOfNodes`.
* `OracleVerifier.classicalKnowledgeSoundnessWith_of_rbrKnowledgeSoundness` and
  `OracleVerifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness`: the same for oracle
  verifiers, with the extractor `F.oracleStraightLineExtractor decode`.
* The `_uniform` forms bound the error by `k • e` when every node error is at most `e` and every
  path meets at most `k` challenges.
* `Verifier.prEvent_experiment_le_of_escape`: the union bound for the classical experiment of a
  plain verifier, for any prefix event whose first flip at each challenge is bounded by the node
  error.
* `AdversaryModel.knowledgeSoundnessWith_mono` and `AdversaryModel.knowledgeSoundness_mono`:
  knowledge soundness holds with every larger error.

## Implementation notes

* **Output witnesses.** The knowledge state function takes output witnesses of type `W stmt tr`,
  and an output witness is valid when `V.validAcceptance` holds for the output relation `relOut`.
  The classical definition reads the prover's output witness through an output decoder `D` and
  judges it with the output relation `outputRelation`. The map `decode` turns the witness that `D`
  gives into an output witness of `F`. The hypothesis `hrel` asks that the result is valid
  whenever the verifier accepts the output statement and the decoded witness is in
  `outputRelation`. With `W := fun _ _ => Unit` and `decode := fun _ _ _ => some ()`, `hrel` says
  that `outputRelation` implies `relOut` on accepted outputs.
* **The world.** For a plain verifier the classical experiment `world.prod (.ofStateless draw)`
  answers the ambient queries with the world `world` and draws every challenge fresh from `draw`.
  Round-by-round knowledge soundness is stated over `world.impl`, and both notions therefore
  judge acceptance over the same world. An oracle verifier queries only its input and message
  oracles, and its classical experiment `.ofStateless draw` has no world.
* **The prefix event.** The union bound of `Implications/RoundByRound.lean` needs a family of
  prefix events whose first flip at each challenge has probability at most the node error. The
  set `KnowledgeStateFunction.badChallenge` at a prefix quantifies over all later witnesses. It
  therefore covers every completion of the prefix. `BadSeen` holds once some receiver move of the
  prefix lies in that set. It flips at a challenge only when the challenge is in the set
  (`mem_of_seenAlong_flip`), and `LocallyBoundedOfNodes` bounds that probability. A challenge that
  is bad along the transcript at the extracted witnesses also lies in the set. Failed extraction
  on a valid output therefore makes `BadSeen` flip along the transcript
  (`KnowledgeStateFunction.escapeAlong_of_extractOutcome`).
* **Extraction time.** The extractor runs one backward map per move. The classical interface
  charges every straight-line extractor cost `0`, and this file bounds no running time.
  `RoundByRound/MeasuredExtraction.lean` attaches stage programs and budgets.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Bünz, B., Chiesa, A., Fenzi, G., and Wang, W., *Linear time accumulation
    schemes*][BCFW25]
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
    (owner roles a = .receiver ∧ history.1.1 ∈ bad (.root _) ⟨⟩) ∨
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
      (owner roles a = .receiver ∧ history.1.1 ∈ bad (.root _) ⟨⟩) ∨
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
    (bounded : F.BoundedAtOfNodes draw ε stmt) (a : P.A) (next : P.B a → FreeM P Unit)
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

/-- Suppose that the verdict `verdict` accepts, the decoder `D` gives an output witness in the
output relation, and `decode` maps it to a valid output witness of `F`. If extraction at the
outcome then finds no valid input witness, the bad challenges of `F` escape along the
transcript. -/
theorem escapeAlong_of_extractOutcome
    (F : KnowledgeStateFunction roles protocol StmtIn W (fun _ => WitIn) relIn validOutput)
    (D : Extractor.OutputDecoder (roles := roles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    {outputRelation : Set (StmtOut × DecodedWit)} (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (out : ProverOut tr) (verdict : Option StmtOut)
    (hrel : ∀ t w, verdict = some t → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ validOutput stmt tr d)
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
    obtain ⟨d, hd, hout⟩ := hrel verdict w rfl related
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
theorem AdversaryModel.knowledgeSoundnessWith_mono {E : I.Ext}
    (h : M.knowledgeSoundnessWith inputRelation outputRelation J I E ε budget) (hε : ε ≤ ε') :
    M.knowledgeSoundnessWith inputRelation outputRelation J I E ε' budget :=
  fun adv => ⟨(h adv).1, (h adv).2.1, (h adv).2.2.trans hε⟩

/-- Knowledge soundness with error `ε` holds with every larger error. -/
theorem AdversaryModel.knowledgeSoundness_mono
    (h : M.knowledgeSoundness inputRelation outputRelation J I ε budget) (hε : ε ≤ ε') :
    M.knowledgeSoundness inputRelation outputRelation J I ε' budget :=
  let ⟨E, hE⟩ := h
  ⟨E, knowledgeSoundnessWith_mono hE hε⟩

end Mono

/-! ### Plain verifiers -/

section Plain

variable {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtIn StmtOut : Type}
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

/-- A run of `V` gives an event probability at most the supremum, over shape paths, of the summed
node errors, under three conditions. First, the queries are answered by a stateful
implementation `H` that draws fresh challenges from `draw` (`FreshChallengesAt`). Second, the
first challenge that makes the prefix family `G` hold has probability at most its node error.
Third, the event has positive probability after the verifier's decision at a transcript only if
`G` escapes along that transcript. -/
theorem Verifier.prEvent_run_le_of_escape
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {σ : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (H : QueryImpl (ambient + challengeSpec plainRoles protocol) (StateT σ m))
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    (fresh : FreshChallengesAt H draw)
    (G : ∀ {t : Protocol}, (pathPrefix : Cursor.Spine protocol t) →
      PartialTranscriptAt plainRoles pathPrefix → Prop)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (localBound : ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (h : owner plainRoles a = .receiver) (history : PartialTranscriptAt plainRoles pathPrefix),
      Pr{let x ← sampleAt plainRoles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc plainRoles pathPrefix history x)] ≤
        ε (spineChallenge plainRoles pathPrefix h))
    (stmt : StmtIn) (event : Outcome plainRoles protocol ProverOut StmtOut → Prop)
    (escape : ∀ tr out st, 0 < Pr{let verdict ← (simulateQ
        (⟨fun q => H (.inl q)⟩ : QueryImpl ambient (StateT σ m))
        (V.verify stmt tr).run).run' st}[event ⟨tr, out, verdict⟩] →
      EscapeAlong plainRoles protocol G tr)
    (prover : ProverStrategy ambient protocol ProverOut) (st : σ) :
    Pr{let obs ← (simulateQ H (V.run stmt prover)).run' st}[event obs] ≤
      ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c := by
  let k : (tr : Transcript protocol) → ProverOut tr →
      OracleComp (ambient + challengeSpec plainRoles protocol)
        (Outcome plainRoles protocol ProverOut StmtOut) :=
    fun tr out => (fun v => (⟨tr, out, v⟩ : Outcome plainRoles protocol ProverOut StmtOut)) <$>
      OracleComp.liftComp (V.verify stmt tr).run (ambient + challengeSpec plainRoles protocol)
  have hrun : V.run stmt prover = Interaction.TwoParty.Lens.run protocol
      (Generic.ProverStrategy.simulate
        ⟨fun q => liftM ((ambient + challengeSpec plainRoles protocol).query (.inl q))⟩ prover)
      (sampler plainRoles protocol fun c => liftM ((ambient + challengeSpec plainRoles
        protocol).query (.inr c)))
        >>= fun r => k r.1 r.2.1 := by
    unfold Verifier.run
    refine bind_congr fun r => ?_
    exact LawfulMonad.bind_pure_comp _ _
  rw [hrun]
  refine prEvent_run_state_le H event protocol G draw ε _ k
    (fun c st event => by
      rw [simulateQ_spec_query]
      exact fresh st c event) localBound ?_ _ st
  intro tr out st hne
  by_contra hpos
  apply hne
  apply escape tr out st
  refine pos_iff_ne_zero.2 ?_
  have hdec := QueryImpl.simulateQ_liftComp_left_eq_of_apply H
    ⟨fun q => H (.inl q)⟩ (fun _ => rfl) (V.verify stmt tr).run
  simpa only [k, simulateQ_map, hdec, StateT.run'_eq, StateT.run_map, prEvent_map] using hpos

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

/-- `Verifier.prEvent_run_le_of_escape` for the classical experiment. The world `world` answers the
ambient queries, and every challenge is drawn fresh from `draw`. The event may hold only after an
escape of `G` at an outcome whose verdict, if it accepts, is a valid acceptance of `V` over
`world`. -/
theorem Verifier.prEvent_experiment_le_of_escape
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (G : ∀ {t : Protocol}, (pathPrefix : Cursor.Spine protocol t) →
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
      (∀ t, verdict = some t → V.validAcceptance world.impl stmt tr {out | out = t}) →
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
  exact Verifier.validAcceptance_of_mem_support hverdict rfl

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
have probability at most `ε c` under `draw`. Let `decode` turn the output witness that `D`
converts into an output witness of `F`, preserving the output relation on valid acceptances.
Then the straight-line extractor of `F` and `decode` makes `V` classically knowledge sound against
`world` with challenges drawn by `draw`, with error the supremum over shape paths of the summed
node errors. -/
theorem Verifier.classicalKnowledgeSoundnessWith_of_rbrKnowledgeSoundness (F : KState)
    (bounded : F.LocallyBoundedOfNodes draw ε)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.classicalKnowledgeSoundnessWith (world.prod (.ofStateless draw)) inputRelation
      outputRelation D (F.straightLineExtractor decode)
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  simp only [Verifier.classicalKnowledgeSoundnessWith, classicalStraightLine,
    Verifier.classicalModel, AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  intro stmt prover
  have marginal := classicalStraightLine_marginal WitIn V (world.prod (.ofStateless draw))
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
    (fun t w ht related => ?_) valid fail
  obtain ⟨d, hd, hout⟩ := hrel stmt tr t w (accepts t ht) related
  obtain ⟨state, accepted, final, hv, heq⟩ :=
    (V.validAcceptance_iff_support ..).mp (accepts t ht)
  exact ⟨d, hd, (V.validAcceptance_iff_support ..).mpr ⟨state, accepted, final, hv,
    heq.symm ▸ hout⟩⟩

/-- **Round-by-round knowledge soundness implies knowledge soundness.** If `V` is round-by-round
knowledge sound over the world `world`, with challenges drawn by `draw` and error `ε c` at each
node `c`, and the decoder `decode` preserves the output relation on valid acceptances, then `V`
is classically knowledge sound against `world` with challenges drawn by `draw`. The error is the
supremum over shape paths of the summed node errors. -/
theorem Verifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness [Nonempty world.State]
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut draw ε)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.classicalKnowledgeSoundness (world.prod (.ofStateless draw)) inputRelation outputRelation D
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨F.straightLineExtractor decode,
    classicalKnowledgeSoundnessWith_of_rbrKnowledgeSoundness F bounded D decode hrel⟩

/-- If every node error is at most `e` and every shape path meets at most `k` challenge nodes,
round-by-round knowledge soundness implies classical knowledge soundness with error `k • e`. -/
theorem Verifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform
    [Nonempty world.State] {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut draw ε)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.classicalKnowledgeSoundness (world.prod (.ofStateless draw)) inputRelation outputRelation D
      (k • e) :=
  AdversaryModel.knowledgeSoundness_mono
    (classicalKnowledgeSoundness_of_rbrKnowledgeSoundness h D decode hrel)
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end Plain

/-! ### Oracle verifiers -/

section Oracle

variable {protocol : OracleProtocol} {StmtIn StmtOut : Type}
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
`c` have probability at most `ε c` under `draw`. Let `decode` turn the output witness that `D`
converts into an output witness of `F`, preserving the output relation whenever `V` accepts with
that output. Then the straight-line oracle extractor of `F` and `decode` makes `V` classically
knowledge sound with challenges drawn by `draw`, with error the supremum over shape paths of the
summed node errors. -/
theorem OracleVerifier.classicalKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
    (F : OracleKState) (bounded : F.LocallyBoundedOfNodes draw ε)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.classicalKnowledgeSoundnessWith (.ofStateless draw) inputRelation outputRelation D
      (F.oracleStraightLineExtractor decode)
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) := by
  rw [OracleVerifier.classicalKnowledgeSoundnessWith_iff]
  simp only [OracleVerifier.classicalStraightLine, OracleVerifier.classicalModel,
    AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  intro stmt prover
  have marginal := OracleVerifier.classicalStraightLine_marginal WitIn V (.ofStateless draw)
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
  let spec := unifSpec + challengeSpec oracleRoles protocol
  let k : (tr : OracleTranscript protocol) → ProverOut tr →
      OracleComp spec
        (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) :=
    fun tr out => pure ⟨tr, out, V.decisionOn stmt tr⟩
  have hrun : V.run stmt.1 stmt.2 prover =
      TwoParty.Lens.run protocol (prover.simulate ⟨fun q => liftM (spec.query (.inl q))⟩)
        (sampler oracleRoles protocol fun c => liftM (spec.query (.inr c))) >>=
        fun r => k r.1 r.2.1 := by
    rw [OracleVerifier.run_eq]
    rfl
  rw [← prEvent_eq_evalDist_of_discrete, runEq, StatefulOracle.experiment_map, prEvent_map,
    experiment_ofStateless, hrun]
  refine prEvent_run_le (QueryImpl.id' unifSpec + draw) _ protocol
    (fun pathPrefix history => F.BadSeen stmt pathPrefix history) draw ε
    (fun c => liftM (spec.query (.inr c))) k ?_
    (fun a next pathPrefix h history =>
      F.prEvent_badSeen_flip_le (bounded stmt) a next pathPrefix h history) ?_ _
  · intro c event
    rw [simulateQ_spec_query]
    rfl
  · intro tr out hne
    classical
    simp only [k, simulateQ_pure, LawfulApplicative.map_pure, prEvent_pure_prop]
    refine ite_eq_right fun event => hne ?_
    exact F.escapeAlong_of_extractOutcome D decode stmt tr out (V.decisionOn stmt tr)
      (fun t w ht related => (hrel stmt tr t w ⟨t, ht, rfl⟩ related).imp fun d hd =>
        ⟨hd.1, t, ht, hd.2⟩) event.1 event.2

/-- **Round-by-round knowledge soundness of an oracle verifier implies its knowledge soundness.**
If the oracle verifier `V` is round-by-round knowledge sound with challenges drawn by `draw` and
error `ε c` at each node `c`, and the decoder `decode` preserves the output relation whenever `V`
accepts with that output, then `V` is classically knowledge sound with challenges drawn by `draw`.
The error is the supremum over shape paths of the summed node errors. -/
theorem OracleVerifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness
    (h : V.rbrKnowledgeSoundnessOfNodes (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      draw ε)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.classicalKnowledgeSoundness (.ofStateless draw) inputRelation outputRelation D
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) := by
  obtain ⟨F, bounded⟩ := (V.rbrKnowledgeSoundnessOfNodes_iff_nodes _ relOut draw ε).mp h
  exact (OracleVerifier.classicalKnowledgeSoundness_iff V _ inputRelation outputRelation D
    _).mpr ⟨F.oracleStraightLineExtractor decode,
      (OracleVerifier.classicalKnowledgeSoundnessWith_iff V _ inputRelation outputRelation D _
        _).mp (classicalKnowledgeSoundnessWith_of_rbrKnowledgeSoundness F bounded D decode hrel)⟩

/-- If every node error is at most `e` and every shape path meets at most `k` challenge nodes,
round-by-round knowledge soundness of an oracle verifier implies its classical knowledge soundness
with error `k • e`. -/
theorem OracleVerifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform
    {e : ℝ≥0∞} {k : ℕ}
    (h : V.rbrKnowledgeSoundnessOfNodes (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      draw ε)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr t w, V.validAcceptance stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles protocol path).card ≤ k) :
    V.classicalKnowledgeSoundness (.ofStateless draw) inputRelation outputRelation D (k • e) :=
  AdversaryModel.knowledgeSoundness_mono
    (classicalKnowledgeSoundness_of_rbrKnowledgeSoundness h D decode hrel)
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)

end Oracle

end Interactive
