/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.CommitmentCorrectness
public import ArkLib.Interactive.BCS.General.CommitmentSecurityInstances
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Security.RunPrivateDraws

/-!
# Interactive commitments that send an encoding

Many interactive commitments in the oracle model commit to a message by sending an encoding of it
as one oracle message, and open claims about the message with an interactive proof that queries
the encoding. Basefold sends the Reed–Solomon-like codeword of a multilinear polynomial, and WHIR
sends the interleaved codeword of the polynomial's coefficient table. This file builds such a
commitment from an encoding map and an opening protocol, and states its correctness and
round-by-round security in terms of the opening protocol alone.

The opening protocols of both instances come from Choreo scripts. The second part of this file
turns a script into the prover and verifier of an opening, and carries the script's perfect
completeness and round-by-round knowledge soundness over to them.

## Main definitions

* `BatchOpening`: an opening protocol for a batch of claims about a message, with its honest
  prover and its verifier, which reads given input oracles.
* `InteractiveCommitment.ofEncoding`: the commitment that sends an encoding of the message as one
  oracle message and opens with a batch opening.
* `InteractiveCommitment.encodingRelation`: the commitment relation in which a checkpoint commits
  to the messages that a predicate accepts for its oracle message. Binding never fails.
* `SurelyAccepts`: every run of an honest opening is accepted, at every challenge draw.
* `scriptOpenVerifier`, `scriptOpenProver`: the verifier and the honest prover of an opening given
  by a Choreo script.

## Main statements

* `InteractiveCommitment.ofEncoding_correct`: if every honest opening of true claims surely
  accepts, the commitment is correct with error zero.
* `InteractiveCommitment.ofEncoding_rbrSecure`: if the predicate accepts at most one message for
  each word, and the opening verifier is round-by-round knowledge sound from the claims about some
  accepted message, the commitment is round-by-round secure with zero binding error.
* `scriptOpenVerifier_rbrKnowledgeSoundnessUsing`: round-by-round knowledge soundness of a script
  carries over to its opening verifier.
* `scriptOpening_surelyAccepts`: a perfectly complete script gives an opening that surely accepts
  on inputs in its input relation.
* `SurelyAccepts.passThrough`: passing through no extra input oracles keeps sure acceptance.
* `perfectlyComplete_const`: a perfectly complete script stays perfectly complete at a fixed input
  statement.

## Implementation notes

* **The oracles of an opening.** The opening verifier of `ofEncoding` reads the one oracle message
  of the commit phase, so its input oracles are `encodingBundle M J`, which is the bundle of oracle
  messages of the commit phase by definition.
* **Sure acceptance.** `SurelyAccepts` asks for acceptance on every possible outcome, at every
  draw of the challenges and a fixed table of ambient answers. A perfectly complete script has
  this property, and it gives correctness with error zero.
* **Scripts.** A script's prover makes only uniform queries. `scriptOpenProver` lifts them into
  the left summand of `unifSpec + ambient`, and `scriptOpenVerifier` embeds the script's oracle
  verifier, which makes no ambient query.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-! ### Openings that surely accept -/

section SurelyAccepts

variable {q : OracleProtocolSpec} {In : OracleBundle}

/-- The honest prover `P` and the verifier `V` of an opening **surely accept** on the input oracle
data `oracles` when the ambient oracle answers from `table`: at every draw of the challenges, every
possible verdict of the opening is acceptance. -/
def SurelyAccepts (table : QueryImpl ambient Id)
    (P : OracleProverStrategy (unifSpec + ambient) q (fun _ => PUnit))
    (V : AmbientOracleVerifier ambient q PUnit PUnit In .empty) (oracles : In.Data) : Prop :=
  ∀ draw : ChallengeDraw q, ∀ z ∈ support (simulateQ (unifFwdAnswerImpl table)
    (runOpening P V oracles draw)), z = some ⟨⟩

variable {table : QueryImpl ambient Id}
  {P : OracleProverStrategy (unifSpec + ambient) q (fun _ => PUnit)}
  {V : AmbientOracleVerifier ambient q PUnit PUnit In .empty} {oracles : In.Data}

/-- If an opening surely accepts, the verifier accepts every possible transcript of the honest
prover. -/
theorem SurelyAccepts.verdict (h : SurelyAccepts table P V oracles) (draw : ChallengeDraw q)
    {z : (_ : OracleTranscript q) × PUnit × Unit}
    (hz : z ∈ support (simulateQ (unifFwdAnswerImpl table) (runWithDraws q P draw))) :
    evalWithAnswerFn table (V.verifyWith ⟨⟩ (toView q z.1) (oracles, viewMessages q z.1)).run =
      some ⟨⟩ := by
  refine h draw _ ?_
  unfold runOpening
  rw [simulateQ_bind]
  refine (mem_support_bind_iff _ _ _).mpr ⟨z, hz, ?_⟩
  obtain ⟨tr, _, _⟩ := z
  rw [simulateQ_unifFwdAnswerImpl_liftCompRight]
  exact (mem_support_pure_iff _ _).mpr rfl

/-- An opening whose verifier accepts every view and every oracle message surely accepts. -/
theorem surelyAccepts_of_verifyWith
    (h : ∀ v messages, evalWithAnswerFn table (V.verifyWith ⟨⟩ v (oracles, messages)).run =
      some ⟨⟩) :
    SurelyAccepts table P V oracles := by
  intro draw z hz
  unfold runOpening at hz
  rw [simulateQ_bind] at hz
  obtain ⟨⟨tr, _, _⟩, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [simulateQ_unifFwdAnswerImpl_liftCompRight] at hz
  exact ((mem_support_pure_iff _ _).mp hz).trans (h _ _)

/-- A verdict that is acceptance on every possible outcome has error zero. -/
theorem one_sub_zero_le_of_support {program : ProbComp (Option PUnit)}
    (h : ∀ z ∈ support program, z = some ⟨⟩) :
    1 - 0 ≤ Pr{let verdict ← program}[verdict.isSome] := by
  refine tsub_le_self.trans (le_of_eq (Eq.symm ?_))
  rw [prEvent_eq_one_iff]
  intro z hz
  rw [h z hz]
  rfl

/-- An opening that surely accepts fails with probability zero at every draw. -/
theorem SurelyAccepts.one_sub_zero_le (h : SurelyAccepts table P V oracles)
    (draw : ChallengeDraw q) :
    1 - 0 ≤ Pr{let verdict ← simulateQ (unifFwdAnswerImpl table) <|
      runOpening P V oracles draw}[verdict.isSome] :=
  one_sub_zero_le_of_support (h draw)

/-- Extra input oracles that the verifier passes through do not change the verdict of an opening:
the run of `V.passThrough OracleBundle.empty` on `(oracles, ⟨⟩)` is the run of `V` on
`oracles`. -/
theorem runOpening_passThrough (table : QueryImpl ambient Id)
    (P : OracleProverStrategy (unifSpec + ambient) q (fun _ => PUnit))
    (V : AmbientOracleVerifier ambient q PUnit PUnit In .empty) (oracles : In.Data)
    (draw : ChallengeDraw q) :
    simulateQ (unifFwdAnswerImpl table)
        (runOpening P (V.passThrough OracleBundle.empty) (oracles, ⟨⟩) draw) =
      simulateQ (unifFwdAnswerImpl table) (runOpening P V oracles draw) := by
  unfold runOpening
  rw [simulateQ_bind, simulateQ_bind]
  refine bind_congr fun z => ?_
  obtain ⟨tr, _, _⟩ := z
  dsimp only
  rw [AmbientOracleVerifier.passThrough_verifyWith]

/-- If an opening surely accepts, it still surely accepts when its verifier passes through no
extra input oracles. -/
theorem SurelyAccepts.passThrough (h : SurelyAccepts table P V oracles) :
    SurelyAccepts table P (V.passThrough OracleBundle.empty) (oracles, ⟨⟩) := by
  intro draw z hz
  rw [runOpening_passThrough] at hz
  exact h draw z hz

end SurelyAccepts

/-! ### The commitment -/

/-- The input oracles of an opening of `InteractiveCommitment.ofEncoding`: the oracle message of
the commit phase, an encoding in `M` read through the interface `J`. -/
abbrev encodingBundle (M : Type) (J : OracleInterface M) : OracleBundle :=
  (OracleBundle.of M J).sum OracleBundle.empty

variable {X : Type} {I : OracleInterface X}

/-- **An opening protocol for batches of claims** about a message `x : X` with the interface `I`.
For claims `c`, the protocol is `spec c`. The honest prover knows the message, and the verifier
reads the claims and queries the input oracles `In`. -/
structure BatchOpening (ambient : OracleSpec.{0, 0} ι) (In : OracleBundle) (X : Type)
    (I : OracleInterface X) where
  /-- The opening protocol for the claims `c`. -/
  spec : Claim I → OracleProtocolSpec
  /-- The honest prover for the message `x` and the claims `c`. -/
  prover : X → (c : Claim I) →
    OracleProverStrategy (unifSpec + ambient) (spec c) (fun _ => PUnit)
  /-- The verifier for the claims `c`. -/
  verifier : (c : Claim I) → AmbientOracleVerifier ambient (spec c) PUnit PUnit In .empty

namespace InteractiveCommitment

variable (M : Type) (J : OracleInterface M) (encode : X → M)

/-- **The commitment that sends an encoding.** In the commit phase the prover sends `encode x`
as an oracle message read through `J`, and keeps nothing. The opening protocol for claims `c` is
the batch opening `O` for `c`, whose verifier queries the oracle message. -/
def ofEncoding (O : BatchOpening ambient (encodingBundle M J) X I) :
    InteractiveCommitment ambient X I where
  commitProtocolSpec := OracleProtocolSpec.oracle M J .done
  Aux _ := PUnit
  committer x := pure ⟨encode x, pure ⟨⟩⟩
  openProtocolSpec _ c := O.spec c
  openProver x _ _ c := O.prover x c
  openVerifier _ c := O.verifier c

variable {M J encode}

/-- **The commitment that sends an encoding is correct** with error zero if, for every message `x`
and every list of queries, the honest opening of the true answers surely accepts on the encoding
of `x`. -/
theorem ofEncoding_correct (O : BatchOpening ambient (encodingBundle M J) X I)
    (table : QueryImpl ambient Id)
    (h : ∀ (x : X) (queries : List I.Query) (oracles : (encodingBundle M J).Data),
      oracles.1 = encode x →
      SurelyAccepts table (O.prover x ⟨queries, I.batch.answer x queries⟩)
        (O.verifier ⟨queries, I.batch.answer x queries⟩) oracles) :
    (ofEncoding M J encode O).Correct table 0 := by
  intro x queries c commitDraw openDraw _ _
  refine one_sub_zero_le_of_support fun z hz => ?_
  have commit := runWithDraws_oracle (pure (encode x, PUnit.unit)) commitDraw fun z =>
    runOpening ((ofEncoding M J encode O).openProver x z.1 z.2.1 c)
      ((ofEncoding M J encode O).openVerifier (toView _ z.1) c) (viewMessages _ z.1)
      (openDraw z.1 z.2.1)
  have hprogram := congrArg (simulateQ (unifFwdAnswerImpl table))
    (commit.trans (LawfulMonad.pure_bind _ _))
  have hz' := cast (congrArg (fun program => z ∈ support program) hprogram) hz
  exact h x queries _ (by rfl) _ z hz'

/-- **The commitment relation of an encoding.** A checkpoint commits to every message that
`Close` accepts for its oracle message. Binding never fails. -/
def encodingRelation (O : BatchOpening ambient (encodingBundle M J) X I) (Close : M → X → Prop) :
    CommitmentRelation (ofEncoding M J encode O).Checkpoint X where
  commitsTo c x := Close c.1.1 x
  bindingBroken _ := False

/-- **The commitment that sends an encoding is round-by-round secure**, with zero binding error,
for the relation `encodingRelation O Close`. Two conditions suffice. First, `Close` accepts at
most one message for each word. Second, for all claims `c` and at every uniform draw, the opening
verifier is round-by-round knowledge sound with the error `ε c`, from the relation that asks the
witness to be accepted by `Close` for the oracle message and to have the claimed answers. -/
theorem ofEncoding_rbrSecure (O : BatchOpening []ₒ (encodingBundle M J) X I)
    (Close : M → X → Prop) (hunique : ∀ w x x', Close w x → Close w x' → x = x')
    (ε : (c : Claim I) → ChallengeNode oracleRoles (O.spec c) → ℝ≥0∞)
    (hopen : ∀ (c : Claim I) (draw : ChallengeDraw (O.spec c)), draw.IsUniform →
      (O.verifier c).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
        {z | Close z.1.2.1 z.2 ∧ c.2 = I.batch.answer z.2 c.1}
        (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) (ε c)) :
    (ofEncoding M J encode O).RbrSecure (encodingRelation O Close) 0 (fun _ c => ε c) where
  isBinding _ x x' _ hx hx' := hunique _ x x' hx hx'
  binding := rbrBinding_of_not_bindingBroken fun _ => id
  opening _ c draw hdraw :=
    OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput (fun _ hz => Or.inl hz)
      (hopen c draw hdraw)

end InteractiveCommitment

/-! ### Openings given by scripts -/

section Script

variable {p : OracleProtocolSpec} {In : OracleBundle} {W Q : Type}

/-- The verifier of an opening given by the Choreo script `s`: the oracle verifier of the script,
which makes no ambient query. -/
def scriptOpenVerifier (s : Choreo.OracleScript PUnit In PUnit OracleBundle.empty p W Q) :
    AmbientOracleVerifier ambient p PUnit PUnit In .empty :=
  .ofOracleVerifier (Choreo.oracleVerifier s)

/-- Answer a uniform query of a script's prover with the same query in the left summand of
`unifSpec + ambient`. -/
def liftUniformQueries : QueryImpl unifSpec (OracleComp (unifSpec + ambient)) :=
  ⟨fun t => liftCompLeft (QueryImpl.id' unifSpec t)⟩

/-- The honest prover of an opening given by the Choreo script `s`, on the input oracle data
`data` and the witness `wit`: the script's honest prover, with its output dropped and its uniform
queries lifted into `unifSpec + ambient`. -/
def scriptOpenProver (s : Choreo.OracleScript PUnit In PUnit OracleBundle.empty p W Q)
    (data : In.Data) (wit : W) :
    OracleProverStrategy (unifSpec + ambient) p (fun _ => PUnit) :=
  Generic.ProverStrategy.simulate liftUniformQueries
    (Strategy.mapOutput (fun _ _ => PUnit.unit) (Choreo.oracleProver s ⟨⟩ data wit))

/-- Without an ambient oracle, the opening verifier of a script, read as an oracle verifier, makes
the decision of the script's oracle verifier. -/
theorem scriptOpenVerifier_toOracleVerifier_verifyWith
    (s : Choreo.OracleScript PUnit In PUnit OracleBundle.empty p W Q) (stmt : PUnit)
    (v : ViewTranscript p) (data : (pathBundle In p v.path).Data) :
    (scriptOpenVerifier (ambient := []ₒ) s).toOracleVerifier.verifyWith stmt v data =
      (Choreo.oracleVerifier s).verifyWith stmt v data := by
  rw [AmbientOracleVerifier.toOracleVerifier_verifyWith, scriptOpenVerifier,
    AmbientOracleVerifier.ofOracleVerifier_verifyWith]
  rfl

/-- **Round-by-round knowledge soundness of a script opening.** If the oracle verifier of the
script `s` is round-by-round knowledge sound, so is its opening verifier, read as an oracle
verifier, with the same relations, draw and errors. -/
theorem scriptOpenVerifier_rbrKnowledgeSoundnessUsing
    (s : Choreo.OracleScript PUnit In PUnit OracleBundle.empty p W Q) {WitIn WitOut : Type}
    {relIn : Set ((PUnit × In.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output PUnit OracleBundle.empty × WitOut)}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : (Choreo.oracleVerifier s).rbrKnowledgeSoundnessUsing draw relIn relOut ε) :
    (scriptOpenVerifier (ambient := []ₒ) s).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      relIn relOut ε :=
  OracleVerifier.rbrKnowledgeSoundnessUsing_congr
    (fun stmt v data => (scriptOpenVerifier_toOracleVerifier_verifyWith s stmt v data).symm)
    (fun _ _ => rfl) rfl h

/-- At a fixed table, the run of a script opening is the run of the script's prover, with the
challenges drawn by `draw`, followed by the verdict of `V`. -/
theorem simulateQ_runOpening_scriptOpenProver (table : QueryImpl ambient Id)
    (s : Choreo.OracleScript PUnit In PUnit OracleBundle.empty p W Q) (data : In.Data) (wit : W)
    (V : AmbientOracleVerifier ambient p PUnit PUnit In .empty) (draw : ChallengeDraw p) :
    simulateQ (unifFwdAnswerImpl table) (runOpening (scriptOpenProver s data wit) V data draw) =
      (do
        let ⟨tr, _, _⟩ ← Interaction.TwoParty.Lens.run p
          (Strategy.mapOutput (fun _ _ => PUnit.unit) (Choreo.oracleProver s ⟨⟩ data wit))
          (sampler oracleRoles p draw)
        pure (evalWithAnswerFn table
          (V.verifyWith ⟨⟩ (toView p tr) (data, viewMessages p tr)).run)) := by
  unfold runOpening runWithDraws scriptOpenProver
  rw [simulateQ_bind, simulateQ_run_simulate_sampler]
  have himpl : (⟨fun t => simulateQ (unifFwdAnswerImpl table)
      ((liftUniformQueries (ambient := ambient)) t)⟩ : QueryImpl unifSpec ProbComp) =
      QueryImpl.id' unifSpec :=
    congrArg QueryImpl.mk (funext fun t => simulateQ_unifFwdAnswerImpl_liftCompLeft table _)
  have hdraw : (fun c => simulateQ (unifFwdAnswerImpl table)
      (liftCompLeft (extraSpec := ambient) (draw c))) = fun c => draw c :=
    funext fun c => simulateQ_unifFwdAnswerImpl_liftCompLeft table _
  rw [himpl, hdraw, Generic.ProverStrategy.simulate_id']
  refine bind_congr fun z => ?_
  obtain ⟨tr, _, _⟩ := z
  exact simulateQ_unifFwdAnswerImpl_liftCompRight table _

/-- **A perfectly complete script gives an opening that surely accepts.** If the script `s` is
perfectly complete from `relIn`, its honest opening on input oracle data `data` and a witness
`wit` with `((⟨⟩, data), wit) ∈ relIn` surely accepts. -/
theorem scriptOpening_surelyAccepts
    (s : Choreo.OracleScript PUnit In PUnit OracleBundle.empty p W Q)
    {relIn : Set ((PUnit × In.Data) × W)}
    {relOut : Set ((PUnit × OracleBundle.empty.Data) × Q)}
    (hc : Choreo.PerfectlyComplete s relIn relOut) (table : QueryImpl ambient Id)
    (data : In.Data) (wit : W) (hw : ((⟨⟩, data), wit) ∈ relIn) :
    SurelyAccepts table (scriptOpenProver s data wit) (scriptOpenVerifier s) data := by
  intro draw z hz
  rw [simulateQ_runOpening_scriptOpenProver, run_mapOutput_focal] at hz
  obtain ⟨w, hw', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [_root_.support_map] at hw'
  obtain ⟨⟨tr, out, u⟩, hmem, rfl⟩ := hw'
  rw [mem_support_pure_iff, scriptOpenVerifier,
    AmbientOracleVerifier.ofOracleVerifier_verifyWith] at hz
  subst hz
  obtain ⟨hverdict, -⟩ := hc (⟨⟩, data) wit hw ⟨tr, out,
    ((Choreo.oracleVerifier s).verifyWith ⟨⟩ (toView p tr) (data, viewMessages p tr)).map
      fun t => (t, ((Choreo.oracleVerifier s).outputMap ⟨⟩ (toView p tr)).f
        (data, viewMessages p tr))⟩ (by
    rw [← Choreo.oracleReduction_runOutcome_eq_jointRun]
    refine StatefulOracle.support_experiment_subset (StatefulOracle.ofStateless draw) _ ?_
    rw [OracleReduction.runOutcome, OracleVerifier.experiment_run_ofStateless]
    exact (mem_support_bind_iff _ _ _).mpr ⟨⟨tr, out, u⟩, hmem, (mem_support_pure_iff _ _).mpr rfl⟩)
  obtain ⟨t, ht, _⟩ := Option.map_eq_some_iff.mp hverdict
  exact ht.trans rfl

/-- **A script at a fixed input statement.** If the script `s` is perfectly complete from
`relIn`, the script that ignores its input statement and runs `s stmt` is perfectly complete from
the relation that asks the input oracles and the witness to satisfy `relIn` together with
`stmt`. -/
theorem perfectlyComplete_const {S T P R : Type} {Out : OracleBundle}
    {s : S → Choreo .oracle (.base In) Out P R T p}
    {relIn : Set ((S × In.Data) × P)} {relOut : Set ((T × Out.Data) × R)}
    (hc : Choreo.PerfectlyComplete s relIn relOut) (stmt : S) :
    Choreo.PerfectlyComplete (fun _ : PUnit => s stmt) {z | ((stmt, z.1.2), z.2) ∈ relIn}
      relOut :=
  fun x w hw obs hobs => hc (stmt, x.2) w hw obs hobs

end Script

end Interactive.BCS.General
