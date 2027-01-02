/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.EncodingCommitment
public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.BCS.General.SequentialOpening

/-!
# Opening a batch of claims one claim at a time

An evaluation protocol such as Basefold opens one claim `x(q) = a` about a committed message `x`.
This file builds from it an opening protocol for a batch of claims, which runs one opening per
claim, in order, on the same input oracles. An empty batch still needs a proof that the input
oracles commit to some message, so for it the prover sends the answer at a fixed query `q₀` and
opens that claim.

If the single openings are round-by-round knowledge sound for the claims about a message that the
input oracles commit to, and the input oracles commit to at most one message, the batch opening is
round-by-round knowledge sound for the batch. If the honest single openings surely accept, so does
the honest batch opening.

## Main definitions

* `AmbientOracleVerifier.keepInputs`: a verifier without output oracles, changed to output its
  input oracles, so that a later verifier can read them.
* `AmbientOracleVerifier.acceptMessage`: the verifier of one public message that accepts it.
* `ClaimOpening`: an opening protocol for single claims, with its honest prover and its verifier.
* `ClaimOpening.claimsSpec`, `ClaimOpening.claimsVerifier`, `ClaimOpening.claimsProver`: the
  opening of a batch of claims, one claim after the other.
* `ClaimOpening.claimsSpec_hasUniformChallenges`: the batch opening has uniform challenges if
  every single opening has.
* `ClaimOpening.claimsError`: its round-by-round error, the error of each single opening at its
  own challenges.
* `ClaimOpening.toBatchOpening`: the batch opening, in the form that
  `InteractiveCommitment.ofEncoding` takes.

## Main statements

* `OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness`: round-by-round knowledge soundness
  carries over along a map of input witnesses.
* `AmbientOracleVerifier.keepInputs_rbrKnowledgeSoundnessUsing`: keeping the input oracles carries
  a relation on them, and a witness for it, through the protocol.
* `ClaimOpening.claimsVerifier_rbrKnowledgeSoundnessUsing`: round-by-round knowledge soundness of
  the batch opening from that of the single openings.
* `ClaimOpening.claimsOpening_surelyAccepts`: the honest batch opening surely accepts if the honest
  single openings do.

## Implementation notes

* **Composition.** The batch verifier appends ambient verifiers with
  `AmbientOracleVerifier.append`. Each single opening but the last keeps its input oracles, and the
  next opening reads them. The soundness proof uses
  `OracleVerifier.rbrKnowledgeSoundnessUsing_append`, as the sequential opening phase does. Its
  intermediate relation asks the input oracles to commit to the witness and the witness to answer
  the remaining claims. Uniqueness of the committed message merges the witnesses of the parts.
* **Empty batches.** The batch opening of no claims sends the answer at the fixed query `q₀` and
  opens it. Its soundness needs only that the input oracles commit to the extracted witness.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-! ### Changing the input witness -/

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}

/-- **Changing the input witness.** If `V` is round-by-round knowledge sound from `relIn`, it is
round-by-round knowledge sound from `relIn'` with the same errors, provided that `f` maps every
witness in `relIn` to a witness in `relIn'` at the same statement. The extractor applies `f` to
the witness that the old extractor finds. -/
theorem rbrKnowledgeSoundnessUsing_mapWitness {WitIn WitIn' WitOut : Type}
    {V : OracleVerifier protocol S T In Out} {relIn : Set ((S × In.Data) × WitIn)}
    {relIn' : Set ((S × In.Data) × WitIn')}
    {relOut : Set (OracleVerifier.Output T Out × WitOut)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} (f : WitIn → WitIn')
    (hf : ∀ stmt w, (stmt, w) ∈ relIn → (stmt, f w) ∈ relIn')
    (h : V.rbrKnowledgeSoundnessUsing draw relIn relOut ε) :
    V.rbrKnowledgeSoundnessUsing draw relIn' relOut ε := by
  obtain ⟨F, hF⟩ := (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded
    _ _ _ _ _).mp h
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun stmt =>
    { WitRoot := F.Witness stmt (.root protocol) ()
      goodRoot := F.toFun stmt (.root protocol) ()
      extractRoot := fun w => (F.extractRoot stmt w).map f
      extractRoot_valid := fun w hw => ?_
      tree := F.toKnowledgeTree stmt (hF _) }
  obtain ⟨x, hx, hrel⟩ := F.emptyTranscript _ _ hw
  exact ⟨f x, by rw [hx]; rfl, hf _ _ hrel⟩

end OracleVerifier

/-! ### Verifiers that keep their input oracles -/

namespace AmbientOracleVerifier

section Generic

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {q : OracleProtocolSpec} {S T : Type}
  {In : OracleBundle}

/-- The verifier `V`, which has no output oracles, changed to output its input oracles. Its
decision is that of `V`. A verifier appended after it reads the same input oracles as `V`. -/
def keepInputs (V : AmbientOracleVerifier ambient q S T In OracleBundle.empty) :
    AmbientOracleVerifier ambient q S T In In where
  verify := V.verify
  outputMap _ v := OracleMap.fst In (oracleMessageBundle q v.path)

/-- Keeping the input oracles does not change the decision. -/
theorem keepInputs_verifyWith (V : AmbientOracleVerifier ambient q S T In OracleBundle.empty)
    (stmt : S) (v : ViewTranscript q) (data : (pathBundle In q v.path).Data) :
    V.keepInputs.verifyWith stmt v data = V.verifyWith stmt v data :=
  rfl

variable (ambient) in
/-- The verifier of a protocol with one public message of type `A`: it accepts every message. -/
def acceptMessage (A : Type) (In : OracleBundle) :
    AmbientOracleVerifier ambient (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)
      PUnit PUnit In OracleBundle.empty where
  verify _ _ := pure ⟨⟩
  outputMap _ _ := OracleMap.toEmpty _

/-- The verifier `acceptMessage` accepts. -/
theorem acceptMessage_verifyWith (A : Type) (stmt : PUnit)
    (v : ViewTranscript (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done))
    (data : (pathBundle In (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)
      v.path).Data) :
    (acceptMessage ambient A In).verifyWith stmt v data = pure ⟨⟩ :=
  congrArg OptionT.mk (simulateQ_pure _ _)

end Generic

variable {q : OracleProtocolSpec} {S : Type} {In : OracleBundle}

/-- **Keeping the input oracles keeps a relation on them.** Let `V` be round-by-round knowledge
sound from `relIn` to the trivial relation. Then `V.keepInputs` is round-by-round knowledge sound
with the same errors, from the relation that asks `relIn` of the statement and the first part of
the witness and `Q` of the input oracle data and the second part, to the relation `Q` on its
output oracles, which are the input oracles. -/
theorem keepInputs_rbrKnowledgeSoundnessUsing {X WO : Type}
    (V : AmbientOracleVerifier []ₒ q S PUnit In OracleBundle.empty)
    {relIn : Set ((S × In.Data) × X)} (Q : In.Data → WO → Prop)
    {draw : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {ε : ChallengeNode oracleRoles q → ℝ≥0∞}
    (h : V.toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε) :
    V.keepInputs.toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z : (S × In.Data) × (X × WO) | (z.1, z.2.1) ∈ relIn ∧ Q z.1.2 z.2.2}
      {z : OracleVerifier.Output PUnit In × WO | Q z.1.2 z.2} ε := by
  obtain ⟨F, hF⟩ := (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded
    _ _ _ _ _).mp h
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _
    fun (stmt : S × In.Data) =>
    { WitRoot := WO × F.Witness stmt (.root q) ()
      goodRoot := fun z => Q stmt.2 z.1 ∧ F.toFun stmt (.root q) () z.2
      extractRoot := fun z => (F.extractRoot stmt z.2).map fun x => (x, z.1)
      extractRoot_valid := fun z hz => ?_
      tree := RBRKnowledgeTree.pairWith (Q stmt.2) (fun _ => ⟨⟩) (fun tr w hw => ?_)
        (F.toKnowledgeTree stmt (hF _)) }
  · obtain ⟨x, hx, hrel⟩ := F.emptyTranscript _ _ hz.2
    exact ⟨(x, z.1), by rw [hx]; rfl, hrel, hz.1⟩
  · obtain ⟨out, hv, hQ⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp hw
    rw [toOracleVerifier_verifyWith] at hv
    refine ⟨hQ, (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mpr ⟨out, ?_, trivial⟩⟩
    rw [toOracleVerifier_verifyWith]
    exact hv

/-- The verifier `acceptMessage` is round-by-round knowledge sound from the relation that always
holds, with the witness `PUnit`, to the trivial relation. -/
theorem acceptMessage_rbrKnowledgeSoundnessUsing (A : Type) (In : OracleBundle)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (acceptMessage []ₒ A In).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      (Set.univ : Set ((PUnit × In.Data) × PUnit))
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun _ =>
    { WitRoot := PUnit
      goodRoot := fun _ => True
      extractRoot := fun _ => some ⟨⟩
      extractRoot_valid := fun _ _ => ⟨⟨⟩, rfl, trivial⟩
      tree := .messageKeep fun _ => .done (fun _ => ⟨⟩) fun _ _ => trivial }

end AmbientOracleVerifier

namespace BCS.General

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {In : OracleBundle} {X : Type}
  {I : OracleInterface X}

/-! ### Runs of appended openings -/

section Runs

/-- The honest prover of a protocol with one public message, which sends `a`. -/
def announceProver {A : Type} (a : A) :
    OracleProverStrategy (unifSpec + ambient)
      (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done) (fun _ => PUnit) :=
  pure ⟨a, pure ⟨⟩⟩

/-- The run of `announceProver a` ends with the transcript that holds `a`. -/
theorem runWithDraws_announceProver {A : Type} (a : A)
    (draw : ChallengeDraw (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)) :
    runWithDraws (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)
      (announceProver (ambient := ambient) a) draw = pure ⟨⟨a, ⟨⟩⟩, ⟨⟩, ()⟩ := by
  have h := runWithDraws_message (ambient := ambient) (pure (a, PUnit.unit)) draw pure
  rw [_root_.bind_pure] at h
  exact h

variable {q₁ : OracleProtocolSpec} {k : Path q₁ → OracleProtocolSpec}

/-- **Running two appended openings on the same input oracles.** The verdict of the combined
opening is the verdict of the first opening and, if it accepts, the verdict of the second. The
first verifier keeps its input oracles, and the second reads them. The second opening may depend on
the path of the first. -/
theorem runOpening_keepInputs_append {Mid : OracleTranscript q₁ → Type}
    (P₁ : OracleProverStrategy (unifSpec + ambient) q₁ Mid)
    (next : (tr : OracleTranscript q₁) → Mid tr →
      OracleProverStrategy (unifSpec + ambient) (k (toView q₁ tr).path) (fun _ => PUnit))
    (V₁ : AmbientOracleVerifier ambient q₁ PUnit PUnit In .empty)
    (V₂ : (path : Path q₁) → AmbientOracleVerifier ambient (k path) PUnit PUnit In .empty)
    (oracles : In.Data) (draw : ChallengeDraw (q₁.append k)) :
    runOpening (OracleProverStrategy.andThen q₁ k P₁ next)
      (V₁.keepInputs.append V₂ (.ofEmpty _ _)) oracles draw =
    (do
      let ⟨tr₁, mid, _⟩ ← runWithDraws q₁ P₁ draw.first
      let ⟨tr₂, _, _⟩ ← runWithDraws (k (toView q₁ tr₁).path) (next tr₁ mid)
        (draw.second (toView q₁ tr₁).path)
      liftCompRight (do
        let _ ← V₁.verifyWith ⟨⟩ (toView q₁ tr₁) (oracles, viewMessages q₁ tr₁)
        (V₂ (toView q₁ tr₁).path).verifyWith ⟨⟩ (toView _ tr₂) (oracles, viewMessages _ tr₂) :
          OptionT (OracleComp ambient) PUnit).run) := by
  refine Eq.trans ?_ (runWithDraws_andThen q₁ k P₁ next draw
    fun seen _ => liftCompRight (do
      let _ ← V₁.verifyWith ⟨⟩ seen.1.view (oracles, seen.1.messages)
      (V₂ seen.1.view.path).verifyWith ⟨⟩ seen.2.view (oracles, seen.2.messages) :
        OptionT (OracleComp ambient) PUnit).run)
  refine bind_congr fun z => ?_
  obtain ⟨tr, _, _⟩ := z
  dsimp only
  rw [AmbientOracleVerifier.append_verifyWith]
  rfl

variable {table : QueryImpl ambient Id}

/-- **Appended openings that surely accept.** If the first opening surely accepts, and the second
opening surely accepts after every possible run of the first, then the combined opening surely
accepts. The first verifier keeps its input oracles, and the second reads them. -/
theorem SurelyAccepts.keepInputs_append
    {P₁ : OracleProverStrategy (unifSpec + ambient) q₁ (fun _ => PUnit)}
    {next : (tr : OracleTranscript q₁) → PUnit →
      OracleProverStrategy (unifSpec + ambient) (k (toView q₁ tr).path) (fun _ => PUnit)}
    {V₁ : AmbientOracleVerifier ambient q₁ PUnit PUnit In .empty}
    {V₂ : (path : Path q₁) → AmbientOracleVerifier ambient (k path) PUnit PUnit In .empty}
    {oracles : In.Data} (h₁ : SurelyAccepts table P₁ V₁ oracles)
    (h₂ : ∀ (draw : ChallengeDraw q₁) (z : (_ : OracleTranscript q₁) × PUnit × Unit),
      z ∈ support (simulateQ (unifFwdAnswerImpl table) (runWithDraws q₁ P₁ draw)) →
      SurelyAccepts table (next z.1 z.2.1) (V₂ (toView q₁ z.1).path) oracles) :
    SurelyAccepts table (OracleProverStrategy.andThen q₁ k P₁ next)
      (V₁.keepInputs.append V₂ (.ofEmpty _ _)) oracles := by
  intro draw z hz
  rw [runOpening_keepInputs_append, simulateQ_bind] at hz
  obtain ⟨⟨tr₁, mid, u₁⟩, hz₁, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  dsimp only at hz
  rw [simulateQ_bind] at hz
  obtain ⟨⟨tr₂, u, u₂⟩, hz₂, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  dsimp only at hz
  rw [simulateQ_unifFwdAnswerImpl_liftCompRight, mem_support_pure_iff] at hz
  rw [hz, OptionT.run_bind, Option.elimM, evalWithAnswerFn_bind,
    h₁.verdict (z := ⟨tr₁, mid, u₁⟩) draw.first hz₁]
  exact (h₂ draw.first ⟨tr₁, mid, u₁⟩ hz₁).verdict (z := ⟨tr₂, u, u₂⟩) _ hz₂

/-- The opening with one public message, sent by `announceProver` and accepted by
`acceptMessage`, surely accepts. -/
theorem acceptMessage_surelyAccepts {A : Type} (a : A) (oracles : In.Data) :
    SurelyAccepts table (announceProver a) (AmbientOracleVerifier.acceptMessage ambient A In)
      oracles :=
  surelyAccepts_of_verifyWith fun _ _ => by
    rw [AmbientOracleVerifier.acceptMessage_verifyWith]
    exact evalWithAnswerFn_pure _ _

end Runs

/-! ### Batch answers -/

/-- Claimed answers `a` to the queries `q :: qs` are the answers of `x` when the first is the
answer to `q` and the others are the answers to `qs`. -/
theorem batch_answer_cons_iff {q : I.Query} {qs : List I.Query} {x : X}
    {a : I.batch.spec (q :: qs)} :
    a = I.batch.answer x (q :: qs) ↔
      a ⟨0, Nat.succ_pos _⟩ = I.answer x q ∧
        (fun i : Fin qs.length => a i.succ) = I.batch.answer x qs := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, hs⟩
    funext i
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => exact h0
    | succ j => exact congrFun hs ⟨j, Nat.lt_of_succ_lt_succ hi⟩

/-! ### Opening the claims of a batch one at a time -/

/-- **An opening protocol for single claims** `x(q) = a` about a message `x : X` with the
interface `I`. For the query `q` and the claimed answer `a`, the protocol is `spec q a`. The
honest prover knows the message, and the verifier reads the claim and queries the input oracles
`In`. -/
structure ClaimOpening (ambient : OracleSpec.{0, 0} ι) (In : OracleBundle) (X : Type)
    (I : OracleInterface X) where
  /-- The opening protocol for the claim that the answer to `q` is `a`. -/
  spec : (q : I.Query) → I.spec q → OracleProtocolSpec
  /-- The honest prover for the message `x` and the claim that the answer to `q` is `a`. -/
  prover : X → (q : I.Query) → (a : I.spec q) →
    OracleProverStrategy (unifSpec + ambient) (spec q a) (fun _ => PUnit)
  /-- The verifier for the claim that the answer to `q` is `a`. -/
  verifier : (q : I.Query) → (a : I.spec q) →
    AmbientOracleVerifier ambient (spec q a) PUnit PUnit In .empty

namespace ClaimOpening

/-- The protocol of one public message, the claimed answer at `q₀`. -/
abbrev announceSpec (q₀ : I.Query) : OracleProtocolSpec :=
  OracleProtocolSpec.message (I.spec q₀) fun _ => OracleProtocolSpec.done

/-- **The protocol of the batch opening** of the claimed answers `a` to the queries `qs`: the
openings of the claims one after the other. For no claims, the prover sends an answer at `q₀`,
and that claim is opened. -/
def claimsSpec (O : ClaimOpening ambient In X I) (q₀ : I.Query) :
    (qs : List I.Query) → I.batch.spec qs → OracleProtocolSpec
  | [], _ => (announceSpec q₀).append fun path => O.spec q₀ path.1
  | [q], a => O.spec q (a ⟨0, Nat.succ_pos _⟩)
  | q :: q' :: rest, a => (O.spec q (a ⟨0, Nat.succ_pos _⟩)).append fun _ =>
      claimsSpec O q₀ (q' :: rest) fun i => a i.succ

/-- The batch opening has uniform challenges if every single opening has. -/
@[instance_reducible]
def claimsSpec_hasUniformChallenges (O : ClaimOpening ambient In X I) (q₀ : I.Query)
    [h : ∀ q a, Choreo.HasUniformChallenges (O.spec q a)] :
    (qs : List I.Query) → (a : I.batch.spec qs) →
      Choreo.HasUniformChallenges (claimsSpec O q₀ qs a)
  | [], _ => Choreo.HasUniformChallenges.append (announceSpec q₀) (fun path => O.spec q₀ path.1)
  | [q], a => h q (a ⟨0, Nat.succ_pos _⟩)
  | q :: q' :: rest, a => @Choreo.HasUniformChallenges.append (O.spec q (a ⟨0, Nat.succ_pos _⟩))
      (fun _ => claimsSpec O q₀ (q' :: rest) fun i => a i.succ) (h q _)
      fun _ => claimsSpec_hasUniformChallenges O q₀ (q' :: rest) fun i => a i.succ

/-- **The verifier of the batch opening**: the verifiers of the single claims one after the other.
Each but the last keeps the input oracles for the next. For no claims, it accepts the answer
sent at `q₀` and runs the verifier of that claim. -/
def claimsVerifier (O : ClaimOpening ambient In X I) (q₀ : I.Query) :
    (qs : List I.Query) → (a : I.batch.spec qs) →
      AmbientOracleVerifier ambient (claimsSpec O q₀ qs a) PUnit PUnit In .empty
  | [], _ => (AmbientOracleVerifier.acceptMessage ambient (I.spec q₀) In).keepInputs.append
      (fun path => O.verifier q₀ path.1) (.ofEmpty _ _)
  | [q], a => O.verifier q (a ⟨0, Nat.succ_pos _⟩)
  | q :: q' :: rest, a => (O.verifier q (a ⟨0, Nat.succ_pos _⟩)).keepInputs.append
      (fun _ => claimsVerifier O q₀ (q' :: rest) fun i => a i.succ) (.ofEmpty _ _)

/-- **The honest prover of the batch opening** for the message `x`: the honest provers of the
single claims one after the other. For no claims, it sends the true answer at `q₀` and opens it. -/
def claimsProver (O : ClaimOpening ambient In X I) (q₀ : I.Query) (x : X) :
    (qs : List I.Query) → (a : I.batch.spec qs) →
      OracleProverStrategy (unifSpec + ambient) (claimsSpec O q₀ qs a) (fun _ => PUnit)
  | [], _ => OracleProverStrategy.andThen (announceSpec q₀) (fun path => O.spec q₀ path.1)
      (announceProver (I.answer x q₀)) fun tr _ => O.prover x q₀ (toView _ tr).path.1
  | [q], a => O.prover x q (a ⟨0, Nat.succ_pos _⟩)
  | q :: q' :: rest, a => OracleProverStrategy.andThen (O.spec q (a ⟨0, Nat.succ_pos _⟩))
      (fun _ => claimsSpec O q₀ (q' :: rest) fun i => a i.succ)
      (O.prover x q (a ⟨0, Nat.succ_pos _⟩))
      fun _ _ => claimsProver O q₀ x (q' :: rest) fun i => a i.succ

/-- **The round-by-round errors of the batch opening**, from the errors `ε q a` of the single
openings: the error of each single opening at its own challenges. The message sent for an empty
batch has no challenge. -/
def claimsError (O : ClaimOpening ambient In X I) (q₀ : I.Query)
    (ε : (q : I.Query) → (a : I.spec q) → ChallengeNode oracleRoles (O.spec q a) → ℝ≥0∞) :
    (qs : List I.Query) → (a : I.batch.spec qs) →
      ChallengeNode oracleRoles (claimsSpec O q₀ qs a) → ℝ≥0∞
  | [], _ => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (announceSpec q₀)
      (fun path => O.spec q₀ path.1) (fun _ => 0) fun path => ε q₀ path.1
  | [q], a => ε q (a ⟨0, Nat.succ_pos _⟩)
  | q :: q' :: rest, a => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
      (O.spec q (a ⟨0, Nat.succ_pos _⟩)) (fun _ => claimsSpec O q₀ (q' :: rest) fun i => a i.succ)
      (ε q (a ⟨0, Nat.succ_pos _⟩)) fun _ => claimsError O q₀ ε (q' :: rest) fun i => a i.succ

/-- **Round-by-round knowledge soundness of the batch opening.** Suppose the input oracles commit,
by `Commits`, to at most one message. Suppose that for every claim `x(q) = a` and at every
uniform draw, the single opening verifier is round-by-round knowledge sound with the error
`ε q a`, from the relation that asks the input oracles to commit to the witness and the witness to
answer `a` at `q`. Then for every batch of claims and at every uniform draw, the batch verifier is
round-by-round knowledge sound with the error `claimsError`, from the relation that asks the input
oracles to commit to the witness and the witness to have all the claimed answers. -/
theorem claimsVerifier_rbrKnowledgeSoundnessUsing (O : ClaimOpening []ₒ In X I) (q₀ : I.Query)
    (Commits : In.Data → X → Prop) (hunique : ∀ d x x', Commits d x → Commits d x' → x = x')
    (ε : (q : I.Query) → (a : I.spec q) → ChallengeNode oracleRoles (O.spec q a) → ℝ≥0∞)
    (hsingle : ∀ (q : I.Query) (a : I.spec q) (draw : ChallengeDraw (O.spec q a)),
      draw.IsUniform →
      (O.verifier q a).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
        {z | Commits z.1.2 z.2 ∧ a = I.answer z.2 q}
        (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) (ε q a)) :
    (qs : List I.Query) → (a : I.batch.spec qs) →
      (draw : ChallengeDraw (claimsSpec O q₀ qs a)) → draw.IsUniform →
      (claimsVerifier O q₀ qs a).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
        {z | Commits z.1.2 z.2 ∧ a = I.batch.answer z.2 qs}
        (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
        (claimsError O q₀ ε qs a)
  | [], a, draw, hdraw => by
    have hfirst := AmbientOracleVerifier.keepInputs_rbrKnowledgeSoundnessUsing
      (AmbientOracleVerifier.acceptMessage []ₒ (I.spec q₀) In) Commits
      (AmbientOracleVerifier.acceptMessage_rbrKnowledgeSoundnessUsing _ _ draw.first fun _ => 0)
    have hrest := fun path : Path (announceSpec (I := I) q₀) =>
      OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput
        (relIn' := {z : OracleVerifier.Output PUnit In × X | Commits z.1.2 z.2})
        (by intro _ hz; exact hz.1) (hsingle q₀ path.1 (draw.second path) (hdraw.second path))
    have happend := OracleVerifier.rbrKnowledgeSoundnessUsing_append _ _
      (OracleVerifier.appendUnitCompatibility _ _) (OracleVerifier.acceptsOfPUnit _)
      hfirst hrest
    have hcongr := OracleVerifier.rbrKnowledgeSoundnessUsing_congr
      (fun stmt v data => (AmbientOracleVerifier.toOracleVerifier_append_verifyWith _ _
        stmt v data).symm) (fun _ _ => rfl) (ChallengeDraw.combine_first_second draw) happend
    refine OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness Prod.snd
      (fun _ _ hw => ?_) hcongr
    exact ⟨hw.2, funext fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | [q], a, draw, hdraw => by
    refine OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput (fun _ hz => ?_)
      (hsingle q _ draw hdraw)
    exact ⟨hz.1, batch_answer_cons_iff.mpr
      ⟨hz.2, funext fun i => absurd i.isLt (Nat.not_lt_zero _)⟩⟩
  | q :: q' :: rest, a, draw, hdraw => by
    have hfirst := AmbientOracleVerifier.keepInputs_rbrKnowledgeSoundnessUsing
      (O.verifier q (a ⟨0, Nat.succ_pos _⟩))
      (fun d x => Commits d x ∧
        (fun i : Fin (q' :: rest).length => a i.succ) = I.batch.answer x (q' :: rest))
      (hsingle q _ draw.first hdraw.first)
    have hrest := fun path =>
      claimsVerifier_rbrKnowledgeSoundnessUsing O q₀ Commits hunique ε hsingle (q' :: rest)
        (fun i => a i.succ) (draw.second path) (hdraw.second path)
    have happend := OracleVerifier.rbrKnowledgeSoundnessUsing_append _ _
      (OracleVerifier.appendUnitCompatibility _ _) (OracleVerifier.acceptsOfPUnit _)
      hfirst hrest
    have hcongr := OracleVerifier.rbrKnowledgeSoundnessUsing_congr
      (fun stmt v data => (AmbientOracleVerifier.toOracleVerifier_append_verifyWith _ _
        stmt v data).symm) (fun _ _ => rfl) (ChallengeDraw.combine_first_second draw) happend
    refine OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness Prod.fst
      (fun stmt w hw => ?_) hcongr
    obtain ⟨x₁, x₂⟩ := w
    obtain ⟨⟨hc₁, ha₁⟩, hc₂, ha₂⟩ := hw
    dsimp only at hc₁ ha₁ hc₂ ha₂
    obtain rfl := hunique _ _ _ hc₂ hc₁
    exact ⟨hc₁, batch_answer_cons_iff.mpr ⟨ha₁, ha₂⟩⟩

variable {table : QueryImpl ambient Id}

/-- **The honest batch opening surely accepts** on the input oracle data `oracles`, for the true
answers of the message `x`, if the honest opening of every true single claim does. -/
theorem claimsOpening_surelyAccepts (O : ClaimOpening ambient In X I) (q₀ : I.Query) (x : X)
    (oracles : In.Data)
    (hsingle : ∀ q, SurelyAccepts table (O.prover x q (I.answer x q))
      (O.verifier q (I.answer x q)) oracles) :
    (qs : List I.Query) →
      SurelyAccepts table (claimsProver O q₀ x qs (I.batch.answer x qs))
        (claimsVerifier O q₀ qs (I.batch.answer x qs)) oracles
  | [] => SurelyAccepts.keepInputs_append (acceptMessage_surelyAccepts _ _)
      fun draw z hz => by
        rw [runWithDraws_announceProver, simulateQ_pure, mem_support_pure_iff] at hz
        subst hz
        exact hsingle q₀
  | [q] => hsingle q
  | q :: q' :: rest => SurelyAccepts.keepInputs_append (hsingle q) fun _ _ _ =>
      claimsOpening_surelyAccepts O q₀ x oracles hsingle (q' :: rest)

/-- **The batch opening** of a single-claim opening `O`, with the fixed query `q₀` for empty
batches, as a `BatchOpening`. -/
def toBatchOpening (O : ClaimOpening ambient In X I) (q₀ : I.Query) :
    BatchOpening ambient In X I where
  spec c := claimsSpec O q₀ c.1 c.2
  prover x c := claimsProver O q₀ x c.1 c.2
  verifier c := claimsVerifier O q₀ c.1 c.2

/-- Round-by-round knowledge soundness of `toBatchOpening`, for the claims `c`: the statement of
`claimsVerifier_rbrKnowledgeSoundnessUsing` for a batch given as a `Claim`. -/
theorem toBatchOpening_rbrKnowledgeSoundnessUsing (O : ClaimOpening []ₒ In X I) (q₀ : I.Query)
    (Commits : In.Data → X → Prop) (hunique : ∀ d x x', Commits d x → Commits d x' → x = x')
    (ε : (q : I.Query) → (a : I.spec q) → ChallengeNode oracleRoles (O.spec q a) → ℝ≥0∞)
    (hsingle : ∀ (q : I.Query) (a : I.spec q) (draw : ChallengeDraw (O.spec q a)),
      draw.IsUniform →
      (O.verifier q a).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
        {z | Commits z.1.2 z.2 ∧ a = I.answer z.2 q}
        (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) (ε q a))
    (c : Claim I) (draw : ChallengeDraw ((toBatchOpening O q₀).spec c)) (hdraw : draw.IsUniform) :
    ((toBatchOpening O q₀).verifier c).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z | Commits z.1.2 z.2 ∧ c.2 = I.batch.answer z.2 c.1}
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
      (claimsError O q₀ ε c.1 c.2) :=
  claimsVerifier_rbrKnowledgeSoundnessUsing O q₀ Commits hunique ε hsingle c.1 c.2 draw hdraw

/-- The honest opening of `toBatchOpening` surely accepts on true claims, if the honest opening of
every true single claim does. -/
theorem toBatchOpening_surelyAccepts (O : ClaimOpening ambient In X I) (q₀ : I.Query) (x : X)
    (oracles : In.Data)
    (hsingle : ∀ q, SurelyAccepts table (O.prover x q (I.answer x q))
      (O.verifier q (I.answer x q)) oracles)
    (queries : List I.Query) :
    SurelyAccepts table ((toBatchOpening O q₀).prover x ⟨queries, I.batch.answer x queries⟩)
      ((toBatchOpening O q₀).verifier ⟨queries, I.batch.answer x queries⟩) oracles :=
  claimsOpening_surelyAccepts O q₀ x oracles hsingle queries

end ClaimOpening

end BCS.General

end Interactive
