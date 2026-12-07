/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Basic
public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Security.Agreement

/-!
# Sequential composition and mode lifting for `Choreo`

This module defines sequential composition (`Choreo.bindPath`, `Choreo.bind`) for both `.plain`
and `.oracle` choreographies, plain-mode verifier agreement with `Verifier.append`, accept-only
and full oracle-verifier agreement with `OracleVerifier.append`, and mode lifting
(`Choreo.toOracleMode`) from `Protocol` to `OracleProtocol`.

## Main definitions

* `Choreo.bindPath`, `Choreo.bind`: sequential composition along `FreeM.append`.
* `OracleVerifier.AcceptAgrees`: agreement of `OracleVerifier.decisionOn` (without requiring
  `outputMap` to agree on rejecting transcripts).
* `Choreo.OutputCompatibility.ofSuffixStatementFree`: `OutputCompatibility` when the suffix
  `outputMap` ignores the intermediate statement.
* `Protocol.toOracle`, `Protocol.toOracleTranscript`, `Protocol.ofOracleTranscript`,
  `Choreo.toOracleMode`: lift plain protocols and `.plain` choreographies into `.oracle` mode.

## Main statements

* `Choreo.eval_bind`: evaluation of `s₁.bind s₂` on `Generic.Transcript.append tr₁ tr₂`.
* `Choreo.bind_verifier_eq_append`: plain-mode `Choreo.bind` compiles definitionally/propositionally
  to `Verifier.append`.
* `OracleVerifier.AcceptAgrees.toPlain_eq`, `OracleVerifier.AcceptAgrees.run_eq`,
  `OracleVerifier.AcceptAgrees.soundness_iff`, `OracleVerifier.AcceptAgrees.completeness_iff`,
  `OracleVerifier.AcceptAgrees.knowledgeSoundness_iff`,
  `OracleVerifier.AcceptAgrees.rbrSoundness_iff`,
  `OracleVerifier.AcceptAgrees.rbrKnowledgeSoundness_iff`: security transfer under accept-only
  agreement.
* `Choreo.bind_oracleVerifier_acceptAgrees_append`: `Choreo.bind` accept-agrees with
  `OracleVerifier.append` for every `OutputCompatibility`.
* `Choreo.bind_oracleVerifier_agrees_append`: `Choreo.bind` satisfies full `OracleVerifier.Agrees`
  when `compat` ignores the intermediate statement (`ofSuffixStatementFree`).
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### Accept-only agreement (`OracleVerifier.AcceptAgrees`) -/

namespace OracleVerifier

section AcceptAgrees

variable {StmtIn : Type} {protocol : OracleProtocol}
  {StmtOut : Type} {inputOracles outputOracles : OracleBundle}

/-- Accept-only agreement of two oracle verifiers on the same protocol tree: their `decisionOn`
results coincide on every input statement, input oracle data, and full transcript. Equivalently,
their `verifyWith` decisions agree everywhere, and their `outputMap.f` data agree on every
accepting transcript (without constraining `outputMap` on rejecting transcripts). -/
def AcceptAgrees (V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) :
    Prop :=
  ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
    V.decisionOn (stmt, data) tr = V'.decisionOn (stmt, data) tr

variable {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}

/-- Construct `AcceptAgrees` from agreement of `verifyWith` and conditional agreement of
`outputMap.f` on accepting transcripts. -/
theorem AcceptAgrees.of_verifyWith
    (hverify : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
      V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) =
        V'.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr))
    (hout : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol)
      (out : StmtOut),
      V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) = some out →
      (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
        (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr)) :
    AcceptAgrees V V' := by
  intro stmt data tr
  unfold OracleVerifier.decisionOn
  have hv := hverify stmt data tr
  cases h1 : V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) with
  | none =>
      rw [h1] at hv
      rw [← hv]
      rfl
  | some out =>
      have ho := hout stmt data tr out h1
      rw [h1] at hv
      rw [← hv, ho]

/-- Full `OracleVerifier.Agrees` implies `AcceptAgrees`. -/
theorem Agrees.toAcceptAgrees (h : Agrees V V') : AcceptAgrees V V' :=
  AcceptAgrees.of_verifyWith
    (fun stmt data tr => (h stmt data tr).1)
    (fun stmt data tr _ _ => (h stmt data tr).2)

/-- `AcceptAgrees` preserves `decisionOn`. -/
theorem AcceptAgrees.decisionOn_eq (h : AcceptAgrees V V')
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    V.decisionOn stmt tr = V'.decisionOn stmt tr :=
  h stmt.1 stmt.2 tr

/-- `AcceptAgrees` implies equality of the compiled plain verifiers `V.toPlain = V'.toPlain`. -/
theorem AcceptAgrees.toPlain_eq (h : AcceptAgrees V V') : V.toPlain = V'.toPlain := by
  have hv : V.toPlain.verify = V'.toPlain.verify := by
    funext stmt tr
    change OptionT.mk (pure (V.decisionOn stmt (protocol.ofPlainTranscript tr))) =
      OptionT.mk (pure (V'.decisionOn stmt (protocol.ofPlainTranscript tr)))
    rw [h.decisionOn_eq]
  calc
    V.toPlain = ⟨V.toPlain.verify⟩ := rfl
    _ = ⟨V'.toPlain.verify⟩ := congrArg Verifier.mk hv
    _ = V'.toPlain := rfl

/-- `AcceptAgrees` implies equal oracle runs against every prover. -/
theorem AcceptAgrees.run_eq (h : AcceptAgrees V V') (stmt : StmtIn) (data : inputOracles.Data)
    {ι : Type} {spec : OracleSpec ι}
    {ProverOut : OracleTranscript protocol → Type}
    (p : OracleProverStrategy spec protocol ProverOut) :
    V.run stmt data p = V'.run stmt data p := by
  simp only [OracleVerifier.run_eq]
  refine bind_congr fun r => ?_
  have hd :
      (V.verifyWith stmt (toView protocol r.1) (data, viewMessages protocol r.1)).map
          (fun t => (t, (V.outputMap stmt (toView protocol r.1)).f
            (data, viewMessages protocol r.1))) =
        (V'.verifyWith stmt (toView protocol r.1) (data, viewMessages protocol r.1)).map
          (fun t => (t, (V'.outputMap stmt (toView protocol r.1)).f
            (data, viewMessages protocol r.1))) :=
    h stmt data r.1
  rw [hd]

/-- `AcceptAgrees` preserves `validAcceptance`. -/
theorem AcceptAgrees.validAcceptance_iff (h : AcceptAgrees V V')
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance stmt tr outputLanguage ↔ V'.validAcceptance stmt tr outputLanguage := by
  simp only [OracleVerifier.validAcceptance, h.decisionOn_eq]

/-- `AcceptAgrees` preserves valid acceptance as a predicate. -/
theorem AcceptAgrees.validAcceptance_eq (h : AcceptAgrees V V')
    (outputLanguage : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles)) :
    (fun stmt tr => V.validAcceptance stmt tr (outputLanguage stmt tr)) =
      (fun stmt tr => V'.validAcceptance stmt tr (outputLanguage stmt tr)) := by
  funext stmt tr
  exact propext (h.validAcceptance_iff stmt tr _)

/-- `AcceptAgrees` preserves the classical adversary model. -/
theorem AcceptAgrees.classicalModel_eq (h : AcceptAgrees V V')
    {ProverOut : OracleTranscript protocol → Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)) :
    V.classicalModel (ProverOut := ProverOut) oracle = V'.classicalModel oracle := by
  simp only [OracleVerifier.classicalModel, h.run_eq]

/-- `AcceptAgrees` preserves extraction games. -/
theorem AcceptAgrees.extractionGame_eq (h : AcceptAgrees V V')
    {ProverOut WitOut : OracleTranscript protocol → Type} {WitIn : Type}
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data) (p : OracleProverStrategy unifSpec protocol ProverOut) :
    V.extractionGame readOut E stmt p = V'.extractionGame readOut E stmt p := by
  simp only [OracleVerifier.extractionGame, h.run_eq]

/-- `AcceptAgrees` transfers classical `OracleVerifier.soundness` directly via `toPlain_eq`. -/
theorem AcceptAgrees.soundness_iff (h : AcceptAgrees V V')
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      V'.soundness oracle inputLanguage outputLanguage ε := by
  rw [OracleVerifier.soundness, OracleVerifier.soundness, h.toPlain_eq]

/-- `AcceptAgrees` transfers classical-model soundness. -/
theorem AcceptAgrees.classicalModel_soundness_iff (h : AcceptAgrees V V')
    {ProverOut : OracleTranscript protocol → Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (verdict : (obs : Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles)) →
      Option (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) :
    (V.classicalModel oracle).soundness inputLanguage outputLanguage verdict ε ↔
      (V'.classicalModel oracle).soundness inputLanguage outputLanguage verdict ε := by
  rw [h.classicalModel_eq]

/-- `AcceptAgrees` transfers completeness for any honest prover. -/
theorem AcceptAgrees.completeness_iff (h : AcceptAgrees V V')
    {ProverOut : OracleTranscript protocol → Type} {WitIn WitOut : Type}
    [MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))]
    [DiscreteMeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))]
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (J : OutputJudgement (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))
      (OracleVerifier.Output StmtOut outputOracles) WitOut)
    (honestProver : StmtIn × inputOracles.Data → WitIn →
      OracleProverStrategy unifSpec protocol ProverOut)
    (ε : ℝ≥0∞) :
    completeness inputRelation outputRelation J
        (fun stmt w => 𝒟[oracle.experiment (V.run stmt.1 stmt.2 (honestProver stmt w))]) ε ↔
      completeness inputRelation outputRelation J
        (fun stmt w => 𝒟[oracle.experiment (V'.run stmt.1 stmt.2 (honestProver stmt w))]) ε := by
  simp only [h.run_eq]

/-- `AcceptAgrees` transfers `OracleReduction.completeness` for a shared honest prover. -/
theorem AcceptAgrees.oracleReduction_completeness_iff (h : AcceptAgrees V V')
    {WitIn WitOut : Type}
    (prover : OracleProver protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (ε : ℝ≥0∞) :
    (OracleReduction.mk prover V).completeness oracle inputRelation outputRelation ε ↔
      (OracleReduction.mk prover V').completeness oracle inputRelation outputRelation ε := by
  simp only [OracleReduction.completeness, OracleReduction.runOutcome, h.run_eq]

/-- `AcceptAgrees` transfers classical straight-line knowledge soundness. -/
theorem AcceptAgrees.knowledgeSoundness_iff (h : AcceptAgrees V V')
    {ProverOut WitOut : OracleTranscript protocol → Type} {WitIn DecodedWit : Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) :
    V.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε ↔
      V'.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε := by
  have hV := OracleVerifier.classicalKnowledgeSoundness_iff V oracle inputRelation outputRelation
    D ε
  have hV' := OracleVerifier.classicalKnowledgeSoundness_iff V' oracle inputRelation
    outputRelation D ε
  rw [hV, hV']
  unfold AdversaryModel.knowledgeSoundness
  apply exists_congr
  intro E
  change Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut at E
  simp only [OracleVerifier.classicalStraightLine, OracleVerifier.classicalModel,
    AdversaryModel.knowledgeSoundnessWith_ofFamily_iff, h.run_eq, h.extractionGame_eq]

/-- `AcceptAgrees` transfers round-by-round soundness. -/
theorem AcceptAgrees.rbrSoundness_iff (h : AcceptAgrees V V')
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrSoundness inputLanguage outputLanguage draw ε ↔
      V'.rbrSoundness inputLanguage outputLanguage draw ε := by
  rw [OracleVerifier.rbrSoundness_iff, OracleVerifier.rbrSoundness_iff, h.validAcceptance_eq]

/-- `AcceptAgrees` transfers round-by-round knowledge soundness. -/
theorem AcceptAgrees.rbrKnowledgeSoundness_iff (h : AcceptAgrees V V')
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol) (ε : PrefixError oracleRoles protocol) :
    V.rbrKnowledgeSoundness relIn relOut draw ε ↔
      V'.rbrKnowledgeSoundness relIn relOut draw ε := by
  have eq : (fun stmt tr wit => V.validAcceptance stmt tr {t | relOut stmt tr t wit}) =
      (fun stmt tr wit => V'.validAcceptance stmt tr {t | relOut stmt tr t wit}) := by
    funext stmt tr _
    exact propext (h.validAcceptance_iff stmt tr _)
  rw [OracleVerifier.rbrKnowledgeSoundness_iff, OracleVerifier.rbrKnowledgeSoundness_iff, eq]

end AcceptAgrees

end OracleVerifier

/-! ### Sequential composition of `Choreo` (`bindPath` and `bind`) -/

namespace Choreo

/-- Path-dependent sequential composition of choreographies. Its protocol index is definitionally
`FreeM.append p₁ p₂`. -/
def bindPath {m : Mode} {c : LiveCtx} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) :
    Choreo m c Out P R StmtOut (FreeM.append p₁ p₂) :=
  match m, c, P, p₁, s₁, p₂, s₂ with
  | _, _, _, _, .finish fwdMap body, _, s₂ =>
      .vprog body fun mid => (s₂ ⟨⟩ mid).mapBundle (c' := _) fwdMap
  | .plain, _, _, _, .send X msg k, p₂, s₂ =>
      .send X msg fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, _, .send X msg k, p₂, s₂ =>
      .send X msg fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, _, .sendOracleRaw X I msg k, p₂, s₂ =>
      .sendOracleRaw X I msg fun h =>
        (k h).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .plain, _, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .oracle, _, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | _, _, _, _, .prove step k, _, s₂ => .prove step (k.bindPath s₂)
  | _, _, _, _, .guard name ok k, _, s₂ => .guard name ok (k.bindPath s₂)
  | _, _, _, _, .vprog prog k, _, s₂ =>
      .vprog prog fun a => (k a).bindPath s₂

/-- Non-branching sequential composition (`FreeM.append p₁ (fun _ => p₂)`). -/
def bind {m : Mode} {c : LiveCtx} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ p₂ : m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂) :
    Choreo m c Out P R StmtOut (FreeM.append p₁ fun _ => p₂) :=
  s₁.bindPath fun _ => s₂

/-- `eval` of `s₁.bind s₂` on `Generic.Transcript.append tr₁ tr₂` runs `s₁.eval` on `tr₁`, then
`s₂.eval` on `tr₂` with the intermediate statement and intermediate oracle data. -/
theorem eval_bind : {m : Mode} → {c : LiveCtx} → {Mid Out : OracleBundle} →
    {P Q R StmtMid StmtOut : Type} → {p₁ p₂ : m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂) →
    (d : c.bundle.Data) → (tr₁ : Generic.Transcript m.roles p₁) →
    (tr₂ : Generic.Transcript m.roles p₂) →
    (s₁.bind s₂).eval d (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) =
      let (cs₁, midStmt, midData) := s₁.eval d tr₁
      let (cs₂, outStmt, outData) := (s₂ midStmt).eval midData tr₂
      (cs₁ ++ cs₂, outStmt, outData)
  | _, _, _, _, _, _, _, _, _, _, _, .finish fwdMap body, s₂, d, ⟨⟩, tr₂ => by
      change ((VProg.eval d body).1 ++
          (((s₂ (VProg.eval d body).2).mapBundle (c' := _) fwdMap).eval d tr₂).1,
        (((s₂ (VProg.eval d body).2).mapBundle (c' := _) fwdMap).eval d tr₂).2.1,
        (((s₂ (VProg.eval d body).2).mapBundle (c' := _) fwdMap).eval d tr₂).2.2) = _
      rw [eval_mapBundle]
      rfl
  | .plain, _, _, _, _, _, _, _, _, _, _, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind (k x) s₂ d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind (k x) s₂ d tr₁ tr₂
  | .oracle, c, _, _, _, _, _, _, _, _, _, .sendOracleRaw X I _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind (k (OracleMap.snd c.bundle (OracleBundle.of X I))) s₂ (d, x) tr₁ tr₂
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bind (k ch) s₂ d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bind (k ch) s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, .prove _ k, s₂, d, tr₁, tr₂ =>
      eval_bind k s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, .guard name ok k, s₂, d, tr₁, tr₂ => by
      have ih := eval_bind k s₂ d tr₁ tr₂
      unfold bind at ih ⊢
      simp only [bindPath, eval, ih, List.cons_append]
  | _, _, _, _, _, _, _, _, _, _, _, .vprog prog k, s₂, d, tr₁, tr₂ => by
      have ih := eval_bind (k (prog.eval d).2) s₂ d tr₁ tr₂
      unfold bind at ih ⊢
      simp only [bindPath, eval, ih, List.append_assoc]

/-! ### Plain-mode `bind`-to-`append` equality -/

/-- Plain-mode `Choreo.bind` has the exact same `verify` program as `Verifier.append`. -/
theorem bind_verifier_verify_eq
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ p₂ : Protocol}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : StmtMid → PlainChoreo Q R StmtOut p₂)
    (stmt : StmtIn) (tr : Transcript (p₁.append fun _ => p₂)) :
    (verifier (fun st => (s₁ st).bind s₂)).verify stmt tr =
      ((verifier s₁).append (fun _ => verifier s₂)).verify stmt tr := by
  apply OptionT.ext
  rw [← Generic.Transcript.append_split p₁ (fun _ => p₂) tr]
  set tr₁ := (Generic.Transcript.split p₁ (fun _ => p₂) tr).1
  set tr₂ := (Generic.Transcript.split p₁ (fun _ => p₂) tr).2
  rw [Verifier.append_verify_transcript]
  simp only [verifier, OptionT.run_bind, OptionT.run_mk, Option.elimM]
  rw [eval_bind]
  cases hc₁ : ((s₁ stmt).eval () tr₁).1.all Check.holds <;> simp [hc₁, List.all_append]

/-- Plain-mode `Choreo.bind` compiles to `(verifier s₁).append (fun _ => verifier s₂)`. -/
theorem bind_verifier_eq_append
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ p₂ : Protocol}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : StmtMid → PlainChoreo Q R StmtOut p₂) :
    verifier (fun st => (s₁ st).bind s₂) =
      (verifier s₁).append (fun _ => verifier s₂) := by
  have hv :
      (verifier (fun st => (s₁ st).bind s₂)).verify =
        ((verifier s₁).append (fun _ => verifier s₂)).verify := by
    funext stmt tr
    exact bind_verifier_verify_eq s₁ s₂ stmt tr
  calc
    verifier (fun st => (s₁ st).bind s₂) =
        ⟨(verifier (fun st => (s₁ st).bind s₂)).verify⟩ := rfl
    _ = ⟨((verifier s₁).append (fun _ => verifier s₂)).verify⟩ := congrArg Verifier.mk hv
    _ = (verifier s₁).append (fun _ => verifier s₂) := rfl

/-! ### Oracle-mode `bind`-to-`append` agreement -/

/-- When `V₂`'s output map ignores the intermediate statement `mid`, `OutputCompatibility` avoids
running `V₁`'s decision program to recover `mid`; answering an output query still runs `m₂`
through `OracleVerifier.suffixRoute`. -/
def OutputCompatibility.ofSuffixStatementFree
    {In Mid Out : OracleBundle} {p₁ : OracleProtocol} {p₂ : Path p₁ → OracleProtocol}
    {StmtIn StmtMid StmtOut : Type}
    (V₁ : OracleVerifier p₁ StmtIn StmtMid In Mid)
    (V₂ : (path : Path p₁) → OracleVerifier (p₂ path) StmtMid StmtOut Mid Out)
    (m₂ : (path : Path p₁) → (v₂ : ViewTranscript (p₂ path)) →
      OracleMap (pathBundle Mid (p₂ path) v₂.path) Out)
    (hfree : ∀ path mid v₂, (V₂ path).outputMap mid v₂ = m₂ path v₂) :
    OracleVerifier.OutputCompatibility V₁ V₂ where
  outputMap stmt v :=
    (m₂ (Generic.Transcript.split p₁ p₂ v).1.path
      (Generic.Transcript.split p₁ p₂ v).2).comp (OracleVerifier.suffixRoute V₁ stmt v)
  agrees stmt v _ mid _ := by
    rw [hfree]
    rfl

private theorem bind_oracleVerifier_verify_pointwise
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ p₂ : OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (compat : OracleVerifier.OutputCompatibility
      (oracleVerifier s₁) (fun _ => oracleVerifier s₂))
    (stmt : StmtIn) (inData : In.Data)
    (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂) :
    let Vbind := oracleVerifier (fun st => (s₁ st).bind s₂)
    let Vapp := (oracleVerifier s₁).append (fun _ => oracleVerifier s₂) compat
    let tr := Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂
    Vbind.verifyWith stmt (toView _ tr) (inData, viewMessages _ tr) =
      Vapp.verifyWith stmt (toView _ tr) (inData, viewMessages _ tr) ∧
    (∀ out, Vbind.verifyWith stmt (toView _ tr) (inData, viewMessages _ tr) = some out →
      (Vbind.outputMap stmt (toView _ tr)).f (inData, viewMessages _ tr) =
        (Vapp.outputMap stmt (toView _ tr)).f (inData, viewMessages _ tr)) := by
  intro Vbind Vapp tr
  have hbind := oracleVerifier_verifyWith_eq (fun st => (s₁ st).bind s₂) stmt inData tr
  have hev := eval_bind (s₁ stmt) s₂ inData tr₁ tr₂
  have h1 := oracleVerifier_verifyWith_eq s₁ stmt inData tr₁
  have h2 := oracleVerifier_verifyWith_eq s₂ ((s₁ stmt).eval inData tr₁).2.1
    ((s₁ stmt).eval inData tr₁).2.2 tr₂
  have happ := OracleVerifier.append_verifyWith (oracleVerifier s₁)
    (fun _ => oracleVerifier s₂) compat stmt (toView _ tr) (inData, viewMessages _ tr)
  have hpref := OracleVerifier.prefixRoute_viewMessages
    (inputOracles := In) (protocol₂ := fun _ => p₂) inData tr₁ tr₂
  have hsvm := splitViewMessages_append p₁ (fun _ => p₂) tr₁ tr₂
  unfold splitViewMessages at hsvm
  have hprefPair :
      (⟨(Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).1,
        (OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)⟩ :
        (v₁ : ViewTranscript p₁) × (pathBundle In p₁ v₁.path).Data) =
      ⟨toView p₁ tr₁, (inData, viewMessages p₁ tr₁)⟩ := hpref
  have hprefV :
      (oracleVerifier s₁).verifyWith stmt
        (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).1
        ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      (oracleVerifier s₁).verifyWith stmt (toView p₁ tr₁) (inData, viewMessages p₁ tr₁) :=
    congrArg (fun z : (v₁ : ViewTranscript p₁) × (pathBundle In p₁ v₁.path).Data =>
      (oracleVerifier s₁).verifyWith stmt z.1 z.2) hprefPair
  have hprefOut :
      ((oracleVerifier s₁).outputMap stmt
        (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).1).f
        ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      ((s₁ stmt).eval inData tr₁).2.2 :=
    (congrArg (fun z : (v₁ : ViewTranscript p₁) × (pathBundle In p₁ v₁.path).Data =>
      ((oracleVerifier s₁).outputMap stmt z.1).f z.2) hprefPair).trans h1.2
  have hsuffPair :
      (⟨(Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).2,
        (OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr)).f
          (inData, viewMessages _ tr)⟩ :
        (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data) =
      ⟨toView p₂ tr₂, (((s₁ stmt).eval inData tr₁).2.2, viewMessages p₂ tr₂)⟩ := by
    have hm2 :
        (⟨(Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).2,
          ((splitOracleMessages p₁ (fun _ => p₂) (toView _ tr)).f (viewMessages _ tr)).2⟩ :
          (v₂ : ViewTranscript p₂) × (oracleMessageBundle p₂ v₂.path).Data) =
        ⟨toView p₂ tr₂, viewMessages p₂ tr₂⟩ :=
      congrArg (fun z : SplitViewMessages p₁ (fun _ => p₂) => z.2.2) hsvm
    change (⟨(Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).2,
      (((oracleVerifier s₁).outputMap stmt
          (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).1).f
          ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
            (inData, viewMessages _ tr)),
        ((splitOracleMessages p₁ (fun _ => p₂) (toView _ tr)).f (viewMessages _ tr)).2)⟩ :
      (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data) = _
    rw [hprefOut]
    exact congrArg (fun z : (v₂ : ViewTranscript p₂) × (oracleMessageBundle p₂ v₂.path).Data =>
      (⟨z.1, (((s₁ stmt).eval inData tr₁).2.2, z.2)⟩ :
        (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data)) hm2
  have hsuffV :
      (oracleVerifier s₂).verifyWith ((s₁ stmt).eval inData tr₁).2.1
        (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).2
        ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      (oracleVerifier s₂).verifyWith ((s₁ stmt).eval inData tr₁).2.1
        (toView p₂ tr₂) (((s₁ stmt).eval inData tr₁).2.2, viewMessages p₂ tr₂) :=
    congrArg (fun z : (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data =>
      (oracleVerifier s₂).verifyWith ((s₁ stmt).eval inData tr₁).2.1 z.1 z.2) hsuffPair
  have hsuffOut :
      ((oracleVerifier s₂).outputMap ((s₁ stmt).eval inData tr₁).2.1
        (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).2).f
        ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      ((oracleVerifier s₂).outputMap ((s₁ stmt).eval inData tr₁).2.1
        (toView p₂ tr₂)).f (((s₁ stmt).eval inData tr₁).2.2, viewMessages p₂ tr₂) :=
    congrArg (fun z : (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data =>
      ((oracleVerifier s₂).outputMap ((s₁ stmt).eval inData tr₁).2.1 z.1).f z.2) hsuffPair
  refine ⟨?_, ?_⟩
  · rw [hbind.1, hev, happ, hprefV, h1.1]
    cases hc1 : ((s₁ stmt).eval inData tr₁).1.all Check.holds
    · simp [hc1, List.all_append]
    · simp only [List.all_append, hc1, Bool.true_and, ite_true, Option.bind_some]
      rw [hsuffV, h2.1]
  · intro out hacc
    rw [hbind.2, hev]
    have hc1 : ((s₁ stmt).eval inData tr₁).1.all Check.holds = true := by
      rw [hbind.1, hev] at hacc
      cases h : ((s₁ stmt).eval inData tr₁).1.all Check.holds
      · simp [h, List.all_append] at hacc
      · rfl
    have hprefAcc : (oracleVerifier s₁).verifyWith stmt
        (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr)).1
        ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)) =
        some ((s₁ stmt).eval inData tr₁).2.1 := by
      rw [hprefV, h1.1, hc1]
      rfl
    have hag := compat.agrees stmt (toView _ tr) (inData, viewMessages _ tr)
      ((s₁ stmt).eval inData tr₁).2.1 hprefAcc
    change ((s₂ ((s₁ stmt).eval inData tr₁).2.1).eval ((s₁ stmt).eval inData tr₁).2.2 tr₂).2.2 =
      (compat.outputMap stmt (toView _ tr)).f (inData, viewMessages _ tr)
    rw [hag, hsuffOut, h2.2]

/-- Projecting `fun stmt => (s₁ stmt).bind s₂` always `AcceptAgrees` with
`(oracleVerifier s₁).append (fun _ => oracleVerifier s₂) compat` for every `OutputCompatibility`.
Hence every classical security notion (`soundness`, `completeness`, `knowledgeSoundness`,
`rbrSoundness`, `rbrKnowledgeSoundness`) transfers between them. -/
theorem bind_oracleVerifier_acceptAgrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ p₂ : OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (compat : OracleVerifier.OutputCompatibility
      (oracleVerifier s₁) (fun _ => oracleVerifier s₂)) :
    OracleVerifier.AcceptAgrees
      (oracleVerifier (fun st => (s₁ st).bind s₂))
      ((oracleVerifier s₁).append (fun _ => oracleVerifier s₂) compat) := by
  refine OracleVerifier.AcceptAgrees.of_verifyWith ?_ ?_
  · intro stmt inData tr
    rw [← Generic.Transcript.append_split p₁ (fun _ => p₂) tr]
    exact (bind_oracleVerifier_verify_pointwise s₁ s₂ compat stmt inData
      (Generic.Transcript.split p₁ (fun _ => p₂) tr).1
      (Generic.Transcript.split p₁ (fun _ => p₂) tr).2).1
  · intro stmt inData tr out hacc
    rw [← Generic.Transcript.append_split p₁ (fun _ => p₂) tr]
      at hacc ⊢
    exact (bind_oracleVerifier_verify_pointwise s₁ s₂ compat stmt inData
      (Generic.Transcript.split p₁ (fun _ => p₂) tr).1
      (Generic.Transcript.split p₁ (fun _ => p₂) tr).2).2 out hacc

/-- When the suffix `outputMap` ignores the intermediate statement `mid`
(`ofSuffixStatementFree`), `Choreo.bind` satisfies full `OracleVerifier.Agrees` with
`OracleVerifier.append` (both `verifyWith` and `outputMap.f` agree on every transcript, even
rejecting ones). -/
theorem bind_oracleVerifier_agrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ p₂ : OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (m₂ : (v₂ : ViewTranscript p₂) → OracleMap (pathBundle Mid p₂ v₂.path) Out)
    (hfree : ∀ mid v₂, (oracleVerifier s₂).outputMap mid v₂ = m₂ v₂) :
    OracleVerifier.Agrees
      (oracleVerifier (fun st => (s₁ st).bind s₂))
      ((oracleVerifier s₁).append (fun _ => oracleVerifier s₂)
        (OutputCompatibility.ofSuffixStatementFree
          (oracleVerifier s₁) (fun _ => oracleVerifier s₂) (fun _ => m₂) (fun _ => hfree))) := by
  intro stmt inData tr
  let compat := OutputCompatibility.ofSuffixStatementFree
    (oracleVerifier s₁) (fun _ => oracleVerifier s₂) (fun _ => m₂) (fun _ => hfree)
  rw [← Generic.Transcript.append_split p₁ (fun _ => p₂) tr]
  set tr₁ := (Generic.Transcript.split p₁ (fun _ => p₂) tr).1
  set tr₂ := (Generic.Transcript.split p₁ (fun _ => p₂) tr).2
  set tr' := Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂
  have hpt := bind_oracleVerifier_verify_pointwise s₁ s₂ compat stmt inData tr₁ tr₂
  refine ⟨hpt.1, ?_⟩
  have hbind := oracleVerifier_verifyWith_eq (fun st => (s₁ st).bind s₂) stmt inData tr'
  have hev := eval_bind (s₁ stmt) s₂ inData tr₁ tr₂
  have h1 := oracleVerifier_verifyWith_eq s₁ stmt inData tr₁
  have h2 := oracleVerifier_verifyWith_eq s₂ ((s₁ stmt).eval inData tr₁).2.1
    ((s₁ stmt).eval inData tr₁).2.2 tr₂
  have hpref := OracleVerifier.prefixRoute_viewMessages
    (inputOracles := In) (protocol₂ := fun _ => p₂) inData tr₁ tr₂
  have hsvm := splitViewMessages_append p₁ (fun _ => p₂) tr₁ tr₂
  unfold splitViewMessages at hsvm
  have hprefOut :
      ((oracleVerifier s₁).outputMap stmt
        (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr')).1).f
        ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr')).f
          (inData, viewMessages _ tr')) =
      ((s₁ stmt).eval inData tr₁).2.2 :=
    (congrArg (fun z : (v₁ : ViewTranscript p₁) × (pathBundle In p₁ v₁.path).Data =>
      ((oracleVerifier s₁).outputMap stmt z.1).f z.2) hpref).trans h1.2
  have hsuffPair :
      (⟨(Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr')).2,
        (OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr')).f
          (inData, viewMessages _ tr')⟩ :
        (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data) =
      ⟨toView p₂ tr₂, (((s₁ stmt).eval inData tr₁).2.2, viewMessages p₂ tr₂)⟩ := by
    have hm2 :
        (⟨(Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr')).2,
          ((splitOracleMessages p₁ (fun _ => p₂) (toView _ tr')).f (viewMessages _ tr')).2⟩ :
          (v₂ : ViewTranscript p₂) × (oracleMessageBundle p₂ v₂.path).Data) =
        ⟨toView p₂ tr₂, viewMessages p₂ tr₂⟩ :=
      congrArg (fun z : SplitViewMessages p₁ (fun _ => p₂) => z.2.2) hsvm
    change (⟨(Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr')).2,
      (((oracleVerifier s₁).outputMap stmt
          (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr')).1).f
          ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr')).f
            (inData, viewMessages _ tr')),
        ((splitOracleMessages p₁ (fun _ => p₂) (toView _ tr')).f (viewMessages _ tr')).2)⟩ :
      (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data) = _
    rw [hprefOut]
    exact congrArg (fun z : (v₂ : ViewTranscript p₂) × (oracleMessageBundle p₂ v₂.path).Data =>
      (⟨z.1, (((s₁ stmt).eval inData tr₁).2.2, z.2)⟩ :
        (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data)) hm2
  have hsuffOut :
      (m₂ (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr')).2).f
        ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr')).f
          (inData, viewMessages _ tr')) =
      (m₂ (toView p₂ tr₂)).f (((s₁ stmt).eval inData tr₁).2.2, viewMessages p₂ tr₂) :=
    congrArg (fun z : (v₂ : ViewTranscript p₂) × (pathBundle Mid p₂ v₂.path).Data =>
      (m₂ z.1).f z.2) hsuffPair
  rw [hbind.2, hev]
  change ((s₂ ((s₁ stmt).eval inData tr₁).2.1).eval ((s₁ stmt).eval inData tr₁).2.2 tr₂).2.2 =
    (m₂ (Generic.Transcript.split p₁ (fun _ => p₂) (toView _ tr')).2).f
      ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr')).f
        (inData, viewMessages _ tr'))
  rw [hsuffOut, ← hfree ((s₁ stmt).eval inData tr₁).2.1 (toView p₂ tr₂), h2.2]

end Choreo

/-! ### Lifting `.plain` protocols and choreographies into `.oracle` mode -/

namespace Protocol

/-- Embed a plain `Protocol` into `OracleProtocol` with zero `.oracle` moves. -/
def toOracle : Protocol → OracleProtocol
  | .pure u => .pure u
  | .liftBind (.message X) next => .liftBind (.message X) fun x => toOracle (next x)
  | .liftBind (.challenge C) next => .liftBind (.challenge C) fun _ => toOracle (next ⟨⟩)

@[simp] theorem toOracle_done : toOracle Protocol.done = OracleProtocol.done := rfl

@[simp] theorem toOracle_message (X : Type) (rest : X → Protocol) :
    toOracle (Protocol.message X rest) = OracleProtocol.message X fun x => toOracle (rest x) := rfl

@[simp] theorem toOracle_challenge (C : Type) (rest : Protocol) :
    toOracle (Protocol.challenge C rest) = OracleProtocol.challenge C (toOracle rest) := rfl

/-- Erasing `p.toOracle` recovers `p`. -/
@[simp] theorem toPlain_toOracle : (p : Protocol) → (toOracle p).toPlain = p
  | .pure () => rfl
  | .liftBind (.message _) next =>
      congrArg (Protocol.message _) (funext fun x => toPlain_toOracle (next x))
  | .liftBind (.challenge C) next => by
      simp only [toOracle, OracleProtocol.toPlain]
      congr 1
      funext u
      cases u
      exact toPlain_toOracle (next _)

/-- Map a transcript of `p` to an `OracleTranscript p.toOracle`. -/
def toOracleTranscript : (p : Protocol) → Transcript p → OracleTranscript (toOracle p)
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, toOracleTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, toOracleTranscript (next ⟨⟩) tr⟩

/-- Map an `OracleTranscript p.toOracle` back to a plain `Transcript p`. -/
def ofOracleTranscript : (p : Protocol) → OracleTranscript (toOracle p) → Transcript p
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, ofOracleTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, ofOracleTranscript (next ⟨⟩) tr⟩

@[simp] theorem ofOracleTranscript_toOracleTranscript : (p : Protocol) → (tr : Transcript p) →
    ofOracleTranscript p (toOracleTranscript p tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (ofOracleTranscript_toOracleTranscript (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
      congrArg (Sigma.mk c) (ofOracleTranscript_toOracleTranscript (next ⟨⟩) tr)

@[simp] theorem toOracleTranscript_ofOracleTranscript : (p : Protocol) →
    (tr : OracleTranscript (toOracle p)) →
    toOracleTranscript p (ofOracleTranscript p tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (toOracleTranscript_ofOracleTranscript (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
      congrArg (Sigma.mk c) (toOracleTranscript_ofOracleTranscript (next ⟨⟩) tr)

end Protocol

namespace Choreo

/-- Codomain type family for `toOracleModeAux`. The `.oracle` branch returns `PUnit.{2}` because
oracle scripts never invoke it; public because `toOracleMode` is `@[expose]`. -/
def ToOracleModeCod (c : LiveCtx) (Out : OracleBundle) (P Q StmtOut : Type) :
    (m : Mode) → m.Tree → Type 1
  | .plain, p => Choreo .oracle c Out P Q StmtOut (Protocol.toOracle p)
  | .oracle, _ => PUnit.{2}

/-- Mode-indexed worker for `toOracleMode` enabling structural recursion on `Choreo`. Public
because `toOracleMode` is `@[expose]`. -/
def toOracleModeAux {c : LiveCtx} {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → ToOracleModeCod c Out P Q StmtOut m p
  | .oracle, _, _ => PUnit.unit
  | .plain, _, .finish fwdMap body => .finish fwdMap body
  | .plain, _, .send X msg k => .send X msg fun x => toOracleModeAux (k x)
  | .plain, _, .challenge C k => .challenge C fun ch => toOracleModeAux (k ch)
  | .plain, _, .prove step k => .prove step (toOracleModeAux k)
  | .plain, _, .guard name ok k => .guard name ok (toOracleModeAux k)
  | .plain, _, .vprog prog k => .vprog prog fun a => toOracleModeAux (k a)

/-- Lift any `.plain` choreography into `.oracle` mode over `Protocol.toOracle p`. This enables
mixed plain-then-oracle and oracle-then-plain `Choreo.bind` compositions. -/
def toOracleMode {c : LiveCtx} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : Protocol}
    (s : Choreo .plain c Out P Q StmtOut p) :
    Choreo .oracle c Out P Q StmtOut (Protocol.toOracle p) :=
  toOracleModeAux s

private def EvalToOracleModeProp (c : LiveCtx) (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {p : m.Tree} → Choreo m c Out P Q StmtOut p → Prop
  | .oracle, _, _ => True
  | .plain, p, s =>
      ∀ (d : c.bundle.Data) (tr : Transcript p),
        (toOracleMode s).eval d (Protocol.toOracleTranscript p tr) = s.eval d tr

private theorem eval_toOracleModeAux {c : LiveCtx} {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {p : m.Tree} → (s : Choreo m c Out P Q StmtOut p) →
    EvalToOracleModeProp c Out P Q StmtOut s
  | .oracle, _, _ => trivial
  | .plain, _, .finish _ _ => fun _ ⟨⟩ => rfl
  | .plain, _, .send _ _ k => fun d ⟨x, tr⟩ => eval_toOracleModeAux (k x) d tr
  | .plain, _, .challenge _ k => fun d ⟨ch, tr⟩ => eval_toOracleModeAux (k ch) d tr
  | .plain, _, .prove _ k => fun d tr => eval_toOracleModeAux k d tr
  | .plain, _, .guard _ _ k => fun d tr => by
      simp only [toOracleMode, toOracleModeAux, eval,
        show (toOracleModeAux k).eval d (Protocol.toOracleTranscript _ tr) = k.eval d tr from
          eval_toOracleModeAux k d tr]
  | .plain, _, .vprog _ k => fun d tr => by
      simp only [toOracleMode, toOracleModeAux, eval,
        show (toOracleModeAux (k _)).eval d (Protocol.toOracleTranscript _ tr) = (k _).eval d tr
          from eval_toOracleModeAux (k _) d tr]

/-- `eval` of `s.toOracleMode` on `Protocol.toOracleTranscript p tr` matches `s.eval` on `tr`. -/
theorem eval_toOracleMode {c : LiveCtx} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : Protocol}
    (s : Choreo .plain c Out P Q StmtOut p) (d : c.bundle.Data) (tr : Transcript p) :
    s.toOracleMode.eval d (Protocol.toOracleTranscript p tr) = s.eval d tr :=
  eval_toOracleModeAux s d tr

/-- Evaluating `(oracleVerifier fun st => (s st).toOracleMode).verifyWith` on a lifted plain
transcript agrees with the plain `s.eval` checks and output statement. -/
theorem toOracleMode_oracleVerifier_verifyWith
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : Protocol}
    (s : StmtIn → Choreo .plain (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : Transcript p) :
    (oracleVerifier (fun st => (s st).toOracleMode)).verifyWith stmt
        (toView (Protocol.toOracle p) (Protocol.toOracleTranscript p tr))
        (inData, viewMessages (Protocol.toOracle p) (Protocol.toOracleTranscript p tr)) =
      (if ((s stmt).eval inData tr).1.all Check.holds then
        some ((s stmt).eval inData tr).2.1
      else none) := by
  have h := (oracleVerifier_verifyWith_eq (fun st => (s st).toOracleMode)
    stmt inData (Protocol.toOracleTranscript p tr)).1
  simpa only [eval_toOracleMode] using h

/-- `decisionOn` for `oracleVerifier (fun st => (s st).toOracleMode)` agrees with the plain
`Choreo.eval` check outcome, output statement, and output oracle data. -/
theorem toOracleMode_oracleVerifier_decisionOn
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : Protocol}
    (s : StmtIn → Choreo .plain (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : Transcript p) :
    (oracleVerifier (fun st => (s st).toOracleMode)).decisionOn (stmt, inData)
        (Protocol.toOracleTranscript p tr) =
      (if ((s stmt).eval inData tr).1.all Check.holds then
        some (((s stmt).eval inData tr).2.1, ((s stmt).eval inData tr).2.2)
      else none) := by
  have h := oracleVerifier_decisionOn_eq (fun st => (s st).toOracleMode)
    stmt inData (Protocol.toOracleTranscript p tr)
  simpa only [eval_toOracleMode] using h

/-- For a `PlainChoreo`, `toOracleMode` preserves the plain `Verifier` acceptance decision. -/
theorem toOracleMode_verifier_verify_eq {StmtIn P Q StmtOut : Type} {p : Protocol}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (tr : Transcript p) :
    (pure (((oracleVerifier (fun st => (s st).toOracleMode)).decisionOn (stmt, ())
        (Protocol.toOracleTranscript p tr)).map Prod.fst) :
        OracleComp ([]ₒ : OracleSpec PEmpty.{1}) (Option StmtOut)) =
      ((verifier s).verify stmt tr).run := by
  rw [toOracleMode_oracleVerifier_decisionOn, verifier_verify_eq]
  cases ((s stmt).eval () tr).1.all Check.holds <;> simp

end Choreo

end Interactive
