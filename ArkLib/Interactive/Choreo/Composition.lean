/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Basic
public import ArkLib.Interactive.Oracle.Routing
public import ArkLib.Interactive.Security.Agreement

/-!
# Sequential composition and mode lifting for `Choreo`

This module defines sequential composition (`Choreo.bindPath`, `Choreo.bind`) for both `.plain`
and `.oracle` choreographies, plain-mode verifier equality with `Verifier.append`, decision-only
and full oracle-verifier agreement with `OracleVerifier.append`, and mode lifting
(`Choreo.toOracleMode`) from `Protocol` to `OracleProtocol`.

Generic infrastructure used here lives in its owning modules:
* `OracleVerifier.DecisionAgrees` in `ArkLib/Interactive/Security/Agreement.lean`.
* `OracleVerifier.OutputCompatibility.ofSuffixStatementFree` in
  `ArkLib/Interactive/Composition.lean`.
* `OracleVerifier.suffixRoute_viewMessages` in `ArkLib/Interactive/Oracle/Routing.lean`.
* `Protocol.toOracle`, `Protocol.toOracleTranscript`, `Protocol.ofOracleTranscript` in
  `ArkLib/Interactive/Oracle/ToPlain.lean`.

## Main definitions

* `Choreo.bindPath`, `Choreo.bind`: sequential composition along `FreeM.append`.
* `Choreo.toOracleMode`: lift any `.plain` choreography into `.oracle` mode over
  `Protocol.toOracle p`.

## Main statements

* `Choreo.eval_bindPath`, `Choreo.eval_bind`: evaluation of `s₁.bindPath s₂` and `s₁.bind s₂`
  on `Generic.Transcript.append tr₁ tr₂`.
* `Choreo.bindPath_verifier_eq_append`, `Choreo.bind_verifier_eq_append`: plain-mode `bindPath`
  and `bind` compile to `Verifier.append`.
* `Choreo.bindPath_oracleVerifier_decisionAgrees_append`,
  `Choreo.bind_oracleVerifier_decisionAgrees_append`: oracle-mode `bindPath` and `bind` satisfy
  `OracleVerifier.DecisionAgrees` with `OracleVerifier.append` for every `OutputCompatibility`.
* `Choreo.bindPath_oracleVerifier_agrees_append`, `Choreo.bind_oracleVerifier_agrees_append`:
  full `OracleVerifier.Agrees` with `OracleVerifier.append` when the suffix `outputMap.f` ignores
  the intermediate statement (`ofSuffixStatementFree`).
* `Choreo.eval_toOracleMode`, `Choreo.toOracleMode_oracleVerifier_verifyWith`,
  `Choreo.toOracleMode_oracleVerifier_decisionOn`,
  `Choreo.toOracleMode_oracleVerifier_decisionOn_map_fst`: evaluation and verifier correspondence
  for `toOracleMode`.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace Choreo

/-! ### Sequential composition of `Choreo` (`bindPath` and `bind`) -/

/-- Path-dependent sequential composition of choreographies. Its protocol index is definitionally
`FreeM.append p₁ p₂`. -/
def bindPath {m : Mode} {c : OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) :
    Choreo m c Out P R StmtOut (FreeM.append p₁ p₂) :=
  match m, c, P, p₁, s₁, p₂, s₂ with
  | _, _, _, _, .finish fwdMap body, _, s₂ =>
      .verifierStep body fun mid => (s₂ ⟨⟩ mid).mapBundle (c' := _) fwdMap
  | .plain, _, _, _, .send X msg k, p₂, s₂ =>
      .send X msg fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, _, .send X msg k, p₂, s₂ =>
      .send X msg fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, _, .sendOracleInterface X I msg k, p₂, s₂ =>
      .sendOracleInterface X I msg fun h =>
        (k h).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .plain, _, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .oracle, _, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | _, _, _, _, .proverStep step k, _, s₂ => .proverStep step (k.bindPath s₂)
  | _, _, _, _, .guard name ok k, _, s₂ => .guard name ok (k.bindPath s₂)
  | _, _, _, _, .verifierStep prog k, _, s₂ =>
      .verifierStep prog fun a => (k a).bindPath s₂

/-- Non-branching sequential composition (`FreeM.append p₁ (fun _ => p₂)`). -/
def bind {m : Mode} {c : OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ p₂ : m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂) :
    Choreo m c Out P R StmtOut (FreeM.append p₁ fun _ => p₂) :=
  s₁.bindPath fun _ => s₂

/-- `eval` of `s₁.bindPath s₂` on `Generic.Transcript.append tr₁ tr₂` runs `s₁.eval` on `tr₁`,
then `(s₂ tr₁.path midStmt).eval` on `tr₂` with the intermediate oracle data. -/
theorem eval_bindPath : {m : Mode} → {c : OracleScope} → {Mid Out : OracleBundle} →
    {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} → {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (d : c.bundle.Data) → (tr₁ : Generic.Transcript m.roles p₁) →
    (tr₂ : Generic.Transcript m.roles (p₂ tr₁.path)) →
    (s₁.bindPath s₂).eval d (Generic.Transcript.append p₁ p₂ tr₁ tr₂) =
      let (cs₁, midStmt, midData) := s₁.eval d tr₁
      let (cs₂, outStmt, outData) := (s₂ tr₁.path midStmt).eval midData tr₂
      (cs₁ ++ cs₂, outStmt, outData)
  | _, _, _, _, _, _, _, _, _, _, _, .finish fwdMap body, s₂, d, ⟨⟩, tr₂ => by
      change ((VerifierComp.eval d body).1 ++
          (((s₂ ⟨⟩ (VerifierComp.eval d body).2).mapBundle (c' := _) fwdMap).eval d tr₂).1,
        (((s₂ ⟨⟩ (VerifierComp.eval d body).2).mapBundle (c' := _) fwdMap).eval d tr₂).2.1,
        (((s₂ ⟨⟩ (VerifierComp.eval d body).2).mapBundle (c' := _) fwdMap).eval d tr₂).2.2) = _
      rw [eval_mapBundle]
      rfl
  | .plain, _, _, _, _, _, _, _, _, _, _, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bindPath (k x) (fun path => s₂ ⟨x, path⟩) d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bindPath (k x) (fun path => s₂ ⟨x, path⟩) d tr₁ tr₂
  | .oracle, c, _, _, _, _, _, _, _, _, _, .sendOracleInterface X I _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bindPath (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (fun path => s₂ ⟨⟨⟩, path⟩) (d, x) tr₁ tr₂
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, .proverStep _ k, s₂, d, tr₁, tr₂ =>
      eval_bindPath k s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, .guard name ok k, s₂, d, tr₁, tr₂ => by
      have ih := eval_bindPath k s₂ d tr₁ tr₂
      simp only [bindPath, eval, ih, List.cons_append]
  | _, _, _, _, _, _, _, _, _, _, _, .verifierStep prog k, s₂, d, tr₁, tr₂ => by
      have ih := eval_bindPath (k (prog.eval d).2) s₂ d tr₁ tr₂
      simp only [bindPath, eval, ih, List.append_assoc]

/-- `eval` of `s₁.bind s₂` on `Generic.Transcript.append tr₁ tr₂` runs `s₁.eval` on `tr₁`, then
`s₂.eval` on `tr₂` with the intermediate statement and intermediate oracle data. -/
theorem eval_bind {m : Mode} {c : OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ p₂ : m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂)
    (d : c.bundle.Data) (tr₁ : Generic.Transcript m.roles p₁)
    (tr₂ : Generic.Transcript m.roles p₂) :
    (s₁.bind s₂).eval d (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) =
      let (cs₁, midStmt, midData) := s₁.eval d tr₁
      let (cs₂, outStmt, outData) := (s₂ midStmt).eval midData tr₂
      (cs₁ ++ cs₂, outStmt, outData) :=
  eval_bindPath s₁ (fun _ => s₂) d tr₁ tr₂

/-! ### Plain-mode `bindPath` and `bind` equality with `Verifier.append` -/

/-- Plain-mode `Choreo.bindPath` has the exact same `verify` program as `Verifier.append`. -/
theorem bindPath_verifier_verify_eq
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ : Protocol} {p₂ : Path p₁ → Protocol}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → PlainChoreo Q R StmtOut (p₂ path))
    (stmt : StmtIn) (tr : Transcript (p₁.append p₂)) :
    (verifier (fun st => (s₁ st).bindPath s₂)).verify stmt tr =
      ((verifier s₁).append (fun path => verifier (s₂ path))).verify stmt tr := by
  apply OptionT.ext
  rw [← Generic.Transcript.append_split p₁ p₂ tr]
  rw [Verifier.append_verify_transcript]
  simp only [verifier, OptionT.run_bind, OptionT.run_mk, Option.elimM]
  rw [eval_bindPath]
  cases hc₁ : ((s₁ stmt).eval () (Generic.Transcript.split p₁ p₂ tr).1).1.all
      VerifierCheck.holds <;>
    simp [List.all_append, hc₁]

/-- Plain-mode `Choreo.bindPath` compiles to
`(verifier s₁).append (fun path => verifier (s₂ path))`. -/
theorem bindPath_verifier_eq_append
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ : Protocol} {p₂ : Path p₁ → Protocol}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → PlainChoreo Q R StmtOut (p₂ path)) :
    verifier (fun st => (s₁ st).bindPath s₂) =
      (verifier s₁).append (fun path => verifier (s₂ path)) := by
  have hv :
      (verifier (fun st => (s₁ st).bindPath s₂)).verify =
        ((verifier s₁).append (fun path => verifier (s₂ path))).verify := by
    funext stmt tr
    exact bindPath_verifier_verify_eq s₁ s₂ stmt tr
  calc
    verifier (fun st => (s₁ st).bindPath s₂) =
        ⟨(verifier (fun st => (s₁ st).bindPath s₂)).verify⟩ := rfl
    _ = ⟨((verifier s₁).append (fun path => verifier (s₂ path))).verify⟩ :=
        congrArg Verifier.mk hv
    _ = (verifier s₁).append (fun path => verifier (s₂ path)) := rfl

/-- Plain-mode `Choreo.bind` has the exact same `verify` program as `Verifier.append`. -/
theorem bind_verifier_verify_eq
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ p₂ : Protocol}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : StmtMid → PlainChoreo Q R StmtOut p₂)
    (stmt : StmtIn) (tr : Transcript (p₁.append fun _ => p₂)) :
    (verifier (fun st => (s₁ st).bind s₂)).verify stmt tr =
      ((verifier s₁).append (fun _ => verifier s₂)).verify stmt tr :=
  bindPath_verifier_verify_eq s₁ (fun _ => s₂) stmt tr

/-- Plain-mode `Choreo.bind` compiles to `(verifier s₁).append (fun _ => verifier s₂)`. -/
theorem bind_verifier_eq_append
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ p₂ : Protocol}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : StmtMid → PlainChoreo Q R StmtOut p₂) :
    verifier (fun st => (s₁ st).bind s₂) =
      (verifier s₁).append (fun _ => verifier s₂) :=
  bindPath_verifier_eq_append s₁ (fun _ => s₂)

/-! ### Oracle-mode `bindPath` and `bind` agreement with `OracleVerifier.append` -/

private theorem bindPath_oracleVerifier_verify_pointwise
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ : OracleProtocol} {p₂ : Path p₁ → OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    (compat : OracleVerifier.OutputCompatibility
      (oracleVerifier s₁) (fun path => oracleVerifier (s₂ path)))
    (stmt : StmtIn) (inData : In.Data)
    (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript (p₂ tr₁.path)) :
    let Vbind := oracleVerifier (fun st => (s₁ st).bindPath s₂)
    let Vapp := (oracleVerifier s₁).append (fun path => oracleVerifier (s₂ path)) compat
    let tr := Generic.Transcript.append p₁ p₂ tr₁ tr₂
    Vbind.verifyWith stmt (toView _ tr) (inData, viewMessages _ tr) =
      Vapp.verifyWith stmt (toView _ tr) (inData, viewMessages _ tr) ∧
    (∀ out, Vbind.verifyWith stmt (toView _ tr) (inData, viewMessages _ tr) = some out →
      (Vbind.outputMap stmt (toView _ tr)).f (inData, viewMessages _ tr) =
        (Vapp.outputMap stmt (toView _ tr)).f (inData, viewMessages _ tr)) := by
  intro Vbind Vapp tr
  have hbind := oracleVerifier_verifyWith_eq (fun st => (s₁ st).bindPath s₂) stmt inData tr
  have hev := eval_bindPath (s₁ stmt) s₂ inData tr₁ tr₂
  have h1 := oracleVerifier_verifyWith_eq s₁ stmt inData tr₁
  have h2 := oracleVerifier_verifyWith_eq (s₂ tr₁.path) ((s₁ stmt).eval inData tr₁).2.1
    ((s₁ stmt).eval inData tr₁).2.2 tr₂
  have happ := OracleVerifier.append_verifyWith (oracleVerifier s₁)
    (fun path => oracleVerifier (s₂ path)) compat stmt (toView _ tr) (inData, viewMessages _ tr)
  have hpref := OracleVerifier.prefixRoute_viewMessages
    (inputOracles := In) (protocol₂ := p₂) inData tr₁ tr₂
  have hsuff := OracleVerifier.suffixRoute_viewMessages (oracleVerifier s₁) stmt inData tr₁ tr₂
  have hprefPair :
      (⟨(Generic.Transcript.split p₁ p₂ (toView _ tr)).1,
        (OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)⟩ :
        (v₁ : ViewTranscript p₁) × (pathBundle In p₁ v₁.path).Data) =
      ⟨toView p₁ tr₁, (inData, viewMessages p₁ tr₁)⟩ := hpref
  have hprefV :
      (oracleVerifier s₁).verifyWith stmt
        (Generic.Transcript.split p₁ p₂ (toView _ tr)).1
        ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      (oracleVerifier s₁).verifyWith stmt (toView p₁ tr₁) (inData, viewMessages p₁ tr₁) :=
    congrArg (fun z : (v₁ : ViewTranscript p₁) × (pathBundle In p₁ v₁.path).Data =>
      (oracleVerifier s₁).verifyWith stmt z.1 z.2) hprefPair
  have hprefOut :
      ((oracleVerifier s₁).outputMap stmt
        (Generic.Transcript.split p₁ p₂ (toView _ tr)).1).f
        ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      ((s₁ stmt).eval inData tr₁).2.2 :=
    (congrArg (fun z : (v₁ : ViewTranscript p₁) × (pathBundle In p₁ v₁.path).Data =>
      ((oracleVerifier s₁).outputMap stmt z.1).f z.2) hprefPair).trans h1.2
  have hsuffPair :
      (⟨(Generic.Transcript.split p₁ p₂ (toView _ tr)).1.path,
        ⟨(Generic.Transcript.split p₁ p₂ (toView _ tr)).2,
          (OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr)).f
            (inData, viewMessages _ tr)⟩⟩ :
        (path₁ : Path p₁) × (v₂ : ViewTranscript (p₂ path₁)) ×
          (pathBundle Mid (p₂ path₁) v₂.path).Data) =
      ⟨tr₁.path, ⟨toView (p₂ tr₁.path) tr₂,
        (((s₁ stmt).eval inData tr₁).2.2, viewMessages (p₂ tr₁.path) tr₂)⟩⟩ := by
    simpa only [h1.2] using hsuff
  have hsuffV :
      (oracleVerifier (s₂ (Generic.Transcript.split p₁ p₂ (toView _ tr)).1.path)).verifyWith
        ((s₁ stmt).eval inData tr₁).2.1
        (Generic.Transcript.split p₁ p₂ (toView _ tr)).2
        ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      (oracleVerifier (s₂ tr₁.path)).verifyWith ((s₁ stmt).eval inData tr₁).2.1
        (toView (p₂ tr₁.path) tr₂)
        (((s₁ stmt).eval inData tr₁).2.2, viewMessages (p₂ tr₁.path) tr₂) :=
    congrArg (fun z : (path₁ : Path p₁) × (v₂ : ViewTranscript (p₂ path₁)) ×
        (pathBundle Mid (p₂ path₁) v₂.path).Data =>
      (oracleVerifier (s₂ z.1)).verifyWith ((s₁ stmt).eval inData tr₁).2.1 z.2.1 z.2.2) hsuffPair
  have hsuffOut :
      ((oracleVerifier (s₂ (Generic.Transcript.split p₁ p₂ (toView _ tr)).1.path)).outputMap
        ((s₁ stmt).eval inData tr₁).2.1
        (Generic.Transcript.split p₁ p₂ (toView _ tr)).2).f
        ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr)).f
          (inData, viewMessages _ tr)) =
      ((oracleVerifier (s₂ tr₁.path)).outputMap ((s₁ stmt).eval inData tr₁).2.1
        (toView (p₂ tr₁.path) tr₂)).f
        (((s₁ stmt).eval inData tr₁).2.2, viewMessages (p₂ tr₁.path) tr₂) :=
    congrArg (fun z : (path₁ : Path p₁) × (v₂ : ViewTranscript (p₂ path₁)) ×
        (pathBundle Mid (p₂ path₁) v₂.path).Data =>
      ((oracleVerifier (s₂ z.1)).outputMap
        ((s₁ stmt).eval inData tr₁).2.1 z.2.1).f z.2.2) hsuffPair
  refine ⟨?_, ?_⟩
  · rw [hbind.1, hev, happ, hprefV, h1.1]
    cases hc1 : ((s₁ stmt).eval inData tr₁).1.all VerifierCheck.holds
    · simp [hc1, List.all_append]
    · simp only [List.all_append, hc1, Bool.true_and, ite_true, Option.bind_some]
      rw [hsuffV, h2.1]
  · intro out hacc
    rw [hbind.2, hev]
    have hc1 : ((s₁ stmt).eval inData tr₁).1.all VerifierCheck.holds = true := by
      rw [hbind.1, hev] at hacc
      cases h : ((s₁ stmt).eval inData tr₁).1.all VerifierCheck.holds
      · simp [h, List.all_append] at hacc
      · rfl
    have hprefAcc : (oracleVerifier s₁).verifyWith stmt
        (Generic.Transcript.split p₁ p₂ (toView _ tr)).1
        ((OracleVerifier.prefixRoute (inputOracles := In) (toView _ tr)).f
          (inData, viewMessages _ tr)) =
        some ((s₁ stmt).eval inData tr₁).2.1 := by
      rw [hprefV, h1.1, hc1]
      rfl
    have hag := compat.agrees stmt (toView _ tr) (inData, viewMessages _ tr)
      ((s₁ stmt).eval inData tr₁).2.1 hprefAcc
    change ((s₂ tr₁.path ((s₁ stmt).eval inData tr₁).2.1).eval
      ((s₁ stmt).eval inData tr₁).2.2 tr₂).2.2 =
      (compat.outputMap stmt (toView _ tr)).f (inData, viewMessages _ tr)
    rw [hag, hsuffOut, h2.2]

/-- Projecting `fun stmt => (s₁ stmt).bindPath s₂` satisfies `OracleVerifier.DecisionAgrees` with
`(oracleVerifier s₁).append (fun path => oracleVerifier (s₂ path)) compat` for every
`OutputCompatibility`. Hence soundness, round-by-round soundness, knowledge soundness, and
round-by-round knowledge soundness transfer between them, and completeness transfers for a shared
honest prover (`DecisionAgrees.oracleReduction_completeness_iff`). -/
theorem bindPath_oracleVerifier_decisionAgrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ : OracleProtocol} {p₂ : Path p₁ → OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    (compat : OracleVerifier.OutputCompatibility
      (oracleVerifier s₁) (fun path => oracleVerifier (s₂ path))) :
    OracleVerifier.DecisionAgrees
      (oracleVerifier (fun st => (s₁ st).bindPath s₂))
      ((oracleVerifier s₁).append (fun path => oracleVerifier (s₂ path)) compat) := by
  refine OracleVerifier.DecisionAgrees.of_verifyWith ?_ ?_
  · intro stmt inData tr
    rw [← Generic.Transcript.append_split p₁ p₂ tr]
    exact (bindPath_oracleVerifier_verify_pointwise s₁ s₂ compat stmt inData
      (Generic.Transcript.split p₁ p₂ tr).1
      (Generic.Transcript.split p₁ p₂ tr).2).1
  · intro stmt inData tr out hacc
    rw [← Generic.Transcript.append_split p₁ p₂ tr] at hacc ⊢
    exact (bindPath_oracleVerifier_verify_pointwise s₁ s₂ compat stmt inData
      (Generic.Transcript.split p₁ p₂ tr).1
      (Generic.Transcript.split p₁ p₂ tr).2).2 out hacc

/-- Projecting `fun stmt => (s₁ stmt).bind s₂` satisfies `OracleVerifier.DecisionAgrees` with
`(oracleVerifier s₁).append (fun _ => oracleVerifier s₂) compat` for every `OutputCompatibility`.
Hence soundness, round-by-round soundness, knowledge soundness, and round-by-round knowledge
soundness transfer between them, and completeness transfers for a shared honest prover
(`DecisionAgrees.oracleReduction_completeness_iff`). -/
theorem bind_oracleVerifier_decisionAgrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ p₂ : OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (compat : OracleVerifier.OutputCompatibility
      (oracleVerifier s₁) (fun _ => oracleVerifier s₂)) :
    OracleVerifier.DecisionAgrees
      (oracleVerifier (fun st => (s₁ st).bind s₂))
      ((oracleVerifier s₁).append (fun _ => oracleVerifier s₂) compat) :=
  bindPath_oracleVerifier_decisionAgrees_append s₁ (fun _ => s₂) compat

/-- When the suffix `outputMap.f` ignores the intermediate statement `mid`
(`ofSuffixStatementFree`), `Choreo.bindPath` satisfies full `OracleVerifier.Agrees` with
`OracleVerifier.append` (both `verifyWith` and `outputMap.f` agree on every transcript, even
rejecting ones). -/
theorem bindPath_oracleVerifier_agrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ : OracleProtocol} {p₂ : Path p₁ → OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    (m₂ : (path : Path p₁) → (v₂ : ViewTranscript (p₂ path)) →
      OracleMap (pathBundle Mid (p₂ path) v₂.path) Out)
    (hfree : ∀ path mid v₂ d,
      ((oracleVerifier (s₂ path)).outputMap mid v₂).f d = (m₂ path v₂).f d) :
    OracleVerifier.Agrees
      (oracleVerifier (fun st => (s₁ st).bindPath s₂))
      ((oracleVerifier s₁).append (fun path => oracleVerifier (s₂ path))
        (OracleVerifier.OutputCompatibility.ofSuffixStatementFree
          (oracleVerifier s₁) (fun path => oracleVerifier (s₂ path)) m₂ hfree)) := by
  intro stmt inData tr
  let compat := OracleVerifier.OutputCompatibility.ofSuffixStatementFree
    (oracleVerifier s₁) (fun path => oracleVerifier (s₂ path)) m₂ hfree
  rw [← Generic.Transcript.append_split p₁ p₂ tr]
  set tr₁ := (Generic.Transcript.split p₁ p₂ tr).1
  set tr₂ := (Generic.Transcript.split p₁ p₂ tr).2
  set tr' := Generic.Transcript.append p₁ p₂ tr₁ tr₂
  have hpt := bindPath_oracleVerifier_verify_pointwise s₁ s₂ compat stmt inData tr₁ tr₂
  refine ⟨hpt.1, ?_⟩
  have hbind := oracleVerifier_verifyWith_eq (fun st => (s₁ st).bindPath s₂) stmt inData tr'
  have hev := eval_bindPath (s₁ stmt) s₂ inData tr₁ tr₂
  have h1 := oracleVerifier_verifyWith_eq s₁ stmt inData tr₁
  have h2 := oracleVerifier_verifyWith_eq (s₂ tr₁.path) ((s₁ stmt).eval inData tr₁).2.1
    ((s₁ stmt).eval inData tr₁).2.2 tr₂
  have hsuff := OracleVerifier.suffixRoute_viewMessages (oracleVerifier s₁) stmt inData tr₁ tr₂
  have hsuffPair :
      (⟨(Generic.Transcript.split p₁ p₂ (toView _ tr')).1.path,
        ⟨(Generic.Transcript.split p₁ p₂ (toView _ tr')).2,
          (OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr')).f
            (inData, viewMessages _ tr')⟩⟩ :
        (path₁ : Path p₁) × (v₂ : ViewTranscript (p₂ path₁)) ×
          (pathBundle Mid (p₂ path₁) v₂.path).Data) =
      ⟨tr₁.path, ⟨toView (p₂ tr₁.path) tr₂,
        (((s₁ stmt).eval inData tr₁).2.2, viewMessages (p₂ tr₁.path) tr₂)⟩⟩ := by
    simpa only [h1.2] using hsuff
  have hsuffOut :
      (m₂ (Generic.Transcript.split p₁ p₂ (toView _ tr')).1.path
        (Generic.Transcript.split p₁ p₂ (toView _ tr')).2).f
        ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr')).f
          (inData, viewMessages _ tr')) =
      (m₂ tr₁.path (toView (p₂ tr₁.path) tr₂)).f
        (((s₁ stmt).eval inData tr₁).2.2, viewMessages (p₂ tr₁.path) tr₂) :=
    congrArg (fun z : (path₁ : Path p₁) × (v₂ : ViewTranscript (p₂ path₁)) ×
        (pathBundle Mid (p₂ path₁) v₂.path).Data =>
      (m₂ z.1 z.2.1).f z.2.2) hsuffPair
  rw [hbind.2, hev]
  change ((s₂ tr₁.path ((s₁ stmt).eval inData tr₁).2.1).eval
      ((s₁ stmt).eval inData tr₁).2.2 tr₂).2.2 =
    (m₂ (Generic.Transcript.split p₁ p₂ (toView _ tr')).1.path
      (Generic.Transcript.split p₁ p₂ (toView _ tr')).2).f
      ((OracleVerifier.suffixRoute (oracleVerifier s₁) stmt (toView _ tr')).f
        (inData, viewMessages _ tr'))
  rw [hsuffOut, ← hfree tr₁.path ((s₁ stmt).eval inData tr₁).2.1 (toView (p₂ tr₁.path) tr₂), h2.2]

/-- Non-branching specialization of `bindPath_oracleVerifier_agrees_append`. -/
theorem bind_oracleVerifier_agrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ p₂ : OracleProtocol}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (m₂ : (v₂ : ViewTranscript p₂) → OracleMap (pathBundle Mid p₂ v₂.path) Out)
    (hfree : ∀ mid v₂ d, ((oracleVerifier s₂).outputMap mid v₂).f d = (m₂ v₂).f d) :
    OracleVerifier.Agrees
      (oracleVerifier (fun st => (s₁ st).bind s₂))
      ((oracleVerifier s₁).append (fun _ => oracleVerifier s₂)
        (OracleVerifier.OutputCompatibility.ofSuffixStatementFree
          (oracleVerifier s₁) (fun _ => oracleVerifier s₂) (fun _ => m₂) (fun _ => hfree))) :=
  bindPath_oracleVerifier_agrees_append s₁ (fun _ => s₂) (fun _ => m₂) (fun _ => hfree)

/-! ### Lifting `.plain` choreographies into `.oracle` mode (`toOracleMode`) -/

/-- Codomain type family for `toOracleModeAux`. The `.oracle` branch returns `PUnit.{2}` because
oracle scripts never invoke it; public because `toOracleMode` is `@[expose]`. -/
def ToOracleModeCod (c : OracleScope) (Out : OracleBundle) (P Q StmtOut : Type) :
    (m : Mode) → m.Tree → Type 1
  | .plain, p => Choreo .oracle c Out P Q StmtOut (Protocol.toOracle p)
  | .oracle, _ => PUnit.{2}

/-- Mode-indexed worker for `toOracleMode` enabling structural recursion on `Choreo`. Public
because `toOracleMode` is `@[expose]`. -/
def toOracleModeAux {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → ToOracleModeCod c Out P Q StmtOut m p
  | .oracle, _, _ => PUnit.unit
  | .plain, _, .finish fwdMap body => .finish fwdMap body
  | .plain, _, .send X msg k => .send X msg fun x => toOracleModeAux (k x)
  | .plain, _, .challenge C k => .challenge C fun ch => toOracleModeAux (k ch)
  | .plain, _, .proverStep step k => .proverStep step (toOracleModeAux k)
  | .plain, _, .guard name ok k => .guard name ok (toOracleModeAux k)
  | .plain, _, .verifierStep prog k => .verifierStep prog fun a => toOracleModeAux (k a)

/-- Lift any `.plain` choreography into `.oracle` mode over `Protocol.toOracle p`. This enables
mixed plain-then-oracle and oracle-then-plain `Choreo.bind` compositions. -/
def toOracleMode {c : OracleScope} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : Protocol}
    (s : Choreo .plain c Out P Q StmtOut p) :
    Choreo .oracle c Out P Q StmtOut (Protocol.toOracle p) :=
  toOracleModeAux s

private def EvalToOracleModeProp (c : OracleScope) (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {p : m.Tree} → Choreo m c Out P Q StmtOut p → Prop
  | .oracle, _, _ => True
  | .plain, p, s =>
      ∀ (d : c.bundle.Data) (tr : Transcript p),
        (toOracleMode s).eval d (Protocol.toOracleTranscript p tr) = s.eval d tr

private theorem eval_toOracleModeAux {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {p : m.Tree} → (s : Choreo m c Out P Q StmtOut p) →
    EvalToOracleModeProp c Out P Q StmtOut s
  | .oracle, _, _ => trivial
  | .plain, _, .finish _ _ => fun _ ⟨⟩ => rfl
  | .plain, _, .send _ _ k => fun d ⟨x, tr⟩ => eval_toOracleModeAux (k x) d tr
  | .plain, _, .challenge _ k => fun d ⟨ch, tr⟩ => eval_toOracleModeAux (k ch) d tr
  | .plain, _, .proverStep _ k => fun d tr => eval_toOracleModeAux k d tr
  | .plain, _, .guard _ _ k => fun d tr => by
      simp only [toOracleMode, toOracleModeAux, eval,
        show (toOracleModeAux k).eval d (Protocol.toOracleTranscript _ tr) = k.eval d tr from
          eval_toOracleModeAux k d tr]
  | .plain, _, .verifierStep _ k => fun d tr => by
      simp only [toOracleMode, toOracleModeAux, eval,
        show (toOracleModeAux (k _)).eval d (Protocol.toOracleTranscript _ tr) = (k _).eval d tr
          from eval_toOracleModeAux (k _) d tr]

/-- `eval` of `s.toOracleMode` on `Protocol.toOracleTranscript p tr` matches `s.eval` on `tr`. -/
theorem eval_toOracleMode {c : OracleScope} {Out : OracleBundle}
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
      (if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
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
      (if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
        some (((s stmt).eval inData tr).2.1, ((s stmt).eval inData tr).2.2)
      else none) := by
  have h := oracleVerifier_decisionOn_eq (fun st => (s st).toOracleMode)
    stmt inData (Protocol.toOracleTranscript p tr)
  simpa only [eval_toOracleMode] using h

/-- For a `PlainChoreo`, projecting `decisionOn` to the output statement matches running the plain
`Verifier`. -/
theorem toOracleMode_oracleVerifier_decisionOn_map_fst
    {StmtIn P Q StmtOut : Type} {p : Protocol}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (tr : Transcript p) :
    (pure (((oracleVerifier (fun st => (s st).toOracleMode)).decisionOn (stmt, ())
        (Protocol.toOracleTranscript p tr)).map Prod.fst) :
        OracleComp ([]ₒ : OracleSpec PEmpty.{1}) (Option StmtOut)) =
      ((verifier s).verify stmt tr).run := by
  rw [toOracleMode_oracleVerifier_decisionOn, verifier_verify_eq]
  cases ((s stmt).eval () tr).1.all VerifierCheck.holds <;> simp

end Choreo

end Interactive
