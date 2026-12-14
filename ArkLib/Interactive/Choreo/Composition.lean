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

This module composes choreographies in sequence and lifts plain choreographies to oracle mode.

**Sequential composition.** `s₁.bindPath s₂` runs the script `s₁` and then, after the path
`path` of `s₁`'s protocol and with `s₁`'s output statement `mid`, the script `s₂ path mid`. Its
protocol is `FreeM.append p₁ p₂`, by definition. At the seam, the `finish outputOracles decision`
leaf of `s₁` becomes a `verifierRun` step that runs `decision` and binds its result `mid`; the
script `s₂ path mid`, written over `s₁`'s output oracles `Mid`, moves to `s₁`'s oracle scope along
`outputOracles` (`Choreo.mapBundle`). The prover's state flows from `s₁` to `s₂` unchanged.
`s₁.bind s₂` is the case where `s₂` does not depend on the path.

The verifier of a composed script is the composition of the verifiers of its parts:
`Verifier.append` in plain mode, and `OracleVerifier.append` in oracle mode, up to
`OracleVerifier.Agrees`. Soundness, knowledge soundness and their round-by-round versions
therefore transfer from the appended verifier to the composed script (`OracleVerifier.Agrees`).
Completeness transfers only for one prover shared by both reductions: this file does not relate
the honest prover of a composed script to the appended prover of its parts.

`StageChain` (in `ArkLib.Interactive.StageChain`) composes verifiers given separately, each with
its own soundness proof. `bind` composes scripts, so one script gives the composed prover and
verifier together.

**Mode lifting.** `s.toOracleMode` is the plain script `s` as an oracle-mode script over
`ProtocolSpec.toOracle p`, the oracle protocol with the same messages and no oracle messages. It
makes plain and oracle scripts composable with `bind`; `Choreo.erase` goes the other way.

## Main definitions

* `Choreo.bindPath`, `Choreo.bind`: sequential composition of scripts along `FreeM.append`.
* `Choreo.Public.bindPath`, `Choreo.Public.mapBundle`: the same composition and scope change for
  public scripts.
* `Choreo.toOracleMode`: a plain script as an oracle-mode script over `ProtocolSpec.toOracle p`.

## Main statements

* `Choreo.eval_bindPath`, `Choreo.eval_bind`: a composed script makes the checks of `s₁`, then
  those of `s₂` on `s₁`'s output, and has the output of `s₂`.
* `Choreo.toPublic_bindPath`, `Choreo.toPublic_bind`: the public part of a composed script is
  the composition of the public parts. With `Choreo.oracleVerifier_eq_of_toPublic_eq`, two
  composed scripts whose parts have the same public parts have the same oracle verifier.
* `Choreo.bindPath_verifier_eq_append`, `Choreo.bind_verifier_eq_append`: in plain mode, the
  verifier of a composed script is `Verifier.append` of the parts' verifiers.
* `Choreo.bindPath_oracleVerifier_agrees_append`, `Choreo.bind_oracleVerifier_agrees_append`: in
  oracle mode, the verifier of a composed script agrees with `OracleVerifier.append` of the parts'
  verifiers, for every `OutputCompatibility`.
* `Choreo.eval_toOracleMode`, `Choreo.toOracleMode_oracleVerifier_verifyWith`,
  `Choreo.toOracleMode_oracleVerifier_decisionOn`: the lifted script evaluates, and its verifier
  decides, as the plain script does.

## Implementation notes

The prover side of `bind` is not yet related to `OracleReduction.append`: there is no theorem that
the run of `oracleReduction (fun st => (s₁ st).bindPath s₂)` has the distribution of the run of
the appended reductions. Such a theorem would let `OracleReduction.append_completeness` apply to
composed scripts.
-/
@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace Choreo

/-! ### Sequential composition of `Choreo` (`bindPath` and `bind`) -/

/-- **Sequential composition.** `s₁.bindPath s₂` runs `s₁`, and then `s₂ path mid`, where `path` is
the path of `s₁`'s protocol and `mid` is `s₁`'s output statement. The verifier's oracle scope in
`s₂` is `s₁`'s output oracles `Mid`, which the composed script reaches through the
`outputOracles` of `s₁`'s leaf. The protocol of the composed script is `FreeM.append p₁ p₂`, by
definition. -/
def bindPath {m : Mode} {c : OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) :
    Choreo m c Out P R StmtOut (FreeM.append p₁ p₂) :=
  match m, c, P, p₁, s₁, p₂, s₂ with
  | _, _, _, _, .finish outputOracles decision, _, s₂ =>
      .verifierRun decision fun mid => (s₂ ⟨⟩ mid).mapBundle (c' := _) outputOracles
  | .plain, _, _, _, .send X msg k, p₂, s₂ =>
      .send X msg fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, _, .send X msg k, p₂, s₂ =>
      .send X msg fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, _, .sendOracle X I msg k, p₂, s₂ =>
      .sendOracle X I msg fun h =>
        (k h).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .plain, _, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .oracle, _, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | _, _, _, _, .proverUpdate step k, _, s₂ => .proverUpdate step (k.bindPath s₂)
  | _, _, _, _, .verifierRun prog k, _, s₂ =>
      .verifierRun prog fun a => (k a).bindPath s₂

/-- **Sequential composition** where the second script does not depend on the path of the first:
`s₁.bindPath fun _ => s₂`. -/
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
  | _, _, _, _, _, _, _, _, _, _, _, .finish outputOracles decision, s₂, d, ⟨⟩, tr₂ => by
      change ((VerifierComp.eval d decision).1 ++
          (((s₂ ⟨⟩ (VerifierComp.eval d decision).2).mapBundle (c' := _) outputOracles).eval d
            tr₂).1,
        (((s₂ ⟨⟩ (VerifierComp.eval d decision).2).mapBundle (c' := _) outputOracles).eval d
          tr₂).2.1,
        (((s₂ ⟨⟩ (VerifierComp.eval d decision).2).mapBundle (c' := _) outputOracles).eval d
          tr₂).2.2) = _
      rw [eval_mapBundle]
      rfl
  | .plain, _, _, _, _, _, _, _, _, _, _, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bindPath (k x) (fun path => s₂ ⟨x, path⟩) d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bindPath (k x) (fun path => s₂ ⟨x, path⟩) d tr₁ tr₂
  | .oracle, c, _, _, _, _, _, _, _, _, _, .sendOracle X I _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bindPath (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (fun path => s₂ ⟨⟨⟩, path⟩) (d, x) tr₁ tr₂
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, .proverUpdate _ k, s₂, d, tr₁, tr₂ =>
      eval_bindPath k s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, .verifierRun prog k, s₂, d, tr₁, tr₂ => by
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

/-! ### The public part of a composed script -/

namespace Public

/-- Translate a public script from oracle scope `c` to `c'` along
`m : OracleMap c'.bundle c.bundle`. It is `Choreo.mapBundle` without the prover's steps
(`toPublic_mapBundle`). -/
def mapBundle : {mode : Mode} → {c c' : OracleScope} → {Out : OracleBundle} →
    {StmtOut : Type} → {p : mode.Tree} →
    Public mode c Out StmtOut p → OracleMap c'.bundle c.bundle →
    Public mode c' Out StmtOut p
  | _, _, _, _, _, _, .finish outputOracles decision, m =>
      .finish (outputOracles.comp m) (decision.mapBundle m)
  | _, _, _, _, _, _, .send X k, m => .send X fun x => (k x).mapBundle m
  | .oracle, c, c', _, _, _, .sendOracle X I k, m =>
      .sendOracle X I fun _ =>
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))).mapBundle
          (c' := .extend c' (OracleBundle.of X I))
          (m.par (OracleMap.id (OracleBundle.of X I)))
  | _, _, _, _, _, _, .challenge C k, m => .challenge C fun ch => (k ch).mapBundle m
  | _, _, _, _, _, _, .verifierRun prog k, m =>
      .verifierRun (prog.mapBundle m) fun a => (k a).mapBundle m

/-- **Sequential composition of public scripts.** `s₁.bindPath s₂` runs `s₁`, and then
`s₂ path mid` on `s₁`'s output oracles, where `path` is the path of `s₁`'s protocol and `mid` is
`s₁`'s output statement. It is `Choreo.bindPath` without the prover's steps
(`toPublic_bindPath`). -/
def bindPath {m : Mode} {c : OracleScope} {Mid Out : OracleBundle}
    {StmtMid StmtOut : Type} {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    (s₁ : Public m c Mid StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Public m (.base Mid) Out StmtOut (p₂ path)) :
    Public m c Out StmtOut (FreeM.append p₁ p₂) :=
  match m, c, p₁, s₁, p₂, s₂ with
  | _, _, _, .finish outputOracles decision, _, s₂ =>
      .verifierRun decision fun mid => (s₂ ⟨⟩ mid).mapBundle (c' := _) outputOracles
  | .plain, _, _, .send X k, p₂, s₂ =>
      .send X fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, .send X k, p₂, s₂ =>
      .send X fun x =>
        (k x).bindPath (p₂ := fun path => p₂ ⟨x, path⟩) fun path => s₂ ⟨x, path⟩
  | .oracle, _, _, .sendOracle X I k, p₂, s₂ =>
      .sendOracle X I fun h =>
        (k h).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .plain, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | .oracle, _, _, .challenge C k, p₂, s₂ =>
      .challenge C fun ch =>
        (k ch).bindPath (p₂ := fun path => p₂ ⟨⟨⟩, path⟩) fun path => s₂ ⟨⟨⟩, path⟩
  | _, _, _, .verifierRun prog k, _, s₂ =>
      .verifierRun prog fun a => (k a).bindPath s₂

end Public

/-- The public part of a script moved to another oracle scope is the public part of the script,
moved along the same map. -/
theorem toPublic_mapBundle : {mode : Mode} → {c c' : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : mode.Tree} →
    (s : Choreo mode c Out P Q StmtOut p) → (m : OracleMap c'.bundle c.bundle) →
    (s.mapBundle m).toPublic = s.toPublic.mapBundle m
  | _, _, _, _, _, _, _, _, .finish _ _, _ => rfl
  | .plain, _, _, _, _, _, _, _, .send X _ k, m =>
      congrArg (Public.send X) (funext fun x => toPublic_mapBundle (k x) m)
  | .oracle, _, _, _, _, _, _, _, .send X _ k, m =>
      congrArg (Public.send X) (funext fun x => toPublic_mapBundle (k x) m)
  | .oracle, c, _, _, _, _, _, _, .sendOracle X I _ k, _ =>
      congrArg (Public.sendOracle X I) (funext fun _ =>
        toPublic_mapBundle (k (OracleMap.snd c.bundle (OracleBundle.of X I))) _)
  | _, _, _, _, _, _, _, _, .challenge C k, m =>
      congrArg (Public.challenge C) (funext fun ch => toPublic_mapBundle (k ch) m)
  | _, _, _, _, _, _, _, _, .proverUpdate _ k, m => toPublic_mapBundle k m
  | _, _, _, _, _, _, _, _, .verifierRun _ k, m =>
      congrArg (Public.verifierRun _) (funext fun a => toPublic_mapBundle (k a) m)

/-- **The public part of a composed script** is the composition of the public parts:
`(s₁.bindPath s₂).toPublic` depends on `s₁` and `s₂` only through their public parts. -/
theorem toPublic_bindPath : {m : Mode} → {c : OracleScope} → {Mid Out : OracleBundle} →
    {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} → {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (s₁.bindPath s₂).toPublic = s₁.toPublic.bindPath fun path mid => (s₂ path mid).toPublic
  | _, _, _, _, _, _, _, _, _, _, _, .finish _ _, s₂ =>
      congrArg (Public.verifierRun _) (funext fun mid => toPublic_mapBundle (s₂ ⟨⟩ mid) _)
  | .plain, _, _, _, _, _, _, _, _, _, _, .send X _ k, s₂ =>
      congrArg (Public.send X) (funext fun x => toPublic_bindPath (k x) fun path => s₂ ⟨x, path⟩)
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send X _ k, s₂ =>
      congrArg (Public.send X) (funext fun x => toPublic_bindPath (k x) fun path => s₂ ⟨x, path⟩)
  | .oracle, _, _, _, _, _, _, _, _, _, _, .sendOracle X I _ k, s₂ =>
      congrArg (Public.sendOracle X I) (funext fun h =>
        toPublic_bindPath (k h) fun path => s₂ ⟨⟨⟩, path⟩)
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂ =>
      congrArg (Public.challenge C) (funext fun ch =>
        toPublic_bindPath (k ch) fun path => s₂ ⟨⟨⟩, path⟩)
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂ =>
      congrArg (Public.challenge C) (funext fun ch =>
        toPublic_bindPath (k ch) fun path => s₂ ⟨⟨⟩, path⟩)
  | _, _, _, _, _, _, _, _, _, _, _, .proverUpdate _ k, s₂ => toPublic_bindPath k s₂
  | _, _, _, _, _, _, _, _, _, _, _, .verifierRun _ k, s₂ =>
      congrArg (Public.verifierRun _) (funext fun a => toPublic_bindPath (k a) s₂)

/-- The public part of `s₁.bind s₂` is the composition of the public parts of `s₁` and `s₂`. -/
theorem toPublic_bind {m : Mode} {c : OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ p₂ : m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂) :
    (s₁.bind s₂).toPublic = s₁.toPublic.bindPath fun _ mid => (s₂ mid).toPublic :=
  toPublic_bindPath s₁ fun _ => s₂

/-- **Scripts with the same public part have the same oracle verifier**, whatever their provers'
state types. Since `oracleVerifier` reads only `toPublic`, a theorem about the verifier of one
script holds for the verifier of the other. -/
theorem oracleVerifier_eq_of_toPublic_eq {In Out : OracleBundle}
    {StmtIn P Q P' Q' StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (s' : StmtIn → Choreo .oracle (.base In) Out P' Q' StmtOut p)
    (h : ∀ x, (s x).toPublic = (s' x).toPublic) :
    oracleVerifier s = oracleVerifier s' := by
  simp only [oracleVerifier, h]

/-! ### Plain-mode `bindPath` and `bind` equality with `Verifier.append` -/

/-- Plain-mode `Choreo.bindPath` has the exact same `verify` program as `Verifier.append`. -/
theorem bindPath_verifier_verify_eq
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ : ProtocolSpec} {p₂ : Path p₁ → ProtocolSpec}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → PlainChoreo Q R StmtOut (p₂ path))
    (stmt : StmtIn) (tr : Transcript (p₁.append p₂)) :
    (verifier (fun st => (s₁ st).bindPath s₂)).verify stmt tr =
      ((verifier s₁).append (fun path => verifier (s₂ path))).verify stmt tr := by
  apply OptionT.ext
  rw [← Generic.Transcript.append_split p₁ p₂ tr]
  rw [Verifier.append_verify_transcript]
  simp only [verifier, Public.verifier, OptionT.run_bind, OptionT.run_mk, Option.elimM,
    eval_toPublic]
  rw [eval_bindPath]
  cases hc₁ : ((s₁ stmt).eval () (Generic.Transcript.split p₁ p₂ tr).1).1.all
      VerifierCheck.holds <;>
    simp [List.all_append, hc₁]

/-- Plain-mode `Choreo.bindPath` compiles to
`(verifier s₁).append (fun path => verifier (s₂ path))`. -/
theorem bindPath_verifier_eq_append
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ : ProtocolSpec} {p₂ : Path p₁ → ProtocolSpec}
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
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ p₂ : ProtocolSpec}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : StmtMid → PlainChoreo Q R StmtOut p₂)
    (stmt : StmtIn) (tr : Transcript (p₁.append fun _ => p₂)) :
    (verifier (fun st => (s₁ st).bind s₂)).verify stmt tr =
      ((verifier s₁).append (fun _ => verifier s₂)).verify stmt tr :=
  bindPath_verifier_verify_eq s₁ (fun _ => s₂) stmt tr

/-- Plain-mode `Choreo.bind` compiles to `(verifier s₁).append (fun _ => verifier s₂)`. -/
theorem bind_verifier_eq_append
    {StmtIn StmtMid StmtOut P Q R : Type} {p₁ p₂ : ProtocolSpec}
    (s₁ : StmtIn → PlainChoreo P Q StmtMid p₁)
    (s₂ : StmtMid → PlainChoreo Q R StmtOut p₂) :
    verifier (fun st => (s₁ st).bind s₂) =
      (verifier s₁).append (fun _ => verifier s₂) :=
  bindPath_verifier_eq_append s₁ (fun _ => s₂)

/-! ### Oracle-mode `bindPath` and `bind` agreement with `OracleVerifier.append` -/

private theorem bindPath_oracleVerifier_verify_pointwise
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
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

/-- **The oracle verifier of a composed script.** The verifier of
`fun stmt => (s₁ stmt).bindPath s₂` agrees with `OracleVerifier.append` of the verifiers of `s₁`
and `s₂`, for every `OutputCompatibility` `compat`. Soundness, knowledge soundness and their
round-by-round versions therefore transfer between the two (`OracleVerifier.Agrees`).
Completeness transfers only for one prover used with both verifiers
(`Agrees.oracleReduction_completeness_iff`); no theorem yet relates the honest prover of the
composed script to the appended prover. -/
theorem bindPath_oracleVerifier_agrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    (compat : OracleVerifier.OutputCompatibility
      (oracleVerifier s₁) (fun path => oracleVerifier (s₂ path))) :
    OracleVerifier.Agrees
      (oracleVerifier (fun st => (s₁ st).bindPath s₂))
      ((oracleVerifier s₁).append (fun path => oracleVerifier (s₂ path)) compat) := by
  refine OracleVerifier.Agrees.of_verifyWith ?_ ?_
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

/-- **The oracle verifier of a composed script**, where the second script does not depend on the
path: the verifier of `fun stmt => (s₁ stmt).bind s₂` agrees with `OracleVerifier.append` of the
verifiers of `s₁` and `s₂`. As in `bindPath_oracleVerifier_agrees_append`, completeness
transfers only for one prover used with both verifiers. -/
theorem bind_oracleVerifier_agrees_append
    {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (compat : OracleVerifier.OutputCompatibility
      (oracleVerifier s₁) (fun _ => oracleVerifier s₂)) :
    OracleVerifier.Agrees
      (oracleVerifier (fun st => (s₁ st).bind s₂))
      ((oracleVerifier s₁).append (fun _ => oracleVerifier s₂) compat) :=
  bindPath_oracleVerifier_agrees_append s₁ (fun _ => s₂) compat

/-! ### Lifting `.plain` choreographies into `.oracle` mode (`toOracleMode`) -/

/-- The type of `toOracleMode` at mode `m`: an oracle-mode script over `ProtocolSpec.toOracle p` for
a plain script, and `PUnit` for an oracle script, which `toOracleMode` does not lift. It is
reducible, so that `s.toOracleMode` of a plain script has type `Choreo .oracle …` for
elaboration. See the implementation notes of `ArkLib.Interactive.Choreo.Public` for why the
lift is mode-indexed. -/
@[reducible]
def ToOracleModeType (c : OracleScope) (Out : OracleBundle) (P Q StmtOut : Type) :
    (m : Mode) → m.Tree → Type 1
  | .plain, p => Choreo .oracle c Out P Q StmtOut (ProtocolSpec.toOracle p)
  | .oracle, _ => PUnit.{2}

/-- **A plain script in oracle mode.** `s.toOracleMode` has the steps of the plain script `s`, on
the oracle protocol `ProtocolSpec.toOracle p`, which has the messages of `p` and no oracle messages.
It lets plain and oracle scripts be composed with `bind`. -/
def toOracleMode {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → ToOracleModeType c Out P Q StmtOut m p
  | .oracle, _, _ => PUnit.unit
  | .plain, _, .finish outputOracles decision => .finish outputOracles decision
  | .plain, _, .send X msg k => .send X msg fun x => toOracleMode (k x)
  | .plain, _, .challenge C k => .challenge C fun ch => toOracleMode (k ch)
  | .plain, _, .proverUpdate step k => .proverUpdate step (toOracleMode k)
  | .plain, _, .verifierRun prog k => .verifierRun prog fun a => toOracleMode (k a)

/-- The lift of a check to oracle mode is the same check on the lift of the rest. -/
@[simp]
theorem toOracleMode_check {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : ProtocolSpec} (name : String) (ok : Bool) (k : Choreo .plain c Out P Q StmtOut p) :
    (check name ok k).toOracleMode = check name ok k.toOracleMode :=
  rfl

private def EvalToOracleModeProp (c : OracleScope) (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {p : m.Tree} → Choreo m c Out P Q StmtOut p → Prop
  | .oracle, _, _ => True
  | .plain, p, s =>
      ∀ (d : c.bundle.Data) (tr : Transcript p),
        (toOracleMode (m := .plain) s).eval d (ProtocolSpec.toOracleTranscript p tr) = s.eval d tr

private theorem eval_toOracleMode_aux {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {p : m.Tree} → (s : Choreo m c Out P Q StmtOut p) →
    EvalToOracleModeProp c Out P Q StmtOut s
  | .oracle, _, _ => trivial
  | .plain, _, .finish _ _ => fun _ ⟨⟩ => rfl
  | .plain, _, .send _ _ k => fun d ⟨x, tr⟩ => eval_toOracleMode_aux (k x) d tr
  | .plain, _, .challenge _ k => fun d ⟨ch, tr⟩ => eval_toOracleMode_aux (k ch) d tr
  | .plain, _, .proverUpdate _ k => fun d tr => eval_toOracleMode_aux k d tr
  | .plain, _, .verifierRun _ k => fun d tr => by
      simp only [toOracleMode, eval,
        show (toOracleMode (m := .plain) (k _)).eval d (ProtocolSpec.toOracleTranscript _ tr) =
          (k _).eval d tr from eval_toOracleMode_aux (k _) d tr]

/-- The lifted script evaluates as the plain script: `eval` of `s.toOracleMode` on the lifted
transcript `ProtocolSpec.toOracleTranscript p tr` is `s.eval` on `tr`. -/
theorem eval_toOracleMode {c : OracleScope} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : ProtocolSpec}
    (s : Choreo .plain c Out P Q StmtOut p) (d : c.bundle.Data) (tr : Transcript p) :
    s.toOracleMode.eval d (ProtocolSpec.toOracleTranscript p tr) = s.eval d tr :=
  eval_toOracleMode_aux s d tr

/-- The verifier of the lifted script accepts a lifted transcript exactly when every check of the
plain script's `eval` holds, and then outputs the statement of `eval`. -/
theorem toOracleMode_oracleVerifier_verifyWith
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → Choreo .plain (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : Transcript p) :
    (oracleVerifier (fun st => (s st).toOracleMode)).verifyWith stmt
        (toView (ProtocolSpec.toOracle p) (ProtocolSpec.toOracleTranscript p tr))
        (inData, viewMessages (ProtocolSpec.toOracle p) (ProtocolSpec.toOracleTranscript p tr)) =
      (if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
        some ((s stmt).eval inData tr).2.1
      else none) := by
  have h := (oracleVerifier_verifyWith_eq (fun st => (s st).toOracleMode)
    stmt inData (ProtocolSpec.toOracleTranscript p tr)).1
  simpa only [eval_toOracleMode] using h

/-- The decision of the lifted script's verifier on a lifted transcript is the output statement and
output oracle data of the plain script's `eval` if every check holds, and `none` otherwise. -/
theorem toOracleMode_oracleVerifier_decisionOn
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → Choreo .plain (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : Transcript p) :
    (oracleVerifier (fun st => (s st).toOracleMode)).decisionOn (stmt, inData)
        (ProtocolSpec.toOracleTranscript p tr) =
      (if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
        some (((s stmt).eval inData tr).2.1, ((s stmt).eval inData tr).2.2)
      else none) := by
  have h := oracleVerifier_decisionOn_eq (fun st => (s st).toOracleMode)
    stmt inData (ProtocolSpec.toOracleTranscript p tr)
  simpa only [eval_toOracleMode] using h

end Choreo

end Interactive
