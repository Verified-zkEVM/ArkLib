/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Routing
public import VCVio.OracleComp.EvalDist

/-!
# Appended oracle verifiers on completed runs

The composition proofs reason about one completed transcript at a time. This file states the
decision and the output data of an oracle verifier on a completed transcript, as
`OracleVerifier.decideOn` and `OracleVerifier.outputOn`. Both read the transcript's path and
view. `decideOn` runs the decision and answers its bundle queries from the input data and the
transcript's oracle messages. `outputOn` applies the data function `outputMap.f` to the same
input data and oracle messages, which gives the output data directly.

* **Two verifiers.** On an appended run `Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂`, the
  verifier `V₁.append V₂ c` decides as `V₁` on `tr₁` and then, only after acceptance, as `V₂` on
  `tr₂` (`OracleVerifier.append_decideOn`). The suffix decision starts from the accepted
  intermediate statement and the prefix output data. Once the prefix decision accepts, the output
  data is the suffix output data (`OracleVerifier.append_outputOn`).
* **Three verifiers.** `OracleVerifier.append_append_decideOn` and
  `OracleVerifier.append_append_outputOn` reassociate the append of three verifiers. The left
  association runs on `append (append tr₁ tr₂) tr₃`, the right association on
  `append tr₁ (append tr₂ tr₃')`, and `Generic.Transcript.append_append_heq` relates the two
  transcripts. The two associations have different protocols, and their paths and statement types
  agree only propositionally. Each lemma therefore states an `HEq` between the two sides.

## Main definitions

* `OracleVerifier.decideOn`: the decision of an oracle verifier on a completed transcript.
* `OracleVerifier.outputOn`: the output data of an oracle verifier on a completed transcript.
* `SplitViews`, `OracleVerifier.SplitRun`: the split path of an appended run with its split views,
  and in addition with its split bundle data.

## Main statements

* `OracleVerifier.append_decideOn`: an appended verifier decides on an appended run as the prefix
  decision followed, after acceptance, by the suffix decision.
* `OracleVerifier.append_outputOn`: once the prefix decision accepts, the output data of an
  appended verifier is the suffix output data.
* `OracleVerifier.append_decideOn_bind`: the same as `append_decideOn`, followed by a
  continuation that reads the decision and the output data.
* `Generic.Transcript.append_append_heq`: appending transcripts is associative, up to `HEq`.
* `OracleVerifier.append_append_decideOn`, `OracleVerifier.append_append_outputOn`: the two
  associations of three appended verifiers decide alike and give the same output data.

## Implementation notes

The lemmas compare runs of the verifiers for two reasons. First, the output
map of an appended verifier is the output map of its `OutputCompatibility`, and that map agrees
with the composite of the two output maps only on accepted intermediate statements. The output
compatibilities of the two associations are independent, and the two verifiers can differ off
the accepted runs. Second, a client rewrites a decision or output data on a run, which these lemmas
state directly.
-/

@[expose] public section

universe u w uY uA v z

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

attribute [local implicit_reducible] projectPathAlong projectPathAlongLocalMap
  Displayed.LocalMap.toHom Displayed.LocalMap.toHomFun

/-! ### Views and bundle data of an appended run -/

/-- A pair of paths of the two parts of an appended protocol, with a view of each part at its
path. -/
abbrev SplitViews (protocol₁ : OracleProtocol) (protocol₂ : Path protocol₁ → OracleProtocol) :=
  (z : (path' : Path protocol₁) × Path (protocol₂ path')) × View protocol₁ z.1 × View
    (protocol₂ z.1) z.2

/-- Splitting the view of an appended path gives the views of the two parts of its transcript
split, at the split path. -/
theorem View.split_mk (protocol₁ : OracleProtocol) (protocol₂ : Path protocol₁ → OracleProtocol)
    (x : Generic.Transcript viewRoles (protocol₁.append protocol₂)) :
    (⟨Path.split protocol₁ protocol₂ x.path, View.split protocol₁ protocol₂ x.path ⟨x,
      rfl⟩⟩ : SplitViews protocol₁ protocol₂) =
      ⟨⟨(Generic.Transcript.split protocol₁ protocol₂ x).1.path, (Generic.Transcript.split protocol₁
        protocol₂
        x).2.path⟩,
        (⟨(Generic.Transcript.split protocol₁ protocol₂ x).1, rfl⟩, ⟨(Generic.Transcript.split
          protocol₁ protocol₂
          x).2, rfl⟩)⟩ := by
  have key : ∀ {a b : (path : Path protocol₁) × Path (protocol₂ path)} (h : a = b)
      (y : View protocol₁ a.1 × View (protocol₂ a.1) a.2),
      (⟨b, h ▸ y⟩ : SplitViews protocol₁ protocol₂) = ⟨a, y⟩ := by
    intro a b h y
    subst h
    rfl
  exact key (project_split viewRoles protocol₁ protocol₂ x) _

/-- Erasing the oracle messages of an appended transcript and splitting the result gives the
paths and views of the two parts. -/
theorem split_mapMoves_append : (protocol₁ : OracleProtocol) →
    (protocol₂ : Path protocol₁ → OracleProtocol) →
    (tr₁ : Generic.Transcript oracleRoles protocol₁) → (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path)) →
    (⟨⟨(Generic.Transcript.split protocol₁ protocol₂ (Generic.Transcript.mapMoves eraseOracle
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1.path,
        (Generic.Transcript.split protocol₁ protocol₂ (Generic.Transcript.mapMoves eraseOracle
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).2.path⟩,
      (⟨(Generic.Transcript.split protocol₁ protocol₂ (Generic.Transcript.mapMoves eraseOracle
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).1, rfl⟩,
        ⟨(Generic.Transcript.split protocol₁ protocol₂ (Generic.Transcript.mapMoves eraseOracle
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))).2, rfl⟩)⟩ : SplitViews protocol₁
            protocol₂) =
      ⟨⟨tr₁.path, tr₂.path⟩, (toView protocol₁ tr₁, toView _ tr₂)⟩
  | .pure _, protocol₂, ⟨⟩, tr₂ => by
    have key : ∀ path (h : (Generic.Transcript.mapMoves eraseOracle tr₂).path = path),
        (⟨⟨⟨⟩, (Generic.Transcript.mapMoves eraseOracle tr₂).path⟩,
          (⟨⟨⟩, rfl⟩, ⟨Generic.Transcript.mapMoves eraseOracle tr₂, rfl⟩)⟩ :
            SplitViews (.pure ⟨⟩) protocol₂) =
          ⟨⟨⟨⟩, path⟩, (⟨⟨⟩, rfl⟩, ⟨Generic.Transcript.mapMoves eraseOracle tr₂, h⟩)⟩ := by
      intro path h
      subst h
      rfl
    exact key _ _
  | .liftBind (.message X) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (fun z : SplitViews (next x) (fun path => protocol₂ ⟨x, path⟩) =>
      (⟨⟨⟨x, z.1.1⟩, z.1.2⟩, (⟨⟨x, z.2.1.1⟩, congrArg (Sigma.mk _) z.2.1.2⟩, z.2.2)⟩ :
        SplitViews (.liftBind (.message X) next) protocol₂))
      (split_mapMoves_append (next x) (fun path => protocol₂ ⟨x, path⟩) tr₁ tr₂)
  | .liftBind (.challenge X) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (fun z : SplitViews (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) =>
      (⟨⟨⟨⟨⟩, z.1.1⟩, z.1.2⟩, (⟨⟨x, z.2.1.1⟩, congrArg (Sigma.mk _) z.2.1.2⟩, z.2.2)⟩ :
        SplitViews (.liftBind (.challenge X) next) protocol₂))
      (split_mapMoves_append (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) tr₁ tr₂)
  | .liftBind (.oracle X I) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (fun z : SplitViews (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) =>
      (⟨⟨⟨⟨⟩, z.1.1⟩, z.1.2⟩, (⟨⟨⟨⟩, z.2.1.1⟩, congrArg (Sigma.mk _) z.2.1.2⟩, z.2.2)⟩ :
        SplitViews (.liftBind (.oracle X I) next) protocol₂))
      (split_mapMoves_append (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) tr₁ tr₂)

/-- The view of an appended transcript splits into the views of its parts. -/
theorem toView_split_append (protocol₁ : OracleProtocol) (protocol₂ : Path protocol₁ →
    OracleProtocol)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path)) :
    (⟨Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂).path,
      View.split protocol₁ protocol₂ _ (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂))⟩ : SplitViews protocol₁ protocol₂) =
      ⟨⟨tr₁.path, tr₂.path⟩, (toView protocol₁ tr₁, toView _ tr₂)⟩ := by
  have key : ∀ (x : Generic.Transcript viewRoles (protocol₁.append protocol₂)) path (h : x.path =
      path),
      (⟨Path.split protocol₁ protocol₂ path, View.split protocol₁ protocol₂ path ⟨x,
        h⟩⟩ : SplitViews protocol₁ protocol₂) =
        ⟨Path.split protocol₁ protocol₂ x.path, View.split protocol₁ protocol₂ x.path ⟨x,
          rfl⟩⟩ := by
    intro x path h
    subst h
    rfl
  exact (key _ _ _).trans ((View.split_mk protocol₁ protocol₂ _).trans
    (split_mapMoves_append protocol₁ protocol₂ tr₁ tr₂))


/-! ### Equalities of dependent pairs -/

/-- Extend an equality of dependent pairs by a heterogeneously equal component. -/
theorem sigma_extend {Q : Type _} {A : Q → Type _} {B : Q → Type _} {q q' : Q} {a : A q}
    {a' : A q'} {b : B q} {b' : B q'} (h : (⟨q, a⟩ : (q : Q) × A q) = ⟨q', a'⟩)
    (hb : HEq b b') : (⟨q, (a, b)⟩ : (q : Q) × A q × B q) = ⟨q', (a', b')⟩ := by
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp h
  cases ha
  cases hb
  rfl

/-- Pair two equalities of dependent pairs over the same index. -/
theorem sigma_extend' {Q : Type _} {A : Q → Type _} {B : Q → Type _} {q q' : Q} {a : A q}
    {a' : A q'} {b : B q} {b' : B q'} (h : (⟨q, a⟩ : (q : Q) × A q) = ⟨q', a'⟩)
    (hb : (⟨q, b⟩ : (q : Q) × B q) = ⟨q', b'⟩) :
    (⟨q, (a, b)⟩ : (q : Q) × A q × B q) = ⟨q', (a', b')⟩ :=
  sigma_extend h (Sigma.mk.inj_iff.mp hb).2

/-- A dependent function of equal arguments gives heterogeneously equal values. -/
theorem heq_apply₂ {X : Type _} {M : X → Type _} {R : (x : X) → M x → Type _}
    (G : (x : X) → (m : M x) → R x m) {x x' : X} (hx : x = x') {m : M x} {m' : M x'}
    (hm : HEq m m') : HEq (G x m) (G x' m') := by
  subst hx
  cases hm
  rfl

namespace OracleVerifier

section Transcripts

variable {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- The decision on a completed transcript: at its path and view, with the bundle queries answered
from the input data and the transcript's oracle messages. -/
def decideOn (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (tr : Generic.Transcript oracleRoles protocol) : OracleComp ambient (Option (StmtOut tr.path))
      :=
  V.decideWith stmt tr.path (toView protocol tr) (data, oracleMessages protocol tr)

/-- The output data on a completed transcript: the output map at its path and view, applied to
the input data and the transcript's oracle messages. -/
def outputOn (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (tr : Generic.Transcript oracleRoles protocol) : (outputOracles tr.path).Data :=
  (V.outputMap stmt tr.path (toView protocol tr)).f (data, oracleMessages protocol tr)

end Transcripts

variable {ι : Type} {ambient : OracleSpec ι}
  {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol₁ → Type} {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type}
  {middle : Path protocol₁ → OracleBundle}
  {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}

/-- The split path of an appended run with the split views, the prefix bundle data and the suffix
oracle messages. -/
abbrev SplitRun (inputOracles : OracleBundle) (protocol₁ : OracleProtocol)
    (protocol₂ : Path protocol₁ → OracleProtocol) :=
  (z : (path' : Path protocol₁) × Path (protocol₂ path')) × (View protocol₁ z.1 × View
    (protocol₂ z.1) z.2) ×
    ((pathBundle inputOracles protocol₁ z.1).Data ×
      (oracleMessageBundle (protocol₂ z.1) z.2).Data)

/-- In an appended run, the split path, views and bundle data are those of the two parts. -/
theorem splitRun_append (data : inputOracles.Data) (tr₁ : Generic.Transcript oracleRoles protocol₁)
    (tr₂ : Generic.Transcript oracleRoles (protocol₂ tr₁.path)) :
    (⟨Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂).path,
      (View.split protocol₁ protocol₂ _ (toView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂)),
        (splitPathBundle (inputOracles := inputOracles) (Generic.Transcript.append protocol₁
          protocol₂ tr₁
          tr₂).path).f
          (data, oracleMessages _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)))⟩ :
      SplitRun inputOracles protocol₁ protocol₂) =
      ⟨⟨tr₁.path, tr₂.path⟩, ((toView protocol₁ tr₁, toView _ tr₂),
        ((data, oracleMessages protocol₁ tr₁), oracleMessages _ tr₂))⟩ := by
  refine sigma_extend' (B := fun z : (path' : Path protocol₁) × Path (protocol₂ path') =>
    (pathBundle inputOracles protocol₁ z.1).Data ×
      (oracleMessageBundle (protocol₂ z.1) z.2).Data)
    (toView_split_append protocol₁ protocol₂ tr₁ tr₂) ?_
  exact congrArg (fun z : SplitOracleMessages protocol₁ protocol₂ =>
      (⟨z.1, ((data, z.2.1), z.2.2)⟩ :
        (z : (path' : Path protocol₁) × Path (protocol₂ path')) × (pathBundle inputOracles
          protocol₁ z.1).Data ×
          (oracleMessageBundle (protocol₂ z.1) z.2).Data))
    (splitOracleMessages_oracleMessages protocol₁ protocol₂ tr₁ tr₂)

/-- The decision of an appended verifier on an appended run, followed by a continuation `k` that
reads the final decision and the output data, packaged with the result type. It equals the prefix
decision, the suffix decision and the continuation in sequence. The continuation also reads a
value `y` at the split path, given again as `y'` at the pair of paths. The stage chains of
`ArkLib.Interactive.StageChain` use `y` to carry a later transcript and its output
compatibility through the equation. -/
theorem append_decideOn_bind {Y : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → Type uY}
    {Z : (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) → Y path₁ path₂ → Type}
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂)
    (k : (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) → (y : Y path₁ path₂)
      → U path₁ path₂ →
      (outputOracles path₁ path₂).Data →
      OracleComp ambient (Option (Z path₁ path₂ y)))
    (stmt : StmtIn) (data : inputOracles.Data) (tr₁ : Generic.Transcript oracleRoles protocol₁)
    (tr₂ : Generic.Transcript oracleRoles (protocol₂ tr₁.path))
    (y : Y (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
      tr₂).path).1
      (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path).2)
    (y' : Y tr₁.path tr₂.path) (hy : HEq y y') :
    (⟨Z _ _ y, (V₁.append V₂ compatible).decideOn stmt data (Generic.Transcript.append protocol₁
      protocol₂
      tr₁ tr₂) >>=
      fun
        | none => pure none
        | some out => k _ _ y out
          ((V₁.append V₂ compatible).outputOn stmt data (Generic.Transcript.append protocol₁
            protocol₂ tr₁
            tr₂))⟩ :
      (β : Type) × OracleComp ambient (Option β)) =
    ⟨Z _ _ y', V₁.decideOn stmt data tr₁ >>= fun
      | none => pure none
      | some mid => (V₂ tr₁.path).decideOn mid (V₁.outputOn stmt data tr₁) tr₂ >>= fun
        | none => pure none
        | some out => k _ _ y' out
          ((V₂ tr₁.path).outputOn mid (V₁.outputOn stmt data tr₁) tr₂)⟩ := by
  have hΞ := sigma_extend (B := fun z : (path : Path protocol₁) × Path (protocol₂ path) => Y z.1
    z.2)
    (splitRun_append (inputOracles := inputOracles) data tr₁ tr₂) hy
  have h2 := congrArg (fun Ξ : (z : (path : Path protocol₁) × Path (protocol₂ path)) ×
      ((View protocol₁ z.1 × View (protocol₂ z.1) z.2) × ((pathBundle inputOracles protocol₁
        z.1).Data ×
        (oracleMessageBundle (protocol₂ z.1) z.2).Data)) × Y z.1 z.2 =>
    (⟨Z Ξ.1.1 Ξ.1.2 Ξ.2.2, V₁.decideWith stmt Ξ.1.1 Ξ.2.1.1.1 Ξ.2.1.2.1 >>= fun
      | none => pure none
      | some mid => (V₂ Ξ.1.1).decideWith mid Ξ.1.2 Ξ.2.1.1.2
          ((V₁.outputMap stmt Ξ.1.1 Ξ.2.1.1.1).f Ξ.2.1.2.1, Ξ.2.1.2.2) >>= fun
        | none => pure none
        | some out => k Ξ.1.1 Ξ.1.2 Ξ.2.2 out (((V₂ Ξ.1.1).outputMap mid Ξ.1.2 Ξ.2.1.1.2).f
            ((V₁.outputMap stmt Ξ.1.1 Ξ.2.1.1.1).f Ξ.2.1.2.1, Ξ.2.1.2.2))⟩ :
      (β : Type) × OracleComp ambient (Option β))) hΞ
  refine Eq.trans ?_ (h2.trans ?_)
  rotate_left
  · refine congrArg (Sigma.mk _) ?_
    refine congrArg (_ >>= ·) (funext fun o => ?_)
    cases o with
    | none => rfl
    | some mid =>
      refine congrArg (_ >>= ·) (funext fun o' => ?_)
      cases o' <;> rfl
  refine congrArg (Sigma.mk _) ?_
  simp only [decideOn, outputOn]
  rw [append_decideWith, bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => exact LawfulMonad.pure_bind _ _
  | some mid =>
    refine bind_congr_of_forall_mem_support _ fun o' _ => ?_
    cases o' with
    | none => rfl
    | some out =>
      exact congrArg (k _ _ y out) (compatible.agrees stmt _ _ _ mid ho)

/-- Binding a computation to a continuation that returns every result unchanged is the
computation. -/
theorem bind_eq_self_of_forall {α : Type} (x : OracleComp ambient α)
    {f : α → OracleComp ambient α} (hf : ∀ a, f a = pure a) : x >>= f = x := by
  rw [funext hf, _root_.bind_pure]

/-- The decision of an appended verifier on an appended run, packaged with its statement type. -/
theorem append_decideOn_sigma (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles
    middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier ambient (protocol₂ path') (StmtOut path')
      (U path') (middle path') (outputOracles path'))
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path)) :
    (⟨_, (V₁.append V₂ compatible).decideOn stmt data (Generic.Transcript.append protocol₁ protocol₂
      tr₁
      tr₂)⟩ :
      (β : Type) × OracleComp ambient (Option β)) =
    ⟨U tr₁.path tr₂.path, V₁.decideOn stmt data tr₁ >>= fun
      | none => pure none
      | some mid => (V₂ tr₁.path).decideOn mid (V₁.outputOn stmt data tr₁) tr₂⟩ := by
  have h := append_decideOn_bind (Y := fun _ _ => Unit) (Z := fun path₁ path₂ _ => U path₁ path₂)
    V₁ V₂ compatible (fun _ _ _ out _ => pure (some out)) stmt data tr₁ tr₂ ⟨⟩ ⟨⟩ HEq.rfl
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (Sigma.mk _)
      (bind_eq_self_of_forall _ fun o => by cases o <;> rfl).symm
  · refine congrArg (Sigma.mk _) (congrArg (_ >>= ·) (funext fun o => ?_))
    cases o with
    | none => rfl
    | some mid => exact bind_eq_self_of_forall _ fun o => by cases o <;> rfl

/-- The decision of an appended verifier on an appended run is the prefix decision on the prefix
run followed, after acceptance, by the suffix decision on the suffix run. The suffix decision
starts from the accepted intermediate statement and the prefix output data. The two sides have
the statement types of the appended path and of the two parts. The equation is an `HEq`. -/
theorem append_decideOn (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path)) :
    HEq ((V₁.append V₂ compatible).decideOn stmt data (Generic.Transcript.append protocol₁ protocol₂
      tr₁
      tr₂))
      (V₁.decideOn stmt data tr₁ >>= fun
        | none => pure none
        | some mid => (V₂ tr₁.path).decideOn mid (V₁.outputOn stmt data tr₁) tr₂) :=
  (Sigma.mk.inj_iff.mp (append_decideOn_sigma V₁ V₂ compatible stmt data tr₁ tr₂)).2

/-- The output data of an appended verifier on an appended run, once the prefix decision accepts
`mid`, is the suffix output data on the suffix run from `mid` and the prefix output data. -/
theorem append_outputOn (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path))
      (mid : StmtOut tr₁.path)
    (hmid : some mid ∈ support (V₁.decideOn stmt data tr₁)) :
    HEq ((V₁.append V₂ compatible).outputOn stmt data (Generic.Transcript.append protocol₁ protocol₂
      tr₁
      tr₂))
      ((V₂ tr₁.path).outputOn mid (V₁.outputOn stmt data tr₁) tr₂) := by
  have hΞ := splitRun_append (inputOracles := inputOracles) data tr₁ tr₂
  have hT := congrArg (fun Ξ : SplitRun inputOracles protocol₁ protocol₂ => StmtOut Ξ.1.1) hΞ.symm
  have hX : (⟨_, cast hT mid⟩ : (Ξ : SplitRun inputOracles protocol₁ protocol₂) × StmtOut Ξ.1.1)
    = ⟨_, mid⟩ :=
    Sigma.ext hΞ (cast_heq _ _)
  have hsupp := (congrArg (fun X : (Ξ : SplitRun inputOracles protocol₁ protocol₂) × StmtOut Ξ.1.1
    =>
    some X.2 ∈ support (V₁.decideWith stmt X.1.1.1 X.1.2.1.1 X.1.2.2.1)) hX).mpr hmid
  refine HEq.trans (heq_of_eq (compatible.agrees stmt _ _ _ _ hsupp)) ?_
  exact congr_arg_heq (fun X : (Ξ : SplitRun inputOracles protocol₁ protocol₂) × StmtOut Ξ.1.1 =>
    ((V₂ X.1.1.1).outputMap X.2 X.1.1.2 X.1.2.1.2).f
      ((V₁.outputMap stmt X.1.1.1 X.1.2.1.1).f X.1.2.2.1, X.1.2.2.2)) hX

end OracleVerifier

/-! ### Associativity of appended protocols and transcripts -/

section Assoc
variable {P : PFunctor.{uA, u}} {α : Type v} {β : Type w} {γ : Type z}

/-- Grafting `R` and then, at each path of the result, the tree `G` selects at the split path,
gives the same tree as grafting at each path of `s` the graft of `R` and `G` there. -/
theorem append_append_split : (s : FreeM P α) →
    (R : Path s → FreeM P β) → (G : (path : Path s) → Path (R path) → FreeM P γ) →
    (s.append R).append (fun q => G (Path.split s R q).1 (Path.split s R q).2) =
      s.append fun path => (R path).append (G path)
  | .pure _, _, _ => rfl
  | .liftBind a rest, R, G => congrArg (FreeM.liftBind a) (funext fun b =>
      append_append_split (rest b) (fun path => R ⟨b, path⟩) (fun path => G ⟨b, path⟩))

namespace Generic.Transcript

variable {roles : PFunctor.Lens P rolePoly.{u}}

/-- Transcripts through a node with equal branch families are heterogeneously equal when their
moves agree and their remaining transcripts are heterogeneously equal. -/
theorem heq_node {a : P.A} {F F' : P.B a → FreeM P γ} (hF : F = F')
    (d : rolePoly.B (roles.toFunA a)) {x : Generic.Transcript roles (F (roles.toFunB a d))}
    {x' : Generic.Transcript roles (F' (roles.toFunB a d))} (h : HEq x x') :
    HEq (⟨d, x⟩ : Generic.Transcript roles (FreeM.liftBind a F))
      (⟨d, x'⟩ : Generic.Transcript roles (FreeM.liftBind a F')) := by
  subst hF; cases h; rfl

/-- Appending a third transcript to an appended pair agrees with appending to the first
transcript the append of the other two. The third transcript is given at the split path of the
appended pair and again at the pair of paths, and the two are heterogeneously equal. -/
theorem append_append_heq : (s : FreeM P α) → (R : Path s → FreeM P β) →
    (G : (path : Path s) → Path (R path) → FreeM P γ) → (tr₁ : Generic.Transcript roles s) →
    (tr₂ : Generic.Transcript roles (R tr₁.path)) →
    (tr₃ : Generic.Transcript roles (G (Path.split s R (append s R tr₁ tr₂).path).1
      (Path.split s R (append s R tr₁ tr₂).path).2)) →
    (tr₃' : Generic.Transcript roles (G tr₁.path tr₂.path)) → HEq tr₃ tr₃' →
    HEq (append (s.append R) (fun q => G (Path.split s R q).1 (Path.split s R q).2)
        (append s R tr₁ tr₂) tr₃)
      (append s (fun path => (R path).append (G path)) tr₁ (append (R tr₁.path) (G tr₁.path)
        tr₂ tr₃'))
  | .pure _, _, _, ⟨⟩, _, _, _, h => by cases h; rfl
  | .liftBind a rest, R, G, ⟨d, tr₁⟩, tr₂, tr₃, tr₃', h =>
    heq_node (roles := roles) (funext fun b => append_append_split (rest b) (fun path => R ⟨b,
      path⟩)
      (fun path => G ⟨b, path⟩)) d
      (append_append_heq (rest (roles.toFunB a d)) (fun path => R ⟨_, path⟩) (fun path => G ⟨_,
        path⟩)
        tr₁ tr₂ tr₃ tr₃' h)

end Generic.Transcript
end Assoc

section Helpers

namespace Generic.Transcript

variable {P : PFunctor.{uA, u}} {α : Type v} {β : Type w} {roles : PFunctor.Lens P rolePoly.{u}}

/-- The split of the path of an appended transcript is the pair of the two paths. -/
theorem split_path_append (s₁ : FreeM P α) (s₂ : Path s₁ → FreeM P β) (tr₁ : Generic.Transcript
    roles s₁)
    (tr₂ : Generic.Transcript roles (s₂ tr₁.path)) :
    Path.split s₁ s₂ (append s₁ s₂ tr₁ tr₂).path = ⟨tr₁.path, tr₂.path⟩ := by
  rw [path_append]
  exact Path.split_append s₁ s₂ tr₁.path tr₂.path

/-- Appended transcripts of equal suffix families are heterogeneously equal only if their prefixes
are equal and their suffixes are heterogeneously equal. -/
theorem eq_and_heq_of_append_heq {s₁ : FreeM P α} {s₂ s₂' : Path s₁ → FreeM P β} (hs : s₂ = s₂')
    {tr₁ tr₁' : Generic.Transcript roles s₁} {tr₂ : Generic.Transcript roles (s₂ tr₁.path)}
    {tr₂' : Generic.Transcript roles (s₂' tr₁'.path)}
    (h : HEq (append s₁ s₂ tr₁ tr₂) (append s₁ s₂' tr₁' tr₂')) : tr₁ = tr₁' ∧ HEq tr₂ tr₂' := by
  subst hs
  have h' := congrArg (split s₁ s₂) (eq_of_heq h)
  rw [split_append, split_append] at h'
  exact Sigma.mk.inj_iff.mp h'

end Generic.Transcript

/-- Pairs over equal indices are heterogeneously equal when their components are. -/
theorem heq_prod_mk {Q : Sort _} {Y₁ Y₂ : Q → Type _} {q q' : Q} (hq : q = q') {a : Y₁ q}
    {a' : Y₁ q'} {b : Y₂ q} {b' : Y₂ q'} (ha : HEq a a') (hb : HEq b b') :
    HEq ((a, b) : Y₁ q × Y₂ q) ((a', b') : Y₁ q' × Y₂ q') := by
  subst hq; cases ha; cases hb; rfl

section SigmaComp

variable {ι : Type u} {ambient : OracleSpec.{u, u} ι}

/-- Rejecting computations of equal result types are equal as packaged computations. -/
theorem sigma_pure_none {β β' : Type u} (h : β = β') :
    (⟨β, pure none⟩ : (β : Type u) × OracleComp ambient (Option β)) = ⟨β', pure none⟩ := by
  subst h; rfl

/-- Binding one computation to continuations that agree as packaged computations, with equal
result types, gives packaged computations that agree. -/
theorem sigma_bind_congr {α β β' : Type u} (hβ : β = β') (x : OracleComp ambient α)
    {F : α → OracleComp ambient (Option β)} {G : α → OracleComp ambient (Option β')}
    (h : ∀ a, (⟨β, F a⟩ : (β : Type u) × OracleComp ambient (Option β)) = ⟨β', G a⟩) :
    (⟨β, x >>= F⟩ : (β : Type u) × OracleComp ambient (Option β)) = ⟨β', x >>= G⟩ := by
  subst hβ
  rw [funext fun a => eq_of_heq (Sigma.mk.inj_iff.mp (h a)).2]

/-- An accepted result of one packaged computation gives a heterogeneously equal accepted result
of an equal packaged computation. -/
theorem exists_mem_support_of_sigma_eq {β β' : Type u} {x : OracleComp ambient (Option β)}
    {y : OracleComp ambient (Option β')}
    (h : (⟨β, x⟩ : (β : Type u) × OracleComp ambient (Option β)) = ⟨β', y⟩) {b : β}
    (hb : some b ∈ support x) : ∃ b' : β', HEq b b' ∧ some b' ∈ support y := by
  obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.mp h
  cases hxy
  exact ⟨b, HEq.rfl, hb⟩

end SigmaComp

/-- Quadruples over equal indices are heterogeneously equal when their components are. -/
theorem heq_tuple4 {Q : Sort _} {Y₁ Y₂ Y₃ Y₄ : Q → Type _} {q q' : Q} (hq : q = q')
    {a : Y₁ q} {a' : Y₁ q'} {b : Y₂ q} {b' : Y₂ q'} {c : Y₃ q} {c' : Y₃ q'} {d : Y₄ q}
    {d' : Y₄ q'} (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d') :
    HEq ((a, b, c, d) : Y₁ q × Y₂ q × Y₃ q × Y₄ q)
      ((a', b', c', d') : Y₁ q' × Y₂ q' × Y₃ q' × Y₄ q') := by
  subst hq; cases ha; cases hb; cases hc; cases hd; rfl

/-- Triples over equal indices are heterogeneously equal when their components are. -/
theorem heq_tuple3 {Q : Sort _} {Y₁ Y₂ Y₃ : Q → Type _} {q q' : Q} (hq : q = q')
    {a : Y₁ q} {a' : Y₁ q'} {b : Y₂ q} {b' : Y₂ q'} {c : Y₃ q} {c' : Y₃ q'}
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') :
    HEq ((a, b, c) : Y₁ q × Y₂ q × Y₃ q) ((a', b', c') : Y₁ q' × Y₂ q' × Y₃ q') := by
  subst hq; cases ha; cases hb; cases hc; rfl

end Helpers

namespace OracleVerifier

variable {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Verifiers with the same decision function decide alike on every run. -/
theorem decideOn_eq_of_decide_eq {V V' : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles}
    (h : V.decide = V'.decide) : V.decideOn = V'.decideOn := by
  unfold decideOn decideWith
  rw [h]

end OracleVerifier

/-- The decision of an appended verifier depends on the suffix verifiers only through their
decision functions. -/
theorem OracleVerifier.append_decide_congr {ι : Type} {ambient : OracleSpec ι}
    {inputOracles : OracleBundle}
    {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    {middle : Path protocol₁ → OracleBundle}
    {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    {V₂ V₂' : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path)
      (U path) (middle path) (outputOracles path)}
    (compatible : OracleVerifier.OutputCompatibility V₁ V₂)
    (compatible' : OracleVerifier.OutputCompatibility V₁ V₂')
    (h : ∀ path, (V₂ path).decide = (V₂' path).decide) :
    (V₁.append V₂ compatible).decide = (V₁.append V₂' compatible').decide := by
  simp only [OracleVerifier.append, h]



/-! ### Reassociation of appended verifiers -/

namespace OracleVerifier

section Reassociation

variable {ι : Type} {ambient : OracleSpec ι}
  {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol}
  {protocol₃ : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
  {W : (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) → Path (protocol₃ path₁ path₂)
    → Type}
  {middle : Path protocol₁ → OracleBundle}
  {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}
  {finals :
    (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) → Path (protocol₃ path₁ path₂)
      → OracleBundle}
  (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
  (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
    (middle path) (outputOracles path))
  (V₃ : (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) →
    OracleVerifier ambient (protocol₃ path₁ path₂) (U path₁ path₂) (W path₁ path₂) (outputOracles
      path₁ path₂) (finals path₁ path₂))
  (c₁₂ : OutputCompatibility V₁ V₂)
  (cL : OutputCompatibility (V₁.append V₂ c₁₂)
    fun P => V₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂ P).2)
  (c₂₃ : (path : Path protocol₁) → OutputCompatibility (V₂ path) (V₃ path))
  (cR : OutputCompatibility V₁ fun path => (V₂ path).append (V₃ path) (c₂₃ path))

/-- The left association decides as the three decisions in sequence. -/
theorem append_append_decideOn_sigma_left (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path))
    (tr₃ : Generic.Transcript oracleRoles (protocol₃
      (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path).1
      (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path).2))
    (tr₃' : Generic.Transcript oracleRoles (protocol₃ tr₁.path tr₂.path)) (h : HEq tr₃ tr₃') :
    (⟨_, ((V₁.append V₂ c₁₂).append
        (fun P => V₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂ P).2)
          cL).decideOn stmt data
        (Generic.Transcript.append (protocol₁.append protocol₂)
          (fun P => protocol₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂
            P).2)
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) tr₃)⟩ :
      (β : Type) × OracleComp ambient (Option β)) =
    ⟨W tr₁.path tr₂.path tr₃'.path, V₁.decideOn stmt data tr₁ >>= fun
      | none => pure none
      | some m => (V₂ tr₁.path).decideOn m (V₁.outputOn stmt data tr₁) tr₂ >>= fun
        | none => pure none
        | some mid => (V₃ tr₁.path tr₂.path).decideOn mid
            ((V₂ tr₁.path).outputOn m (V₁.outputOn stmt data tr₁) tr₂) tr₃'⟩ := by
  have hl := append_decideOn_sigma (V₁.append V₂ c₁₂)
    (fun P => V₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂ P).2)
      cL stmt data
    (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) tr₃
  have hct := append_decideOn_bind (Y := fun path₁ path₂ => Generic.Transcript oracleRoles
      (protocol₃ path₁
    path₂))
    (Z := fun path₁ path₂ y => W path₁ path₂ y.path) V₁ V₂ c₁₂
    (fun path₁ path₂ y mid d => (V₃ path₁ path₂).decideOn mid d y) stmt data tr₁ tr₂ tr₃ tr₃' h
  refine hl.trans (Eq.trans ?_ hct)
  refine congrArg (Sigma.mk _) (congrArg (_ >>= ·) (funext fun o => ?_))
  cases o <;> rfl

/-- The right association decides as the three decisions in sequence. -/
theorem append_append_decideOn_sigma_right (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path))
    (tr₃' : Generic.Transcript oracleRoles (protocol₃ tr₁.path tr₂.path)) :
    (⟨_, (V₁.append (fun path' => (V₂ path').append (V₃ path') (c₂₃ path')) cR).decideOn stmt data
        (Generic.Transcript.append protocol₁ (fun path' => (protocol₂ path').append (protocol₃
          path')) tr₁
          (Generic.Transcript.append (protocol₂ tr₁.path) (protocol₃ tr₁.path) tr₂ tr₃'))⟩ :
      (β : Type) × OracleComp ambient (Option β)) =
    ⟨W tr₁.path tr₂.path tr₃'.path, V₁.decideOn stmt data tr₁ >>= fun
      | none => pure none
      | some m => (V₂ tr₁.path).decideOn m (V₁.outputOn stmt data tr₁) tr₂ >>= fun
        | none => pure none
        | some mid => (V₃ tr₁.path tr₂.path).decideOn mid
            ((V₂ tr₁.path).outputOn m (V₁.outputOn stmt data tr₁) tr₂) tr₃'⟩ := by
  have hβ := congrArg (fun z : (path' : Path (protocol₂ tr₁.path)) × Path (protocol₃ tr₁.path
    path') =>
    W tr₁.path z.1 z.2) (Generic.Transcript.split_path_append (protocol₂ tr₁.path) (protocol₃
      tr₁.path)
      tr₂ tr₃')
  refine (append_decideOn_sigma V₁ (fun path' => (V₂ path').append (V₃ path') (c₂₃ path'))
    cR stmt data tr₁
    (Generic.Transcript.append (protocol₂ tr₁.path) (protocol₃ tr₁.path) tr₂ tr₃')).trans
    (sigma_bind_congr hβ _ fun o => ?_)
  cases o with
  | none => exact sigma_pure_none hβ
  | some m =>
    refine (append_decideOn_sigma (V₂ tr₁.path) (V₃ tr₁.path) (c₂₃ tr₁.path) m
      (V₁.outputOn stmt data tr₁) tr₂ tr₃').trans ?_
    refine congrArg (Sigma.mk _) (congrArg (_ >>= ·) (funext fun o => ?_))
    cases o <;> rfl

/-- Reassociation of appended verifiers, for the decision. On a run of the left-associated protocol
and the corresponding run of the right-associated protocol, the two associations decide alike. The
third transcript is given at the split path and at the pair of paths, and the two are
heterogeneously equal; `Generic.Transcript.append_append_heq` relates the two runs. The two sides
have the statement types of the two protocols. The equation is therefore an `HEq`. -/
theorem append_append_decideOn (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path))
    (tr₃ : Generic.Transcript oracleRoles (protocol₃
      (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path).1
      (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path).2))
    (tr₃' : Generic.Transcript oracleRoles (protocol₃ tr₁.path tr₂.path)) (h : HEq tr₃ tr₃') :
    HEq (((V₁.append V₂ c₁₂).append
        (fun P => V₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂ P).2)
          cL).decideOn stmt data
        (Generic.Transcript.append (protocol₁.append protocol₂)
          (fun P => protocol₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂
            P).2)
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) tr₃))
      ((V₁.append (fun path => (V₂ path).append (V₃ path) (c₂₃ path)) cR).decideOn stmt data
        (Generic.Transcript.append protocol₁ (fun path => (protocol₂ path).append (protocol₃ path))
          tr₁
          (Generic.Transcript.append (protocol₂ tr₁.path) (protocol₃ tr₁.path) tr₂ tr₃'))) :=
  (Sigma.mk.inj_iff.mp ((append_append_decideOn_sigma_left V₁ V₂ V₃ c₁₂ cL stmt data tr₁ tr₂
    tr₃ tr₃' h).trans (append_append_decideOn_sigma_right V₁ V₂ V₃ c₂₃ cR stmt data tr₁ tr₂
      tr₃').symm)).2

/-- Reassociation of appended verifiers, for the output data. Once the first decision accepts `m`
and the second accepts `mid` from it, the two associations export the same output data: the
third verifier's output data on its run. -/
theorem append_append_outputOn (stmt : StmtIn) (data : inputOracles.Data)
    (tr₁ : Generic.Transcript oracleRoles protocol₁) (tr₂ : Generic.Transcript oracleRoles
      (protocol₂ tr₁.path))
    (tr₃ : Generic.Transcript oracleRoles (protocol₃
      (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path).1
      (Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂).path).2))
    (tr₃' : Generic.Transcript oracleRoles (protocol₃ tr₁.path tr₂.path)) (h : HEq tr₃ tr₃')
      (m : StmtOut tr₁.path)
    (hm : some m ∈ support (V₁.decideOn stmt data tr₁)) (mid : U tr₁.path tr₂.path)
    (hmid : some mid ∈ support ((V₂ tr₁.path).decideOn m (V₁.outputOn stmt data tr₁) tr₂)) :
    HEq (((V₁.append V₂ c₁₂).append
        (fun P => V₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂ P).2)
          cL).outputOn stmt data
        (Generic.Transcript.append (protocol₁.append protocol₂)
          (fun P => protocol₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂
            P).2)
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) tr₃))
      ((V₁.append (fun path => (V₂ path).append (V₃ path) (c₂₃ path)) cR).outputOn stmt data
        (Generic.Transcript.append protocol₁ (fun path => (protocol₂ path).append (protocol₃ path))
          tr₁
          (Generic.Transcript.append (protocol₂ tr₁.path) (protocol₃ tr₁.path) tr₂ tr₃'))) := by
  have hR := (append_outputOn V₁ (fun path => (V₂ path).append (V₃ path) (c₂₃ path))
    cR stmt data tr₁
    (Generic.Transcript.append (protocol₂ tr₁.path) (protocol₃ tr₁.path) tr₂ tr₃') m hm).trans
    (append_outputOn (V₂ tr₁.path) (V₃ tr₁.path) (c₂₃ tr₁.path) m (V₁.outputOn stmt data tr₁)
      tr₂ tr₃' mid hmid)
  have hmem : some mid ∈ support (V₁.decideOn stmt data tr₁ >>= fun
      | none => pure none
      | some m => (V₂ tr₁.path).decideOn m (V₁.outputOn stmt data tr₁) tr₂) :=
    by rw [mem_support_bind_iff]; exact ⟨some m, hm, hmid⟩
  obtain ⟨mid', hmid', hmem'⟩ := exists_mem_support_of_sigma_eq
    (append_decideOn_sigma V₁ V₂ c₁₂ stmt data tr₁ tr₂).symm hmem
  have hd := append_outputOn V₁ V₂ c₁₂ stmt data tr₁ tr₂ m hm
  have hz := Generic.Transcript.split_path_append protocol₁ protocol₂ tr₁ tr₂
  have hX : (⟨Path.split protocol₁ protocol₂ (Generic.Transcript.append protocol₁ protocol₂ tr₁
      tr₂).path,
      (tr₃, mid', (V₁.append V₂ c₁₂).outputOn stmt data (Generic.Transcript.append protocol₁
        protocol₂ tr₁
        tr₂))⟩ :
      (z : (path : Path protocol₁) × Path (protocol₂ path)) × Generic.Transcript oracleRoles
        (protocol₃ z.1
        z.2) × U z.1 z.2 ×
        ((outputOracles z.1 z.2).Data)) =
      ⟨⟨tr₁.path, tr₂.path⟩,
        (tr₃', mid, (V₂ tr₁.path).outputOn m (V₁.outputOn stmt data tr₁) tr₂)⟩ :=
    Sigma.ext hz (heq_tuple3 (Y₁ := fun z => Generic.Transcript oracleRoles (protocol₃ z.1 z.2))
      (Y₂ := fun z => U z.1 z.2) (Y₃ := fun z => (outputOracles z.1 z.2).Data) hz h hmid'.symm hd)
  refine (append_outputOn (V₁.append V₂ c₁₂)
    (fun P => V₃ (Path.split protocol₁ protocol₂ P).1 (Path.split protocol₁ protocol₂ P).2)
      cL stmt data
    (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) tr₃ mid' hmem').trans (HEq.trans ?_
      hR.symm)
  exact congr_arg_heq (fun X : (z : (path : Path protocol₁) × Path (protocol₂ path)) ×
      Generic.Transcript oracleRoles (protocol₃ z.1 z.2) × U z.1 z.2 × (outputOracles z.1 z.2).Data
        =>
    (V₃ X.1.1 X.1.2).outputOn X.2.2.1 X.2.2.2 X.2.1) hX

end Reassociation

end OracleVerifier

end Interactive
