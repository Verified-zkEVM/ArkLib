/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Composition
public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.Choreo.Repeat

/-!
# Perfect completeness of composed scripts

This module proves that `Choreo.bindPath`, `Choreo.bind`, `Choreo.repeatUp` and
`Choreo.repeatDown` preserve perfect completeness. Perfect completeness is stated on the joint
run (`Choreo.jointRun`). The joint run is the meaning of a script in which the honest prover and
the verifier run together.
`Choreo.PerfectlyComplete s relIn relOut` says that every possible outcome of the joint run on an
input in `relIn` accepts, and that the prover's output lies in `relOut`. The theorem
`Choreo.oracleReduction_completeness_of_jointRun` turns it into completeness with error `0` of the
projected oracle reduction, for every challenge oracle (`Choreo.PerfectlyComplete.completeness`).

The composition theorems rest on one decomposition of the joint run of `s₁.bindPath s₂`
(`Choreo.support_jointRunAux_bindPath`). Every possible outcome of the composed run is the outcome
of a run of `s₂` started from a possible outcome of `s₁`. That run of `s₂` starts with the
intermediate statement, the intermediate oracle data and the prover's state that `s₁` outputs. Its
running verdict is the verdict of `s₁`.

## Main definitions

* `Choreo.PerfectlyComplete`: every possible outcome of the joint run accepts and lands in the
  output relation.

## Main statements

* `Choreo.jointRunAux_mapBundle`: the joint run of `s.mapBundle m` on `d'` is the joint run of `s`
  on `m.f d'`.
* `Choreo.support_jointRunAux_bindPath`: the decomposition of the possible outcomes of
  `s₁.bindPath s₂`.
* `Choreo.PerfectlyComplete.bindPath`, `Choreo.PerfectlyComplete.bind`: perfect completeness of a
  composition from that of its parts, through an intermediate relation.
* `Choreo.PerfectlyComplete.bind_at`: the same at one input, with the second part checked on each
  intermediate input.
* `Choreo.PerfectlyComplete.repeatUp`: perfect completeness of a loop from that of each round,
  through a relation `rels i` at each boundary.
* `Choreo.PerfectlyComplete.repeatDown`: the same for a loop that counts down.
* `Choreo.PerfectlyComplete.completeness`: the corollary for the projected oracle reduction.

## Implementation notes

The decomposition is a statement about supports. Its proof is an induction on `s₁` that uses
`support_simulateQ_of_support_eq_univ`. The joint run lifts each sub-run into the challenge oracle
of a larger protocol. Each lift answers every query and therefore keeps the support. A check is a
`verifierRun` step (`Choreo.check`) and needs no case of its own.

`ArkLib.Interactive.Choreo.CompletenessError` states completeness with an error. There a script
is complete outside named bad events at its challenges (`Choreo.CompleteOutside`), and the bound
on those events gives the error. Composition appends the bad events of the parts.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM OracleComp

/-! ### Supports of the lifts of the joint run -/

section lifts

/-- The lift of a sub-run below a move keeps its support. The lift answers each coin query by a
coin query and each challenge query by a challenge query, which may return any value. -/
theorem support_simulateQ_liftChalChild {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit} (b : P.B a) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec roles (next b)) α) :
    support (simulateQ (liftChalChild roles b) oa) = support oa :=
  support_simulateQ_of_support_eq_univ _
    (fun t => by rcases t with q | ch <;> exact OracleComp.support_query _) oa

/-- Running prover coins in the oracles of the joint run keeps their support. -/
theorem support_liftUnif {m : Mode} {p : m.Tree} {α : Type} (comp : ProbComp α) :
    support (liftUnif (m := m) (p := p) comp) = support comp :=
  support_simulateQ_of_support_eq_univ _ (fun t => by simp [liftUnifImpl]) comp

/-- The root challenge of the joint run may be any value. -/
theorem support_drawRootChal (m : Mode) {C : Type} {rest : m.Tree} :
    support (drawRootChal m (C := C) (rest := rest)) = Set.univ := by
  cases m <;> exact OracleComp.support_query _

/-- The lift of the sub-run after a public message keeps its support. -/
theorem support_simulateQ_liftChalMessage (m : Mode) {X : Type} {rest : X → m.Tree} (x : X)
    {α : Type} (oa : OracleComp (unifSpec + challengeSpec m.roles (rest x)) α) :
    support (simulateQ (liftChalMessage m x) oa) = support oa := by
  cases m
  · exact support_simulateQ_liftChalChild plainRoles (a := .message X) (next := rest) x oa
  · exact support_simulateQ_liftChalChild oracleRoles (a := .message X) (next := rest) x oa

/-- The lift of the sub-run after a challenge keeps its support. -/
theorem support_simulateQ_liftChalChallenge (m : Mode) {C : Type} {rest : m.Tree} {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec m.roles rest) α) :
    support (simulateQ (liftChalChallenge m (C := C)) oa) = support oa := by
  cases m
  · exact support_simulateQ_liftChalChild plainRoles (a := .challenge C) (next := fun _ => rest)
      () oa
  · exact support_simulateQ_liftChalChild oracleRoles (a := .challenge C) (next := fun _ => rest)
      () oa

/-- The lift of the sub-run after an oracle message keeps its support. -/
theorem support_simulateQ_liftChalOracle {X : Type} {I : OracleInterface X}
    {rest : OracleProtocolSpec} {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles rest) α) :
    support (simulateQ (liftChalOracle (X := X) (I := I)) oa) = support oa :=
  support_simulateQ_liftChalChild oracleRoles (a := .oracle X I) (next := fun _ => rest) () oa

end lifts

/-! ### Joint run of a transported script -/

/-- **Joint run along an oracle map.** The joint run of `s.mapBundle m` on the oracle data `d'` is
the joint run of `s` on `m.f d'`. -/
theorem jointRunAux_mapBundle : {mode : Mode} → {c c' : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : mode.Tree} →
    (s : Choreo mode c Out P Q StmtOut p) → (m : OracleMap c'.bundle c.bundle) →
    (pState : P) → (d' : c'.bundle.Data) → (ok : Bool) →
    (s.mapBundle m).jointRunAux pState d' ok = s.jointRunAux pState (m.f d') ok
  | _, _, _, _, _, _, _, _, .finish _ _, _, _, _, _ => by
      simp only [mapBundle, jointRunAux, VerifierComp.eval_mapBundle, OracleMap.comp,
        Function.comp_apply]
  | .plain, _, _, _, _, _, _, _, .send _ _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | .oracle, _, _, _, _, _, _, _, .send _ _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | .oracle, c, c', _, _, _, _, _, .sendOracle X I _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      refine bind_congr fun _ => ?_
      rw [jointRunAux_mapBundle]
      rfl
  | .plain, _, _, _, _, _, _, _, .challenge _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | .oracle, _, _, _, _, _, _, _, .challenge _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | _, _, _, _, _, _, _, _, .proverUpdate _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => jointRunAux_mapBundle k m _ d' ok
  | _, _, _, _, _, _, _, _, .verifierRun prog k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux, VerifierComp.eval_mapBundle]
      exact jointRunAux_mapBundle _ m pState d' _

/-! ### The possible outcomes of a composition -/

/-- The verdict `if b then some x else none` is present exactly when `b` holds. -/
private theorem isSome_ite_some_none {α : Type} (b : Bool) (x : α) :
    (if b = true then some x else none).isSome = b := by
  cases b <;> rfl

/-- **The possible outcomes of a composition.** Every possible outcome `obs` of the joint run of
`s₁.bindPath s₂` agrees with a possible outcome `o₂` of the joint run of `s₂` in the prover's
output and the verdict. That run of `s₂` starts from a possible outcome `o₁` of `s₁`. It runs on
the path of `o₁`'s transcript and its output statement, with its output oracle data and the
prover's final state. Its running verdict is whether `o₁` accepted. -/
theorem support_jointRunAux_bindPath : {m : Mode} → {c : OracleScope} → {Mid Out : OracleBundle} →
    {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} → {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    ∀ obs ∈ support ((s₁.bindPath s₂).jointRunAux pState d ok),
      ∃ o₁ ∈ support (s₁.jointRunAux pState d ok),
        ∃ o₂ ∈ support ((s₂ o₁.1.path o₁.2.1.1.1).jointRunAux o₁.2.1.2 o₁.2.1.1.2
            o₁.2.2.isSome),
          obs.2 = o₂.2
  | _, _, _, _, _, _, _, _, _, _, _, .finish oo dec, s₂, q, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, jointRunAux_mapBundle] at hobs
      refine ⟨_, (mem_support_pure_iff _ _).2 rfl, obs, ?_, rfl⟩
      rw [isSome_ite_some_none]
      exact hobs
  | .plain, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, hx, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, he⟩ :=
        support_jointRunAux_bindPath (k x) (fun path => s₂ ⟨x, path⟩) p' d ok res hres
      refine ⟨⟨⟨x, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, he⟩
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff]
      exact ⟨⟨x, p'⟩, hx, o₁, h₁, rfl⟩
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, hx, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, he⟩ :=
        support_jointRunAux_bindPath (k x) (fun path => s₂ ⟨x, path⟩) p' d ok res hres
      refine ⟨⟨⟨x, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, he⟩
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff]
      exact ⟨⟨x, p'⟩, hx, o₁, h₁, rfl⟩
  | .oracle, c, _, _, _, _, _, _, _, _, _, .sendOracle X I msg k, s₂, pState, d, ok, obs,
      hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalOracle, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, hx, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, he⟩ :=
        support_jointRunAux_bindPath (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
          (fun path => s₂ ⟨⟨⟩, path⟩) p' (d, x) ok res hres
      refine ⟨⟨⟨x, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, he⟩
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalOracle, mem_support_pure_iff]
      exact ⟨⟨x, p'⟩, hx, o₁, h₁, rfl⟩
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
      obtain ⟨ch, -, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, he⟩ :=
        support_jointRunAux_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) pState d ok res hres
      refine ⟨⟨⟨ch, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, he⟩
      simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff]
      exact ⟨ch, Set.mem_univ _, o₁, h₁, rfl⟩
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
      obtain ⟨ch, -, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, he⟩ :=
        support_jointRunAux_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) pState d ok res hres
      refine ⟨⟨⟨ch, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, he⟩
      simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff]
      exact ⟨ch, Set.mem_univ _, o₁, h₁, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, _, .proverUpdate step k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif] at hobs
      obtain ⟨p', hp', hobs⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, he⟩ := support_jointRunAux_bindPath k s₂ p' d ok obs hobs
      refine ⟨o₁, ?_, o₂, h₂, he⟩
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif]
      exact ⟨p', hp', h₁⟩
  | _, _, _, _, _, _, _, _, _, _, _, .verifierRun prog k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux] at hobs ⊢
      exact support_jointRunAux_bindPath _ s₂ pState d _ obs hobs

/-! ### Perfect completeness -/

/-- **Perfect completeness on the joint run.** For every input `(stmt, w) ∈ relIn`, consider the
joint run of `s` from the statement `stmt.1`, the oracle data `stmt.2` and the prover's state `w`.
Every possible outcome of that run accepts the prover's output claim, and that claim with the
prover's final state lies in `relOut`. It holds in both modes. In oracle mode it gives completeness
with error `0` of the projected oracle reduction (`PerfectlyComplete.completeness`). -/
def PerfectlyComplete {m : Mode} {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : m.Tree} (s : StmtIn → Choreo m (.base In) Out P Q StmtOut p)
    (relIn : Set ((StmtIn × In.Data) × P)) (relOut : Set ((StmtOut × Out.Data) × Q)) : Prop :=
  ∀ stmt w, (stmt, w) ∈ relIn → ∀ obs ∈ support (jointRun s stmt.1 stmt.2 w),
    obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut

namespace PerfectlyComplete

variable {m : Mode} {In Mid Out : OracleBundle} {StmtIn P Q R StmtMid StmtOut : Type}

/-- **Perfect completeness gives completeness of the oracle reduction.** A perfectly complete
oracle script projects to an oracle reduction that is complete with error `0` for every challenge
oracle. -/
theorem completeness {p : OracleProtocolSpec}
    {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut : Set ((StmtOut × Out.Data) × Q)}
    (h : PerfectlyComplete s relIn relOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles p)) :
    (oracleReduction s).completenessWithOracle oracle relIn relOut 0 :=
  oracleReduction_completeness_of_jointRun s relIn relOut h oracle

/-- **Perfect completeness of `bindPath`.** Suppose `s₁` is perfectly complete from `relIn` to
`relMid`. Suppose also that `s₂ path` is perfectly complete from `relMid` to `relOut` on every
path of `s₁`'s protocol. Then the composition is perfectly complete from `relIn` to `relOut`. -/
theorem bindPath {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    {s₁ : StmtIn → Choreo m (.base In) Mid P Q StmtMid p₁}
    {s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)}
    {relIn : Set ((StmtIn × In.Data) × P)} {relMid : Set ((StmtMid × Mid.Data) × Q)}
    {relOut : Set ((StmtOut × Out.Data) × R)}
    (h₁ : PerfectlyComplete s₁ relIn relMid)
    (h₂ : ∀ path, PerfectlyComplete (s₂ path) relMid relOut) :
    PerfectlyComplete (fun stmt => (s₁ stmt).bindPath s₂) relIn relOut := by
  intro stmt w hrel obs hobs
  obtain ⟨o₁, ho₁, o₂, ho₂, he⟩ :=
    support_jointRunAux_bindPath (s₁ stmt.1) s₂ w stmt.2 true obs hobs
  obtain ⟨hv₁, hmid⟩ := h₁ stmt w hrel o₁ ho₁
  rw [hv₁, Option.isSome_some] at ho₂
  rw [he]
  exact h₂ o₁.1.path o₁.2.1.1 o₁.2.1.2 hmid o₂ ho₂

/-- **Perfect completeness of `bind`.** If `s₁` is perfectly complete from `relIn` to `relMid` and
`s₂` from `relMid` to `relOut`, then `s₁` followed by `s₂` is perfectly complete from `relIn` to
`relOut`. -/
theorem bind {p₁ p₂ : m.Tree}
    {s₁ : StmtIn → Choreo m (.base In) Mid P Q StmtMid p₁}
    {s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂}
    {relIn : Set ((StmtIn × In.Data) × P)} {relMid : Set ((StmtMid × Mid.Data) × Q)}
    {relOut : Set ((StmtOut × Out.Data) × R)}
    (h₁ : PerfectlyComplete s₁ relIn relMid) (h₂ : PerfectlyComplete s₂ relMid relOut) :
    PerfectlyComplete (fun stmt => (s₁ stmt).bind s₂) relIn relOut :=
  bindPath (p₂ := fun _ => p₂) h₁ fun _ => h₂

/-- **Perfect completeness of `bind` at one input.** Suppose `s₁` is perfectly complete from
`relIn` to `relMid` and the input `((x, o), u)` lies in `relIn`. If every joint run of `s₂` on an
input in `relMid` accepts and lands in `relOut`, then so does every joint run of `s₁ x` followed by
`s₂` on the oracle data `o` and the witness `u`. This is `bind` with the second hypothesis stated
for each input in turn, which suits proofs that follow one honest run stage by stage. -/
theorem bind_at {p₁ p₂ : m.Tree} {s₁ : StmtIn → Choreo m (.base In) Mid P Q StmtMid p₁}
    {relIn : Set ((StmtIn × In.Data) × P)} {relMid : Set ((StmtMid × Mid.Data) × Q)}
    (h₁ : PerfectlyComplete s₁ relIn relMid) {x : StmtIn} {o : In.Data} {u : P}
    (hx : ((x, o), u) ∈ relIn) {s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂}
    {relOut : Set ((StmtOut × Out.Data) × R)}
    (h₂ : ∀ y d v, ((y, d), v) ∈ relMid → ∀ obs ∈ support (jointRun s₂ y d v),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut) :
    ∀ obs ∈ support (((s₁ x).bind s₂).jointRunAux u o true),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut :=
  bind h₁ (fun z => h₂ z.1 z.2) (x, o) u hx

/-- **Perfect completeness of `repeatUp`.** Let round `i` be perfectly complete from the relation
`rels i` to `rels (i + 1)`, for every `i < n`, and the tail from `rels n` to `relOut`. Then the
loop is perfectly complete from `rels 0` to `relOut`. -/
theorem repeatUp {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
    {Out : OracleBundle} {R StmtOut : Type} (n : ℕ) {q : m.Tree}
    {body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)}
    {tail : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q}
    (rels : (i : ℕ) → Set ((T i × (B i).Data) × W i)) {relOut : Set ((StmtOut × Out.Data) × R)}
    (hbody : ∀ i : Fin n, PerfectlyComplete (body i) (rels i) (rels (i + 1)))
    (htail : PerfectlyComplete tail (rels n) relOut) :
    PerfectlyComplete (Choreo.repeatUp n body tail) (rels 0) relOut := by
  induction n generalizing q with
  | zero => exact htail
  | succ n ih =>
    exact ih (fun i => hbody i.castSucc) (bind (hbody (Fin.last n)) htail)

/-- **Perfect completeness of `repeatDown`.** Let round `k` be perfectly complete from the relation
`rels (k + 1)` to `rels k`, for every `k < n`, and the tail from `rels 0` to `relOut`. Then the
loop that counts down is perfectly complete from `rels n` to `relOut`. -/
theorem repeatDown {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
    {Out : OracleBundle} {R StmtOut : Type} (n : ℕ) {q : m.Tree}
    {body : (k : Fin n) → T (k + 1) →
      Choreo m (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)}
    {tail : T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut q}
    (rels : (k : ℕ) → Set ((T k × (B k).Data) × W k)) {relOut : Set ((StmtOut × Out.Data) × R)}
    (hbody : ∀ k : Fin n, PerfectlyComplete (body k) (rels (k + 1)) (rels k))
    (htail : PerfectlyComplete tail (rels 0) relOut) :
    PerfectlyComplete (Choreo.repeatDown n body tail) (rels n) relOut := by
  induction n with
  | zero => exact htail
  | succ n ih =>
    exact bind (s₁ := body (Fin.last n)) (s₂ := Choreo.repeatDown n (fun k => body k.castSucc) tail)
      (hbody (Fin.last n)) (ih fun k => hbody k.castSucc)

end PerfectlyComplete

end Interactive.Choreo
