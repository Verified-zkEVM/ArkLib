/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Repeat
public import ArkLib.Interactive.Security.RoundByRound.BadEvents

/-!
# Challenge samplers of scripts (`Choreo.uniformDraw`)

A challenge node of a script's protocol is the position of one challenge in the protocol tree. It is
fixed by the moves before the challenge and by the values of the earlier prover messages, which
select the branch. Earlier challenge values and oracle messages do not select it. A challenge
sampler is a program that draws the challenge at each challenge node. The sampler is a parameter of
the security statement and never of the script. The headline round-by-round statements
(`rbrSoundness`, `rbrKnowledgeSoundness`) do not name it: they draw with the uniform handler
`challengeQueryImpl`, which instance search builds from the `SampleableType` instances of the
challenge types, and which is `⟨uniformDraw p⟩` (`challengeQueryImpl_eq_uniformDraw`). The `Using`
forms of these statements take the sampler as an argument. This module defines the uniform sampler,
which draws every challenge of type `C` by `$ᵗ C`, and shows that it composes. The uniform sampler
of `p₁.append p₂` is `combineDraw` of the uniform samplers of the parts. The uniform sampler of a
loop's protocol `repeatProtocolSpec p n q` is `repeatNodes` of those of the rounds and the tail, and
that of `repeatDownProtocolSpec p n q` is `repeatDownNodes` of them. These are the samplers that
`Choreo.rbrSoundnessUsing_bindPath`, `Choreo.rbrSoundnessUsing_repeatUp` and
`Choreo.rbrSoundnessUsing_repeatDown` produce from the samplers of the parts.

## Main definitions

* `Choreo.Draw p`: a challenge sampler for the protocol `p`.
* `Choreo.UniformChallenges p`: evidence, by the protocol spec `p`, that every challenge type of `p`
  has a `SampleableType` instance. `UniformChallenges.draw` draws every challenge with it.
* `Choreo.HasUniformChallenges p`: the class that instance search fills with that evidence.
* `Choreo.uniformDraw p`: the uniform sampler of `p`.
* `Choreo.UniformChallenges.oracleSampleable`: the `SampleableType` instances of the challenge
  types of `p` that the evidence gives. The instance `Choreo.HasUniformChallenges.sampleableOracle`
  lets instance search find them, so the uniform handler `challengeQueryImpl oracleRoles p` of the
  round-by-round security notions is `⟨uniformDraw p⟩`.

## Main statements

* `Choreo.UniformChallenges.draw_challenge_root`, `Choreo.uniformDraw_challenge_root`: the root
  challenge of `challenge C rest` is drawn by `$ᵗ C`, by definition.
* `Choreo.UniformChallenges.draw_append`, `Choreo.uniformDraw_append`: the uniform sampler of an
  appended protocol is `combineDraw` of the uniform samplers.
* `Choreo.UniformChallenges.draw_repeat`, `Choreo.uniformDraw_repeatProtocolSpec`: the uniform
  sampler of a loop's protocol is `repeatNodes` of the uniform samplers.
* `Choreo.UniformChallenges.draw_repeatDown`, `Choreo.uniformDraw_repeatDownProtocolSpec`: the
  uniform sampler of the protocol of a loop that counts down is `repeatDownNodes` of the uniform
  samplers.
* `Choreo.challengeQueryImpl_eq_uniformDraw`: the uniform handler `challengeQueryImpl oracleRoles p`
  is `⟨uniformDraw p⟩`, by definition.
* `Choreo.uniform_next`, `Choreo.split_uniform`: uniform evidence at a challenge or an oracle
  message is that constructor applied to evidence for the rest, and evidence for an appended
  protocol is `UniformChallenges.append` of evidence for the parts.
* `Choreo.bounded_append_uniform` combines bad-event bounds for two successive protocols
  under any uniform draw.

## Implementation notes

`HasUniformChallenges` has an instance for each constructor of `OracleProtocolSpec`, and one for
`FreeM.append`, `repeatProtocolSpec` and `repeatDownProtocolSpec`, which instance search does not
unfold. A second instance for `repeatProtocolSpec p 0 q` gives a loop of zero rounds the tail's
evidence for every family `p`, and so does one for `repeatDownProtocolSpec p 0 q`. The instance for
an appended protocol builds its evidence with `UniformChallenges.append`. As a result,
`uniformDraw_append` is a statement about `UniformChallenges.draw` and holds by induction on
the evidence.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp

namespace Choreo

/-- **A challenge sampler for the protocol `p`**: a program that draws the challenge at each
challenge node of `p`. A security statement wraps it as a `QueryImpl`, `⟨draw⟩`. -/
abbrev Draw (p : OracleProtocolSpec) : Type :=
  (c : ChallengeNode oracleRoles p) → ProbComp (challengeSpec oracleRoles p c)

/-- **Every challenge of `p` is uniform**: evidence, by the protocol spec `p`, that each challenge
type `C` of `p` has a `SampleableType` instance. The sampler `$ᵗ C` of that instance is uniform on
`C`. `UniformChallenges.draw` draws every challenge with it. -/
inductive UniformChallenges : OracleProtocolSpec → Type 1 where
  /-- The protocol with no moves. -/
  | done : UniformChallenges OracleProtocolSpec.done
  /-- A public message `x : X`, then a protocol whose challenges are uniform after every `x`. -/
  | message (X : Type) {rest : X → OracleProtocolSpec}
    (next : (x : X) → UniformChallenges (rest x)) :
      UniformChallenges (OracleProtocolSpec.message X rest)
  /-- An oracle message, then a protocol whose challenges are uniform. -/
  | oracle (X : Type) (I : OracleInterface X) {rest : OracleProtocolSpec}
      (next : UniformChallenges rest) : UniformChallenges (OracleProtocolSpec.oracle X I rest)
  /-- A challenge of type `C`, drawn by `$ᵗ C`, then a protocol whose challenges are uniform. -/
  | challenge (C : Type) [SampleableType C] {rest : OracleProtocolSpec}
      (next : UniformChallenges rest) : UniformChallenges (OracleProtocolSpec.challenge C rest)

namespace UniformChallenges

/-- **The uniform sampler** of a protocol whose challenges are uniform: the challenge of type `C`
at each challenge node is drawn by `$ᵗ C`. -/
def draw : {p : OracleProtocolSpec} → UniformChallenges p → Draw p
  | _, .done, c => c.val.elim
  | _, .message _ _, ⟨.inl _, h⟩ => nomatch h
  | _, .message _ next, ⟨.inr ⟨x, n⟩, h⟩ => (next x).draw ⟨n, h⟩
  | _, .oracle _ _ _, ⟨.inl _, h⟩ => nomatch h
  | _, .oracle _ _ next, ⟨.inr ⟨⟨⟩, n⟩, h⟩ => next.draw ⟨n, h⟩
  | _, @UniformChallenges.challenge C inst _ _, ⟨.inl _, _⟩ => @uniformSample C inst
  | _, @UniformChallenges.challenge _ _ _ next, ⟨.inr ⟨⟨⟩, n⟩, h⟩ => next.draw ⟨n, h⟩

/-- The root challenge of `challenge C rest` is drawn by `$ᵗ C`. -/
@[simp]
theorem draw_challenge_root (C : Type) [SampleableType C] {rest : OracleProtocolSpec}
    (next : UniformChallenges rest) (h) :
    (UniformChallenges.challenge C next).draw ⟨.inl ⟨⟩, h⟩ = ($ᵗ C) :=
  rfl

/-- **Evidence for an appended protocol**, from evidence for the first protocol and for the
second after each path of the first. -/
def append : {p₁ : OracleProtocolSpec} → UniformChallenges p₁ →
    {p₂ : Path p₁ → OracleProtocolSpec} → ((path : Path p₁) → UniformChallenges (p₂ path)) →
    UniformChallenges (p₁.append p₂)
  | _, .done, _, u₂ => u₂ ⟨⟩
  | _, .message X next, _, u₂ => .message X fun x => (next x).append fun path => u₂ ⟨x, path⟩
  | _, .oracle X I next, _, u₂ => .oracle X I (next.append fun path => u₂ ⟨⟨⟩, path⟩)
  | _, @UniformChallenges.challenge C inst _ next, _, u₂ =>
      @UniformChallenges.challenge C inst _ (next.append fun path => u₂ ⟨⟨⟩, path⟩)

/-- **The uniform sampler of an appended protocol** is `combineDraw` of the uniform samplers of
the parts. -/
theorem draw_append : {p₁ : OracleProtocolSpec} → (u₁ : UniformChallenges p₁) →
    {p₂ : Path p₁ → OracleProtocolSpec} → (u₂ : (path : Path p₁) → UniformChallenges (p₂ path)) →
    (u₁.append u₂).draw = combineDraw oracleRoles p₁ p₂ u₁.draw fun path => (u₂ path).draw
  | _, .done, _, _ => rfl
  | _, .message X next, _, u₂ => by
      funext c
      rcases c with ⟨_ | ⟨x, n⟩, h⟩
      · exact nomatch h
      · exact congrFun (draw_append (next x) fun path => u₂ ⟨x, path⟩) ⟨n, h⟩
  | _, .oracle X I next, _, u₂ => by
      funext c
      rcases c with ⟨_ | ⟨⟨⟩, n⟩, h⟩
      · exact nomatch h
      · exact congrFun (draw_append next fun path => u₂ ⟨⟨⟩, path⟩) ⟨n, h⟩
  | _, @UniformChallenges.challenge C _ _ next, _, u₂ => by
      funext c
      rcases c with ⟨_ | ⟨⟨⟩, n⟩, h⟩
      · rfl
      · exact congrFun (draw_append next fun path => u₂ ⟨⟨⟩, path⟩) ⟨n, h⟩

/-- **Evidence for a loop's protocol** `repeatProtocolSpec p n q`, from evidence for each round and
for the tail. It follows the recursion of `repeatProtocolSpec`. -/
def «repeat» {p : ℕ → OracleProtocolSpec} :
    (n : ℕ) → {q : OracleProtocolSpec} → ((i : Fin n) → UniformChallenges (p i)) →
    UniformChallenges q → UniformChallenges (repeatProtocolSpec p n q)
  | 0, _, _, uq => uq
  | n + 1, _, u, uq => «repeat» n (fun i => u i.castSucc) ((u (Fin.last n)).append fun _ => uq)

/-- **The uniform sampler of a loop's protocol** is `repeatNodes` of the uniform samplers of the
rounds and the tail. -/
theorem draw_repeat {p : ℕ → OracleProtocolSpec} :
    (n : ℕ) → {q : OracleProtocolSpec} → (u : (i : Fin n) → UniformChallenges (p i)) →
    (uq : UniformChallenges q) →
    («repeat» n u uq).draw = repeatNodes n q (fun i => (u i).draw) uq.draw
  | 0, _, _, _ => rfl
  | n + 1, q, u, uq => by
      change («repeat» n (fun i => u i.castSucc) ((u (Fin.last n)).append fun _ => uq)).draw = _
      rw [draw_repeat n (fun i => u i.castSucc), draw_append]
      rfl

/-- **Evidence for the protocol of a loop that counts down**, `repeatDownProtocolSpec p n q`, from
evidence for each round and for the tail. It follows the recursion of `repeatDownProtocolSpec`. -/
def repeatDown {p : ℕ → OracleProtocolSpec} :
    (n : ℕ) → {q : OracleProtocolSpec} → ((k : Fin n) → UniformChallenges (p k)) →
    UniformChallenges q → UniformChallenges (repeatDownProtocolSpec p n q)
  | 0, _, _, uq => uq
  | n + 1, _, u, uq => (u (Fin.last n)).append fun _ => repeatDown n (fun k => u k.castSucc) uq

/-- **The uniform sampler of the protocol of a loop that counts down** is `repeatDownNodes` of the
uniform samplers of the rounds and the tail. -/
theorem draw_repeatDown {p : ℕ → OracleProtocolSpec} :
    (n : ℕ) → {q : OracleProtocolSpec} → (u : (k : Fin n) → UniformChallenges (p k)) →
    (uq : UniformChallenges q) →
    (repeatDown n u uq).draw = repeatDownNodes n q (fun k => (u k).draw) uq.draw
  | 0, _, _, _ => rfl
  | n + 1, q, u, uq => by
      change ((u (Fin.last n)).append fun _ => repeatDown n (fun k => u k.castSucc) uq).draw = _
      rw [draw_append, draw_repeatDown n (fun k => u k.castSucc)]
      rfl

open OracleSpec MeasureTheory in
/-- **The uniform sampler draws uniformly.** At each challenge node `c` of `p`, the draw of
`u.draw` at `c` has the uniform distribution on the challenge type. -/
theorem evalDist_draw {p : OracleProtocolSpec} (u : UniformChallenges p)
    (c : ChallengeNode oracleRoles p)
    [MeasurableSpace (challengeSpec oracleRoles p c)]
    [MeasurableSingletonClass (challengeSpec oracleRoles p c)] :
    𝒟[u.draw c] = ProbabilityTheory.uniformOn Set.univ := by
  induction u with
  | done => exact c.val.elim
  | message X next ih =>
    rcases c with ⟨_ | ⟨x, n⟩, h⟩
    · exact nomatch h
    · exact @ih x ⟨n, h⟩ ‹_› ‹_›
  | oracle X I next ih =>
    rcases c with ⟨_ | ⟨_, n⟩, h⟩
    · exact nomatch h
    · exact @ih ⟨n, h⟩ ‹_› ‹_›
  | challenge C next ih =>
    rcases c with ⟨_ | ⟨_, n⟩, h⟩
    · exact @SampleableType.evalDist_uniformSample C _ ‹_› ‹_›
    · exact @ih ⟨n, h⟩ ‹_› ‹_›

/-- **The `SampleableType` instances of the challenge types of `p`** given by evidence that the
challenges of `p` are uniform. At each challenge node `c`, the sampler is `u.draw c`, which is
`$ᵗ C` with the instance recorded for `c`. -/
@[instance_reducible]
def oracleSampleable {p : OracleProtocolSpec} (u : UniformChallenges p)
    (c : ChallengeNode oracleRoles p) : SampleableType (challengeSpec oracleRoles p c) where
  selectElem := u.draw c
  evalDist_selectElem_eq_uniform := u.evalDist_draw c

end UniformChallenges

/-- Instance search finds `UniformChallenges p` from the protocol spec `p` and the `SampleableType`
instances of its challenge types. It is the evidence that `uniformDraw p` uses. -/
class HasUniformChallenges (p : OracleProtocolSpec) : Type 1 where
  /-- The evidence that every challenge of `p` is uniform. -/
  uniform : UniformChallenges p

/-- The protocol with no moves has no challenges. -/
instance HasUniformChallenges.done : HasUniformChallenges OracleProtocolSpec.done :=
  ⟨.done⟩

/-- A message keeps the challenges of every continuation uniform. -/
instance HasUniformChallenges.message (X : Type) (rest : X → OracleProtocolSpec)
    [h : ∀ x, HasUniformChallenges (rest x)] :
    HasUniformChallenges (OracleProtocolSpec.message X rest) :=
  ⟨.message X fun x => (h x).uniform⟩

/-- An oracle message keeps the challenges of the continuation uniform. -/
instance HasUniformChallenges.oracle (X : Type) (I : OracleInterface X) (rest : OracleProtocolSpec)
    [h : HasUniformChallenges rest] : HasUniformChallenges (OracleProtocolSpec.oracle X I rest) :=
  ⟨.oracle X I h.uniform⟩

/-- A challenge type with a `SampleableType` instance is drawn uniformly. -/
instance HasUniformChallenges.challenge (C : Type) [SampleableType C] (rest : OracleProtocolSpec)
    [h : HasUniformChallenges rest] : HasUniformChallenges (OracleProtocolSpec.challenge C rest) :=
  ⟨.challenge C h.uniform⟩

/-- An appended protocol has uniform challenges if both parts have. -/
instance HasUniformChallenges.append (p₁ : OracleProtocolSpec) (p₂ : Path p₁ → OracleProtocolSpec)
    [h₁ : HasUniformChallenges p₁] [h₂ : ∀ path, HasUniformChallenges (p₂ path)] :
    HasUniformChallenges (p₁.append p₂) :=
  ⟨h₁.uniform.append fun path => (h₂ path).uniform⟩

/-- A loop's protocol has uniform challenges if each of its `n` rounds and the tail have. The
rounds `i ≥ n` of the family `p` do not occur in the loop and need no evidence. -/
instance HasUniformChallenges.repeatProtocolSpec (p : ℕ → OracleProtocolSpec) (n : ℕ)
    (q : OracleProtocolSpec)
    [h : ∀ i : Fin n, HasUniformChallenges (p i)] [hq : HasUniformChallenges q] :
    HasUniformChallenges (repeatProtocolSpec p n q) :=
  ⟨UniformChallenges.repeat n (fun i => (h i).uniform) hq.uniform⟩

/-- A loop of zero rounds is its tail, and it has the tail's uniform challenges, for every family
`p` of rounds. Instance search cannot use `HasUniformChallenges.repeatProtocolSpec` here when `p` is
arbitrary, since it would need evidence for each round `i : Fin 0`. The two instances agree at
`n = 0` by definition, since `UniformChallenges.repeat 0 _ uq` is `uq`. -/
instance HasUniformChallenges.repeatProtocolSpecZero (p : ℕ → OracleProtocolSpec)
    (q : OracleProtocolSpec)
    [hq : HasUniformChallenges q] : HasUniformChallenges (Choreo.repeatProtocolSpec p 0 q) :=
  hq

/-- The protocol of a loop that counts down has uniform challenges if each of its `n` rounds and
the tail have. The rounds `k ≥ n` of the family `p` do not occur in the loop and need no
evidence. -/
instance HasUniformChallenges.repeatDownProtocolSpec (p : ℕ → OracleProtocolSpec) (n : ℕ)
    (q : OracleProtocolSpec) [h : ∀ k : Fin n, HasUniformChallenges (p k)]
    [hq : HasUniformChallenges q] : HasUniformChallenges (repeatDownProtocolSpec p n q) :=
  ⟨UniformChallenges.repeatDown n (fun k => (h k).uniform) hq.uniform⟩

/-- A loop of zero rounds that counts down is its tail, and it has the tail's uniform challenges,
for every family `p` of rounds. It plays the role of `HasUniformChallenges.repeatProtocolSpecZero`.
The two instances for `repeatDownProtocolSpec p 0 q` agree by definition. -/
instance HasUniformChallenges.repeatDownProtocolSpecZero (p : ℕ → OracleProtocolSpec)
    (q : OracleProtocolSpec) [hq : HasUniformChallenges q] :
    HasUniformChallenges (Choreo.repeatDownProtocolSpec p 0 q) :=
  hq

/-- **The uniform sampler of `p`**: every challenge of type `C` is drawn by `$ᵗ C`. -/
abbrev uniformDraw (p : OracleProtocolSpec) [h : HasUniformChallenges p] : Draw p :=
  h.uniform.draw

/-- Instance search finds a `SampleableType` instance for each challenge type of `p` from the
evidence `HasUniformChallenges p`. Its sampler at a challenge node is `uniformDraw p` there, so the
uniform handler `challengeQueryImpl oracleRoles p` is `⟨uniformDraw p⟩` by definition. -/
instance HasUniformChallenges.sampleableOracle (p : OracleProtocolSpec)
    [h : HasUniformChallenges p] (c : ChallengeNode oracleRoles p) :
    SampleableType (challengeSpec oracleRoles p c) :=
  h.uniform.oracleSampleable c

/-- The uniform handler `challengeQueryImpl oracleRoles p` is the uniform sampler of `p`. -/
theorem challengeQueryImpl_eq_uniformDraw (p : OracleProtocolSpec) [HasUniformChallenges p] :
    challengeQueryImpl oracleRoles p = ⟨uniformDraw p⟩ :=
  rfl

/-- The uniform sampler draws the root challenge of `challenge C rest` by `$ᵗ C`. -/
@[simp]
theorem uniformDraw_challenge_root (C : Type) [SampleableType C] (rest : OracleProtocolSpec)
    [HasUniformChallenges rest] (h) :
    uniformDraw (OracleProtocolSpec.challenge C rest) ⟨.inl ⟨⟩, h⟩ = ($ᵗ C) :=
  rfl

/-- **The uniform sampler of an appended protocol** is `combineDraw` of the uniform samplers of
the parts. -/
theorem uniformDraw_append (p₁ : OracleProtocolSpec) (p₂ : Path p₁ → OracleProtocolSpec)
    [HasUniformChallenges p₁] [∀ path, HasUniformChallenges (p₂ path)] :
    uniformDraw (p₁.append p₂) =
      combineDraw oracleRoles p₁ p₂ (uniformDraw p₁) fun path => uniformDraw (p₂ path) :=
  UniformChallenges.draw_append _ _

/-- **The uniform sampler of a loop's protocol** is `repeatNodes` of the uniform samplers of the
rounds and the tail. It needs evidence for the rounds `i < n` only. -/
theorem uniformDraw_repeatProtocolSpec (p : ℕ → OracleProtocolSpec) (n : ℕ) (q : OracleProtocolSpec)
    [∀ i : Fin n, HasUniformChallenges (p i)] [HasUniformChallenges q] :
    uniformDraw (repeatProtocolSpec p n q) =
      repeatNodes n q (fun i => uniformDraw (p i)) (uniformDraw q) :=
  UniformChallenges.draw_repeat _ _ _

/-- **The uniform sampler of the protocol of a loop that counts down** is `repeatDownNodes` of the
uniform samplers of the rounds and the tail. It needs evidence for the rounds `k < n` only. -/
theorem uniformDraw_repeatDownProtocolSpec (p : ℕ → OracleProtocolSpec) (n : ℕ)
    (q : OracleProtocolSpec)
    [∀ k : Fin n, HasUniformChallenges (p k)] [HasUniformChallenges q] :
    uniformDraw (repeatDownProtocolSpec p n q) =
      repeatDownNodes n q (fun k => uniformDraw (p k)) (uniformDraw q) :=
  UniformChallenges.draw_repeatDown _ _ _

/-- **Uniform evidence at a challenge or an oracle message** is the constructor of that move
applied to evidence for the continuation. At a challenge it also records the `SampleableType`
instance of the challenge type. -/
theorem uniform_next : ∀ {p : OracleProtocolSpec} (u : UniformChallenges p),
    match p, u with
    | .liftBind (.challenge C) next, h =>
      ∃ (inst : SampleableType C) (k : UniformChallenges (next ⟨⟩)),
        h = @UniformChallenges.challenge C inst _ k
    | .liftBind (.oracle X I) next, h =>
      ∃ k : UniformChallenges (next ⟨⟩), h = .oracle X I k
    | _, _ => True := by
  intro p u
  cases u with
  | challenge C k => exact ⟨_, k, rfl⟩
  | oracle X I k => exact ⟨k, rfl⟩
  | _ => trivial

/-- **Uniform evidence for an appended protocol splits** into evidence for the first protocol and
evidence for the second after each path of the first (`UniformChallenges.append`). -/
theorem split_uniform (p q : OracleProtocolSpec)
    (u : UniformChallenges (p.append fun _ => q)) :
    ∃ (v : UniformChallenges p) (w : FreeM.Path p → UniformChallenges q),
      u = v.append (p₂ := fun _ => q) w := by
  induction p with
  | pure x => exact ⟨.done, fun _ => u, rfl⟩
  | liftBind a next ih =>
    cases a with
    | message X =>
      cases u with
      | message _ k =>
        choose v w hw using fun x => ih x (k x)
        exact ⟨.message _ v, fun y => w y.1 y.2, congrArg (UniformChallenges.message X)
          (funext hw)⟩
    | oracle X I =>
      obtain ⟨k, rfl⟩ := uniform_next u
      obtain ⟨v, w, rfl⟩ := ih ⟨⟩ k
      exact ⟨.oracle _ _ v, fun y => w y.2, rfl⟩
    | challenge C =>
      obtain ⟨inst, k, rfl⟩ := uniform_next u
      obtain ⟨v, w, rfl⟩ := ih ⟨⟩ k
      exact ⟨@UniformChallenges.challenge C inst _ v, fun y => w y.2, rfl⟩

open scoped ENNReal in
/-- Bounds for any uniform draws compose, even when the suffix draw depends on the path. -/
theorem bounded_append_uniform {p q : OracleProtocolSpec}
    {b : BadEventTree oracleRoles p} {c : OracleTranscript p → BadEventTree oracleRoles q}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} {f : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hb : ∀ u : UniformChallenges p, b.Bounded ⟨u.draw⟩ e)
    (hc : ∀ tr (u : UniformChallenges q), (c tr).Bounded ⟨u.draw⟩ f)
    (u : UniformChallenges (p.append fun _ => q)) :
    (b.append (p₂ := fun _ => q) c).Bounded ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) := by
  obtain ⟨v, w, rfl⟩ := split_uniform p q u
  rw [UniformChallenges.draw_append]
  exact BadEventTree.bounded_append b c ⟨v.draw⟩ (fun t => ⟨(w t).draw⟩) e (fun _ => f)
    (hb v) fun t _ => hc t _

end Choreo

end Interactive
