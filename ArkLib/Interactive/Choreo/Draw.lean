/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Repeat

/-!
# Challenge samplers of scripts (`Choreo.uniformDraw`)

A round-by-round soundness statement about a script names a challenge sampler: a program that
draws the challenge at each challenge node of the script's protocol. The sampler is a parameter of
the security statement and never of the script. This module defines the uniform sampler, which
draws every challenge of type `C` by `$ᵗ C`, and shows that it composes. The uniform sampler of
`p₁.append p₂` is `combineDraw` of the uniform samplers of the parts. The uniform sampler of a
loop's protocol `repeatProtocol p n q` is `repeatNodes` of those of the rounds and the tail, and
that of `repeatDownProtocol p n q` is `repeatDownNodes` of them. These are the samplers that
`Choreo.rbrSoundness_bindPath`, `Choreo.rbrSoundness_repeatUp` and `Choreo.rbrSoundness_repeatDown`
produce from the samplers of the parts.

## Main definitions

* `Choreo.Draw p`: a challenge sampler for the protocol `p`.
* `Choreo.UniformChallenges p`: evidence, by the shape of `p`, that every challenge type of `p`
  has a `SampleableType` instance. `UniformChallenges.draw` draws every challenge with it.
* `Choreo.HasUniformChallenges p`: the class that instance search fills with that evidence.
* `Choreo.uniformDraw p`: the uniform sampler of `p`.

## Main statements

* `Choreo.UniformChallenges.draw_challenge_root`, `Choreo.uniformDraw_challenge_root`: the root
  challenge of `challenge C rest` is drawn by `$ᵗ C`, by definition.
* `Choreo.UniformChallenges.draw_append`, `Choreo.uniformDraw_append`: the uniform sampler of an
  appended protocol is `combineDraw` of the uniform samplers.
* `Choreo.UniformChallenges.draw_repeat`, `Choreo.uniformDraw_repeatProtocol`: the uniform sampler
  of a loop's protocol is `repeatNodes` of the uniform samplers.
* `Choreo.UniformChallenges.draw_repeatDown`, `Choreo.uniformDraw_repeatDownProtocol`: the uniform
  sampler of the protocol of a loop that counts down is `repeatDownNodes` of the uniform samplers.

## Implementation notes

`HasUniformChallenges` has an instance for each constructor of `OracleProtocol`, and one for
`FreeM.append`, `repeatProtocol` and `repeatDownProtocol`, which instance search does not unfold.
A second instance for `repeatProtocol p 0 q` gives a loop of zero rounds the tail's evidence for
every family `p`, and so does one for `repeatDownProtocol p 0 q`. The
instance for an appended protocol builds its evidence with `UniformChallenges.append`. As a
result, `uniformDraw_append` is a statement about `UniformChallenges.draw` and holds by induction
on the evidence.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp

namespace Choreo

/-- **A challenge sampler for the protocol `p`**: a program that draws the challenge at each
challenge node of `p`. A security statement wraps it as a `QueryImpl`, `⟨draw⟩`. -/
abbrev Draw (p : OracleProtocol) : Type :=
  (c : ChallengeNode oracleRoles p) → ProbComp (challengeSpec oracleRoles p c)

/-- **Every challenge of `p` is uniform**: evidence, by the shape of `p`, that each challenge type
`C` of `p` has a `SampleableType` instance. The sampler `$ᵗ C` of that instance is uniform on
`C`.
`UniformChallenges.draw` draws every challenge with it. -/
inductive UniformChallenges : OracleProtocol → Type 1 where
  /-- The protocol with no moves. -/
  | done : UniformChallenges OracleProtocol.done
  /-- A public message `x : X`, then a protocol whose challenges are uniform after every `x`. -/
  | message (X : Type) {rest : X → OracleProtocol} (next : (x : X) → UniformChallenges (rest x)) :
      UniformChallenges (OracleProtocol.message X rest)
  /-- An oracle message, then a protocol whose challenges are uniform. -/
  | oracle (X : Type) (I : OracleInterface X) {rest : OracleProtocol}
      (next : UniformChallenges rest) : UniformChallenges (OracleProtocol.oracle X I rest)
  /-- A challenge of type `C`, drawn by `$ᵗ C`, then a protocol whose challenges are uniform. -/
  | challenge (C : Type) [SampleableType C] {rest : OracleProtocol}
      (next : UniformChallenges rest) : UniformChallenges (OracleProtocol.challenge C rest)

namespace UniformChallenges

/-- **The uniform sampler** of a protocol whose challenges are uniform: the challenge of type `C`
at each challenge node is drawn by `$ᵗ C`. -/
def draw : {p : OracleProtocol} → UniformChallenges p → Draw p
  | _, .done, c => c.val.elim
  | _, .message _ _, ⟨.inl _, h⟩ => nomatch h
  | _, .message _ next, ⟨.inr ⟨x, n⟩, h⟩ => (next x).draw ⟨n, h⟩
  | _, .oracle _ _ _, ⟨.inl _, h⟩ => nomatch h
  | _, .oracle _ _ next, ⟨.inr ⟨⟨⟩, n⟩, h⟩ => next.draw ⟨n, h⟩
  | _, @UniformChallenges.challenge C inst _ _, ⟨.inl _, _⟩ => @uniformSample C inst
  | _, @UniformChallenges.challenge _ _ _ next, ⟨.inr ⟨⟨⟩, n⟩, h⟩ => next.draw ⟨n, h⟩

/-- The root challenge of `challenge C rest` is drawn by `$ᵗ C`. -/
@[simp]
theorem draw_challenge_root (C : Type) [SampleableType C] {rest : OracleProtocol}
    (next : UniformChallenges rest) (h) :
    (UniformChallenges.challenge C next).draw ⟨.inl ⟨⟩, h⟩ = ($ᵗ C) :=
  rfl

/-- **Evidence for an appended protocol**, from evidence for the first protocol and for the
second after each path of the first. -/
def append : {p₁ : OracleProtocol} → UniformChallenges p₁ → {p₂ : Path p₁ → OracleProtocol} →
    ((path : Path p₁) → UniformChallenges (p₂ path)) → UniformChallenges (p₁.append p₂)
  | _, .done, _, u₂ => u₂ ⟨⟩
  | _, .message X next, _, u₂ => .message X fun x => (next x).append fun path => u₂ ⟨x, path⟩
  | _, .oracle X I next, _, u₂ => .oracle X I (next.append fun path => u₂ ⟨⟨⟩, path⟩)
  | _, @UniformChallenges.challenge C inst _ next, _, u₂ =>
      @UniformChallenges.challenge C inst _ (next.append fun path => u₂ ⟨⟨⟩, path⟩)

/-- **The uniform sampler of an appended protocol** is `combineDraw` of the uniform samplers of
the parts. -/
theorem draw_append : {p₁ : OracleProtocol} → (u₁ : UniformChallenges p₁) →
    {p₂ : Path p₁ → OracleProtocol} → (u₂ : (path : Path p₁) → UniformChallenges (p₂ path)) →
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

/-- **Evidence for a loop's protocol** `repeatProtocol p n q`, from evidence for each round and
for the tail. It follows the recursion of `repeatProtocol`. -/
def «repeat» {p : ℕ → OracleProtocol} :
    (n : ℕ) → {q : OracleProtocol} → ((i : Fin n) → UniformChallenges (p i)) →
    UniformChallenges q → UniformChallenges (repeatProtocol p n q)
  | 0, _, _, uq => uq
  | n + 1, _, u, uq => «repeat» n (fun i => u i.castSucc) ((u (Fin.last n)).append fun _ => uq)

/-- **The uniform sampler of a loop's protocol** is `repeatNodes` of the uniform samplers of the
rounds and the tail. -/
theorem draw_repeat {p : ℕ → OracleProtocol} :
    (n : ℕ) → {q : OracleProtocol} → (u : (i : Fin n) → UniformChallenges (p i)) →
    (uq : UniformChallenges q) →
    («repeat» n u uq).draw = repeatNodes n q (fun i => (u i).draw) uq.draw
  | 0, _, _, _ => rfl
  | n + 1, q, u, uq => by
      change («repeat» n (fun i => u i.castSucc) ((u (Fin.last n)).append fun _ => uq)).draw = _
      rw [draw_repeat n (fun i => u i.castSucc), draw_append]
      rfl

/-- **Evidence for the protocol of a loop that counts down**, `repeatDownProtocol p n q`, from
evidence for each round and for the tail. It follows the recursion of `repeatDownProtocol`. -/
def repeatDown {p : ℕ → OracleProtocol} :
    (n : ℕ) → {q : OracleProtocol} → ((k : Fin n) → UniformChallenges (p k)) →
    UniformChallenges q → UniformChallenges (repeatDownProtocol p n q)
  | 0, _, _, uq => uq
  | n + 1, _, u, uq => (u (Fin.last n)).append fun _ => repeatDown n (fun k => u k.castSucc) uq

/-- **The uniform sampler of the protocol of a loop that counts down** is `repeatDownNodes` of the
uniform samplers of the rounds and the tail. -/
theorem draw_repeatDown {p : ℕ → OracleProtocol} :
    (n : ℕ) → {q : OracleProtocol} → (u : (k : Fin n) → UniformChallenges (p k)) →
    (uq : UniformChallenges q) →
    (repeatDown n u uq).draw = repeatDownNodes n q (fun k => (u k).draw) uq.draw
  | 0, _, _, _ => rfl
  | n + 1, q, u, uq => by
      change ((u (Fin.last n)).append fun _ => repeatDown n (fun k => u k.castSucc) uq).draw = _
      rw [draw_append, draw_repeatDown n (fun k => u k.castSucc)]
      rfl

end UniformChallenges

/-- Instance search finds `UniformChallenges p` from the shape of `p` and the `SampleableType`
instances of its challenge types. It is the evidence that `uniformDraw p` uses. -/
class HasUniformChallenges (p : OracleProtocol) : Type 1 where
  /-- The evidence that every challenge of `p` is uniform. -/
  uniform : UniformChallenges p

/-- The protocol with no moves has no challenges. -/
instance HasUniformChallenges.done : HasUniformChallenges OracleProtocol.done :=
  ⟨.done⟩

/-- A message keeps the challenges of every continuation uniform. -/
instance HasUniformChallenges.message (X : Type) (rest : X → OracleProtocol)
    [h : ∀ x, HasUniformChallenges (rest x)] :
    HasUniformChallenges (OracleProtocol.message X rest) :=
  ⟨.message X fun x => (h x).uniform⟩

/-- An oracle message keeps the challenges of the continuation uniform. -/
instance HasUniformChallenges.oracle (X : Type) (I : OracleInterface X) (rest : OracleProtocol)
    [h : HasUniformChallenges rest] : HasUniformChallenges (OracleProtocol.oracle X I rest) :=
  ⟨.oracle X I h.uniform⟩

/-- A challenge type with a `SampleableType` instance is drawn uniformly. -/
instance HasUniformChallenges.challenge (C : Type) [SampleableType C] (rest : OracleProtocol)
    [h : HasUniformChallenges rest] : HasUniformChallenges (OracleProtocol.challenge C rest) :=
  ⟨.challenge C h.uniform⟩

/-- An appended protocol has uniform challenges if both parts have. -/
instance HasUniformChallenges.append (p₁ : OracleProtocol) (p₂ : Path p₁ → OracleProtocol)
    [h₁ : HasUniformChallenges p₁] [h₂ : ∀ path, HasUniformChallenges (p₂ path)] :
    HasUniformChallenges (p₁.append p₂) :=
  ⟨h₁.uniform.append fun path => (h₂ path).uniform⟩

/-- A loop's protocol has uniform challenges if each of its `n` rounds and the tail have. The
rounds `i ≥ n` of the family `p` do not occur in the loop and need no evidence. -/
instance HasUniformChallenges.repeatProtocol (p : ℕ → OracleProtocol) (n : ℕ) (q : OracleProtocol)
    [h : ∀ i : Fin n, HasUniformChallenges (p i)] [hq : HasUniformChallenges q] :
    HasUniformChallenges (repeatProtocol p n q) :=
  ⟨UniformChallenges.repeat n (fun i => (h i).uniform) hq.uniform⟩

/-- A loop of zero rounds is its tail, and it has the tail's uniform challenges, for every family
`p` of rounds. Instance search cannot use `HasUniformChallenges.repeatProtocol` here when `p` is
arbitrary, since it would need evidence for each round `i : Fin 0`. The two instances agree at
`n = 0` by definition, since `UniformChallenges.repeat 0 _ uq` is `uq`. -/
instance HasUniformChallenges.repeatProtocolZero (p : ℕ → OracleProtocol) (q : OracleProtocol)
    [hq : HasUniformChallenges q] : HasUniformChallenges (Choreo.repeatProtocol p 0 q) :=
  hq

/-- The protocol of a loop that counts down has uniform challenges if each of its `n` rounds and
the tail have. The rounds `k ≥ n` of the family `p` do not occur in the loop and need no
evidence. -/
instance HasUniformChallenges.repeatDownProtocol (p : ℕ → OracleProtocol) (n : ℕ)
    (q : OracleProtocol) [h : ∀ k : Fin n, HasUniformChallenges (p k)]
    [hq : HasUniformChallenges q] : HasUniformChallenges (repeatDownProtocol p n q) :=
  ⟨UniformChallenges.repeatDown n (fun k => (h k).uniform) hq.uniform⟩

/-- A loop of zero rounds that counts down is its tail, and it has the tail's uniform challenges,
for every family `p` of rounds. It plays the role of `HasUniformChallenges.repeatProtocolZero`.
The two instances for `repeatDownProtocol p 0 q` agree by definition. -/
instance HasUniformChallenges.repeatDownProtocolZero (p : ℕ → OracleProtocol)
    (q : OracleProtocol) [hq : HasUniformChallenges q] :
    HasUniformChallenges (Choreo.repeatDownProtocol p 0 q) :=
  hq

/-- **The uniform sampler of `p`**: every challenge of type `C` is drawn by `$ᵗ C`. -/
abbrev uniformDraw (p : OracleProtocol) [h : HasUniformChallenges p] : Draw p :=
  h.uniform.draw

/-- The uniform sampler draws the root challenge of `challenge C rest` by `$ᵗ C`. -/
@[simp]
theorem uniformDraw_challenge_root (C : Type) [SampleableType C] (rest : OracleProtocol)
    [HasUniformChallenges rest] (h) :
    uniformDraw (OracleProtocol.challenge C rest) ⟨.inl ⟨⟩, h⟩ = ($ᵗ C) :=
  rfl

/-- **The uniform sampler of an appended protocol** is `combineDraw` of the uniform samplers of
the parts. -/
theorem uniformDraw_append (p₁ : OracleProtocol) (p₂ : Path p₁ → OracleProtocol)
    [HasUniformChallenges p₁] [∀ path, HasUniformChallenges (p₂ path)] :
    uniformDraw (p₁.append p₂) =
      combineDraw oracleRoles p₁ p₂ (uniformDraw p₁) fun path => uniformDraw (p₂ path) :=
  UniformChallenges.draw_append _ _

/-- **The uniform sampler of a loop's protocol** is `repeatNodes` of the uniform samplers of the
rounds and the tail. It needs evidence for the rounds `i < n` only. -/
theorem uniformDraw_repeatProtocol (p : ℕ → OracleProtocol) (n : ℕ) (q : OracleProtocol)
    [∀ i : Fin n, HasUniformChallenges (p i)] [HasUniformChallenges q] :
    uniformDraw (repeatProtocol p n q) =
      repeatNodes n q (fun i => uniformDraw (p i)) (uniformDraw q) :=
  UniformChallenges.draw_repeat _ _ _

/-- **The uniform sampler of the protocol of a loop that counts down** is `repeatDownNodes` of the
uniform samplers of the rounds and the tail. It needs evidence for the rounds `k < n` only. -/
theorem uniformDraw_repeatDownProtocol (p : ℕ → OracleProtocol) (n : ℕ) (q : OracleProtocol)
    [∀ k : Fin n, HasUniformChallenges (p k)] [HasUniformChallenges q] :
    uniformDraw (repeatDownProtocol p n q) =
      repeatDownNodes n q (fun k => uniformDraw (p k)) (uniformDraw q) :=
  UniformChallenges.draw_repeatDown _ _ _

end Choreo

end Interactive
