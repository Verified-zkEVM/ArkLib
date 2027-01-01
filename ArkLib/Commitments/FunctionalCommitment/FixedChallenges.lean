/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Security
public import ArkLib.Interactive.Choreo.Repeat

/-!
# Fixed challenges of plain protocols

An executable run of an opening protocol needs a value for every challenge. A perfectly complete
opening accepts at every challenge, so a fixed choice suffices for a correctness check that runs
without sampling verifier challenges. This file fixes one value per challenge node of a plain
protocol spec and packages the choice as a challenge sampler of a functional commitment.

## Main definitions

* `FunctionalCommitment.HasFixedChallenges p`: one chosen value for every challenge node of the
  plain protocol spec `p`, as an `Id`-valued function on the challenge nodes.
* Instances build `HasFixedChallenges p` by the structure of `p`, from an `Inhabited` instance of
  each challenge type, and for appended protocols and loops.
* `FunctionalCommitment.fixedChallengeImpl`: the chosen challenges as a query implementation.
* `FunctionalCommitment.fixedChallengeSampler`: the challenge sampler of a functional commitment
  that answers every challenge with its chosen value.

## Implementation notes

The chosen values are those of the `Inhabited` instances in scope when instance search builds
`HasFixedChallenges p`, so a caller can choose another value by providing a local `Inhabited`
instance of a challenge type. The appended and loop instances reuse the draw combinators of the
interaction layer at the monad `Id`: `Interactive.combineDraw` for `FreeM.append` and
`Interactive.Choreo.repeatNodes` for `Choreo.repeatProtocolSpec`. Only the base cases, the empty
protocol, a message and a challenge, are defined here. `Choreo.UniformChallenges`
(`ArkLib/Interactive/Choreo/Draw.lean`) plays the same role for uniform sampling, but it covers
oracle protocol specs only.

## References

* [Kate, A., Zaverucha, G. M., and Goldberg, I.,
  *Constant-Size Commitments to Polynomials and Their Applications*][KZG10]
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction PFunctor FreeM

namespace FunctionalCommitment

/-- **Fixed challenges of the plain protocol spec `p`**: a chosen value at every challenge node of
`p`. A message may decide the rest of the protocol, so the nodes after a message, and hence the
choices there, depend on the message. -/
class HasFixedChallenges (p : ProtocolSpec) : Type 1 where
  /-- The chosen challenge at each challenge node of `p`. -/
  pick : (c : ChallengeNode plainRoles p) → challengeSpec plainRoles p c

/-- The protocol with no moves has no challenges. -/
instance HasFixedChallenges.done : HasFixedChallenges ProtocolSpec.done :=
  ⟨fun c => c.val.elim⟩

/-- A message keeps the fixed challenges of every continuation. -/
instance HasFixedChallenges.message (X : Type) (rest : X → ProtocolSpec)
    [h : ∀ x, HasFixedChallenges (rest x)] : HasFixedChallenges (ProtocolSpec.message X rest) :=
  ⟨fun
    | ⟨.inl _, hc⟩ => nomatch hc
    | ⟨.inr ⟨x, n⟩, hc⟩ => (h x).pick ⟨n, hc⟩⟩

/-- A challenge of an inhabited type is fixed to `default`, the value of the `Inhabited` instance
in scope. -/
instance HasFixedChallenges.challenge (C : Type) [Inhabited C] (rest : ProtocolSpec)
    [h : HasFixedChallenges rest] : HasFixedChallenges (ProtocolSpec.challenge C rest) :=
  ⟨fun
    | ⟨.inl _, _⟩ => (default : C)
    | ⟨.inr ⟨⟨⟩, n⟩, hc⟩ => h.pick ⟨n, hc⟩⟩

/-- An appended protocol has fixed challenges if both parts have. The choice is
`Interactive.combineDraw` at the monad `Id`. -/
instance HasFixedChallenges.append (p₁ : ProtocolSpec) (p₂ : Path p₁ → ProtocolSpec)
    [h₁ : HasFixedChallenges p₁] [h₂ : ∀ path, HasFixedChallenges (p₂ path)] :
    HasFixedChallenges (p₁.append p₂) :=
  ⟨combineDraw (m := Id) plainRoles p₁ p₂ h₁.pick fun path => (h₂ path).pick⟩

/-- A loop's protocol has fixed challenges if each of its `n` rounds and the tail have. The choice
is `Interactive.Choreo.repeatNodes` at the monad `Id`. -/
instance HasFixedChallenges.repeatProtocolSpec (p : ℕ → ProtocolSpec) (n : ℕ) (q : ProtocolSpec)
    [h : ∀ i : Fin n, HasFixedChallenges (p i)] [hq : HasFixedChallenges q] :
    HasFixedChallenges (Choreo.repeatProtocolSpec p n q) :=
  ⟨Choreo.repeatNodes (M := Id) (p := p) n q (fun i => (h i).pick) hq.pick⟩

/-- **The fixed challenges of `p` as an `Id`-valued handler** of the challenge oracle of `p`. -/
def fixedChallengeImpl (p : ProtocolSpec) [h : HasFixedChallenges p] :
    QueryImpl (challengeSpec plainRoles p) Id where
  toFun c := h.pick c

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} {I : OracleInterface Data}

/-- **The fixed challenge sampler** of a functional commitment: every challenge of every opening
protocol takes its value from `HasFixedChallenges`, which instance search builds from the
`Inhabited` instances in scope. Correctness theorems hold for every challenge sampler, so a run
against this sampler checks an honest opening without sampling verifier challenges. -/
def fixedChallengeSampler (FC : FunctionalCommitment ambient Data I)
    [h : ∀ q, HasFixedChallenges (FC.openProtocolSpec q)] : FC.ChallengeSampler :=
  fun q => ⟨fun c => pure ((h q).pick c)⟩

end FunctionalCommitment
