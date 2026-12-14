/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness

/-!
# Round-by-round soundness of composed scripts

This module proves that `Choreo.bindPath`, `Choreo.bind`, `Choreo.repeatUp` and
`Choreo.repeatDown` preserve round-by-round soundness of the oracle verifier, and derives
soundness with the errors of the parts summed.

The verifier of `fun stmt => (s₁ stmt).bindPath s₂` agrees with `OracleVerifier.append` of the
verifiers of the parts (`Choreo.bindPath_oracleVerifier_agrees_append`), for the compatibility
built from the acceptance certificate `Choreo.oracleAccepts s₁`. The theorem
`OracleVerifier.rbrSoundnessUsing_append` composes round-by-round soundness along the append, and
the agreement transfers it to the composed script. The theorem for a loop is an induction on the
number of rounds, from the back, as `Choreo.repeatUp` is defined. The theorem for a loop that
counts down is an induction from the front, as `Choreo.repeatDown` is defined.

At each challenge node, the sampler and the error are those of the part that contains the
node. A composition combines the samplers and the errors of its parts with `combineDraw`, and a
loop combines them with `Choreo.repeatNodes` (`Choreo.repeatDownNodes` if it counts down). For
uniform samplers the combination is again the uniform sampler (`Choreo.uniformDraw_append`,
`Choreo.uniformDraw_repeatProtocolSpec`, `Choreo.uniformDraw_repeatDownProtocolSpec`).

## Main statements

* `Choreo.rbrSoundnessUsing_bindPath`, `Choreo.rbrSoundnessUsing_bind`: round-by-round soundness of
  a composition from that of its parts, which meet at an intermediate language.
* `Choreo.rbrSoundnessUsing_repeatUp`: round-by-round soundness of a loop from that of each round,
  with a language `lang i` at each boundary.
* `Choreo.rbrSoundness_repeatUp`: the same with uniform samplers, with the uniform sampler
  of the loop's protocol.
* `Choreo.sum_challengeNodesOn_repeatNodes_le`,
  `Choreo.card_challengeNodesOn_repeatProtocolSpec_le`: the error along a path of a loop is at most
  the sum of the round bounds. The number of challenges along a path is at most the sum of the round
  counts.
* `Choreo.nonAdaptiveSoundness_repeatUp`: soundness of a loop with the summed error bound.
* `Choreo.rbrSoundnessUsing_repeatDown`, `Choreo.rbrSoundness_repeatDown`,
  `Choreo.sum_challengeNodesOn_repeatDownNodes_le`,
  `Choreo.card_challengeNodesOn_repeatDownProtocolSpec_le`,
  `Choreo.nonAdaptiveSoundness_repeatDown`: the same for a loop that counts down, with a language
  `lang k` at each boundary and `lang n` at the start.
* `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le`: soundness from round-by-round soundness and
  a bound on the error along each path.

## Implementation notes

The statements use only the acceptance certificate `Choreo.oracleAccepts s₁` of the first script,
which `Choreo.oracleVerifier` provides for every script. If the last line of a script is a `run`
line of the `protocol` notation, the script ends with the script that the line runs, not with a
composition. Its verifier therefore answers a query to its output oracles as that script does.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

namespace Choreo

/-! ### Uniform samplers -/

section uniform

variable {StmtIn StmtOut : Type} {p : OracleProtocolSpec} {In Out : OracleBundle}

/-- Round-by-round soundness of an oracle verifier whose protocol has uniform challenges is
`OracleVerifier.rbrSoundnessUsing` with the uniform sampler `⟨uniformDraw p⟩`. -/
theorem rbrSoundness_iff_uniformDraw [HasUniformChallenges p]
    (V : OracleVerifier p StmtIn StmtOut In Out) (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞) :
    V.rbrSoundness inputLanguage outputLanguage ε ↔
      V.rbrSoundnessUsing inputLanguage outputLanguage ⟨uniformDraw p⟩ ε :=
  Iff.rfl

end uniform

/-! ### Composition -/

section bind

variable {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}

/-- **Round-by-round soundness of `bindPath`.** The verifier of the composition is round-by-round
sound from `inputLanguage` to `outputLanguage` if the verifiers of the parts are. The verifier of
`s₁` must be round-by-round sound from `inputLanguage` to `midLanguage`. For every path of `s₁`'s
protocol, the verifier of `s₂ path` must be round-by-round sound from `midLanguage` to
`outputLanguage`. At each challenge node, the sampler and the error of the composition are those
of the part that contains the node. -/
theorem rbrSoundnessUsing_bindPath {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {inputLanguage : Set (StmtIn × In.Data)}
    {midLanguage : Set (OracleVerifier.Output StmtMid Mid)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : (path : Path p₁) → QueryImpl (challengeSpec oracleRoles (p₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    {ε₂ : (path : Path p₁) → ChallengeNode oracleRoles (p₂ path) → ℝ≥0∞}
    (h₁ : (oracleVerifier s₁).rbrSoundnessUsing inputLanguage midLanguage draw₁ ε₁)
    (h₂ : ∀ path, (oracleVerifier (s₂ path)).rbrSoundnessUsing midLanguage outputLanguage
      (draw₂ path) (ε₂ path)) :
    (oracleVerifier fun stmt => (s₁ stmt).bindPath s₂).rbrSoundnessUsing inputLanguage
      outputLanguage
      ⟨combineDraw oracleRoles p₁ p₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂) :=
  let compat := OracleVerifier.OutputCompatibility.ofAccepts (oracleVerifier s₁)
    (fun path => oracleVerifier (s₂ path)) (oracleAccepts s₁)
  ((bindPath_oracleVerifier_agrees_append s₁ s₂ compat).rbrSoundnessUsing_iff _ _ _ _).mpr
    (OracleVerifier.rbrSoundnessUsing_append _ _ compat (oracleAccepts s₁) h₁ h₂)

/-- **Round-by-round soundness of `bind`.** The verifier of `s₁` followed by `s₂` is
round-by-round sound from `inputLanguage` to `outputLanguage` if the verifiers of the parts are.
The verifier of `s₁` must be round-by-round sound from `inputLanguage` to `midLanguage`, and that
of `s₂` from `midLanguage` to `outputLanguage`. `combineDraw` combines the samplers and the
errors. -/
theorem rbrSoundnessUsing_bind {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {inputLanguage : Set (StmtIn × In.Data)}
    {midLanguage : Set (OracleVerifier.Output StmtMid Mid)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : QueryImpl (challengeSpec oracleRoles p₂) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (h₁ : (oracleVerifier s₁).rbrSoundnessUsing inputLanguage midLanguage draw₁ ε₁)
    (h₂ : (oracleVerifier s₂).rbrSoundnessUsing midLanguage outputLanguage draw₂ ε₂) :
    (oracleVerifier fun stmt => (s₁ stmt).bind s₂).rbrSoundnessUsing inputLanguage outputLanguage
      ⟨combineDraw oracleRoles p₁ (fun _ => p₂) draw₁ fun _ => draw₂⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ fun _ => ε₂) :=
  rbrSoundnessUsing_bindPath (p₂ := fun _ => p₂) s₁ (fun _ => s₂) h₁ fun _ => h₂

end bind

/-! ### Loops -/

section repeatUp

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type}

/-- **Round-by-round soundness of a loop.** For every `i < n`, let the verifier of round `i` be
round-by-round sound from the language `lang i` to `lang (i + 1)`, with the sampler `draw i` and
the errors `ε i`. Let the verifier of the tail be round-by-round sound from `lang n` to
`outputLanguage`. Then the verifier of the loop is round-by-round sound from `lang 0` to
`outputLanguage`. At each challenge node, its sampler and its error are those of the round or the
tail that contains the node (`Choreo.repeatNodes`). -/
theorem rbrSoundnessUsing_repeatUp (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (lang : (i : ℕ) → Set (T i × (B i).Data))
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    (draw : (i : Fin n) → QueryImpl (challengeSpec oracleRoles (p i)) ProbComp)
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ i : Fin n,
      (oracleVerifier (body i)).rbrSoundnessUsing (lang i) (lang (i + 1)) (draw i) (ε i))
    (htail : (oracleVerifier tail).rbrSoundnessUsing (lang n) outputLanguage drawTail εTail) :
    (oracleVerifier (repeatUp n body tail)).rbrSoundnessUsing (lang 0) outputLanguage
      ⟨repeatNodes n q (fun i => draw i) drawTail⟩
      (repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  induction n generalizing q with
  | zero => exact htail
  | succ n ih =>
    exact ih (fun i => body i.castSucc) _ (fun i => draw i.castSucc) (fun i => ε i.castSucc)
      (fun i => hbody i.castSucc) (rbrSoundnessUsing_bind _ _ (hbody (Fin.last n)) htail)

/-- **Round-by-round soundness of a loop with uniform samplers.** If each of the `n` rounds and
the tail are round-by-round sound with their uniform samplers, the loop is round-by-round sound
with the uniform sampler of its protocol. The theorem asks for uniform challenges in the rounds
`i < n` and the tail only, not in the rounds `i ≥ n` of the family `p`. -/
theorem rbrSoundness_repeatUp (n : ℕ) {q : OracleProtocolSpec}
    [∀ i : Fin n, HasUniformChallenges (p i)] [HasUniformChallenges q]
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (lang : (i : ℕ) → Set (T i × (B i).Data))
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ i : Fin n,
      (oracleVerifier (body i)).rbrSoundness (lang i) (lang (i + 1)) (ε i))
    (htail : (oracleVerifier tail).rbrSoundness (lang n) outputLanguage εTail) :
    (oracleVerifier (repeatUp n body tail)).rbrSoundness (lang 0) outputLanguage
      (repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  rw [rbrSoundness_iff_uniformDraw, uniformDraw_repeatProtocolSpec]
  exact rbrSoundnessUsing_repeatUp n body tail lang (fun i => ⟨uniformDraw (p i)⟩) ε hbody htail

end repeatUp

section repeatDown

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type}

/-- **Round-by-round soundness of a loop that counts down.** For every `k < n`, let the verifier
of round `k` be round-by-round sound from the language `lang (k + 1)` to `lang k`, with the
sampler `draw k` and the errors `ε k`. Let the verifier of the tail be round-by-round sound from
`lang 0` to `outputLanguage`. Then the verifier of the loop is round-by-round sound from `lang n`
to `outputLanguage`. At each challenge node, its sampler and its error are those of the round or
the tail that contains the node (`Choreo.repeatDownNodes`). -/
theorem rbrSoundnessUsing_repeatDown (n : ℕ) {q : OracleProtocolSpec}
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (lang : (k : ℕ) → Set (T k × (B k).Data))
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    (draw : (k : Fin n) → QueryImpl (challengeSpec oracleRoles (p k)) ProbComp)
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k : Fin n,
      (oracleVerifier (body k)).rbrSoundnessUsing (lang (k + 1)) (lang k) (draw k) (ε k))
    (htail : (oracleVerifier tail).rbrSoundnessUsing (lang 0) outputLanguage drawTail εTail) :
    (oracleVerifier (repeatDown n body tail)).rbrSoundnessUsing (lang n) outputLanguage
      ⟨repeatDownNodes n q (fun k => draw k) drawTail⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  induction n with
  | zero => exact htail
  | succ n ih =>
    exact rbrSoundnessUsing_bind (body (Fin.last n)) (repeatDown n (fun k => body k.castSucc) tail)
      (hbody (Fin.last n))
      (ih (fun k => body k.castSucc) (fun k => draw k.castSucc) (fun k => ε k.castSucc)
        fun k => hbody k.castSucc)

/-- **Round-by-round soundness of a loop that counts down, with uniform samplers.** If each of the
`n` rounds and the tail are round-by-round sound with their uniform samplers, the loop is
round-by-round sound with the uniform sampler of its protocol. The theorem asks for uniform
challenges in the rounds `k < n` and the tail only, not in the rounds `k ≥ n` of the family
`p`. -/
theorem rbrSoundness_repeatDown (n : ℕ) {q : OracleProtocolSpec}
    [∀ k : Fin n, HasUniformChallenges (p k)] [HasUniformChallenges q]
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (lang : (k : ℕ) → Set (T k × (B k).Data))
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k : Fin n,
      (oracleVerifier (body k)).rbrSoundness (lang (k + 1)) (lang k) (ε k))
    (htail : (oracleVerifier tail).rbrSoundness (lang 0) outputLanguage εTail) :
    (oracleVerifier (repeatDown n body tail)).rbrSoundness (lang n) outputLanguage
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  rw [rbrSoundness_iff_uniformDraw, uniformDraw_repeatDownProtocolSpec]
  exact rbrSoundnessUsing_repeatDown n body tail lang (fun k => ⟨uniformDraw (p k)⟩) ε hbody htail

end repeatDown

/-! ### Errors along a path -/

section paths

variable {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **The error along a path of a loop.** Suppose the errors of round `i` sum to at most `e i`
along every path of its protocol. Suppose the errors of the tail sum to at most `eTail` along
every path of the tail's protocol. Then the combined errors sum to at most `∑ i, e i + eTail`
along every path of the loop's protocol. -/
theorem sum_challengeNodesOn_repeatNodes_le {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) →
    (ε : (i : Fin n) → ChallengeNode roles (p i) → ℝ≥0∞) →
    (εTail : ChallengeNode roles q → ℝ≥0∞) → (e : Fin n → ℝ≥0∞) → (eTail : ℝ≥0∞) →
    (∀ (i : Fin n) path, ∑ c ∈ challengeNodesOn roles (p i) path, ε i c ≤ e i) →
    (∀ path, ∑ c ∈ challengeNodesOn roles q path, εTail c ≤ eTail) →
    ∀ path, ∑ c ∈ challengeNodesOn roles (repeatProtocolSpec p n q) path,
      repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail c ≤ ∑ i, e i + eTail
  | 0, _, _, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, ε, εTail, e, eTail, hbody, htail, path => by
      have h := sum_challengeNodesOn_repeatNodes_le n (FreeM.append (p n) fun _ => q)
        (fun i => ε i.castSucc)
        (combineDraw (m := fun _ => ℝ≥0∞) roles (p n) (fun _ => q) (ε (Fin.last n))
          fun _ => εTail)
        (fun i => e i.castSucc) (e (Fin.last n) + eTail) (fun i => hbody i.castSucc)
        (fun path' => by
          rw [sum_challengeNodesOn_combineDraw]
          exact add_le_add (hbody (Fin.last n) _) (htail _))
        path
      rw [Fin.sum_univ_castSucc, add_assoc]
      exact h

/-- **The number of challenges along a path of a loop.** Suppose every path of round `i`'s
protocol meets at most `k i` challenges, and every path of the tail's at most `kTail`. Then every
path of the loop's protocol meets at most `∑ i, k i + kTail`. -/
theorem card_challengeNodesOn_repeatProtocolSpec_le {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) → (k : Fin n → ℕ) → (kTail : ℕ) →
    (∀ (i : Fin n) path, (challengeNodesOn roles (p i) path).card ≤ k i) →
    (∀ path, (challengeNodesOn roles q path).card ≤ kTail) →
    ∀ path, (challengeNodesOn roles (repeatProtocolSpec p n q) path).card ≤ ∑ i, k i + kTail
  | 0, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, k, kTail, hbody, htail, path => by
      have h := card_challengeNodesOn_repeatProtocolSpec_le n (FreeM.append (p n) fun _ => q)
        (fun i => k i.castSucc) (k (Fin.last n) + kTail) (fun i => hbody i.castSucc)
        (fun path' => by
          rw [card_challengeNodesOn_append]
          exact Nat.add_le_add (hbody (Fin.last n) _) (htail _))
        path
      rw [Fin.sum_univ_castSucc, add_assoc]
      exact h

/-- **The error along a path of a loop that counts down.** Suppose the errors of round `k` sum to
at most `e k` along every path of its protocol. Suppose the errors of the tail sum to at most
`eTail` along every path of the tail's protocol. Then the combined errors sum to at most
`∑ k, e k + eTail` along every path of the loop's protocol. -/
theorem sum_challengeNodesOn_repeatDownNodes_le {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) →
    (ε : (k : Fin n) → ChallengeNode roles (p k) → ℝ≥0∞) →
    (εTail : ChallengeNode roles q → ℝ≥0∞) → (e : Fin n → ℝ≥0∞) → (eTail : ℝ≥0∞) →
    (∀ (k : Fin n) path, ∑ c ∈ challengeNodesOn roles (p k) path, ε k c ≤ e k) →
    (∀ path, ∑ c ∈ challengeNodesOn roles q path, εTail c ≤ eTail) →
    ∀ path, ∑ c ∈ challengeNodesOn roles (repeatDownProtocolSpec p n q) path,
      repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail c ≤ ∑ k, e k + eTail
  | 0, _, _, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, ε, εTail, e, eTail, hbody, htail, path => by
      have h := sum_challengeNodesOn_repeatDownNodes_le n q (fun k => ε k.castSucc) εTail
        (fun k => e k.castSucc) eTail (fun k => hbody k.castSucc) htail
      refine (sum_challengeNodesOn_combineDraw (p n) (fun _ => repeatDownProtocolSpec p n q)
        (ε (Fin.last n)) (fun _ => repeatDownNodes (M := fun _ => ℝ≥0∞) n q
          (fun k => ε k.castSucc) εTail) path).le.trans ?_
      rw [Fin.sum_univ_castSucc, add_right_comm, add_comm _ (e (Fin.last n))]
      exact add_le_add (hbody (Fin.last n) _) (h _)

/-- **The number of challenges along a path of a loop that counts down.** Suppose every path of
round `k`'s protocol meets at most `c k` challenges, and every path of the tail's at most `cTail`.
Then every path of the loop's protocol meets at most `∑ k, c k + cTail`. -/
theorem card_challengeNodesOn_repeatDownProtocolSpec_le {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) → (c : Fin n → ℕ) → (cTail : ℕ) →
    (∀ (k : Fin n) path, (challengeNodesOn roles (p k) path).card ≤ c k) →
    (∀ path, (challengeNodesOn roles q path).card ≤ cTail) →
    ∀ path, (challengeNodesOn roles (repeatDownProtocolSpec p n q) path).card ≤ ∑ k, c k + cTail
  | 0, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, c, cTail, hbody, htail, path => by
      have h := card_challengeNodesOn_repeatDownProtocolSpec_le n q (fun k => c k.castSucc) cTail
        (fun k => hbody k.castSucc) htail
      refine (card_challengeNodesOn_append (p n) (fun _ => repeatDownProtocolSpec p n q)
        path).le.trans ?_
      rw [Fin.sum_univ_castSucc, Nat.add_right_comm, Nat.add_comm _ (c (Fin.last n))]
      exact Nat.add_le_add (hbody (Fin.last n) _) (h _)

end paths

/-! ### Soundness -/

section soundness

variable {StmtIn : Type} {protocol : OracleProtocolSpec} {StmtOut : Type}
  {inputOracles outputOracles : OracleBundle}

/-- **Soundness from round-by-round soundness and a path bound.** Suppose the errors sum to at
most `E` along every path of the protocol. Then round-by-round soundness gives soundness with
error `E`, for the stateless challenge oracle of the same sampler. -/
theorem nonAdaptiveSoundness_of_rbrSoundnessUsing_le
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {inputLanguage : Set (StmtIn × inputOracles.Data)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} {E : ℝ≥0∞}
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw ε)
    (hE : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c ≤ E) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage E := by
  have hs := OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing h
  rw [OracleVerifier.nonAdaptiveSoundness_iff] at hs ⊢
  intro ProverOut stmt hlang prover
  exact (hs ProverOut stmt hlang prover).trans (iSup_le hE)

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R : Type}

/-- **Soundness of a loop with summed errors.** Assume the hypotheses of
`rbrSoundnessUsing_repeatUp`. Suppose the errors of round `i` sum to at most `e i` along every path
of its protocol. Suppose the errors of the tail sum to at most `eTail` along every path of the
tail's protocol. Then the loop is sound from `lang 0` to `outputLanguage` with error
`∑ i, e i + eTail`. The soundness is for the stateless challenge oracle of the combined sampler. -/
theorem nonAdaptiveSoundness_repeatUp (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (lang : (i : ℕ) → Set (T i × (B i).Data))
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    (draw : (i : Fin n) → QueryImpl (challengeSpec oracleRoles (p i)) ProbComp)
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞} (e : Fin n → ℝ≥0∞) (eTail : ℝ≥0∞)
    (hbody : ∀ i : Fin n,
      (oracleVerifier (body i)).rbrSoundnessUsing (lang i) (lang (i + 1)) (draw i) (ε i))
    (htail : (oracleVerifier tail).rbrSoundnessUsing (lang n) outputLanguage drawTail εTail)
    (he : ∀ (i : Fin n) path, ∑ c ∈ challengeNodesOn oracleRoles (p i) path, ε i c ≤ e i)
    (heTail : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles q path, εTail c ≤ eTail) :
    (oracleVerifier (repeatUp n body tail)).nonAdaptiveSoundness
      (.ofStateless ⟨repeatNodes n q (fun i => draw i) drawTail⟩) (lang 0) outputLanguage
      (∑ i, e i + eTail) :=
  nonAdaptiveSoundness_of_rbrSoundnessUsing_le
    (rbrSoundnessUsing_repeatUp n body tail lang draw ε hbody htail)
    (sum_challengeNodesOn_repeatNodes_le n q ε εTail e eTail he heTail)

/-- **Soundness of a loop that counts down, with summed errors.** Assume the hypotheses of
`rbrSoundnessUsing_repeatDown`. Suppose the errors of round `k` sum to at most `e k` along every
path of its protocol. Suppose the errors of the tail sum to at most `eTail` along every path of the
tail's protocol. Then the loop is sound from `lang n` to `outputLanguage` with error
`∑ k, e k + eTail`. The soundness is for the stateless challenge oracle of the combined
sampler. -/
theorem nonAdaptiveSoundness_repeatDown (n : ℕ) {q : OracleProtocolSpec}
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (lang : (k : ℕ) → Set (T k × (B k).Data))
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    (draw : (k : Fin n) → QueryImpl (challengeSpec oracleRoles (p k)) ProbComp)
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞} (e : Fin n → ℝ≥0∞) (eTail : ℝ≥0∞)
    (hbody : ∀ k : Fin n,
      (oracleVerifier (body k)).rbrSoundnessUsing (lang (k + 1)) (lang k) (draw k) (ε k))
    (htail : (oracleVerifier tail).rbrSoundnessUsing (lang 0) outputLanguage drawTail εTail)
    (he : ∀ (k : Fin n) path, ∑ c ∈ challengeNodesOn oracleRoles (p k) path, ε k c ≤ e k)
    (heTail : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles q path, εTail c ≤ eTail) :
    (oracleVerifier (repeatDown n body tail)).nonAdaptiveSoundness
      (.ofStateless ⟨repeatDownNodes n q (fun k => draw k) drawTail⟩) (lang n) outputLanguage
      (∑ k, e k + eTail) :=
  nonAdaptiveSoundness_of_rbrSoundnessUsing_le
    (rbrSoundnessUsing_repeatDown n body tail lang draw ε hbody htail)
    (sum_challengeNodesOn_repeatDownNodes_le n q ε εTail e eTail he heTail)

end soundness

end Choreo

end Interactive
