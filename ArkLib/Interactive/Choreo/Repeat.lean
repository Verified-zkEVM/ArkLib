/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Composition

/-!
# Repetition of a script family (`Choreo.repeatUp`)

A protocol with rounds runs one script per round. Round `i` takes a statement of type `T i` with
the oracles `B i`, and produces a statement of type `T (i + 1)` with the oracles `B (i + 1)`.
`Choreo.repeatUp n body tail` runs the rounds `body 0, …, body (n - 1)` and then the script `tail`.
Each step is `Choreo.bind`, so the loop is an ordinary script, with the honest prover and the
verifier of a script.

The index of a round has type `Fin n`. A round can then use a value that exists only for the
rounds that run, such as an entry of a folding schedule of length `n`. The statement types, the
oracle bundles, the prover's state types and the round protocols are families indexed by `ℕ`. A
round reads them at the value of its index.

## Main definitions

* `Choreo.repeatProtocol p n q`: the protocol of the loop, `p 0`, …, `p (n - 1)` and then `q`.
* `Choreo.repeatUp n body tail`: the loop, a script from `T 0`.
* `Choreo.repeatNodes n f g`: a function on the challenge nodes of `repeatProtocol p n q`. It is
  built from one function on the challenge nodes of each round and one on those of the tail. It
  combines the samplers and the round-by-round errors of the rounds.

## Main statements

* `Choreo.repeatUp_zero`, `Choreo.repeatUp_succ`: the defining equations, both `rfl`.
* `Choreo.repeatNodes_le`: a bound on every round's function and on the tail's function bounds
  the combined function.

## Implementation notes

`repeatUp` recurses with an accumulator. `repeatUp (m + 1) body tail` is `repeatUp m` of the first
`m` rounds, in front of the script `fun x => (body (Fin.last m) x).bind tail`. The last round is
put in front of the tail first. The round `body (Fin.last m)` ends at the boundary
`↑(Fin.last m) + 1`, which is `m + 1` by definition, where `tail` starts. The round `body
i.castSucc` starts at `↑i.castSucc`, which is `↑i` by definition. So every boundary type agrees by
definition and no cast appears. The protocol `repeatProtocol` follows the same recursion, and
`repeatNodes` too, which makes every theorem about the loop an induction on `n` that generalizes
the tail.

The loop is right-nested: `repeatUp 2 body tail` is `(body 0).bind ((body 1).bind tail)` after
unfolding, up to the order in which the definitions unfold. Peeling the first round instead
(`repeatUp (n + 1) body tail` as `body 0` in front of a loop over the other rounds) would need
associativity of `FreeM.append` on protocol indices, which holds only up to a cast. The library
states the composition laws for the loop round by round, from the back, and has no front-peel
equation (intended, not existing).
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM

namespace Choreo

/-- **The protocol of a loop.** The protocols `p 0, …, p (n - 1)` of the rounds, then the
protocol `q` of the tail, each appended to the next with `FreeM.append`. The recursion puts the
last round in front of the tail first, as `repeatUp` does. -/
def repeatProtocol {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) :
    ℕ → FreeM P Unit → FreeM P Unit
  | 0, q => q
  | n + 1, q => repeatProtocol p n (FreeM.append (p n) fun _ => q)

@[simp]
theorem repeatProtocol_zero {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) (q : FreeM P Unit) :
    repeatProtocol p 0 q = q :=
  rfl

theorem repeatProtocol_succ {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) (n : ℕ)
    (q : FreeM P Unit) :
    repeatProtocol p (n + 1) q = repeatProtocol p n (FreeM.append (p n) fun _ => q) :=
  rfl

section repeatUp

variable {m : Mode}

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
  {Out : OracleBundle} {R StmtOut : Type}

/-- **A loop of rounds.** `repeatUp n body tail` runs round `body 0` on its input statement, then
`body 1` on the statement that round `0` outputs, and so on up to `body (n - 1)`. It then runs
`tail` on the statement that round `n - 1` outputs. Round `i` is a script from a statement of type
`T i` with the oracles `B i`, to a statement of type `T (i + 1)` with the oracles `B (i + 1)`. The
honest prover's state has type `W i` at the start of round `i`. The protocol of the loop is
`repeatProtocol p n q`. The `repeat` line of the `protocol` notation expands to it.

The recursion first puts the last round in front of the tail. This way, the statement type, the
oracles and the prover's state type at every boundary agree by definition (see the module
documentation). -/
def repeatUp : (n : ℕ) → {q : m.Tree} →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (tail : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q) →
    T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut (repeatProtocol p n q)
  | 0, _, _, tail => tail
  | n + 1, _, body, tail =>
      repeatUp n (fun i => body i.castSucc) fun x => (body (Fin.last n) x).bind tail

/-- A loop of no rounds is its tail. -/
@[simp]
theorem repeatUp_zero {q : m.Tree}
    (body : (i : Fin 0) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut q) :
    repeatUp 0 body tail = tail :=
  rfl

/-- A loop of `n + 1` rounds is the loop of the first `n` rounds in front of the last round
followed by the tail. -/
theorem repeatUp_succ (n : ℕ) {q : m.Tree}
    (body : (i : Fin (n + 1)) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T (n + 1) → Choreo m (.base (B (n + 1))) Out (W (n + 1)) R StmtOut q) :
    repeatUp (n + 1) body tail =
      repeatUp n (fun i => body i.castSucc) fun x => (body (Fin.last n) x).bind tail :=
  rfl

end repeatUp

/-! ### Functions on the challenge nodes of a loop -/

section repeatNodes

variable {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0} {M : Type → Type}

/-- **A function on the challenge nodes of a loop.** It combines a function `f i` on the challenge
nodes of each round's protocol `p i` with a function `g` on those of the tail's protocol `q`. A
challenge node of `repeatProtocol p n q` is a challenge node of one round or of the tail, and the
combined function takes the value there. It follows the recursion of `repeatProtocol`, with
`combineDraw` at each step. The samplers and the round-by-round errors of a loop are such
combinations. -/
def repeatNodes {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) →
    (f : (i : Fin n) → (c : ChallengeNode roles (p i)) → M (challengeSpec roles (p i) c)) →
    (g : (c : ChallengeNode roles q) → M (challengeSpec roles q c)) →
    (c : ChallengeNode roles (repeatProtocol p n q)) →
      M (challengeSpec roles (repeatProtocol p n q) c)
  | 0, _, _, g => g
  | n + 1, q, f, g =>
      repeatNodes n (FreeM.append (p n) fun _ => q) (fun i => f i.castSucc)
        (combineDraw roles (p n) (fun _ => q) (f (Fin.last n)) fun _ => g)

@[simp]
theorem repeatNodes_zero {p : ℕ → FreeM P Unit} (q : FreeM P Unit)
    (f : (i : Fin 0) → (c : ChallengeNode roles (p i)) → M (challengeSpec roles (p i) c))
    (g : (c : ChallengeNode roles q) → M (challengeSpec roles q c)) :
    repeatNodes 0 q f g = g :=
  rfl

/-- **A uniform bound on a loop's node function.** If every round's function and the tail's
function are at most `e` at every challenge node, so is the combined function. -/
theorem repeatNodes_le {p : ℕ → FreeM P Unit} {α : Type} [LE α] {e : α} :
    (n : ℕ) → (q : FreeM P Unit) →
    (f : (i : Fin n) → ChallengeNode roles (p i) → α) → (g : ChallengeNode roles q → α) →
    (∀ i c, f i c ≤ e) → (∀ c, g c ≤ e) →
    ∀ c, repeatNodes (M := fun _ => α) n q f g c ≤ e
  | 0, _, _, _, _, hg => hg
  | n + 1, q, f, g, hf, hg =>
      repeatNodes_le n _ (fun i => f i.castSucc) _ (fun i => hf i.castSucc)
        (combineDraw_le roles (p n) (fun _ => q) (f (Fin.last n)) (fun _ => g)
          (hf (Fin.last n)) fun _ => hg)

end repeatNodes

end Choreo

end Interactive
