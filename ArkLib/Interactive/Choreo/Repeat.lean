/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Composition

/-!
# Repetition of a script family (`Choreo.repeatUp`, `Choreo.repeatDown`)

A protocol with rounds runs one script per round. Round `i` takes a statement of type `T i` with
the oracles `B i`, and produces a statement of type `T (i + 1)` with the oracles `B (i + 1)`.
`Choreo.repeatUp n body tail` runs the rounds `body 0, …, body (n - 1)` and then the script `tail`.
Each step is `Choreo.bind`, so the loop is an ordinary script, with the honest prover and the
verifier of a script.

The index of a round has type `Fin n`. A round can then use a value that exists only for the
rounds that run, such as an entry of a folding schedule of length `n`. The statement types, the
oracle bundles, the prover's state types and the round protocols are families indexed by `ℕ`. A
round reads them at the value of its index.

Some protocols count their rounds down. Sum-check indexes its claims by the number of variables
left: round `k` takes a claim with `k + 1` variables left to a claim with `k` variables left.
`Choreo.repeatDown n body tail` runs the rounds `body (n - 1), …, body 0` and then `tail`. Round `k`
is a script from a statement of type `T (k + 1)` with the oracles `B (k + 1)`, to a statement of
type `T k` with the oracles `B k`. The loop starts from `T n` and the tail from `T 0`.

## Main definitions

* `Choreo.repeatProtocolSpec p n q`: the protocol of the loop, `p 0`, …, `p (n - 1)` and then `q`.
* `Choreo.repeatUp n body tail`: the loop, a script from `T 0`.
* `Choreo.repeatNodes n f g`: a function on the challenge nodes of `repeatProtocolSpec p n q`. It is
  built from one function on the challenge nodes of each round and one on those of the tail. It
  combines the samplers and the round-by-round errors of the rounds.
* `Choreo.repeatDownProtocolSpec p n q`: the protocol of a loop that counts down,
  `p (n - 1)`, …, `p 0` and then `q`.
* `Choreo.repeatDown n body tail`: the loop that counts down, a script from `T n`.
* `Choreo.repeatDownNodes n f g`: the analog of `repeatNodes` for `repeatDownProtocolSpec p n q`.

## Main statements

* `Choreo.repeatUp_zero`, `Choreo.repeatUp_succ`: the defining equations, both `rfl`.
* `Choreo.repeatNodes_le`: a bound on every round's function and on the tail's function bounds
  the combined function.
* `Choreo.repeatDown_zero`, `Choreo.repeatDown_succ`: the defining equations of `repeatDown`,
  both `rfl`.
* `Choreo.repeatDownNodes_le`: the analog of `repeatNodes_le` for `repeatDownNodes`.

## Implementation notes

`repeatUp` recurses with an accumulator. `repeatUp (m + 1) body tail` is `repeatUp m` of the first
`m` rounds, in front of the script `fun x => (body (Fin.last m) x).bind tail`. The last round is
put in front of the tail first. The round `body (Fin.last m)` ends at the boundary
`↑(Fin.last m) + 1`, which is `m + 1` by definition, where `tail` starts. The round `body
i.castSucc` starts at `↑i.castSucc`, which is `↑i` by definition. So every boundary type agrees by
definition and no cast appears. The protocol `repeatProtocolSpec` follows the same recursion, and
`repeatNodes` too, which makes every theorem about the loop an induction on `n` that generalizes
the tail.

The loop is right-nested: `repeatUp 2 body tail` is `(body 0).bind ((body 1).bind tail)` after
unfolding, up to the order in which the definitions unfold. Peeling the first round instead
(`repeatUp (n + 1) body tail` as `body 0` in front of a loop over the other rounds) would need
associativity of `FreeM.append` on protocol indices, which holds only up to a cast. The library
states the composition laws for the loop round by round, from the back, and has no front-peel
equation (intended, not existing).

`repeatDown` needs no accumulator. `repeatDown (n + 1) body tail` runs round `body (Fin.last n)`
and then the loop `repeatDown n` of the other rounds, which ends with the tail. The round
`body (Fin.last n)` starts at `↑(Fin.last n) + 1`, which is `n + 1` by definition, and ends at
`↑(Fin.last n)`, which is `n`, where the loop of the other rounds starts. So every boundary type
agrees by definition here too. The first round to run is peeled off the front, and the defining
equation `repeatDown_succ` is the front-peel equation for this loop. `repeatDownProtocolSpec` and
`repeatDownNodes` follow the same recursion, and every theorem about the loop is an induction on
`n` that composes the first round with the loop of the other rounds.

A protocol whose claims are indexed by what is left, such as Sum-check, uses `repeatDown`. With
`repeatUp`, round `i` of such a protocol would go from the index `n - i` to `n - (i + 1)`, and
every round would need a cast from `n - i - 1 + 1` to `n - i`.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM

namespace Choreo

/-- **The protocol of a loop.** The protocols `p 0, …, p (n - 1)` of the rounds, then the
protocol `q` of the tail, each appended to the next with `FreeM.append`. The recursion puts the
last round in front of the tail first, as `repeatUp` does. -/
def repeatProtocolSpec {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) :
    ℕ → FreeM P Unit → FreeM P Unit
  | 0, q => q
  | n + 1, q => repeatProtocolSpec p n (FreeM.append (p n) fun _ => q)

@[simp]
theorem repeatProtocolSpec_zero {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) (q : FreeM P Unit) :
    repeatProtocolSpec p 0 q = q :=
  rfl

theorem repeatProtocolSpec_succ {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) (n : ℕ)
    (q : FreeM P Unit) :
    repeatProtocolSpec p (n + 1) q = repeatProtocolSpec p n (FreeM.append (p n) fun _ => q) :=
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
`repeatProtocolSpec p n q`. The `repeat` line of the `protocol` notation expands to it.

The recursion first puts the last round in front of the tail. This way, the statement type, the
oracles and the prover's state type at every boundary agree by definition (see the module
documentation). -/
def repeatUp : (n : ℕ) → {q : m.Tree} →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (tail : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q) →
    T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut (repeatProtocolSpec p n q)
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
challenge node of `repeatProtocolSpec p n q` is a challenge node of one round or of the tail, and
the combined function takes the value there. It follows the recursion of `repeatProtocolSpec`, with
`combineDraw` at each step. The samplers and the round-by-round errors of a loop are such
combinations. -/
def repeatNodes {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) →
    (f : (i : Fin n) → (c : ChallengeNode roles (p i)) → M (challengeSpec roles (p i) c)) →
    (g : (c : ChallengeNode roles q) → M (challengeSpec roles q c)) →
    (c : ChallengeNode roles (repeatProtocolSpec p n q)) →
      M (challengeSpec roles (repeatProtocolSpec p n q) c)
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

/-! ### Loops that count down -/

/-- **The protocol of a loop that counts down.** The protocols `p (n - 1), …, p 0` of the rounds,
then the protocol `q` of the tail, each appended to the next with `FreeM.append`. The recursion
puts the first round, `p (n - 1)`, in front of the protocol of the other rounds, as `repeatDown`
does. -/
def repeatDownProtocolSpec {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) :
    ℕ → FreeM P Unit → FreeM P Unit
  | 0, q => q
  | n + 1, q => FreeM.append (p n) fun _ => repeatDownProtocolSpec p n q

/-- The protocol of a loop of no rounds that counts down is the tail's protocol. -/
@[simp]
theorem repeatDownProtocolSpec_zero {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit)
    (q : FreeM P Unit) :
    repeatDownProtocolSpec p 0 q = q :=
  rfl

/-- The protocol of a loop of `n + 1` rounds that counts down is `p n`, then the protocol of the
loop of the other `n` rounds. -/
theorem repeatDownProtocolSpec_succ {P : PFunctor.{1, 0}} (p : ℕ → FreeM P Unit) (n : ℕ)
    (q : FreeM P Unit) :
    repeatDownProtocolSpec p (n + 1) q = FreeM.append (p n) fun _ => repeatDownProtocolSpec p n q :=
  rfl

section repeatDown

variable {m : Mode}

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
  {Out : OracleBundle} {R StmtOut : Type}

/-- **A loop of rounds that counts down.** `repeatDown n body tail` runs round `body (n - 1)` on
its input statement, then `body (n - 2)` on the statement that round `n - 1` outputs, and so on
down to `body 0`. It then runs `tail` on the statement that round `0` outputs. Round `k` is a
script from a statement of type `T (k + 1)` with the oracles `B (k + 1)`, to a statement of type
`T k` with the oracles `B k`. The honest prover's state has type `W (k + 1)` at the start of round
`k`. The protocol of the loop is `repeatDownProtocolSpec p n q`. The `repeat downward` line of the
`protocol` notation expands to it.

The recursion runs the first round, `body (Fin.last n)`, in front of the loop of the other rounds.
The statement type, the oracles and the prover's state type at every boundary agree by definition
(see the module documentation). -/
def repeatDown : (n : ℕ) → {q : m.Tree} →
    (body : (k : Fin n) → T (k + 1) →
      Choreo m (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)) →
    (tail : T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut q) →
    T n → Choreo m (.base (B n)) Out (W n) R StmtOut (repeatDownProtocolSpec p n q)
  | 0, _, _, tail => tail
  | n + 1, _, body, tail => fun x =>
      (body (Fin.last n) x).bind (repeatDown n (fun k => body k.castSucc) tail)

/-- A loop of no rounds that counts down is its tail. -/
@[simp]
theorem repeatDown_zero {q : m.Tree}
    (body : (k : Fin 0) → T (k + 1) →
      Choreo m (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut q) :
    repeatDown 0 body tail = tail :=
  rfl

/-- A loop of `n + 1` rounds that counts down is its first round, `body (Fin.last n)`, followed
by the loop of the other `n` rounds and the tail. -/
theorem repeatDown_succ (n : ℕ) {q : m.Tree}
    (body : (k : Fin (n + 1)) → T (k + 1) →
      Choreo m (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut q) :
    repeatDown (n + 1) body tail = fun x =>
      (body (Fin.last n) x).bind (repeatDown n (fun k => body k.castSucc) tail) :=
  rfl

end repeatDown

section repeatDownNodes

variable {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0} {M : Type → Type}

/-- **A function on the challenge nodes of a loop that counts down.** It combines a function
`f k` on the challenge nodes of each round's protocol `p k` with a function `g` on those of the
tail's protocol `q`. A challenge node of `repeatDownProtocolSpec p n q` is a challenge node of one
round or of the tail, and the combined function takes the value there. It follows the recursion
of `repeatDownProtocolSpec`, with `combineDraw` at each step. The samplers and the round-by-round
errors of a loop that counts down are such combinations. -/
def repeatDownNodes {p : ℕ → FreeM P Unit} :
    (n : ℕ) → (q : FreeM P Unit) →
    (f : (k : Fin n) → (c : ChallengeNode roles (p k)) → M (challengeSpec roles (p k) c)) →
    (g : (c : ChallengeNode roles q) → M (challengeSpec roles q c)) →
    (c : ChallengeNode roles (repeatDownProtocolSpec p n q)) →
      M (challengeSpec roles (repeatDownProtocolSpec p n q) c)
  | 0, _, _, g => g
  | n + 1, q, f, g =>
      combineDraw roles (p n) (fun _ => repeatDownProtocolSpec p n q) (f (Fin.last n))
        fun _ => repeatDownNodes n q (fun k => f k.castSucc) g

/-- On a loop of no rounds that counts down, the combined function is the tail's function. -/
@[simp]
theorem repeatDownNodes_zero {p : ℕ → FreeM P Unit} (q : FreeM P Unit)
    (f : (k : Fin 0) → (c : ChallengeNode roles (p k)) → M (challengeSpec roles (p k) c))
    (g : (c : ChallengeNode roles q) → M (challengeSpec roles q c)) :
    repeatDownNodes 0 q f g = g :=
  rfl

/-- **A uniform bound on the node function of a loop that counts down.** If every round's
function and the tail's function are at most `e` at every challenge node, then the combined
function is at most `e` at every challenge node. -/
theorem repeatDownNodes_le {p : ℕ → FreeM P Unit} {α : Type} [LE α] {e : α} :
    (n : ℕ) → (q : FreeM P Unit) →
    (f : (k : Fin n) → ChallengeNode roles (p k) → α) → (g : ChallengeNode roles q → α) →
    (∀ k c, f k c ≤ e) → (∀ c, g c ≤ e) →
    ∀ c, repeatDownNodes (M := fun _ => α) n q f g c ≤ e
  | 0, _, _, _, _, hg => hg
  | n + 1, q, f, g, hf, hg =>
      combineDraw_le roles (p n) (fun _ => repeatDownProtocolSpec p n q) (f (Fin.last n))
        (fun _ => repeatDownNodes (M := fun _ => α) n q (fun k => f k.castSucc) g)
        (hf (Fin.last n)) fun _ =>
          repeatDownNodes_le n q (fun k => f k.castSucc) g (fun k => hf k.castSucc) hg

end repeatDownNodes

end Choreo

end Interactive
