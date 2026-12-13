/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: checked rounds, loop extraction and codec transport on the Interactive layer
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/SumcheckRound.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Sumcheck.lean
-/
module

public import ArkLib.ProofSystem.Sumcheck.CodecLoop
public import ArkLib.Interactive.Choreo.CheckedSteps

/-!
# Sum-check rounds with an invariant and a domain that depends on the statement

A Sum-check round reduces a claim with `k + 1` variables left to a claim with `k` variables left.
`Summand.roundWith` and `WeightedSummand.roundWith` cover a round whose finite grid is fixed in
advance, and whose weights are the weights of the grid. This file covers the other case: the
finite list of points and weights that the verifier sums over depends on the public statement and
on the stage, and the claim carries a side invariant that a protocol uses to remember facts the
round does not touch. Normalized rounds (the weights `1 - α` at `0` and `α` at `1`, for a
coordinate `α` of an equality point that the statement holds) are an example, and so is a round
that sums over a list of points chosen by an earlier stage.

An `InvariantFamily F Stmt In W d` says what the claim should be at every stage: from a statement
`x : Stmt k` with `k` variables left, the oracle data `o` and the prover state `w`, it gives the
true claim `claim k x o w` and the side condition `inv k x o w`. From `y : Stmt (k + 1)` it gives
the honest round polynomial `poly k y o w` of degree at most `d`, the weighted domain `domain k y`
that the verifier sums over, and the statement `fix k r y` after the challenge `r`. A round takes
the input invariant `inv (k + 1) y o w` to the output invariant `inv k (fix k r y) o w`. The
relation `rel k` holds of a claim `(t, x)` when the invariant holds and `t` is the true claim.

`Φ.round C k` is the round from `k + 1` variables left to `k`, with the polynomial sent through the
codec `C`. It is two steps joined by `Choreo.bind`:

```
-- Φ.round C k
protocol
  input s
  run Φ.sendMsg C k
  run Φ.drawChallenge C k
```

`Φ.sendMsg C k` is a `Choreo.sendChecked` step: the prover sends `C.encode` of the honest
polynomial, and the verifier records it in the statement. `Φ.drawChallenge C k` is a
`Choreo.sampleChallenge` step: the verifier decodes the message against the claim `t` and the
rule of the domain, rejects unless the weighted sum of the decoded polynomial over the domain is
`t`, draws the challenge `r`, and carries the decoded polynomial's value at `r` as the next claim.
`Φ.rounds C n` runs `n` rounds with `Choreo.repeatDown`, and the oracles and the prover state pass
through every step.

## Security

Completeness (`Φ.round_perfectlyComplete`) needs the family to be honest (`Honest n`) for the `n`
rounds: at every stage `k < n`, the honest polynomial passes the check and evaluates to the next
claim (`Consistent n`), and the invariant survives every challenge. It also needs the codec to be
lawful for the rule of every domain.

Knowledge soundness (`Φ.round_rbrKnowledgeSoundness`) is at error `d / |F|` for each challenge, for
every codec. It needs the family to be consistent and sound (`Sound n`: a challenge restores a
broken invariant at `d` values at most), and it needs the prover state to be a subsingleton, as in
the source: the state is then determined, and the extractor `Φ.roundKnowledgeStateFunction` returns
the output state as the input state (`Φ.roundKnowledgeStateFunction_extractAlong`). The argument
is a bound on the bad challenges of the checked challenge step
(`Φ.card_sampleBadChallenge_le`). A recorded message that passes the check against a wrong claim
decodes to a polynomial that is not the honest one, and two polynomials of degree `d` agree at `d`
points at most. If the invariant fails instead, soundness of the family bounds the restoring
challenges. The proof splits on the failed condition, so each challenge costs `d / |F|` once, and
not the sum of the two bounds.

The check is part of the round. Lawfulness suffices for honest completeness. The verifier checks
the decoded polynomial against the claim, so knowledge soundness holds for every codec. If the
codec determines the rule, this check always passes. Without the check, a challenge that carries
every broken claim into the relation has knowledge error one (`Choreo.sampleChallenge_one_le`).

The loop has a named extractor (`Φ.roundsKnowledgeStateFunction`), built from that of each round
with `Choreo.repeatDownKnowledgeStateFunction` and the identity at the end
(`Φ.roundsZeroKnowledgeStateFunction`). It returns the output state as the input state on every
transcript (`Φ.roundsKnowledgeStateFunction_extractAlong`), and it is locally bounded at the error
`C.sumcheckRbrError n` (`Φ.roundsKnowledgeStateFunction_locallyBounded`). The existential
statements `Φ.round_rbrKnowledgeSoundness` and `Φ.rounds_rbrKnowledgeSoundness` are the
existential forms of these bounds.

A codec changes only the wire. Any knowledge state function of the round with the literal wire
`Codec.coeffs`, between any relations and at any error, transports to the round with every codec
`C`, at the same error, and the original extractor reads the decoded message
(`Φ.roundTransportKnowledgeStateFunction`, `Φ.round_rbrKnowledgeSoundness_transport`). The
transport needs no hypothesis on the family, on the prover state or on the codec.

The literal-coefficient wire `Codec.coeffs` sends the `d + 1` coefficients of the round polynomial
and reads them back with `Message.ofFn`. It round-trips every polynomial of degree at most `d`
(`Codec.coeffs_decode_encode`) and is lawful for every rule (`Codec.coeffs_lawful`).

## Main definitions

* `Sumcheck.WeightedDomain`: a finite list of points with weights, and `WeightedDomain.sum`, the
  weighted sum of a message over it. `WeightedDomain.toRule` is the rule of the domain.
* `Sumcheck.InvariantFamily`: the claims, the honest polynomials, the domains and the side
  invariant, one stage per number of variables left.
* `Sumcheck.InvariantFamily.rel`, `Sumcheck.InvariantFamily.relMid`: the relation of a stage, and
  that between the message of a round and its challenge.
* `Sumcheck.InvariantFamily.sendMsg`, `Sumcheck.InvariantFamily.drawChallenge`,
  `Sumcheck.InvariantFamily.round`, `Sumcheck.InvariantFamily.rounds`: the two steps of a round,
  the round, and the loop that counts down.
* `Sumcheck.InvariantFamily.sendMsgKnowledgeStateFunction`,
  `Sumcheck.InvariantFamily.drawChallengeKnowledgeStateFunction`,
  `Sumcheck.InvariantFamily.roundKnowledgeStateFunction`,
  `Sumcheck.InvariantFamily.roundsZeroKnowledgeStateFunction`,
  `Sumcheck.InvariantFamily.roundsKnowledgeStateFunction`: the knowledge state functions of the
  steps, of a round, and of the loop.
* `Sumcheck.InvariantFamily.roundTransportKnowledgeStateFunction`: a knowledge state function of
  the round with the literal wire, read through a codec.
* `Sumcheck.Codec.coeffs`: the codec that sends the coefficients of the polynomial.

## Main statements

* `Sumcheck.InvariantFamily.round_perfectlyComplete`,
  `Sumcheck.InvariantFamily.rounds_perfectlyComplete`: completeness of a round and of the loop.
* `Sumcheck.InvariantFamily.card_sampleBadChallenge_le`: at most `d` challenges are bad.
* `Sumcheck.InvariantFamily.round_rbrKnowledgeSoundness`,
  `Sumcheck.InvariantFamily.rounds_rbrKnowledgeSoundness`: knowledge soundness of a round and of
  the loop, at `d / |F|` for each challenge.
* `Sumcheck.InvariantFamily.roundKnowledgeStateFunction_locallyBounded`,
  `Sumcheck.InvariantFamily.roundsKnowledgeStateFunction_locallyBounded`: the state functions of a
  round and of the loop are locally bounded.
* `Sumcheck.InvariantFamily.roundKnowledgeStateFunction_extractAlong`,
  `Sumcheck.InvariantFamily.roundsKnowledgeStateFunction_extractAlong`: the extractors keep the
  prover state.
* `Sumcheck.InvariantFamily.validAcceptance_round_decode`,
  `Sumcheck.InvariantFamily.roundTransportKnowledgeStateFunction_extractAlong`,
  `Sumcheck.InvariantFamily.roundTransportKnowledgeStateFunction_locallyBounded`,
  `Sumcheck.InvariantFamily.round_rbrKnowledgeSoundness_transport`: transport along the wire.
* `Sumcheck.Codec.coeffs_decode_encode`, `Sumcheck.Codec.coeffs_lawful`: the literal wire
  round-trips.
* `Sumcheck.InvariantFamily.sendMsg_coeffs_perfectlyComplete`: the literal message step is
  perfectly complete for every family, with no hypothesis on the family.

## References

* The leanVM Sum-check round, the source of the family, the checked message and challenge and the
  bound of `d` bad points.
* `LeanVM.Protocol.Sumcheck.transport` in leanVM, the source of the transport along the wire.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp PFunctor FreeM
open Interactive.Choreo (sendChecked sampleChallenge sampleBadChallenge)
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### Weighted domains -/

/-- **A weighted domain**: a finite list of points of `F`, each with a weight. The verifier of a
round sums the round polynomial over it. -/
abbrev WeightedDomain (F : Type) : Type := List (F × F)

namespace WeightedDomain

variable {F : Type} [CommSemiring F] {d : ℕ}

/-- **The weighted sum of a message over the domain**: `∑ (x, w) ∈ dom, w * g(x)`. -/
def sum (dom : WeightedDomain F) (g : Message F d) : F :=
  (dom.map fun p => p.2 * evaluate F d g p.1).sum

/-- **The rule of a domain**: the node `x` with weight `w` for every entry `(x, w)`. Its left side
at a message is the weighted sum over the domain (`apply_toRule`). -/
def toRule (dom : WeightedDomain F) : Rule F dom.length :=
  ⟨fun i => .pt (dom.get i).1, fun i => (dom.get i).2⟩

/-- The rule of a domain applied to a message is the weighted sum over the domain. -/
theorem apply_toRule (dom : WeightedDomain F) (g : Message F d) :
    dom.toRule.apply g = dom.sum g := by
  exact Fin.sum_univ_fun_getElem dom fun p => p.2 * evaluate F d g p.1

/-- **The plain domain**: the points `0` and `1` with unit weights. -/
def plain : WeightedDomain F := [(0, 1), (1, 1)]

/-- The plain domain sums a message over `{0, 1}`. -/
theorem sum_plain (g : Message F d) :
    (plain : WeightedDomain F).sum g = evaluate F d g 0 + evaluate F d g 1 := by
  simp [plain, sum]

/-- **The normalized domain at `α`**: the points `0` and `1` with the weights `1 - α` and `α`, a
coordinate `α` of an equality point. These weights are the values of `(1 - α)(1 - X) + αX` at zero
and one. -/
def eqNormalized {F : Type} [CommRing F] (α : F) : WeightedDomain F := [(0, 1 - α), (1, α)]

/-- The rule of the normalized domain at `α` is Gruen's rule at `α`. -/
theorem apply_toRule_eqNormalized {F : Type} [CommRing F] {d : ℕ} (α : F) (g : Message F d) :
    (eqNormalized α).toRule.apply g = (Rule.gruen α).apply g := by
  rw [apply_toRule, Rule.apply_gruen]
  simp [eqNormalized, sum]

end WeightedDomain

/-! ### Families of claims -/

/-- **A family of claims to reduce, one stage for each number of variables left.** At the stage
`k`, the statement `x : Stmt k` and the oracle data `o` and prover state `w` give the true claim
`claim k x o w`. From `x : Stmt (k + 1)` the honest prover's round polynomial is `poly k x o w`, and
the verifier sums over the weighted domain `domain k x`, which is public. The challenge `r` turns
`x` into `fix k r x`. The side condition `inv k x o w` is for `x : Stmt k`. An honest family
preserves it under `fix`. -/
structure InvariantFamily (F : Type) [CommSemiring F] (Stmt : ℕ → Type) (In : OracleBundle)
    (W : Type) (d : ℕ) where
  /-- The true claim at the stage `k`. -/
  claim : (k : ℕ) → Stmt k → In.Data → W → F
  /-- The honest round polynomial at the stage `k + 1`. -/
  poly : (k : ℕ) → Stmt (k + 1) → In.Data → W → Message F d
  /-- The weighted domain that the verifier sums over, at the stage `k + 1`. -/
  domain : (k : ℕ) → Stmt (k + 1) → WeightedDomain F
  /-- The statement after the challenge `r`. -/
  fix : (k : ℕ) → F → Stmt (k + 1) → Stmt k
  /-- The side condition at the stage `k`. -/
  inv : (k : ℕ) → Stmt k → In.Data → W → Prop

namespace InvariantFamily

section Defs

variable {F : Type} [CommSemiring F] {Stmt : ℕ → Type} {In : OracleBundle} {W : Type} {d : ℕ}
  (Φ : InvariantFamily F Stmt In W d)

/-- **The relation of a stage**: the side condition holds and the target `t` is the true claim. -/
def Rel (k : ℕ) (t : F) (x : Stmt k) (o : In.Data) (w : W) : Prop :=
  Φ.inv k x o w ∧ t = Φ.claim k x o w

/-- **The relation at the stage `k`**, as a set of claims `(t, x)` with oracle data and prover
state. -/
def rel (k : ℕ) : Set (((F × Stmt k) × In.Data) × W) :=
  {p | Φ.Rel k p.1.1.1 p.1.1.2 p.1.2 p.2}

/-- **A consistent family for `n` rounds**: at every stage `k < n`, the honest polynomial passes
the check, and its value at every challenge is the next claim. What knowledge soundness needs of
the honest polynomials. Only transitions from `k + 1` to `k` with `k < n` are constrained. -/
structure Consistent (n : ℕ) : Prop where
  /-- The honest polynomial's weighted sum over its domain is the claim. -/
  check : ∀ k < n, ∀ x o w, (Φ.domain k x).sum (Φ.poly k x o w) = Φ.claim (k + 1) x o w
  /-- The honest polynomial's value at the challenge `r` is the next claim. -/
  next : ∀ k < n, ∀ x o w r, evaluate F d (Φ.poly k x o w) r = Φ.claim k (Φ.fix k r x) o w

/-- **An honest family for `n` rounds**: consistent, and the side condition survives every
challenge at every stage `k < n`. What completeness needs. -/
structure Honest (n : ℕ) : Prop extends Φ.Consistent n where
  /-- The side condition survives a challenge. -/
  inv_fix : ∀ k < n, ∀ x o w r, Φ.inv (k + 1) x o w → Φ.inv k (Φ.fix k r x) o w

/-- **A sound family for `n` rounds** over a finite field: at every stage `k < n`, a challenge
restores a broken side condition at `d` values at most. What knowledge soundness needs of the
side condition. -/
def Sound [Finite F] (n : ℕ) : Prop :=
  ∀ k < n, ∀ x o w, ¬ Φ.inv (k + 1) x o w → Nat.card {r // Φ.inv k (Φ.fix k r x) o w} ≤ d

/-! ### The steps of a round -/

variable (C : Codec F d) (k : ℕ)

/-- **The statement between the message and the challenge of a round**: the claim `(t, x)` and the
message on the wire. -/
abbrev MidStmt (Stmt : ℕ → Type) (C : Codec F d) (k : ℕ) : Type := (F × Stmt (k + 1)) × C.Msg

/-- **The polynomial that the verifier reads**: the message decoded against the claim and the rule
of the domain. -/
def decoded (s : MidStmt Stmt C k) : Message F d :=
  C.decode (Φ.domain k s.1.2).toRule s.1.1 s.2

variable [DecidableEq F]

/-- **The verifier's check**: the weighted sum of the decoded polynomial over the domain is the
claim. -/
def passes (s : MidStmt Stmt C k) : Bool :=
  decide ((Φ.domain k s.1.2).sum (Φ.decoded C k s) = s.1.1)

omit [DecidableEq F] in
/-- **The statement after the challenge `r`**: the decoded polynomial's value at `r` is the next
claim, and the statement is `fix k r x`. -/
def advance (s : MidStmt Stmt C k) (r : F) : F × Stmt k :=
  (evaluate F d (Φ.decoded C k s) r, Φ.fix k r s.1.2)

omit [DecidableEq F] in
/-- **The message of a round**: the prover sends `C.encode` of the honest polynomial, and the
verifier records it in the statement. The oracles and the prover state pass through. -/
def sendMsg : Choreo.OracleScript (F × Stmt (k + 1)) In (MidStmt Stmt C k) In
    (OracleProtocolSpec.message C.Msg fun _ => OracleProtocolSpec.done) W W :=
  protocol
    input s
    run sendChecked C.Msg (fun s o w => C.encode (Φ.poly k s.2 o w)) (fun _ _ => true)
      (fun s m => (s, m))

/-- **The challenge of a round**: the verifier rejects unless `Φ.passes C k` holds, draws `r`, and
outputs `Φ.advance C k s r`. The oracles and the prover state pass through. -/
def drawChallenge : Choreo.OracleScript (MidStmt Stmt C k) In (F × Stmt k) In
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done) W W :=
  protocol
    input s
    run sampleChallenge F (Φ.passes C k) (Φ.advance C k)

/-- **One round of Sum-check with an invariant**, from the claim `(t, x)` with `k + 1` variables
left to a claim with `k` variables left, with the polynomial sent through the codec `C`. The
protocol is that of a round with a codec (`Codec.roundProtocolSpec`). -/
def round : Choreo.OracleScript (F × Stmt (k + 1)) In (F × Stmt k) In C.roundProtocolSpec W W :=
  protocol
    input s
    run Φ.sendMsg C k
    run Φ.drawChallenge C k

/-- **The `n` rounds of Sum-check with an invariant**, from claims with `n` variables left to
claims with none. It runs `Φ.round C k` for `k = n - 1, …, 0`, each with its own challenge. The
lines after the loop pass the final claim and its oracles on unchanged. -/
def rounds (n : ℕ) :
    Choreo.OracleScript (F × Stmt n) In (F × Stmt 0) In (C.sumcheckProtocolSpec n) W W :=
  protocol
    input c
    repeat downward k < n, statement F × Stmt k, oracles In, witness W,
        protocol C.roundProtocolSpec
      run Φ.round C k
    input c, oracles o : In
    output c, oracles o

/-- A round is its message followed by its challenge. -/
theorem round_eq_bind :
    Φ.round C k = fun s => (Φ.sendMsg C k s).bind (Φ.drawChallenge C k) := by
  rfl

/-- The loop of no rounds passes the claim and its oracles on. -/
theorem rounds_zero (c : F × Stmt 0) :
    (Φ.rounds C 0 c).eval = fun o _ => ([], c, o) := by
  rfl

/-- The loop peels its first round off the front. -/
theorem rounds_succ (n : ℕ) :
    Φ.rounds C (n + 1) = fun c => (Φ.round C n c).bind (Φ.rounds C n) := by
  rfl

/-! ### The relation between the message and the challenge -/

omit [DecidableEq F] in
/-- **The relation between the message of a round and its challenge**: the relation of the stage
holds, and the polynomial that the verifier reads is the honest one. -/
def MidRel (t : F) (x : Stmt (k + 1)) (msg : C.Msg) (o : In.Data) (w : W) : Prop :=
  Φ.Rel (k + 1) t x o w ∧ Φ.decoded C k ((t, x), msg) = Φ.poly k x o w

omit [DecidableEq F] in
/-- **The relation between the message of a round and its challenge**, as a set. -/
def relMid : Set ((MidStmt Stmt C k × In.Data) × W) :=
  {p | Φ.MidRel C k p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2}

omit [DecidableEq F] in
/-- **The honest message is the honest polynomial** when the codec is lawful for the rule of the
domain, and the claim is the true one. -/
theorem decoded_encode {n : ℕ} (hk : k < n) (H : Φ.Consistent n)
    (hC : ∀ x, C.Lawful (Φ.domain k x).toRule)
    (t : F) (x : Stmt (k + 1)) (o : In.Data) (w : W) (ht : t = Φ.claim (k + 1) x o w) :
    Φ.decoded C k ((t, x), C.encode (Φ.poly k x o w)) = Φ.poly k x o w := by
  have h := hC x (Φ.poly k x o w)
  rw [WeightedDomain.apply_toRule, H.check k hk, ← ht] at h
  exact h

/-! ### Completeness -/

omit [DecidableEq F] in
/-- **Completeness of the message of a round**, when the family is consistent and the codec is
lawful for the rule of every domain. -/
theorem sendMsg_perfectlyComplete {n : ℕ} (hk : k < n) (H : Φ.Consistent n)
    (hC : ∀ x, C.Lawful (Φ.domain k x).toRule) :
    Choreo.PerfectlyComplete (Φ.sendMsg C k) (Φ.rel (k + 1)) (Φ.relMid C k) := by
  unfold sendMsg
  dsimp only
  apply Choreo.sendChecked_perfectlyComplete
  rintro ⟨t, x⟩ o w h
  exact ⟨rfl, h, Φ.decoded_encode C k hk H hC t x o w h.2⟩

/-- **Completeness of the challenge of a round**, when the family is honest: the honest polynomial
passes the check, and every challenge carries the claim into the relation of the next stage. The
relation between the message and the challenge says that the verifier reads the honest polynomial,
so the codec does not matter. -/
theorem drawChallenge_perfectlyComplete {n : ℕ} (hk : k < n) (H : Φ.Honest n) :
    Choreo.PerfectlyComplete (Φ.drawChallenge C k) (Φ.relMid C k) (Φ.rel k) := by
  apply Choreo.sampleChallenge_perfectlyComplete
  intro s o w h
  have hpoly : Φ.decoded C k s = Φ.poly k s.1.2 o w := h.2
  refine ⟨decide_eq_true ?_, fun r => ⟨H.inv_fix k hk _ o w r h.1.1, ?_⟩⟩
  · rw [hpoly, H.check k hk]
    exact h.1.2.symm
  · change evaluate F d (Φ.decoded C k s) r = Φ.claim k (Φ.fix k r s.1.2) o w
    rw [hpoly, H.next k hk]

/-- **Perfect completeness of a round**, when the family is honest and the codec is lawful for
the rule of every domain. -/
theorem round_perfectlyComplete {n : ℕ} (hk : k < n) (H : Φ.Honest n)
    (hC : ∀ x, C.Lawful (Φ.domain k x).toRule) :
    Choreo.PerfectlyComplete (Φ.round C k) (Φ.rel (k + 1)) (Φ.rel k) := by
  exact (Φ.sendMsg_perfectlyComplete C k hk H.toConsistent hC).bind
    (Φ.drawChallenge_perfectlyComplete C k hk H)

/-- **Perfect completeness of the loop**, when the family is honest and the codec is lawful for
the rule of every domain. -/
theorem rounds_perfectlyComplete (n : ℕ) (H : Φ.Honest n)
    (hC : ∀ k < n, ∀ x, C.Lawful (Φ.domain k x).toRule) :
    Choreo.PerfectlyComplete (Φ.rounds C n) (Φ.rel n) (Φ.rel 0) := by
  refine Choreo.PerfectlyComplete.repeatDown (T := fun k => F × Stmt k) (B := fun _ => In)
    (W := fun _ => W) (p := fun _ => C.roundProtocolSpec) (tail := Φ.rounds C 0) n Φ.rel
    (fun k => Φ.round_perfectlyComplete C k k.isLt H (hC k k.isLt)) ?_
  intro stmt w hrel obs hobs
  simp only [rounds, Choreo.repeatDown, Choreo.jointRun, Choreo.withInputOracles] at hobs
  erw [Choreo.jointRunAux_finish, support_pure, Set.mem_singleton_iff] at hobs
  subst hobs
  exact ⟨rfl, hrel⟩

/-- **Completeness of the loop as an oracle reduction**, with error `0` for every challenge
oracle. -/
theorem rounds_completeness (n : ℕ) (H : Φ.Honest n)
    (hC : ∀ k < n, ∀ x, C.Lawful (Φ.domain k x).toRule)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (C.sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (Φ.rounds C n)).completeness oracle (Φ.rel n) (Φ.rel 0) 0 := by
  exact (Φ.rounds_perfectlyComplete C n H hC).completeness oracle

/-! ### Knowledge soundness -/

end Defs

section Soundness

variable {F : Type} [Field F] {Stmt : ℕ → Type} {In : OracleBundle} {W : Type} {d : ℕ}
  (Φ : InvariantFamily F Stmt In W d) (C : Codec F d) (k : ℕ) [DecidableEq F] [Finite F]
  [Subsingleton W]

/-- **At most `d` challenges are bad.** Let the family be consistent and sound, and let the
recorded message pass the check. A challenge is bad if some witness fails the intermediate
relation `Φ.relMid C k` and satisfies `Φ.rel k` after the challenge. If the side condition
fails, soundness of the family bounds the restoring challenges by `d`. Otherwise the polynomial
read from the message is not the honest one, since the honest one sums to the true claim and the
running claim or the polynomial differs, and two polynomials of degree `d` agree at `d` points at
most. The prover state is a subsingleton, so the state of the bad event is the given one. Soundness
needs a field: in the Boolean semiring (`+` is OR, `*` is AND), `1` and `1 + X` agree at every
point, so two distinct polynomials of degree `1` can agree everywhere. -/
theorem card_sampleBadChallenge_le {n : ℕ} (hk : k < n) (H : Φ.Consistent n) (S : Φ.Sound n)
    (s : MidStmt Stmt C k)
    (o : In.Data) (hc : Φ.passes C k s = true) :
    Nat.card {r // sampleBadChallenge (Φ.relMid C k) (Φ.rel k) (Φ.advance C k) s o r} ≤ d := by
  let Bad := {r // sampleBadChallenge (Φ.relMid C k) (Φ.rel k) (Φ.advance C k) s o r}
  let := Fintype.ofFinite Bad
  change Nat.card Bad ≤ d
  rw [Nat.card_eq_fintype_card]
  by_contra! hcard
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le d) hcard)
  obtain ⟨w, hmid, _⟩ := r.property
  have hout (a : Bad) : ((Φ.advance C k s a, o), w) ∈ Φ.rel k := by
    obtain ⟨w', _, ha⟩ := a.property
    rwa [Subsingleton.elim w w']
  by_cases hi : Φ.inv (k + 1) s.1.2 o w
  · have hdeg (g : Message F d) : g.val.toPoly.natDegree ≤ d := by
      apply Polynomial.natDegree_le_of_degree_le
      rw [← CPolynomial.degree_toPoly]
      exact g.property
    have heq : Φ.decoded C k s = Φ.poly k s.1.2 o w := by
      refine Subtype.ext (CPolynomial.toPoly_inj.mp ?_)
      refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun a : Bad => a.val) Subtype.val_injective ?_
        ((max_le (hdeg _) (hdeg _)).trans_lt hcard)
      intro a
      rw [← Impl.Representation.evaluate_eq_eval_toPoly,
        ← Impl.Representation.evaluate_eq_eval_toPoly, H.next k hk]
      exact (hout a).2
    apply hmid
    refine ⟨⟨hi, ?_⟩, heq⟩
    have hsum := of_decide_eq_true hc
    rw [heq, H.check k hk] at hsum
    exact hsum.symm
  · apply hcard.not_ge
    rw [← Nat.card_eq_fintype_card]
    refine le_trans ?_ (S k hk s.1.2 o w hi)
    exact Nat.card_le_card_of_injective (fun a : Bad => ⟨a.val, (hout a).1⟩)
      fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

variable [SampleableType F]

omit [DecidableEq F] [Finite F] [Subsingleton W] in
/-- **The knowledge state function of the message of a round.** A message that passes the check,
with a claim in the relation between the message and the challenge at the state `w`, puts the
input claim in the relation at the same state, so the extractor keeps the state. -/
def sendMsgKnowledgeStateFunction :
    (Choreo.oracleVerifier (Φ.sendMsg C k)).KnowledgeStateFunction
      (fun c (w : W) => (c, w) ∈ Φ.rel (k + 1))
      (fun _ _ o (w : W) => (o, w) ∈ Φ.relMid C k) := by
  unfold sendMsg
  dsimp only
  exact Choreo.sendCheckedKnowledgeStateFunction fun _ _ _ _ _ h => h.1

omit [Finite F] [Subsingleton W] in
/-- **The knowledge state function of the challenge of a round**, from the checked challenge
(`Choreo.sampleChallengeKnowledgeStateFunction`). Its extractor keeps the state. -/
def drawChallengeKnowledgeStateFunction :
    (Choreo.oracleVerifier (Φ.drawChallenge C k)).KnowledgeStateFunction
      (fun c (w : W) => (c, w) ∈ Φ.relMid C k)
      (fun _ _ o (w : W) => (o, w) ∈ Φ.rel k) :=
  Choreo.sampleChallengeKnowledgeStateFunction

omit [Finite F] [Subsingleton W] in
/-- **The knowledge state function of a round**: that of the message followed by that of the
challenge (`Choreo.bindKnowledgeStateFunction`). Its extractor returns the output state as the
input state. -/
def roundKnowledgeStateFunction :
    (Choreo.oracleVerifier (Φ.round C k)).KnowledgeStateFunction
      (W := fun _ _ => W) (fun c (w : W) => (c, w) ∈ Φ.rel (k + 1))
      (fun _ _ o (w : W) => (o, w) ∈ Φ.rel k) :=
  Choreo.bindKnowledgeStateFunction (Φ.sendMsg C k) (Φ.drawChallenge C k)
    (Φ.sendMsgKnowledgeStateFunction C k) (Φ.drawChallengeKnowledgeStateFunction C k)

omit [Finite F] [Subsingleton W] in
/-- **The extractor of a round keeps the prover state.** Along every transcript, the knowledge
state function of a round extracts the output state `w` as the input state `w`. -/
theorem roundKnowledgeStateFunction_extractAlong (stmt : (F × Stmt (k + 1)) × In.Data)
    (tr : OracleTranscript C.roundProtocolSpec) (w : W) :
    (Φ.roundKnowledgeStateFunction C k).extractAlong stmt tr w = some w := by
  obtain ⟨_, _, ⟨⟩⟩ := tr
  rfl

omit [DecidableEq F] [Finite F] [Subsingleton W] [SampleableType F] in
/-- **Knowledge soundness of the message of a round** at every error: its protocol has no
challenge. -/
theorem sendMsg_rbrKnowledgeSoundness
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message C.Msg fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles
      (OracleProtocolSpec.message C.Msg fun _ => OracleProtocolSpec.done) → ℝ≥0∞) :
    (Choreo.oracleVerifier (Φ.sendMsg C k)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ Φ.rel (k + 1)) (fun _ _ o (w : W) => (o, w) ∈ Φ.relMid C k)
      draw ε := by
  refine (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨Φ.sendMsgKnowledgeStateFunction C k, ?_⟩
  dsimp only [sendMsgKnowledgeStateFunction, sendMsg, id]
  exact Choreo.sendCheckedKnowledgeStateFunction_locallyBounded _ draw ε

/-- **Knowledge soundness of the challenge of a round** at error `d / |F|`, when the family is
consistent and sound. -/
theorem drawChallenge_rbrKnowledgeSoundness {n : ℕ} (hk : k < n) (H : Φ.Consistent n)
    (S : Φ.Sound n) :
    (Choreo.oracleVerifier (Φ.drawChallenge C k)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ Φ.relMid C k) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel k)
      ⟨Choreo.uniformDraw (OracleProtocolSpec.challenge F OracleProtocolSpec.done)⟩
      (fun _ => (d : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) := by
  exact Choreo.sampleChallenge_rbrKnowledgeSoundness d (Φ.card_sampleBadChallenge_le C k hk H S)

/-- **The knowledge state function of a round is locally bounded** at error `d / |F|` for its
one challenge, with the uniform draw, for every codec, when the family is consistent and sound and
the prover state is a subsingleton. -/
theorem roundKnowledgeStateFunction_locallyBounded [Fintype F] {n : ℕ} (hk : k < n)
    (H : Φ.Consistent n) (S : Φ.Sound n) :
    (Φ.roundKnowledgeStateFunction C k).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw C.roundProtocolSpec⟩
      (fun _ => (((d : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  let p := OracleProtocolSpec.message C.Msg fun _ => OracleProtocolSpec.done
  let q := OracleProtocolSpec.challenge F OracleProtocolSpec.done
  have h₁ : (Φ.sendMsgKnowledgeStateFunction C k).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw p⟩ (fun _ => 0) := by
    dsimp only [sendMsgKnowledgeStateFunction, sendMsg, id]
    exact Choreo.sendCheckedKnowledgeStateFunction_locallyBounded _ _ _
  have h₂ : (Φ.drawChallengeKnowledgeStateFunction C k).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw q⟩ (fun _ => (d : ℝ≥0∞) / Nat.card F) :=
    Choreo.sampleChallengeKnowledgeStateFunction_locallyBounded d
      (Φ.card_sampleBadChallenge_le C k hk H S)
  rw [show Choreo.uniformDraw C.roundProtocolSpec = _ from
    Choreo.uniformDraw_append p (fun _ => q)]
  apply (Choreo.locallyBoundedOfNodes_bindKnowledgeStateFunction
    (Φ.sendMsg C k) (Φ.drawChallenge C k) h₁ h₂).mono
  refine combineDraw_le oracleRoles p (fun _ => q) _ _ (fun _ => bot_le) ?_
  intro _ _
  rw [Nat.card_eq_fintype_card, ENNReal.coe_div (by simp), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

/-- **Round-by-round knowledge soundness of a round**, at error `d / |F|` for its one challenge,
for every codec, when the family is consistent and sound and the prover state is a subsingleton.
The relation at both ends is the relation of the stage, with the prover state, and the extractor is
that of `roundKnowledgeStateFunction`. -/
theorem round_rbrKnowledgeSoundness [Fintype F] {n : ℕ} (hk : k < n) (H : Φ.Consistent n)
    (S : Φ.Sound n) :
    (Choreo.oracleVerifier (Φ.round C k)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ Φ.rel (k + 1)) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel k)
      ⟨Choreo.uniformDraw C.roundProtocolSpec⟩
      (fun _ => (((d : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨Φ.roundKnowledgeStateFunction C k, Φ.roundKnowledgeStateFunction_locallyBounded C k hk H S⟩

omit [Finite F] [Subsingleton W] [SampleableType F] in
/-- The loop of no rounds is knowledge sound at error `0`: the claim and the prover state pass on
unchanged. -/
theorem rounds_zero_rbrKnowledgeSoundness :
    (Choreo.oracleVerifier (Φ.rounds C 0)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ Φ.rel 0) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel 0)
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec 0)⟩ (fun _ => 0) := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _ fun x => ?_
  refine .ofTree <| .done id fun w hacc => ?_
  exact ((Choreo.oracleVerifier_validAcceptance_iff _ x.1 x.2 _ _).mp hacc).2

omit [Finite F] [Subsingleton W] in
/-- **The knowledge state function of the loop of no rounds**: the identity. The claim and the
prover state pass on unchanged, so the extractor returns the output state as the input state. -/
def roundsZeroKnowledgeStateFunction :
    (Choreo.oracleVerifier (Φ.rounds C 0)).KnowledgeStateFunction (W := fun _ _ => W)
      (fun c (w : W) => (c, w) ∈ Φ.rel 0) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel 0) :=
  RBRKnowledgeCert.toKnowledgeStateFunction
    (draw := ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec 0)⟩) (ε := fun _ => 0) _ _
    fun x => .ofTree <| .done id fun _ hacc =>
      ((Choreo.oracleVerifier_validAcceptance_iff _ x.1 x.2 _ _).mp hacc).2

omit [Finite F] [Subsingleton W] in
/-- **The loop of no rounds has a state function that is locally bounded at error `0`.** -/
theorem roundsZeroKnowledgeStateFunction_locallyBounded :
    (Φ.roundsZeroKnowledgeStateFunction C).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec 0)⟩ (fun _ => 0) := by
  erw [Choreo.uniformDraw_repeatDownProtocolSpec (fun _ => C.roundProtocolSpec) 0
    OracleProtocolSpec.done]
  intro _ _ _ pathPrefix
  cases pathPrefix

omit [Finite F] [Subsingleton W] in
/-- **The knowledge state function of the loop**: that of the first round followed by that of the
rest of the loop (`Choreo.repeatDownKnowledgeStateFunction`), and the identity at the end
(`roundsZeroKnowledgeStateFunction`). Its extractor returns the output state as the input state
(`roundsKnowledgeStateFunction_extractAlong`). -/
def roundsKnowledgeStateFunction (n : ℕ) :
    (Choreo.oracleVerifier (Φ.rounds C n)).KnowledgeStateFunction (W := fun _ _ => W)
      (fun c (w : W) => (c, w) ∈ Φ.rel n) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel 0) :=
  Choreo.repeatDownKnowledgeStateFunction (T := fun k => F × Stmt k) (B := fun _ => In)
    (W := fun _ => W) (p := fun _ => C.roundProtocolSpec) (Wit := fun _ => W) n
    (fun k => Φ.round C k) (Φ.rounds C 0) (fun k c w => (c, w) ∈ Φ.rel k)
    (fun k => Φ.roundKnowledgeStateFunction C k) (Φ.roundsZeroKnowledgeStateFunction C)

omit [Finite F] [Subsingleton W] in
/-- **The extractor of the loop keeps the prover state.** Along every transcript, the knowledge
state function of the loop extracts the output state `w` as the input state `w`. -/
theorem roundsKnowledgeStateFunction_extractAlong (n : ℕ) (stmt : (F × Stmt n) × In.Data)
    (tr : OracleTranscript (C.sumcheckProtocolSpec n)) (w : W) :
    (Φ.roundsKnowledgeStateFunction C n).extractAlong stmt tr w = some w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, r, tail⟩ := tr
    let head : OracleTranscript C.roundProtocolSpec := ⟨m, r, ⟨⟩⟩
    change (Choreo.bindKnowledgeStateFunction (Φ.round C n) (Φ.rounds C n)
      (Φ.roundKnowledgeStateFunction C n) (Φ.roundsKnowledgeStateFunction C n)).extractAlong
        stmt (Generic.Transcript.append C.roundProtocolSpec (fun _ => C.sumcheckProtocolSpec n)
          head tail) w = some w
    rw [Choreo.bindKnowledgeStateFunction_extractAlong, ih, Option.bind_some,
      roundKnowledgeStateFunction_extractAlong]

/-- **The knowledge state function of the loop is locally bounded** with the error
`C.sumcheckRbrError n`, which is at most `d / |F|` at every challenge
(`Codec.sumcheckRbrError_le`) and sums to at most `n * d / |F|` along every path
(`Codec.sum_challengeNodesOn_sumcheckRbrError_le`). It needs the family to be consistent and sound
and the prover state to be a subsingleton. -/
theorem roundsKnowledgeStateFunction_locallyBounded [Fintype F] (n : ℕ) (H : Φ.Consistent n)
    (S : Φ.Sound n) :
    (Φ.roundsKnowledgeStateFunction C n).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) := by
  exact Choreo.locallyBoundedOfNodes_repeatDownKnowledgeStateFunction_uniform
    (T := fun k => F × Stmt k) (B := fun _ => In) (W := fun _ => W)
    (p := fun _ => C.roundProtocolSpec) (Wit := fun _ => W) n
    (fun k => Φ.round C k) (Φ.rounds C 0) (fun k c w => (c, w) ∈ Φ.rel k) _
    (fun k => Φ.roundKnowledgeStateFunction_locallyBounded C k k.isLt H S)
    (Φ.roundsZeroKnowledgeStateFunction_locallyBounded C)

/-- **Round-by-round knowledge soundness of the loop**, with the error `C.sumcheckRbrError n`,
which is at most `d / |F|` at every challenge (`Codec.sumcheckRbrError_le`) and sums to at most
`n * d / |F|` along every path (`Codec.sum_challengeNodesOn_sumcheckRbrError_le`). It needs the
family to be consistent and sound and the prover state to be a subsingleton. The extractor is
the one in `roundsKnowledgeStateFunction_locallyBounded`. -/
theorem rounds_rbrKnowledgeSoundness [Fintype F] (n : ℕ) (H : Φ.Consistent n)
    (S : Φ.Sound n) :
    (Choreo.oracleVerifier (Φ.rounds C n)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ Φ.rel n) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel 0)
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) :=
  (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨Φ.roundsKnowledgeStateFunction C n, Φ.roundsKnowledgeStateFunction_locallyBounded C n H S⟩

end Soundness

end InvariantFamily

/-! ### The literal coefficient wire -/

namespace Codec

variable {F : Type} [CommSemiring F] [DecidableEq F] {d : ℕ}

/-- **The codec that sends the coefficients**: the prover sends the `d + 1` coefficients of the
round polynomial, low degree first, and the verifier reads them back with `Message.ofFn`. The
decoder ignores the rule and the claim. It is reducible, so that its message type unfolds to
`Fin (d + 1) → F`. -/
abbrev coeffs : Codec F d where
  Msg := Fin (d + 1) → F
  encode g := fun j => g.val.coeff j
  decode _ _ msg := Message.ofFn msg

/-- **The literal wire round-trips every message**: reading back the coefficients of `g` gives
`g` (`Message.ofFn_coeff`), whatever the rule and the claim. -/
theorem coeffs_decode_encode {m : ℕ} (ρ : Rule F m) (t : F) (g : Message F d) :
    (coeffs : Codec F d).decode ρ t ((coeffs : Codec F d).encode g) = g := by
  exact Message.ofFn_coeff g

/-- **The literal wire is lawful for every rule.** -/
theorem coeffs_lawful {m : ℕ} (ρ : Rule F m) : (coeffs : Codec F d).Lawful ρ := by
  exact fun g => coeffs_decode_encode ρ _ g

/-- **Every wire message is the coefficients of what it decodes to**: the coefficients of
`Message.ofFn c` up to `X ^ d` are `c`. -/
theorem coeffs_encode_decode {m : ℕ} (ρ : Rule F m) (t : F) (c : Fin (d + 1) → F) :
    (coeffs : Codec F d).encode ((coeffs : Codec F d).decode ρ t c) = c := by
  exact funext (Message.coeff_ofFn_fin c)

/-- **The value of a decoded message** at `x` is `∑ j, c j * x ^ j` (`evaluate_ofFn`). -/
theorem evaluate_coeffs_decode {m : ℕ} (ρ : Rule F m) (t : F) (c : Fin (d + 1) → F) (x : F) :
    evaluate F d ((coeffs : Codec F d).decode ρ t c) x = ∑ j, c j * x ^ (j : ℕ) := by
  exact Impl.Representation.evaluate_ofFn c x

/-- **A computable polynomial of degree at most `d` travels whole**: the message that decodes
from its coefficients has it as its polynomial (`Message.val_ofFn_coeff`). -/
theorem coeffs_decode_val {m : ℕ} (ρ : Rule F m) (t : F) (p : CompPoly.CPolynomial F)
    (hp : p.degree ≤ d) :
    ((coeffs : Codec F d).decode ρ t fun j : Fin (d + 1) => p.coeff j).val = p := by
  exact Message.val_ofFn_coeff p hp

end Codec

/-! ### The literal message step -/

namespace InvariantFamily

/-- **Completeness of the literal message step, for every family.** The prover sends the
coefficients of the honest polynomial, and the verifier records them. The relation between the
message and the challenge holds, for every input in the stage relation. The decoder recovers the
honest polynomial independently of the claim, so the family need not be consistent
(`Codec.coeffs_decode_encode`). Unlike `sendMsg_perfectlyComplete`, it holds without consistency of
the family and serves only the literal wire. -/
theorem sendMsg_coeffs_perfectlyComplete {R : Type} [CommSemiring R] [DecidableEq R]
    {Stmt : ℕ → Type} {In : OracleBundle} {W : Type} {d : ℕ}
    (A : InvariantFamily R Stmt In W d) (k : ℕ) :
    Choreo.PerfectlyComplete (A.sendMsg Codec.coeffs k)
      (A.rel (k + 1)) (A.relMid Codec.coeffs k) := by
  unfold sendMsg
  dsimp only
  apply Choreo.sendChecked_perfectlyComplete
  rintro ⟨t, x⟩ o w h
  exact ⟨rfl, h, Codec.coeffs_decode_encode _ _ _⟩

end InvariantFamily

/-! ### Transport along the wire -/

namespace InvariantFamily

section Transport

variable {F : Type} [CommSemiring F] [DecidableEq F] {Stmt : ℕ → Type} {In : OracleBundle}
  {W : Type} {d : ℕ} (Φ : InvariantFamily F Stmt In W d) (C : Codec F d) (k : ℕ)

/-- **The round with a codec accepts exactly what the round with the literal wire accepts on the
decoded message.** On the input `(s, o)`, the wire message `m'` and the rest of the transcript
`tr`, the verifier of `Φ.round C k` accepts an output in `L` exactly when the verifier of
`Φ.round Codec.coeffs k` accepts it on the coefficients of the polynomial that the verifier reads
from `m'` (`Φ.decoded C k (s, m')`), followed by `tr`. It needs no hypothesis on the codec: the
check and the next claim read the decoded polynomial and nothing else. -/
theorem validAcceptance_round_decode (s : F × Stmt (k + 1)) (o : In.Data) (m' : C.Msg)
    (tr : OracleTranscript (OracleProtocolSpec.challenge F OracleProtocolSpec.done))
    (L : Set (OracleVerifier.Output (F × Stmt k) In)) :
    (Choreo.oracleVerifier (Φ.round C k)).validAcceptance (s, o) ⟨m', tr⟩ L ↔
      (Choreo.oracleVerifier (Φ.round Codec.coeffs k)).validAcceptance (s, o)
        ⟨Codec.coeffs.encode (Φ.decoded C k (s, m')), tr⟩ L := by
  obtain ⟨r, ⟨⟩⟩ := tr
  rw [Choreo.oracleVerifier_validAcceptance_iff, Choreo.oracleVerifier_validAcceptance_iff]
  have heval (D : Codec F d) (m : D.Msg) :
      (Φ.round D k s).eval o ⟨m, r, ⟨⟩⟩ =
        ([⟨"sendChecked", true⟩, ⟨"sampleChallenge", Φ.passes D k (s, m)⟩],
          Φ.advance D k (s, m) r, o) := rfl
  rw [heval, heval]
  have hdecode : Φ.decoded Codec.coeffs k (s, Codec.coeffs.encode (Φ.decoded C k (s, m'))) =
      Φ.decoded C k (s, m') := Codec.coeffs_decode_encode _ _ _
  simp only [passes, advance, hdecode]

variable {Wit WitOut : Type} {relIn : (F × Stmt (k + 1)) × In.Data → Wit → Prop}
  {relOut : OracleVerifier.Output (F × Stmt k) In → WitOut → Prop}

/-- **A knowledge state function of the round with the literal wire, read through a codec.** Let
`G` be a knowledge state function of the verifier of `Φ.round Codec.coeffs k`, between any
relations. Below the wire message `m'`, the result is `G` below the coefficients of the polynomial
that `Φ.decoded C k` reads from `m'`. It is `Interactive.KnowledgeStateFunction.decodeFirst` with
the decoder `m' ↦ Codec.coeffs.encode (Φ.decoded C k (s, m'))`, and it needs no hypothesis on the
codec (`validAcceptance_round_decode`). -/
def roundTransportKnowledgeStateFunction
    (G : (Choreo.oracleVerifier (Φ.round Codec.coeffs k)).KnowledgeStateFunction
      (W := fun _ _ => WitOut) relIn (fun _ _ => relOut)) :
    (Choreo.oracleVerifier (Φ.round C k)).KnowledgeStateFunction
      (W := fun _ _ => WitOut) relIn (fun _ _ => relOut) :=
  Interactive.KnowledgeStateFunction.decodeFirst G
    (fun stmt m' => Codec.coeffs.encode (Φ.decoded C k (stmt.1, m')))
    (fun stmt m' tr _ h => (Φ.validAcceptance_round_decode C k stmt.1 stmt.2 m' tr _).mp h)

/-- **The transported extractor is the original extractor on the decoded transcript.** Along the
wire message `m'` followed by `tr`, the transported knowledge state function extracts what `G`
extracts along the coefficients of `Φ.decoded C k (stmt.1, m')` followed by `tr`
(`Interactive.KnowledgeStateFunction.extractAlong_decodeFirst`). -/
theorem roundTransportKnowledgeStateFunction_extractAlong
    (G : (Choreo.oracleVerifier (Φ.round Codec.coeffs k)).KnowledgeStateFunction
      (W := fun _ _ => WitOut) relIn (fun _ _ => relOut))
    (stmt : (F × Stmt (k + 1)) × In.Data) (m' : C.Msg)
    (tr : OracleTranscript (OracleProtocolSpec.challenge F OracleProtocolSpec.done))
    (w : WitOut) :
    (Φ.roundTransportKnowledgeStateFunction C k G).extractAlong stmt ⟨m', tr⟩ w =
      G.extractAlong stmt ⟨Codec.coeffs.encode (Φ.decoded C k (stmt.1, m')), tr⟩ w := by
  exact G.extractAlong_decodeFirst
    (fun stmt m' => Codec.coeffs.encode (Φ.decoded C k (stmt.1, m'))) _ stmt m' tr w

section Bounded

variable [SampleableType F]

/-- **The transported state function keeps the local bound.** If `G` is locally bounded at the
error `e` for every challenge, with the uniform draw of the round with the literal wire, then the
transported state function is locally bounded at the same error with the uniform draw of the round
with the codec `C`. The error does not change, since the codec changes only the message
(`Interactive.KnowledgeStateFunction.BoundedAt.decodeFirst`). -/
theorem roundTransportKnowledgeStateFunction_locallyBounded {e : ℝ≥0∞}
    (G : (Choreo.oracleVerifier (Φ.round Codec.coeffs k)).KnowledgeStateFunction
      (W := fun _ _ => WitOut) relIn (fun _ _ => relOut))
    (hG : G.LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw (Codec.coeffs : Codec F d).roundProtocolSpec⟩ (fun _ => e)) :
    (Φ.roundTransportKnowledgeStateFunction C k G).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw C.roundProtocolSpec⟩ (fun _ => e) := by
  intro stmt
  refine KnowledgeStateFunction.BoundedAt.decodeFirst (F := G)
    (dec := fun stmt m' => Codec.coeffs.encode (Φ.decoded C k (stmt.1, m')))
    (stmt := stmt) _ fun m' => ?_
  exact (hG stmt).child (Codec.coeffs.encode (Φ.decoded C k (stmt.1, m')))

/-- **Transport of round-by-round knowledge soundness along the wire.** If the round with the
literal wire is knowledge sound between any relations at the error `e` for its challenge, then the
round with every codec `C` is knowledge sound between the same relations at the same error, with
the extractor of `roundTransportKnowledgeStateFunction`. It needs no hypothesis on the codec, on
the family or on the prover state. -/
theorem round_rbrKnowledgeSoundness_transport {e : ℝ≥0∞}
    (h : (Choreo.oracleVerifier (Φ.round Codec.coeffs k)).rbrKnowledgeSoundnessOfNodes
      relIn (fun _ _ => relOut)
      ⟨Choreo.uniformDraw (Codec.coeffs : Codec F d).roundProtocolSpec⟩ (fun _ => e)) :
    (Choreo.oracleVerifier (Φ.round C k)).rbrKnowledgeSoundnessOfNodes
      relIn (fun _ _ => relOut) ⟨Choreo.uniformDraw C.roundProtocolSpec⟩ (fun _ => e) := by
  obtain ⟨G, hG⟩ := (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mp h
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨Φ.roundTransportKnowledgeStateFunction C k G,
      Φ.roundTransportKnowledgeStateFunction_locallyBounded C k G hG⟩

end Bounded

end Transport

end InvariantFamily

end Sumcheck
