/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec.Insert

/-!
# Grinding as a protocol transformation

Grinding is the proof-of-work step of a Fiat–Shamir transcript. Before the verifier's challenge
at a node `c`, the prover sends a nonce. The verifier's answer carries a proof-of-work word next
to the challenge, and the verifier rejects unless the word passes a test. A grinding check
`g c : GrindingCheck` fixes the type of the word (`(g c).Word`) and the test (`(g c).pass`).
Deployed systems differ in both:

* The word is a number below `2 ^ bits` and passes when it is zero (`GrindingCheck.powWord`). A
  uniform word passes with probability `(2 ^ bits)⁻¹`.
* The word is a 64-bit hash output and passes when it is below a threshold `t`
  (`GrindingCheck.threshold`, as in spongefish). A uniform word passes with probability
  `t / 2 ^ 64`, and the number of bits may be fractional.
* The word is a field element and passes when its residue modulo `2 ^ bits` is zero, as in
  Plonky3. A uniform word passes with probability close to `(2 ^ bits)⁻¹`, but not equal to it.

In the Fiat–Shamir transform each new nonce gives a new random-oracle key, and a cache miss at
that key gives a fresh uniform answer. A fresh answer passes with probability
`Pr[(g c).pass w]` for a uniform word `w`. An honest prover with enough unused nonces expects to
try about `1 / Pr[(g c).pass w]` of them. A prover can run out of nonces: with `Nonce c = PUnit`
there is one key, and when its answer fails the test every retry returns the same answer. A
cheating prover can only use answers whose word passes. This multiplies its round-by-round error
at `c` by the pass probability. A repeated query to a cached key returns the cached answer and
gives the prover nothing new.

`p.withGrinding g Nonce` is the protocol spec `p` with a prover message of type `Nonce c` before
each challenge node `c`, and with the challenge `(g c).Word × C` in place of the challenge `C` of
`p`. It is the instance of `ProtocolSpec.insertMessages` (`ArkLib.Interactive.ProtocolSpec.Insert`)
that inserts the nonces and extends the challenges by the words. The check `GrindingCheck.off` has
one word, which always passes. With `Nonce c = PUnit` as well, the node keeps its original
behavior: grinding is off there.

The verifier `V.withGrinding g Nonce` rejects unless every word passes its test, and then runs
`V` on the transcript without the nonces and words (`Transcript.dropGrinding`). It is a device
for the security analysis. In an interactive run the verifier draws each word uniformly, and an
honest prover cannot choose it. For a fixed schedule of challenge nodes the words are independent
uniform draws, and every check passes with the product of the pass probabilities over that
schedule. When later nodes depend on earlier challenges, only the probability of each fresh draw
is stated here. The Fiat–Shamir transform of this verifier is the argument with grinding: there
the prover chooses a nonce, queries the random oracle, and tries another nonce when the word
fails the test.

## Main definitions

* `GrindingCheck`: the type of a proof-of-work word, its uniform sampler, and its pass test.
* `PowWord bits`: the proof-of-work word of `bits` bits, a number below `2 ^ bits`.
* `GrindingCheck.powWord bits`: the word of `bits` bits that passes when it is zero.
* `GrindingCheck.threshold N t`: the word below `N` that passes when it is below `t`.
* `GrindingCheck.off`: the word with one value, which always passes.
* `ProtocolSpec.withGrinding p g Nonce`: the protocol spec with grinding.
* `ChallengeNode.nonce`: the nonce sent right before a challenge node.
* `Transcript.dropGrinding`: the transcript of `p` without the nonces and words.
* `Transcript.GrindPasses`: every proof-of-work word of a transcript passes its test.
* `Verifier.withGrinding V g Nonce`: the verifier that checks the words and runs `V` on the
  transcript without grinding.

## Main statements

* `ChallengeNode.challengeSpec_withGrinding`: the challenge at a node `c` is a word of
  `g c.original` and a challenge of `p` at `c.original`.
* `Verifier.withGrinding_verify`: `V.withGrinding g Nonce` rejects unless every word passes its
  test, and otherwise runs `V` on the transcript without grinding.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
  for the Fiat–Shamir transform and the state-restoration game
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- **A proof-of-work check.** The random oracle returns a word of type `Word` next to each
challenge, drawn by the uniform sampler `sampleable`, and the verifier accepts the word when
`pass` returns `true`. The pass probability of a uniform word is the factor by which grinding
scales a round-by-round error. -/
structure GrindingCheck where
  /-- The type of the proof-of-work word. -/
  Word : Type
  /-- The uniform sampler of words. Its existence makes `Word` finite and nonempty. -/
  [sampleable : SampleableType Word]
  /-- The test that the verifier applies to the word. -/
  pass : Word → Bool

attribute [instance] GrindingCheck.sampleable

/-- The proof-of-work word of a challenge with `bits` bits of grinding: a number below
`2 ^ bits`. -/
abbrev PowWord (bits : ℕ) : Type := Fin (2 ^ bits)

namespace GrindingCheck

/-- The check with `bits` bits: the word is a number below `2 ^ bits`, and it passes when it is
zero. A uniform word passes with probability `(2 ^ bits)⁻¹`. With `bits = 0` the word has one
value and always passes. -/
abbrev powWord (bits : ℕ) : GrindingCheck where
  Word := PowWord bits
  pass w := decide (w = 0)

/-- The threshold check: the word is a number below `N`, and it passes when it is below `t`. A
uniform word passes with probability `t / N` when `t ≤ N`. With `N = 2 ^ 64` this is the check of
spongefish, where `t` need not be a power of two. -/
abbrev threshold (N t : ℕ) [NeZero N] : GrindingCheck where
  Word := Fin N
  pass w := decide (w.val < t)

/-- The check that is off: the word has one value, and it always passes. -/
abbrev off : GrindingCheck where
  Word := PUnit
  pass _ := true

end GrindingCheck

/-- **The protocol spec with grinding.** Before each challenge node `c` of `p`, the prover sends a
nonce of type `Nonce c`. The verifier then sends a proof-of-work word of type `(g c).Word`
together with the challenge of `p` at `c`. -/
abbrev ProtocolSpec.withGrinding (p : ProtocolSpec)
    (g : ChallengeNode plainRoles p → GrindingCheck) (Nonce : ChallengeNode plainRoles p → Type) :
    ProtocolSpec :=
  p.insertMessages Nonce fun c => (g c).Word × challengeSpec plainRoles p c

variable {p : ProtocolSpec} {g : ChallengeNode plainRoles p → GrindingCheck}
  {Nonce : ChallengeNode plainRoles p → Type}

namespace ChallengeNode

/-- The nonce that the prover sends right before the challenge node `c`. -/
abbrev nonce (c : ChallengeNode plainRoles (p.withGrinding g Nonce)) : Nonce c.original :=
  c.inserted

/-- The challenge at a node `c` of `p.withGrinding g Nonce` is a proof-of-work word of
`g c.original` and a challenge of `p` at `c.original`. -/
theorem challengeSpec_withGrinding (c : ChallengeNode plainRoles (p.withGrinding g Nonce)) :
    challengeSpec plainRoles (p.withGrinding g Nonce) c =
      ((g c.original).Word × challengeSpec plainRoles p c.original) :=
  challengeSpec_insertMessages c

end ChallengeNode

/-- The transcript of `p` inside a transcript with grinding: the same messages and challenges,
without the nonces and the proof-of-work words. -/
abbrev Transcript.dropGrinding (tr : Transcript (p.withGrinding g Nonce)) : Transcript p :=
  Transcript.original (fun _ x => x.2) tr

/-- Every proof-of-work word of a transcript with grinding passes the test of its node. -/
abbrev Transcript.GrindPasses (tr : Transcript (p.withGrinding g Nonce)) : Prop :=
  Transcript.Gates (fun c x => (g c).pass x.1 = true) tr

/-- **The verifier with grinding.** It rejects unless every proof-of-work word passes the test of
its node, and otherwise runs `V` on the transcript without the nonces and words. -/
def Verifier.withGrinding {ι : Type} {ambient : OracleSpec.{0, 0} ι} {StmtIn StmtOut : Type}
    (V : Verifier ambient p StmtIn StmtOut) (g : ChallengeNode plainRoles p → GrindingCheck)
    (Nonce : ChallengeNode plainRoles p → Type) :
    Verifier ambient (p.withGrinding g Nonce) StmtIn StmtOut :=
  V.ofInserted (fun _ x => x.2) fun c x => (g c).pass x.1

/-- `V.withGrinding g Nonce` rejects unless every proof-of-work word passes its test, and
otherwise runs `V` on the transcript without grinding. -/
theorem Verifier.withGrinding_verify {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {StmtIn StmtOut : Type} (V : Verifier ambient p StmtIn StmtOut) (stmt : StmtIn)
    (tr : Transcript (p.withGrinding g Nonce)) :
    (V.withGrinding g Nonce).verify stmt tr =
      if Transcript.checkGates (fun c x => (g c).pass x.1) tr then
        V.verify stmt (Transcript.dropGrinding tr)
      else failure :=
  rfl

end Interactive
