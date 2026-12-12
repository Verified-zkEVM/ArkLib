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
at a node `c`, the prover sends a nonce. The verifier's answer carries a proof-of-work word of
`b c` bits next to the challenge, and the verifier rejects unless that word is zero. In the
Fiat–Shamir transform each new nonce gives a new random-oracle key, and a cache miss at that key
gives a fresh uniform answer. A fresh answer has a zero word with probability `(2 ^ b c)⁻¹`. An
honest prover with enough unused nonces expects to try about `2 ^ b c` of them. A prover can run
out of nonces: with `Nonce c = PUnit` and `b c > 0` there is one key, and when its answer has a
nonzero word every retry returns the same answer. A cheating prover can only use answers whose
word is zero. This multiplies its round-by-round error at `c` by `(2 ^ b c)⁻¹`. A repeated query
to a cached key returns the cached answer and gives the prover nothing new.

`p.withGrinding b Nonce` is the protocol spec `p` with a prover message of type `Nonce c` before
each challenge node `c`, and with the challenge `PowWord (b c) × C` in place of the challenge
`C` of `p`. It is the instance of `ProtocolSpec.insertMessages`
(`ArkLib.Interactive.ProtocolSpec.Insert`) that inserts the nonces and extends the challenges by
the words. A node with `b c = 0` has a word with one value, which always passes. With
`Nonce c = PUnit` as well, the node keeps its original behavior: grinding is off there.

The verifier `V.withGrinding b Nonce` rejects unless every word is zero, and then runs `V` on the
transcript without the nonces and words (`Transcript.dropGrinding`). It is a device for the
security analysis. In an interactive run the verifier draws each word uniformly, and an honest
prover cannot choose it. Each fresh draw is zero with probability `(2 ^ b c)⁻¹`. For a fixed
schedule of challenge nodes the words are independent uniform draws, and every check passes with
probability `(2 ^ ∑ c, b c)⁻¹`, where `c` ranges over that schedule. When later nodes depend on
earlier challenges, only the probability of each fresh draw is stated here. The Fiat–Shamir
transform of this verifier is the argument with grinding: there the prover chooses a nonce,
queries the random oracle, and tries another nonce when the word is not zero.

## Main definitions

* `PowWord bits`: the proof-of-work word of `bits` bits, a number below `2 ^ bits`.
* `ProtocolSpec.withGrinding p b Nonce`: the protocol spec with grinding.
* `ChallengeNode.nonce`: the nonce sent right before a challenge node.
* `Transcript.dropGrinding`: the transcript of `p` without the nonces and words.
* `Transcript.PowPasses`: every proof-of-work word of a transcript is zero.
* `Verifier.withGrinding V b Nonce`: the verifier that checks the words and runs `V` on the
  transcript without grinding.

## Main statements

* `ChallengeNode.challengeSpec_withGrinding`: the challenge at a node `c` is a word of
  `b c.original` bits and a challenge of `p` at `c.original`.
* `Verifier.withGrinding_verify`: `V.withGrinding b Nonce` rejects unless every word is zero, and
  otherwise runs `V` on the transcript without grinding.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
  for the Fiat–Shamir transform and the state-restoration game
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- The proof-of-work word of a challenge with `bits` bits of grinding: a number below
`2 ^ bits`. The word passes when it is zero. With `bits = 0` the word has one value and always
passes. -/
abbrev PowWord (bits : ℕ) : Type := Fin (2 ^ bits)

/-- **The protocol spec with grinding.** Before each challenge node `c` of `p`, the prover sends a
nonce of type `Nonce c`. The verifier then sends a proof-of-work word of `b c` bits together with
the challenge of `p` at `c`. -/
abbrev ProtocolSpec.withGrinding (p : ProtocolSpec) (b : ChallengeNode plainRoles p → ℕ)
    (Nonce : ChallengeNode plainRoles p → Type) : ProtocolSpec :=
  p.insertMessages Nonce fun c => PowWord (b c) × challengeSpec plainRoles p c

variable {p : ProtocolSpec} {b : ChallengeNode plainRoles p → ℕ}
  {Nonce : ChallengeNode plainRoles p → Type}

namespace ChallengeNode

/-- The nonce that the prover sends right before the challenge node `c`. -/
abbrev nonce (c : ChallengeNode plainRoles (p.withGrinding b Nonce)) : Nonce c.original :=
  c.inserted

/-- The challenge at a node `c` of `p.withGrinding b Nonce` is a proof-of-work word of
`b c.original` bits and a challenge of `p` at `c.original`. -/
theorem challengeSpec_withGrinding (c : ChallengeNode plainRoles (p.withGrinding b Nonce)) :
    challengeSpec plainRoles (p.withGrinding b Nonce) c =
      (PowWord (b c.original) × challengeSpec plainRoles p c.original) :=
  challengeSpec_insertMessages c

end ChallengeNode

/-- The transcript of `p` inside a transcript with grinding: the same messages and challenges,
without the nonces and the proof-of-work words. -/
abbrev Transcript.dropGrinding (tr : Transcript (p.withGrinding b Nonce)) : Transcript p :=
  Transcript.original (fun _ x => x.2) tr

/-- Every proof-of-work word of a transcript with grinding is zero. -/
abbrev Transcript.PowPasses (tr : Transcript (p.withGrinding b Nonce)) : Prop :=
  Transcript.Gates (fun _ x => x.1 = 0) tr

/-- **The verifier with grinding.** It rejects unless every proof-of-work word is zero, and
otherwise runs `V` on the transcript without the nonces and words. -/
def Verifier.withGrinding {ι : Type} {ambient : OracleSpec.{0, 0} ι} {StmtIn StmtOut : Type}
    (V : Verifier ambient p StmtIn StmtOut) (b : ChallengeNode plainRoles p → ℕ)
    (Nonce : ChallengeNode plainRoles p → Type) :
    Verifier ambient (p.withGrinding b Nonce) StmtIn StmtOut :=
  V.ofInserted (fun _ x => x.2) fun _ x => decide (x.1 = 0)

/-- `V.withGrinding b Nonce` rejects unless every proof-of-work word is zero, and otherwise runs
`V` on the transcript without grinding. -/
theorem Verifier.withGrinding_verify {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {StmtIn StmtOut : Type} (V : Verifier ambient p StmtIn StmtOut) (stmt : StmtIn)
    (tr : Transcript (p.withGrinding b Nonce)) :
    (V.withGrinding b Nonce).verify stmt tr =
      if Transcript.checkGates (fun _ x => decide (x.1 = 0)) tr then
        V.verify stmt (Transcript.dropGrinding tr)
      else failure :=
  rfl

end Interactive
