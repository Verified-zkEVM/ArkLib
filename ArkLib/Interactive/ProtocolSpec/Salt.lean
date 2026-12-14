/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec.Insert

/-!
# Salting a protocol

A salted protocol lets the prover send a salt right before each challenge. `p.salt S` is the
protocol spec `p` with a prover message of type `S c` before each challenge node `c`, and with the
same challenge types. It is the instance of `ProtocolSpec.insertMessages` whose challenge types are
those of `p` (`ArkLib.Interactive.ProtocolSpec.Insert`). A node with `S c = PUnit` gets no salt in
effect: the inserted message has one value.

The salt enters the path before the challenge, and the Fiat–Shamir transform keys a challenge by
the input statement and its challenge node (`keyedChallengeSpec`). Two runs that differ only in a
salt query different keys (`ChallengeNode.ne_of_salt_ne`). A changed salt gives a different key,
and a cache miss at that key gives a fresh uniform draw.

The state-restoration game of `ArkLib.Interactive.Security.StateRestoration.Game` has no salt of
its own. Running it on `p.salt S` gives a tree variant of the salted state-restoration game of
[ChiesaYogev2024, v1.2, §13.2], in which the prover chooses each salt as a message. On the
alternating tree of the book's protocol, encoding each salt as the prover message right before its
challenge turns the book's prefix keys, which include the salts, into the keys of this game. The
book's game also fixes the salt length and the round schedule, and its knowledge notion
(Definition 13.2.3) asks for one time-bounded extractor for all salt sizes. The results for
salted protocols in this library are stated for the tree game and not for the book's game, and
their extractors have no time bound. `docs/kb/papers/ChiesaYogev2024.md` compares the two games.

The verifier of the salted protocol ignores the salts: `V.ignoreSalt S` runs `V` on the transcript
without them (`Transcript.unsalt`).

## Main definitions

* `ProtocolSpec.salt p S`: the salted protocol spec.
* `ChallengeNode.unsalt`, `Path.unsalt`, `Transcript.unsalt`: the node, path and transcript of `p`
  that a node, path or transcript of the salted protocol comes from.
* `ChallengeNode.salt`: the salt sent right before a challenge node.
* `Verifier.ignoreSalt V S`: the verifier of the salted protocol that runs `V` on the transcript
  without salts.

## Main statements

* `ChallengeNode.ne_of_salt_ne`: two challenge nodes with the same unsalted node and different
  salts are different.
* `ChallengeNode.challengeSpec_salt`: the challenge at a salted node has the type of the
  challenge at its unsalted node.
* `Verifier.ignoreSalt_verify`: `V.ignoreSalt S` runs `V` on the transcript without salts.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- **The salted protocol spec.** Before each challenge node `c` of `p`, the prover sends a salt of
type `S c`. The challenge types are those of `p`. -/
abbrev ProtocolSpec.salt (p : ProtocolSpec) (S : ChallengeNode plainRoles p → Type) :
    ProtocolSpec :=
  p.insertMessages S (challengeSpec plainRoles p)

variable {p : ProtocolSpec} {S : ChallengeNode plainRoles p → Type}

namespace ChallengeNode

/-- The challenge node of `p` that a challenge node of `p.salt S` comes from. -/
abbrev unsalt (c : ChallengeNode plainRoles (p.salt S)) : ChallengeNode plainRoles p :=
  c.original

/-- The salt that the prover sends right before the challenge node `c`. -/
abbrev salt (c : ChallengeNode plainRoles (p.salt S)) : S c.unsalt :=
  c.inserted

/-- **Different salts give different challenge nodes.** Two challenge nodes of `p.salt S` with the
same unsalted node and different salts are different. In the Fiat–Shamir transform they are two
different keys of the random oracle. -/
theorem ne_of_salt_ne {c₁ c₂ : ChallengeNode plainRoles (p.salt S)} (h : c₁.unsalt = c₂.unsalt)
    (hs : cast (congrArg S h) c₁.salt ≠ c₂.salt) : c₁ ≠ c₂ :=
  ne_of_inserted_ne h hs

/-- The challenge at a node `c` of `p.salt S` has the type of the challenge at `c.unsalt`. -/
theorem challengeSpec_salt (c : ChallengeNode plainRoles (p.salt S)) :
    challengeSpec plainRoles (p.salt S) c = challengeSpec plainRoles p c.unsalt :=
  challengeSpec_insertMessages c

end ChallengeNode

/-- The path of `p` that a path of `p.salt S` follows: the same prover messages without the
salts. -/
abbrev Path.unsalt (path : Path (p.salt S)) : Path p :=
  Path.original path

/-- The transcript of `p` that a transcript of `p.salt S` gives: the same messages and challenges
without the salts. -/
abbrev Transcript.unsalt (tr : Transcript (p.salt S)) : Transcript p :=
  Transcript.original (fun _ x => x) tr

/-- **The verifier that ignores the salts.** It runs `V` on the transcript without salts. It is
`V.ofInserted` with the identity on challenges and the check that always passes, which
`Verifier.ignoreSalt_verify` removes. -/
def Verifier.ignoreSalt {ι : Type} {ambient : OracleSpec.{0, 0} ι} {StmtIn StmtOut : Type}
    (V : Verifier ambient p StmtIn StmtOut) (S : ChallengeNode plainRoles p → Type) :
    Verifier ambient (p.salt S) StmtIn StmtOut :=
  V.ofInserted (fun _ x => x) fun _ _ => true

/-- `V.ignoreSalt S` runs `V` on the transcript without salts. -/
@[simp]
theorem Verifier.ignoreSalt_verify {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {StmtIn StmtOut : Type} (V : Verifier ambient p StmtIn StmtOut) (stmt : StmtIn)
    (tr : Transcript (p.salt S)) :
    (V.ignoreSalt S).verify stmt tr = V.verify stmt (Transcript.unsalt tr) := by
  simp only [Verifier.ignoreSalt, Verifier.ofInserted, Transcript.checkGates_true, ite_true]

end Interactive
