/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Schemes
public import ArkLib.Interactive.Oracle.AmbientVerifier

/-!
# Interactive commitments

The BCS transformation [BCS16] replaces each oracle message of an interactive oracle proof by a
commitment and answers the verifier's queries by openings. In the textbook case
[ChiesaYogev2024, Chapter 24] the commitment is one Merkle root. More generally, committing can
itself be a protocol. A commitment to a polynomial in a proof system based on proximity testing
sends a codeword as an oracle message, and it may continue with an out-of-domain challenge and its
answer. The functional commitments of [CGKY25] already have interactive openings.

An `InteractiveCommitment` covers these cases. Its *commit phase* is a protocol in which the prover
commits to one message. Its *opening protocol* proves a batch of claimed answers about the committed
message. Both may use public messages, challenges, oracle messages and a shared oracle `ambient`.
The commitment that the verifier holds is its view of the commit phase together with oracle access
to the oracle messages of the commit phase.

## Main definitions

* `InteractiveCommitment ambient X I`: an interactive commitment to messages of type `X` that can be
  opened at the queries of the oracle interface `I`.
* `InteractiveCommitment.ofFunctionalCommitment`: a functional commitment at fixed public
  parameters. Its commit phase is one public message.
* `InteractiveCommitment.id`: the identity commitment. The prover sends the message as an oracle
  message, and the verifier checks each claim by a query.
* `InteractiveCommitment.clear`: the prover sends the message in the clear, and the verifier
  computes each answer itself.
* `checkClaims`: check a batch of claimed answers against answers computed or queried one by one.
* `ProverStrategy.toOracle`: a prover of a plain protocol as a prover of the same protocol without
  oracle messages. It translates the opening prover of a functional commitment.

## Main statements

* `checkClaims_eq_batch_answer`: if the batch check accepts and every computed or queried answer is
  the answer of `x`, then the claimed answers are those of `x`.

## Implementation notes

The commit phase has no verifier decision of its own. A check on its transcript, such as the check
of an out-of-domain answer, belongs to the opening verifier, which reads the whole view.

The opening protocol spec depends on the *path* of the commit phase, which records only the public
messages, because a protocol spec never depends on a challenge. The opening verifier receives the
*view*, which also records the challenges.

A batch of claims is the primitive and a single claim is a batch of length one, so that an instance
can supply a batch opening that is cheaper than one opening per claim.

Public parameters are fixed outside the structure, and the structure states no security property.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- A prover of the plain protocol `q` as a prover of the same protocol without oracle messages. It
sends the same messages and has the same output. -/
def ProverStrategy.toOracle {ι : Type} {spec : OracleSpec ι} {ProverOut : Type} :
    (q : ProtocolSpec) → ProverStrategy spec q (fun _ => ProverOut) →
      OracleProverStrategy spec q.toOracle (fun _ => ProverOut)
  | .pure _, prover => prover
  | .liftBind (.message _) next, prover => do
    let ⟨x, rest⟩ ← (show OracleComp spec _ from prover)
    pure ⟨x, toOracle (next x) rest⟩
  | .liftBind (.challenge _) next, prover => do
    let respond ← (show OracleComp spec _ from prover)
    pure fun c => toOracle (next ⟨⟩) (respond c)

namespace BCS.General

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}

/-- An interactive commitment to messages of type `X` with openings at the queries of `I`. Both
phases are oracle protocols whose parties share the oracle `ambient`.

The commitment is the verifier's view of the commit phase together with oracle access to the
oracle messages of the commit phase. The structure contains the algorithms only. -/
structure InteractiveCommitment (ambient : OracleSpec.{0, 0} ι) (X : Type)
    (I : OracleInterface X) where
  /-- The protocol in which the prover commits to a message. -/
  commitProtocolSpec : OracleProtocolSpec
  /-- The private state that the honest prover keeps after the commit phase, for openings. -/
  Aux : OracleTranscript commitProtocolSpec → Type
  /-- The honest prover of the commit phase, for a given message. -/
  committer : X → OracleProverStrategy (unifSpec + ambient) commitProtocolSpec Aux
  /-- The protocol that proves a batch of claimed answers. It may depend on the public messages of
  the commit phase and on the claims. -/
  openProtocolSpec : Path commitProtocolSpec → Claim I → OracleProtocolSpec
  /-- The honest prover of the opening protocol. It knows the message, the full transcript of the
  commit phase and the state kept from it. -/
  openProver : X → (tr : OracleTranscript commitProtocolSpec) → Aux tr → (c : Claim I) →
    OracleProverStrategy (unifSpec + ambient)
      (openProtocolSpec (toView commitProtocolSpec tr).path c) (fun _ => PUnit)
  /-- The verifier of the opening protocol. It reads the view of the commit phase and the claims,
  and it queries the oracle messages of the commit phase as input oracles. It accepts with output
  `PUnit.unit` or rejects. -/
  openVerifier : (v : ViewTranscript commitProtocolSpec) → (c : Claim I) →
    AmbientOracleVerifier ambient (openProtocolSpec v.path c) PUnit PUnit
      (oracleMessageBundle commitProtocolSpec v.path) OracleBundle.empty

/-- Check a batch of claimed answers. For each claim in order, `answer` computes or queries the true
answer, and the check rejects at the first claim that differs. -/
def checkClaims {κ : Type} {spec : OracleSpec κ} [∀ q, DecidableEq (I.spec q)]
    (answer : (q : I.Query) → OracleComp spec (I.spec q)) :
    (queries : List I.Query) → I.batch.spec queries → OptionT (OracleComp spec) PUnit
  | [], _ => pure ⟨⟩
  | q :: rest, claimed => do
    let actual ← (liftM (answer q) : OptionT (OracleComp spec) (I.spec q))
    guard (actual = claimed ⟨0, Nat.succ_pos _⟩)
    checkClaims answer rest fun i => claimed i.succ

/-- **The batch check is sound.** Let every computed or queried answer be the answer of `x` when
the queries of `answer` are answered by `impl`. If `checkClaims` accepts the claimed answers
`claimed`, then they are the answers of `x`. -/
theorem checkClaims_eq_batch_answer {κ : Type} {spec : OracleSpec κ} [∀ q, DecidableEq (I.spec q)]
    (impl : QueryImpl spec Id) (answer : (q : I.Query) → OracleComp spec (I.spec q)) (x : X)
    (h : ∀ q, (simulateQ impl (answer q) : Id (I.spec q)) = I.answer x q) :
    (queries : List I.Query) → (claimed : I.batch.spec queries) → (u : PUnit) →
      (simulateQ impl (checkClaims answer queries claimed).run : Id (Option PUnit)) = some u →
      claimed = I.batch.answer x queries
  | [], _, _, _ => funext fun i => i.elim0
  | q :: rest, claimed, u, hrun => by
    rw [checkClaims, OptionT.run_bind, Option.elimM, simulateQ_bind] at hrun
    erw [OptionT.run_monadLift, simulateQ_map, h q] at hrun
    by_cases heq : I.answer x q = claimed ⟨0, Nat.succ_pos _⟩
    · have accept : guard (I.answer x q = claimed ⟨0, Nat.succ_pos _⟩) =
          (pure () : OptionT (OracleComp spec) Unit) := ite_eq_left heq
      change (simulateQ impl ((guard (I.answer x q = claimed ⟨0, Nat.succ_pos _⟩) >>= fun _ =>
        checkClaims answer rest fun i => claimed i.succ : OptionT (OracleComp spec) PUnit).run) :
          Id (Option PUnit)) = some u at hrun
      rw [accept, LawfulMonad.pure_bind] at hrun
      have tail := checkClaims_eq_batch_answer impl answer x h rest (fun i => claimed i.succ) u hrun
      funext i
      refine Fin.cases heq.symm (fun j => ?_) i
      exact congrFun tail j
    · have reject : guard (I.answer x q = claimed ⟨0, Nat.succ_pos _⟩) =
          (failure : OptionT (OracleComp spec) Unit) := ite_eq_right heq
      change (simulateQ impl ((guard (I.answer x q = claimed ⟨0, Nat.succ_pos _⟩) >>= fun _ =>
        checkClaims answer rest fun i => claimed i.succ : OptionT (OracleComp spec) PUnit).run) :
          Id (Option PUnit)) = some u at hrun
      rw [reject, OptionT.run_bind, OptionT.run_failure, Option.elimM, simulateQ_bind,
        simulateQ_pure] at hrun
      exact absurd hrun (by simp)

namespace InteractiveCommitment

/-- A functional commitment at the public parameters `pp` as an interactive commitment. The commit
phase is one public message, the commitment. The opening protocol opens the claims one after the
other (`FunctionalCommitment.sequentialBatch`). No oracle message is sent. -/
def ofFunctionalCommitment (fc : FunctionalCommitment ambient X I) (pp : fc.PP) :
    InteractiveCommitment ambient X I where
  commitProtocolSpec := .message fc.Cm fun _ => .done
  Aux _ := fc.Aux
  committer x := do
    let (cm, aux) ← fc.commit pp x
    pure ⟨cm, pure aux⟩
  openProtocolSpec _ c := (fc.sequentialBatch.openProtocolSpec c.1).toOracle
  openProver x tr aux c :=
    ProverStrategy.toOracle _ (fc.sequentialBatch.prover c.1 pp tr.1 c.2 x aux)
  openVerifier v c := .ofVerifier
    ⟨fun _ => (fc.sequentialBatch.verifier c.1).verify (pp, v.1, c.2)⟩

/-- The identity commitment. In the commit phase the prover sends the message as an oracle message.
The opening protocol is empty, and the verifier checks each claim by one query to that oracle
message. -/
protected def id (ambient : OracleSpec.{0, 0} ι) (X : Type) (I : OracleInterface X)
    [∀ q, DecidableEq (I.spec q)] : InteractiveCommitment ambient X I where
  commitProtocolSpec := .oracle X I .done
  Aux _ := PUnit
  committer x := pure ⟨x, pure ⟨⟩⟩
  openProtocolSpec _ _ := .done
  openProver _ _ _ _ := pure ⟨⟩
  openVerifier v c :=
    { verify := fun _ w => checkClaims (I := I)
        (fun q => liftM ((ambient + (pathBundle (oracleMessageBundle (.oracle X I .done) v.path)
          .done w.path).spec).query (.inr (.inl (.inl q))))) c.1 c.2
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- The commitment that hides and compresses nothing. In the commit phase the prover sends the
message as a public message. The opening protocol is empty, and the verifier computes the answer to
each claim from the message. -/
def clear (ambient : OracleSpec.{0, 0} ι) (X : Type) (I : OracleInterface X)
    [∀ q, DecidableEq (I.spec q)] : InteractiveCommitment ambient X I where
  commitProtocolSpec := .message X fun _ => .done
  Aux _ := PUnit
  committer x := pure ⟨x, pure ⟨⟩⟩
  openProtocolSpec _ _ := .done
  openProver _ _ _ _ := pure ⟨⟩
  openVerifier v c :=
    { verify := fun _ _ => checkClaims (I := I) (fun q => pure (I.answer v.1 q)) c.1 c.2
      outputMap := fun _ _ => OracleMap.toEmpty _ }

end InteractiveCommitment

end BCS.General

end Interactive
