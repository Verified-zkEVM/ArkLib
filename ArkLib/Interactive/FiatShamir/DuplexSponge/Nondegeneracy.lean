/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Codec

/-!
# Nondegenerate duplex-sponge rounds

The zero-knowledge simulator and hybrid proofs require two branchwise cursor-alignment
conditions (`alternatingSchedule` and positive encoded prover-message lengths). Along each path,
the moves alternate, and the prover messages have positive encoded length. For a path starting
with a prover message and ending with a verifier message, the corresponding sponge operations
are `A(ℓ_P(1)), S(ℓ_V(1)), …, A(ℓ_P(k)), S(ℓ_V(k))`, where `ℓ_P(i) > 0`.
The path may also begin with a verifier message or end with a prover message. Alternation matches
the paper's alternating round model, and positive encoded prover-message lengths are needed
because ArkLib's sponge leaves the squeeze cursor unchanged on an empty absorption (whereas
[CO25, Construction 3.3] resets the cursor on empty input); together they guarantee that each
challenge squeeze starts at an exhausted rate cursor.

## Main definitions

* `Codec.AlignedFrom` and `Codec.ChallengesAligned`: tree-general cursor alignment permitting
  consecutive prover messages (`P → P`), initial challenges, and trailing prover messages.
* `alternatingSchedule`: alternation along every path of the protocol.
* `NondegenerateRounds`: alternation together with positive encoded prover-message lengths.

## Main results

* `Codec.challengesAligned_of_nondegenerateRounds`: legacy `NondegenerateRounds` implies
  `Codec.ChallengesAligned`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- Whether the first move belongs to the prover. -/
def startsWithMessage : ProtocolSpec → Prop
  | .liftBind (.message _) _ => True
  | _ => False

/-- Whether the first move belongs to the verifier. -/
def startsWithChallenge : ProtocolSpec → Prop
  | .liftBind (.challenge _) _ => True
  | _ => False

/-- Adjacent moves along every path belong to different parties. -/
def alternatingSchedule : ProtocolSpec → Prop
  | .pure _ => True
  | .liftBind (.message _) rest =>
      ∀ x, ¬ startsWithMessage (rest x) ∧ alternatingSchedule (rest x)
  | .liftBind (.challenge _) rest =>
      ¬ startsWithChallenge (rest ()) ∧ alternatingSchedule (rest ())

/-- Moves alternate along every path, and each prover message occupies at least
one encoded unit, ensuring each challenge squeeze begins at an exhausted cursor. -/
structure NondegenerateRounds {U : Type} (protocol : ProtocolSpec)
    (codec : Codec protocol U) : Prop where
  /-- The prover and verifier alternate along each path. -/
  alternates : alternatingSchedule protocol
  /-- Every prover message has positive encoded length. -/
  messagePositive : ∀ node : MessageNode protocol, 0 < codec.messageSize node

/-- Along every reachable branch of `protocol`, when `fresh` records whether
`sponge.squeezePos` is guaranteed to be `Fin.last (SpongeSize.R U)`, every verifier challenge
begins at an exhausted squeeze cursor. Consecutive prover messages (`P → P`), initial challenges
(`V → …`), and trailing prover messages (`… → P`) are all allowed. -/
def Codec.AlignedFrom {U : Type} : (protocol : ProtocolSpec) → Bool → Codec protocol U → Prop
  | .pure _, _, _ => True
  | .liftBind (.message X) rest, fresh, codec =>
      let size := codec.messageSize ⟨.inl (), rfl⟩
      ∀ m : X, Codec.AlignedFrom (rest m) (fresh || decide (0 < size)) (codec.child m)
  | .liftBind (.challenge _) rest, fresh, codec =>
      fresh = true ∧ Codec.AlignedFrom (rest ()) false (codec.child ())

/-- Every verifier challenge along every reachable branch begins with an exhausted squeeze
cursor. -/
def Codec.ChallengesAligned {U : Type} (protocol : ProtocolSpec)
    (codec : Codec protocol U) : Prop :=
  Codec.AlignedFrom protocol true codec

private theorem alignedFrom_of_nondegenerateRounds {U : Type} :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U) (fresh : Bool),
      NondegenerateRounds protocol codec →
      (startsWithChallenge protocol → fresh = true) →
      Codec.AlignedFrom protocol fresh codec
  | .pure _, _, _, _, _ => trivial
  | .liftBind (.message _) _, codec, fresh, ⟨halt, hpos⟩, _ => fun m =>
      have hsize : 0 < codec.messageSize ⟨.inl (), rfl⟩ := hpos ⟨.inl (), rfl⟩
      alignedFrom_of_nondegenerateRounds (codec.child m)
        (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩))
        ⟨(halt m).2, fun node => hpos ⟨.inr ⟨m, node.1⟩, node.2⟩⟩
        (fun _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hsize)
  | .liftBind (.challenge _) _, codec, _, ⟨halt, hpos⟩, hstart =>
      ⟨hstart trivial,
        alignedFrom_of_nondegenerateRounds (codec.child ()) false
          ⟨halt.2, fun node => hpos ⟨.inr ⟨(), node.1⟩, node.2⟩⟩
          (fun hs => (halt.1 hs).elim)⟩

/-- Legacy `NondegenerateRounds` implies tree-general `Codec.ChallengesAligned`. -/
theorem Codec.challengesAligned_of_nondegenerateRounds {U : Type}
    {protocol : ProtocolSpec} (codec : Codec protocol U)
    (hrounds : NondegenerateRounds protocol codec) :
    codec.ChallengesAligned :=
  alignedFrom_of_nondegenerateRounds codec true hrounds (fun _ => rfl)

end Interactive.DuplexSponge
