/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Codec
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticProtocol

/-!
# Nondegenerate duplex-sponge schedules

Two of the round conditions of [CO25, Section 5] for a static schedule and a codec: adjacent moves
alternate between the parties, and every prover message has a positive encoded length. The
zero-knowledge proof uses these two; the paper's other conditions, that both parties move and
that every challenge has a positive length, are not needed.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction.TwoParty.Lens

/-- Adjacent moves of a static schedule belong to different parties. -/
def alternatingSchedule : StaticProtocol → Prop
  | .done => True
  | .message _ tail =>
      match tail with
      | .message _ _ => False
      | _ => alternatingSchedule tail
  | .challenge _ tail =>
      match tail with
      | .challenge _ _ => False
      | _ => alternatingSchedule tail

/-- The round conditions that the zero-knowledge proof uses, from those of [CO25, Section 5]:
adjacent moves of the schedule alternate between the parties, and every prover message has a
positive encoded length. -/
structure NondegenerateRounds {U : Type} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) : Prop where
  alternates : alternatingSchedule schedule
  messagePositive : ∀ node : MessageNode schedule.toProtocol, 0 < codec.messageSize node

end Interactive.DuplexSponge
