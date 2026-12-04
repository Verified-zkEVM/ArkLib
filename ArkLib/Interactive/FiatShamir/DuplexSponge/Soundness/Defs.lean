/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGames
public import ArkLib.Interactive.NonInteractive.SoundnessProgram

/-!
# Query budget and challenge sampler of the duplex-sponge soundness games

`publicQueryCounts` selects the queries that the soundness and knowledge-soundness budgets count:
hash queries and forward and inverse permutation queries. Private coins and ambient queries are
not counted.

`challengeSampler` fills the challenge-word cache of the word game with a uniform challenge and a
uniform preimage of it. Its distance from `wordSampler` at one node is the decoder bias of that
node.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} [SpongeSize U]

/-- Count hash and forward/inverse permutation queries, but not private uniform draws or
ambient protocol queries. -/
def publicQueryCounts (q : ℕ ⊕ (ι ⊕ (StmtIn ⊕ CanonicalSpongeState U ⊕
    CanonicalSpongeState U))) : Prop :=
  match q with
  | .inr (.inr _) => True
  | _ => False

instance : DecidablePred (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) :=
  fun q => match q with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue True.intro

section Samplers

variable {δ : Nat} {protocol : Protocol} [Fintype U]

open scoped Classical in
/-- A uniform challenge, together with a uniform preimage of it. -/
noncomputable def challengeSampler (codec : Codec protocol U)
    [∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol))] :
    QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp where
  toFun key := do
    let challenge ← $ᵗ (Move plainRoles (key.2.2.val.position protocol))
    let word ← @uniformElement {word // codec.decode key.2.2 word = challenge} _
      ((codec.decode_surjective key.2.2 challenge).elim fun word h => ⟨⟨word, h⟩⟩)
    pure (challenge, word.1)

end Samplers

end Interactive.DuplexSponge
