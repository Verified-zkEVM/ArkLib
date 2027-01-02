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
hash queries and forward and inverse permutation queries. `publicQueryCountsWith ambientCounts`
additionally counts ambient oracle queries satisfying `ambientCounts`. Private coins are not
counted.

`challengeSampler` fills the challenge-word cache of the word game with a uniform challenge and a
uniform preimage of it. Its distance from `wordSampler` at one node is the decoder bias of that
node.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} [SpongeSize U]

/-- Count hash and forward/inverse permutation queries, together with ambient queries satisfying
`ambientCounts`, but not private uniform draws. -/
def publicQueryCountsWith (ambientCounts : ι → Prop)
    (q : ℕ ⊕ (ι ⊕ (StmtIn ⊕ CanonicalSpongeState U ⊕ CanonicalSpongeState U))) : Prop :=
  match q with
  | .inl _ => False
  | .inr (.inl a) => ambientCounts a
  | .inr (.inr _) => True

instance (ambientCounts : ι → Prop) [DecidablePred ambientCounts] :
    DecidablePred (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts) :=
  fun q => match q with
  | .inl _ => isFalse id
  | .inr (.inl a) => inferInstanceAs (Decidable (ambientCounts a))
  | .inr (.inr _) => isTrue True.intro

@[simp]
theorem publicQueryCountsWith_inl (ambientCounts : ι → Prop) (n : ℕ) :
    publicQueryCountsWith (StmtIn := StmtIn) (U := U) ambientCounts (.inl n) ↔ False := Iff.rfl

@[simp]
theorem publicQueryCountsWith_inr_inl (ambientCounts : ι → Prop) (a : ι) :
    publicQueryCountsWith (StmtIn := StmtIn) (U := U) ambientCounts (.inr (.inl a)) ↔
      ambientCounts a := Iff.rfl

@[simp]
theorem publicQueryCountsWith_inr_inr (ambientCounts : ι → Prop)
    (s : StmtIn ⊕ CanonicalSpongeState U ⊕ CanonicalSpongeState U) :
    publicQueryCountsWith (StmtIn := StmtIn) (U := U) ambientCounts (.inr (.inr s)) ↔ True :=
  Iff.rfl

/-- Count hash and forward/inverse permutation queries, but not private uniform draws or
ambient protocol queries. -/
abbrev publicQueryCounts (q : ℕ ⊕ (ι ⊕ (StmtIn ⊕ CanonicalSpongeState U ⊕
    CanonicalSpongeState U))) : Prop :=
  publicQueryCountsWith (fun _ => False) q

theorem publicQueryCounts_of_withAmbient {ambientCounts : ι → Prop}
    {q : ℕ ⊕ (ι ⊕ (StmtIn ⊕ CanonicalSpongeState U ⊕ CanonicalSpongeState U))} :
    publicQueryCounts q → publicQueryCountsWith ambientCounts q := by
  cases q with
  | inl _ => simp
  | inr q => cases q with | inl _ => simp | inr _ => simp

section Samplers

variable {δ : Nat} {protocol : ProtocolSpec} [Fintype U]

open scoped Classical in
/-- Mathematical reference law for a uniform challenge together with a uniform preimage of it.
Executable prover adapters take a `ChallengeSampler` instead. -/
noncomputable def challengeSampler (codec : Codec protocol U)
    [∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol))] :
    QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp where
  toFun key := do
    let challenge ← $ᵗ (Move plainRoles (key.2.2.val.position protocol))
    let word ← @uniformElement {word // codec.decode key.2.2 word = challenge} _
      ((codec.decode_surjective key.2.2 challenge).elim fun word h => ⟨⟨word, h⟩⟩)
    pure (challenge, word.val)

end Samplers

end Interactive.DuplexSponge
