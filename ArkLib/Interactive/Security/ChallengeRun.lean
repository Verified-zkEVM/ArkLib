/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.FreshChallenges

/-!
# Distinct challenge queries in a protocol run

Only the sampler queries the challenge slot. After each move, its subsequent keys come from the
chosen subtree. That subtree embeds into the original tree through the branch of the move. Its
image excludes the root key.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open StatefulOracle (keySlot)

variable {ι κ : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}

/-- Transport of a focal move to a known role commutes with mapping its continuations. -/
private theorem cast_focal_map {m : Type → Type} [Functor m]
    {X : Type} {A B : X → Type} {r r' : Interaction.TwoParty.Role}
    (h : r = r') (f : ∀ x, A x → B x) (action : m (Choice .focal r X A)) :
    cast (congrArg (fun role => m (Choice .focal role X B)) h)
      (Choice.map .focal r f <$> action) =
        Choice.map .focal r' f <$> cast (congrArg (fun role => m (Choice .focal role X A)) h)
          action := by
  cases h
  rfl

private theorem allQueriesSatisfy_cast_focal {X : Type} {A : X → Type}
    {r r' : Interaction.TwoParty.Role} (h : r = r')
    (action : OracleComp (unifSpec + (ambient + chal)) (Choice .focal r X A)) :
    AllQueriesSatisfy (cast (congrArg (fun role =>
      OracleComp (unifSpec + (ambient + chal)) (Choice .focal role X A)) h) action)
      (keySlot · = none) ↔ AllQueriesSatisfy action (keySlot · = none) := by
  cases h
  rfl

/-- With distinct available keys assigned to the challenge nodes, a run uses each challenge key
at most once. This property extends to a continuation whose challenge queries are fresh for
every result and remaining key set. -/
private theorem freshChallengeQueries_run_bind {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0) (protocol : FreeM P Unit) {β : Type} :
    ∀ {ProverOut : Generic.Transcript roles protocol → Type}
      (p : Generic.ProverStrategy roles (unifSpec + ambient) protocol ProverOut)
      (key : ChallengeNode roles protocol → κ)
      (decode : ∀ c, chal (key c) → challengeSpec roles protocol c)
      (allowed : Set κ) (_ : Function.Injective key) (_ : ∀ c, key c ∈ allowed)
      (k : ((tr : Generic.Transcript roles protocol) × ProverOut tr × Unit) →
        OracleComp (unifSpec + (ambient + chal)) β),
      (∀ result available, FreshKeyQueries keySlot available (k result)) →
      FreshKeyQueries keySlot allowed
        (Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
          (sampler roles protocol fun c => decode c <$> QueryImpl.challengeWithCoins (key c))
            >>= k) := by
  induction protocol using FreeM.rec with
  | pure u =>
    cases u
    intro ProverOut p key decode allowed _ _ k hk
    rw [Interaction.TwoParty.Lens.run_pure, bind_assoc]
    change FreshKeyQueries keySlot allowed (simulateQ QueryImpl.proverWithCoins p >>= _)
    apply FreshKeyQueries.bind_left
      (allQueriesSatisfy_simulateQ_nonChallenge _ _ proverQuery_nonChallenge)
    intro out
    change FreshKeyQueries keySlot allowed (k ⟨⟨⟩, out, ()⟩)
    exact hk _ _
  | liftBind a next ih =>
    intro ProverOut p key decode allowed hkey hmem k hk
    let child (x : Move roles a) := ChallengeNode.child (roles := roles) (next := next)
      (roles.toFunB a x)
    rcases (show owner roles a = .sender ∨ owner roles a = .receiver by
      cases owner roles a <;> simp) with h | h
    · rw [run_sampler_sender h, Generic.ProverStrategy.simulate_node, cast_focal_map h,
      bind_map_left]
      apply FreshKeyQueries.bind_left
      · rw [allQueriesSatisfy_cast_focal h]
        exact allQueriesSatisfy_simulateQ_nonChallenge _ _ proverQuery_nonChallenge
      rintro ⟨x, p'⟩
      exact ih (roles.toFunB a x) p' (key ∘ child x) (fun c => decode (child x c))
        allowed (hkey.comp (child x).injective) (fun c => hmem (child x c))
        (fun result => k ⟨⟨x, result.1⟩, result.2.1, result.2.2⟩) (fun result A => hk _ A)
    · rw [run_sampler_receiver h, Generic.ProverStrategy.simulate_node, cast_focal_map h,
      bind_map_left]
      apply FreshKeyQueries.bind_left
      · rw [allQueriesSatisfy_cast_focal h]
        exact allQueriesSatisfy_simulateQ_nonChallenge _ _ proverQuery_nonChallenge
      intro f
      let root : ChallengeNode roles (.liftBind a next) := ⟨.inl ⟨⟩, h⟩
      change FreshKeyQueries keySlot allowed ((decode root <$> QueryImpl.challengeWithCoins
        (key root)) >>= _)
      rw [bind_map_left]
      apply FreshKeyQueries.key_bind (key := keySlot) (q := .inr (.inr (key root))) rfl (hmem root)
      intro answer
      -- Restrict the key assignment to the chosen child. Its image excludes the root.
      let x := decode root answer
      refine ih (roles.toFunB a x) (f x) (key ∘ child x) (fun c => decode (child x c))
        (allowed \ {key root}) (hkey.comp (child x).injective) ?_
        (fun result => k ⟨⟨x, result.1⟩, result.2.1, result.2.2⟩) (fun result A => hk _ A)
      intro c
      refine ⟨hmem (child x c), fun heq => ?_⟩
      exact ChallengeNode.child_ne_root (roles.toFunB a x) c h
        (hkey (Set.mem_singleton_iff.mp heq))

/-- A run with distinct available keys assigned to its challenge nodes queries only available
challenge keys and uses each at most once. The prover's private coin and world queries preserve
the set of available keys. -/
theorem freshChallengeQueries_run_keyed {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol → Type}
    (p : Generic.ProverStrategy roles (unifSpec + ambient) protocol ProverOut)
    (key : ChallengeNode roles protocol → κ)
    (decode : ∀ c, chal (key c) → challengeSpec roles protocol c) (available : Set κ)
    (injective : Function.Injective key) (mem : ∀ c, key c ∈ available) :
    FreshKeyQueries keySlot available
      (Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
        (sampler roles protocol fun c => decode c <$> QueryImpl.challengeWithCoins (key c))) := by
  simpa only [_root_.bind_pure] using
    freshChallengeQueries_run_bind roles protocol p key decode available injective mem pure
      (fun x A => FreshKeyQueries.pure keySlot A x)

/-- With challenge nodes as keys, the sampler queries each challenge node at most once in a run.
The prover queries only the coin and world slots. -/
theorem freshChallengeQueries_run {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol → Type}
    (p : Generic.ProverStrategy roles (unifSpec + ambient) protocol ProverOut) :
    FreshKeyQueries keySlot Set.univ
      (Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
        (sampler roles protocol QueryImpl.challengeWithCoins)) := by
  simpa only [id_eq, LawfulFunctor.id_map] using
    freshChallengeQueries_run_keyed p id (fun _ => id) Set.univ
      Function.injective_id (fun _ => trivial)

end Interactive
