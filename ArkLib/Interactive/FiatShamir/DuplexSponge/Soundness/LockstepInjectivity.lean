/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HonestChain

/-!
# Lockstep tree injectivity of honest squeeze inputs

For any `ProtocolSpec` tree and any `Codec` with aligned challenges (`Codec.ChallengesAligned`),
an honest squeeze input in a collision-free sponge table uniquely determines its `SqueezeKey`.
The proof proceeds by lockstep structural induction along `protocol`, recovering each encoded
prover message from the recorded permutation input via `runSpongeOps_pending_unit` and applying
`Codec.encode_injective` — without any static schedule or fixed-size assumption.

## Main results

* `Codec.honestSqueezeInput_injective`: outside a capacity collision, an honest squeeze input
  determines its squeeze key.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]

/-- A pending rate unit survives until the next permutation input, or until the final state
when the execution makes no further permutation call. -/
theorem runSpongeOps_pending_unit (impl : PartialSpongePermutation U)
    (ops : List (SpongeOp U)) {sponge final : CanonicalDuplexSponge U}
    {made : List (CanonicalSpongeState U)}
    (hrun : runSpongeOps impl sponge ops = some (made, final))
    {index : Nat} (hindex : index < sponge.absorbPos) (hN : index < SpongeSize.N U)
    (hsqueeze : (sponge.squeezePos : Nat) = SpongeSize.R U)
    {first : CanonicalSpongeState U}
    (hfirst : (made.reverse ++ [final.state]).head? = some first) :
    first[index] = sponge.state[index] := by
  induction ops generalizing sponge made with
  | nil =>
    cases hrun
    simp only [List.reverse_nil, List.nil_append, List.head?_cons, Option.some.injEq] at hfirst
    subst first
    rfl
  | cons op ops ih =>
    obtain ⟨stepMade, next, restMade, hstep, hrest, hmade⟩ := runSpongeOps_cons_eq_some hrun
    cases op with
    | write unit =>
      by_cases hfull : (sponge.absorbPos : Nat) = SpongeSize.R U
      · simp only [spongeOpStep, hfull, ite_true] at hstep
        obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hstep
        cases heq
        rw [hmade] at hfirst
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.head?_cons, Option.some.injEq] at hfirst
        subst first; rfl
      · simp only [spongeOpStep, hfull, ite_false, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [List.append_nil] at hmade
        subst made
        have hlt : (sponge.absorbPos : Nat) < SpongeSize.R U := by
          have := sponge.absorbPos.isLt; omega
        have hsucc : ((sponge.absorbPos + 1 : Fin (SpongeSize.R U + 1)) : Nat) =
            sponge.absorbPos + 1 := Fin.val_add_one_of_lt (by
              rw [Fin.lt_def, Fin.val_last]; exact hlt)
        have h := ih hrest (by simp only [hsucc]; omega) (by simp) hfirst
        exact h.trans (Vector.getElem_set_ne sponge.absorbPos_lt_N hN (by omega))
    | read =>
      simp only [spongeOpStep, hsqueeze, ite_true] at hstep
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hstep
      cases heq
      rw [hmade] at hfirst
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.head?_cons, Option.some.injEq] at hfirst
      subst first; rfl
    | permute =>
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hstep
      cases heq
      rw [hmade] at hfirst
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.head?_cons, Option.some.injEq] at hfirst
      subst first; rfl

/-- Two sponges with the same cursors whose states can differ only in pending written units:
rate positions below the absorb cursor, and only while the squeeze cursor is full. -/
structure PendingAgree (first second : CanonicalDuplexSponge U) : Prop where
  absorbPos : first.absorbPos = second.absorbPos
  squeezePos : first.squeezePos = second.squeezePos
  pending : ∀ (index : Nat) (h : index < SpongeSize.N U), (first.absorbPos : ℕ) ≤ index →
    first.state[index] = second.state[index]
  settled : (first.squeezePos : ℕ) ≠ SpongeSize.R U → first.state = second.state

theorem PendingAgree.of_eq {first second : CanonicalDuplexSponge U} (h : first = second) :
    PendingAgree first second := by
  subst h
  exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- One lockstep operation with equal recorded permutation inputs keeps `PendingAgree`. -/
private theorem spongeOpStep_pendingAgree (impl : PartialSpongePermutation U)
    {first second : CanonicalDuplexSponge U} (hagree : PendingAgree first second)
    {op₁ op₂ : SpongeOp U} (hshape : op₁.shape = op₂.shape)
    {made : List (CanonicalSpongeState U)} {next₁ next₂ : CanonicalDuplexSponge U}
    (h₁ : spongeOpStep impl first op₁ = some (made, next₁))
    (h₂ : spongeOpStep impl second op₂ = some (made, next₂)) :
    PendingAgree next₁ next₂ := by
  obtain ⟨state₁, absorb, squeeze⟩ := first
  obtain ⟨state₂, absorb', squeeze'⟩ := second
  obtain ⟨habsorb, hsqueeze, hpending, hsettled⟩ := hagree
  simp only at habsorb hsqueeze hpending hsettled
  subst habsorb hsqueeze
  cases op₁ <;> cases op₂ <;> simp only [SpongeOp.shape, reduceCtorEq] at hshape <;>
    simp only [DuplexSponge.spongeOpStep] at h₁ h₂
  case write.write unit₁ unit₂ =>
    split_ifs at h₁ h₂ with habsorb
    · obtain ⟨output₁, houtput₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨output₂, houtput₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
      cases he₁
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he₂
      obtain ⟨hstate, rfl⟩ := he₂
      rw [hstate, houtput₁, Option.some.injEq] at houtput₂
      subst houtput₂
      refine ⟨rfl, rfl, fun index h hindex => ?_, fun hne => absurd (Fin.val_last _) hne⟩
      have hone : ((1 : Fin (SpongeSize.R U + 1)) : ℕ) = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt]
        have := SpongeSize.R_pos U; omega
      simp only [hone] at hindex
      simp only
      rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
    · cases h₁; cases h₂
      have hlt : (absorb : ℕ) < SpongeSize.R U := by have := absorb.isLt; omega
      have hsucc : ((absorb + 1 : Fin (SpongeSize.R U + 1)) : ℕ) = absorb + 1 :=
        Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hlt)
      refine ⟨rfl, rfl, fun index h hindex => ?_, fun hne => absurd (Fin.val_last _) hne⟩
      simp only [hsucc] at hindex
      simp only
      rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
      exact hpending index h (by omega)
  case read.read =>
    split_ifs at h₁ h₂ with hsqueeze
    · obtain ⟨output₁, houtput₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨output₂, houtput₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
      cases he₁
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he₂
      obtain ⟨hstate, rfl⟩ := he₂
      rw [hstate, houtput₁, Option.some.injEq] at houtput₂
      subst houtput₂
      exact PendingAgree.of_eq rfl
    · cases h₁; cases h₂
      have hstate := hsettled hsqueeze
      subst hstate
      exact PendingAgree.of_eq rfl
  case permute.permute =>
    obtain ⟨output₁, houtput₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨output₂, houtput₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
    cases he₁
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he₂
    obtain ⟨hstate, rfl⟩ := he₂
    rw [hstate, houtput₁, Option.some.injEq] at houtput₂
    subst houtput₂
    exact PendingAgree.of_eq rfl

/-- Lockstep runs with the same shapes and identical permutation inputs preserve `PendingAgree`. -/
theorem runSpongeOps_pendingAgree (impl : PartialSpongePermutation U) :
    ∀ (ops₁ ops₂ : List (SpongeOp U)) {first second final₁ final₂ : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      PendingAgree first second → ops₁.map SpongeOp.shape = ops₂.map SpongeOp.shape →
        runSpongeOps impl first ops₁ = some (made, final₁) →
          runSpongeOps impl second ops₂ = some (made, final₂) →
            PendingAgree final₁ final₂
  | [], [], _, _, _, _, _, hagree, _, h₁, h₂ => by
      cases h₁; cases h₂; exact hagree
  | [], _ :: _, _, _, _, _, _, _, hshape, _, _ => by simp at hshape
  | _ :: _, [], _, _, _, _, _, _, hshape, _, _ => by simp at hshape
  | op₁ :: ops₁, op₂ :: ops₂, _, _, _, _, _, hagree, hshape, h₁, h₂ => by
      simp only [List.map_cons, List.cons.injEq] at hshape
      obtain ⟨stepMade₁, next₁, restMade₁, hstep₁, hrun₁, hmade₁⟩ := runSpongeOps_cons_eq_some h₁
      obtain ⟨stepMade₂, next₂, restMade₂, hstep₂, hrun₂, hmade₂⟩ := runSpongeOps_cons_eq_some h₂
      obtain ⟨hlen, -, -⟩ := spongeOpStep_cursors impl hagree.absorbPos hagree.squeezePos
        hshape.1 hstep₁ hstep₂
      obtain ⟨hrest, hstepMade⟩ := List.append_inj' (hmade₁.symm.trans hmade₂) hlen
      subst hrest hstepMade
      exact runSpongeOps_pendingAgree impl ops₁ ops₂
        (spongeOpStep_pendingAgree impl hagree hshape.1 hstep₁ hstep₂) hshape.2 hrun₁ hrun₂

/-- Helper: replacing a suffix with `after ++ final₂.state :: tailMade₂` preserves the first
permutation input (or final state if no calls were recorded). -/
theorem head?_reverse_append_of_split {α : Type} {tailMade₁ tailMade₂ after : List α}
    {final₁ final₂ : α} (hsplit : tailMade₁ = after ++ final₂ :: tailMade₂) :
    (tailMade₁.reverse ++ [final₁]).head? = (tailMade₂.reverse ++ [final₂]).head? := by
  rw [hsplit, List.reverse_append, List.reverse_cons]
  cases tailMade₂.reverse <;> simp

/-- Writes of the same length whose continuations share their first permutation input (or final
state when no further permutation call is made) must have written the exact same units, leaving
the intermediate sponges in `PendingAgree`. -/
theorem runSpongeOps_write_eq_of_suffix (impl : PartialSpongePermutation U) :
    ∀ (units₁ units₂ : List U) {first second mid₁ mid₂ final₁ final₂ : CanonicalDuplexSponge U}
      {writeMade tailMade₁ tailMade₂ : List (CanonicalSpongeState U)}
      {rest₁ rest₂ : List (SpongeOp U)},
      PendingAgree first second →
      units₁.length = units₂.length →
      runSpongeOps impl first (units₁.map .write) = some (writeMade, mid₁) →
      runSpongeOps impl second (units₂.map .write) = some (writeMade, mid₂) →
      runSpongeOps impl mid₁ rest₁ = some (tailMade₁, final₁) →
      runSpongeOps impl mid₂ rest₂ = some (tailMade₂, final₂) →
      (tailMade₁.reverse ++ [final₁.state]).head? = (tailMade₂.reverse ++ [final₂.state]).head? →
      units₁ = units₂ ∧ PendingAgree mid₁ mid₂
  | [], [], _, _, _, _, _, _, _, _, _, _, _, hagree, _, h₁, h₂, _, _, _ => by
      cases h₁; cases h₂; exact ⟨rfl, hagree⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | u₁ :: us₁, u₂ :: us₂, first, second, mid₁, mid₂, final₁, final₂,
      writeMade, tailMade₁, tailMade₂, rest₁, rest₂,
      hagree, hlen, hw₁, hw₂, hr₁, hr₂, hhead => by
      simp only [List.map_cons] at hw₁ hw₂
      obtain ⟨stepMade₁, n₁, wTail₁, hstep₁, hrun₁, hmade₁⟩ := runSpongeOps_cons_eq_some hw₁
      obtain ⟨stepMade₂, n₂, wTail₂, hstep₂, hrun₂, hmade₂⟩ := runSpongeOps_cons_eq_some hw₂
      obtain ⟨hstepLen, -, -⟩ := spongeOpStep_cursors impl hagree.absorbPos hagree.squeezePos
        (op₁ := .write u₁) (op₂ := .write u₂) rfl hstep₁ hstep₂
      obtain ⟨hwTail, hstepEq⟩ := List.append_inj' (hmade₁.symm.trans hmade₂) hstepLen
      subst hwTail hstepEq
      have hagree' := spongeOpStep_pendingAgree impl hagree
        (op₁ := .write u₁) (op₂ := .write u₂) rfl hstep₁ hstep₂
      have hsuf₁ : runSpongeOps impl n₁ (us₁.map .write ++ rest₁) =
          some (tailMade₁ ++ wTail₁, final₁) := by
        rw [runSpongeOps_append, hrun₁, Option.bind_some, hr₁, Option.map_some]
      have hsuf₂ : runSpongeOps impl n₂ (us₂.map .write ++ rest₂) =
          some (tailMade₂ ++ wTail₁, final₂) := by
        rw [runSpongeOps_append, hrun₂, Option.bind_some, hr₂, Option.map_some]
      have hne : (tailMade₂ ++ wTail₁).reverse ++ [final₂.state] ≠ [] := by simp
      let head := ((tailMade₂ ++ wTail₁).reverse ++ [final₂.state]).head hne
      have hhead₂ : ((tailMade₂ ++ wTail₁).reverse ++ [final₂.state]).head? = some head :=
        List.head?_eq_some_head hne
      have hhead₁ : ((tailMade₁ ++ wTail₁).reverse ++ [final₁.state]).head? = some head := by
        rw [List.reverse_append, List.append_assoc]
        rw [List.reverse_append, List.append_assoc] at hhead₂
        cases hw : wTail₁.reverse with
        | nil =>
          simp only [hw, List.nil_append] at hhead₂ ⊢
          exact hhead.trans hhead₂
        | cons y ys =>
          simp only [hw, List.cons_append, List.head?_cons] at hhead₂ ⊢
          exact hhead₂
      have hu : u₁ = u₂ := by
        have habs := hagree.absorbPos
        by_cases hfull : (first.absorbPos : Nat) = SpongeSize.R U
        · have hfull₂ : (second.absorbPos : Nat) = SpongeSize.R U := by rwa [← habs]
          simp only [DuplexSponge.spongeOpStep, hfull, ite_true] at hstep₁
          simp only [DuplexSponge.spongeOpStep, hfull₂, ite_true] at hstep₂
          obtain ⟨_, _, he₁⟩ := Option.map_eq_some_iff.mp hstep₁
          obtain ⟨_, _, he₂⟩ := Option.map_eq_some_iff.mp hstep₂
          cases he₁
          simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he₂
          obtain ⟨-, rfl⟩ := he₂
          have hone : ((1 : Fin (SpongeSize.R U + 1)) : Nat) = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt]; have := SpongeSize.R_pos U; omega
          have hp₁ := runSpongeOps_pending_unit impl _ hsuf₁ (index := 0)
            (by change 0 < ((1 : Fin (SpongeSize.R U + 1)) : Nat); rw [hone]; omega)
            (SpongeSize.N_pos U) (by simp) hhead₁
          have hp₂ := runSpongeOps_pending_unit impl _ hsuf₂ (index := 0)
            (by change 0 < ((1 : Fin (SpongeSize.R U + 1)) : Nat); rw [hone]; omega)
            (SpongeSize.N_pos U) (by simp) hhead₂
          simp only [Vector.getElem_set_self] at hp₁ hp₂
          exact hp₁.symm.trans hp₂
        · have hfull₂ : (second.absorbPos : Nat) ≠ SpongeSize.R U := by rwa [← habs]
          simp only [DuplexSponge.spongeOpStep, hfull, ite_false, Option.some.injEq,
            Prod.mk.injEq] at hstep₁
          simp only [DuplexSponge.spongeOpStep, hfull₂, ite_false, Option.some.injEq,
            Prod.mk.injEq] at hstep₂
          obtain ⟨_, rfl⟩ := hstep₁
          obtain ⟨_, rfl⟩ := hstep₂
          have hlt : (first.absorbPos : Nat) < SpongeSize.R U := by
            have := first.absorbPos.isLt; omega
          have hsucc : ((first.absorbPos + 1 : Fin (SpongeSize.R U + 1)) : Nat) =
              first.absorbPos + 1 :=
            Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hlt)
          have hp₁ := runSpongeOps_pending_unit impl _ hsuf₁ (index := first.absorbPos)
            (by simp [hsucc]) first.absorbPos_lt_N (by simp) hhead₁
          have hp₂ := runSpongeOps_pending_unit impl _ hsuf₂ (index := first.absorbPos)
            (by
              change (first.absorbPos : Nat) < (second.absorbPos + 1 : Fin _)
              simp [← habs, hsucc])
            first.absorbPos_lt_N (by simp) hhead₂
          simp only [← habs, Vector.getElem_set_self] at hp₁ hp₂
          exact hp₁.symm.trans hp₂
      obtain ⟨hus, hmid⟩ := runSpongeOps_write_eq_of_suffix impl us₁ us₂ hagree'
        (by simpa using hlen) hrun₁ hrun₂ hr₁ hr₂ hhead
      exact ⟨by rw [hu, hus], hmid⟩

/-- Lockstep structural induction along `protocol`: given aligned challenges and identical
permutation-call inputs and final state, two suffix keys are equal. -/
theorem Codec.lockstep_opsToKey (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U) (fresh : Bool)
      (node₁ node₂ : ChallengeNode plainRoles protocol) (block₁ block₂ : Nat)
      {first second final₁ final₂ : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      Codec.AlignedFrom protocol fresh codec →
      (fresh = true → first.squeezePos = Fin.last _) →
      PendingAgree first second →
      block₁ * SpongeSize.R U < codec.challengeSize node₁ →
      block₂ * SpongeSize.R U < codec.challengeSize node₂ →
      runSpongeOps impl first (Codec.opsToChallenge codec node₁ ++
        List.replicate block₁ .permute) = some (made, final₁) →
      runSpongeOps impl second (Codec.opsToChallenge codec node₂ ++
        List.replicate block₂ .permute) = some (made, final₂) →
      final₁.state = final₂.state →
      node₁ = node₂ ∧ block₁ = block₂
  | .pure _, _, _, node, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => node.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl (), h⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      nomatch h
  | .liftBind (.message _) _, _, _, _, ⟨.inl (), h⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      nomatch h
  | .liftBind (.message _) _, codec, fresh, ⟨.inr ⟨m₁, n₁⟩, h₁⟩, ⟨.inr ⟨m₂, n₂⟩, h₂⟩,
      block₁, block₂, first, second, _, _, _, haligned, hfresh, hagree, hblock₁, hblock₂,
      hrun₁, hrun₂, hfinal => by
      simp only [Codec.opsToChallenge, List.append_assoc] at hrun₁ hrun₂
      obtain ⟨writeMade₁, mid₁, restMade₁, hw₁, hr₁, hm₁⟩ := runSpongeOps_append_eq_some hrun₁
      obtain ⟨writeMade₂, mid₂, restMade₂, hw₂, hr₂, hm₂⟩ := runSpongeOps_append_eq_some hrun₂
      have hshape : ((codec.encode ⟨.inl (), rfl⟩ m₁).toList.map SpongeOp.write).map
          SpongeOp.shape =
          ((codec.encode ⟨.inl (), rfl⟩ m₂).toList.map SpongeOp.write).map SpongeOp.shape := by
        simp only [SpongeOp.map_shape_write, Vector.length_toList]
      obtain ⟨hwLen, -, -⟩ := runSpongeOps_cursors impl _ _ hagree.absorbPos hagree.squeezePos
        hshape hw₁ hw₂
      obtain ⟨hrestEq, hwEq⟩ := List.append_inj' (hm₁.symm.trans hm₂) hwLen
      subst hrestEq hwEq
      obtain ⟨hunits, hmid⟩ := runSpongeOps_write_eq_of_suffix impl
        (codec.encode ⟨.inl (), rfl⟩ m₁).toList (codec.encode ⟨.inl (), rfl⟩ m₂).toList
        hagree (by simp) hw₁ hw₂ hr₁ hr₂ (by rw [hfinal])
      have hm : m₁ = m₂ := codec.encode_injective ⟨.inl (), rfl⟩ (Vector.toList_inj.mp hunits)
      subst hm
      have hfresh' :
          (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) = true →
            mid₁.squeezePos = Fin.last _ := by
        intro hflag
        refine runSpongeOps_write_squeezePos impl _ hw₁ ?_
        by_cases hsize : 0 < codec.messageSize ⟨.inl (), rfl⟩
        · left
          intro hnil
          have hlen := congrArg List.length hnil
          rw [Vector.length_toList, List.length_nil] at hlen
          exact absurd hlen (Nat.ne_of_gt hsize)
        · right
          simp only [hsize, decide_false, Bool.or_false] at hflag
          exact hfresh hflag
      obtain ⟨hnode, hblock⟩ := Codec.lockstep_opsToKey impl (codec.child m₁) _
        ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ block₁ block₂ (haligned m₁) hfresh' hmid hblock₁ hblock₂ hr₁ hr₂ hfinal
      cases hnode
      exact ⟨rfl, hblock⟩
  | .liftBind (.challenge _) _, _, _, ⟨.inl (), _⟩, ⟨.inl (), _⟩,
      block₁, block₂, _, _, _, _, _, _, _, _, _, _, hrun₁, hrun₂, _ => by
      have h₁ := runSpongeOps_permute_calls impl block₁ hrun₁
      have h₂ := runSpongeOps_permute_calls impl block₂ hrun₂
      exact ⟨rfl, by omega⟩
  | .liftBind (.challenge _) _, codec, _, ⟨.inl (), _⟩, ⟨.inr ⟨⟨⟩, n₂⟩, h₂⟩,
      block₁, _, _, _, _, _, _, haligned, hfresh, hagree, hblock₁, _, hrun₁, hrun₂, _ => by
      have h₁ := runSpongeOps_permute_calls impl block₁ hrun₁
      have hlt := lt_calls_of_reads impl (size := codec.challengeSize ⟨.inl (), rfl⟩)
        (hagree.squeezePos ▸ hfresh haligned.1) hblock₁
        (by simpa only [Codec.opsToChallenge, List.append_assoc] using hrun₂)
      omega
  | .liftBind (.challenge _) _, codec, _, ⟨.inr ⟨⟨⟩, n₁⟩, h₁⟩, ⟨.inl (), _⟩,
      _, block₂, _, _, _, _, _, haligned, hfresh, _, _, hblock₂, hrun₁, hrun₂, _ => by
      have h₂ := runSpongeOps_permute_calls impl block₂ hrun₂
      have hlt := lt_calls_of_reads impl (size := codec.challengeSize ⟨.inl (), rfl⟩)
        (hfresh haligned.1) hblock₂
        (by simpa only [Codec.opsToChallenge, List.append_assoc] using hrun₁)
      omega
  | .liftBind (.challenge _) _, codec, _, ⟨.inr ⟨⟨⟩, n₁⟩, h₁⟩, ⟨.inr ⟨⟨⟩, n₂⟩, h₂⟩,
      block₁, block₂, _, _, _, _, _, haligned, _, hagree, hblock₁, hblock₂,
      hrun₁, hrun₂, hfinal => by
      simp only [Codec.opsToChallenge, List.append_assoc] at hrun₁ hrun₂
      obtain ⟨readMade₁, mid₁, restMade₁, hread₁, hrest₁, hm₁⟩ :=
        runSpongeOps_append_eq_some hrun₁
      obtain ⟨readMade₂, mid₂, restMade₂, hread₂, hrest₂, hm₂⟩ :=
        runSpongeOps_append_eq_some hrun₂
      obtain ⟨hreadLen, -, -⟩ := runSpongeOps_cursors impl _ _ hagree.absorbPos hagree.squeezePos
        rfl hread₁ hread₂
      obtain ⟨hrestEq, hreadEq⟩ := List.append_inj' (hm₁.symm.trans hm₂) hreadLen
      subst hrestEq hreadEq
      have hmid := runSpongeOps_pendingAgree impl _ _ hagree rfl hread₁ hread₂
      obtain ⟨hnode, hblock⟩ := Codec.lockstep_opsToKey impl (codec.child ()) false
        ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ block₁ block₂ haligned.2 (fun h => nomatch h) hmid
        hblock₁ hblock₂ hrest₁ hrest₂ hfinal
      cases hnode
      exact ⟨rfl, hblock⟩

/-- Outside a capacity collision, an honest squeeze input of a tree codec with aligned
challenges uniquely determines its squeeze key. -/
theorem Codec.honestSqueezeInput_injective [DecidableEq StmtIn] [DecidableEq U] {δ : Nat}
    {protocol : ProtocolSpec} (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {key₁ key₂ : SqueezeKey StmtIn U δ protocol} {input : CanonicalSpongeState U}
    (h₁ : honestSqueezeInput codec table key₁ = some input)
    (h₂ : honestSqueezeInput codec table key₂ = some input) :
    key₁ = key₂ := by
  obtain ⟨hblock₁, capacity₁, made₁, final₁, hcapacity₁, hrun₁, rfl⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec table key₁ input).mp h₁
  obtain ⟨hblock₂, capacity₂, made₂, final₂, hcapacity₂, hrun₂, hfinal⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec table key₂ _).mp h₂
  have hstart : ∀ capacity : Vector U (SpongeSize.C U),
      (startSponge capacity).state.capacitySegment = capacity := fun capacity =>
    CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)
  have hchain₁ : HonestSpongeChain table key₁.stmt (made₁ ++ []) final₁.state.capacitySegment :=
    HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hcapacity₁) hrun₁
  have hchain₂ : HonestSpongeChain table key₂.stmt (made₂ ++ []) final₂.state.capacitySegment :=
    HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hcapacity₂) hrun₂
  rw [hfinal] at hchain₂
  obtain ⟨hstmt, hmade⟩ := HonestSpongeChain.unique hcf hchain₁ hchain₂
  simp only [List.append_nil] at hmade
  subst hmade
  rw [hstmt, hcapacity₂, Option.some.injEq] at hcapacity₁
  subst hcapacity₁
  have hsplit : ∀ key : SqueezeKey StmtIn U δ protocol,
      Codec.opsToKey codec key = key.salt.toList.map .write ++
        (Codec.opsToChallenge codec key.node ++ List.replicate key.block .permute) := fun _ =>
    List.append_assoc ..
  rw [hsplit] at hrun₁ hrun₂
  obtain ⟨saltMade₁, mid₁, restMade₁, hsalt₁, hrest₁, hmade₁⟩ := runSpongeOps_append_eq_some hrun₁
  obtain ⟨saltMade₂, mid₂, restMade₂, hsalt₂, hrest₂, hmade₂⟩ := runSpongeOps_append_eq_some hrun₂
  obtain ⟨hsaltLen, -, -⟩ := runSpongeOps_cursors _ _ _ rfl rfl
    (by simp only [SpongeOp.map_shape_write, Vector.length_toList]) hsalt₁ hsalt₂
  obtain ⟨hrestEq, hsaltEq⟩ := List.append_inj' (hmade₁.symm.trans hmade₂) hsaltLen
  subst hrestEq hsaltEq
  obtain ⟨hsaltList, hmid⟩ := runSpongeOps_write_eq_of_suffix _
    key₁.salt.toList key₂.salt.toList (PendingAgree.of_eq rfl) (by simp)
    hsalt₁ hsalt₂ hrest₁ hrest₂ (by rw [hfinal])
  have hsalt := Vector.toList_inj.mp hsaltList
  obtain ⟨hnode, hblock⟩ := Codec.lockstep_opsToKey _ codec true key₁.node key₂.node
    key₁.block key₂.block haligned
    (fun _ => runSpongeOps_write_squeezePos _ _ hsalt₁ (Or.inr rfl))
    hmid hblock₁ hblock₂ hrest₁ hrest₂ hfinal.symm
  cases key₁
  cases key₂
  simp only at hstmt hsalt hnode hblock
  subst hstmt hsalt hnode hblock
  rfl

end Interactive.DuplexSponge
