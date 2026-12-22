/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SSimulator

/-!
# Unit-level sponge operations for honest parsing

An honest evaluation of a `ProtocolSpec` tree against a duplex sponge is replayed as a list of
unit-level operations (`SpongeOp`): written units, squeezed units, and the raw permutation calls
of the target challenge block. `runSpongeOps` records the permutation call inputs newest first.

## Main definitions

* `SpongeOp`, `Codec.opsToChallenge`, `Codec.opsToKey`: unit-level trace of an honest evaluation.
* `spongeOpStep`, `runSpongeOps`: partial-permutation execution recording call inputs.
* `startSponge`: canonical sponge after the statement's hash answer.

## Main results

* `simulateQ_absorb`, `simulateQ_squeeze`, `Codec.simulateQ_spongeToChallenge`.
* `runSpongeOps_cursors`, `runSpongeOps_write_squeezePos`, `runSpongeOps_read_calls`,
  `runSpongeOps_permute_calls`.
* `Codec.runSpongeOps_opsToChallenge_squeezePos`, `lt_calls_of_reads`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type}

/-! ## Unit-level sponge operations -/

/-- One unit-level step of an honest sponge evaluation: absorb one unit, squeeze one unit, or
make one raw permutation call on the current state. -/
inductive SpongeOp (U : Type) where
  | write (unit : U)
  | read
  | permute

namespace SpongeOp

/-- The kind of an operation, forgetting the written unit. -/
def shape : SpongeOp U → SpongeOp Unit
  | .write _ => .write ()
  | .read => .read
  | .permute => .permute

/-- Writing a list of units has the shape of that many writes. -/
theorem map_shape_write (units : List U) :
    (units.map SpongeOp.write).map SpongeOp.shape = List.replicate units.length (.write ()) := by
  induction units with
  | nil => rfl
  | cons _ _ ih => simp [SpongeOp.shape, ih, List.replicate_succ]

end SpongeOp

namespace Codec

/-- The operations that `spongeToChallenge` performs before a challenge node: write the encoded
messages and squeeze the earlier challenges. -/
def opsToChallenge : {protocol : ProtocolSpec} → Codec protocol U →
    ChallengeNode plainRoles protocol → List (SpongeOp U)
  | .pure _, _, node => node.val.elim
  | .liftBind (.message _) _, _, ⟨.inl (), h⟩ => nomatch h
  | .liftBind (.message _) _, codec, ⟨.inr ⟨move, node⟩, h⟩ =>
      (codec.encode ⟨.inl (), rfl⟩ move).toList.map .write ++
        opsToChallenge (codec.child move) ⟨node, h⟩
  | .liftBind (.challenge _) _, _, ⟨.inl (), _⟩ => []
  | .liftBind (.challenge _) _, codec, ⟨.inr ⟨⟨⟩, node⟩, h⟩ =>
      List.replicate (codec.challengeSize ⟨.inl (), rfl⟩) .read ++
        opsToChallenge (codec.child ()) ⟨node, h⟩

/-- The operations of an honest evaluation up to the call named by a squeeze key: write the salt,
reach the challenge node, then make `key.block` raw permutation calls. -/
def opsToKey {δ : Nat} {protocol : ProtocolSpec} (codec : Codec protocol U)
    (key : SqueezeKey StmtIn U δ protocol) : List (SpongeOp U) :=
  key.salt.toList.map .write ++ opsToChallenge codec key.node ++
    List.replicate key.block .permute

end Codec

section Sponge

variable [SpongeSize U]

/-- A partial forward permutation, such as a sponge table. -/
abbrev PartialSpongePermutation (U : Type) [SpongeSize U] :=
  QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Option

/-- Writing a rate unit leaves the capacity segment unchanged. -/
theorem capacitySegment_set (state : CanonicalSpongeState U) {index : Nat}
    (hindex : index < SpongeSize.R U) (unit : U) (h : index < SpongeSize.N U) :
    CanonicalSpongeState.capacitySegment (state.set index unit h) =
      CanonicalSpongeState.capacitySegment state := by
  rw [← Vector.toList_inj]
  change (Vector.drop (state.set index unit h) (SpongeSize.R U)).toList =
    (Vector.drop state (SpongeSize.R U)).toList
  simp only [Vector.toList_drop, Vector.toList_set, List.drop_set_of_lt hindex]

/-- A partial permutation that extends another answers every computation the other answers,
with the same result. -/
theorem simulateQ_eq_some_of_extends {α : Type} {first second : PartialSpongePermutation U}
    (hext : ∀ input output, first input = some output → second input = some output)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) {result : α}
    (h : simulateQ first oa = some result) : simulateQ second oa = some result := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact h
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨answer, hanswer, hrest⟩ := h
    exact ⟨answer, by simpa using hext t answer (by simpa using hanswer), ih answer hrest⟩

variable [SpongeUnit U]

/-- One operation on a canonical sponge, mirroring `DuplexSponge.absorb` and
`DuplexSponge.squeeze`, with the list of permutation inputs it queries. -/
def spongeOpStep (impl : PartialSpongePermutation U) (sponge : CanonicalDuplexSponge U) :
    SpongeOp U → Option (List (CanonicalSpongeState U) × CanonicalDuplexSponge U)
  | .write unit =>
      if (sponge.absorbPos : ℕ) = SpongeSize.R U then
        (impl sponge.state).map fun permuted => ([sponge.state],
          { state := Vector.set permuted 0 unit (SpongeSize.N_pos U), absorbPos := 1,
            squeezePos := Fin.last _ })
      else
        let written := Vector.set sponge.state sponge.absorbPos unit sponge.absorbPos_lt_N
        some ([],
          { state := written, absorbPos := sponge.absorbPos + 1, squeezePos := Fin.last _ })
  | .read =>
      if (sponge.squeezePos : ℕ) = SpongeSize.R U then
        (impl sponge.state).map fun permuted =>
          ([sponge.state], { state := permuted, absorbPos := 0, squeezePos := 0 + 1 })
      else
        some ([], { state := sponge.state, absorbPos := 0, squeezePos := sponge.squeezePos + 1 })
  | .permute => (impl sponge.state).map fun permuted =>
      ([sponge.state],
        { state := permuted, absorbPos := sponge.absorbPos, squeezePos := sponge.squeezePos })

/-- Run a list of operations, returning the permutation inputs newest first and the final
sponge. -/
def runSpongeOps (impl : PartialSpongePermutation U) :
    CanonicalDuplexSponge U → List (SpongeOp U) →
      Option (List (CanonicalSpongeState U) × CanonicalDuplexSponge U)
  | sponge, [] => some ([], sponge)
  | sponge, op :: ops => (spongeOpStep impl sponge op).bind fun step =>
      (runSpongeOps impl step.2 ops).map fun rest => (rest.1 ++ step.1, rest.2)

/-- Running a concatenation of operations runs the first list, then the second from the
intermediate sponge; the call inputs of the second run come first. -/
theorem runSpongeOps_append (impl : PartialSpongePermutation U) :
    ∀ (sponge : CanonicalDuplexSponge U) (first second : List (SpongeOp U)),
      runSpongeOps impl sponge (first ++ second) =
        (runSpongeOps impl sponge first).bind fun mid =>
          (runSpongeOps impl mid.2 second).map fun rest => (rest.1 ++ mid.1, rest.2)
  | _, [], _ => by simp [runSpongeOps]
  | sponge, op :: first, second => by
      simp only [List.cons_append, runSpongeOps, runSpongeOps_append impl _ first second]
      cases spongeOpStep impl sponge op with
      | none => rfl
      | some step =>
        simp only [Option.bind_some]
        cases runSpongeOps impl step.2 first with
        | none => rfl
        | some _ => simp [Function.comp_def]

/-- The final sponge of a concatenation of operations is the final sponge of the second list run
from the final sponge of the first. -/
theorem runSpongeOps_append_map_snd (impl : PartialSpongePermutation U)
    (sponge : CanonicalDuplexSponge U) (first second : List (SpongeOp U)) :
    (runSpongeOps impl sponge (first ++ second)).map Prod.snd =
      ((runSpongeOps impl sponge first).map Prod.snd).bind fun mid =>
        (runSpongeOps impl mid second).map Prod.snd := by
  rw [runSpongeOps_append]
  cases runSpongeOps impl sponge first with
  | none => rfl
  | some _ => simp [Option.map_map, Function.comp_def]

/-- A successful run of `op :: ops` is a successful step of `op` followed by a successful run of
`ops`. -/
theorem runSpongeOps_cons_eq_some {impl : PartialSpongePermutation U}
    {sponge final : CanonicalDuplexSponge U} {op : SpongeOp U} {ops : List (SpongeOp U)}
    {made : List (CanonicalSpongeState U)}
    (h : runSpongeOps impl sponge (op :: ops) = some (made, final)) :
    ∃ stepMade next restMade, spongeOpStep impl sponge op = some (stepMade, next) ∧
      runSpongeOps impl next ops = some (restMade, final) ∧ made = restMade ++ stepMade := by
  obtain ⟨step, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rest, hrun, he⟩ := Option.map_eq_some_iff.mp hrest
  cases he
  exact ⟨step.1, step.2, rest.1, hstep, hrun, rfl⟩

/-- A successful run of a concatenation splits into successful runs of both lists. -/
theorem runSpongeOps_append_eq_some {impl : PartialSpongePermutation U}
    {sponge final : CanonicalDuplexSponge U} {first second : List (SpongeOp U)}
    {made : List (CanonicalSpongeState U)}
    (h : runSpongeOps impl sponge (first ++ second) = some (made, final)) :
    ∃ firstMade mid secondMade, runSpongeOps impl sponge first = some (firstMade, mid) ∧
      runSpongeOps impl mid second = some (secondMade, final) ∧
        made = secondMade ++ firstMade := by
  rw [runSpongeOps_append] at h
  obtain ⟨step, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rest, hrun, he⟩ := Option.map_eq_some_iff.mp hrest
  cases he
  exact ⟨step.1, step.2, rest.1, hstep, hrun, rfl⟩

/-- Absorbing is writing the units one by one. -/
theorem simulateQ_absorb (impl : PartialSpongePermutation U) :
    ∀ (sponge : CanonicalDuplexSponge U) (units : List U),
      simulateQ impl (sponge.absorb units) =
        (runSpongeOps impl sponge (units.map .write)).map Prod.snd
  | _, [] => rfl
  | sponge, unit :: units => by
      rw [DuplexSponge.absorb.eq_2]
      split_ifs with h
      · simp only [simulateQ_bind, simulateQ_HasQuery_query, List.map_cons, runSpongeOps,
          spongeOpStep, h, ite_true]
        cases impl sponge.state with
        | none => rfl
        | some _ =>
          simp only [Option.bind_some, Option.map_some, Option.map_map,
            simulateQ_absorb impl _ units]
          rfl
      · simp only [List.map_cons, runSpongeOps, spongeOpStep, h, ite_false, Option.bind_some,
          Option.map_map, simulateQ_absorb impl _ units]
        rfl

/-- Squeezing `len` units moves the sponge as `len` single-unit squeezes. -/
theorem simulateQ_squeeze (impl : PartialSpongePermutation U) :
    ∀ (sponge : CanonicalDuplexSponge U) (len : Nat),
      (simulateQ impl (sponge.squeeze len)).map Prod.snd =
        (runSpongeOps impl sponge (List.replicate len .read)).map Prod.snd
  | _, 0 => rfl
  | sponge, len + 1 => by
      rw [DuplexSponge.squeeze.eq_2]
      simp only [DuplexSponge.squeezeOne, LawfulMonad.pure_bind]
      split_ifs with h
      · simp only [simulateQ_bind, simulateQ_HasQuery_query, simulateQ_pure, List.replicate_succ,
          runSpongeOps, spongeOpStep, h, ite_true]
        cases impl sponge.state with
        | none => rfl
        | some y =>
          have ih := simulateQ_squeeze impl { state := y, absorbPos := 0, squeezePos := 0 + 1 } len
          simpa [Option.map_map, Function.comp_def, Option.map_eq_bind, Option.bind_assoc] using ih
      · simp only [simulateQ_bind, simulateQ_pure, List.replicate_succ,
          runSpongeOps, spongeOpStep, h, ite_false]
        have ih := simulateQ_squeeze impl
          { state := sponge.state, absorbPos := 0, squeezePos := sponge.squeezePos + 1 } len
        simpa [Option.map_map, Function.comp_def, Option.map_eq_bind, Option.bind_assoc] using ih

/-- The sponge after the statement's hash answer, before the salt. -/
def startSponge (capacity : Vector U (SpongeSize.C U)) : CanonicalDuplexSponge U :=
  { state := ((Vector.replicate (SpongeSize.R U) (0 : U)) ++ capacity).cast (by simp)
    absorbPos := 0
    squeezePos := Fin.last (SpongeSize.R U) }

/-- Absorbing the salt from `startSponge` equals `saltedStart`. -/
theorem saltedStart_eq {δ : Nat} (capacity : Vector U (SpongeSize.C U)) (salt : Vector U δ) :
    saltedStart capacity salt = (startSponge capacity).absorb salt.toList := rfl

/-! ### Cursors, call counts, and pending units -/

/-- Operations of the same shapes from the same cursors make the same number of calls and
reach the same cursors. -/
theorem spongeOpStep_cursors (impl : PartialSpongePermutation U)
    {first second : CanonicalDuplexSponge U} (habsorb : first.absorbPos = second.absorbPos)
    (hsqueeze : first.squeezePos = second.squeezePos) {op₁ op₂ : SpongeOp U}
    (hshape : op₁.shape = op₂.shape) {made₁ made₂ : List (CanonicalSpongeState U)}
    {next₁ next₂ : CanonicalDuplexSponge U}
    (h₁ : spongeOpStep impl first op₁ = some (made₁, next₁))
    (h₂ : spongeOpStep impl second op₂ = some (made₂, next₂)) :
    made₁.length = made₂.length ∧ next₁.absorbPos = next₂.absorbPos ∧
      next₁.squeezePos = next₂.squeezePos := by
  cases op₁ <;> cases op₂ <;> simp only [SpongeOp.shape, reduceCtorEq] at hshape <;>
    simp only [DuplexSponge.spongeOpStep, habsorb, hsqueeze] at h₁ h₂
  · split_ifs at h₁ h₂
    · obtain ⟨_, _, he₁⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨_, _, he₂⟩ := Option.map_eq_some_iff.mp h₂
      cases he₁; cases he₂; exact ⟨rfl, rfl, rfl⟩
    · cases h₁; cases h₂; exact ⟨rfl, rfl, rfl⟩
  · split_ifs at h₁ h₂
    · obtain ⟨_, _, he₁⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨_, _, he₂⟩ := Option.map_eq_some_iff.mp h₂
      cases he₁; cases he₂; exact ⟨rfl, rfl, rfl⟩
    · cases h₁; cases h₂; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, he₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, _, he₂⟩ := Option.map_eq_some_iff.mp h₂
    cases he₁; cases he₂; exact ⟨rfl, rfl, rfl⟩

/-- Runs of operation lists with the same shapes from sponges with the same cursors make the same
number of calls and end with the same cursors. -/
theorem runSpongeOps_cursors (impl : PartialSpongePermutation U) :
    ∀ (ops₁ ops₂ : List (SpongeOp U)) {first second : CanonicalDuplexSponge U}
      {made₁ made₂ : List (CanonicalSpongeState U)} {final₁ final₂ : CanonicalDuplexSponge U},
      first.absorbPos = second.absorbPos → first.squeezePos = second.squeezePos →
        ops₁.map SpongeOp.shape = ops₂.map SpongeOp.shape →
          runSpongeOps impl first ops₁ = some (made₁, final₁) →
            runSpongeOps impl second ops₂ = some (made₂, final₂) →
              made₁.length = made₂.length ∧ final₁.absorbPos = final₂.absorbPos ∧
                final₁.squeezePos = final₂.squeezePos
  | [], [], _, _, _, _, _, _, habsorb, hsqueeze, _, h₁, h₂ => by
      cases h₁; cases h₂; exact ⟨rfl, habsorb, hsqueeze⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, hshape, _, _ => by simp at hshape
  | _ :: _, [], _, _, _, _, _, _, _, _, hshape, _, _ => by simp at hshape
  | op₁ :: ops₁, op₂ :: ops₂, _, _, _, _, _, _, habsorb, hsqueeze, hshape, h₁, h₂ => by
      simp only [List.map_cons, List.cons.injEq] at hshape
      obtain ⟨step₁, hstep₁, hrest₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨rest₁, hrun₁, he₁⟩ := Option.map_eq_some_iff.mp hrest₁
      obtain ⟨step₂, hstep₂, hrest₂⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨rest₂, hrun₂, he₂⟩ := Option.map_eq_some_iff.mp hrest₂
      cases he₁; cases he₂
      obtain ⟨hlen, habsorb', hsqueeze'⟩ :=
        spongeOpStep_cursors impl habsorb hsqueeze hshape.1 hstep₁ hstep₂
      obtain ⟨hlen', habsorb'', hsqueeze''⟩ :=
        runSpongeOps_cursors impl ops₁ ops₂ habsorb' hsqueeze' hshape.2 hrun₁ hrun₂
      exact ⟨by simp [hlen, hlen'], habsorb'', hsqueeze''⟩

private theorem spongeOpStep_write_squeezePos {impl : PartialSpongePermutation U}
    {sponge next : CanonicalDuplexSponge U} {unit : U} {made : List (CanonicalSpongeState U)}
    (h : spongeOpStep impl sponge (.write unit) = some (made, next)) :
    next.squeezePos = Fin.last _ := by
  simp only [DuplexSponge.spongeOpStep] at h
  split_ifs at h
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he; rfl
  · cases h; rfl

/-- A nonempty write, or a write starting with a full squeeze cursor, ends with a full squeeze
cursor. -/
theorem runSpongeOps_write_squeezePos (impl : PartialSpongePermutation U) :
    ∀ (units : List U) {sponge final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      runSpongeOps impl sponge (units.map .write) = some (made, final) →
        (units ≠ [] ∨ sponge.squeezePos = Fin.last _) → final.squeezePos = Fin.last _
  | [], _, _, _, h, hcase => by
      cases h
      exact hcase.resolve_left (by simp)
  | _ :: units, _, _, _, h, _ => by
      obtain ⟨_, _, _, hstep, hrun, -⟩ := runSpongeOps_cons_eq_some h
      exact runSpongeOps_write_squeezePos impl units hrun
        (Or.inr (spongeOpStep_write_squeezePos hstep))

/-- Squeezing `count` units makes enough permutation calls to cover them. -/
theorem runSpongeOps_read_calls (impl : PartialSpongePermutation U) :
    ∀ (count : Nat) {sponge final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      runSpongeOps impl sponge (List.replicate count .read) = some (made, final) →
        count + sponge.squeezePos ≤ SpongeSize.R U + made.length * SpongeSize.R U
  | 0, sponge, _, _, h => by
      cases h
      have := sponge.squeezePos.is_le
      simp only [Nat.zero_add]
      omega
  | count + 1, sponge, _, _, h => by
      obtain ⟨stepMade, next, restMade, hstep, hrun, rfl⟩ := runSpongeOps_cons_eq_some h
      have ih := runSpongeOps_read_calls impl count hrun
      simp only [DuplexSponge.spongeOpStep] at hstep
      split_ifs at hstep with hsqueeze
      · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hstep
        cases he
        have hone : ((0 + 1 : Fin (SpongeSize.R U + 1)) : ℕ) = 1 := by
          rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def])]; rfl
        simp only [hone] at ih
        simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        omega
      · cases hstep
        have hlt : sponge.squeezePos < Fin.last _ := by
          rw [Fin.lt_def]; have := sponge.squeezePos.is_le; simp; omega
        simp only [Fin.val_add_one_of_lt hlt] at ih
        simp only [List.length_append, List.length_nil, Nat.add_zero]
        omega

/-- Executing `count` raw permutation operations makes exactly `count` permutation calls. -/
theorem runSpongeOps_permute_calls (impl : PartialSpongePermutation U) :
    ∀ (count : Nat) {sponge final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      runSpongeOps impl sponge (List.replicate count .permute) = some (made, final) →
        made.length = count
  | 0, _, _, _, h => by cases h; rfl
  | count + 1, _, _, _, h => by
      obtain ⟨_, _, _, hstep, hrun, rfl⟩ := runSpongeOps_cons_eq_some h
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hstep
      cases he
      simp [runSpongeOps_permute_calls impl count hrun]

/-- Reaching a challenge node is running `Codec.opsToChallenge`. -/
theorem Codec.simulateQ_spongeToChallenge (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U)
      (node : ChallengeNode plainRoles protocol) (sponge : CanonicalDuplexSponge U),
      simulateQ impl (spongeToChallenge protocol codec node sponge) =
        (runSpongeOps impl sponge (Codec.opsToChallenge codec node)).map Prod.snd
  | .pure _, _, node, _ => node.val.elim
  | .liftBind (.message _) _, _, ⟨.inl (), h⟩, _ => nomatch h
  | .liftBind (.message _) _, codec, ⟨.inr ⟨move, node⟩, h⟩, sponge => by
      rw [Codec.opsToChallenge, runSpongeOps_append_map_snd, ← simulateQ_absorb]
      change simulateQ impl (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ move).toList >>=
        fun mid => spongeToChallenge _ (codec.child move) ⟨node, h⟩ mid) = _
      rw [simulateQ_bind]
      exact congrArg _ (funext fun mid => Codec.simulateQ_spongeToChallenge impl _ _ mid)
  | .liftBind (.challenge _) _, _, ⟨.inl (), _⟩, _ => rfl
  | .liftBind (.challenge _) _, codec, ⟨.inr ⟨⟨⟩, node⟩, h⟩, sponge => by
      rw [Codec.opsToChallenge, runSpongeOps_append_map_snd, ← simulateQ_squeeze]
      change simulateQ impl (sponge.squeeze (codec.challengeSize ⟨.inl (), rfl⟩) >>=
        fun out => spongeToChallenge _ (codec.child ()) ⟨node, h⟩ out.2) = _
      rw [simulateQ_bind, Option.bind_map]
      exact congrArg _ (funext fun out => Codec.simulateQ_spongeToChallenge impl _ _ out.2)

/-- For an aligned codec, the operations of a challenge end with a full squeeze cursor, given a
full squeeze cursor at the start when `fresh` holds. -/
theorem Codec.runSpongeOps_opsToChallenge_squeezePos (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U) (fresh : Bool)
      (node : ChallengeNode plainRoles protocol)
      {sponge final : CanonicalDuplexSponge U} {made : List (CanonicalSpongeState U)},
      Codec.AlignedFrom protocol fresh codec → (fresh = true → sponge.squeezePos = Fin.last _) →
        runSpongeOps impl sponge (Codec.opsToChallenge codec node) = some (made, final) →
          final.squeezePos = Fin.last _
  | .pure _, _, _, node, _, _, _, _, _, _ => node.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl (), h⟩, _, _, _, _, _, _ => nomatch h
  | .liftBind (.message _) _, codec, fresh, ⟨.inr ⟨move, node⟩, h⟩, _, _, _,
      haligned, hfresh, hrun => by
      obtain ⟨_, mid, _, hwrite, hrest, -⟩ := runSpongeOps_append_eq_some hrun
      refine Codec.runSpongeOps_opsToChallenge_squeezePos impl (codec.child move) _ ⟨node, h⟩
        (haligned move) (fun hmid => runSpongeOps_write_squeezePos impl _ hwrite ?_) hrest
      by_cases hsize : 0 < codec.messageSize ⟨.inl (), rfl⟩
      · left
        intro hnil
        have hlen := congrArg List.length hnil
        rw [Vector.length_toList, List.length_nil] at hlen
        exact absurd hlen (Nat.ne_of_gt hsize)
      · right
        simp only [hsize, decide_false, Bool.or_false] at hmid
        exact hfresh hmid
  | .liftBind (.challenge _) _, _, _, ⟨.inl (), _⟩, _, _, _, haligned, hfresh, hrun => by
      cases hrun
      exact hfresh haligned.1
  | .liftBind (.challenge _) _, codec, _, ⟨.inr ⟨⟨⟩, node⟩, h⟩, _, _, _,
      haligned, _, hrun => by
      obtain ⟨_, _, _, _, hrest, -⟩ := runSpongeOps_append_eq_some hrun
      exact Codec.runSpongeOps_opsToChallenge_squeezePos impl (codec.child ()) false ⟨node, h⟩
        haligned.2 (fun h => nomatch h) hrest

/-- A squeeze of `size` units from a full squeeze cursor makes more than `block` calls when
`block * R < size`. -/
theorem lt_calls_of_reads (impl : PartialSpongePermutation U) {size block : Nat}
    {sponge final : CanonicalDuplexSponge U} {made : List (CanonicalSpongeState U)}
    {rest : List (SpongeOp U)} (hsqueeze : sponge.squeezePos = Fin.last _)
    (hblock : block * SpongeSize.R U < size)
    (hrun : runSpongeOps impl sponge (List.replicate size .read ++ rest) = some (made, final)) :
    block < made.length := by
  obtain ⟨readMade, _, restMade, hreads, -, rfl⟩ := runSpongeOps_append_eq_some hrun
  have hcount := runSpongeOps_read_calls impl size hreads
  rw [hsqueeze, Fin.val_last] at hcount
  have : block * SpongeSize.R U < readMade.length * SpongeSize.R U := by omega
  have := Nat.lt_of_mul_lt_mul_right this
  simp only [List.length_append]
  omega

end Sponge

end Interactive.DuplexSponge
