/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SSimulator
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticCodec

/-!
# Parsing honest squeeze inputs

`honestSqueezeInput` evaluates the sponge code against a lazy sponge table. This file
shows that, outside a capacity collision, the evaluation is stable under table growth and that
an honest input determines its squeeze key for a static codec with aligned challenges.

An honest evaluation is replayed as a list of unit-level operations (`SpongeOp`): written units,
squeezed units and the raw permutation calls of the key's block. `runSpongeOps` returns the
inputs of all permutation calls, newest first.

* Stability (`honestSqueezeInput_append`): if every newer entry was sampled at a fresh query
  (`SpongeTable.QueriesFresh`) and the table is collision free, cached answers never change.
* Chains (`HonestSpongeChain.unique`): the capacity of every call input is the sampled capacity
  of the hash answer or of the previous forward answer. Collision freedom makes sampled
  capacities pairwise distinct, so a call input determines the statement and all earlier calls.
* Call counts: with fixed message and challenge
  sizes, and every challenge starting with a full squeeze cursor (`StaticCodec.ChallengesAligned`),
  the number of calls determines the challenge position and the block.
* Lockstep replay: two runs with the same operation shapes, the same
  calls and the same final state wrote the same units.

Together they give `StaticCodec.honestSqueezeInput_injective` and the parser characterization
`StaticCodec.parseSqueezeKey_eq_some_iff`.

Alignment follows from the round conditions `NondegenerateRounds` of the zero-knowledge proof on
schedules whose message types are inhabited
(`StaticCodec.challengesAligned_of_nondegenerateRounds`).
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

namespace StaticCodec

/-- The operations that `spongeToChallenge` performs before a challenge node: write the encoded
messages and squeeze the earlier challenges. -/
def opsToChallenge : (schedule : StaticProtocol) → StaticCodec U schedule →
    ChallengeNode plainRoles schedule.toProtocol → List (SpongeOp U)
  | .done, .done, node => node.val.elim
  | .message _ _, .message _ _ _ _, ⟨.inl (), h⟩ => nomatch h
  | .message _ tail, .message _ encode _ next, ⟨.inr ⟨move, node⟩, h⟩ =>
      (encode move).toList.map .write ++ opsToChallenge tail next ⟨node, h⟩
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩ => []
  | .challenge _ tail, .challenge size _ _ next, ⟨.inr ⟨⟨⟩, node⟩, h⟩ =>
      List.replicate size .read ++ opsToChallenge tail next ⟨node, h⟩

/-- The operations of an honest evaluation up to the call named by a squeeze key: write the salt,
reach the challenge node, then make `key.block` raw permutation calls. -/
def opsToKey {δ : Nat} (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) : List (SpongeOp U) :=
  key.salt.toList.map .write ++ opsToChallenge schedule sc key.node ++
    List.replicate key.block .permute

/-- Alignment of the remaining schedule when `fresh` records whether the squeeze cursor is known
to be full: every challenge needs `fresh`, a message of positive size sets it, and a challenge
clears it. -/
def AlignedFrom : {schedule : StaticProtocol} → Bool → StaticCodec U schedule → Prop
  | _, _, .done => True
  | _, fresh, .message size _ _ next => AlignedFrom (fresh || decide (0 < size)) next
  | _, fresh, .challenge _ _ _ next => fresh = true ∧ AlignedFrom false next

/-- Each challenge starts with a full squeeze cursor: it is the first challenge, or a message of
positive encoded size precedes it since the previous challenge. -/
def ChallengesAligned {schedule : StaticProtocol} (sc : StaticCodec U schedule) : Prop :=
  sc.AlignedFrom true

/-- Every message type of a static schedule is inhabited. -/
def _root_.Interactive.DuplexSponge.StaticProtocol.MessagesInhabited : StaticProtocol → Prop
  | .done => True
  | .message X tail => Nonempty X ∧ tail.MessagesInhabited
  | .challenge _ tail => tail.MessagesInhabited

private theorem alternatingSchedule_of_message {X : Type} {tail : StaticProtocol}
    (h : alternatingSchedule (.message X tail)) : alternatingSchedule tail := by
  cases tail with
  | done => trivial
  | message => exact h.elim
  | challenge => exact h

private theorem alternatingSchedule_of_challenge {C : Type} {tail : StaticProtocol}
    (h : alternatingSchedule (.challenge C tail)) : alternatingSchedule tail := by
  cases tail with
  | done => trivial
  | message => exact h
  | challenge => exact h.elim

/-- On a schedule with inhabited message types, the round conditions of `NondegenerateRounds`
imply alignment: alternation puts a message between two challenges, and that message has
positive size. Inhabited message types are needed because `NondegenerateRounds` constrains only
the codec nodes reachable through some message, so a position below an empty message type is
unconstrained. The converse fails: two adjacent messages before a challenge are aligned but do
not alternate. -/
theorem challengesAligned_of_nondegenerateRounds : ∀ {schedule : StaticProtocol}
    (sc : StaticCodec U schedule), schedule.MessagesInhabited →
      NondegenerateRounds schedule (toCodec schedule sc) → sc.ChallengesAligned
  | _, .done, _, _ => trivial
  | _, .message size _ _ next, ⟨⟨x⟩, hinh⟩, ⟨halt, hpos⟩ => by
      have hsize : 0 < size := hpos ⟨.inl (), rfl⟩
      have htail := challengesAligned_of_nondegenerateRounds next hinh
        ⟨alternatingSchedule_of_message halt, fun node => hpos ⟨.inr ⟨x, node.1⟩, node.2⟩⟩
      simpa [ChallengesAligned, AlignedFrom] using htail
  | _, .challenge _ _ _ .done, _, _ => ⟨rfl, trivial⟩
  | _, .challenge _ _ _ (.challenge _ _ _ _), _, ⟨halt, _⟩ => halt.elim
  | _, .challenge _ _ _ (.message size _ _ next), ⟨⟨x⟩, hinh⟩, ⟨halt, hpos⟩ => by
      have hsize : 0 < size := hpos ⟨.inr ⟨⟨⟩, .inl ()⟩, rfl⟩
      have htail := challengesAligned_of_nondegenerateRounds next hinh
        ⟨alternatingSchedule_of_message (alternatingSchedule_of_challenge halt),
          fun node => hpos ⟨.inr ⟨⟨⟩, .inr ⟨x, node.1⟩⟩, node.2⟩⟩
      refine ⟨rfl, ?_⟩
      simpa [ChallengesAligned, AlignedFrom, hsize] using htail

/-- Challenge nodes at the same position have operations of the same shapes. -/
theorem map_shape_opsToChallenge :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule)
      (node₁ node₂ : ChallengeNode plainRoles schedule.toProtocol),
      schedule.challengePosition node₁ = schedule.challengePosition node₂ →
        (opsToChallenge schedule sc node₁).map SpongeOp.shape =
          (opsToChallenge schedule sc node₂).map SpongeOp.shape
  | .done, .done, node, _, _ => node.val.elim
  | .message _ _, .message _ _ _ _, ⟨.inl (), h⟩, _, _ => nomatch h
  | .message _ _, .message _ _ _ _, _, ⟨.inl (), h⟩, _ => nomatch h
  | .message _ tail, .message size encode _ next, ⟨.inr ⟨move₁, node₁⟩, h₁⟩,
      ⟨.inr ⟨move₂, node₂⟩, h₂⟩, hposition => by
      simp only [opsToChallenge, List.map_append, SpongeOp.map_shape_write, Vector.length_toList]
      rw [map_shape_opsToChallenge tail next ⟨node₁, h₁⟩ ⟨node₂, h₂⟩ hposition]
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩, ⟨.inl (), _⟩, _ => rfl
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩, ⟨.inr ⟨⟨⟩, _⟩, _⟩, hposition =>
      absurd hposition.symm (Fin.succ_ne_zero _)
  | .challenge _ _, .challenge _ _ _ _, ⟨.inr ⟨⟨⟩, _⟩, _⟩, ⟨.inl (), _⟩, hposition =>
      absurd hposition (Fin.succ_ne_zero _)
  | .challenge _ tail, .challenge size _ _ next, ⟨.inr ⟨⟨⟩, node₁⟩, h₁⟩,
      ⟨.inr ⟨⟨⟩, node₂⟩, h₂⟩, hposition => by
      simp only [opsToChallenge, List.map_append]
      rw [map_shape_opsToChallenge tail next ⟨node₁, h₁⟩ ⟨node₂, h₂⟩
        (Fin.succ_injective _ hposition)]

/-- A challenge position and the operations before it determine the challenge node. -/
private theorem node_eq_of_opsToChallenge_eq :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule)
      (node₁ node₂ : ChallengeNode plainRoles schedule.toProtocol),
      schedule.challengePosition node₁ = schedule.challengePosition node₂ →
        opsToChallenge schedule sc node₁ = opsToChallenge schedule sc node₂ → node₁ = node₂
  | .done, .done, node, _, _, _ => node.val.elim
  | .message _ _, .message _ _ _ _, ⟨.inl (), h⟩, _, _, _ => nomatch h
  | .message _ _, .message _ _ _ _, _, ⟨.inl (), h⟩, _, _ => nomatch h
  | .message _ tail, .message size encode injective next, ⟨.inr ⟨move₁, node₁⟩, h₁⟩,
      ⟨.inr ⟨move₂, node₂⟩, h₂⟩, hposition, hops => by
      simp only [opsToChallenge] at hops
      obtain ⟨hwrite, hrest⟩ := List.append_inj hops (by simp)
      have hunits := List.map_injective_iff.mpr (fun _ _ h => SpongeOp.write.inj h) hwrite
      have hmove := injective (Vector.toList_inj.mp hunits)
      subst hmove
      have hnode := node_eq_of_opsToChallenge_eq tail next ⟨node₁, h₁⟩ ⟨node₂, h₂⟩ hposition hrest
      cases hnode
      rfl
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩, ⟨.inl (), _⟩, _, _ => rfl
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩, ⟨.inr ⟨⟨⟩, _⟩, _⟩, hposition, _ =>
      absurd hposition.symm (Fin.succ_ne_zero _)
  | .challenge _ _, .challenge _ _ _ _, ⟨.inr ⟨⟨⟩, _⟩, _⟩, ⟨.inl (), _⟩, hposition, _ =>
      absurd hposition (Fin.succ_ne_zero _)
  | .challenge _ tail, .challenge size _ _ next, ⟨.inr ⟨⟨⟩, node₁⟩, h₁⟩,
      ⟨.inr ⟨⟨⟩, node₂⟩, h₂⟩, hposition, hops => by
      simp only [opsToChallenge, List.append_cancel_left_eq] at hops
      have hnode := node_eq_of_opsToChallenge_eq tail next ⟨node₁, h₁⟩ ⟨node₂, h₂⟩
        (Fin.succ_injective _ hposition) hops
      cases hnode
      rfl

end StaticCodec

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
private theorem simulateQ_eq_some_of_extends {α : Type} {first second : PartialSpongePermutation U}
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
  | sponge, [], second => by
      simp [runSpongeOps]
  | sponge, op :: first, second => by
      simp only [List.cons_append, runSpongeOps, runSpongeOps_append impl _ first second]
      cases spongeOpStep impl sponge op with
      | none => rfl
      | some step =>
        simp only [Option.bind_some]
        cases runSpongeOps impl step.2 first with
        | none => rfl
        | some mid => simp [Function.comp_def]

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
  | some mid => simp [Option.map_map, Function.comp_def]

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
  | sponge, [] => rfl
  | sponge, unit :: units => by
      rw [DuplexSponge.absorb.eq_2]
      split_ifs with h
      · simp only [simulateQ_bind, simulateQ_HasQuery_query, List.map_cons, runSpongeOps,
          spongeOpStep, h, ite_true]
        cases impl sponge.state with
        | none => rfl
        | some y =>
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
  | sponge, 0 => rfl
  | sponge, len + 1 => by
      rw [DuplexSponge.squeeze.eq_2]
      split_ifs with h <;> simp only at h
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

private theorem saltedStart_eq {δ : Nat} (capacity : Vector U (SpongeSize.C U))
    (salt : Vector U δ) :
    saltedStart capacity salt = (startSponge capacity).absorb salt.toList := rfl

/-! ### Cursors and call counts -/

/-- Operations of the same shapes from the same cursors make the same number of calls and
reach the same cursors. -/
private theorem spongeOpStep_cursors (impl : PartialSpongePermutation U)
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
private theorem runSpongeOps_read_calls (impl : PartialSpongePermutation U) :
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

private theorem runSpongeOps_permute_calls (impl : PartialSpongePermutation U) :
    ∀ (count : Nat) {sponge final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      runSpongeOps impl sponge (List.replicate count .permute) = some (made, final) →
        made.length = count
  | 0, _, _, _, h => by cases h; rfl
  | count + 1, _, _, _, h => by
      obtain ⟨stepMade, next, restMade, hstep, hrun, rfl⟩ := runSpongeOps_cons_eq_some h
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hstep
      cases he
      simp [runSpongeOps_permute_calls impl count hrun]

/-! ### Lockstep replay -/

/-- Two sponges with the same cursors whose states can differ only in pending written units:
rate positions below the absorb cursor, and only while the squeeze cursor is full. -/
structure PendingAgree (first second : CanonicalDuplexSponge U) : Prop where
  absorbPos : first.absorbPos = second.absorbPos
  squeezePos : first.squeezePos = second.squeezePos
  pending : ∀ (index : Nat) (h : index < SpongeSize.N U), (first.absorbPos : ℕ) ≤ index →
    first.state[index] = second.state[index]
  settled : (first.squeezePos : ℕ) ≠ SpongeSize.R U → first.state = second.state

private theorem PendingAgree.of_eq {first second : CanonicalDuplexSponge U} (h : first = second) :
    PendingAgree first second := by
  subst h
  exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- One lockstep operation. Equal permutation inputs keep the sponges in agreement, and equal
next states recover the operation and the earlier state. -/
private theorem spongeOpStep_agree (impl : PartialSpongePermutation U)
    {first second : CanonicalDuplexSponge U} (hagree : PendingAgree first second)
    {op₁ op₂ : SpongeOp U} (hshape : op₁.shape = op₂.shape)
    {made : List (CanonicalSpongeState U)} {next₁ next₂ : CanonicalDuplexSponge U}
    (h₁ : spongeOpStep impl first op₁ = some (made, next₁))
    (h₂ : spongeOpStep impl second op₂ = some (made, next₂)) :
    PendingAgree next₁ next₂ ∧
      (next₁.state = next₂.state → op₁ = op₂ ∧ first.state = second.state) := by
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
      refine ⟨⟨rfl, rfl, fun index h hindex => ?_, fun hne => absurd (Fin.val_last _) hne⟩,
        fun heq => ?_⟩
      · have hone : ((1 : Fin (SpongeSize.R U + 1)) : ℕ) = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt]
          have := SpongeSize.R_pos U
          omega
        simp only [hone] at hindex
        simp only
        rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
      · have := congrArg (fun state : CanonicalSpongeState U => state[0]'(SpongeSize.N_pos U)) heq
        simp only [Vector.getElem_set_self] at this
        exact ⟨congrArg _ this, hstate.symm⟩
    · cases h₁
      cases h₂
      have hlt : (absorb : ℕ) < SpongeSize.R U := by
        have := absorb.isLt; omega
      have hsucc : ((absorb + 1 : Fin (SpongeSize.R U + 1)) : ℕ) = absorb + 1 :=
        Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact hlt)
      refine ⟨⟨rfl, rfl, fun index h hindex => ?_, fun hne => absurd (Fin.val_last _) hne⟩,
        fun heq => ?_⟩
      · simp only [hsucc] at hindex
        simp only
        rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
        exact hpending index h (by omega)
      · simp only at heq
        have hunit := congrArg (fun state : CanonicalSpongeState U =>
          state[(absorb : ℕ)]'(by
            have := absorb.isLt; have := SpongeSize.R_lt_N (U := U); omega)) heq
        simp only [Vector.getElem_set_self] at hunit
        refine ⟨congrArg _ hunit, Vector.ext fun index h => ?_⟩
        by_cases hindex : index = absorb
        · exact hpending index h (by omega)
        · have := congrArg (fun state : CanonicalSpongeState U => state[index]'h) heq
          rwa [Vector.getElem_set_ne _ _ (Ne.symm hindex),
            Vector.getElem_set_ne _ _ (Ne.symm hindex)] at this
  case read.read =>
    split_ifs at h₁ h₂ with hsqueeze
    · obtain ⟨output₁, houtput₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨output₂, houtput₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
      cases he₁
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he₂
      obtain ⟨hstate, rfl⟩ := he₂
      rw [hstate, houtput₁, Option.some.injEq] at houtput₂
      subst houtput₂
      exact ⟨PendingAgree.of_eq rfl, fun _ => ⟨rfl, hstate.symm⟩⟩
    · cases h₁
      cases h₂
      have hstate := hsettled hsqueeze
      subst hstate
      exact ⟨PendingAgree.of_eq rfl, fun _ => ⟨rfl, rfl⟩⟩
  case permute.permute =>
    obtain ⟨output₁, houtput₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨output₂, houtput₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
    cases he₁
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he₂
    obtain ⟨hstate, rfl⟩ := he₂
    rw [hstate, houtput₁, Option.some.injEq] at houtput₂
    subst houtput₂
    exact ⟨PendingAgree.of_eq rfl, fun _ => ⟨rfl, hstate.symm⟩⟩

/-- Two runs of operations with the same shapes, the same permutation inputs and the same final
state perform the same operations. -/
private theorem runSpongeOps_lockstep (impl : PartialSpongePermutation U) :
    ∀ (ops₁ ops₂ : List (SpongeOp U)) {first second final₁ final₂ : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      PendingAgree first second → ops₁.map SpongeOp.shape = ops₂.map SpongeOp.shape →
        runSpongeOps impl first ops₁ = some (made, final₁) →
          runSpongeOps impl second ops₂ = some (made, final₂) →
            final₁.state = final₂.state → ops₁ = ops₂ ∧ first.state = second.state
  | [], [], _, _, _, _, _, _, _, h₁, h₂, hfinal => by
      cases h₁; cases h₂; exact ⟨rfl, hfinal⟩
  | [], _ :: _, _, _, _, _, _, _, hshape, _, _, _ => by simp at hshape
  | _ :: _, [], _, _, _, _, _, _, hshape, _, _, _ => by simp at hshape
  | op₁ :: ops₁, op₂ :: ops₂, _, _, _, _, _, hagree, hshape, h₁, h₂, hfinal => by
      simp only [List.map_cons, List.cons.injEq] at hshape
      obtain ⟨stepMade₁, next₁, restMade₁, hstep₁, hrun₁, hmade₁⟩ := runSpongeOps_cons_eq_some h₁
      obtain ⟨stepMade₂, next₂, restMade₂, hstep₂, hrun₂, hmade₂⟩ := runSpongeOps_cons_eq_some h₂
      obtain ⟨hlen, -, -⟩ := spongeOpStep_cursors impl hagree.absorbPos hagree.squeezePos
        hshape.1 hstep₁ hstep₂
      obtain ⟨hrest, hstepMade⟩ := List.append_inj' (hmade₁.symm.trans hmade₂) hlen
      subst hrest hstepMade
      obtain ⟨hagree', hback⟩ := spongeOpStep_agree impl hagree hshape.1 hstep₁ hstep₂
      obtain ⟨hops, hstate⟩ := runSpongeOps_lockstep impl ops₁ ops₂ hagree' hshape.2 hrun₁ hrun₂
        hfinal
      obtain ⟨hop, hfirst⟩ := hback hstate
      exact ⟨by rw [hop, hops], hfirst⟩

namespace StaticCodec

/-- Reaching a challenge node is running `opsToChallenge`. -/
private theorem simulateQ_spongeToChallenge (impl : PartialSpongePermutation U) :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule)
      (node : ChallengeNode plainRoles schedule.toProtocol) (sponge : CanonicalDuplexSponge U),
      simulateQ impl (spongeToChallenge schedule.toProtocol (StaticCodec.toCodec schedule sc) node
        sponge) = (runSpongeOps impl sponge (StaticCodec.opsToChallenge schedule sc node)).map
          Prod.snd
  | .done, .done, node, _ => node.val.elim
  | .message _ _, .message _ _ _ _, ⟨.inl (), h⟩, _ => nomatch h
  | .message _ tail, .message _ encode _ next, ⟨.inr ⟨move, node⟩, h⟩, sponge => by
      rw [StaticCodec.opsToChallenge, runSpongeOps_append_map_snd, ← simulateQ_absorb]
      change simulateQ impl (sponge.absorb (encode move).toList >>= fun mid =>
        spongeToChallenge tail.toProtocol (StaticCodec.toCodec tail next) ⟨node, h⟩ mid) = _
      rw [simulateQ_bind]
      exact congrArg _ (funext fun mid => simulateQ_spongeToChallenge impl tail next _ mid)
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩, sponge => by
      rfl
  | .challenge _ tail, .challenge size _ _ next, ⟨.inr ⟨⟨⟩, node⟩, h⟩, sponge => by
      rw [StaticCodec.opsToChallenge, runSpongeOps_append_map_snd, ← simulateQ_squeeze]
      change simulateQ impl (sponge.squeeze size >>= fun out =>
        spongeToChallenge tail.toProtocol (StaticCodec.toCodec tail next) ⟨node, h⟩ out.2) = _
      rw [simulateQ_bind, Option.bind_map]
      exact congrArg _ (funext fun out => simulateQ_spongeToChallenge impl tail next _ out.2)

/-- For an aligned codec, the operations of a challenge end with a full squeeze cursor, given a
full squeeze cursor at the start when `fresh` holds. -/
theorem runSpongeOps_opsToChallenge_squeezePos (impl : PartialSpongePermutation U) :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule) (fresh : Bool)
      (node : ChallengeNode plainRoles schedule.toProtocol)
      {sponge final : CanonicalDuplexSponge U} {made : List (CanonicalSpongeState U)},
      sc.AlignedFrom fresh → (fresh = true → sponge.squeezePos = Fin.last _) →
        runSpongeOps impl sponge (opsToChallenge schedule sc node) = some (made, final) →
          final.squeezePos = Fin.last _
  | .done, .done, _, node, _, _, _, _, _, _ => node.val.elim
  | .message _ _, .message _ _ _ _, _, ⟨.inl (), h⟩, _, _, _, _, _, _ => nomatch h
  | .message _ tail, .message size encode _ next, fresh, ⟨.inr ⟨move, node⟩, h⟩, sponge, _, _,
      haligned, hfresh, hrun => by
      obtain ⟨_, mid, _, hwrite, hrest, -⟩ := runSpongeOps_append_eq_some hrun
      refine runSpongeOps_opsToChallenge_squeezePos impl tail next _ ⟨node, h⟩ haligned
        (fun hmid => runSpongeOps_write_squeezePos impl _ hwrite ?_) hrest
      by_cases hsize : 0 < size
      · left
        intro hnil
        have := congrArg List.length hnil
        simp at this
        omega
      · right
        simp only [hsize, decide_false, Bool.or_false] at hmid
        exact hfresh hmid
  | .challenge _ _, .challenge _ _ _ _, _, ⟨.inl (), _⟩, _, _, _, haligned, hfresh, hrun => by
      cases hrun
      exact hfresh haligned.1
  | .challenge _ tail, .challenge size _ _ next, _, ⟨.inr ⟨⟨⟩, node⟩, h⟩, _, _, _,
      haligned, _, hrun => by
      obtain ⟨_, _, _, _, hrest, -⟩ := runSpongeOps_append_eq_some hrun
      exact runSpongeOps_opsToChallenge_squeezePos impl tail next false ⟨node, h⟩ haligned.2
        (fun h => nomatch h) hrest

/-- A squeeze of `size` units from a full squeeze cursor makes more than `block` calls when
`block * R < size`. -/
private theorem lt_calls_of_reads (impl : PartialSpongePermutation U) {size block : Nat}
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

/-- With aligned challenges, the number of permutation calls up to a block determines the
challenge position and the block. -/
private theorem position_eq_of_calls_length_eq (impl : PartialSpongePermutation U) :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule) (fresh : Bool)
      (node₁ node₂ : ChallengeNode plainRoles schedule.toProtocol) (block₁ block₂ : Nat)
      {sponge₁ sponge₂ final₁ final₂ : CanonicalDuplexSponge U}
      {made₁ made₂ : List (CanonicalSpongeState U)},
      sc.AlignedFrom fresh → (fresh = true → sponge₁.squeezePos = Fin.last _) →
      sponge₁.absorbPos = sponge₂.absorbPos → sponge₁.squeezePos = sponge₂.squeezePos →
      block₁ * SpongeSize.R U < (toCodec schedule sc).challengeSize node₁ →
      block₂ * SpongeSize.R U < (toCodec schedule sc).challengeSize node₂ →
      runSpongeOps impl sponge₁ (opsToChallenge schedule sc node₁ ++
        List.replicate block₁ .permute) = some (made₁, final₁) →
      runSpongeOps impl sponge₂ (opsToChallenge schedule sc node₂ ++
        List.replicate block₂ .permute) = some (made₂, final₂) →
      made₁.length = made₂.length →
      schedule.challengePosition node₁ = schedule.challengePosition node₂ ∧ block₁ = block₂
  | .done, .done, _, node, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => node.val.elim
  | .message _ _, .message _ _ _ _, _, ⟨.inl (), h⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _ => nomatch h
  | .message _ _, .message _ _ _ _, _, _, ⟨.inl (), h⟩, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _ => nomatch h
  | .message _ tail, .message size encode _ next, fresh, ⟨.inr ⟨move₁, node₁⟩, h₁⟩,
      ⟨.inr ⟨move₂, node₂⟩, h₂⟩, block₁, block₂, sponge₁, sponge₂, _, _, _, _,
      haligned, hfresh, habsorb, hsqueeze, hblock₁, hblock₂, hrun₁, hrun₂, hlen => by
      simp only [opsToChallenge, List.append_assoc] at hrun₁ hrun₂
      obtain ⟨writeMade₁, mid₁, restMade₁, hwrite₁, hrest₁, rfl⟩ :=
        runSpongeOps_append_eq_some hrun₁
      obtain ⟨writeMade₂, mid₂, restMade₂, hwrite₂, hrest₂, rfl⟩ :=
        runSpongeOps_append_eq_some hrun₂
      obtain ⟨hwriteLen, habsorb', hsqueeze'⟩ := runSpongeOps_cursors impl _ _ habsorb hsqueeze
        (by simp only [SpongeOp.map_shape_write, Vector.length_toList])
        hwrite₁ hwrite₂
      have hfresh' : (fresh || decide (0 < size)) = true → mid₁.squeezePos = Fin.last _ := by
        intro hmid
        refine runSpongeOps_write_squeezePos impl _ hwrite₁ ?_
        by_cases hsize : 0 < size
        · left
          intro hnil
          have := congrArg List.length hnil
          simp at this
          omega
        · right
          simp only [hsize, decide_false, Bool.or_false] at hmid
          exact hfresh hmid
      simp only [List.length_append] at hlen
      exact position_eq_of_calls_length_eq impl tail next _ ⟨node₁, h₁⟩ ⟨node₂, h₂⟩ block₁ block₂
        haligned hfresh' habsorb' hsqueeze' hblock₁ hblock₂ hrest₁ hrest₂ (by omega)
  | .challenge _ _, .challenge _ _ _ _, _, ⟨.inl (), _⟩, ⟨.inl (), _⟩, block₁, block₂,
      _, _, _, _, _, _, _, _, _, _, _, _, hrun₁, hrun₂, hlen => by
      have h₁ := runSpongeOps_permute_calls impl block₁ hrun₁
      have h₂ := runSpongeOps_permute_calls impl block₂ hrun₂
      exact ⟨rfl, by omega⟩
  | .challenge _ tail, .challenge size _ _ next, _, ⟨.inl (), _⟩, ⟨.inr ⟨⟨⟩, node₂⟩, h₂⟩,
      block₁, _, _, _, _, _, _, _, haligned, hfresh, _, hsqueeze, hblock₁, _, hrun₁, hrun₂,
      hlen => by
      have h₁ := runSpongeOps_permute_calls impl block₁ hrun₁
      have hlt := lt_calls_of_reads impl (size := size) (hsqueeze ▸ hfresh haligned.1) hblock₁
        (by simpa only [opsToChallenge, List.append_assoc] using hrun₂)
      omega
  | .challenge _ tail, .challenge size _ _ next, _, ⟨.inr ⟨⟨⟩, node₁⟩, h₁⟩, ⟨.inl (), _⟩,
      _, block₂, _, _, _, _, _, _, haligned, hfresh, _, _, _, hblock₂, hrun₁, hrun₂,
      hlen => by
      have h₂ := runSpongeOps_permute_calls impl block₂ hrun₂
      have hlt := lt_calls_of_reads impl (size := size) (hfresh haligned.1) hblock₂
        (by simpa only [opsToChallenge, List.append_assoc] using hrun₁)
      omega
  | .challenge _ tail, .challenge size _ _ next, _, ⟨.inr ⟨⟨⟩, node₁⟩, h₁⟩,
      ⟨.inr ⟨⟨⟩, node₂⟩, h₂⟩, block₁, block₂, _, _, _, _, _, _,
      haligned, _, habsorb, hsqueeze, hblock₁, hblock₂, hrun₁, hrun₂, hlen => by
      simp only [opsToChallenge, List.append_assoc] at hrun₁ hrun₂
      obtain ⟨readMade₁, mid₁, restMade₁, hread₁, hrest₁, rfl⟩ :=
        runSpongeOps_append_eq_some hrun₁
      obtain ⟨readMade₂, mid₂, restMade₂, hread₂, hrest₂, rfl⟩ :=
        runSpongeOps_append_eq_some hrun₂
      obtain ⟨hreadLen, habsorb', hsqueeze'⟩ := runSpongeOps_cursors impl _ _ habsorb hsqueeze
        rfl hread₁ hread₂
      simp only [List.length_append] at hlen
      obtain ⟨hposition, hblock⟩ := position_eq_of_calls_length_eq impl tail next false
        ⟨node₁, h₁⟩ ⟨node₂, h₂⟩ block₁ block₂ haligned.2 (fun h => nomatch h) habsorb'
        hsqueeze' hblock₁ hblock₂ hrest₁ hrest₂ (by omega)
      exact ⟨congrArg Fin.succ hposition, hblock⟩

end StaticCodec

end Sponge

/-! ## Fresh tables -/

section Table

variable [SpongeSize U]

namespace SpongeTable

/-- The capacities of an entry are capacities of the table. -/
theorem mem_capacities {table : SpongeTable StmtIn U} {entry : SpongeTableEntry StmtIn U}
    (hentry : entry ∈ table) {capacity : Vector U (SpongeSize.C U)}
    (hcapacity : capacity ∈ entry.capacities) : capacity ∈ table.capacities :=
  List.mem_flatMap.mpr ⟨entry, hentry, hcapacity⟩

/-- In a collision-free table no two entries share a sampled capacity. -/
theorem CollisionFree.eq_of_sampledCapacity_eq {table : SpongeTable StmtIn U}
    (hcf : table.CollisionFree) {first second : SpongeTableEntry StmtIn U}
    (hfirst : first ∈ table) (hsecond : second ∈ table)
    (hcapacity : first.sampledCapacity = second.sampledCapacity) : first = second := by
  induction table with
  | nil => simp at hfirst
  | cons entry older ih =>
    obtain ⟨hnew, -, hold⟩ := hcf
    have sampled_mem : ∀ e ∈ older, e.sampledCapacity ∈ capacities older := fun e he =>
      mem_capacities he (List.mem_cons_self ..)
    rcases List.mem_cons.mp hfirst with rfl | hf <;>
      rcases List.mem_cons.mp hsecond with rfl | hs
    · rfl
    · exact absurd (hcapacity ▸ sampled_mem _ hs) hnew
    · exact absurd (hcapacity ▸ sampled_mem _ hf) hnew
    · exact ih hold hf hs

end SpongeTable

section ForwardLookup

variable [DecidableEq U]

private theorem SpongeTable.mem_of_forwardLookup_eq_some {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    SpongeTableEntry.forward input output ∈ table ∨
      SpongeTableEntry.inverse input output ∈ table := by
  induction table with
  | nil => simp [forwardLookup] at h
  | cons entry older ih =>
    rw [forwardLookup, List.findSome?_cons] at h
    cases entry with
    | hash _ _ => exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | forward input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        simp only [SpongeTableEntry.edge?, ite_true, Option.some.injEq] at h
        simp [h]
      · simp only [SpongeTableEntry.edge?, hinput, ite_false] at h
        exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | inverse input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        simp only [SpongeTableEntry.edge?, ite_true, Option.some.injEq] at h
        simp [h]
      · simp only [SpongeTableEntry.edge?, hinput, ite_false] at h
        exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- The capacity of a looked-up forward input is a capacity of the table. -/
theorem SpongeTable.input_mem_capacities_of_forwardLookup {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    input.capacitySegment ∈ table.capacities := by
  rcases mem_of_forwardLookup_eq_some h with hentry | hentry
  · exact mem_capacities hentry (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact mem_capacities hentry (List.mem_cons_self ..)

/-- One more iterated forward lookup is a lookup followed by the remaining iterations. -/
theorem iterateLookup_succ' (table : SpongeTable StmtIn U) :
    ∀ (count : Nat) (state : CanonicalSpongeState U),
      iterateLookup table (count + 1) state =
        (table.forwardLookup state).bind (iterateLookup table count)
  | 0, state => by simp [iterateLookup]
  | count + 1, state => by
      change (iterateLookup table (count + 1) state).bind table.forwardLookup =
        (table.forwardLookup state).bind fun next =>
          (iterateLookup table count next).bind table.forwardLookup
      rw [iterateLookup_succ' table count state, Option.bind_assoc]

variable [SpongeUnit U] in
/-- The raw permutation calls of a block are `iterateLookup`. -/
theorem runSpongeOps_permute (table : SpongeTable StmtIn U) :
    ∀ (count : Nat) (sponge : CanonicalDuplexSponge U),
      (runSpongeOps table.partialPermutation sponge (List.replicate count .permute)).map
        (fun result => result.2.state) = iterateLookup table count sponge.state
  | 0, sponge => rfl
  | count + 1, sponge => by
      rw [iterateLookup_succ', List.replicate_succ, runSpongeOps, spongeOpStep]
      change (((table.forwardLookup sponge.state).map _).bind _).map _ = _
      cases table.forwardLookup sponge.state with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.bind_some, Option.map_map, Option.bind_some]
        exact runSpongeOps_permute table count _

end ForwardLookup

variable [DecidableEq StmtIn] [DecidableEq U]

namespace SpongeTableEntry

/-- The queried side of an entry is fresh with respect to the older entries: no older hash
answer for its statement, no older edge with its forward input, or no older edge with its
inverse output. -/
def QueryFreshIn : SpongeTableEntry StmtIn U → SpongeTable StmtIn U → Prop
  | .hash stmt _, older => older.hashLookup stmt = none
  | .forward input _, older => older.forwardLookup input = none
  | .inverse _ output, older => older.inverseLookup output = none

end SpongeTableEntry

namespace SpongeTable

/-- Every entry was sampled at a query that the older entries did not answer. -/
def QueriesFresh : SpongeTable StmtIn U → Prop
  | [] => True
  | entry :: older => entry.QueryFreshIn older ∧ QueriesFresh older

/-- The empty table has only fresh queries. -/
theorem queriesFresh_nil : QueriesFresh ([] : SpongeTable StmtIn U) := trivial

omit [DecidableEq U] in
private theorem mem_of_hashLookup_eq_some {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {capacity : Vector U (SpongeSize.C U)} (h : table.hashLookup stmt = some capacity) :
    SpongeTableEntry.hash stmt capacity ∈ table := by
  induction table with
  | nil => simp [hashLookup] at h
  | cons entry older ih =>
    rw [hashLookup, List.findSome?_cons] at h
    cases entry with
    | hash stmt' value =>
      by_cases hstmt : stmt' = stmt
      · subst hstmt
        simp only [ite_true, Option.some.injEq] at h
        simp [h]
      · simp only [hstmt, ite_false] at h
        exact List.mem_cons_of_mem _ (ih h)
    | forward _ _ => exact List.mem_cons_of_mem _ (ih h)
    | inverse _ _ => exact List.mem_cons_of_mem _ (ih h)

/-- Newer entries at fresh queries keep every cached hash answer. -/
theorem hashLookup_append {newer table : SpongeTable StmtIn U}
    (hfresh : QueriesFresh (newer ++ table)) {stmt : StmtIn}
    {capacity : Vector U (SpongeSize.C U)} (h : table.hashLookup stmt = some capacity) :
    (newer ++ table).hashLookup stmt = some capacity := by
  induction newer with
  | nil => exact h
  | cons entry newer ih =>
    obtain ⟨hentry, hrest⟩ := hfresh
    have hold := ih hrest
    rw [List.cons_append, hashLookup, List.findSome?_cons]
    cases entry with
    | hash stmt' value =>
      by_cases hstmt : stmt' = stmt
      · subst hstmt
        change hashLookup (newer ++ table) stmt' = none at hentry
        rw [hentry] at hold
        cases hold
      · simp only [hstmt, ite_false]
        exact hold
    | forward _ _ => exact hold
    | inverse _ _ => exact hold

/-- Newer entries at fresh queries, without a capacity collision, keep every cached permutation
answer. An inverse entry whose sampled input is an older input is a capacity collision. -/
theorem forwardLookup_append {newer table : SpongeTable StmtIn U}
    (hfresh : QueriesFresh (newer ++ table)) (hcf : CollisionFree (newer ++ table))
    {input output : CanonicalSpongeState U} (h : table.forwardLookup input = some output) :
    (newer ++ table).forwardLookup input = some output := by
  induction newer with
  | nil => exact h
  | cons entry newer ih =>
    obtain ⟨hentry, hrest⟩ := hfresh
    obtain ⟨hsampled, -, hcfrest⟩ := hcf
    have hold := ih hrest hcfrest
    rw [List.cons_append, forwardLookup, List.findSome?_cons]
    cases entry with
    | hash _ _ => exact hold
    | forward input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        change forwardLookup (newer ++ table) input' = none at hentry
        rw [hentry] at hold
        cases hold
      · simp only [SpongeTableEntry.edge?, hinput, ite_false]
        exact hold
    | inverse input' output' =>
      by_cases hinput : input' = input
      · subst hinput
        exact absurd (input_mem_capacities_of_forwardLookup hold) hsampled
      · simp only [SpongeTableEntry.edge?, hinput, ite_false]
        exact hold

private theorem iterateLookup_append {newer table : SpongeTable StmtIn U}
    (hfresh : QueriesFresh (newer ++ table)) (hcf : CollisionFree (newer ++ table)) :
    ∀ (count : Nat) {state result : CanonicalSpongeState U},
      iterateLookup table count state = some result →
        iterateLookup (newer ++ table) count state = some result
  | 0, _, _, h => h
  | count + 1, state, result, h => by
      obtain ⟨mid, hmid, hstep⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨mid, iterateLookup_append hfresh hcf count hmid,
        forwardLookup_append hfresh hcf hstep⟩

end SpongeTable

variable [SpongeUnit U]

/-- Honest evaluations are stable under table growth at fresh queries, outside a capacity
collision. -/
theorem honestSqueezeInput_append {δ : Nat} {protocol : Protocol} (codec : Codec protocol U)
    {newer table : SpongeTable StmtIn U} (hfresh : SpongeTable.QueriesFresh (newer ++ table))
    (hcf : SpongeTable.CollisionFree (newer ++ table)) {key : SqueezeKey StmtIn U δ protocol}
    {input : CanonicalSpongeState U} (h : honestSqueezeInput codec table key = some input) :
    honestSqueezeInput codec (newer ++ table) key = some input := by
  have hext : ∀ state next, table.partialPermutation state = some next →
      (newer ++ table).partialPermutation state = some next := fun _ _ =>
    SpongeTable.forwardLookup_append hfresh hcf
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨u, hguard, capacity, hcapacity, start, hstart, sponge, hsponge, hblocks⟩ := h
  exact ⟨u, hguard, capacity, SpongeTable.hashLookup_append hfresh hcapacity, start,
    simulateQ_eq_some_of_extends hext _ hstart, sponge, simulateQ_eq_some_of_extends hext _ hsponge,
    SpongeTable.iterateLookup_append hfresh hcf _ hblocks⟩

/-! ## Honest chains -/

/-- The permutation inputs of an honest evaluation, newest first, ending at a state with the
given capacity. The first input carries the statement's hash answer, and every later input
carries the capacity of the previous forward answer. -/
inductive HonestSpongeChain (table : SpongeTable StmtIn U) :
    StmtIn → List (CanonicalSpongeState U) → Vector U (SpongeSize.C U) → Prop
  | start {stmt : StmtIn} {capacity : Vector U (SpongeSize.C U)} :
      table.hashLookup stmt = some capacity → HonestSpongeChain table stmt [] capacity
  | step {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
      {input output : CanonicalSpongeState U} :
      HonestSpongeChain table stmt calls input.capacitySegment →
        table.forwardLookup input = some output →
          HonestSpongeChain table stmt (input :: calls) output.capacitySegment

/-- A sponge operation evaluated against the table extends an honest chain by its call
inputs. -/
theorem HonestSpongeChain.spongeOpStep {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {calls : List (CanonicalSpongeState U)} {sponge : CanonicalDuplexSponge U}
    (hchain : HonestSpongeChain table stmt calls sponge.state.capacitySegment) (op : SpongeOp U)
    {made : List (CanonicalSpongeState U)} {next : CanonicalDuplexSponge U}
    (hstep : spongeOpStep table.partialPermutation sponge op = some (made, next)) :
    HonestSpongeChain table stmt (made ++ calls) next.state.capacitySegment := by
  cases op with
  | write unit =>
    simp only [DuplexSponge.spongeOpStep] at hstep
    split_ifs at hstep with habsorb
    · obtain ⟨output, houtput, hmade⟩ := Option.map_eq_some_iff.mp hstep
      cases hmade
      simp only [List.singleton_append]
      rw [capacitySegment_set _ (SpongeSize.R_pos U)]
      exact hchain.step houtput
    · cases hstep
      simp only [List.nil_append]
      have hlt := sponge.absorbPos.isLt
      rw [capacitySegment_set sponge.state (show (sponge.absorbPos : ℕ) < SpongeSize.R U by omega)]
      exact hchain
  | read =>
    simp only [DuplexSponge.spongeOpStep] at hstep
    split_ifs at hstep with hsqueeze
    · obtain ⟨output, houtput, hmade⟩ := Option.map_eq_some_iff.mp hstep
      cases hmade
      exact hchain.step houtput
    · cases hstep
      exact hchain
  | permute =>
    obtain ⟨output, houtput, hmade⟩ := Option.map_eq_some_iff.mp hstep
    cases hmade
    exact hchain.step houtput

/-- Running operations against the table extends an honest chain. -/
theorem HonestSpongeChain.runSpongeOps {table : SpongeTable StmtIn U} {stmt : StmtIn} :
    ∀ (ops : List (SpongeOp U)) {calls made : List (CanonicalSpongeState U)}
      {sponge final : CanonicalDuplexSponge U},
      HonestSpongeChain table stmt calls sponge.state.capacitySegment →
        runSpongeOps table.partialPermutation sponge ops = some (made, final) →
          HonestSpongeChain table stmt (made ++ calls) final.state.capacitySegment
  | [], _, _, _, _, hchain, hrun => by
      cases hrun
      exact hchain
  | op :: ops, _, _, _, _, hchain, hrun => by
      obtain ⟨step, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨rest, hrun', hmade⟩ := Option.map_eq_some_iff.mp hrest
      cases hmade
      rw [List.append_assoc]
      exact HonestSpongeChain.runSpongeOps ops (hchain.spongeOpStep op hstep) hrun'

omit [SpongeUnit U] in
/-- Outside a capacity collision, the last capacity of an honest chain is sampled by its hash
answer or by a forward entry at its newest input. -/
theorem HonestSpongeChain.exists_anchor {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {stmt : StmtIn} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)} (hchain : HonestSpongeChain table stmt calls capacity) :
    ∃ entry ∈ table, entry.sampledCapacity = capacity ∧
      match calls with
      | [] => entry = .hash stmt capacity
      | input :: _ => ∃ output, entry = .forward input output := by
  induction hchain with
  | start hlookup => exact ⟨_, SpongeTable.mem_of_hashLookup_eq_some hlookup, rfl, rfl⟩
  | @step calls input output _ hlookup ih =>
    obtain ⟨anchor, hanchor, hcapacity, hshape⟩ := ih
    rcases SpongeTable.mem_of_forwardLookup_eq_some hlookup with hentry | hentry
    · exact ⟨_, hentry, rfl, output, rfl⟩
    · have heq := hcf.eq_of_sampledCapacity_eq hentry hanchor hcapacity.symm
      cases calls with
      | nil => cases hshape.symm.trans heq.symm
      | cons _ _ =>
        obtain ⟨_, hforward⟩ := hshape
        cases hforward.symm.trans heq.symm

omit [SpongeUnit U] in
private theorem HonestSpongeChain.tail {table : SpongeTable StmtIn U} {stmt : StmtIn}
    {input : CanonicalSpongeState U} {calls : List (CanonicalSpongeState U)}
    {capacity : Vector U (SpongeSize.C U)}
    (hchain : HonestSpongeChain table stmt (input :: calls) capacity) :
    HonestSpongeChain table stmt calls input.capacitySegment := by
  cases hchain with
  | step hprev _ => exact hprev

omit [SpongeUnit U] in
/-- Outside a capacity collision, a capacity determines the honest chain ending at it and its
statement. -/
theorem HonestSpongeChain.unique {table : SpongeTable StmtIn U} (hcf : table.CollisionFree) :
    ∀ {calls₁ calls₂ : List (CanonicalSpongeState U)} {stmt₁ stmt₂ : StmtIn}
      {capacity : Vector U (SpongeSize.C U)},
      HonestSpongeChain table stmt₁ calls₁ capacity →
        HonestSpongeChain table stmt₂ calls₂ capacity →
        stmt₁ = stmt₂ ∧ calls₁ = calls₂
  | calls₁, calls₂, stmt₁, stmt₂, capacity, hchain₁, hchain₂ => by
    obtain ⟨anchor₁, hmem₁, hcap₁, hshape₁⟩ := hchain₁.exists_anchor hcf
    obtain ⟨anchor₂, hmem₂, hcap₂, hshape₂⟩ := hchain₂.exists_anchor hcf
    have heq := hcf.eq_of_sampledCapacity_eq hmem₁ hmem₂ (hcap₁.trans hcap₂.symm)
    cases calls₁ with
    | nil =>
      cases calls₂ with
      | nil =>
        rw [hshape₁, hshape₂] at heq
        cases heq
        exact ⟨rfl, rfl⟩
      | cons _ _ =>
        obtain ⟨_, hforward⟩ := hshape₂
        rw [hshape₁, hforward] at heq
        cases heq
    | cons input₁ rest₁ =>
      obtain ⟨_, hforward₁⟩ := hshape₁
      cases calls₂ with
      | nil =>
        rw [hforward₁, hshape₂] at heq
        cases heq
      | cons input₂ rest₂ =>
        obtain ⟨_, hforward₂⟩ := hshape₂
        rw [hforward₁, hforward₂] at heq
        cases heq
        obtain ⟨hstmt, hrest⟩ := HonestSpongeChain.unique hcf hchain₁.tail hchain₂.tail
        exact ⟨hstmt, by rw [hrest]⟩

namespace StaticCodec

/-- An honest squeeze input is the final state of the key's operations from the statement's
start sponge. -/
theorem honestSqueezeInput_eq_some_iff {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (table : SpongeTable StmtIn U)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) (input : CanonicalSpongeState U) :
    honestSqueezeInput (StaticCodec.toCodec schedule sc) table key = some input ↔
      key.block * SpongeSize.R U < (StaticCodec.toCodec schedule sc).challengeSize key.node ∧
      ∃ capacity calls final, table.hashLookup key.stmt = some capacity ∧
        runSpongeOps table.partialPermutation (startSponge capacity)
          (StaticCodec.opsToKey schedule sc key) = some (calls, final) ∧ final.state = input := by
  simp only [honestSqueezeInput, saltedStart_eq, simulateQ_absorb, simulateQ_spongeToChallenge,
    StaticCodec.opsToKey, runSpongeOps_append, ← runSpongeOps_permute]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨_, hguard, capacity, hcapacity, _, ⟨saltCalls, _, hsalt, rfl⟩, _,
      ⟨nodeCalls, _, hnode, rfl⟩, blockCalls, final, hblocks, rfl⟩
    refine ⟨?_, capacity, _, final, hcapacity,
      ⟨_, _, ⟨_, _, hsalt, _, _, hnode, rfl⟩, _, _, hblocks, rfl⟩, rfl⟩
    by_contra hblock
    simp [hblock] at hguard
  · rintro ⟨hblock, capacity, calls, final, hcapacity,
      ⟨_, _, ⟨saltCalls, _, hsalt, nodeCalls, _, hnode, hmid⟩, blockCalls, _, hblocks, hend⟩, rfl⟩
    cases hmid
    cases hend
    exact ⟨(), by simp [hblock], capacity, hcapacity, _, ⟨_, _, hsalt, rfl⟩, _, ⟨_, _, hnode, rfl⟩,
      _, _, hblocks, rfl⟩

/-- Outside a capacity collision, an honest squeeze input of a static codec with aligned
challenges determines its squeeze key. -/
theorem honestSqueezeInput_injective {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {key₁ key₂ : SqueezeKey StmtIn U δ schedule.toProtocol} {input : CanonicalSpongeState U}
    (h₁ : honestSqueezeInput (toCodec schedule sc) table key₁ = some input)
    (h₂ : honestSqueezeInput (toCodec schedule sc) table key₂ = some input) :
    key₁ = key₂ := by
  obtain ⟨hblock₁, capacity₁, made₁, final₁, hcapacity₁, hrun₁, rfl⟩ :=
    (honestSqueezeInput_eq_some_iff schedule sc table key₁ input).mp h₁
  obtain ⟨hblock₂, capacity₂, made₂, final₂, hcapacity₂, hrun₂, hfinal⟩ :=
    (honestSqueezeInput_eq_some_iff schedule sc table key₂ _).mp h₂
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
  -- the call counts determine the challenge position and the block
  have hsplit : ∀ key : SqueezeKey StmtIn U δ schedule.toProtocol,
      opsToKey schedule sc key = key.salt.toList.map .write ++
        (opsToChallenge schedule sc key.node ++ List.replicate key.block .permute) := fun _ =>
    List.append_assoc ..
  rw [hsplit] at hrun₁ hrun₂
  obtain ⟨saltMade₁, mid₁, restMade₁, hsalt₁, hrest₁, hmade₁⟩ := runSpongeOps_append_eq_some hrun₁
  obtain ⟨saltMade₂, mid₂, restMade₂, hsalt₂, hrest₂, hmade₂⟩ := runSpongeOps_append_eq_some hrun₂
  obtain ⟨hsaltLen, habsorb, hsqueeze⟩ := runSpongeOps_cursors _ _ _ rfl rfl
    (by simp only [SpongeOp.map_shape_write, Vector.length_toList])
    hsalt₁ hsalt₂
  have hlen := congrArg List.length (hmade₁.symm.trans hmade₂)
  simp only [List.length_append] at hlen
  obtain ⟨hposition, hblock⟩ := position_eq_of_calls_length_eq _ schedule sc true key₁.node
    key₂.node key₁.block key₂.block haligned
    (fun _ => runSpongeOps_write_squeezePos _ _ hsalt₁ (Or.inr rfl)) habsorb hsqueeze hblock₁
    hblock₂ hrest₁ hrest₂ (by omega)
  -- equal shapes: the lockstep recovers the written units
  rw [← hsplit] at hrun₁ hrun₂
  have hshape : (opsToKey schedule sc key₁).map SpongeOp.shape =
      (opsToKey schedule sc key₂).map SpongeOp.shape := by
    simp only [opsToKey, List.map_append, SpongeOp.map_shape_write, Vector.length_toList, hblock,
      map_shape_opsToChallenge schedule sc key₁.node key₂.node hposition]
  obtain ⟨hops, -⟩ := runSpongeOps_lockstep _ _ _ (PendingAgree.of_eq rfl) hshape hrun₁ hrun₂
    hfinal.symm
  rw [hsplit, hsplit] at hops
  obtain ⟨hsaltOps, hnodeOps⟩ := List.append_inj hops (by simp)
  have hsalt := Vector.toList_inj.mp
    (List.map_injective_iff.mpr (fun _ _ h => SpongeOp.write.inj h) hsaltOps)
  rw [hblock, List.append_cancel_right_eq] at hnodeOps
  have hnode := node_eq_of_opsToChallenge_eq schedule sc _ _ hposition hnodeOps
  cases key₁
  cases key₂
  simp only at hstmt hsalt hnode hblock
  subst hstmt hsalt hnode hblock
  rfl

/-- Outside a capacity collision, the squeeze-key parser of a static codec with aligned
challenges inverts honest evaluation. -/
theorem parseSqueezeKey_eq_some_iff {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ schedule.toProtocol) :
    parseSqueezeKey (toCodec schedule sc) table input = some key ↔
      honestSqueezeInput (toCodec schedule sc) table key = some input := by
  unfold parseSqueezeKey
  constructor
  · intro hparse
    split_ifs at hparse with hunique
    cases hparse
    exact (Classical.choose_spec hunique).1
  · intro hkey
    have hunique : ∃! key' : SqueezeKey StmtIn U δ schedule.toProtocol,
        honestSqueezeInput (toCodec schedule sc) table key' = some input :=
      ⟨key, hkey, fun _ hkey' => honestSqueezeInput_injective schedule sc haligned hcf hkey' hkey⟩
    split_ifs
    exact congrArg some (honestSqueezeInput_injective schedule sc haligned hcf
      (Classical.choose_spec hunique).1 hkey)

end StaticCodec

end Table

end Interactive.DuplexSponge
