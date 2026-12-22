/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.BacktrackChain

/-!
# Replaying the chain recovered by BackTrack

A pending absorbed unit remains in the rate until the next permutation input. The recorded
inputs therefore determine the salt and encoded prover messages. These lemmas connect the
cursor replay to honest sponge operations; message parsing uses the codec's concrete inverse.

## Main results

* `Codec.backtrackSqueezeKey_eq` proves that BackTrack and cursor replay recover an honest
  verifier-message key under alignment and collision-freedom assumptions.
* `Codec.backtrackSqueezeKey_eq_some_iff_of_records` identifies raw BackTrack on the
  occurrence log with the checked parser on the sampled table, preserving repeated queries.
* `Codec.backtrackSqueezeKey_recorded_forward` identifies the final-log classification of
  a forward query with its classification just before that query.
* `Codec.parseSqueezeKey_eq_some_iff` characterizes the checked parser by honest evaluation.
  The parser runs the finite scan and the message decoder; it does not choose a key by existence.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {U : Type} [SpongeSize U] [SpongeUnit U]

namespace BacktrackReplay

/-- The replay holds exactly the permutation inputs and answers of the remaining operations.
The final input is retained even though its permutation answer has not yet been requested. -/
def Records (replay : BacktrackReplay U) (impl : PartialSpongePermutation U)
    (ops : List (SpongeOp U)) (final : CanonicalDuplexSponge U) : Prop :=
  ∃ made, runSpongeOps impl replay.sponge ops = some (made, final) ∧
    replay.inputs = made.reverse ++ [final.state] ∧
    List.Forall₂ (fun input output => impl input = some output) made.reverse replay.outputs

/-- A recorded execution always retains at least the final unanswered input. -/
theorem Records.inputs_ne_nil {replay : BacktrackReplay U} {impl : PartialSpongePermutation U}
    {ops : List (SpongeOp U)} {final : CanonicalDuplexSponge U}
    (h : replay.Records impl ops final) : replay.inputs ≠ [] := by
  obtain ⟨made, _, hinputs, _⟩ := h
  simp [hinputs]

variable [DecidableEq U]

/-- Replaying one write reads its original unit from the next recorded input and leaves the
recording invariant for the remaining operations. -/
theorem Records.absorbUnit {replay : BacktrackReplay U} {impl : PartialSpongePermutation U}
    {unit : U} {ops : List (SpongeOp U)} {final : CanonicalDuplexSponge U}
    (h : replay.Records impl (.write unit :: ops) final) :
    ∃ next, replay.absorbUnit = some (unit, next) ∧ next.Records impl ops final := by
  obtain ⟨made, hrun, hinputs, houtputs⟩ := h
  obtain ⟨stepMade, next, restMade, hstep, hrest, hmade⟩ := runSpongeOps_cons_eq_some hrun
  have hnonempty : restMade.reverse ++ [final.state] ≠ [] := by simp
  let first := (restMade.reverse ++ [final.state]).head hnonempty
  have hfirst : (restMade.reverse ++ [final.state]).head? = some first :=
    List.head?_eq_some_head hnonempty
  by_cases hfull : (replay.sponge.absorbPos : Nat) = SpongeSize.R U
  · simp only [spongeOpStep, hfull, ite_true] at hstep
    obtain ⟨output, houtput, heq⟩ := Option.map_eq_some_iff.mp hstep
    cases heq
    rw [hmade] at hinputs houtputs
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at hinputs houtputs
    obtain ⟨recorded, outputs, hrecorded, htail, houts⟩ := List.forall₂_cons_left_iff.mp houtputs
    have heq : recorded = output := Option.some.inj (hrecorded.symm.trans houtput)
    subst recorded
    have hunit : first[0]'(SpongeSize.N_pos U) = unit := by
      have hone : ((1 : Fin (SpongeSize.R U + 1)) : Nat) = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt]
        have := SpongeSize.R_pos U
        omega
      have h := runSpongeOps_pending_unit impl ops hrest (index := 0)
        (by change 0 < ((1 : Fin (SpongeSize.R U + 1)) : Nat); rw [hone]; omega)
        (SpongeSize.N_pos U) (by simp) hfirst
      simpa only [Vector.getElem_set_self] using h
    refine ⟨⟨_, restMade.reverse ++ [final.state], outputs⟩, ?_, restMade, hrest, rfl, htail⟩
    simp [BacktrackReplay.absorbUnit, hfull, permute, hinputs, houts, hfirst, hunit]
  · simp only [spongeOpStep, hfull, ite_false, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    simp only [List.append_nil] at hmade
    subst made
    have hlt : (replay.sponge.absorbPos : Nat) < SpongeSize.R U := by
      have := replay.sponge.absorbPos.isLt
      omega
    have hsucc : ((replay.sponge.absorbPos + 1 : Fin (SpongeSize.R U + 1)) : Nat) =
        replay.sponge.absorbPos + 1 := Fin.val_add_one_of_lt (by
          rw [Fin.lt_def, Fin.val_last]
          exact hlt)
    have hunit : first[(replay.sponge.absorbPos : Nat)] = unit := by
      have h := runSpongeOps_pending_unit impl ops hrest (index := replay.sponge.absorbPos)
        (by simp [hsucc]) replay.sponge.absorbPos_lt_N (by simp) hfirst
      simpa only [Vector.getElem_set_self] using h
    refine ⟨⟨_, replay.inputs, replay.outputs⟩, ?_, restMade, hrest, hinputs, houtputs⟩
    simp [BacktrackReplay.absorbUnit, hfull, hinputs, hfirst, hunit]

/-- Replaying a complete absorb recovers all encoded units and advances to its continuation. -/
theorem Records.absorb {replay : BacktrackReplay U} {impl : PartialSpongePermutation U}
    (units : List U) {ops : List (SpongeOp U)} {final : CanonicalDuplexSponge U}
    (h : replay.Records impl (units.map .write ++ ops) final) :
    ∃ decoded next, replay.absorb units.length = some (decoded, next) ∧
      decoded.toList = units ∧ next.Records impl ops final := by
  induction units generalizing replay with
  | nil => exact ⟨#v[], replay, rfl, rfl, h⟩
  | cons unit units ih =>
    obtain ⟨next, hunit, hnext⟩ := h.absorbUnit
    obtain ⟨decoded, last, hrest, hdecoded, hlast⟩ := ih hnext
    refine ⟨decoded.insertIdx 0 unit, last, ?_, ?_, hlast⟩
    · simp [BacktrackReplay.absorb, hunit, hrest]
    · simp [Vector.toList_cast, Vector.toList_append, hdecoded]

/-- A fully recorded verifier message is replayed to its end. Each permutation answer is read
from the certificate, so the replay does not invoke an oracle or choose a transcript. -/
theorem Records.squeeze {replay : BacktrackReplay U} {impl : PartialSpongePermutation U}
    (length block : Nat) {ops : List (SpongeOp U)} {final : CanonicalDuplexSponge U}
    (h : replay.Records impl (List.replicate length .read ++ ops) final) :
    ∃ next, replay.squeeze length block = some (.inr next) ∧ next.Records impl ops final := by
  induction length generalizing replay block with
  | zero => exact ⟨replay, rfl, h⟩
  | succ length ih =>
    obtain ⟨made, hrun, hinputs, houtputs⟩ := h
    obtain ⟨stepMade, next, restMade, hstep, hrest, hmade⟩ := runSpongeOps_cons_eq_some hrun
    by_cases hfull : (replay.sponge.squeezePos : Nat) = SpongeSize.R U
    · simp only [spongeOpStep, hfull, ite_true] at hstep
      obtain ⟨output, houtput, heq⟩ := Option.map_eq_some_iff.mp hstep
      cases heq
      rw [hmade] at hinputs houtputs
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at hinputs houtputs
      obtain ⟨recorded, outputs, hrecorded, htail, houts⟩ := List.forall₂_cons_left_iff.mp houtputs
      have heq : recorded = output := Option.some.inj (hrecorded.symm.trans houtput)
      subst recorded
      obtain ⟨last, hlast, hrecords⟩ := ih (block := block + 1)
        (replay := ⟨_, restMade.reverse ++ [final.state], outputs⟩)
        ⟨restMade, hrest, rfl, htail⟩
      refine ⟨last, ?_, hrecords⟩
      simpa [BacktrackReplay.squeeze, hfull, permute, hinputs, houts] using hlast
    · simp only [spongeOpStep, hfull, ite_false, Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      simp only [List.append_nil] at hmade
      subst made
      obtain ⟨last, hlast, hrecords⟩ := ih (block := block)
        (replay := ⟨_, replay.inputs, replay.outputs⟩)
        ⟨restMade, hrest, hinputs, houtputs⟩
      exact ⟨last, by simpa [BacktrackReplay.squeeze, hfull] using hlast, hrecords⟩

omit [DecidableEq U] in
/-- With only raw permutation calls left, the remaining input list is the current state
followed by the recorded outputs. -/
theorem Records.permute_inputs {replay : BacktrackReplay U} {impl : PartialSpongePermutation U}
    (count : Nat) {final : CanonicalDuplexSponge U}
    (h : replay.Records impl (List.replicate count .permute) final) :
    replay.inputs = replay.sponge.state :: replay.outputs ∧ replay.outputs.length = count := by
  induction count generalizing replay with
  | zero =>
    obtain ⟨made, hrun, hinputs, houtputs⟩ := h
    cases hrun
    have houts := List.forall₂_nil_left_iff.mp houtputs
    exact ⟨by simpa [houts] using hinputs, by simp [houts]⟩
  | succ count ih =>
    obtain ⟨made, hrun, hinputs, houtputs⟩ := h
    obtain ⟨stepMade, next, restMade, hstep, hrest, hmade⟩ := runSpongeOps_cons_eq_some hrun
    obtain ⟨output, houtput, heq⟩ := Option.map_eq_some_iff.mp hstep
    cases heq
    rw [hmade] at hinputs houtputs
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at hinputs houtputs
    obtain ⟨recorded, outputs, hrecorded, htail, houts⟩ := List.forall₂_cons_left_iff.mp houtputs
    have heq : recorded = output := Option.some.inj (hrecorded.symm.trans houtput)
    subst recorded
    obtain ⟨hpath, hlen⟩ := ih
      (replay := ⟨_, restMade.reverse ++ [final.state], outputs⟩)
      ⟨restMade, hrest, rfl, htail⟩
    exact ⟨by simpa only [houts] using hinputs.trans (congrArg (List.cons _) hpath),
      by simp [houts, hlen]⟩

/-- A squeeze that reaches the first unanswered permutation call returns its block number.
The recorded suffix contains exactly the answers preceding that call. -/
theorem squeeze_unanswered (length block : Nat) (replay : BacktrackReplay U)
    (hinputs : replay.inputs = replay.sponge.state :: replay.outputs)
    (hlength : SpongeSize.R U - replay.sponge.squeezePos +
      replay.outputs.length * SpongeSize.R U < length) :
    replay.squeeze length block = some (.inl (block + replay.outputs.length)) := by
  induction length generalizing replay block with
  | zero => omega
  | succ length ih =>
    by_cases hfull : (replay.sponge.squeezePos : Nat) = SpongeSize.R U
    · cases houts : replay.outputs with
      | nil => simp [BacktrackReplay.squeeze, hfull, hinputs, houts]
      | cons output outputs =>
        let next : BacktrackReplay U :=
          ⟨⟨output, 0, 1⟩, output :: outputs, outputs⟩
        have hone : ((1 : Fin (SpongeSize.R U + 1)) : Nat) = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt]
          have := SpongeSize.R_pos U
          omega
        have hlen : SpongeSize.R U - next.sponge.squeezePos +
            next.outputs.length * SpongeSize.R U < length := by
          change SpongeSize.R U - ((1 : Fin (SpongeSize.R U + 1)) : Nat) +
            outputs.length * SpongeSize.R U < length
          rw [hone]
          simp only [hfull, Nat.sub_self, Nat.zero_add, houts, List.length_cons,
            Nat.add_mul, Nat.one_mul] at hlength
          have := SpongeSize.R_pos U
          omega
        have h := ih (block + 1) next rfl hlen
        simpa [BacktrackReplay.squeeze, hfull, permute, hinputs, houts, next,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · have hlt : (replay.sponge.squeezePos : Nat) < SpongeSize.R U := by
        have := replay.sponge.squeezePos.isLt
        omega
      have hsucc : ((replay.sponge.squeezePos + 1 : Fin (SpongeSize.R U + 1)) : Nat) =
          replay.sponge.squeezePos + 1 := Fin.val_add_one_of_lt (by
            rw [Fin.lt_def, Fin.val_last]
            exact hlt)
      let next : BacktrackReplay U := { replay with sponge :=
        { replay.sponge with absorbPos := 0, squeezePos := replay.sponge.squeezePos + 1 } }
      have hlen : SpongeSize.R U - next.sponge.squeezePos +
          next.outputs.length * SpongeSize.R U < length := by
        change SpongeSize.R U - ((replay.sponge.squeezePos + 1 : Fin _) : Nat) +
          replay.outputs.length * SpongeSize.R U < length
        rw [hsucc]
        omega
      have h := ih block next hinputs hlen
      simpa [BacktrackReplay.squeeze, hfull, next] using h

/-- Every successful one-unit absorb resets the squeeze cursor. -/
theorem absorbUnit_squeezePos {replay next : BacktrackReplay U} {unit : U}
    (h : replay.absorbUnit = some (unit, next)) : next.sponge.squeezePos = Fin.last _ := by
  unfold BacktrackReplay.absorbUnit at h
  split at h <;> simp only [Option.pure_def] at h
  · obtain ⟨prepared, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨prepared', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨recorded, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl
  · obtain ⟨prepared, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨recorded, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl

/-- An absorb leaves a full squeeze cursor if it writes any units, or the cursor was full
already. This also covers a zero-length salt or prover-message encoding. -/
theorem absorb_squeezePos {length : Nat} {replay next : BacktrackReplay U}
    {units : Vector U length} (h : replay.absorb length = some (units, next))
    (hfull : replay.sponge.squeezePos = Fin.last _ ∨ 0 < length) :
    next.sponge.squeezePos = Fin.last _ := by
  induction length generalizing replay next with
  | zero =>
    cases h
    exact hfull.resolve_right (Nat.lt_irrefl 0)
  | succ length ih =>
    obtain ⟨⟨unit, step⟩, hstep, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rest, last⟩, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ih hrest (Or.inl (absorbUnit_squeezePos hstep))

/-- The unanswered final input follows recorded input/output pairs. -/
def Consistent (replay : BacktrackReplay U) (impl : PartialSpongePermutation U)
    (final : CanonicalSpongeState U) : Prop :=
  ∃ inputs, replay.inputs = inputs ++ [final] ∧
    List.Forall₂ (fun input output => impl input = some output) inputs replay.outputs

/-- A successful permutation consumes a recorded edge and preserves the remaining certificate. -/
theorem Consistent.permute {replay next : BacktrackReplay U} {impl : PartialSpongePermutation U}
    {final : CanonicalSpongeState U} (h : replay.Consistent impl final)
    (hnext : replay.permute = some next) :
    spongeOpStep impl replay.sponge .permute = some ([replay.sponge.state], next.sponge) ∧
      next.Consistent impl final := by
  obtain ⟨inputs, hinputs, houtputs⟩ := h
  cases inputs with
  | nil =>
    have hout : replay.outputs = [] := by simpa using houtputs
    simp [BacktrackReplay.permute, hout] at hnext
  | cons input rest =>
    obtain ⟨output, outputs, hlookup, htail, hout⟩ := List.forall₂_cons_left_iff.mp houtputs
    by_cases heq : input = replay.sponge.state
    · subst input
      have heq : { replay with
          sponge := { replay.sponge with state := output }
          inputs := rest ++ [final]
          outputs := outputs } = next := by
        simpa [BacktrackReplay.permute, hinputs, hout] using hnext
      subst next
      exact ⟨by simp [spongeOpStep, hlookup], rest, rfl, htail⟩
    · simp [BacktrackReplay.permute, hinputs, hout, heq] at hnext

/-- A recovered unit executes the corresponding write and preserves the remaining certificate. -/
theorem Consistent.absorbUnit {replay next : BacktrackReplay U} {impl : PartialSpongePermutation U}
    {final : CanonicalSpongeState U} {symbol : U} (h : replay.Consistent impl final)
    (hnext : replay.absorbUnit = some (symbol, next)) :
    ∃ made, spongeOpStep impl replay.sponge (.write symbol) = some (made, next.sponge) ∧
      next.Consistent impl final := by
  by_cases hfull : (replay.sponge.absorbPos : Nat) = SpongeSize.R U
  · cases hp : replay.permute with
    | none => simp [BacktrackReplay.absorbUnit, hfull, hp] at hnext
    | some mid =>
      obtain ⟨hstep, hconsistent⟩ := h.permute hp
      obtain ⟨output, hlookup, hmid⟩ := Option.map_eq_some_iff.mp hstep
      have hmid : ({ replay.sponge with state := output } : CanonicalDuplexSponge U) =
          mid.sponge := (Prod.mk.inj hmid).2
      cases hi : mid.inputs.head? with
      | none => simp [BacktrackReplay.absorbUnit, hfull, hp, hi] at hnext
      | some recorded =>
        have heq : (recorded[0], { mid with sponge :=
            { state := mid.sponge.state.set 0 recorded[0], absorbPos := 1,
              squeezePos := Fin.last _ } }) = (symbol, next) := by
          simpa [BacktrackReplay.absorbUnit, hfull, hp, hi] using hnext
        obtain ⟨rfl, rfl⟩ := heq
        refine ⟨[replay.sponge.state], ?_, hconsistent⟩
        simp [spongeOpStep, hfull, hlookup, ← hmid]
  · cases hi : replay.inputs.head? with
    | none => simp [BacktrackReplay.absorbUnit, hfull, hi] at hnext
    | some recorded =>
      have heq : (recorded[replay.sponge.absorbPos], { replay with sponge :=
          { state := replay.sponge.state.set replay.sponge.absorbPos
              recorded[replay.sponge.absorbPos], absorbPos := replay.sponge.absorbPos + 1,
            squeezePos := Fin.last _ } }) = (symbol, next) := by
        simpa [BacktrackReplay.absorbUnit, hfull, hi] using hnext
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨[], by simp [spongeOpStep, hfull], h⟩

/-- A successful absorb executes the writes of its returned encoding. -/
theorem Consistent.absorb (length : Nat) {replay next : BacktrackReplay U}
    {impl : PartialSpongePermutation U} {final : CanonicalSpongeState U}
    {word : Vector U length} (h : replay.Consistent impl final)
    (hnext : BacktrackReplay.absorb length replay = some (word, next)) :
    ∃ made, runSpongeOps impl replay.sponge (word.toList.map .write) =
        some (made, next.sponge) ∧ next.Consistent impl final := by
  induction length generalizing replay next with
  | zero =>
    simp only [BacktrackReplay.absorb, Option.some.injEq, Prod.mk.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext
    exact ⟨[], rfl, h⟩
  | succ length ih =>
    simp only [BacktrackReplay.absorb, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Prod.exists] at hnext
    obtain ⟨symbol, mid, hunit, rest, after, hrest, heq⟩ := hnext
    have heq : (rest.insertIdx 0 symbol, after) = (word, next) := Option.some.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨firstMade, hstep, hmid⟩ := h.absorbUnit hunit
    obtain ⟨restMade, hrun, hfinal⟩ := ih hmid hrest
    refine ⟨restMade ++ firstMade, ?_, hfinal⟩
    simp only [Vector.toList_insertIdx, List.insertIdx_zero, List.map_cons, runSpongeOps, hstep,
      Option.bind_some, hrun, Option.map_some]

/-- A completed squeeze replays every recorded permutation used by its read operations. -/
theorem Consistent.squeeze_complete (length block : Nat) {replay next : BacktrackReplay U}
    {impl : PartialSpongePermutation U} {final : CanonicalSpongeState U}
    (h : replay.Consistent impl final)
    (hnext : squeeze length block replay = some (.inr next)) :
    ∃ made, runSpongeOps impl replay.sponge (List.replicate length .read) =
        some (made, next.sponge) ∧ next.Consistent impl final := by
  induction length generalizing block replay with
  | zero =>
    simp only [squeeze, Option.some.injEq, Sum.inr.injEq] at hnext
    subst next
    exact ⟨[], rfl, h⟩
  | succ length ih =>
    by_cases hfull : (replay.sponge.squeezePos : Nat) = SpongeSize.R U
    · by_cases hempty : replay.outputs = []
      · by_cases hguard : replay.inputs = [replay.sponge.state] <;>
          simp [squeeze, hfull, hempty, guard, hguard] at hnext
      · let base : BacktrackReplay U :=
          { replay with sponge := { replay.sponge with absorbPos := 0 } }
        have hempty' : replay.outputs.isEmpty = false := by simpa using hempty
        simp only [squeeze, hfull, ite_true, hempty', Bool.false_eq_true, ite_false] at hnext
        change (base.permute >>= fun next => squeeze length (block + 1)
          { next with sponge := { next.sponge with squeezePos := 1 } }) = _ at hnext
        cases hp : base.permute with
        | none => simp [hp] at hnext
        | some mid =>
          have hbase : base.Consistent impl final := h
          obtain ⟨hstep, hmid⟩ := hbase.permute hp
          obtain ⟨output, hlookup, heq⟩ := Option.map_eq_some_iff.mp hstep
          have hstate : ({ base.sponge with state := output } : CanonicalDuplexSponge U) =
              mid.sponge := (Prod.mk.inj heq).2
          let advanced : BacktrackReplay U :=
            { mid with sponge := { mid.sponge with squeezePos := 1 } }
          have hrecursive : squeeze length (block + 1) advanced = some (.inr next) := by
            simpa only [hp, Option.bind_eq_bind, Option.bind_some] using hnext
          obtain ⟨made, hrun, hfinal⟩ := ih (block + 1) (replay := advanced) hmid hrecursive
          have hread : spongeOpStep impl replay.sponge .read =
              some ([replay.sponge.state], advanced.sponge) := by
            simp [spongeOpStep, hfull, hlookup, advanced, ← hstate, base]
          exact ⟨made ++ [replay.sponge.state], by
            simp only [List.replicate_succ, runSpongeOps, hread, Option.bind_some,
              hrun, Option.map_some], hfinal⟩
    · let advanced : BacktrackReplay U := { replay with sponge :=
        { replay.sponge with absorbPos := 0, squeezePos := replay.sponge.squeezePos + 1 } }
      have hrecursive : squeeze length block advanced = some (.inr next) := by
        simpa only [squeeze, hfull, ite_false] using hnext
      obtain ⟨made, hrun, hfinal⟩ := ih block (replay := advanced) h hrecursive
      have hread : spongeOpStep impl replay.sponge .read = some ([], advanced.sponge) := by
        simp [spongeOpStep, hfull, advanced]
      exact ⟨made, by
        simp only [List.replicate_succ, runSpongeOps, hread, Option.bind_some, hrun,
          Option.map_some, List.append_nil], hfinal⟩

variable {StmtIn : Type}

/-- A boundary returned by a squeeze is the final unanswered input at the reported block. -/
theorem Consistent.squeeze_boundary (length block : Nat) {replay : BacktrackReplay U}
    {table : SpongeTable StmtIn U} {final : CanonicalSpongeState U} {returned : Nat}
    (h : replay.Consistent table.partialPermutation final)
    (hnext : squeeze length block replay = some (.inl returned)) :
    ∃ steps, returned = block + steps ∧ iterateLookup table steps replay.sponge.state = some final ∧
      steps * SpongeSize.R U + (SpongeSize.R U - replay.sponge.squeezePos) < length := by
  induction length generalizing block replay with
  | zero => simp [squeeze] at hnext
  | succ length ih =>
    by_cases hfull : (replay.sponge.squeezePos : Nat) = SpongeSize.R U
    · by_cases hempty : replay.outputs = []
      · by_cases hguard : replay.inputs = [replay.sponge.state]
        · have hreturned : block = returned := by simpa [squeeze, hfull, hempty, hguard] using hnext
          obtain ⟨inputs, hinputs, houtputs⟩ := h
          have hi : inputs = [] := by simpa [hempty] using houtputs
          have hfinal : replay.sponge.state = final := by simpa [hi, hguard] using hinputs
          exact ⟨0, by omega, by simp [iterateLookup, hfinal], by simp [hfull]⟩
        · simp [squeeze, hfull, hempty, hguard] at hnext
      · let base : BacktrackReplay U :=
          { replay with sponge := { replay.sponge with absorbPos := 0 } }
        have hempty' : replay.outputs.isEmpty = false := by simpa using hempty
        simp only [squeeze, hfull, ite_true, hempty', Bool.false_eq_true, ite_false] at hnext
        change (base.permute >>= fun next => squeeze length (block + 1)
          { next with sponge := { next.sponge with squeezePos := 1 } }) = _ at hnext
        cases hp : base.permute with
        | none => simp [hp] at hnext
        | some mid =>
          have hbase : base.Consistent table.partialPermutation final := h
          obtain ⟨hstep, hmid⟩ := hbase.permute hp
          obtain ⟨output, hlookup, heq⟩ := Option.map_eq_some_iff.mp hstep
          have hstate : output = mid.sponge.state := congrArg (fun x => x.2.state) heq
          have hrecursive : squeeze length (block + 1)
              { mid with sponge := { mid.sponge with squeezePos := 1 } } =
                some (.inl returned) := by
            simpa only [hp, Option.bind_eq_bind, Option.bind_some] using hnext
          obtain ⟨steps, hreturned, hiter, hbound⟩ := ih (block + 1)
            (replay := { mid with sponge := { mid.sponge with squeezePos := 1 } }) hmid hrecursive
          refine ⟨steps + 1, by omega, ?_, ?_⟩
          · rw [iterateLookup_succ']
            change table.forwardLookup replay.sponge.state >>= _ = _
            have hlookup : table.forwardLookup replay.sponge.state = some output := hlookup
            rw [hlookup, Option.bind_eq_bind, Option.bind_some, hstate]
            exact hiter
          · have hone : ((1 : Fin (SpongeSize.R U + 1)) : Nat) = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt]
              have := SpongeSize.R_pos U
              omega
            simp only [hone] at hbound
            rw [Nat.add_mul, Nat.one_mul, hfull]
            have := SpongeSize.R_pos U
            omega
    · have hrecursive : squeeze length block
          { replay with sponge :=
            { replay.sponge with absorbPos := 0, squeezePos := replay.sponge.squeezePos + 1 } } =
              some (.inl returned) := by
        simpa only [squeeze, hfull, ite_false] using hnext
      obtain ⟨steps, hreturned, hiter, hbound⟩ := ih block (replay := { replay with sponge :=
        { replay.sponge with absorbPos := 0, squeezePos := replay.sponge.squeezePos + 1 } })
          h hrecursive
      refine ⟨steps, hreturned, hiter, ?_⟩
      have hlt : replay.sponge.squeezePos < Fin.last _ := by
        rw [Fin.lt_def]
        have := replay.sponge.squeezePos.is_le
        simp only [Fin.val_last]
        omega
      simp only [Fin.val_add_one_of_lt hlt] at hbound
      have := replay.sponge.squeezePos.is_le
      omega

end BacktrackReplay

/-- Each edge in a backtracking certificate agrees with the sampled table. -/
theorem SpongeTable.Records.backtrack_consistent
    {StmtIn : Type} [DecidableEq StmtIn] [DecidableEq U] {occurrences table : SpongeTable StmtIn U}
    (hrecord : SpongeTable.Records occurrences table) (hcf : table.CollisionFree)
    {input : CanonicalSpongeState U}
    (chain : DuplexSpongeFS.Backtrack.BacktrackSequence occurrences.toQueryLog input)
    (sponge : CanonicalDuplexSponge U) :
    (⟨sponge, chain.inputState, chain.outputState⟩ : BacktrackReplay U).Consistent
      table.partialPermutation input := by
  have hlen := chain.inputState_length_eq_outputState_length_succ
  have hne : chain.inputState ≠ [] := by
    intro h
    simp only [h, List.length_nil] at hlen
    omega
  refine ⟨chain.inputState.dropLast, ?_, ?_⟩
  · have hlast : chain.inputState.getLast hne = input := by
      simpa only [List.getLast_eq_getElem] using chain.last_inputState_eq_state
    simpa only [hlast] using (List.dropLast_append_getLast hne).symm
  · apply List.forall₂_of_length_eq_of_get
    · simp only [List.length_dropLast, hlen, Nat.add_sub_cancel]
    · intro i hi hj
      change i < chain.outputState.length at hj
      have hi' : i < chain.inputState.length := by omega
      have hpair := chain.permute_or_inv_in_trace ⟨i, hj⟩
      rw [SpongeTable.forward_mem_toQueryLog, SpongeTable.inverse_mem_toQueryLog] at hpair
      have hmem : (chain.inputState[i], chain.outputState[i]) ∈
          occurrences.filterMap SpongeTableEntry.edge? := by
        rcases hpair with hfwd | hinv
        · exact List.mem_filterMap.mpr ⟨.forward _ _, hfwd, rfl⟩
        · exact List.mem_filterMap.mpr ⟨.inverse _ _, hinv, rfl⟩
      have hlookup := SpongeTable.forwardLookup_of_edge_mem hrecord.queriesFresh hcf
        ((hrecord.pair_mem _ _).mp hmem)
      change table.forwardLookup (chain.inputState.dropLast[i]'hi) = some chain.outputState[i]
      rw [List.getElem_dropLast]
      exact hlookup

namespace Codec

variable [DecidableEq U]

/-- Cursor replay recovers the exact verifier-message node and block of an honest execution.
Prover-message branches are recovered using the concrete message parser's round-trip law. -/
theorem recoverVerifierNode_eq (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U) (fresh : Bool)
      (node : ChallengeNode plainRoles protocol) (block : Nat)
      (replay : BacktrackReplay U) (final : CanonicalDuplexSponge U),
      Codec.AlignedFrom protocol fresh codec →
      (fresh = true → replay.sponge.squeezePos = Fin.last _) →
      block * SpongeSize.R U < codec.challengeSize node →
      replay.Records impl (Codec.opsToChallenge codec node ++ List.replicate block .permute) final →
      recoverVerifierNode protocol codec replay = some (node, block)
  | .pure _, _, _, node, _, _, _, _, _, _, _ => node.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl (), h⟩, _, _, _, _, _, _, _ => nomatch h
  | .liftBind (.message X) rest, codec, fresh, ⟨.inr ⟨move, node⟩, hn⟩, block, replay, final,
      haligned, hfresh, hblock, hrecords => by
      let msgNode : MessageNode (.liftBind (.message X) rest) := ⟨Sum.inl (), rfl⟩
      have hrecorded : replay.Records impl
          ((codec.encode msgNode move).toList.map .write ++
            (Codec.opsToChallenge (codec.child move) ⟨node, hn⟩ ++
              List.replicate block .permute)) final := by
        simpa only [Codec.opsToChallenge, List.append_assoc] using hrecords
      let size := codec.messageSize msgNode
      have habs : ∃ (decoded : Vector U size) (after : BacktrackReplay U),
          replay.absorb size = some (decoded, after) ∧
          decoded.toList = (codec.encode msgNode move).toList ∧
          after.Records impl (Codec.opsToChallenge (codec.child move) ⟨node, hn⟩ ++
            List.replicate block .permute) final := by
        have h := hrecorded.absorb (codec.encode msgNode move).toList
        rw [Vector.length_toList] at h
        exact h
      obtain ⟨decoded, after, habs, hdecoded, hafter⟩ := habs
      have heq : decoded = codec.encode msgNode move := Vector.toList_inj.mp hdecoded
      subst decoded
      have hfull : (fresh || decide (0 < size)) = true → after.sponge.squeezePos = Fin.last _ := by
        intro h
        apply BacktrackReplay.absorb_squeezePos habs
        by_cases hsize : 0 < size
        · exact Or.inr hsize
        · simp only [hsize, decide_false, Bool.or_false] at h
          exact Or.inl (hfresh h)
      have hrec := recoverVerifierNode_eq impl (codec.child move) _ ⟨node, hn⟩ block
        after final (haligned move) hfull hblock hafter
      rw [recoverVerifierNode.eq_def]
      change (replay.absorb size >>= fun pair =>
        codec.parse msgNode pair.1 >>= fun message =>
        guard (codec.encode msgNode message = pair.1) >>= fun _ =>
        recoverVerifierNode (rest message) (codec.child message) pair.2 >>= fun found =>
          some ((⟨Sum.inr ⟨message, found.1.val⟩, found.1.property⟩ :
            ChallengeNode plainRoles (.liftBind (.message X) rest)), found.2)) = _
      rw [habs]
      simp only [Option.bind_eq_bind, Option.bind]
      rw [codec.parse_encode msgNode move]
      simp only [guard, ite_true, Option.pure_def, hrec]
  | .liftBind (.challenge C) rest, codec, _, ⟨.inl (), _⟩, block, replay, final,
      haligned, hfresh, hblock, hrecords => by
      obtain ⟨hinputs, hlen⟩ := hrecords.permute_inputs block
      have hfull := hfresh haligned.1
      have hsq := BacktrackReplay.squeeze_unanswered (codec.challengeSize ⟨.inl (), rfl⟩) 0 replay
        hinputs (by simpa [hfull, hlen] using hblock)
      simp only [Nat.zero_add, hlen] at hsq
      rw [recoverVerifierNode.eq_def]
      change (replay.squeeze (codec.challengeSize ⟨.inl (), rfl⟩) 0 >>= fun result =>
        match result with
        | .inl found => some ((⟨Sum.inl (), rfl⟩ :
            ChallengeNode plainRoles (.liftBind (.challenge C) rest)), found)
        | .inr after => recoverVerifierNode (rest ()) (codec.child ()) after >>= fun found =>
            some ((⟨Sum.inr ⟨(), found.1.val⟩, found.1.property⟩ :
              ChallengeNode plainRoles (.liftBind (.challenge C) rest)), found.2)) = _
      rw [hsq]
      rfl
  | .liftBind (.challenge C) rest, codec, _, ⟨.inr ⟨⟨⟩, node⟩, hn⟩, block, replay, final,
      haligned, _, hblock, hrecords => by
      have hrecorded : replay.Records impl
          (List.replicate (codec.challengeSize ⟨.inl (), rfl⟩) .read ++
            (Codec.opsToChallenge (codec.child ()) ⟨node, hn⟩ ++
              List.replicate block .permute)) final := by
        simpa only [Codec.opsToChallenge, List.append_assoc] using hrecords
      obtain ⟨after, hsq, hafter⟩ := hrecorded.squeeze (codec.challengeSize ⟨.inl (), rfl⟩) 0
      have hrec := recoverVerifierNode_eq impl (codec.child ()) false ⟨node, hn⟩ block
        after final haligned.2 (fun h => nomatch h) hblock hafter
      rw [recoverVerifierNode.eq_def]
      change (replay.squeeze (codec.challengeSize ⟨.inl (), rfl⟩) 0 >>= fun result =>
        match result with
        | .inl found => some ((⟨Sum.inl (), rfl⟩ :
            ChallengeNode plainRoles (.liftBind (.challenge C) rest)), found)
        | .inr after => recoverVerifierNode (rest ()) (codec.child ()) after >>= fun found =>
            some ((⟨Sum.inr ⟨(), found.1.val⟩, found.1.property⟩ :
              ChallengeNode plainRoles (.liftBind (.challenge C) rest)), found.2)) = _
      rw [hsq]
      simp only [Option.bind_eq_bind, Option.bind_some, hrec]

/-- Successful replay identifies an honest verifier-message boundary in the recorded table. -/
theorem recoverVerifierNode_sound {StmtIn : Type} (table : SpongeTable StmtIn U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U) (fresh : Bool)
      (replay : BacktrackReplay U) (final : CanonicalSpongeState U)
      (node : ChallengeNode plainRoles protocol) (block : Nat),
      Codec.AlignedFrom protocol fresh codec →
      (fresh = true → replay.sponge.squeezePos = Fin.last _) →
      replay.Consistent table.partialPermutation final →
      recoverVerifierNode protocol codec replay = some (node, block) →
      block * SpongeSize.R U < codec.challengeSize node ∧
        (runSpongeOps table.partialPermutation replay.sponge
          (Codec.opsToChallenge codec node ++ List.replicate block .permute)).map
            (fun result => result.2.state) = some final
  | .pure _, _, _, _, _, node, _, _, _, _, _ => node.val.elim
  | .liftBind (.message X) rest, codec, fresh, replay, final, node, block,
      haligned, hfresh, hconsistent, hnode => by
      rw [recoverVerifierNode.eq_def] at hnode
      let msgNode : MessageNode (.liftBind (.message X) rest) := ⟨Sum.inl (), rfl⟩
      let size := codec.messageSize msgNode
      change (replay.absorb size >>= fun pair =>
        codec.parse msgNode pair.1 >>= fun message =>
        guard (codec.encode msgNode message = pair.1) >>= fun _ =>
        recoverVerifierNode (rest message) (codec.child message) pair.2 >>= fun found =>
          some ((⟨Sum.inr ⟨message, found.1.val⟩, found.1.property⟩ :
            ChallengeNode plainRoles (.liftBind (.message X) rest)), found.2)) =
        some (node, block) at hnode
      cases habs : replay.absorb size with
      | none => simp [habs] at hnode
      | some pair =>
        obtain ⟨encoded, after⟩ := pair
        simp only [habs, Option.bind_eq_bind, Option.bind_some] at hnode
        cases hparse : codec.parse msgNode encoded with
        | none =>
          rw [hparse] at hnode
          cases hnode
        | some message =>
          rw [hparse] at hnode
          simp only [Option.bind_some] at hnode
          by_cases hencoded : codec.encode msgNode message = encoded
          · simp only [hencoded, guard, ite_true, Option.pure_def, Option.bind_some] at hnode
            obtain ⟨⟨child, childBlock⟩, hchild, heq⟩ := Option.bind_eq_some_iff.mp hnode
            have heq : ((⟨Sum.inr ⟨message, child.val⟩, child.property⟩ :
                ChallengeNode plainRoles (.liftBind (.message X) rest)), childBlock) =
                (node, block) := Option.some.inj heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            obtain ⟨made, hrun, hafter⟩ := hconsistent.absorb size habs
            have hfull : (fresh || decide (0 < size)) = true →
                after.sponge.squeezePos = Fin.last _ := by
              intro h
              apply BacktrackReplay.absorb_squeezePos habs
              by_cases hsize : 0 < size
              · exact Or.inr hsize
              · simp only [hsize, decide_false, Bool.or_false] at h
                exact Or.inl (hfresh h)
            obtain ⟨hbound, hresult⟩ := recoverVerifierNode_sound table (codec.child message)
              _ after final child childBlock (haligned message) hfull hafter hchild
            refine ⟨hbound, ?_⟩
            change (runSpongeOps table.partialPermutation replay.sponge
              (((codec.encode msgNode message).toList.map .write ++
                Codec.opsToChallenge (codec.child message) child) ++
                List.replicate childBlock .permute)).map _ = _
            rw [List.append_assoc, runSpongeOps_append, hencoded, hrun]
            simpa only [Option.bind_some, Option.map_map, Function.comp_def] using hresult
          · simp only [guard, hencoded, ite_false] at hnode
            change none = some _ at hnode
            cases hnode
  | .liftBind (.challenge C) rest, codec, _, replay, final, node, block,
      haligned, hfresh, hconsistent, hnode => by
      rw [recoverVerifierNode.eq_def] at hnode
      let size := codec.challengeSize ⟨.inl (), rfl⟩
      change (replay.squeeze size 0 >>= fun result => match result with
        | .inl found => some ((⟨.inl (), rfl⟩ :
            ChallengeNode plainRoles (.liftBind (.challenge C) rest)), found)
        | .inr after => recoverVerifierNode (rest ()) (codec.child ()) after >>= fun found =>
            some ((⟨.inr ⟨(), found.1.val⟩, found.1.property⟩ :
              ChallengeNode plainRoles (.liftBind (.challenge C) rest)), found.2)) =
        some (node, block) at hnode
      cases hsqueeze : replay.squeeze size 0 with
      | none => simp [hsqueeze] at hnode
      | some result =>
        simp only [hsqueeze, Option.bind_eq_bind, Option.bind_some] at hnode
        cases result with
        | inl found =>
          have heq : ((⟨.inl (), rfl⟩ :
              ChallengeNode plainRoles (.liftBind (.challenge C) rest)), found) =
              (node, block) := Option.some.inj hnode
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨steps, hsteps, hiter, hbound⟩ := hconsistent.squeeze_boundary size 0 hsqueeze
          simp only [Nat.zero_add] at hsteps
          subst found
          have hfull := hfresh haligned.1
          refine ⟨?_, ?_⟩
          · change steps * SpongeSize.R U < size
            simpa only [hfull, Fin.val_last, Nat.sub_self, Nat.add_zero] using hbound
          · exact (runSpongeOps_permute table steps replay.sponge).trans hiter
        | inr after =>
          obtain ⟨⟨child, childBlock⟩, hchild, heq⟩ := Option.bind_eq_some_iff.mp hnode
          have heq : ((⟨.inr ⟨(), child.val⟩, child.property⟩ :
              ChallengeNode plainRoles (.liftBind (.challenge C) rest)), childBlock) =
              (node, block) := Option.some.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨made, hrun, hafter⟩ := hconsistent.squeeze_complete size 0 hsqueeze
          obtain ⟨hbound, hresult⟩ := recoverVerifierNode_sound table (codec.child ())
            false after final child childBlock haligned.2 (fun h => nomatch h) hafter hchild
          refine ⟨hbound, ?_⟩
          change (runSpongeOps table.partialPermutation replay.sponge
            ((List.replicate size .read ++ Codec.opsToChallenge (codec.child ()) child) ++
              List.replicate childBlock .permute)).map _ = _
          rw [List.append_assoc, runSpongeOps_append, hrun]
          simpa only [Option.bind_some, Option.map_map, Function.comp_def] using hresult

variable {StmtIn : Type} [DecidableEq StmtIn]

/-- The concrete parser recovers an honest key from a log that represents the sampled table.
The log may retain repeated query occurrences; it need not itself be collision-free. -/
theorem backtrackSqueezeKey_eq_of_represents {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree) (occurrences : SpongeTable StmtIn U)
    (hindex : SpongeTable.ScanRepresents table (SpongeTable.scanIndex occurrences))
    (hlen : table.length ≤ occurrences.length)
    (hhashes : ∀ stmt, occurrences.hashLookup stmt = table.hashLookup stmt)
    (key : SqueezeKey StmtIn U δ protocol) (input : CanonicalSpongeState U)
    (hinput : honestSqueezeInput codec table key = some input) :
    backtrackSqueezeKey codec occurrences input = .some key := by
  obtain ⟨hblock, capacity, calls, final, hhash, hrun, hfinal⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec table key input).mp hinput
  have hstart : (startSponge capacity).state.capacitySegment = capacity :=
    CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)
  have hchain : HonestSpongeChain table key.stmt calls input.capacitySegment := by
    have h := HonestSpongeChain.runSpongeOps (Codec.opsToKey codec key)
      (by rw [hstart]; exact .start hhash) hrun
    simpa only [List.append_nil, hfinal] using h
  obtain ⟨seq, hscan, hstmt, hinputs, houtputs⟩ :=
    hchain.backtrackChain_of_index hcf occurrences.toQueryLog
      (DuplexSpongeFS.DSTraceStorage.ListBacked.DefaultTraceDelta.ofQueryLog occurrences.toQueryLog)
      (DuplexSpongeFS.DSTraceStorage.TraceNabla.ofQueryLog_isSubset occurrences.toQueryLog) hindex
      (by simpa [SpongeTable.toQueryLog] using hlen)
  let replay : BacktrackReplay U := ⟨startSponge capacity, seq.inputState, seq.outputState⟩
  have hrecords : replay.Records table.partialPermutation
      (key.salt.toList.map .write ++
        (Codec.opsToChallenge codec key.node ++ List.replicate key.block .permute)) final := by
    refine ⟨calls, ?_, ?_, houtputs⟩
    · simpa only [Codec.opsToKey, List.append_assoc] using hrun
    · simpa only [hfinal] using hinputs
  have habs : ∃ (salt : Vector U δ) (after : BacktrackReplay U),
      replay.absorb δ = some (salt, after) ∧ salt.toList = key.salt.toList ∧
      after.Records table.partialPermutation
        (Codec.opsToChallenge codec key.node ++ List.replicate key.block .permute) final := by
    have h := hrecords.absorb key.salt.toList
    rw [Vector.length_toList] at h
    exact h
  obtain ⟨salt, after, habs, hsalt, hafter⟩ := habs
  have hsalt : salt = key.salt := Vector.toList_inj.mp hsalt
  subst salt
  have hfull : after.sponge.squeezePos = Fin.last _ :=
    BacktrackReplay.absorb_squeezePos habs (Or.inl rfl)
  have hnode := recoverVerifierNode_eq table.partialPermutation codec true key.node
    key.block after final haligned (fun _ => hfull) hblock hafter
  have hparse : parseBacktrackChain codec occurrences input seq = some key := by
    unfold parseBacktrackChain
    rw [hstmt, hhashes, hhash]
    change (replay.absorb δ >>= fun result =>
      recoverVerifierNode protocol codec result.2 >>= fun found =>
        some (⟨key.stmt, result.1, found.1, found.2⟩ : SqueezeKey StmtIn U δ protocol)) = _
    rw [habs]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hnode]
    rfl
  unfold backtrackSqueezeKey
  dsimp only
  unfold DuplexSpongeFS.DSTraceStorage.ListBacked.DefaultTraceDelta.ofQueryLog at hscan ⊢
  rw [hscan]
  dsimp only
  rw [hparse]

/-- Repeated occurrences preserve honest-key recovery. The execution invariant supplies
the index, length and hash-lookup facts required by the finite backward scan. -/
theorem backtrackSqueezeKey_eq_of_records {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {table occurrences : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    (hrecord : SpongeTable.Records occurrences table)
    (key : SqueezeKey StmtIn U δ protocol) (input : CanonicalSpongeState U)
    (hinput : honestSqueezeInput codec table key = some input) :
    backtrackSqueezeKey codec occurrences input = .some key :=
  backtrackSqueezeKey_eq_of_represents codec haligned hcf occurrences
    hrecord.scanRepresents hrecord.length_le hrecord.hashLookup_eq key input hinput

/-- A key recovered during a prefix is recovered unchanged from the complete occurrence log. -/
theorem backtrackSqueezeKey_eq_of_prefix {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {newer table occurrences : SpongeTable StmtIn U} (hcf : (newer ++ table).CollisionFree)
    (hrecord : SpongeTable.Records occurrences (newer ++ table))
    (key : SqueezeKey StmtIn U δ protocol) (input : CanonicalSpongeState U)
    (hkey : recoverSqueezeKey codec table input = some key) :
    backtrackSqueezeKey codec occurrences input = .some key :=
  backtrackSqueezeKey_eq_of_records codec haligned hcf hrecord key input
    (honestSqueezeInput_append _ hrecord.queriesFresh hcf
      (honestSqueezeInput_of_recoverSqueezeKey _ _ _ _ hkey))

/-- The concrete backward scan and cursor replay recover every honest squeeze key outside a
capacity collision. Alignment ensures that a verifier message begins at a new squeeze block. -/
theorem backtrackSqueezeKey_eq {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    (key : SqueezeKey StmtIn U δ protocol) (input : CanonicalSpongeState U)
    (hinput : honestSqueezeInput codec table key = some input) :
    backtrackSqueezeKey codec table input = .some key :=
  backtrackSqueezeKey_eq_of_represents codec haligned hcf table
    (SpongeTable.scanIndex_represents hcf) le_rfl (fun _ => rfl) key input hinput

/-- For an aligned codec and a collision-free table, the executable parser inverts honest
sponge evaluation. The reverse direction runs BackTrack; it does not choose an existential key. -/
theorem parseSqueezeKey_eq_some_iff {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ protocol) :
    parseSqueezeKey codec table input = some key ↔
      honestSqueezeInput codec table key = some input := by
  constructor
  · exact honestSqueezeInput_of_recoverSqueezeKey codec table input key
  · intro hinput
    have hscan := backtrackSqueezeKey_eq codec haligned hcf key input hinput
    simp [parseSqueezeKey, recoverSqueezeKey, recoverSqueezeKeyCandidate, hscan, hinput]

/-- Once an input capacity has been recorded, later fresh queries cannot change the parser's
answer outside a capacity collision. This includes preserving the absence of a parsed key. -/
theorem parseSqueezeKey_append {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {newer table : SpongeTable StmtIn U}
    (hfresh : SpongeTable.QueriesFresh (newer ++ table))
    (hcf : (newer ++ table).CollisionFree) (input : CanonicalSpongeState U)
    (hcap : input.capacitySegment ∈ table.capacities) :
    parseSqueezeKey (δ := δ) codec (newer ++ table) input =
      parseSqueezeKey codec table input := by
  apply Option.ext
  intro key
  rw [parseSqueezeKey_eq_some_iff codec haligned hcf,
    parseSqueezeKey_eq_some_iff codec haligned hcf.of_append]
  exact ⟨fun h => Codec.honestSqueezeInput_of_append codec hfresh hcf h hcap,
    honestSqueezeInput_append _ hfresh hcf⟩

/-- A parsed backtracking certificate evaluates to its final input in the sampled table. -/
theorem parseBacktrackChain_sound {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {occurrences table : SpongeTable StmtIn U} (hrecord : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (chain : DuplexSpongeFS.Backtrack.BacktrackSequence occurrences.toQueryLog input)
    (key : SqueezeKey StmtIn U δ protocol)
    (hparse : parseBacktrackChain (δ := δ) codec occurrences input chain = some key) :
    honestSqueezeInput codec table key = some input := by
  unfold parseBacktrackChain at hparse
  cases hhash : occurrences.hashLookup chain.stmt with
  | none => simp [hhash] at hparse
  | some capacity =>
    rw [hhash] at hparse
    simp only [Option.bind_eq_bind, Option.bind_some] at hparse
    let replay : BacktrackReplay U := ⟨startSponge capacity, chain.inputState, chain.outputState⟩
    change (replay.absorb δ >>= fun pair =>
      recoverVerifierNode protocol codec pair.2 >>= fun found =>
        some (⟨chain.stmt, pair.1, found.1, found.2⟩ : SqueezeKey StmtIn U δ protocol)) =
      some key at hparse
    obtain ⟨⟨salt, after⟩, habs, hparse⟩ := Option.bind_eq_some_iff.mp hparse
    obtain ⟨⟨node, block⟩, hnode, heq⟩ := Option.bind_eq_some_iff.mp hparse
    have heq : (⟨chain.stmt, salt, node, block⟩ : SqueezeKey StmtIn U δ protocol) = key :=
      Option.some.inj heq
    subst key
    have hconsistent : replay.Consistent table.partialPermutation input :=
      hrecord.backtrack_consistent hcf chain (startSponge capacity)
    obtain ⟨saltCalls, hrun, hafter⟩ := hconsistent.absorb δ habs
    have hfull : after.sponge.squeezePos = Fin.last _ :=
      BacktrackReplay.absorb_squeezePos habs (Or.inl rfl)
    obtain ⟨hbound, hresult⟩ := recoverVerifierNode_sound table codec true
      after input node block haligned (fun _ => hfull) hafter hnode
    have hmap : (runSpongeOps table.partialPermutation (startSponge capacity)
        (Codec.opsToKey codec ⟨chain.stmt, salt, node, block⟩)).map
          (fun result => result.2.state) = some input := by
      rw [Codec.opsToKey, List.append_assoc, runSpongeOps_append, hrun]
      simpa only [Option.bind_some, Option.map_map, Function.comp_def] using hresult
    obtain ⟨⟨calls, final⟩, hrun, hfinal⟩ := Option.map_eq_some_iff.mp hmap
    apply (Codec.honestSqueezeInput_eq_some_iff codec table _ input).mpr
    refine ⟨hbound, capacity, calls, final, ?_, hrun, hfinal⟩
    exact (hrecord.hashLookup_eq chain.stmt).symm.trans hhash

/-- BackTrack cannot return a spurious key on a recorded, collision-free execution. -/
theorem honestSqueezeInput_of_backtrackSqueezeKey {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {occurrences table : SpongeTable StmtIn U} (hrecord : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol)
    (hkey : backtrackSqueezeKey codec occurrences input = .some key) :
    honestSqueezeInput codec table key = some input := by
  unfold backtrackSqueezeKey at hkey
  dsimp only at hkey
  split at hkey
  · cases hkey
  · cases hkey
  · rename_i chain hchain
    split at hkey
    · cases hkey
    · rename_i found hparse
      cases hkey
      exact parseBacktrackChain_sound codec haligned hrecord hcf input chain key hparse

/-- The raw parser on the occurrence log agrees with the checked parser on sampled answers. -/
theorem backtrackSqueezeKey_eq_some_iff_of_records {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (haligned : codec.ChallengesAligned)
    {occurrences table : SpongeTable StmtIn U} (hrecord : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) :
    backtrackSqueezeKey codec occurrences input = .some key ↔
      parseSqueezeKey codec table input = some key := by
  rw [parseSqueezeKey_eq_some_iff codec haligned hcf]
  exact ⟨honestSqueezeInput_of_backtrackSqueezeKey codec haligned hrecord hcf input key,
    backtrackSqueezeKey_eq_of_records codec haligned hcf hrecord key input⟩

/-! ## Parsing queries from the final log -/

variable {δ : Nat}

private theorem honestSqueezeInput_anchor {protocol : ProtocolSpec} (codec : Codec protocol U)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {key : SqueezeKey StmtIn U δ protocol} {input : CanonicalSpongeState U}
    (h : honestSqueezeInput codec table key = some input) :
    ∃ entry ∈ table, entry.sampledCapacity = input.capacitySegment := by
  obtain ⟨_, capacity, calls, final, hhash, hrun, rfl⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec table key input).mp h
  have hstart : (startSponge capacity).state.capacitySegment = capacity :=
    CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)
  have hchain : HonestSpongeChain table key.stmt (calls ++ []) final.state.capacitySegment :=
    HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hhash) hrun
  obtain ⟨entry, hmem, hcap, _⟩ := hchain.exists_anchor hcf
  exact ⟨entry, hmem, hcap⟩

/-- A cached honest squeeze input was first sampled by a forward query. An inverse-created
edge cannot lie on its hash-anchored execution outside a capacity collision. -/
theorem honestSqueezeInput_forward_mem {protocol : ProtocolSpec} (codec : Codec protocol U)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {key : SqueezeKey StmtIn U δ protocol} {input output : CanonicalSpongeState U}
    (h : honestSqueezeInput codec table key = some input)
    (hlookup : table.forwardLookup input = some output) :
    .forward input output ∈ table := by
  obtain ⟨_, capacity, calls, final, hhash, hrun, rfl⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec table key input).mp h
  have hstart : (startSponge capacity).state.capacitySegment = capacity :=
    CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)
  have hchain : HonestSpongeChain table key.stmt (calls ++ []) final.state.capacitySegment :=
    HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hhash) hrun
  exact hchain.forward_mem hcf hlookup

/-- Answering a forward query cannot create a new parsed key at its own input.
The new output has a different capacity, and all older anchors remain unchanged. -/
theorem parseSqueezeKey_forward_cons {protocol : ProtocolSpec} (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    {table : SpongeTable StmtIn U} (input output : CanonicalSpongeState U)
    (hfresh : SpongeTable.QueriesFresh (.forward input output :: table))
    (hcf : SpongeTable.CollisionFree (.forward input output :: table)) :
    parseSqueezeKey (δ := δ) codec (.forward input output :: table) input =
      parseSqueezeKey codec table input := by
  apply Option.ext
  intro key
  rw [parseSqueezeKey_eq_some_iff codec haligned hcf,
    parseSqueezeKey_eq_some_iff codec haligned hcf.2.2]
  constructor
  · intro h
    obtain ⟨entry, hmem, hcap⟩ := honestSqueezeInput_anchor codec hcf h
    have hold : entry ∈ table := by
      rcases List.mem_cons.mp hmem with rfl | hold
      · exact False.elim (hcf.2.1 (List.mem_singleton.mpr hcap))
      · exact hold
    have hin : input.capacitySegment ∈ table.capacities :=
      SpongeTable.mem_capacities hold (hcap ▸ List.mem_cons_self ..)
    exact Codec.honestSqueezeInput_of_append codec (newer := [.forward input output])
      hfresh hcf h hin
  · exact honestSqueezeInput_append _ (newer := [.forward input output]) hfresh hcf

/-- A recorded forward occurrence preserves the parser at that query's input, whether its
answer is newly sampled or cached. -/
theorem parseSqueezeKey_recorded_forward {protocol : ProtocolSpec} (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    {table next : SpongeTable StmtIn U} {input output : CanonicalSpongeState U}
    (hstep : SpongeTable.Recorded table (.forward input output) next)
    (hfresh : next.QueriesFresh) (hcf : next.CollisionFree) :
    parseSqueezeKey (δ := δ) codec next input = parseSqueezeKey codec table input := by
  cases hstep with
  | forward_cached => rfl
  | forward_fresh => exact parseSqueezeKey_forward_cons codec haligned input output hfresh hcf

/-- BackTrack run on the final log classifies an earlier forward query exactly as it did just
before that query. In particular, later entries cannot turn an omitted query into a source query. -/
theorem backtrackSqueezeKey_recorded_forward {protocol : ProtocolSpec} (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    {before after newer past all : SpongeTable StmtIn U}
    (hpast : SpongeTable.Records past before)
    {input output : CanonicalSpongeState U}
    (hstep : SpongeTable.Recorded before (.forward input output) after)
    (hall : SpongeTable.Records all (newer ++ after))
    (hcf : SpongeTable.CollisionFree (newer ++ after)) :
    backtrackSqueezeKey (δ := δ) codec all input = backtrackSqueezeKey codec past input := by
  have hafter := hpast.cons hstep
  have hcfAfter : after.CollisionFree := hcf.of_append
  have hcfBefore : before.CollisionFree := by
    cases hstep with
    | forward_cached => exact hcfAfter
    | forward_fresh => exact hcfAfter.2.2
  have hinput : input.capacitySegment ∈ after.capacities := by
    cases hstep with
    | forward_cached h => exact SpongeTable.input_mem_capacities_of_forwardLookup h
    | forward_fresh => exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hparser : parseSqueezeKey (δ := δ) codec (newer ++ after) input =
      parseSqueezeKey codec before input :=
    (parseSqueezeKey_append codec haligned hall.queriesFresh hcf input hinput).trans
      (parseSqueezeKey_recorded_forward codec haligned hstep hafter.queriesFresh hcfAfter)
  have hsome (key : SqueezeKey StmtIn U δ protocol) :
      backtrackSqueezeKey codec all input = .some key ↔
        backtrackSqueezeKey codec past input = .some key := by
    rw [backtrackSqueezeKey_eq_some_iff_of_records codec haligned hall hcf,
      backtrackSqueezeKey_eq_some_iff_of_records codec haligned hpast hcfBefore, hparser]
  have hneAll := hall.backtrackSqueezeKey_ne_err (δ := δ) codec hcf input
  have hnePast := hpast.backtrackSqueezeKey_ne_err (δ := δ) codec hcfBefore input
  cases hleft : backtrackSqueezeKey (δ := δ) codec all input with
  | err => exact False.elim (hneAll hleft)
  | noResult =>
    cases hright : backtrackSqueezeKey (δ := δ) codec past input with
    | err => exact False.elim (hnePast hright)
    | noResult => rfl
    | some key =>
      have h := (hsome key).mpr hright
      rw [hleft] at h
      cases h
  | some key => exact ((hsome key).mp hleft).symm

end Codec

namespace StaticCodec

variable [DecidableEq U] {StmtIn : Type} [DecidableEq StmtIn]

/-- Static wrapper forwarding to `Codec.backtrackSqueezeKey_eq`. -/
theorem backtrackSqueezeKey_eq {δ : Nat} (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned) {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) (input : CanonicalSpongeState U)
    (hinput : honestSqueezeInput (toCodec schedule sc) table key = some input) :
    backtrackSqueezeKey (toCodec schedule sc) table input = .some key :=
  Codec.backtrackSqueezeKey_eq (toCodec schedule sc) (toCodec_challengesAligned haligned)
    hcf key input hinput

/-- Static wrapper forwarding to `Codec.parseSqueezeKey_eq_some_iff`. -/
theorem parseSqueezeKey_eq_some_iff {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ schedule.toProtocol) :
    parseSqueezeKey (toCodec schedule sc) table input = some key ↔
      honestSqueezeInput (toCodec schedule sc) table key = some input :=
  Codec.parseSqueezeKey_eq_some_iff (toCodec schedule sc) (toCodec_challengesAligned haligned)
    hcf input key

/-- Static wrapper forwarding to `Codec.backtrackSqueezeKey_eq_some_iff_of_records`. -/
theorem backtrackSqueezeKey_eq_some_iff_of_records {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {occurrences table : SpongeTable StmtIn U} (hrecord : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) :
    backtrackSqueezeKey (toCodec schedule sc) occurrences input = .some key ↔
      parseSqueezeKey (toCodec schedule sc) table input = some key :=
  Codec.backtrackSqueezeKey_eq_some_iff_of_records (toCodec schedule sc)
    (toCodec_challengesAligned haligned) hrecord hcf input key

/-- Static wrapper forwarding to `Codec.backtrackSqueezeKey_eq_of_prefix`. -/
theorem backtrackSqueezeKey_eq_of_prefix {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {newer table occurrences : SpongeTable StmtIn U} (hcf : (newer ++ table).CollisionFree)
    (hrecord : SpongeTable.Records occurrences (newer ++ table))
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) (input : CanonicalSpongeState U)
    (hkey : recoverSqueezeKey (toCodec schedule sc) table input = some key) :
    backtrackSqueezeKey (toCodec schedule sc) occurrences input = .some key :=
  Codec.backtrackSqueezeKey_eq_of_prefix (toCodec schedule sc) (toCodec_challengesAligned haligned)
    hcf hrecord key input hkey

/-- Static wrapper forwarding to `Codec.backtrackSqueezeKey_eq_of_records`. -/
theorem backtrackSqueezeKey_eq_of_records {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table occurrences : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    (hrecord : SpongeTable.Records occurrences table)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) (input : CanonicalSpongeState U)
    (hinput : honestSqueezeInput (toCodec schedule sc) table key = some input) :
    backtrackSqueezeKey (toCodec schedule sc) occurrences input = .some key :=
  Codec.backtrackSqueezeKey_eq_of_records (toCodec schedule sc)
    (toCodec_challengesAligned haligned) hcf hrecord key input hinput

/-- Static wrapper forwarding to `Codec.backtrackSqueezeKey_recorded_forward`. -/
theorem backtrackSqueezeKey_recorded_forward {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {before after newer past all : SpongeTable StmtIn U}
    (hpast : SpongeTable.Records past before) {input output : CanonicalSpongeState U}
    (hstep : SpongeTable.Recorded before (.forward input output) after)
    (hall : SpongeTable.Records all (newer ++ after))
    (hcf : SpongeTable.CollisionFree (newer ++ after)) :
    backtrackSqueezeKey (δ := δ) (toCodec schedule sc) all input =
      backtrackSqueezeKey (toCodec schedule sc) past input :=
  Codec.backtrackSqueezeKey_recorded_forward (toCodec schedule sc)
    (toCodec_challengesAligned haligned) hpast hstep hall hcf

/-- Static wrapper forwarding to `Codec.honestSqueezeInput_forward_mem`. -/
theorem honestSqueezeInput_forward_mem {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {key : SqueezeKey StmtIn U δ schedule.toProtocol} {input output : CanonicalSpongeState U}
    (h : honestSqueezeInput (toCodec schedule sc) table key = some input)
    (hlookup : table.forwardLookup input = some output) :
    .forward input output ∈ table :=
  Codec.honestSqueezeInput_forward_mem (toCodec schedule sc) hcf h hlookup

/-- Static wrapper forwarding to `Codec.honestSqueezeInput_of_backtrackSqueezeKey`. -/
theorem honestSqueezeInput_of_backtrackSqueezeKey {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {occurrences table : SpongeTable StmtIn U} (hrecord : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol)
    (hkey : backtrackSqueezeKey (toCodec schedule sc) occurrences input = .some key) :
    honestSqueezeInput (toCodec schedule sc) table key = some input :=
  Codec.honestSqueezeInput_of_backtrackSqueezeKey (toCodec schedule sc)
    (toCodec_challengesAligned haligned) hrecord hcf input key hkey

/-- Static wrapper forwarding to `Codec.parseSqueezeKey_append`. -/
theorem parseSqueezeKey_append {δ : Nat} (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned) {newer table : SpongeTable StmtIn U}
    (hfresh : SpongeTable.QueriesFresh (newer ++ table)) (hcf : (newer ++ table).CollisionFree)
    (input : CanonicalSpongeState U) (hcap : input.capacitySegment ∈ table.capacities) :
    parseSqueezeKey (δ := δ) (toCodec schedule sc) (newer ++ table) input =
      parseSqueezeKey (toCodec schedule sc) table input :=
  Codec.parseSqueezeKey_append (toCodec schedule sc) (toCodec_challengesAligned haligned)
    hfresh hcf input hcap

end StaticCodec

end Interactive.DuplexSponge
