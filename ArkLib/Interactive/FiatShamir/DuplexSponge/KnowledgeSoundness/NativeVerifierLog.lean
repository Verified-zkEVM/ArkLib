/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionDirectCache
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.SimulatorReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeAdaptiveCoupling
/-!
# The verifier's translated query log

The verifier completes the proof path by absorbing the salt and messages and squeezing the
verifier messages. The first permutation input of each squeeze identifies its word key. On a
collision-free replay, BackTrack recovers exactly these keys in path order. Reading the
completed word cache at these keys and appending the ambient decision log recovers the
salted Fiat–Shamir verifier log.

## Main results

* `Codec.completeFromStart_loggedInputs` identifies the logged forward inputs with
  the permutation calls of the unit-level operations.
* `Codec.completeFromStart_firstSqueezeWordKeys` identifies the ordered keys recovered
  by BackTrack from that log.
* `D2SQuery.trackedTotal_forward_replay` preserves all forward answers of a successful
  tracked execution, including the recorded log.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleSpec OracleComp Interaction PFunctor FreeM

namespace Codec

variable {U : Type} [SpongeSize U] [SpongeUnit U]

/-- Each verifier message starts at a permutation call in the chronological sponge execution.
The selected calls occur in the same order as the verifier messages on the path. -/
theorem exists_firstSqueezeInputs (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U)
      (path : Path protocol) (fresh : Bool)
      {sponge final : CanonicalDuplexSponge U} {made : List (CanonicalSpongeState U)},
      Codec.AlignedFrom protocol fresh codec → (fresh = true → sponge.squeezePos = Fin.last _) →
      (∀ node, 0 < codec.challengeSize node) →
      runSpongeOps impl sponge (codec.pathOps path) = some (made, final) →
      ∃ boundaries : List (ChallengeNode plainRoles protocol × CanonicalSpongeState U),
        boundaries.map Prod.fst = pathNodes protocol path ∧
        (boundaries.map Prod.snd).Sublist made.reverse ∧
        ∀ p ∈ boundaries, ∃ calls reached,
          runSpongeOps impl sponge (codec.opsToChallenge p.1) = some (calls, reached) ∧
          reached.state = p.2
  | .pure _, _, _, _, _, _, _, _, _, _, hrun => by
    cases hrun
    exact ⟨[], rfl, List.nil_sublist _, by simp⟩
  | .liftBind (.message X) rest, codec, ⟨move, path⟩, fresh, _, _, _, haligned,
      hfresh, hpos, hrun => by
    obtain ⟨writes, mid, later, hwrite, htail, rfl⟩ := runSpongeOps_append_eq_some hrun
    let child : ChallengeNode plainRoles (rest move) →
        ChallengeNode plainRoles (.liftBind (.message X) rest) :=
      ChallengeNode.child (roles := plainRoles) (next := rest) move
    have hmid : (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) = true →
        mid.squeezePos = Fin.last _ := by
      intro h
      apply runSpongeOps_write_squeezePos impl _ hwrite
      by_cases hs : 0 < codec.messageSize ⟨.inl (), rfl⟩
      · left
        intro hnil
        have hlen := congrArg List.length hnil
        rw [Vector.length_toList, List.length_nil] at hlen
        exact absurd hlen (Nat.ne_of_gt hs)
      · right
        simp only [hs, decide_false, Bool.or_false] at h
        exact hfresh h
    obtain ⟨bs, hnodes, hsub, hreach⟩ := exists_firstSqueezeInputs impl (codec.child move) path
      (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) (haligned move) hmid
      (fun node => hpos (child node)) htail
    refine ⟨bs.map (fun p => (child p.1, p.2)), ?_, ?_, ?_⟩
    · conv_rhs => change (pathNodes (rest move) path).map child
      simpa only [List.map_map, Function.comp_def] using congrArg (List.map child) hnodes
    · simpa only [List.reverse_append, List.map_map, Function.comp_def]
        using hsub.trans (List.sublist_append_right writes.reverse later.reverse)
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨calls, reached, hrun, hr⟩ := hreach q hq
      exact ⟨calls ++ writes, reached, runSpongeOps_append_of_eq_some hwrite hrun, hr⟩
  | .liftBind (.challenge C) rest, codec, ⟨⟨⟩, path⟩, _, sponge, _, _, haligned,
      hfresh, hpos, hrun => by
    obtain ⟨reads, mid, later, hread, htail, rfl⟩ := runSpongeOps_append_eq_some hrun
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let child : ChallengeNode plainRoles (rest ()) →
        ChallengeNode plainRoles (.liftBind (.challenge C) rest) :=
      ChallengeNode.child (roles := plainRoles) (next := rest) ()
    have hsize : 0 < codec.challengeSize ⟨.inl (), rfl⟩ := hpos root
    have hfull := hfresh haligned.1
    have hfirst : ∃ rs, reads.reverse = sponge.state :: rs := by
      obtain ⟨count, hcount⟩ : ∃ count, codec.challengeSize ⟨.inl (), rfl⟩ = count + 1 :=
        ⟨codec.challengeSize ⟨.inl (), rfl⟩ - 1, by omega⟩
      rw [hcount, List.replicate_succ] at hread
      obtain ⟨first, nextSponge, rs, hstep, _, rfl⟩ := runSpongeOps_cons_eq_some hread
      simp only [spongeOpStep, hfull, Fin.val_last, ite_true] at hstep
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hstep
      cases heq
      exact ⟨rs.reverse, by simp⟩
    obtain ⟨bs, hnodes, hsub, hreach⟩ := exists_firstSqueezeInputs impl (codec.child ()) path
      false haligned.2 (fun hf => nomatch hf) (fun node => hpos (child node)) htail
    refine ⟨(root, sponge.state) :: bs.map (fun p => (child p.1, p.2)), ?_, ?_, ?_⟩
    · conv_rhs => change root :: (pathNodes (rest ()) path).map child
      simpa only [List.map_cons, List.map_map, Function.comp_def] using
        congrArg (fun ns => root :: ns.map child) hnodes
    · obtain ⟨rs, hfirst⟩ := hfirst
      simp only [List.reverse_append, hfirst, List.cons_append, List.map_cons, List.map_map,
        Function.comp_def]
      exact (hsub.trans (List.sublist_append_right rs later.reverse)).cons_cons _
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨[], sponge, rfl, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨calls, reached, hrun, hr⟩ := hreach q hq
        exact ⟨calls ++ reads, reached, runSpongeOps_append_of_eq_some hread hrun, hr⟩


variable {StmtIn : Type} [DecidableEq StmtIn] [DecidableEq U]

/-- The word key emitted by BackTrack at the first block of a verifier message. -/
def firstSqueezeWordKey {protocol : ProtocolSpec} (codec : Codec protocol U)
    {δ : Nat} (occurrences : SpongeTable StmtIn U)
    (input : CanonicalSpongeState U) :
    Option (StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :=
  match backtrackSqueezeKey (δ := δ) codec occurrences input with
  | .some key => if key.block = 0 then some (key.stmt, key.salt, key.node) else none
  | _ => none

/-- On a collision-free run BackTrack emits a word key exactly at its honest first squeeze input. -/
theorem firstSqueezeWordKey_eq_some_iff {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned) {occurrences table : SpongeTable StmtIn U}
    (hrecord : SpongeTable.Records occurrences table) (hcf : table.CollisionFree)
    (input : CanonicalSpongeState U) (key : StmtIn × Vector U δ ×
      ChallengeNode plainRoles protocol) :
    firstSqueezeWordKey codec occurrences input = some key ↔
      honestSqueezeInput codec table ⟨key.1, key.2.1, key.2.2, 0⟩ = some input := by
  constructor
  · intro h
    unfold firstSqueezeWordKey at h
    split at h
    · rename_i found hfound
      split at h
      · rename_i hzero
        cases h
        have hh := Codec.honestSqueezeInput_of_backtrackSqueezeKey codec haligned hrecord hcf
          input found hfound
        rcases found with ⟨stmt, salt, node, block⟩
        dsimp only at hzero
        subst block
        exact hh
      · contradiction
    · contradiction
  · intro h
    have hk := Codec.backtrackSqueezeKey_eq_of_records codec haligned hcf hrecord _ input h
    simp [firstSqueezeWordKey, hk]

/-- BackTrack recovers the verifier's word keys in path order, with every path node emitted once. -/
theorem firstSqueezeWordKeys_eq_pathNodes {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned) (hpos : ∀ node, 0 < codec.challengeSize node)
    {occurrences table : SpongeTable StmtIn U} (hrecord : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path protocol) (capacity : Vector U (SpongeSize.C U))
    (hcap : table.hashLookup stmt = some capacity) {final : CanonicalDuplexSponge U}
    {made : List (CanonicalSpongeState U)}
    (hrun : runSpongeOps table.partialPermutation (startSponge capacity)
      (salt.toList.map .write ++ codec.pathOps path) = some (made, final)) :
    made.reverse.filterMap (firstSqueezeWordKey codec occurrences) =
      (pathNodes protocol path).map (fun node => (stmt, salt, node)) := by
  obtain ⟨saltMade, start, pathMade, hsalt, hpath, hmade⟩ := runSpongeOps_append_eq_some hrun
  have hfull := runSpongeOps_write_squeezePos _ _ hsalt (Or.inr rfl)
  obtain ⟨boundaries, hnodes, hsub, hreach⟩ := exists_firstSqueezeInputs table.partialPermutation
    codec path true haligned (fun _ => hfull) hpos hpath
  let key := firstSqueezeWordKey (δ := δ) codec occurrences
  let withContext := fun (node : ChallengeNode plainRoles protocol) => (stmt, salt, node)
  have hsound (p : ChallengeNode plainRoles protocol × CanonicalSpongeState U)
      (hp : p ∈ boundaries) : key p.2 = some (withContext p.1) := by
    obtain ⟨calls, reached, hrun, hstate⟩ := hreach p hp
    refine (firstSqueezeWordKey_eq_some_iff codec haligned hrecord hcf _ _).mpr ?_
    apply (Codec.honestSqueezeInput_eq_some_iff codec table _ _).mpr
    refine ⟨by simpa [withContext] using hpos p.1, capacity, calls ++ saltMade,
      reached, hcap, ?_, hstate⟩
    simpa only [Codec.opsToKey, withContext, List.replicate_zero, List.append_nil] using
      runSpongeOps_append_of_eq_some hsalt hrun
  have hfilter : (boundaries.map Prod.snd).filterMap key =
      (pathNodes protocol path).map withContext := by
    simp only [List.filterMap_map, Function.comp_def]
    have heq := List.filterMap_eq_map_iff_forall_eq_some.mpr (fun p hp => hsound p hp)
    rw [heq, ← hnodes, List.map_map]
    rfl
  have hsub' : ((pathNodes protocol path).map withContext).Sublist
      (made.reverse.filterMap key) := by
    have h := hsub.trans (List.sublist_append_right saltMade.reverse pathMade.reverse)
    rw [← List.reverse_append, ← hmade] at h
    simpa only [hfilter] using h.filterMap key
  have hstart : (startSponge capacity).state.capacitySegment = capacity :=
    CanonicalSpongeState.capacitySegment_startState capacity (SpongeSize.R_plus_C_eq_N U)
  have hchain : HonestSpongeChain table stmt (made ++ []) final.state.capacitySegment :=
    HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hcap) hrun
  have hdistinct : made.reverse.Nodup := List.nodup_reverse.mpr
    (List.Nodup.of_map CanonicalSpongeState.capacitySegment
      (by simpa only [List.append_nil] using hchain.capacities_nodup hcf))
  have hkeyDistinct : (made.reverse.filterMap key).Nodup := hdistinct.filterMap (by
    intro x y k hx hy
    simp only [Option.mem_def] at hx hy
    have hx' := (firstSqueezeWordKey_eq_some_iff codec haligned hrecord hcf x k).mp hx
    have hy' := (firstSqueezeWordKey_eq_some_iff codec haligned hrecord hcf y k).mp hy
    exact Option.some.inj (hx'.symm.trans hy'))
  apply (hsub'.eq_of_length_le (hkeyDistinct.length_le_of_subset ?_)).symm
  intro k hk
  obtain ⟨input, hin, hk⟩ := List.mem_filterMap.mp hk
  have hinput := (firstSqueezeWordKey_eq_some_iff codec haligned hrecord hcf input k).mp hk
  obtain ⟨node, hnode, hctx⟩ := Codec.exists_pathNode_of_mem_calls codec hcf hcap hrun
    (List.mem_reverse.mp hin) hinput
  exact List.mem_map.mpr ⟨node, hnode, hctx.symm⟩


end Codec

section PermutationInputs

variable {κ α β X : Type} {spec : OracleSpec κ}

/-- Interpret a program against a partial oracle and retain its selected inputs, newest first. -/
private def runInputs (observe : κ → Option X) (impl : QueryImpl spec Option)
    (program : OracleComp spec α) : Option (List X × α) :=
  (simulateQ impl program.withQueryLog).map fun result =>
    ((result.2.filterMap fun entry => observe entry.1).reverse, result.1)

@[simp] private theorem runInputs_pure (observe : κ → Option X) (impl : QueryImpl spec Option)
    (value : α) : runInputs observe impl (pure value) = some ([], value) := rfl

private theorem runInputs_map (observe : κ → Option X) (impl : QueryImpl spec Option)
    (program : OracleComp spec α) (f : α → β) :
    runInputs observe impl (f <$> program) =
      (runInputs observe impl program).map (fun result => (result.1, f result.2)) := by
  unfold runInputs
  rw [withQueryLog_map, simulateQ_map]
  cases simulateQ impl program.withQueryLog <;> rfl

private theorem runInputs_bind (observe : κ → Option X) (impl : QueryImpl spec Option)
    (program : OracleComp spec α) (next : α → OracleComp spec β) :
    runInputs observe impl (program >>= next) =
      (runInputs observe impl program).bind fun first =>
        (runInputs observe impl (next first.2)).map fun last => (last.1 ++ first.1, last.2) := by
  unfold runInputs
  rw [withQueryLog_bind, simulateQ_bind]
  cases h : simulateQ impl program.withQueryLog with
  | none => rfl
  | some first =>
    simp only [Option.bind_some, Option.map_some, simulateQ_map]
    cases hnext : simulateQ impl (next first.1).withQueryLog <;>
      simp [hnext, List.reverse_append]

private theorem runInputs_query (observe : κ → Option X) (impl : QueryImpl spec Option)
    (key : spec.Domain) : runInputs observe impl (query (spec := spec) key) =
      (impl key).map fun value => ((observe key).toList, value) := by
  unfold runInputs
  change (simulateQ impl (liftM (OracleSpec.query key) : OracleComp spec _).withQueryLog).map _ = _
  rw [withQueryLog_query, simulateQ_bind, simulateQ_spec_query]
  cases impl key <;> cases h : observe key <;> simp [h, simulateQ_pure]

variable {U : Type} [SpongeSize U] [SpongeUnit U]

private theorem runInputs_absorb (impl : PartialSpongePermutation U) :
    ∀ (sponge : CanonicalDuplexSponge U) (units : List U),
      runInputs some impl (sponge.absorb units) =
        runSpongeOps impl sponge (units.map .write)
  | _, [] => rfl
  | sponge, unit :: units => by
    rw [DuplexSponge.absorb.eq_2]
    split_ifs with h
    · simp only [runInputs_bind, runInputs_query, List.map_cons, runSpongeOps, spongeOpStep, h,
        ite_true]
      cases impl sponge.state with
      | none => rfl
      | some value =>
        simp only [Option.map_some, Option.bind_some, runInputs_absorb impl _ units]
        rfl
    · simp only [List.map_cons, runSpongeOps, spongeOpStep, h, ite_false, Option.bind_some,
        runInputs_absorb impl _ units]
      let mid : CanonicalDuplexSponge U :=
        ⟨Vector.set sponge.state sponge.absorbPos unit sponge.absorbPos_lt_N,
          sponge.absorbPos + 1, Fin.last _⟩
      change runSpongeOps impl mid _ = (runSpongeOps impl mid _).map _
      cases runSpongeOps impl mid (units.map .write) <;> simp

private theorem runInputs_squeeze (impl : PartialSpongePermutation U) :
    ∀ (sponge : CanonicalDuplexSponge U) (len : Nat),
      (runInputs some impl (sponge.squeeze len)).map
        (fun out => (out.1, out.2.2)) = runSpongeOps impl sponge (List.replicate len .read)
  | _, 0 => rfl
  | sponge, len + 1 => by
      rw [DuplexSponge.squeeze.eq_2]
      simp only [DuplexSponge.squeezeOne, LawfulMonad.pure_bind]
      split_ifs with h
      · simp only [runInputs_bind, runInputs_query, runInputs_pure, List.replicate_succ,
          runSpongeOps, spongeOpStep, h, ite_true]
        cases impl sponge.state with
        | none => rfl
        | some output =>
          let mid : CanonicalDuplexSponge U := ⟨output, 0, 0 + 1⟩
          have ih := runInputs_squeeze impl mid len
          simp only [Option.map_some, Option.bind_some, List.nil_append] at *
          rw [← ih]
          cases hh : runInputs some impl (mid.squeeze len) <;> simp [mid] at hh ⊢
      · simp only [runInputs_bind, runInputs_pure, List.replicate_succ, runSpongeOps,
          spongeOpStep, h, ite_false, Option.bind_some]
        let mid : CanonicalDuplexSponge U := ⟨sponge.state, 0, sponge.squeezePos + 1⟩
        have ih := runInputs_squeeze impl mid len
        rw [← ih]
        cases hh : runInputs some impl (mid.squeeze len) <;> simp [mid] at hh ⊢

private theorem runInputs_completeSponge (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U) (path : Path protocol)
      (sponge : CanonicalDuplexSponge U),
      (runInputs some impl (completeSponge protocol codec path sponge)).map
        (fun r => (r.1, r.2.2)) =
        runSpongeOps impl sponge (codec.pathOps path)
  | .pure _, _, ⟨⟩, _ => rfl
  | .liftBind (.message X) rest, codec, ⟨msg, path⟩, sponge => by
      change (runInputs some impl (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ msg).toList >>=
        fun mid => completeSponge (rest msg) (codec.child msg) path mid >>= fun r =>
          pure (TranscriptAt.prepend (a := .message X) (rest := rest) msg
            r.1, r.2))).map (fun r => (r.1, r.2.2)) =
        runSpongeOps impl sponge ((codec.encode ⟨.inl (), rfl⟩ msg).toList.map .write ++
          (codec.child msg).pathOps path)
      rw [runInputs_bind, runInputs_absorb, runSpongeOps_append]
      cases runSpongeOps impl sponge ((codec.encode ⟨.inl (), rfl⟩ msg).toList.map .write) with
      | none => rfl
      | some mid =>
        simp only [Option.bind_some, runInputs_bind, runInputs_pure]
        rw [← runInputs_completeSponge impl (codec.child msg) path mid.2]
        cases runInputs some impl (completeSponge (rest msg) (codec.child msg) path mid.2) <;> simp
  | .liftBind (.challenge C) rest, codec, ⟨⟨⟩, path⟩, sponge => by
      change (runInputs some impl (sponge.squeeze (codec.challengeSize ⟨.inl (), rfl⟩) >>= fun r =>
        completeSponge (rest ()) (codec.child ()) path r.2 >>= fun t =>
          pure (f := OracleComp _)
            (α := TranscriptAt plainRoles (.liftBind (.challenge C) rest) ⟨⟨⟩, path⟩ ×
              CanonicalDuplexSponge U)
            (TranscriptAt.prepend (a := .challenge C) (rest := rest)
              (codec.decode ⟨.inl (), rfl⟩ r.1) t.1, t.2))).map (fun r => (r.1, r.2.2)) =
        runSpongeOps impl sponge (List.replicate (codec.challengeSize ⟨.inl (), rfl⟩) .read ++
          (codec.child ()).pathOps path)
      rw [runInputs_bind, runSpongeOps_append, ← runInputs_squeeze]
      cases runInputs some impl (sponge.squeeze (codec.challengeSize ⟨.inl (), rfl⟩)) with
      | none => rfl
      | some mid =>
        simp only [Option.bind_some, Option.map_some, runInputs_bind, runInputs_pure]
        rw [← runInputs_completeSponge impl (codec.child ()) path mid.2.2]
        cases runInputs some impl (completeSponge (rest ()) (codec.child ()) path mid.2.2) <;> simp

variable {StmtIn : Type} [DecidableEq StmtIn] [DecidableEq U]

omit [SpongeUnit U] in
private theorem runInputs_liftPermutation (table : SpongeTable StmtIn U)
    (program : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    runInputs (Sum.elim (fun _ : StmtIn => none) some) (spongeTableImpl table)
      (liftComp program (duplexSpongeForwardOracle StmtIn U)) =
        runInputs some table.partialPermutation program := by
  unfold runInputs
  rw [withQueryLog_liftComp_right, simulateQ_map, QueryImpl.simulateQ_liftComp_right_eq_of_apply
    _ table.partialPermutation (fun _ => rfl)]
  cases simulateQ table.partialPermutation program.withQueryLog <;>
    simp [QueryLog.inr, List.filterMap_map, Function.comp_def]

/-- The verifier's chronological log of permutation inputs is precisely the execution of the
salt and path operations. The statement-hash query is ignored by this projection. -/
theorem Codec.completeFromStart_loggedInputs {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (table : SpongeTable StmtIn U)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    {view : TranscriptAt plainRoles protocol path} {final : CanonicalDuplexSponge U}
    {log : (duplexSpongeForwardOracle StmtIn U).QueryLog}
    (h : simulateQ (spongeTableImpl table)
      (completeFromStart protocol codec stmt salt path).withQueryLog =
        some ((view, final), log)) :
    ∃ capacity, table.hashLookup stmt = some capacity ∧
      runSpongeOps table.partialPermutation (startSponge capacity)
          (salt.toList.map .write ++ codec.pathOps path) =
        some ((log.filterMap fun entry => entry.1.elim (fun _ => none) some).reverse, final) := by
  let observe := Sum.elim (fun _ : StmtIn => none) (some : CanonicalSpongeState U → _)
  have hrun : runInputs observe (spongeTableImpl table)
      (completeFromStart protocol codec stmt salt path) =
      some ((log.filterMap fun entry => observe entry.1).reverse, view, final) := by
    simp [runInputs, h]
  have hs : runInputs observe (spongeTableImpl table)
      (liftM (DuplexSponge.start (C := CanonicalSpongeState U) stmt)) =
        (table.hashLookup stmt).map (fun capacity => ([], startSponge capacity)) := by
    change runInputs observe (spongeTableImpl table)
      (query (spec := duplexSpongeForwardOracle StmtIn U) (.inl stmt) >>= fun capacity =>
        pure (startSponge capacity)) = _
    rw [runInputs_bind, runInputs_query, show spongeTableImpl table (.inl stmt) =
      table.hashLookup stmt from rfl]
    cases table.hashLookup stmt <;> rfl
  unfold completeFromStart at hrun
  rw [runInputs_bind, hs] at hrun
  cases hcap : table.hashLookup stmt with
  | none => simp [hcap] at hrun
  | some capacity =>
    simp only [hcap, Option.map_some, Option.bind_some, runInputs_bind, List.append_nil] at hrun
    rw [← liftComp_eq_liftM, runInputs_liftPermutation, runInputs_absorb] at hrun
    refine ⟨capacity, rfl, ?_⟩
    rw [runSpongeOps_append]
    cases hsalt : runSpongeOps table.partialPermutation (startSponge capacity)
      (salt.toList.map .write) with
    | none => simp [hsalt] at hrun
    | some saltRun =>
      simp only [hsalt, Option.bind_some] at hrun ⊢
      rw [← liftComp_eq_liftM, runInputs_liftPermutation] at hrun
      rw [← runInputs_completeSponge] at *
      cases hpath : runInputs some table.partialPermutation
        (completeSponge protocol codec path saltRun.2) with
      | none => simp [hpath] at hrun
      | some pathRun =>
        simp only [hpath, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun ⊢
        exact ⟨hrun.1, congrArg Prod.snd hrun.2⟩

/-- In the logged forward-oracle verifier, BackTrack emits exactly the path's word keys in
chronological order. The collision-free sampled table is the verifier's final replay table. -/
theorem Codec.completeFromStart_firstSqueezeWordKeys {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    (hpos : ∀ node, 0 < codec.challengeSize node)
    {occurrences table : SpongeTable StmtIn U} (hrecord : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path protocol) {view : TranscriptAt plainRoles protocol path}
    {final : CanonicalDuplexSponge U} {log : (duplexSpongeForwardOracle StmtIn U).QueryLog}
    (h : simulateQ (spongeTableImpl table)
      (completeFromStart protocol codec stmt salt path).withQueryLog =
        some ((view, final), log)) :
    log.filterMap (fun entry => entry.1.elim (fun _ => none)
      (Codec.firstSqueezeWordKey codec occurrences)) =
      (pathNodes protocol path).map (fun node => (stmt, salt, node)) := by
  obtain ⟨capacity, hcap, hrun⟩ := completeFromStart_loggedInputs codec table stmt salt path h
  have hkeys := firstSqueezeWordKeys_eq_pathNodes codec haligned hpos hrecord hcf
    stmt salt path capacity hcap hrun
  rw [List.reverse_reverse, List.filterMap_filterMap] at hkeys
  refine (List.filterMap_congr fun entry _ => ?_).trans hkeys
  rcases entry with ⟨q | q, answer⟩ <;> rfl

end PermutationInputs

/-! ## Verifier log readout -/

/-- The transcript's verifier-message entries have the same ordered nodes as its path. -/
theorem challengeEntries_keys :
    ∀ (protocol : ProtocolSpec) (tr : Transcript protocol),
      tr.challengeEntries.map Sigma.fst = pathNodes protocol tr.path
  | .pure _, _ => rfl
  | .liftBind (.message X) rest, ⟨move, subtree⟩ => by
      let msg : X := move
      let tr : Transcript (rest msg) := subtree
      let child : ChallengeNode plainRoles (rest msg) →
          ChallengeNode plainRoles (.liftBind (.message X) rest) :=
        ChallengeNode.child (roles := plainRoles) (next := rest) msg
      change (tr.challengeEntries.map (fun entry =>
          (⟨child entry.1, entry.2⟩ : Sigma (challengeSpec plainRoles
            (.liftBind (.message X) rest))))).map Sigma.fst =
          (pathNodes (rest msg) tr.path).map child
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map child) (challengeEntries_keys (rest msg) tr)
  | .liftBind (.challenge C) rest, ⟨value, subtree⟩ => by
      let answer : C := value
      let tr : Transcript (rest ()) := subtree
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let child : ChallengeNode plainRoles (rest ()) →
          ChallengeNode plainRoles (.liftBind (.challenge C) rest) :=
        ChallengeNode.child (roles := plainRoles) (next := rest) ()
      change ((⟨root, answer⟩ : Sigma (challengeSpec plainRoles
          (.liftBind (.challenge C) rest))) :: tr.challengeEntries.map (fun entry =>
          (⟨child entry.1, entry.2⟩ : Sigma (challengeSpec plainRoles
            (.liftBind (.challenge C) rest))))).map Sigma.fst =
          root :: (pathNodes (rest ()) tr.path).map child
      simpa only [List.map_cons, List.map_map, Function.comp_def] using
        congrArg (fun ns => root :: ns.map child) (challengeEntries_keys (rest ()) tr)

namespace TraceTransform

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}

/-- Tag the verifier's sponge completion log and its following ambient decision log. -/
def taggedVerifierLog (tag : Tag) (spongeLog : (duplexSpongeForwardOracle StmtIn U).QueryLog)
    (decisionLog : ambient.QueryLog) : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U) :=
  (spongeLog.map fun
    | ⟨.inl stmt, capacity⟩ => (tag, ⟨.inr (.inl stmt), capacity⟩)
    | ⟨.inr input, output⟩ => (tag, ⟨.inr (.inr (.inl input)), output⟩)) ++
      decisionLog.map (fun entry => (tag, ⟨.inl entry.1, entry.2⟩))

private theorem traceFromCache_taggedVerifierLog
    (codec : Codec protocol U)
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tag : Tag) (spongeLog : (duplexSpongeForwardOracle StmtIn U).QueryLog)
    (decisionLog : ambient.QueryLog) :
    traceFromCache codec occurrences cache (taggedVerifierLog tag spongeLog decisionLog) =
      Option.map (· ++ decisionLog.map (fun entry => (tag, ⟨.inl entry.1, entry.2⟩)))
        ((spongeLog.filterMap fun entry => entry.1.elim (fun _ => none)
            (Codec.firstSqueezeWordKey (δ := δ) codec occurrences)).mapM fun key =>
          ((cache key).map Prod.fst).map fun answer =>
            ((tag, ⟨.inr key, answer⟩) :
              Tag × Sigma (ambient + targetSpec StmtIn U δ protocol))) := by
  induction spongeLog with
  | nil =>
    induction decisionLog with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨q, answer⟩
      simpa [taggedVerifierLog, traceFromCache] using
        congrArg (Option.map ((tag, ⟨.inl q, answer⟩) :: ·)) ih
  | cons entry rest ih =>
    rcases entry with ⟨stmt | input, answer⟩
    · exact ih
    · cases hk : backtrackSqueezeKey (δ := δ) codec occurrences input with
      | err => exact False.elim (hr.backtrackSqueezeKey_ne_err codec hcf input hk)
      | noResult => simpa [taggedVerifierLog, traceFromCache, Codec.firstSqueezeWordKey, hk]
          using ih
      | some key =>
        by_cases hb : key.block = 0
        · simp only [taggedVerifierLog, List.map_cons, List.cons_append, traceFromCache,
            hk, hb, ne_eq, not_true_eq_false, ↓reduceIte, List.filterMap_cons,
            Codec.firstSqueezeWordKey, Sum.elim_inr, List.mapM_cons]
          unfold taggedVerifierLog at ih
          rw [ih]
          cases cache (key.stmt, key.salt, key.node) with
          | none => rfl
          | some value =>
            let readRest : Option (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol)) :=
              (rest.filterMap fun entry => entry.1.elim (fun _ => none)
                (Codec.firstSqueezeWordKey (δ := δ) codec occurrences)).mapM fun key =>
                ((cache key).map Prod.fst).map fun answer => (tag, ⟨.inr key, answer⟩)
            let ambientEntries : TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol) :=
              decisionLog.map fun entry => (tag, ⟨.inl entry.1, entry.2⟩)
            let head : Tag × Sigma (ambient + targetSpec StmtIn U δ protocol) :=
              (tag, ⟨.inr (key.stmt, key.salt, key.node), value.1⟩)
            change (do
              let tail ← readRest.map (· ++ ambientEntries)
              pure (head :: tail)) = (do
                let tail ← readRest
                pure (head :: tail)).map (· ++ ambientEntries)
            cases readRest <;> rfl
        · simpa [taggedVerifierLog, traceFromCache, Codec.firstSqueezeWordKey, hk, hb]
            using ih

/-- Read the verifier trace from the final word cache. If the cache agrees with the verifier
view, the result lists the view's verifier messages in order, then its original ambient log. -/
theorem traceFromCache_verifierLog
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    (hpos : ∀ node, 0 < codec.challengeSize node)
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path protocol) {view : TranscriptAt plainRoles protocol path}
    {final : CanonicalDuplexSponge U} {spongeLog : (duplexSpongeForwardOracle StmtIn U).QueryLog}
    (h : simulateQ (spongeTableImpl table)
      (completeFromStart protocol codec stmt salt path).withQueryLog =
        some ((view, final), spongeLog))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hcache : ∀ entry ∈ view.1.challengeEntries,
      (cache (stmt, salt, entry.1)).map Prod.fst = some entry.2)
    (tag : Tag) (decisionLog : ambient.QueryLog) :
    traceFromCache codec occurrences cache (taggedVerifierLog tag spongeLog decisionLog) =
      some ((view.1.challengeEntries.map fun entry =>
        (tag, ⟨.inr (stmt, salt, entry.1), entry.2⟩)) ++
        decisionLog.map (fun entry => (tag, ⟨.inl entry.1, entry.2⟩))) := by
  rw [traceFromCache_taggedVerifierLog _ hr hcf,
    Codec.completeFromStart_firstSqueezeWordKeys codec haligned hpos hr hcf stmt salt path h]
  have hnodes := challengeEntries_keys protocol view.1
  rw [view.2] at hnodes
  rw [← hnodes]
  simp only [List.mapM_map, Function.comp_def]
  generalize view.1.challengeEntries = entries at hcache ⊢
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    have hh : ((cache (stmt, salt, entry.1)).map Prod.fst).map (fun answer =>
        ((tag, ⟨.inr (stmt, salt, entry.1), answer⟩) :
          Tag × Sigma (ambient + targetSpec StmtIn U δ protocol))) =
      some (tag, ⟨.inr (stmt, salt, entry.1), entry.2⟩) := by
      rw [hcache entry List.mem_cons_self]
      rfl
    have hrest := ih fun e he => hcache e (List.mem_cons_of_mem entry he)
    simp only [List.mapM_cons, hh, List.map_cons, List.cons_append, Option.bind_eq_bind,
      Option.bind_some]
    simpa [Option.map_eq_bind, Option.bind_assoc] using
      congrArg (Option.map ((tag, ⟨.inr (stmt, salt, entry.1), entry.2⟩) :: ·)) hrest

/-- The verifier slice of the translated trace is the salted Fiat–Shamir verifier log.
The completed word cache supplies exactly the verifier-message answers of the sponge view. -/
theorem saltedLog_traceFromCache_verifierLog
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    (hpos : ∀ node, 0 < codec.challengeSize node)
    {occurrences table : SpongeTable StmtIn U} (hr : SpongeTable.Records occurrences table)
    (hcf : table.CollisionFree) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path protocol) {view : TranscriptAt plainRoles protocol path}
    {final : CanonicalDuplexSponge U} {spongeLog : (duplexSpongeForwardOracle StmtIn U).QueryLog}
    (h : simulateQ (spongeTableImpl table)
      (completeFromStart protocol codec stmt salt path).withQueryLog =
        some ((view, final), spongeLog))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrates : CacheRatesAgree codec table cache)
    (hdecode : CacheDecodes codec cache)
    (tag : Tag) (decisionLog : ambient.QueryLog) :
    (traceFromCache codec occurrences cache
      (taggedVerifierLog tag spongeLog decisionLog)).map (saltedLog ∘ List.map Prod.snd) =
        some (FiatShamir.verifierLog stmt
          (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol) salt view)
          decisionLog) := by
  have hreplay := congrArg (Option.map Prod.fst) h
  change Prod.fst <$> (simulateQ (spongeTableImpl table) _ : Option _) = _ at hreplay
  have herase : Prod.fst <$> (completeFromStart protocol codec stmt salt path).withQueryLog = _ :=
    loggingOracle.fst_map_run_simulateQ _
  rw [← simulateQ_map, herase] at hreplay
  have hview := Codec.completeWith_of_cacheRatesAgree codec haligned hpos table cache hrates
    hdecode stmt salt path hreplay
  have hcache := (completeWith_eq_some_iff _ _ _ view).mp hview
  rw [traceFromCache_verifierLog codec haligned hpos hr hcf stmt salt path h
    cache hcache tag decisionLog]
  have hentries : (TranscriptAt.prepend (a := .message (Vector U δ))
      (rest := fun _ => protocol) salt view).1.challengeEntries =
    view.1.challengeEntries.map (ChallengeNode.liftEntry salt) := rfl
  simp only [Option.map_some, Function.comp_def, saltedLog, FiatShamir.verifierLog,
    hentries, QueryLog.inl, QueryLog.inr, List.map_append, List.map_map]
  rfl

end TraceTransform

/-! ## Replaying a tracked native run -/

namespace D2SQuery

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)
  (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
    (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))

private theorem trackedTotal_step_extends
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (start : TrackedWordState StmtIn U δ codec)
    {z : (duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support (((trackedTotalImpl codec source) q).run start)) :
    ∃ entries, z.2.table = entries ++ start.table := by
  simp only [trackedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, _root_.support_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  have he : ∀ entry : SpongeTableEntry StmtIn U,
      ∃ entries, recordSample start.table entry = entries ++ start.table := by
    intro entry
    cases entry <;> simp only [recordSample] <;> split
    all_goals first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩
  exact he _

private theorem trackedTotal_step_abort
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (start : TrackedWordState StmtIn U δ codec)
    {z : (duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support (((trackedTotalImpl codec source) q).run start))
    (habort : start.aborted = true) : z.2.aborted = true := by
  simp only [trackedTotalImpl, cachedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, totalImpl,
    habort, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    _root_.map_bind, mem_support_bind_iff, LawfulApplicative.map_pure,
    mem_support_pure_iff, Functor.map_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

private theorem trackedTotal_step_recorded
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (start : TrackedWordState StmtIn U δ codec)
    {z : (duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support (((trackedTotalImpl codec source) q).run start))
    (ha : z.2.aborted = false) (hcf : start.table.CollisionFree)
    (hr : SpongeTable.Records start.wrapper.table start.table)
    (hp : PendingFresh start.wrapper.pending start.table) :
    start.table.Recorded (SpongeTableEntry.ofQuery q z.1) z.2.table ∧
      SpongeTable.Records z.2.wrapper.table z.2.table ∧
      (z.2.table.CollisionFree → PendingFresh z.2.wrapper.pending z.2.table) := by
  have hactive : ¬start.aborted = true := fun habort => by
    rw [trackedTotal_step_abort codec source q start hz habort] at ha
    contradiction
  rw [trackedTotalImpl_run_active codec source q start hactive] at hz
  obtain ⟨⟨result, cache⟩, hs, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  cases result with
  | none =>
    simp only [_root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    cases ha
  | some pair =>
    rcases pair with ⟨answer, next⟩
    replace hz := (mem_support_pure_iff _ _).mp hz
    subst z
    obtain ⟨_, sampled, hrecord, hrecords, hpend⟩ := impl_records codec q start.wrapper
      start.table hr hcf hp (mem_support_of_mem_support_simulateQ_run _ _ _ hs)
    rw [recordSample_eq_of_recorded hrecord]
    exact ⟨hrecord, hrecords, hpend⟩

private def forwardOccurrence :
    (q : (duplexSpongeForwardOracle StmtIn U).Domain) →
      (duplexSpongeForwardOracle StmtIn U).Range q → SpongeTableEntry StmtIn U
  | .inl stmt, answer => .hash stmt answer
  | .inr input, answer => .forward input answer

private def trackedForwardImpl : QueryImpl (duplexSpongeForwardOracle StmtIn U)
    (StateT (TrackedWordState StmtIn U δ codec) ProbComp) where
  toFun
  | .inl stmt => trackedTotalImpl codec source (.inl stmt)
  | .inr input => trackedTotalImpl codec source (.inr (.inl input))

private theorem trackedForward_step_extends
    (q : (duplexSpongeForwardOracle StmtIn U).Domain)
    (start : TrackedWordState StmtIn U δ codec)
    {z : (duplexSpongeForwardOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support (((trackedForwardImpl codec source) q).run start)) :
    ∃ entries, z.2.table = entries ++ start.table := by
  rcases q with stmt | input
  · exact trackedTotal_step_extends codec source (.inl stmt) start hz
  · exact trackedTotal_step_extends codec source (.inr (.inl input)) start hz

private theorem trackedForward_step_abort
    (q : (duplexSpongeForwardOracle StmtIn U).Domain)
    (start : TrackedWordState StmtIn U δ codec)
    {z : (duplexSpongeForwardOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support (((trackedForwardImpl codec source) q).run start))
    (habort : start.aborted = true) : z.2.aborted = true := by
  rcases q with stmt | input
  · exact trackedTotal_step_abort codec source (.inl stmt) start hz habort
  · exact trackedTotal_step_abort codec source (.inr (.inl input)) start hz habort

private theorem trackedForward_step_recorded
    (q : (duplexSpongeForwardOracle StmtIn U).Domain)
    (start : TrackedWordState StmtIn U δ codec)
    {z : (duplexSpongeForwardOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support (((trackedForwardImpl codec source) q).run start))
    (ha : z.2.aborted = false) (hcf : start.table.CollisionFree)
    (hr : SpongeTable.Records start.wrapper.table start.table)
    (hp : PendingFresh start.wrapper.pending start.table) :
    start.table.Recorded (forwardOccurrence q z.1) z.2.table ∧
      SpongeTable.Records z.2.wrapper.table z.2.table ∧
      (z.2.table.CollisionFree → PendingFresh z.2.wrapper.pending z.2.table) := by
  rcases q with stmt | input
  · exact trackedTotal_step_recorded codec source (.inl stmt) start hz ha hcf hr hp
  · exact trackedTotal_step_recorded codec source (.inr (.inl input)) start hz ha hcf hr hp

private theorem simulateQ_trackedForwardImpl {α : Type}
    (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α) :
    simulateQ (trackedTotalImpl codec source) (simulateQ forwardSpongeToFull program) =
      simulateQ (trackedForwardImpl codec source) program := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  rintro (stmt | input) <;>
    simp only [QueryImpl.apply_compose, forwardSpongeToFull, QueryImpl.mk_apply,
      simulateQ_HasQuery_query, trackedForwardImpl]

private theorem trackedForward_extends_abort {α : Type}
    (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α)
    (start : TrackedWordState StmtIn U δ codec)
    {z : α × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support ((simulateQ (trackedForwardImpl codec source) program).run start)) :
    (∃ entries, z.2.table = entries ++ start.table) ∧
      (start.aborted = true → z.2.aborted = true) := by
  refine simulateQ_run_preservesInv (trackedForwardImpl codec source)
    (fun current => (∃ entries, current.table = entries ++ start.table) ∧
      (start.aborted = true → current.aborted = true)) ?_ program start ⟨⟨[], rfl⟩, id⟩ z hz
  intro q state hstate next hnext
  obtain ⟨entries, he⟩ := trackedForward_step_extends codec source q state hnext
  obtain ⟨older, ho⟩ := hstate.1
  exact ⟨⟨entries ++ older, by rw [he, ho, List.append_assoc]⟩, fun h =>
    trackedForward_step_abort codec source q state hnext (hstate.2 h)⟩

private theorem trackedTotal_step_cacheGrows
    (hsource : ∀ q, CacheGrows id (source q).run)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    CacheGrows TrackedWordState.cache ((trackedTotalImpl codec source) q).run := by
  intro start z hz
  simp only [trackedTotalImpl, cachedTotalImpl, QueryImpl.mk_apply, StateT.run_mk,
    Functor.map_map, _root_.support_map] at hz
  obtain ⟨result, hresult, rfl⟩ := hz
  exact cacheGrows_simulateQ (get := id) source hsource _ start.cache result hresult

/-- A forward verifier run extends the sampled table and word cache and preserves an abort. -/
theorem trackedTotal_forward_run_mono {α : Type}
    (hsource : ∀ q, CacheGrows id (source q).run)
    (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α)
    (start : TrackedWordState StmtIn U δ codec)
    {z : α × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support ((simulateQ (trackedTotalImpl codec source)
      (simulateQ forwardSpongeToFull program)).run start)) :
    (∃ entries, z.2.table = entries ++ start.table) ∧ start.cache ≤ z.2.cache ∧
      (start.aborted = true → z.2.aborted = true) := by
  rw [simulateQ_trackedForwardImpl] at hz
  obtain ⟨htable, habort⟩ := trackedForward_extends_abort codec source program start hz
  have hstep (q : (duplexSpongeForwardOracle StmtIn U).Domain) :
      CacheGrows TrackedWordState.cache ((trackedForwardImpl codec source) q).run := by
    rcases q with stmt | input
    · exact trackedTotal_step_cacheGrows codec source hsource (.inl stmt)
    · exact trackedTotal_step_cacheGrows codec source hsource (.inr (.inl input))
  exact ⟨htable, cacheGrows_simulateQ _ hstep program start z hz, habort⟩

omit [SpongeSize U] [SpongeUnit U] in
/-- Uniform word sampling preserves entries already in the cache. -/
private theorem uniformWordSource_cacheGrows
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (q : (challengeWordSpec StmtIn U δ codec + unifSpec).Domain) :
    CacheGrows id ((uniformWordSource codec) q).run := by
  rcases q with key | coin
  · exact cacheGrows_withCaching key
  · intro cache z hz
    simp only [uniformWordSource, QueryImpl.mk_apply, StateT.run_lift, mem_support_bind_iff,
      mem_support_pure_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact le_rfl

/-- The forward verifier also preserves the table, cache and abort with lazy uniform words. -/
theorem trackedTotal_uniform_forward_run_mono [DecidableEq (ChallengeNode plainRoles protocol)]
    {α : Type} (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α)
    (start : TrackedWordState StmtIn U δ codec)
    {z : α × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support ((simulateQ (trackedTotalImpl codec (uniformWordSource codec))
      (simulateQ forwardSpongeToFull program)).run start)) :
    (∃ entries, z.2.table = entries ++ start.table) ∧ start.cache ≤ z.2.cache ∧
      (start.aborted = true → z.2.aborted = true) :=
  trackedTotal_forward_run_mono codec (uniformWordSource codec)
    (uniformWordSource_cacheGrows codec) program start hz

omit [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem recorded_forward_reply
    {table next final : SpongeTable StmtIn U} {q : (duplexSpongeForwardOracle StmtIn U).Domain}
    {answer : (duplexSpongeForwardOracle StmtIn U).Range q}
    (hrecord : table.Recorded (forwardOccurrence q answer) next)
    (hfresh : final.QueriesFresh) (hcf : final.CollisionFree)
    {entries : SpongeTable StmtIn U} (he : final = entries ++ next) :
    spongeTableImpl final q = some answer := by
  rw [he] at hfresh hcf ⊢
  rcases q with stmt | input
  · change (entries ++ next).hashLookup stmt = some answer
    change table.Recorded (.hash stmt answer) next at hrecord
    apply SpongeTable.hashLookup_append hfresh
    cases hrecord with
    | hash_cached h => exact h
    | hash_fresh _ => simp [SpongeTable.hashLookup]
  · change (entries ++ next).forwardLookup input = some answer
    change table.Recorded (.forward input answer) next at hrecord
    apply SpongeTable.forwardLookup_append hfresh hcf
    cases hrecord with
    | forward_cached h => exact h
    | forward_fresh _ => simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?]

private theorem trackedForward_replay {α : Type}
    (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α)
    (start : TrackedWordState StmtIn U δ codec)
    (hr : SpongeTable.Records start.wrapper.table start.table)
    (hp : PendingFresh start.wrapper.pending start.table)
    {z : α × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support ((simulateQ (trackedForwardImpl codec source) program).run start))
    (ha : z.2.aborted = false) (hcf : z.2.table.CollisionFree) :
    SpongeTable.Records z.2.wrapper.table z.2.table ∧
      PendingFresh z.2.wrapper.pending z.2.table ∧
      simulateQ (spongeTableImpl z.2.table) program = some z.1 := by
  induction program using OracleComp.inductionOn generalizing start z with
  | pure answer =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact ⟨hr, hp, rfl⟩
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨mid, hm, hz⟩ := hz
    obtain ⟨⟨later, hlater⟩, habort⟩ := trackedForward_extends_abort codec source
      (next mid.1) mid.2 hz
    have hmidActive : mid.2.aborted = false := by
      cases he : mid.2.aborted with
      | false => rfl
      | true => exact False.elim (Bool.noConfusion ((habort he).symm.trans ha))
    have hmidCF : mid.2.table.CollisionFree := by
      rw [hlater] at hcf
      exact hcf.of_append
    obtain ⟨earlier, hearlier⟩ := trackedForward_step_extends codec source q
      start hm
    have hstartCF : start.table.CollisionFree := by
      rw [hearlier] at hmidCF
      exact hmidCF.of_append
    obtain ⟨hrecord, hrecords, hpend⟩ := trackedForward_step_recorded codec source q
      start hm hmidActive hstartCF hr hp
    obtain ⟨hfinal, hfinalPending, replay⟩ := ih mid.1 mid.2 hrecords (hpend hmidCF) hz ha hcf
    have hlookup := recorded_forward_reply (q := q) hrecord hfinal.queriesFresh hcf hlater
    refine ⟨hfinal, hfinalPending, ?_⟩
    rw [simulateQ_bind, simulateQ_spec_query, hlookup]
    exact replay

/-- On a successful collision-free tracked execution, the final table replays all forward
oracle answers. This applies to logged computations, so it preserves the actual log. -/
theorem trackedTotal_forward_replay {α : Type}
    (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α)
    (start : TrackedWordState StmtIn U δ codec)
    (hr : SpongeTable.Records start.wrapper.table start.table)
    (hp : PendingFresh start.wrapper.pending start.table)
    {z : α × TrackedWordState StmtIn U δ codec}
    (hz : z ∈ support ((simulateQ (trackedTotalImpl codec source)
      (simulateQ forwardSpongeToFull program)).run start))
    (ha : z.2.aborted = false) (hcf : z.2.table.CollisionFree) :
    SpongeTable.Records z.2.wrapper.table z.2.table ∧
      PendingFresh z.2.wrapper.pending z.2.table ∧
      simulateQ (spongeTableImpl z.2.table) program = some z.1 := by
  rw [simulateQ_trackedForwardImpl] at hz
  exact trackedForward_replay codec source program start hr hp hz ha hcf

end D2SQuery

end Interactive.DuplexSponge
