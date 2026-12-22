/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.RunSpec
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionDirectCache
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TraceTransform
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierQueryBound

/-!
# Path, transcript, and sponge equivalence for run-packed protocols

Connects an arbitrary `ProtocolSpec` tree and `Codec` to its internal run-packed view
`packData protocol codec` via a single structural bridge (`PackBridge` / `RunBridge`):

* `packPathEquiv`: `Path protocol ≃ Path (packSpec protocol codec)`.
* `unpackView`: deterministic decoder recovering an original `TranscriptAt` from a packed one.
* `completeSponge_eq_pack` / `completeFromStart_eq_pack`: the original sponge completion equals
  the packed sponge completion mapped through `unpackView`.
* `packCodec_pathOps`: identical unit-level sponge operation lists.
* `packPath_posChallengeNodes`: the positive-length challenge nodes on `path`, in chronological
  order, are the concatenation of `packNodeEntries` along `pathNodes` of `packPathEquiv path`.
* `restoreZeroVerifierLog`: inserts deterministic `V(0)` decodings (`codec.decode node #v[]`)
  into a translated verifier log in exact path order, requiring no `hpos` assumption.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {U : Type}

/-! ## Deterministic `V(0)` restoration for verifier logs -/

section RestoreZero

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat}

/-- Walk `protocol` along `path`, matching each positive-length challenge node with the next
keyed entry in `log` and inserting the unique zero-length decoding `codec.decode node #v[]` at
every zero-length challenge node. Trailing ambient entries are preserved intact. -/
def restoreZeroLogAux {top : ProtocolSpec} (topCodec : Codec top U)
    [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles top)]
    (stmt : StmtIn) (salt : Vector U δ) :
    (protocol : ProtocolSpec) → (path : Path protocol) →
      (lift : ChallengeNode plainRoles protocol → ChallengeNode plainRoles top) →
      List (Sigma (ambient + TraceTransform.targetSpec StmtIn U δ top)) →
      Option (List (Sigma (ambient + TraceTransform.targetSpec StmtIn U δ top)))
  | .pure _, ⟨⟩, _, log => some log
  | .liftBind (.message _) rest, ⟨m, path⟩, lift, log =>
      restoreZeroLogAux topCodec stmt salt (rest m) path
        (fun n => lift (ChallengeNode.child (roles := plainRoles) (next := rest) m n)) log
  | .liftBind (.challenge _) rest, ⟨⟨⟩, path⟩, lift, log =>
      let root : ChallengeNode plainRoles top := lift ⟨.inl (), rfl⟩
      let nextLift := fun n =>
        lift (ChallengeNode.child (roles := plainRoles) (next := rest) () n)
      if hsz : topCodec.challengeSize root = 0 then
        let c₀ := topCodec.decode root (#v[].cast hsz.symm)
        (restoreZeroLogAux topCodec stmt salt (rest ()) path nextLift log).map
          (⟨.inr (stmt, salt, root), c₀⟩ :: ·)
      else
        match log with
        | [] => none
        | ⟨.inl _, _⟩ :: _ => none
        | ⟨.inr key, val⟩ :: tail =>
            if _hk : key = (stmt, salt, root) then
              (restoreZeroLogAux topCodec stmt salt (rest ()) path nextLift tail).map
                (⟨.inr key, val⟩ :: ·)
            else none

/-- Restore zero-length challenge entries into a verifier log containing positive-length challenge
entries in path order followed by ambient decision entries. -/
def restoreZeroVerifierLog {protocol : ProtocolSpec} (codec : Codec protocol U)
    [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    (log : List (Sigma (ambient + TraceTransform.targetSpec StmtIn U δ protocol))) :
    Option (List (Sigma (ambient + TraceTransform.targetSpec StmtIn U δ protocol))) :=
  restoreZeroLogAux codec stmt salt protocol path id log

private theorem challengeEntries_msg_eq {X : Type} {rest : X → ProtocolSpec}
    (m : X) (tr : Generic.Transcript plainRoles (rest m)) :
    Generic.Transcript.challengeEntries
      (roles := plainRoles) (protocol := .liftBind (.message X) rest) ⟨m, tr⟩ =
      (Generic.Transcript.challengeEntries tr).map
        (ChallengeNode.liftEntry (a := .message X) (roles := plainRoles) (next := rest) m) := by
  dsimp only [Generic.Transcript.challengeEntries]
  split
  · rename_i hown; exact absurd hown (by simp)
  · rfl

private theorem challengeEntries_chal_eq {Ch : Type} {rest : PUnit → ProtocolSpec}
    (c : Ch) (tr : Generic.Transcript plainRoles (rest ())) :
    Generic.Transcript.challengeEntries
      (roles := plainRoles) (protocol := .liftBind (.challenge Ch) rest) ⟨c, tr⟩ =
      (⟨(⟨.inl (), rfl⟩ : ChallengeNode plainRoles (.liftBind (.challenge Ch) rest)), c⟩ :
        Sigma (challengeSpec plainRoles (.liftBind (.challenge Ch) rest))) ::
        (Generic.Transcript.challengeEntries tr).map
          (ChallengeNode.liftEntry (a := .challenge Ch) (roles := plainRoles)
            (next := rest) ()) := by
    dsimp only [Generic.Transcript.challengeEntries]
    split
    · rfl
    · rename_i hown; exact absurd hown (by simp)

/-- When `entries` are the challenge entries of `view`, restoring zero-length entries from the
positive-length subset followed by `tail` reproduces `entries` (mapped to `targetSpec`) followed
by `tail`. -/
theorem restoreZeroLogAux_challengeEntries {top : ProtocolSpec} (topCodec : Codec top U)
    [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles top)]
    (stmt : StmtIn) (salt : Vector U δ) :
    ∀ (protocol : ProtocolSpec) (codec : Codec protocol U)
      (lift : ChallengeNode plainRoles protocol → ChallengeNode plainRoles top)
      (_ : ∀ q, topCodec.challengeSize (lift q) = codec.challengeSize q)
      (_ : ∀ q (h : topCodec.challengeSize (lift q) = 0)
        (h' : codec.challengeSize q = 0),
        HEq (topCodec.decode (lift q) (#v[].cast h.symm))
          (codec.decode q (#v[].cast h'.symm)))
      (hspecEq : ∀ q,
        Move plainRoles (Node.position top (lift q).val) =
          Move plainRoles (Node.position protocol q.val))
      (path : Path protocol) (view : TranscriptAt plainRoles protocol path)
      (_ : ∀ (q : ChallengeNode plainRoles protocol) (c : challengeSpec plainRoles protocol q),
        ⟨q, c⟩ ∈ view.1.challengeEntries →
        ∀ hsz : codec.challengeSize q = 0,
          c = codec.decode q (#v[].cast hsz.symm))
      (tail : List (Sigma (ambient + TraceTransform.targetSpec StmtIn U δ top))),
      let toEntry : Sigma (challengeSpec plainRoles protocol) →
          Sigma (ambient + TraceTransform.targetSpec StmtIn U δ top) :=
        fun e => ⟨.inr (stmt, salt, lift e.1), cast (hspecEq e.1).symm e.2⟩
      let posEntries := (view.1.challengeEntries.filter fun e =>
        decide (0 < codec.challengeSize e.1)).map toEntry
      restoreZeroLogAux topCodec stmt salt protocol path lift (posEntries ++ tail) =
        some (view.1.challengeEntries.map toEntry ++ tail)
  | .pure _, _, _, _, _, _, ⟨⟩, ⟨⟨⟩, _⟩, _, _ => rfl
  | .liftBind (.message X) rest, codec, lift, hszEq, hdecEq, hspecEq,
      ⟨m, path⟩, ⟨⟨m', tr⟩, hp⟩, hzero, tail => by
      have hm : m' = m := (Sigma.mk.inj_iff.mp hp).1
      cases hm
      have hent := challengeEntries_msg_eq (X := X) (rest := rest) m tr
      have ih := restoreZeroLogAux_challengeEntries topCodec stmt salt (rest m) (codec.child m)
        (fun n => lift (ChallengeNode.child (a := .message X) (roles := plainRoles)
          (next := rest) m n))
        (fun n => hszEq _) (fun n h h' => hdecEq _ h h') (fun n => hspecEq _)
        path ⟨tr, eq_of_heq (Sigma.mk.inj_iff.mp hp).2⟩
        (fun q c hmem hsz =>
          hzero (ChallengeNode.child (a := .message X) (roles := plainRoles) (next := rest) m q) c
            (by rw [hent]; exact List.mem_map_of_mem hmem) hsz) tail
      dsimp only [restoreZeroLogAux]
      rw [hent, List.filter_map, List.map_map, List.map_map]
      exact ih
  | .liftBind (.challenge Ch) rest, codec, lift, hszEq, hdecEq, hspecEq,
      ⟨⟨⟩, path⟩, ⟨⟨c, tr⟩, hp⟩, hzero, tail => by
      let rootP : ChallengeNode plainRoles (.liftBind (.challenge Ch) rest) := ⟨.inl (), rfl⟩
      let rootT : ChallengeNode plainRoles top := lift rootP
      let nextLift := fun n =>
        lift (ChallengeNode.child (a := .challenge Ch) (roles := plainRoles) (next := rest) () n)
      have hent := challengeEntries_chal_eq (Ch := Ch) (rest := rest) c tr
      have ih := restoreZeroLogAux_challengeEntries topCodec stmt salt (rest ()) (codec.child ())
        nextLift (fun n => hszEq _) (fun n h h' => hdecEq _ h h') (fun n => hspecEq _)
        path ⟨tr, eq_of_heq (Sigma.mk.inj_iff.mp hp).2⟩
        (fun q v hmem hsz =>
          hzero (ChallengeNode.child (a := .challenge Ch) (roles := plainRoles) (next := rest) () q)
            v (by rw [hent]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)) hsz)
        tail
      dsimp only at ih
      dsimp only [restoreZeroLogAux]
      rw [hent]
      have hih_eq :
          restoreZeroLogAux topCodec stmt salt (rest ()) path nextLift
            (((Generic.Transcript.challengeEntries tr).map
              (ChallengeNode.liftEntry (a := .challenge Ch) (roles := plainRoles) (next := rest) ())
              |>.filter fun e => decide (0 < codec.challengeSize e.1)).map
                (fun e => ⟨.inr (stmt, salt, lift e.1), cast (hspecEq e.1).symm e.2⟩) ++ tail) =
          some (((Generic.Transcript.challengeEntries tr).map
              (ChallengeNode.liftEntry (a := .challenge Ch) (roles := plainRoles) (next := rest) ())
              |>.map fun e => ⟨.inr (stmt, salt, lift e.1),
                cast (hspecEq e.1).symm e.2⟩) ++ tail) := by
          rw [List.filter_map, List.map_map, List.map_map]
          exact ih
      by_cases hsz : topCodec.challengeSize rootT = 0
      · have hszP : codec.challengeSize rootP = 0 := (hszEq rootP).symm.trans hsz
        have hc : c = codec.decode rootP (#v[].cast hszP.symm) :=
          hzero rootP c (by rw [hent]; exact List.mem_cons_self) hszP
        have hcast : topCodec.decode rootT (#v[].cast hsz.symm) =
            cast (hspecEq rootP).symm c := by
          rw [hc]
          exact eq_of_heq ((hdecEq rootP hsz hszP).trans (cast_heq _ _).symm)
        have hfilt : ¬ 0 < codec.challengeSize rootP := by omega
        rw [dite_eq_left hsz, List.filter_cons, decide_eq_false hfilt]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.cons_append]
        rw [hih_eq, Option.map_some]
        congr 2
        exact Sigma.ext rfl (heq_of_eq hcast)
      · have hposP : 0 < codec.challengeSize rootP :=
          Nat.pos_of_ne_zero fun h => hsz ((hszEq rootP).trans h)
        rw [dite_eq_right hsz, List.filter_cons, decide_eq_true hposP]
        simp only [↓reduceIte, List.map_cons, List.cons_append]
        rw [hih_eq, Option.map_some]
        rfl

/-- Specialization of `restoreZeroLogAux_challengeEntries` to the top-level protocol. -/
theorem restoreZeroVerifierLog_eq_verifierLog {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    (view : TranscriptAt plainRoles protocol path)
    (hzero : ∀ (q : ChallengeNode plainRoles protocol) (c : challengeSpec plainRoles protocol q),
      ⟨q, c⟩ ∈ view.1.challengeEntries →
      ∀ hsz : codec.challengeSize q = 0,
        c = codec.decode q (#v[].cast hsz.symm))
    (decisionLog : ambient.QueryLog) :
    let toEntry : Sigma (challengeSpec plainRoles protocol) →
        Sigma (ambient + TraceTransform.targetSpec StmtIn U δ protocol) :=
      fun e => ⟨.inr (stmt, salt, e.1), e.2⟩
    let posEntries := (view.1.challengeEntries.filter fun e =>
      decide (0 < codec.challengeSize e.1)).map toEntry
    restoreZeroVerifierLog codec stmt salt path (posEntries ++ decisionLog.inl) =
      some (view.1.challengeEntries.map toEntry ++ decisionLog.inl) :=
  restoreZeroLogAux_challengeEntries codec stmt salt protocol codec id
    (fun _ => rfl) (fun _ _ _ => HEq.rfl) (fun _ => rfl) path view hzero decisionLog.inl

end RestoreZero

/-! ## Helper lemmas for `squeeze`, `challengeEntries`, and `pathNodes` -/

section Helpers

variable [SpongeSize U] [SpongeUnit U]

theorem squeeze_zero_eq (s : CanonicalDuplexSponge U) : s.squeeze 0 = pure (#v[], s) := rfl

theorem squeeze_congr_len (s : CanonicalDuplexSponge U) {n m : Nat} (h : n = m) :
    s.squeeze m = (fun r => (r.1.cast h, r.2)) <$> s.squeeze n := by
  subst h; simp

theorem challengeEntries_prepend_msg {X : Type} {rest : X → ProtocolSpec}
    (m : X) {path : FreeM.Path (rest m)} (v : TranscriptAt plainRoles (rest m) path) :
    (TranscriptAt.prepend (a := .message X) (rest := rest) m v).1.challengeEntries =
      v.1.challengeEntries.map
        (ChallengeNode.liftEntry (a := .message X) (roles := plainRoles) (next := rest) m) :=
  challengeEntries_msg_eq m v.1

theorem challengeEntries_prepend_chal {Ch : Type} {rest : PUnit → ProtocolSpec}
    (c : Ch) {path : FreeM.Path (rest ())} (v : TranscriptAt plainRoles (rest ()) path) :
    (TranscriptAt.prepend (a := .challenge Ch) (rest := rest) c v).1.challengeEntries =
      (⟨(⟨.inl (), rfl⟩ : ChallengeNode plainRoles (.liftBind (.challenge Ch) rest)), c⟩ :
        Sigma (challengeSpec plainRoles (.liftBind (.challenge Ch) rest))) ::
        v.1.challengeEntries.map
          (ChallengeNode.liftEntry (a := .challenge Ch) (roles := plainRoles) (next := rest) ()) :=
  challengeEntries_chal_eq c v.1

omit [SpongeSize U] [SpongeUnit U] in
theorem posNodes_msg {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U) (m : X) (p : FreeM.Path (rest m)) :
    (pathNodes (.liftBind (.message X) rest) ⟨m, p⟩).filter
        (fun n => decide (0 < codec.challengeSize n)) =
      ((pathNodes (rest m) p).filter fun n => decide (0 < (codec.child m).challengeSize n)).map
        (ChallengeNode.child (a := .message X) (roles := plainRoles) (next := rest) m) := by
  dsimp only [pathNodes]
  rw [List.filter_map]
  rfl

omit [SpongeSize U] [SpongeUnit U] in
theorem posNodes_chal_pos {Ch : Type} {rest : PUnit → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge Ch) rest) U) (p : FreeM.Path (rest ()))
    (hpos : 0 < codec.challengeSize ⟨.inl (), rfl⟩) :
    (pathNodes (.liftBind (.challenge Ch) rest) ⟨(), p⟩).filter
        (fun n => decide (0 < codec.challengeSize n)) =
      ⟨.inl (), rfl⟩ ::
        ((pathNodes (rest ()) p).filter fun n => decide (0 < (codec.child ()).challengeSize n)).map
          (ChallengeNode.child (a := .challenge Ch) (roles := plainRoles) (next := rest) ()) := by
  dsimp only [pathNodes]
  rw [List.filter_cons, ite_eq_left (decide_eq_true hpos), List.filter_map]
  rfl

omit [SpongeSize U] [SpongeUnit U] in
theorem posNodes_chal_zero {Ch : Type} {rest : PUnit → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge Ch) rest) U) (p : FreeM.Path (rest ()))
    (hpos : ¬ 0 < codec.challengeSize ⟨.inl (), rfl⟩) :
    (pathNodes (.liftBind (.challenge Ch) rest) ⟨(), p⟩).filter
        (fun n => decide (0 < codec.challengeSize n)) =
      ((pathNodes (rest ()) p).filter fun n => decide (0 < (codec.child ()).challengeSize n)).map
        (ChallengeNode.child (a := .challenge Ch) (roles := plainRoles) (next := rest) ()) := by
  dsimp only [pathNodes]
  rw [List.filter_cons, decide_eq_false hpos, ite_eq_right (by decide), List.filter_map]
  rfl

end Helpers

/-! ## Structural bridge for `packData` and `collectRun` -/

/-- A structural bridge connecting `(protocol, codec)` to a packed target `d`. -/
structure PackBridge (U : Type) [SpongeUnit U] [SpongeSize U]
    (protocol : ProtocolSpec) (codec : Codec protocol U)
    (d : PackedData U protocol codec) : Type 1 where
  pathEquiv : Path protocol ≃ Path d.spec
  unpackView : (path : Path protocol) →
    TranscriptAt plainRoles d.spec (pathEquiv path) → TranscriptAt plainRoles protocol path
  pathOps_eq : ∀ path, d.codec.pathOps (pathEquiv path) = codec.pathOps path
  completeSponge_eq : ∀ (path : Path protocol) (sponge : CanonicalDuplexSponge U),
    completeSponge protocol codec path sponge =
      (fun r => (unpackView path r.1, r.2)) <$>
        completeSponge d.spec d.codec (pathEquiv path) sponge
  posNodes_eq : ∀ path : Path protocol,
    (pathNodes protocol path).filter (fun n => decide (0 < codec.challengeSize n)) =
      (pathNodes d.spec (pathEquiv path)).flatMap fun q => (d.entries q).map RunEntry.node
  challenge_type : ∀ q : ChallengeNode plainRoles d.spec,
    challengeSpec plainRoles d.spec q = Vector U (d.codec.challengeSize q)
  zero_entry_eq : ∀ (path : Path protocol)
    (view : TranscriptAt plainRoles d.spec (pathEquiv path))
    (node : ChallengeNode plainRoles protocol) (val : challengeSpec plainRoles protocol node),
    ⟨node, val⟩ ∈ (unpackView path view).1.challengeEntries →
    ∀ hsz : codec.challengeSize node = 0,
      val = codec.decode node (#v[].cast hsz.symm)
  entry_mem_of_packed : ∀ (path : Path protocol)
    (view : TranscriptAt plainRoles d.spec (pathEquiv path))
    (q : ChallengeNode plainRoles d.spec) (vec : Vector U (d.codec.challengeSize q)),
    ⟨q, cast (challenge_type q).symm vec⟩ ∈ view.1.challengeEntries →
    ∀ e ∈ d.entries q,
      ∃ (hle : e.off + codec.challengeSize e.node ≤ d.codec.challengeSize q),
        (⟨e.node, codec.decode e.node
          ((vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by omega))⟩ :
          Sigma (challengeSpec plainRoles protocol)) ∈
          (unpackView path view).1.challengeEntries

/-- A structural bridge connecting a run prefix `[off, r.totalLen)` to `r.tail`. -/
structure RunBridge (U : Type) [SpongeUnit U] [SpongeSize U]
    (off : Nat) (protocol : ProtocolSpec) (codec : Codec protocol U)
    (r : RunData U protocol codec) : Type 1 where
  off_le : off ≤ r.totalLen
  entry_bounds : ∀ e ∈ r.entries, off ≤ e.off ∧ e.off + codec.challengeSize e.node ≤ r.totalLen
  pathEquiv : Path protocol ≃ Path r.tail.spec
  unpackRun : (path : Path protocol) → Vector U (r.totalLen - off) →
    TranscriptAt plainRoles r.tail.spec (pathEquiv path) → TranscriptAt plainRoles protocol path
  pathOps_eq : ∀ path,
    List.replicate (r.totalLen - off) .read ++ r.tail.codec.pathOps (pathEquiv path) =
      codec.pathOps path
  completeRun_eq : ∀ (path : Path protocol) (sponge : CanonicalDuplexSponge U),
    completeSponge protocol codec path sponge =
      (do
        let (v, s₁) ← sponge.squeeze (r.totalLen - off)
        let (tv, s₂) ← completeSponge r.tail.spec r.tail.codec (pathEquiv path) s₁
        pure (unpackRun path v tv, s₂))
  posNodes_eq : ∀ path : Path protocol,
    (pathNodes protocol path).filter (fun n => decide (0 < codec.challengeSize n)) =
      r.entries.map RunEntry.node ++
        (pathNodes r.tail.spec (pathEquiv path)).flatMap fun q =>
          (r.tail.entries q).map RunEntry.node
  tail_challenge_type : ∀ q : ChallengeNode plainRoles r.tail.spec,
    challengeSpec plainRoles r.tail.spec q = Vector U (r.tail.codec.challengeSize q)
  zero_entry_eq : ∀ (path : Path protocol) (v : Vector U (r.totalLen - off))
    (tv : TranscriptAt plainRoles r.tail.spec (pathEquiv path))
    (node : ChallengeNode plainRoles protocol) (val : challengeSpec plainRoles protocol node),
    ⟨node, val⟩ ∈ (unpackRun path v tv).1.challengeEntries →
    ∀ hsz : codec.challengeSize node = 0,
      val = codec.decode node (#v[].cast hsz.symm)
  pos_entry_mem : ∀ (path : Path protocol) (v : Vector U (r.totalLen - off))
    (tv : TranscriptAt plainRoles r.tail.spec (pathEquiv path))
    (e : RunEntry codec), e ∈ r.entries →
    ∃ (hle : off ≤ e.off ∧ e.off + codec.challengeSize e.node ≤ r.totalLen),
      (⟨e.node, codec.decode e.node
        ((v.extract (e.off - off) (e.off - off + codec.challengeSize e.node)).cast
          (by omega))⟩ : Sigma (challengeSpec plainRoles protocol)) ∈
        (unpackRun path v tv).1.challengeEntries
  tail_entry_mem : ∀ (path : Path protocol) (v : Vector U (r.totalLen - off))
    (tv : TranscriptAt plainRoles r.tail.spec (pathEquiv path))
    (q : ChallengeNode plainRoles r.tail.spec) (vec : Vector U (r.tail.codec.challengeSize q)),
    ⟨q, cast (tail_challenge_type q).symm vec⟩ ∈ tv.1.challengeEntries →
    ∀ e ∈ r.tail.entries q,
      ∃ (hle : e.off + codec.challengeSize e.node ≤ r.tail.codec.challengeSize q),
        (⟨e.node, codec.decode e.node
          ((vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by omega))⟩ :
          Sigma (challengeSpec plainRoles protocol)) ∈
          (unpackRun path v tv).1.challengeEntries

section BuildBridge

variable [SpongeUnit U] [SpongeSize U]

/-- Lift a dependent unpacker across a unique prover message `m₀`. -/
def zeroMsgUnpack {X : Type} {rest : X → ProtocolSpec} {m₀ : X}
    (huniq : ∀ m : X, m = m₀) {β : FreeM.Path (rest m₀) → Type}
    (f : (p : FreeM.Path (rest m₀)) → β p → TranscriptAt plainRoles (rest m₀) p) :
    (p : FreeM.Path (FreeM.liftBind (P := PlainPoly) (.message X) rest)) →
      β (cast (by rw [huniq p.1]) p.2) →
      TranscriptAt plainRoles (.liftBind (.message X) rest) p :=
  fun p a =>
    let hm : p.1 = m₀ := huniq p.1
    let p₀ : FreeM.Path (rest m₀) := cast (by rw [hm]) p.2
    let v : TranscriptAt plainRoles (.liftBind (.message X) rest) ⟨m₀, p₀⟩ :=
      TranscriptAt.prepend (a := .message X) (rest := rest) m₀ (f p₀ a)
    cast (congrArg (TranscriptAt plainRoles (.liftBind (.message X) rest))
      (Sigma.ext hm.symm (by
        have he : HEq p₀ p.2 := cast_heq _ _
        exact he))) v

/-- Lift a `PackBridge` across an inhabited zero-length prover message. -/
def PackBridge.liftZeroMsg {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U)
    (hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0)
    (m₀ : X) (hp : codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) = some m₀)
    {d : PackedData U (rest m₀) (codec.child m₀)}
    (hb : PackBridge U (rest m₀) (codec.child m₀) d) :
    PackBridge U (.liftBind (.message X) rest) codec (d.liftChild (a := .message X) m₀) :=
  let huniq : ∀ m : X, m = m₀ := Codec.eq_of_messageSize_zero_parse_some codec hsz m₀ hp
  let pe : FreeM.Path (FreeM.liftBind (P := PlainPoly) (.message X) rest) ≃ Path d.spec :=
    { toFun := fun p => hb.pathEquiv (cast (by rw [huniq p.1]) p.2)
      invFun := fun p' => ⟨m₀, hb.pathEquiv.symm p'⟩
      left_inv := fun ⟨m, p⟩ => by
        have hm : m = m₀ := huniq m
        cases hm
        exact congrArg (Sigma.mk m₀) (hb.pathEquiv.symm_apply_apply p)
      right_inv := hb.pathEquiv.apply_symm_apply }
  { pathEquiv := pe
    unpackView := zeroMsgUnpack huniq
      (β := fun p₀ => TranscriptAt plainRoles d.spec (hb.pathEquiv p₀)) hb.unpackView
    pathOps_eq := fun ⟨m, p⟩ => by
      have hm : m = m₀ := huniq m
      cases hm
      have hnil : (codec.encode ⟨.inl (), rfl⟩ m₀).toList = [] :=
        List.eq_nil_of_length_eq_zero (by rw [Vector.length_toList]; exact hsz)
      change d.codec.pathOps (hb.pathEquiv p) =
        (codec.encode ⟨.inl (), rfl⟩ m₀).toList.map .write ++ (codec.child m₀).pathOps p
      rw [hnil, List.map_nil, List.nil_append]
      exact hb.pathOps_eq p
    completeSponge_eq := fun ⟨m, p⟩ sponge => by
      have hm : m = m₀ := huniq m
      cases hm
      have hnil : (codec.encode ⟨.inl (), rfl⟩ m₀).toList = [] :=
        List.eq_nil_of_length_eq_zero (by rw [Vector.length_toList]; exact hsz)
      change (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ m₀).toList >>= fun next =>
        completeSponge (rest m₀) (codec.child m₀) p next >>= fun r =>
          pure (TranscriptAt.prepend (a := .message X) (rest := rest) m₀ r.1, r.2)) = _
      rw [hnil, _root_.DuplexSponge.absorb, LawfulMonad.pure_bind, hb.completeSponge_eq p sponge]
      simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      rfl
    posNodes_eq := fun ⟨m, p⟩ => by
      have hm : m = m₀ := huniq m
      cases hm
      rw [posNodes_msg, hb.posNodes_eq p, List.map_flatMap]
      simp only [List.map_map, Function.comp_def, PackedData.liftChild, RunEntry.liftChild]
      rfl
    challenge_type := hb.challenge_type
    zero_entry_eq := fun ⟨m, p⟩ view node val hmem hsz' => by
      have hm : m = m₀ := huniq m
      cases hm
      change ⟨node, val⟩ ∈
        (TranscriptAt.prepend (a := .message X) (rest := rest) m₀
          (hb.unpackView p view)).1.challengeEntries at hmem
      rw [challengeEntries_prepend_msg] at hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      cases heq
      exact hb.zero_entry_eq p view e.1 e.2 he hsz'
    entry_mem_of_packed := fun ⟨m, p⟩ view q vec hmem e he => by
      have hm : m = m₀ := huniq m
      cases hm
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨hle, hmem'⟩ := hb.entry_mem_of_packed p view q vec hmem e' he'
      refine ⟨hle, ?_⟩
      change _ ∈ (TranscriptAt.prepend (a := .message X) (rest := rest) m₀
        (hb.unpackView p view)).1.challengeEntries
      rw [challengeEntries_prepend_msg]
      exact List.mem_map_of_mem hmem' }

/-- Cast a child `TranscriptAt` along an equality of message labels. -/
def castChildTranscript {X : Type} {children : X → ProtocolSpec}
    {m m' : X} (hm : m' = m) {p : FreeM.Path (children m)}
    (tv : Generic.Transcript plainRoles (children m'))
    (hp : HEq (Generic.Transcript.path tv) p) :
    TranscriptAt plainRoles (children m) p := by
  cases hm
  exact ⟨tv, eq_of_heq hp⟩

/-- Build a `PackBridge` for a kept prover-message node. -/
def PackBridge.mkMessage {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U)
    (children : ∀ m : X, PackedData U (rest m) (codec.child m))
    (hb : ∀ m : X, PackBridge U (rest m) (codec.child m) (children m)) :
    PackBridge U (.liftBind (.message X) rest) codec (PackedData.mkMessage codec children) :=
  let pe : FreeM.Path (FreeM.liftBind (P := PlainPoly) (.message X) rest) ≃
      Path (PackedData.mkMessage codec children).spec :=
    { toFun := fun p => ⟨p.1, (hb p.1).pathEquiv p.2⟩
      invFun := fun p' => ⟨p'.1, (hb p'.1).pathEquiv.symm p'.2⟩
      left_inv := fun ⟨m, p⟩ => congrArg (Sigma.mk m) ((hb m).pathEquiv.symm_apply_apply p)
      right_inv := fun ⟨m, p'⟩ => congrArg (Sigma.mk m) ((hb m).pathEquiv.apply_symm_apply p') }
  let ct : ∀ q : ChallengeNode plainRoles (PackedData.mkMessage codec children).spec,
      challengeSpec plainRoles (PackedData.mkMessage codec children).spec q =
        Vector U ((PackedData.mkMessage codec children).codec.challengeSize q) :=
    fun ⟨qv, h⟩ => match qv, h with
      | .inl (), h => nomatch h
      | .inr ⟨m, n⟩, h => (hb m).challenge_type ⟨n, h⟩
  let unpack : (p : FreeM.Path (FreeM.liftBind (P := PlainPoly) (.message X) rest)) →
      TranscriptAt plainRoles (PackedData.mkMessage codec children).spec (pe p) →
      TranscriptAt plainRoles (.liftBind (.message X) rest) p :=
    fun ⟨m, p⟩ ⟨⟨m', tv⟩, hp⟩ =>
      let tv' := castChildTranscript (children := fun x => (children x).spec)
        (Sigma.mk.inj_iff.mp hp).1 tv (Sigma.mk.inj_iff.mp hp).2
      TranscriptAt.prepend (a := .message X) (rest := rest) m ((hb m).unpackView p tv')
  { pathEquiv := pe
    unpackView := unpack
    pathOps_eq := fun ⟨m, p⟩ => by
      change (codec.encode ⟨.inl (), rfl⟩ m).toList.map .write ++
          (children m).codec.pathOps ((hb m).pathEquiv p) =
        (codec.encode ⟨.inl (), rfl⟩ m).toList.map .write ++ (codec.child m).pathOps p
      rw [(hb m).pathOps_eq p]
    completeSponge_eq := fun ⟨m, p⟩ sponge => by
      change (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ m).toList >>= fun next =>
        completeSponge (rest m) (codec.child m) p next >>= fun r =>
          pure (TranscriptAt.prepend (a := .message X) (rest := rest) m r.1, r.2)) =
        (fun r => (unpack ⟨m, p⟩ r.1, r.2)) <$>
          (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ m).toList >>= fun next =>
            completeSponge (children m).spec (children m).codec ((hb m).pathEquiv p) next >>=
              fun r => pure (TranscriptAt.prepend (a := .message X)
                (rest := fun m => (children m).spec) m r.1, r.2))
      simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      refine bind_congr fun next => ?_
      rw [(hb m).completeSponge_eq p next]
      simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      refine bind_congr fun ⟨tv, s⟩ => ?_
      congr 1
    posNodes_eq := fun ⟨m, p⟩ => by
      rw [posNodes_msg, (hb m).posNodes_eq p, List.map_flatMap]
      change List.flatMap _ (pathNodes (children m).spec ((hb m).pathEquiv p)) =
        List.flatMap _ (pathNodes (PackedData.mkMessage codec children).spec
          ⟨m, (hb m).pathEquiv p⟩)
      dsimp only [pathNodes, PackedData.mkMessage]
      rw [List.flatMap_map]
      refine List.flatMap_congr fun q _ => ?_
      simp only [ChallengeNode.child, Function.Embedding.coeFn_mk, List.map_map,
        Function.comp_def, RunEntry.liftChild]
    challenge_type := ct
    zero_entry_eq := fun ⟨m, p⟩ view node val hmem hsz => by
      rcases view with ⟨⟨m', tv⟩, hp⟩
      have hm : m' = m := (Sigma.mk.inj_iff.mp hp).1
      cases hm
      change ⟨node, val⟩ ∈
        (TranscriptAt.prepend (a := .message X) (rest := rest) m
          ((hb m).unpackView p ⟨tv, eq_of_heq (Sigma.mk.inj_iff.mp hp).2⟩)).1.challengeEntries
        at hmem
      rw [challengeEntries_prepend_msg] at hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      cases heq
      exact (hb m).zero_entry_eq p ⟨tv, eq_of_heq (Sigma.mk.inj_iff.mp hp).2⟩ e.1 e.2 he hsz
    entry_mem_of_packed := fun ⟨m, p⟩ view q vec hmem e he => by
      rcases view with ⟨⟨m', tv⟩, hp⟩
      have hm : m' = m := (Sigma.mk.inj_iff.mp hp).1
      cases hm
      have hp' := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
      rcases q with ⟨qv, hq⟩; rcases qv with ⟨⟩ | ⟨m₂, n₂⟩
      · exact nomatch hq
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have hmem0 : (⟨⟨.inr ⟨m₂, n₂⟩, hq⟩, cast ((hb m₂).challenge_type ⟨n₂, hq⟩).symm vec⟩ :
          Sigma (challengeSpec plainRoles (PackedData.mkMessage codec children).spec)) ∈
          (TranscriptAt.prepend (a := .message X)
            (rest := fun m => (children m).spec) m ⟨tv, hp'⟩).1.challengeEntries := hmem
      rw [challengeEntries_prepend_msg (rest := fun m => (children m).spec)] at hmem0
      obtain ⟨em, hm_mem, hm_eq⟩ := List.mem_map.mp hmem0
      have hm₂ : m = m₂ := (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val
        (congrArg Sigma.fst hm_eq)))).1
      cases hm₂
      have he_eq : em = ⟨⟨n₂, hq⟩, cast ((hb m).challenge_type ⟨n₂, hq⟩).symm vec⟩ := by
        cases em with
        | mk eq ev =>
            have h1 : eq = ⟨n₂, hq⟩ :=
              Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp
                (Sum.inr.inj (congrArg Subtype.val (congrArg Sigma.fst hm_eq)))).2)
            cases h1
            exact Sigma.ext rfl (eq_of_heq (Sigma.mk.inj_iff.mp hm_eq).2 ▸ HEq.rfl)
      cases he_eq
      obtain ⟨hle, hmem'⟩ := (hb m).entry_mem_of_packed p ⟨tv, hp'⟩ ⟨n₂, hq⟩ vec hm_mem e' he'
      refine ⟨hle, ?_⟩
      change _ ∈ (TranscriptAt.prepend (a := .message X) (rest := rest) m
        ((hb m).unpackView p ⟨tv, hp'⟩)).1.challengeEntries
      rw [challengeEntries_prepend_msg]
      exact List.mem_map_of_mem hmem' }

/-- Build a `RunBridge` that stops at a kept message node (positive or dead `P(0)`). -/
def RunBridge.stopMessage {X : Type} {rest : X → ProtocolSpec}
    (off : Nat) (codec : Codec (.liftBind (.message X) rest) U)
    (children : ∀ m : X, PackedData U (rest m) (codec.child m))
    (hb : ∀ m : X, PackBridge U (rest m) (codec.child m) (children m)) :
    RunBridge U off (.liftBind (.message X) rest) codec
      { totalLen := off, entries := [], tail := PackedData.mkMessage codec children } :=
  let pb := PackBridge.mkMessage codec children hb
  { off_le := le_rfl
    entry_bounds := fun _ h => nomatch h
    pathEquiv := pb.pathEquiv
    unpackRun := fun p _ tv => pb.unpackView p tv
    pathOps_eq := fun p => by
      simp only [Nat.sub_self, List.replicate_zero, List.nil_append]
      exact pb.pathOps_eq p
    completeRun_eq := fun p sponge => by
      have hz : 0 = off - off := (Nat.sub_self off).symm
      rw [squeeze_congr_len sponge hz, squeeze_zero_eq]
      simp only [LawfulApplicative.map_pure, LawfulMonad.pure_bind]
      simpa only [map_eq_pure_bind] using pb.completeSponge_eq p sponge
    posNodes_eq := fun p => by simpa only [List.map_nil, List.nil_append] using pb.posNodes_eq p
    tail_challenge_type := pb.challenge_type
    zero_entry_eq := fun p _ tv => pb.zero_entry_eq p tv
    pos_entry_mem := fun _ _ _ _ h => nomatch h
    tail_entry_mem := fun p _ tv => pb.entry_mem_of_packed p tv }

/-- Extend a `RunBridge` across a leading verifier challenge at any offset `off`. -/
def RunBridge.stepChallenge (off : Nat) {Ch : Type} {rest : PUnit → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge Ch) rest) U)
    {r : RunData U (rest ()) (codec.child ())}
    (hb : RunBridge U (off + codec.challengeSize ⟨.inl (), rfl⟩) (rest ()) (codec.child ()) r)
    (entries : List (RunEntry codec))
    (hbnd : ∀ e ∈ entries, off ≤ e.off ∧ e.off + codec.challengeSize e.node ≤ r.totalLen)
    (hposEq : ∀ p : FreeM.Path (rest ()),
      (pathNodes (.liftBind (.challenge Ch) rest) ⟨(), p⟩).filter
        (fun n => decide (0 < codec.challengeSize n)) =
        entries.map RunEntry.node ++
          (pathNodes r.tail.spec (hb.pathEquiv p)).flatMap fun q =>
            ((r.tail.liftChild (a := .challenge Ch) ()).entries q).map RunEntry.node)
    (hposMem : ∀ (p : FreeM.Path (rest ())) (v : Vector U (r.totalLen - off))
      (tv : TranscriptAt plainRoles r.tail.spec (hb.pathEquiv p))
      (e : RunEntry codec), e ∈ entries →
      ∃ (hle : off ≤ e.off ∧ e.off + codec.challengeSize e.node ≤ r.totalLen),
        (⟨e.node, codec.decode e.node
          ((v.extract (e.off - off) (e.off - off + codec.challengeSize e.node)).cast
            (by omega))⟩ : Sigma (challengeSpec plainRoles (.liftBind (.challenge Ch) rest))) ∈
          (TranscriptAt.prepend (a := .challenge Ch) (rest := rest)
            (codec.decode ⟨.inl (), rfl⟩
              ((v.take (codec.challengeSize ⟨.inl (), rfl⟩)).cast
                (by have := hb.off_le; omega)))
            (hb.unpackRun p ((v.drop (codec.challengeSize ⟨.inl (), rfl⟩)).cast
              (by have := hb.off_le; omega)) tv)).1.challengeEntries) :
    RunBridge U off (.liftBind (.challenge Ch) rest) codec
      { totalLen := r.totalLen, entries := entries,
        tail := r.tail.liftChild (a := .challenge Ch) () } :=
  let len := codec.challengeSize ⟨.inl (), rfl⟩
  let pe : FreeM.Path (FreeM.liftBind (P := PlainPoly) (.challenge Ch) rest) ≃
      Path r.tail.spec :=
    { toFun := fun p => hb.pathEquiv p.2
      invFun := fun p' => ⟨(), hb.pathEquiv.symm p'⟩
      left_inv := fun ⟨(), p⟩ => congrArg (Sigma.mk ()) (hb.pathEquiv.symm_apply_apply p)
      right_inv := hb.pathEquiv.apply_symm_apply }
  have hge : off + len ≤ r.totalLen := hb.off_le
  have hsum : r.totalLen - off = len + (r.totalLen - (off + len)) := by omega
  { off_le := by dsimp only; omega
    entry_bounds := hbnd
    pathEquiv := pe
    unpackRun := fun p v tv =>
      TranscriptAt.prepend (a := .challenge Ch) (rest := rest)
        (codec.decode ⟨.inl (), rfl⟩ ((v.take len).cast (by dsimp only [len] at *; omega)))
        (hb.unpackRun p.2 ((v.drop len).cast (by dsimp only [len] at *; omega)) tv)
    pathOps_eq := fun ⟨(), p⟩ => by
      change List.replicate (r.totalLen - off) .read ++ r.tail.codec.pathOps (hb.pathEquiv p) =
        List.replicate len .read ++ (codec.child ()).pathOps p
      rw [hsum, List.replicate_add, List.append_assoc, hb.pathOps_eq p]
    completeRun_eq := fun ⟨(), p⟩ sponge => by
      have hsq := _root_.DuplexSponge.squeeze_append sponge len (r.totalLen - (off + len))
      have hsqC := squeeze_congr_len sponge hsum
      have hstep :
          (sponge.squeeze len >>= fun p₁ =>
            completeSponge (rest ()) (codec.child ()) p p₁.2 >>= fun r₂ =>
              pure ((TranscriptAt.prepend (a := .challenge Ch) (rest := rest)
                (codec.decode ⟨.inl (), rfl⟩ p₁.1) r₂.1, r₂.2) :
                TranscriptAt plainRoles (.liftBind (.challenge Ch) rest) ⟨(), p⟩ ×
                  CanonicalDuplexSponge U)) =
          ((sponge.squeeze len >>= fun p₁ =>
              p₁.2.squeeze (r.totalLen - (off + len)) >>= fun p₂ =>
                pure ((p₁.1, p₂.1), p₂.2)) >>= fun q =>
            completeSponge r.tail.spec r.tail.codec (hb.pathEquiv p) q.2 >>= fun tv =>
              pure ((TranscriptAt.prepend (a := .challenge Ch) (rest := rest)
                (codec.decode ⟨.inl (), rfl⟩ q.1.1) (hb.unpackRun p q.1.2 tv.1), tv.2) :
                TranscriptAt plainRoles (.liftBind (.challenge Ch) rest) ⟨(), p⟩ ×
                  CanonicalDuplexSponge U)) := by
        simp only [hb.completeRun_eq p, bind_assoc, LawfulMonad.pure_bind]
        refine bind_congr fun ⟨v₁, s₁⟩ => bind_congr fun ⟨v₂, s₂⟩ =>
          bind_congr fun ⟨tv, s₃⟩ => rfl
      change (sponge.squeeze len >>= fun p₁ =>
        completeSponge (rest ()) (codec.child ()) p p₁.2 >>= fun r₂ =>
          pure ((TranscriptAt.prepend (a := .challenge Ch) (rest := rest)
            (codec.decode ⟨.inl (), rfl⟩ p₁.1) r₂.1, r₂.2) :
            TranscriptAt plainRoles (.liftBind (.challenge Ch) rest) ⟨(), p⟩ ×
              CanonicalDuplexSponge U)) = _
      rw [hstep, hsq, hsqC]
      simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      refine bind_congr fun ⟨v, s₁⟩ => bind_congr fun ⟨tv, s₂⟩ => ?_
      rfl
    posNodes_eq := fun ⟨(), p⟩ => hposEq p
    tail_challenge_type := hb.tail_challenge_type
    zero_entry_eq := fun p v tv node val hmem hsz => by
      rcases p with ⟨⟨⟩, p⟩
      have hmem' : ⟨node, val⟩ ∈ (TranscriptAt.prepend (a := .challenge Ch) (rest := rest)
        (codec.decode ⟨.inl (), rfl⟩ ((v.take len).cast (by dsimp only [len] at *; omega)))
        (hb.unpackRun p ((v.drop len).cast (by dsimp only [len] at *; omega))
          tv)).1.challengeEntries := hmem
      have hch := challengeEntries_prepend_chal (Ch := Ch) (rest := rest)
        (codec.decode ⟨.inl (), rfl⟩ ((v.take len).cast (by dsimp only [len] at *; omega)))
        (hb.unpackRun p ((v.drop len).cast (by dsimp only [len] at *; omega)) tv)
      rw [hch] at hmem'
      rcases List.mem_cons.mp hmem' with heq | hmem''
      · cases heq; congr 1; ext i hi; omega
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem''
        cases heq
        exact hb.zero_entry_eq p _ tv e.1 e.2 he hsz
    pos_entry_mem := fun ⟨(), p⟩ v tv e he => hposMem p v tv e he
    tail_entry_mem := fun ⟨(), p⟩ v tv q vec hmem e he => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨hle, hmem'⟩ := hb.tail_entry_mem p _ tv q vec hmem e' he'
      refine ⟨hle, ?_⟩
      have hch := challengeEntries_prepend_chal (Ch := Ch) (rest := rest)
        (codec.decode ⟨.inl (), rfl⟩ ((v.take len).cast (by dsimp only [len] at *; omega)))
        (hb.unpackRun p ((v.drop len).cast (by dsimp only [len] at *; omega)) tv)
      change _ ∈ (TranscriptAt.prepend (a := .challenge Ch) (rest := rest) _ _).1.challengeEntries
      rw [hch]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hmem') }

private theorem getElem_cast_extract {α : Type} {n m : Nat} (xs : Vector α n)
    (a b : Nat) (h : min b n - a = m) {i : Nat} (hi : i < m) :
    ((xs.extract a b).cast h)[i] = xs[a + i]'(by omega) := by
  rw [Vector.getElem_cast, Vector.getElem_extract]

/-- Apply `RunBridge.stepChallenge` to a challenge node, handling positive and zero lengths. -/
def RunBridge.consAt (off : Nat) {Ch : Type} {rest : PUnit → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge Ch) rest) U)
    {r : RunData U (rest ()) (codec.child ())}
    (hb : RunBridge U (off + codec.challengeSize ⟨.inl (), rfl⟩) (rest ()) (codec.child ()) r) :
    RunBridge U off (.liftBind (.challenge Ch) rest) codec
      { totalLen := r.totalLen
        entries := if hpos : 0 < codec.challengeSize ⟨.inl (), rfl⟩ then
            ⟨⟨.inl (), rfl⟩, off, hpos⟩ ::
              r.entries.map (RunEntry.liftChild (a := .challenge Ch) ())
          else r.entries.map (RunEntry.liftChild (a := .challenge Ch) ())
        tail := r.tail.liftChild (a := .challenge Ch) () } := by
  let len := codec.challengeSize ⟨.inl (), rfl⟩
  have hge : off + len ≤ r.totalLen := hb.off_le
  by_cases hpos : 0 < codec.challengeSize ⟨.inl (), rfl⟩
  · have hstep := RunBridge.stepChallenge off codec hb
      (⟨⟨.inl (), rfl⟩, off, hpos⟩ :: r.entries.map (RunEntry.liftChild (a := .challenge Ch) ()))
      (fun e he => by
        rcases List.mem_cons.mp he with heq | he'
        · rw [heq]; exact ⟨le_rfl, hge⟩
        · obtain ⟨e', he'', rfl⟩ := List.mem_map.mp he'
          have ⟨h1, h2⟩ := hb.entry_bounds e' he''
          exact ⟨by dsimp only [RunEntry.liftChild]; omega, h2⟩)
      (fun p => by
        rw [posNodes_chal_pos codec p hpos, hb.posNodes_eq p, List.map_append, List.map_flatMap,
          List.map_cons, List.cons_append]
        simp only [List.map_map, Function.comp_def, PackedData.liftChild, RunEntry.liftChild]
        rfl)
      (fun p v tv e he => by
        erw [challengeEntries_prepend_chal]
        rcases List.mem_cons.mp he with heq | he'
        · subst heq
          refine ⟨⟨le_rfl, hge⟩, List.mem_cons.mpr (Or.inl ?_)⟩
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact congrArg (codec.decode ⟨.inl (), rfl⟩) (Vector.ext fun i hi => by
            simp only [Vector.getElem_cast, Vector.getElem_extract, Vector.getElem_take]
            congr 1; omega)
        · obtain ⟨e', he'', rfl⟩ := List.mem_map.mp he'
          obtain ⟨⟨hle₁, hle₂⟩, hmem'⟩ :=
            hb.pos_entry_mem p ((v.drop len).cast (by omega)) tv e' he''
          refine ⟨⟨by dsimp only [RunEntry.liftChild]; omega, hle₂⟩,
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem', ?_⟩)⟩
          refine Sigma.ext rfl (heq_of_eq ?_)
          dsimp only [RunEntry.liftChild, ChallengeNode.liftEntry]
          exact congrArg (codec.decode _) (Vector.ext fun i hi => by
            rw [getElem_cast_extract, Vector.getElem_cast, Vector.getElem_drop]
            refine Eq.trans ?_ (getElem_cast_extract v (e'.off - off) _ _ hi).symm
            exact congrArg v.get (Fin.ext (by dsimp only [len]; omega))))
    simpa only [hpos, ↓reduceDIte] using hstep
  · have hstep := RunBridge.stepChallenge off codec hb
      (r.entries.map (RunEntry.liftChild (a := .challenge Ch) ()))
      (fun e he => by
        obtain ⟨e', he'', rfl⟩ := List.mem_map.mp he
        have ⟨h1, h2⟩ := hb.entry_bounds e' he''
        exact ⟨by dsimp only [RunEntry.liftChild]; omega, h2⟩)
      (fun p => by
        rw [posNodes_chal_zero codec p hpos, hb.posNodes_eq p, List.map_append, List.map_flatMap]
        simp only [List.map_map, Function.comp_def, PackedData.liftChild, RunEntry.liftChild]
        rfl)
      (fun p v tv e he => by
        erw [challengeEntries_prepend_chal]
        obtain ⟨e', he'', rfl⟩ := List.mem_map.mp he
        obtain ⟨⟨hle₁, hle₂⟩, hmem'⟩ :=
          hb.pos_entry_mem p ((v.drop len).cast (by omega)) tv e' he''
        refine ⟨⟨by dsimp only [RunEntry.liftChild]; omega, hle₂⟩,
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem', ?_⟩)⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        dsimp only [RunEntry.liftChild, ChallengeNode.liftEntry]
        exact congrArg (codec.decode _) (Vector.ext fun i hi => by
          rw [getElem_cast_extract, Vector.getElem_cast, Vector.getElem_drop]
          refine Eq.trans ?_ (getElem_cast_extract v (e'.off - off) _ _ hi).symm
          exact congrArg v.get (Fin.ext (by dsimp only [len]; omega))))
    simpa only [hpos, ↓reduceDIte] using hstep

/-- Close a `RunBridge` into a `PackBridge` (emitting a packed node iff `0 < totalLen`). -/
def RunBridge.toPackedOrTail {protocol : ProtocolSpec} {codec : Codec protocol U}
    {r : RunData U protocol codec} (hb : RunBridge U 0 protocol codec r) :
    PackBridge U protocol codec (if 0 < r.totalLen then r.toPacked else r.tail) := by
  by_cases htot : 0 < r.totalLen
  · simp only [htot, ↓reduceIte]
    let pe : Path protocol ≃ Path r.toPacked.spec :=
      { toFun := fun p => ⟨(), hb.pathEquiv p⟩
        invFun := fun p' => hb.pathEquiv.symm p'.2
        left_inv := hb.pathEquiv.symm_apply_apply
        right_inv := fun ⟨(), p'⟩ => congrArg (Sigma.mk ()) (hb.pathEquiv.apply_symm_apply p') }
    let unpack : (p : Path protocol) →
        TranscriptAt plainRoles r.toPacked.spec (pe p) → TranscriptAt plainRoles protocol p :=
      fun p view =>
        hb.unpackRun p (view.1.1.cast (Nat.sub_zero _).symm)
          ⟨view.1.2, eq_of_heq (Sigma.mk.inj_iff.mp view.2).2⟩
    exact
      { pathEquiv := pe
        unpackView := unpack
        pathOps_eq := fun p => by
          change List.replicate r.totalLen .read ++ r.tail.codec.pathOps (hb.pathEquiv p) =
            codec.pathOps p
          simpa only [Nat.sub_zero] using hb.pathOps_eq p
        completeSponge_eq := fun p sponge => by
          have h := hb.completeRun_eq p sponge
          rw [squeeze_congr_len sponge (show r.totalLen = r.totalLen - 0 by omega)] at h
          change completeSponge protocol codec p sponge =
            (fun q => (unpack p q.1, q.2)) <$>
              (sponge.squeeze r.totalLen >>= fun p₁ =>
                completeSponge r.tail.spec r.tail.codec (hb.pathEquiv p) p₁.2 >>= fun p₂ =>
                  pure (TranscriptAt.prepend (a := .challenge (Vector U r.totalLen))
                    (rest := fun _ => r.tail.spec) p₁.1 p₂.1, p₂.2))
          rw [h]
          simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
          refine bind_congr fun ⟨v, s₁⟩ => bind_congr fun ⟨tv, s₂⟩ => ?_
          simp only [unpack, TranscriptAt.prepend, Vector.cast_rfl]
        posNodes_eq := fun p => by
          erw [hb.posNodes_eq p]
          dsimp only [RunData.toPacked, pe]
          change _ = List.flatMap _ (pathNodes
            (.liftBind (.challenge (Vector U r.totalLen)) (fun _ => r.tail.spec))
            ⟨(), hb.pathEquiv p⟩)
          rw [pathNodes, List.flatMap_cons, List.flatMap_map]
          rfl
        challenge_type := fun q => by
          rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨⟨⟩, n⟩
          · rfl
          · exact hb.tail_challenge_type ⟨n, h⟩
        zero_entry_eq := fun p view node val hmem hsz => by
          rcases view with ⟨⟨v, tv⟩, hp⟩
          exact hb.zero_entry_eq p (v.cast (Nat.sub_zero _).symm)
            ⟨tv, eq_of_heq (Sigma.mk.inj_iff.mp hp).2⟩ node val hmem hsz
        entry_mem_of_packed := fun p view q vec hmem e he => by
          rcases view with ⟨⟨v, tv⟩, hp⟩
          have hp' := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
          have hmem0 : _ ∈ (TranscriptAt.prepend (a := .challenge (Vector U r.totalLen))
              (rest := fun _ => r.tail.spec) v ⟨tv, hp'⟩).1.challengeEntries := hmem
          erw [challengeEntries_prepend_chal] at hmem0
          rcases q with ⟨qv, hq⟩; rcases qv with ⟨⟩ | ⟨⟨⟩, n⟩
          · obtain ⟨⟨_, hle⟩, hmem'⟩ :=
              hb.pos_entry_mem p (v.cast (Nat.sub_zero _).symm) ⟨tv, hp'⟩ e he
            have hv : v = vec := by
              rcases List.mem_cons.mp hmem0 with heq | hmem_tail
              · have hcast := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
                exact hcast.symm
              · obtain ⟨em, _, hem⟩ := List.mem_map.mp hmem_tail
                cases congrArg Subtype.val (congrArg Sigma.fst hem)
            subst hv
            refine ⟨hle, ?_⟩
            have hcast : (⟨e.node, codec.decode e.node
                ((v.extract e.off (e.off + codec.challengeSize e.node)).cast (by omega))⟩ :
                Sigma (challengeSpec plainRoles protocol)) =
                ⟨e.node, codec.decode e.node
                  (((v.cast (Nat.sub_zero _).symm).extract (e.off - 0)
                    (e.off - 0 + codec.challengeSize e.node)).cast (by omega))⟩ := by
              refine Sigma.ext rfl (heq_of_eq ?_)
              congr 1
            dsimp only [unpack]
            erw [hcast]
            exact hmem'
          · rcases List.mem_cons.mp hmem0 with heq | hmem_tail
            · cases congrArg Subtype.val (congrArg Sigma.fst heq)
            · obtain ⟨em, hem_mem, hem_eq⟩ := List.mem_map.mp hmem_tail
              have he_eq : em = ⟨⟨n, hq⟩, cast (hb.tail_challenge_type ⟨n, hq⟩).symm vec⟩ := by
                cases em with
                | mk eq ev =>
                    have h1 : eq = ⟨n, hq⟩ := Subtype.ext (eq_of_heq
                      (Sigma.mk.inj_iff.mp (Sum.inr.inj
                        (congrArg Subtype.val (congrArg Sigma.fst hem_eq)))).2)
                    cases h1
                    exact Sigma.ext rfl (eq_of_heq (Sigma.mk.inj_iff.mp hem_eq).2 ▸ HEq.rfl)
              cases he_eq
              exact hb.tail_entry_mem p (v.cast (Nat.sub_zero _).symm) ⟨tv, hp'⟩
                ⟨n, hq⟩ vec hem_mem e he }
  · have htot0 : r.totalLen = 0 := Nat.eq_zero_of_not_pos htot
    simp only [htot, ↓reduceIte]
    have hnil : r.entries = [] := by
      cases hes : r.entries with
      | nil => rfl
      | cons e _ =>
          have ⟨_, h2⟩ := hb.entry_bounds e (by rw [hes]; exact List.mem_cons_self)
          have := e.pos
          omega
    exact
      { pathEquiv := hb.pathEquiv
        unpackView := fun p tv => hb.unpackRun p (#v[].cast (by omega)) tv
        pathOps_eq := fun p => by
          have h := hb.pathOps_eq p
          simpa only [htot0, Nat.sub_zero, List.replicate_zero, List.nil_append] using h
        completeSponge_eq := fun p sponge => by
          have h := hb.completeRun_eq p sponge
          have hz : r.totalLen - 0 = 0 := by omega
          rw [squeeze_congr_len sponge hz.symm, squeeze_zero_eq] at h
          simpa only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using h
        posNodes_eq := fun p => by
          simpa only [hnil, List.map_nil, List.nil_append] using hb.posNodes_eq p
        challenge_type := hb.tail_challenge_type
        zero_entry_eq := fun p tv => hb.zero_entry_eq p (#v[].cast (by omega)) tv
        entry_mem_of_packed := fun p tv => hb.tail_entry_mem p (#v[].cast (by omega)) tv }

mutual

/-- Construct the structural bridge for `packData protocol codec`. -/
def packData_bridge :
    ∀ {protocol : ProtocolSpec} {codec : Codec protocol U},
      PackBridge U protocol codec (packData protocol codec)
  | .pure _, _ => by
      rw [packData.eq_def]
      dsimp only
      exact
        { pathEquiv := Equiv.refl _
          unpackView := fun _ v => v
          pathOps_eq := fun _ => rfl
          completeSponge_eq := fun ⟨⟩ _ => by
            dsimp only [Equiv.refl_apply]
            exact (LawfulFunctor.id_map _).symm
          posNodes_eq := fun _ => rfl
          challenge_type := fun q => q.val.elim
          zero_entry_eq := fun _ _ _ _ hmem => nomatch hmem
          entry_mem_of_packed := fun _ _ q => q.val.elim }
  | .liftBind (.message X) rest, codec => by
      let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
      by_cases hsz : codec.messageSize root = 0
      · cases hp : codec.parse root (#v[].cast hsz.symm) with
        | some m₀ =>
            have h := PackBridge.liftZeroMsg codec hsz m₀ hp
              (packData_bridge (protocol := rest m₀) (codec := codec.child m₀))
            rw [packData.eq_def]
            simpa only [root, hsz, ↓reduceDIte, hp] using h
        | none =>
            have h := PackBridge.mkMessage codec
              (fun m => packData (rest m) (codec.child m))
              (fun m => packData_bridge (protocol := rest m) (codec := codec.child m))
            rw [packData.eq_def]
            simpa only [root, hsz, ↓reduceDIte, hp] using h
      · have h := PackBridge.mkMessage codec
          (fun m => packData (rest m) (codec.child m))
          (fun m => packData_bridge (protocol := rest m) (codec := codec.child m))
        rw [packData.eq_def]
        simpa only [root, hsz, ↓reduceDIte] using h
  | .liftBind (.challenge Ch) rest, codec => by
      let len := codec.challengeSize ⟨.inl (), rfl⟩
      have hr := collectRun_bridge len (rest ()) (codec.child ())
      have hstep := RunBridge.consAt 0 codec
        (r := collectRun len (rest ()) (codec.child ()))
        (by simpa only [Nat.zero_add] using hr)
      have hdone := RunBridge.toPackedOrTail hstep
      rw [packData.eq_def]
      dsimp only [RunData.consChallenge, Nat.zero_add, len] at hdone ⊢
      by_cases hpos : 0 < codec.challengeSize ⟨.inl (), rfl⟩ <;>
        simpa only [hpos, ↓reduceDIte] using hdone

/-- Construct the structural bridge for `collectRun off protocol codec`. -/
def collectRun_bridge (off : Nat) :
    ∀ (protocol : ProtocolSpec) (codec : Codec protocol U),
      RunBridge U off protocol codec (collectRun off protocol codec)
  | .pure _, _ => by
      rw [collectRun.eq_def]
      dsimp only
      exact
        { off_le := le_rfl
          entry_bounds := fun _ h => nomatch h
          pathEquiv := Equiv.refl _
          unpackRun := fun _ _ tv => tv
          pathOps_eq := fun _ => by simp [Codec.pathOps]
          completeRun_eq := fun ⟨⟩ s => by
            have hz : 0 = off - off := (Nat.sub_self off).symm
            rw [squeeze_congr_len s hz, squeeze_zero_eq]
            dsimp only [Equiv.refl_apply]
            simp only [LawfulApplicative.map_pure, LawfulMonad.pure_bind, Prod.mk.eta,
              _root_.bind_pure]
          posNodes_eq := fun _ => by simp [pathNodes]
          tail_challenge_type := fun q => q.val.elim
          zero_entry_eq := fun _ _ _ _ _ hmem => nomatch hmem
          pos_entry_mem := fun _ _ _ _ h => nomatch h
          tail_entry_mem := fun _ _ _ q => q.val.elim }
  | .liftBind (.message X) rest, codec => by
      by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
      · cases hp : (codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) : Option X) with
        | some m₀ =>
            have hr := collectRun_bridge off (rest m₀) (codec.child m₀)
            have huniq := Codec.eq_of_messageSize_zero_parse_some codec hsz m₀ hp
            let r₀ := collectRun off (rest m₀) (codec.child m₀)
            let pe : FreeM.Path (FreeM.liftBind (P := PlainPoly) (.message X) rest) ≃
                Path r₀.tail.spec :=
              { toFun := fun p => hr.pathEquiv (cast (by rw [huniq p.1]) p.2)
                invFun := fun p' => ⟨m₀, hr.pathEquiv.symm p'⟩
                left_inv := fun ⟨m, p⟩ => by
                  have hm : m = m₀ := huniq m; cases hm
                  exact congrArg (Sigma.mk m₀) (hr.pathEquiv.symm_apply_apply p)
                right_inv := hr.pathEquiv.apply_symm_apply }
            rw [collectRun.eq_def]
            simp only [hsz, ↓reduceDIte, hp]
            exact
              { off_le := hr.off_le
                entry_bounds := fun e he => by
                  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
                  exact hr.entry_bounds e' he'
                pathEquiv := pe
                unpackRun := fun p v tv => zeroMsgUnpack huniq
                  (β := fun p₀ => TranscriptAt plainRoles r₀.tail.spec (hr.pathEquiv p₀))
                  (fun p₀ tv₀ => hr.unpackRun p₀ v tv₀) p tv
                pathOps_eq := fun ⟨m, p⟩ => by
                  have hm : m = m₀ := huniq m; cases hm
                  have hnil : (codec.encode ⟨.inl (), rfl⟩ m₀).toList = [] :=
                    List.eq_nil_of_length_eq_zero (by rw [Vector.length_toList]; exact hsz)
                  change List.replicate _ SpongeOp.read ++ _ =
                    (codec.encode ⟨.inl (), rfl⟩ m₀).toList.map SpongeOp.write ++ _
                  rw [hnil, List.map_nil, List.nil_append]
                  exact hr.pathOps_eq p
                completeRun_eq := fun ⟨m, p⟩ sponge => by
                  have hm : m = m₀ := huniq m; cases hm
                  have hnil : (codec.encode ⟨.inl (), rfl⟩ m₀).toList = [] :=
                    List.eq_nil_of_length_eq_zero (by rw [Vector.length_toList]; exact hsz)
                  change (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ m₀).toList >>= fun next =>
                    completeSponge (rest m₀) (codec.child m₀) p next >>= fun r =>
                      pure (TranscriptAt.prepend (a := .message X) (rest := rest) m₀ r.1, r.2)) = _
                  rw [hnil, _root_.DuplexSponge.absorb, LawfulMonad.pure_bind,
                    hr.completeRun_eq p sponge]
                  simp only [bind_assoc, LawfulMonad.pure_bind]
                  rfl
                posNodes_eq := fun ⟨m, p⟩ => by
                  have hm : m = m₀ := huniq m; cases hm
                  erw [posNodes_msg]
                  rw [hr.posNodes_eq p, List.map_append, List.map_flatMap]
                  simp only [List.map_map, Function.comp_def, PackedData.liftChild,
                    RunEntry.liftChild]
                  rfl
                tail_challenge_type := hr.tail_challenge_type
                zero_entry_eq := fun ⟨m, p⟩ v tv node val hmem hsz' => by
                  have hm : m = m₀ := huniq m; cases hm
                  have hmem' : ⟨node, val⟩ ∈
                    (TranscriptAt.prepend (a := .message X) (rest := rest) m₀
                      (hr.unpackRun p v tv)).1.challengeEntries := hmem
                  erw [challengeEntries_prepend_msg] at hmem'
                  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem'
                  cases heq
                  exact hr.zero_entry_eq p v tv e.1 e.2 he hsz'
                pos_entry_mem := fun ⟨m, p⟩ v tv e he => by
                  have hm : m = m₀ := huniq m; cases hm
                  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
                  obtain ⟨hle, hmem'⟩ := hr.pos_entry_mem p v tv e' he'
                  refine ⟨hle, ?_⟩
                  have h := List.mem_map_of_mem
                    (f := ChallengeNode.liftEntry (a := .message X) (roles := plainRoles)
                      (next := rest) m₀) hmem'
                  erw [← challengeEntries_prepend_msg (rest := rest) m₀ (hr.unpackRun p v tv)] at h
                  exact h
                tail_entry_mem := fun ⟨m, p⟩ v tv q vec hmem e he => by
                  have hm : m = m₀ := huniq m; cases hm
                  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
                  obtain ⟨hle, hmem'⟩ := hr.tail_entry_mem p v tv q vec hmem e' he'
                  refine ⟨hle, ?_⟩
                  have h := List.mem_map_of_mem
                    (f := ChallengeNode.liftEntry (a := .message X) (roles := plainRoles)
                      (next := rest) m₀) hmem'
                  erw [← challengeEntries_prepend_msg (rest := rest) m₀ (hr.unpackRun p v tv)] at h
                  exact h }
        | none =>
            rw [collectRun.eq_def]
            simpa only [hsz, ↓reduceDIte, hp] using
              RunBridge.stopMessage off codec
                (fun m => packData (rest m) (codec.child m))
                (fun m => packData_bridge (protocol := rest m) (codec := codec.child m))
      · rw [collectRun.eq_def]
        simpa only [hsz, ↓reduceDIte] using
          RunBridge.stopMessage off codec
            (fun m => packData (rest m) (codec.child m))
            (fun m => packData_bridge (protocol := rest m) (codec := codec.child m))
  | .liftBind (.challenge Ch) rest, codec => by
      have hr := collectRun_bridge (off + codec.challengeSize ⟨.inl (), rfl⟩)
        (rest ()) (codec.child ())
      rw [collectRun.eq_def]
      dsimp only
      by_cases hpos : 0 < codec.challengeSize ⟨.inl (), rfl⟩ <;>
        simpa only [hpos, ↓reduceDIte] using RunBridge.consAt off codec hr

end

/-! ## Public bridge accessors -/

/-- Equivalence between original paths and run-packed paths. -/
def packPathEquiv (protocol : ProtocolSpec) (codec : Codec protocol U) :
    Path protocol ≃ Path (packSpec protocol codec) :=
  (packData_bridge (protocol := protocol) (codec := codec)).pathEquiv

/-- Decode a run-packed verifier view back to the original protocol transcript. -/
def unpackView (protocol : ProtocolSpec) (codec : Codec protocol U) (path : Path protocol)
    (view : TranscriptAt plainRoles (packSpec protocol codec) (packPathEquiv protocol codec path)) :
    TranscriptAt plainRoles protocol path :=
  (packData_bridge (protocol := protocol) (codec := codec)).unpackView path view

/-- Run-packing preserves the exact unit-level sponge operation sequence of every path. -/
theorem packCodec_pathOps (protocol : ProtocolSpec) (codec : Codec protocol U)
    (path : Path protocol) :
    (packCodec protocol codec).pathOps (packPathEquiv protocol codec path) =
      codec.pathOps path := by
  dsimp only [packCodec, packPathEquiv]
  exact (packData_bridge (protocol := protocol) (codec := codec)).pathOps_eq path

/-- Completing a path on the original protocol equals completing its packed path and unpacking. -/
theorem completeSponge_eq_pack (protocol : ProtocolSpec) (codec : Codec protocol U)
    (path : Path protocol) (sponge : CanonicalDuplexSponge U) :
    completeSponge protocol codec path sponge =
      (fun r => (unpackView protocol codec path r.1, r.2)) <$>
        completeSponge (packSpec protocol codec) (packCodec protocol codec)
          (packPathEquiv protocol codec path) sponge := by
  dsimp only [packSpec, packCodec, packPathEquiv, unpackView]
  exact (packData_bridge (protocol := protocol) (codec := codec)).completeSponge_eq path sponge

/-- `completeFromStart` on the original protocol equals `completeFromStart` on `packSpec`,
mapped through `unpackView`. -/
theorem completeFromStart_eq_pack {StmtIn : Type} {δ : Nat}
    (protocol : ProtocolSpec) (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol) :
    completeFromStart protocol codec stmt salt path =
      (fun r => (unpackView protocol codec path r.1, r.2)) <$>
        completeFromStart (packSpec protocol codec) (packCodec protocol codec) stmt salt
          (packPathEquiv protocol codec path) := by
  unfold completeFromStart
  simp only [map_eq_pure_bind, bind_assoc]
  refine bind_congr fun sponge0 => bind_congr fun sponge => ?_
  rw [completeSponge_eq_pack]
  simp only [← liftComp_eq_liftM, map_eq_pure_bind, liftComp_bind, liftComp_pure]

/-- The positive-length challenge nodes on `path`, in chronological order, are the concatenation
of `packNodeEntries` along `pathNodes` of `packPathEquiv path`. -/
theorem packPath_posChallengeNodes (protocol : ProtocolSpec) (codec : Codec protocol U)
    (path : Path protocol) :
    (pathNodes protocol path).filter (fun n => decide (0 < codec.challengeSize n)) =
      (pathNodes (packSpec protocol codec) (packPathEquiv protocol codec path)).flatMap
        fun q => (packNodeEntries protocol codec q).map RunEntry.node := by
  dsimp only [packSpec, packNodeEntries, packPathEquiv]
  exact (packData_bridge (protocol := protocol) (codec := codec)).posNodes_eq path

/-- Every packed challenge node has challenge type `Vector U (packCodec.challengeSize q)`. -/
theorem packCodec_challenge_type (protocol : ProtocolSpec) (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    challengeSpec plainRoles (packSpec protocol codec) q =
      Vector U ((packCodec protocol codec).challengeSize q) :=
  (packData_bridge (protocol := protocol) (codec := codec)).challenge_type q

/-- Every zero-length challenge entry in an unpacked view equals `codec.decode node #v[]`. -/
theorem unpackView_zero_entry_eq (protocol : ProtocolSpec) (codec : Codec protocol U)
    (path : Path protocol)
    (view : TranscriptAt plainRoles (packSpec protocol codec) (packPathEquiv protocol codec path))
    (node : ChallengeNode plainRoles protocol) (val : challengeSpec plainRoles protocol node)
    (hmem : ⟨node, val⟩ ∈ (unpackView protocol codec path view).1.challengeEntries)
    (hsz : codec.challengeSize node = 0) :
    val = codec.decode node (#v[].cast hsz.symm) := by
  dsimp only [packSpec, packPathEquiv, unpackView] at view hmem ⊢
  exact (packData_bridge (protocol := protocol) (codec := codec)).zero_entry_eq
    path view node val hmem hsz

/-- Every entry sliced from a packed challenge vector appears decoded in the unpacked view. -/
theorem unpackView_entry_mem (protocol : ProtocolSpec) (codec : Codec protocol U)
    (path : Path protocol)
    (view : TranscriptAt plainRoles (packSpec protocol codec) (packPathEquiv protocol codec path))
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (vec : Vector U ((packCodec protocol codec).challengeSize q))
    (hmem : ⟨q, cast (packCodec_challenge_type protocol codec q).symm vec⟩ ∈
      view.1.challengeEntries)
    (e : RunEntry codec) (he : e ∈ packNodeEntries protocol codec q) :
    ∃ (hle : e.off + codec.challengeSize e.node ≤ (packCodec protocol codec).challengeSize q),
      (⟨e.node, codec.decode e.node
        ((vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by omega))⟩ :
        Sigma (challengeSpec plainRoles protocol)) ∈
        (unpackView protocol codec path view).1.challengeEntries := by
  dsimp only [packSpec, packCodec, packNodeEntries, packPathEquiv, unpackView] at *
  exact (packData_bridge (protocol := protocol) (codec := codec)).entry_mem_of_packed
    path view q vec hmem e he

/-! ## Packed verifier and adversary wrappers -/

/-- Pull an original verifier back to `packSpec` by unpacking the reconstructed transcript. -/
def packVerifier {ι StmtIn StmtOut : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} (codec : Codec protocol U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) :
    Interactive.Verifier ambient (packSpec protocol codec) StmtIn StmtOut where
  verify stmt tr :=
    let path := (packPathEquiv protocol codec).symm tr.path
    let view : TranscriptAt plainRoles (packSpec protocol codec)
        (packPathEquiv protocol codec path) :=
      ⟨tr, (Equiv.apply_symm_apply _ tr.path).symm⟩
    V.verify stmt (unpackView protocol codec path view).1

/-- Transport a DSFS adversary's proof path to `packSpec`, making identical oracle queries. -/
def packAdversary {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat}
    {protocol : ProtocolSpec} (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ (packSpec protocol codec)))
      (fun tr => ProverOut ⟨(tr.1.1, (packPathEquiv protocol codec).symm tr.1.2), tr.2⟩) where
  State := (stmt : StmtIn) × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩
  choose := do
    let r ← adv.nargProgram
    pure (r.1, ⟨r.1, r.2⟩)
  prover _ state := do
    let proof' : Proof U δ (packSpec protocol codec) :=
      (state.2.1.1, packPathEquiv protocol codec state.2.1.2)
    have heq : (packPathEquiv protocol codec).symm proof'.2 = state.2.1.2 :=
      Equiv.symm_apply_apply _ _
    pure ⟨proof', pure (cast (by simp [proof', heq]) state.2.2)⟩

/-- `packAdversary` issues the same public queries as `adv`. -/
theorem packAdversary_nargProgram {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat}
    {protocol : ProtocolSpec} (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    (packAdversary codec adv).nargProgram =
      (fun r => (r.1, ⟨(r.2.1.1, packPathEquiv protocol codec r.2.1.2),
        cast (by simp [Equiv.symm_apply_apply]) r.2.2⟩)) <$> adv.nargProgram := by
  simp only [AdaptiveProver.nargProgram, packAdversary, owner_plain_message,
    bind_assoc, LawfulMonad.pure_bind, map_eq_pure_bind]

/-- `packAdversary` preserves any query budget predicate on `adv.nargProgram`. -/
theorem packAdversary_isQueryBoundP {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat}
    {protocol : ProtocolSpec} (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (count : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain → Prop)
    [DecidablePred count] {Q : Nat} (hQ : adv.nargProgram.IsQueryBoundP count Q) :
    (packAdversary codec adv).nargProgram.IsQueryBoundP count Q := by
  rw [packAdversary_nargProgram, isQueryBoundP_map_iff]
  exact hQ

end BuildBridge

end Interactive.DuplexSponge
