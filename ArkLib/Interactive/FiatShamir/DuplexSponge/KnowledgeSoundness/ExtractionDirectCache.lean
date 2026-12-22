/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierCoupling

/-!
# The word keys of the DSFS verifier

The DSFS verifier evaluates the sponge along the proof path. In the word game, the simulator
programs the blocks it squeezes from the cached challenge words. This file provides the
ingredients for showing that, outside a collision, the verifier's sponge evaluation reads
challenge words only at the *path keys*: the statement, the salt, and a challenge node of the
proof path.

* `Codec.pathOps`, `pathNodes`: the unit-level operations of the verifier's sponge run on a path,
  and the challenge nodes of a path.
* `Codec.exists_pathNode_of_mem_calls`: outside a collision, a squeeze key whose honest input is
  a permutation call of the verifier's run is a key of a challenge node of the path.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type}

/-! ## Paths of a protocol -/

/-- The unit-level operations of the verifier's sponge run on a path: write the encoded
messages and squeeze the challenges. -/
def Codec.pathOps : {protocol : ProtocolSpec} → Codec protocol U →
    Path protocol → List (SpongeOp U)
  | .pure _, _, _ => []
  | .liftBind (.message _) _, codec, ⟨move, path⟩ =>
      (codec.encode ⟨.inl (), rfl⟩ move).toList.map .write ++
        Codec.pathOps (codec.child move) path
  | .liftBind (.challenge _) _, codec, ⟨⟨⟩, path⟩ =>
      List.replicate (codec.challengeSize ⟨.inl (), rfl⟩) .read ++
        Codec.pathOps (codec.child ()) path

/-- The challenge nodes on a path of a protocol, in chronological order. -/
def pathNodes : (protocol : ProtocolSpec) → Path protocol →
    List (ChallengeNode plainRoles protocol)
  | .pure _, _ => []
  | .liftBind (.message _) rest, ⟨move, path⟩ =>
      (pathNodes (rest move) path).map (ChallengeNode.child (roles := plainRoles) move)
  | .liftBind (.challenge _) rest, ⟨⟨⟩, path⟩ =>
      ⟨.inl (), rfl⟩ :: (pathNodes (rest ()) path).map
        (ChallengeNode.child (roles := plainRoles) (next := rest) ())

namespace Codec

end Codec

/-- A completion that succeeds draws at every challenge node of the path. -/
theorem isSome_of_completeWith_eq_some :
    ∀ (protocol : ProtocolSpec) (path : Path protocol)
      (draw : (q : ChallengeNode plainRoles protocol) →
        Option (challengeSpec plainRoles protocol q))
      {view : TranscriptAt plainRoles protocol path},
      completeWith protocol path draw = some view →
        ∀ q ∈ pathNodes protocol path, (draw q).isSome
  | .pure _, _, _, _, _, q, hq => by simp [pathNodes] at hq
  | .liftBind (.message X) rest, ⟨move, path⟩, draw, _, h, q, hq => by
      obtain ⟨tail', htail, -⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact isSome_of_completeWith_eq_some (rest move) path
        (childDraw plainRoles (.message X) rest draw move) htail q' hq'
  | .liftBind (.challenge C) rest, ⟨⟨⟩, path⟩, draw, _, h, q, hq => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail', htail, -⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Option.isSome_iff_exists.mpr ⟨x, hx⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact isSome_of_completeWith_eq_some (rest ()) path
          (childDraw plainRoles (.challenge C) rest draw ()) htail q' hq'

/-- A completion depends only on the draws at the challenge nodes of the path. -/
theorem completeWith_congr_pathNodes {m : Type → Type} [Monad m] :
    ∀ (protocol : ProtocolSpec) (path : Path protocol)
      (draw draw' : (q : ChallengeNode plainRoles protocol) →
        m (challengeSpec plainRoles protocol q)),
      (∀ q ∈ pathNodes protocol path, draw q = draw' q) →
        completeWith protocol path draw = completeWith protocol path draw'
  | .pure _, _, _, _, _ => rfl
  | .liftBind (.message X) rest, ⟨move, path⟩, draw, draw', h => by
      change TranscriptAt.prepend (a := .message X) (rest := rest) move <$>
          completeWith (rest move) path (childDraw plainRoles (.message X) rest draw move) =
        TranscriptAt.prepend (a := .message X) (rest := rest) move <$>
          completeWith (rest move) path (childDraw plainRoles (.message X) rest draw' move)
      rw [completeWith_congr_pathNodes (rest move) path
        (childDraw plainRoles (.message X) rest draw move)
        (childDraw plainRoles (.message X) rest draw' move)
        fun q hq => h _ (List.mem_map_of_mem hq)]
  | .liftBind (.challenge C) rest, ⟨⟨⟩, path⟩, draw, draw', h => by
      change rootDraw plainRoles (.challenge C) rest draw rfl >>= _ =
        rootDraw plainRoles (.challenge C) rest draw' rfl >>= _
      rw [show rootDraw plainRoles (.challenge C) rest draw rfl =
          rootDraw plainRoles (.challenge C) rest draw' rfl from
        h _ (List.mem_cons_self ..),
        completeWith_congr_pathNodes (rest ()) path
          (childDraw plainRoles (.challenge C) rest draw ())
          (childDraw plainRoles (.challenge C) rest draw' ())
          fun q hq => h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))]

/-! ## Permutation calls of a run -/

section Calls

variable [SpongeSize U] [SpongeUnit U]

/-- One operation calls the permutation at most once, on the current state. -/
private theorem spongeOpStep_made {impl : PartialSpongePermutation U}
    {sponge next : CanonicalDuplexSponge U} {op : SpongeOp U} {made : List (CanonicalSpongeState U)}
    (h : spongeOpStep impl sponge op = some (made, next)) :
    made = [] ∨ made = [sponge.state] := by
  cases op with
  | write unit =>
    simp only [DuplexSponge.spongeOpStep] at h
    split_ifs at h
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      cases he; exact Or.inr rfl
    · cases h; exact Or.inl rfl
  | read =>
    simp only [DuplexSponge.spongeOpStep] at h
    split_ifs at h
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      cases he; exact Or.inr rfl
    · cases h; exact Or.inl rfl
  | permute =>
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he; exact Or.inr rfl

omit [SpongeUnit U] in
/-- Splitting a list at an element whose suffix is nonempty moves the element into the prefix. -/
private theorem eq_append_cons_of_append_singleton {α : Type} {rest after before : List α}
    {x y : α} (h : rest ++ [y] = after ++ x :: before) :
    (before = [] ∧ x = y ∧ rest = after) ∨
      ∃ before', before = before' ++ [y] ∧ rest = after ++ x :: before' := by
  rcases List.eq_nil_or_concat before with rfl | ⟨before', z, rfl⟩
  · obtain ⟨hrest, hy⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at hy
    exact Or.inl ⟨rfl, hy.symm, hrest⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    obtain ⟨hrest, hz⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at hz
    exact Or.inr ⟨before', by rw [List.concat_eq_append, hz], hrest⟩

/-- Squeezing from a squeeze cursor below the rate boundary makes no call. -/
private theorem runSpongeOps_reads_of_le (impl : PartialSpongePermutation U) :
    ∀ (count : Nat) {sponge final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      (sponge.squeezePos : ℕ) + count ≤ SpongeSize.R U →
        runSpongeOps impl sponge (List.replicate count .read) = some (made, final) →
          made = [] ∧ final.state = sponge.state ∧
            (final.squeezePos : ℕ) = sponge.squeezePos + count
  | 0, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | count + 1, sponge, _, _, hle, h => by
      obtain ⟨stepMade, next, restMade, hstep, hrun, rfl⟩ := runSpongeOps_cons_eq_some h
      simp only [DuplexSponge.spongeOpStep] at hstep
      split_ifs at hstep with hsqueeze
      · omega
      · cases hstep
        have hlt : sponge.squeezePos < Fin.last _ := by
          rw [Fin.lt_def, Fin.val_last]; omega
        have hval : ((sponge.squeezePos + 1 : Fin (SpongeSize.R U + 1)) : ℕ) =
            sponge.squeezePos + 1 := Fin.val_add_one_of_lt hlt
        obtain ⟨hmade, hstate, hpos⟩ := runSpongeOps_reads_of_le impl count
          (sponge := ⟨sponge.state, 0, sponge.squeezePos + 1⟩) (by simp only [hval]; omega) hrun
        refine ⟨by simp [hmade], hstate, ?_⟩
        rw [hpos]
        simp only [hval]
        omega

/-- Squeezing a rate block from a full squeeze cursor makes one call, on the current state, and
ends with a full squeeze cursor. -/
private theorem runSpongeOps_reads_rate (impl : PartialSpongePermutation U)
    {sponge final : CanonicalDuplexSponge U} {made : List (CanonicalSpongeState U)}
    (hsqueeze : sponge.squeezePos = Fin.last _)
    (h : runSpongeOps impl sponge (List.replicate (SpongeSize.R U) .read) = some (made, final)) :
    impl sponge.state = some final.state ∧ made = [sponge.state] ∧
      final.squeezePos = Fin.last _ := by
  obtain ⟨count, hcount⟩ : ∃ count, SpongeSize.R U = count + 1 :=
    ⟨SpongeSize.R U - 1, by have := SpongeSize.R_pos U; omega⟩
  rw [hcount, List.replicate_succ] at h
  obtain ⟨stepMade, next, restMade, hstep, hrun, rfl⟩ := runSpongeOps_cons_eq_some h
  simp only [DuplexSponge.spongeOpStep, hsqueeze, Fin.val_last, ite_true] at hstep
  obtain ⟨output, houtput, he⟩ := Option.map_eq_some_iff.mp hstep
  cases he
  have hone : ((0 + 1 : Fin (SpongeSize.R U + 1)) : ℕ) = 1 := by
    rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def])]; rfl
  obtain ⟨hmade, hstate, hpos⟩ := runSpongeOps_reads_of_le impl count
    (sponge := ⟨output, 0, 0 + 1⟩)
    (by simp only [hone]; omega) hrun
  refine ⟨by rw [hstate]; exact houtput, by simp [hmade], Fin.ext ?_⟩
  rw [hpos, Fin.val_last]
  simp only [hone]
  omega

/-- From a full squeeze cursor, the call of a challenge's `block`-th rate block is the final
state of `block` raw permutation calls on the same state. -/
private theorem runSpongeOps_reads_permutes (impl : PartialSpongePermutation U) :
    ∀ (block size : Nat) {sponge sponge' final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      sponge.squeezePos = Fin.last _ → sponge'.state = sponge.state →
        block * SpongeSize.R U < size →
          runSpongeOps impl sponge (List.replicate size .read) = some (made, final) →
            ∃ calls reached before, runSpongeOps impl sponge' (List.replicate block .permute) =
              some (calls, reached) ∧ made = before ++ reached.state :: calls
  | 0, size, sponge, sponge', _, _, hsqueeze, hstate, hsize, h => by
      obtain ⟨count, rfl⟩ : ∃ count, size = count + 1 := ⟨size - 1, by omega⟩
      rw [List.replicate_succ] at h
      obtain ⟨stepMade, next, restMade, hstep, -, rfl⟩ := runSpongeOps_cons_eq_some h
      simp only [DuplexSponge.spongeOpStep, hsqueeze, Fin.val_last, ite_true] at hstep
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hstep
      cases he
      exact ⟨[], sponge', restMade, rfl, by rw [hstate]⟩
  | block + 1, size, sponge, sponge', _, _, hsqueeze, hstate, hsize, h => by
      have hR : SpongeSize.R U ≤ size := by
        have : (block + 1) * SpongeSize.R U = block * SpongeSize.R U + SpongeSize.R U :=
          Nat.succ_mul _ _
        omega
      rw [show size = SpongeSize.R U + (size - SpongeSize.R U) by omega, List.replicate_add] at h
      obtain ⟨blockMade, mid, restMade, hblock, hrest, rfl⟩ := runSpongeOps_append_eq_some h
      obtain ⟨houtput, rfl, hmid⟩ := runSpongeOps_reads_rate impl hsqueeze hblock
      obtain ⟨calls, reached, before, hcalls, hmade⟩ := runSpongeOps_reads_permutes impl block
        (size - SpongeSize.R U)
        (sponge' := ⟨mid.state, sponge'.absorbPos, sponge'.squeezePos⟩)
        hmid rfl (by
          have : (block + 1) * SpongeSize.R U = block * SpongeSize.R U + SpongeSize.R U :=
            Nat.succ_mul _ _
          omega) hrest
      refine ⟨calls ++ [sponge'.state], reached, before, ?_, by rw [hmade, hstate]; simp⟩
      rw [List.replicate_succ]
      change (spongeOpStep impl sponge' .permute).bind (fun step =>
        (runSpongeOps impl step.2 (List.replicate block .permute)).map fun rest =>
          (rest.1 ++ step.1, rest.2)) = _
      simp only [DuplexSponge.spongeOpStep]
      rw [hstate, houtput, Option.map_some, Option.bind_some]
      simp only [hcalls, Option.map_some]

variable [DecidableEq StmtIn] [DecidableEq U]

/-- Every permutation call of a run against a table extends the honest chain of the run's start
by the calls before it. -/
private theorem HonestSpongeChain.of_mem_runSpongeOps {table : SpongeTable StmtIn U}
    {stmt : StmtIn} :
    ∀ (ops : List (SpongeOp U)) {calls made : List (CanonicalSpongeState U)}
      {sponge final : CanonicalDuplexSponge U},
      HonestSpongeChain table stmt calls sponge.state.capacitySegment →
        DuplexSponge.runSpongeOps table.partialPermutation sponge ops = some (made, final) →
          ∀ after x before, made = after ++ x :: before →
            HonestSpongeChain table stmt (before ++ calls) x.capacitySegment
  | [], _, _, _, _, _, hrun, after, x, before, hmade => by
      cases hrun
      simp at hmade
  | op :: ops, calls, _, sponge, _, hchain, hrun, after, x, before, hmade => by
      obtain ⟨stepMade, next, restMade, hstep, hrest, rfl⟩ := runSpongeOps_cons_eq_some hrun
      have hnext := hchain.spongeOpStep op hstep
      rcases spongeOpStep_made hstep with rfl | rfl
      · rw [List.append_nil] at hmade
        exact HonestSpongeChain.of_mem_runSpongeOps ops hnext hrest after x before hmade
      · rcases eq_append_cons_of_append_singleton hmade with
          ⟨rfl, rfl, -⟩ | ⟨before', rfl, hrestMade⟩
        · exact hchain
        · rw [List.append_assoc]
          exact HonestSpongeChain.of_mem_runSpongeOps ops hnext hrest after x before' hrestMade

end Calls

/-! ## Path keys of the verifier's calls -/

section PathKeys

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- Lockstep structural induction along `protocol`: if a challenge key's permutation calls occur
as a suffix ending at a recorded call of a path run, the key's node lies on the path. -/
private theorem Codec.lockstep_pathOps_mem (impl : PartialSpongePermutation U) :
    ∀ {protocol : ProtocolSpec} (codec : Codec protocol U) (path : Path protocol)
      (node : ChallengeNode plainRoles protocol) (block : Nat)
      {first second final₁ final₂ : CanonicalDuplexSponge U}
      {pathMade nodeMade after : List (CanonicalSpongeState U)},
      PendingAgree first second →
      runSpongeOps impl first (codec.pathOps path) = some (pathMade, final₁) →
      runSpongeOps impl second (codec.opsToChallenge node ++ List.replicate block .permute) =
        some (nodeMade, final₂) →
      pathMade = after ++ final₂.state :: nodeMade →
      node ∈ pathNodes protocol path
  | .pure _, _, _, node, _, _, _, _, _, _, _, _, _, _, _, _ => node.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl (), h⟩, _, _, _, _, _, _, _, _, _, _, _, _ => nomatch h
  | .liftBind (.message _) _, codec, ⟨m₁, p₁⟩, ⟨.inr ⟨m₂, n₂⟩, h₂⟩, block,
      first, second, _, _, _, _, _, hagree, hpath, hnode, hsplit => by
      simp only [Codec.pathOps, Codec.opsToChallenge, List.append_assoc] at hpath hnode
      obtain ⟨wMade₁, mid₁, tMade₁, hw₁, hr₁, hm₁⟩ := runSpongeOps_append_eq_some hpath
      obtain ⟨wMade₂, mid₂, tMade₂, hw₂, hr₂, hm₂⟩ := runSpongeOps_append_eq_some hnode
      have hshape : ((codec.encode ⟨.inl (), rfl⟩ m₁).toList.map SpongeOp.write).map
          SpongeOp.shape =
          ((codec.encode ⟨.inl (), rfl⟩ m₂).toList.map SpongeOp.write).map SpongeOp.shape := by
        simp only [SpongeOp.map_shape_write, Vector.length_toList]
      obtain ⟨hwLen, -, -⟩ := runSpongeOps_cursors impl _ _ hagree.absorbPos hagree.squeezePos
        hshape hw₁ hw₂
      rw [hm₁, hm₂, ← List.cons_append, ← List.append_assoc] at hsplit
      obtain ⟨htSplit, hwEq⟩ := List.append_inj' hsplit hwLen
      subst hwEq
      obtain ⟨hunits, hmid⟩ := runSpongeOps_write_eq_of_suffix impl
        (codec.encode ⟨.inl (), rfl⟩ m₁).toList (codec.encode ⟨.inl (), rfl⟩ m₂).toList
        hagree (by simp) hw₁ hw₂ hr₁ hr₂ (head?_reverse_append_of_split htSplit)
      have hm : m₁ = m₂ := codec.encode_injective ⟨.inl (), rfl⟩ (Vector.toList_inj.mp hunits)
      subst hm
      have hmem := Codec.lockstep_pathOps_mem impl (codec.child m₁) p₁ ⟨n₂, h₂⟩ block hmid
        hr₁ hr₂ htSplit
      exact List.mem_map_of_mem hmem
  | .liftBind (.challenge _) _, _, ⟨⟨⟩, _⟩, ⟨.inl (), _⟩, _, _, _, _, _, _, _, _, _, _, _, _ =>
      List.mem_cons_self ..
  | .liftBind (.challenge _) _, codec, ⟨⟨⟩, p₁⟩, ⟨.inr ⟨⟨⟩, n₂⟩, h₂⟩, block,
      _, _, _, _, _, _, _, hagree, hpath, hnode, hsplit => by
      simp only [Codec.pathOps, Codec.opsToChallenge, List.append_assoc] at hpath hnode
      obtain ⟨rMade₁, mid₁, tMade₁, hr₁, hrest₁, hm₁⟩ := runSpongeOps_append_eq_some hpath
      obtain ⟨rMade₂, mid₂, tMade₂, hr₂, hrest₂, hm₂⟩ := runSpongeOps_append_eq_some hnode
      obtain ⟨hrLen, -, -⟩ := runSpongeOps_cursors impl _ _ hagree.absorbPos hagree.squeezePos
        rfl hr₁ hr₂
      rw [hm₁, hm₂, ← List.cons_append, ← List.append_assoc] at hsplit
      obtain ⟨htSplit, hrEq⟩ := List.append_inj' hsplit hrLen
      subst hrEq
      have hmid := runSpongeOps_pendingAgree impl _ _ hagree rfl hr₁ hr₂
      have hmem := Codec.lockstep_pathOps_mem impl (codec.child ()) p₁ ⟨n₂, h₂⟩ block hmid
        hrest₁ hrest₂ htSplit
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)

/-- Outside a collision, a squeeze key whose honest input is a permutation call of the verifier's
run on a path is the key of a challenge node of the path, with the run's statement and salt. -/
theorem Codec.exists_pathNode_of_mem_calls {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U) {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {stmt : StmtIn} {salt : Vector U δ} {path : Path protocol}
    {capacity : Vector U (SpongeSize.C U)} {made : List (CanonicalSpongeState U)}
    {final : CanonicalDuplexSponge U}
    (hcap : table.hashLookup stmt = some capacity)
    (hrun : runSpongeOps table.partialPermutation (startSponge capacity)
      (salt.toList.map .write ++ codec.pathOps path) = some (made, final))
    {key : SqueezeKey StmtIn U δ protocol} {x : CanonicalSpongeState U}
    (hx : x ∈ made)
    (hkey : honestSqueezeInput codec table key = some x) :
    ∃ node ∈ pathNodes protocol path, key.wordKey = (stmt, salt, node) := by
  obtain ⟨after, before, hmade⟩ := List.append_of_mem hx
  have hstart : ∀ c : Vector U (SpongeSize.C U), (startSponge c).state.capacitySegment = c :=
    fun c => CanonicalSpongeState.capacitySegment_startState c (SpongeSize.R_plus_C_eq_N U)
  obtain ⟨-, capK, callsK, finalK, hcapK, hrunK, hfinalK⟩ :=
    (Codec.honestSqueezeInput_eq_some_iff codec table key x).mp hkey
  have hchainK : HonestSpongeChain table key.stmt (callsK ++ []) x.capacitySegment := by
    rw [← hfinalK]
    exact HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hcapK) hrunK
  have hchainX : HonestSpongeChain table stmt (before ++ []) x.capacitySegment :=
    HonestSpongeChain.of_mem_runSpongeOps _ (by rw [hstart]; exact .start hcap) hrun after x
      before hmade
  obtain ⟨hstmt, hcalls⟩ := HonestSpongeChain.unique hcf hchainK hchainX
  simp only [List.append_nil] at hcalls
  subst hstmt
  rw [hcap, Option.some.injEq] at hcapK
  subst capK
  obtain ⟨saltMade, mid, pathMade, hsalt, hpath, hm⟩ := runSpongeOps_append_eq_some hrun
  unfold Codec.opsToKey at hrunK
  rw [List.append_assoc] at hrunK
  obtain ⟨saltMadeK, midK, nodeMadeK, hsaltK, hnodeK, hmK⟩ := runSpongeOps_append_eq_some hrunK
  have hshape : (salt.toList.map SpongeOp.write).map SpongeOp.shape =
      (key.salt.toList.map SpongeOp.write).map SpongeOp.shape := by
    simp only [SpongeOp.map_shape_write, Vector.length_toList]
  obtain ⟨hsLen, -, -⟩ := runSpongeOps_cursors table.partialPermutation _ _ rfl rfl hshape
    hsalt hsaltK
  have hsplit : pathMade ++ saltMade = (after ++ finalK.state :: nodeMadeK) ++ saltMadeK := by
    rw [← hm, hmade, ← hcalls, hmK, hfinalK]
    simp
  obtain ⟨hpathSplit, hsEq⟩ := List.append_inj' hsplit hsLen
  subst hsEq
  obtain ⟨hsalts, hmid⟩ := runSpongeOps_write_eq_of_suffix table.partialPermutation
    salt.toList key.salt.toList (PendingAgree.of_eq rfl) (by simp)
    hsalt hsaltK hpath hnodeK (head?_reverse_append_of_split hpathSplit)
  have hsaltEq : salt = key.salt := Vector.toList_inj.mp hsalts
  have hmem := Codec.lockstep_pathOps_mem table.partialPermutation codec path key.node key.block
    hmid hpath hnodeK hpathSplit
  exact ⟨key.node, hmem, by rw [hsaltEq]; rfl⟩

end PathKeys

end Interactive.DuplexSponge
