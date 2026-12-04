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

* `StaticCodec.pathOps`, `StaticProtocol.pathNodes`: the unit-level operations of the verifier's
  sponge run on a path, and the challenge nodes of a path.
* `StaticCodec.exists_pathNode_of_mem_calls`: outside a collision, a squeeze key whose honest
  input is a permutation call of the verifier's run is a key of a challenge node of the path.
* `simulatorRun_programmed`: outside a collision, every entry that a simulator run newly
  programs has an honest input among any inputs at which the replay of the run against the final
  table, restricted to those inputs, still succeeds.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type}

/-! ## Paths of a static protocol -/

namespace StaticCodec

/-- The unit-level operations of the verifier's sponge run on a path: write the encoded
messages and squeeze the challenges. -/
def pathOps : (schedule : StaticProtocol) → StaticCodec U schedule →
    Path schedule.toProtocol → List (SpongeOp U)
  | .done, .done, _ => []
  | .message _ tail, .message _ encode _ next, ⟨move, path⟩ =>
      (encode move).toList.map .write ++ pathOps tail next path
  | .challenge _ tail, .challenge size _ _ next, ⟨⟨⟩, path⟩ =>
      List.replicate size .read ++ pathOps tail next path

end StaticCodec

/-- The challenge nodes on a path of a static protocol. -/
def StaticProtocol.pathNodes : (schedule : StaticProtocol) → Path schedule.toProtocol →
    List (ChallengeNode plainRoles schedule.toProtocol)
  | .done, _ => []
  | .message _ tail, ⟨move, path⟩ =>
      (tail.pathNodes path).map (ChallengeNode.child (roles := plainRoles) move)
  | .challenge C tail, ⟨⟨⟩, path⟩ =>
      ⟨.inl (), rfl⟩ :: (tail.pathNodes path).map (ChallengeNode.child (roles := plainRoles)
        (a := PlainPos.challenge C) (next := fun _ => tail.toProtocol) ())

namespace StaticCodec

/-- Challenge nodes at the same position have the same encoded size. -/
private theorem challengeSize_eq_of_challengePosition_eq :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule)
      (node₁ node₂ : ChallengeNode plainRoles schedule.toProtocol),
      schedule.challengePosition node₁ = schedule.challengePosition node₂ →
        (toCodec schedule sc).challengeSize node₁ = (toCodec schedule sc).challengeSize node₂
  | .done, .done, node, _, _ => node.val.elim
  | .message _ _, .message _ _ _ _, ⟨.inl (), h⟩, _, _ => nomatch h
  | .message _ _, .message _ _ _ _, _, ⟨.inl (), h⟩, _ => nomatch h
  | .message _ tail, .message _ _ _ next, ⟨.inr ⟨_, node₁⟩, h₁⟩, ⟨.inr ⟨_, node₂⟩, h₂⟩,
      hposition =>
      challengeSize_eq_of_challengePosition_eq tail next ⟨node₁, h₁⟩ ⟨node₂, h₂⟩ hposition
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩, ⟨.inl (), _⟩, _ => rfl
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩, ⟨.inr ⟨⟨⟩, _⟩, _⟩, hposition =>
      absurd hposition.symm (Fin.succ_ne_zero _)
  | .challenge _ _, .challenge _ _ _ _, ⟨.inr ⟨⟨⟩, _⟩, _⟩, ⟨.inl (), _⟩, hposition =>
      absurd hposition (Fin.succ_ne_zero _)
  | .challenge _ tail, .challenge _ _ _ next, ⟨.inr ⟨⟨⟩, node₁⟩, h₁⟩, ⟨.inr ⟨⟨⟩, node₂⟩, h₂⟩,
      hposition =>
      challengeSize_eq_of_challengePosition_eq tail next ⟨node₁, h₁⟩ ⟨node₂, h₂⟩
        (Fin.succ_injective _ hposition)

/-- Every challenge position of a static protocol is reached on every path: the path's node at
the position of `node` is on the path, and the path's operations run through it and its squeeze. -/
private theorem exists_pathNode_split :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule) (path : Path schedule.toProtocol)
      (node : ChallengeNode plainRoles schedule.toProtocol),
      ∃ node' ∈ schedule.pathNodes path,
        schedule.challengePosition node' = schedule.challengePosition node ∧
        ∃ rest, pathOps schedule sc path = opsToChallenge schedule sc node' ++
          (List.replicate ((toCodec schedule sc).challengeSize node') .read ++ rest)
  | .done, .done, _, node => node.val.elim
  | .message _ _, .message _ _ _ _, _, ⟨.inl (), h⟩ => nomatch h
  | .message _ tail, .message _ encode _ next, ⟨move, path⟩, ⟨.inr ⟨_, node⟩, h⟩ => by
      obtain ⟨node', hmem, hposition, rest, hops⟩ := exists_pathNode_split tail next path ⟨node, h⟩
      refine ⟨ChallengeNode.child (roles := plainRoles) move node', List.mem_map_of_mem hmem,
        hposition, rest, ?_⟩
      change (encode move).toList.map .write ++ pathOps tail next path =
        ((encode move).toList.map .write ++ opsToChallenge tail next node') ++
          (List.replicate ((toCodec tail next).challengeSize node') .read ++ rest)
      rw [hops, List.append_assoc]
  | .challenge _ tail, .challenge size _ _ next, ⟨⟨⟩, path⟩, ⟨.inl (), _⟩ =>
      ⟨⟨.inl (), rfl⟩, List.mem_cons_self .., rfl, pathOps tail next path, rfl⟩
  | .challenge C tail, .challenge size _ _ next, ⟨⟨⟩, path⟩, ⟨.inr ⟨⟨⟩, node⟩, h⟩ => by
      obtain ⟨node', hmem, hposition, rest, hops⟩ := exists_pathNode_split tail next path ⟨node, h⟩
      refine ⟨ChallengeNode.child (roles := plainRoles) (a := PlainPos.challenge C)
        (next := fun _ => tail.toProtocol) () node',
        List.mem_cons_of_mem _ (List.mem_map_of_mem hmem), congrArg Fin.succ hposition, rest, ?_⟩
      change List.replicate size .read ++ pathOps tail next path =
        (List.replicate size .read ++ opsToChallenge tail next node') ++
          (List.replicate ((toCodec tail next).challengeSize node') .read ++ rest)
      rw [hops, List.append_assoc]

/-- The operations of a path run through each challenge node of the path and its squeeze. -/
theorem exists_pathOps_split_of_mem :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule) (path : Path schedule.toProtocol)
      (node : ChallengeNode plainRoles schedule.toProtocol), node ∈ schedule.pathNodes path →
        ∃ rest, pathOps schedule sc path = opsToChallenge schedule sc node ++
          (List.replicate ((toCodec schedule sc).challengeSize node) .read ++ rest)
  | .done, .done, _, _, h => by simp [StaticProtocol.pathNodes] at h
  | .message _ tail, .message _ encode _ next, ⟨move, path⟩, _, h => by
      obtain ⟨node, hmem, rfl⟩ := List.mem_map.mp h
      obtain ⟨rest, hops⟩ := exists_pathOps_split_of_mem tail next path node hmem
      refine ⟨rest, ?_⟩
      change (encode move).toList.map .write ++ pathOps tail next path =
        ((encode move).toList.map .write ++ opsToChallenge tail next node) ++
          (List.replicate ((toCodec tail next).challengeSize node) .read ++ rest)
      rw [hops, List.append_assoc]
  | .challenge C tail, .challenge size _ _ next, ⟨⟨⟩, path⟩, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨pathOps tail next path, rfl⟩
      · obtain ⟨node, hmem, rfl⟩ := List.mem_map.mp h
        obtain ⟨rest, hops⟩ := exists_pathOps_split_of_mem tail next path node hmem
        refine ⟨rest, ?_⟩
        change List.replicate size .read ++ pathOps tail next path =
          (List.replicate size .read ++ opsToChallenge tail next node) ++
            (List.replicate ((toCodec tail next).challengeSize node) .read ++ rest)
        rw [hops, List.append_assoc]

variable [SpongeSize U] [SpongeUnit U]

/-- The verifier's sponge run on a path is the run of the path's operations. -/
theorem simulateQ_completeSponge_map_snd (impl : PartialSpongePermutation U) :
    ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule) (path : Path schedule.toProtocol)
      (sponge : CanonicalDuplexSponge U),
      (simulateQ impl (completeSponge schedule.toProtocol (toCodec schedule sc) path
        sponge)).map Prod.snd = (runSpongeOps impl sponge (pathOps schedule sc path)).map Prod.snd
  | .done, .done, ⟨⟩, sponge => rfl
  | .message X tail, .message size encode inj next, ⟨msg, path⟩, sponge => by
      change (simulateQ impl (sponge.absorb (encode msg).toList >>= fun mid =>
        completeSponge tail.toProtocol (toCodec tail next) path mid >>= fun r =>
          pure (PlainView.prepend (a := .message X) (rest := fun _ => tail.toProtocol) msg
            r.1, r.2))).map Prod.snd =
        (runSpongeOps impl sponge ((encode msg).toList.map .write ++
          pathOps tail next path)).map Prod.snd
      rw [runSpongeOps_append_map_snd, simulateQ_bind, simulateQ_absorb]
      generalize (runSpongeOps impl sponge _).map Prod.snd = o
      cases o with
      | none => rfl
      | some mid =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [← simulateQ_completeSponge_map_snd impl tail next path mid, simulateQ_bind]
        cases simulateQ impl (completeSponge tail.toProtocol (toCodec tail next) path mid) <;> rfl
  | .challenge C tail, .challenge size decode surj next, ⟨⟨⟩, path⟩, sponge => by
      change (simulateQ impl (sponge.squeeze size >>= fun r =>
        completeSponge tail.toProtocol (toCodec tail next) path r.2 >>= fun t =>
          pure (f := OracleComp _)
            (α := PlainView (StaticProtocol.challenge C tail).toProtocol ⟨⟨⟩, path⟩ ×
              CanonicalDuplexSponge U)
            ((PlainView.prepend (a := .challenge C) (rest := fun _ => tail.toProtocol)
              (decode r.1) t.1 :), t.2))).map Prod.snd =
        (runSpongeOps impl sponge (List.replicate size .read ++
          pathOps tail next path)).map Prod.snd
      rw [runSpongeOps_append_map_snd, ← simulateQ_squeeze, simulateQ_bind]
      generalize simulateQ impl (sponge.squeeze size) = o
      cases o with
      | none => rfl
      | some r =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        rw [← simulateQ_completeSponge_map_snd impl tail next path r.2, simulateQ_bind]
        cases simulateQ impl (completeSponge tail.toProtocol (toCodec tail next) path r.2) <;> rfl

end StaticCodec

/-- A completion that succeeds draws at every challenge node of the path. -/
theorem isSome_of_completeWith_eq_some :
    ∀ (schedule : StaticProtocol) (path : Path schedule.toProtocol)
      (draw : (q : ChallengeNode plainRoles schedule.toProtocol) →
        Option (challengeSpec plainRoles schedule.toProtocol q))
      {view : PlainView schedule.toProtocol path},
      completeWith schedule.toProtocol path draw = some view →
        ∀ q ∈ schedule.pathNodes path, (draw q).isSome
  | .done, _, _, _, _, q, hq => by simp [StaticProtocol.pathNodes] at hq
  | .message X tail, ⟨move, path⟩, draw, _, h, q, hq => by
      obtain ⟨tail', htail, -⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact isSome_of_completeWith_eq_some tail path
        (childDraw plainRoles (.message X) (fun _ => tail.toProtocol) draw move) htail q' hq'
  | .challenge C tail, ⟨⟨⟩, path⟩, draw, _, h, q, hq => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail', htail, -⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Option.isSome_iff_exists.mpr ⟨x, hx⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact isSome_of_completeWith_eq_some tail path
          (childDraw plainRoles (.challenge C) (fun _ => tail.toProtocol) draw ()) htail q' hq'

/-- A completion depends only on the draws at the challenge nodes of the path. -/
theorem completeWith_congr_pathNodes {m : Type → Type} [Monad m] :
    ∀ (schedule : StaticProtocol) (path : Path schedule.toProtocol)
      (draw draw' : (q : ChallengeNode plainRoles schedule.toProtocol) →
        m (challengeSpec plainRoles schedule.toProtocol q)),
      (∀ q ∈ schedule.pathNodes path, draw q = draw' q) →
        completeWith schedule.toProtocol path draw = completeWith schedule.toProtocol path draw'
  | .done, _, _, _, _ => rfl
  | .message X tail, ⟨move, path⟩, draw, draw', h => by
      change PlainView.prepend (a := .message X) (rest := fun _ => tail.toProtocol) move <$>
          completeWith tail.toProtocol path
            (childDraw plainRoles (.message X) (fun _ => tail.toProtocol) draw move) =
        PlainView.prepend (a := .message X) (rest := fun _ => tail.toProtocol) move <$>
          completeWith tail.toProtocol path
            (childDraw plainRoles (.message X) (fun _ => tail.toProtocol) draw' move)
      rw [completeWith_congr_pathNodes tail path
        (childDraw plainRoles (.message X) (fun _ => tail.toProtocol) draw move)
        (childDraw plainRoles (.message X) (fun _ => tail.toProtocol) draw' move)
        fun q hq => h _ (List.mem_map_of_mem hq)]
  | .challenge C tail, ⟨⟨⟩, path⟩, draw, draw', h => by
      change rootDraw plainRoles (.challenge C) (fun _ => tail.toProtocol) draw rfl >>= _ =
        rootDraw plainRoles (.challenge C) (fun _ => tail.toProtocol) draw' rfl >>= _
      rw [show rootDraw plainRoles (.challenge C) (fun _ => tail.toProtocol) draw rfl =
          rootDraw plainRoles (.challenge C) (fun _ => tail.toProtocol) draw' rfl from
        h _ (List.mem_cons_self ..),
        completeWith_congr_pathNodes tail path
          (childDraw plainRoles (.challenge C) (fun _ => tail.toProtocol) draw ())
          (childDraw plainRoles (.challenge C) (fun _ => tail.toProtocol) draw' ())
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

/-- Outside a collision, a squeeze key whose honest input is a permutation call of the verifier's
run on a path is the key of a challenge node of the path, with the run's statement and salt. -/
theorem StaticCodec.exists_pathNode_of_mem_calls {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree) {stmt : StmtIn}
    {salt : Vector U δ} {path : Path schedule.toProtocol} {capacity : Vector U (SpongeSize.C U)}
    {made : List (CanonicalSpongeState U)} {final : CanonicalDuplexSponge U}
    (hcap : table.hashLookup stmt = some capacity)
    (hrun : runSpongeOps table.partialPermutation (startSponge capacity)
      (salt.toList.map .write ++ pathOps schedule sc path) = some (made, final))
    {key : SqueezeKey StmtIn U δ schedule.toProtocol} {x : CanonicalSpongeState U}
    (hx : x ∈ made)
    (hkey : honestSqueezeInput (toCodec schedule sc) table key = some x) :
    ∃ node ∈ schedule.pathNodes path, key.wordKey = (stmt, salt, node) := by
  obtain ⟨after, before, hmade⟩ := List.append_of_mem hx
  have hstart : ∀ c : Vector U (SpongeSize.C U), (startSponge c).state.capacitySegment = c :=
    fun c => CanonicalSpongeState.capacitySegment_startState c (SpongeSize.R_plus_C_eq_N U)
  obtain ⟨hblock, capK, callsK, finalK, hcapK, hrunK, hfinalK⟩ :=
    (honestSqueezeInput_eq_some_iff schedule sc table key x).mp hkey
  have hchainK : HonestSpongeChain table key.stmt (callsK ++ []) x.capacitySegment := by
    rw [← hfinalK]
    exact HonestSpongeChain.runSpongeOps _ (by rw [hstart]; exact .start hcapK) hrunK
  have hchainX : HonestSpongeChain table stmt (before ++ []) x.capacitySegment :=
    HonestSpongeChain.of_mem_runSpongeOps _ (by rw [hstart]; exact .start hcap) hrun after x
      before hmade
  obtain ⟨-, hcalls⟩ := HonestSpongeChain.unique hcf hchainK hchainX
  simp only [List.append_nil] at hcalls
  obtain ⟨node', hmem, hposition, rest, hops⟩ := exists_pathNode_split schedule sc path key.node
  have hsize := challengeSize_eq_of_challengePosition_eq schedule sc node' key.node hposition
  rw [hops, ← List.append_assoc, ← List.append_assoc] at hrun
  obtain ⟨m₁, _, restMade, hfirst, -, hmade₁⟩ := runSpongeOps_append_eq_some hrun
  obtain ⟨m₂, reached, readMade, hfirst₂, hreads, hm₁⟩ := runSpongeOps_append_eq_some hfirst
  obtain ⟨saltMade, _, nodeMade, hsalt, hnode, hm₂⟩ := runSpongeOps_append_eq_some hfirst₂
  have hlast := runSpongeOps_opsToChallenge_squeezePos _ schedule sc true node' haligned
    (fun _ => runSpongeOps_write_squeezePos _ _ hsalt (Or.inr rfl)) hnode
  obtain ⟨calls', reached', before', hperm, hreadMade⟩ := runSpongeOps_reads_permutes _ key.block
    _ (sponge' := reached) hlast rfl (by rw [hsize]; exact hblock) hreads
  let pk : SqueezeKey StmtIn U δ schedule.toProtocol := ⟨stmt, salt, node', key.block⟩
  have hrunP : runSpongeOps table.partialPermutation (startSponge capacity)
      (opsToKey schedule sc pk) = some (calls' ++ (nodeMade ++ saltMade), reached') :=
    runSpongeOps_append_of_eq_some (runSpongeOps_append_of_eq_some hsalt hnode) hperm
  have hshape : (opsToKey schedule sc key).map SpongeOp.shape =
      (opsToKey schedule sc pk).map SpongeOp.shape := by
    simp only [opsToKey, List.map_append, SpongeOp.map_shape_write, Vector.length_toList, pk,
      map_shape_opsToChallenge schedule sc key.node node' hposition.symm]
  obtain ⟨hlen, -, -⟩ := runSpongeOps_cursors _ _ _ (first := startSponge capK)
    (second := startSponge capacity) rfl rfl hshape hrunK hrunP
  have hsplit : after ++ x :: before =
      (restMade ++ before') ++ reached'.state :: (calls' ++ (nodeMade ++ saltMade)) := by
    rw [← hmade, hmade₁, hm₁, hm₂, hreadMade]
    simp
  obtain ⟨-, htail⟩ := List.append_inj' hsplit (by simp [← hcalls, hlen])
  obtain ⟨rfl, -⟩ := List.cons.inj htail
  have hkeyP : honestSqueezeInput (toCodec schedule sc) table pk = some reached'.state :=
    (honestSqueezeInput_eq_some_iff schedule sc table pk _).mpr
      ⟨by rw [hsize]; exact hblock, capacity, _, reached', hcap, hrunP, rfl⟩
  have hkk := honestSqueezeInput_injective schedule sc haligned hcf hkey hkeyP
  exact ⟨node', hmem, by rw [hkk]; rfl⟩

end PathKeys

/-! ## Restricted replays -/

section Restricted

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

/-- A partial permutation that answers only at the given inputs. -/
def restrictPermutation (impl : PartialSpongePermutation U)
    (inputs : List (CanonicalSpongeState U)) : PartialSpongePermutation U where
  toFun input := if input ∈ inputs then impl input else none

/-- A sponge table as a partial hash and forward-permutation oracle that answers forward queries
only at the given inputs. -/
def spongeTableImplOn (table : SpongeTable StmtIn U) (inputs : List (CanonicalSpongeState U)) :
    QueryImpl (duplexSpongeForwardOracle StmtIn U) Option where
  toFun
  | .inl stmt => table.hashLookup stmt
  | .inr input => if input ∈ inputs then table.forwardLookup input else none

omit [SpongeUnit U] [DecidableEq StmtIn] in
private theorem restrictPermutation_apply_of_mem (impl : PartialSpongePermutation U)
    {inputs : List (CanonicalSpongeState U)} {input : CanonicalSpongeState U}
    (h : input ∈ inputs) : restrictPermutation impl inputs input = impl input := by
  change (if input ∈ inputs then impl input else none) = impl input
  simp [h]

omit [DecidableEq StmtIn] in
/-- An operation whose calls are among the inputs runs the same under the restriction. -/
private theorem spongeOpStep_restrictPermutation {impl : PartialSpongePermutation U}
    {inputs : List (CanonicalSpongeState U)} {sponge next : CanonicalDuplexSponge U}
    {op : SpongeOp U} {made : List (CanonicalSpongeState U)}
    (h : spongeOpStep impl sponge op = some (made, next)) (hmade : ∀ x ∈ made, x ∈ inputs) :
    spongeOpStep (restrictPermutation impl inputs) sponge op = some (made, next) := by
  cases op with
  | write unit =>
    simp only [DuplexSponge.spongeOpStep] at h ⊢
    split_ifs at h ⊢
    · obtain ⟨_, ho, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rw [restrictPermutation_apply_of_mem _ (hmade _ (List.mem_singleton_self _)), ho]
      rfl
    · exact h
  | read =>
    simp only [DuplexSponge.spongeOpStep] at h ⊢
    split_ifs at h ⊢
    · obtain ⟨_, ho, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rw [restrictPermutation_apply_of_mem _ (hmade _ (List.mem_singleton_self _)), ho]
      rfl
    · exact h
  | permute =>
    obtain ⟨_, ho, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    change ((restrictPermutation impl inputs) sponge.state).map _ = _
    rw [restrictPermutation_apply_of_mem _ (hmade _ (List.mem_singleton_self _)), ho]
    rfl

omit [DecidableEq StmtIn] in
/-- A run whose calls are among the inputs runs the same under the restriction. -/
theorem runSpongeOps_restrictPermutation (impl : PartialSpongePermutation U)
    (inputs : List (CanonicalSpongeState U)) :
    ∀ (ops : List (SpongeOp U)) {sponge final : CanonicalDuplexSponge U}
      {made : List (CanonicalSpongeState U)},
      runSpongeOps impl sponge ops = some (made, final) → (∀ x ∈ made, x ∈ inputs) →
        runSpongeOps (restrictPermutation impl inputs) sponge ops = some (made, final)
  | [], _, _, _, h, _ => h
  | op :: ops, _, _, _, h, hmade => by
      obtain ⟨stepMade, next, restMade, hstep, hrest, rfl⟩ := runSpongeOps_cons_eq_some h
      have hstep' := spongeOpStep_restrictPermutation hstep
        fun x hx => hmade x (List.mem_append_right _ hx)
      have hrest' := runSpongeOps_restrictPermutation impl inputs ops hrest
        fun x hx => hmade x (List.mem_append_left _ hx)
      simp only [runSpongeOps, hstep', Option.bind_some, hrest', Option.map_some]

/-- The restricted replay of the verifier's sponge run succeeds when the hash answer exists and
the restricted run of the salt and path operations succeeds. -/
theorem simulateQ_spongeTableImplOn_completeFromStart {δ : Nat} (table : SpongeTable StmtIn U)
    (inputs : List (CanonicalSpongeState U)) (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path schedule.toProtocol) :
    (simulateQ (spongeTableImplOn table inputs) (completeFromStart schedule.toProtocol
      (StaticCodec.toCodec schedule sc) stmt salt path)).map Prod.snd =
      (table.hashLookup stmt).bind fun capacity =>
        (runSpongeOps (restrictPermutation table.partialPermutation inputs) (startSponge capacity)
          (salt.toList.map .write ++ StaticCodec.pathOps schedule sc path)).map Prod.snd := by
  simp only [completeFromStart, simulateQ_bind, ← liftComp_eq_liftM]
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (spongeTableImplOn table inputs)
    ⟨fun stmt => table.hashLookup stmt⟩
    (fun _ => rfl)]
  simp only [QueryImpl.simulateQ_liftComp_right_eq_of_apply (spongeTableImplOn table inputs)
    (restrictPermutation table.partialPermutation inputs) (fun _ => rfl)]
  simp only [DuplexSponge.start, simulateQ_bind, simulateQ_pure, runSpongeOps_append_map_snd]
  rw [simulateQ_HasQuery_query, QueryImpl.mk_apply]
  cases table.hashLookup stmt with
  | none => rfl
  | some capacity =>
    change Option.map Prod.snd ((simulateQ (restrictPermutation table.partialPermutation inputs)
      ((startSponge capacity).absorb salt.toList)).bind fun x =>
        simulateQ (restrictPermutation table.partialPermutation inputs)
          (completeSponge schedule.toProtocol (StaticCodec.toCodec schedule sc) path x)) = _
    rw [simulateQ_absorb, Option.bind_some]
    generalize runSpongeOps (restrictPermutation table.partialPermutation inputs)
      (startSponge capacity) (salt.toList.map .write) = o
    cases o with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some]
      exact StaticCodec.simulateQ_completeSponge_map_snd _ schedule sc path r.2

end Restricted

/-! ## Keys programmed by a replayable run -/

section Programmed

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] {δ : Nat}
  {protocol : Protocol}

/-- A parsed squeeze key has its input as honest input. -/
private theorem honestSqueezeInput_of_parseSqueezeKey {codec : Codec protocol U}
    {table : SpongeTable StmtIn U} {input : CanonicalSpongeState U}
    {key : SqueezeKey StmtIn U δ protocol} (h : parseSqueezeKey codec table input = some key) :
    honestSqueezeInput codec table key = some input := by
  unfold parseSqueezeKey at h
  split_ifs at h with hunique
  cases h
  exact (Classical.choose_spec hunique).1

/-- In a simulator run of a forward-oracle program whose replay against the final table answers
forward queries only at the given inputs, every newly programmed entry has an honest input among
those inputs, outside a collision. -/
theorem simulatorRun_programmed [∀ n, SampleableType (Vector U n)] {τ : Type}
    (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n)) {α : Type}
    (inputs : List (CanonicalSpongeState U))
    (oa : OracleComp (duplexSpongeForwardOracle StmtIn U) α) :
    ∀ (w : SimulatorState StmtIn U δ protocol × τ)
      (z : α × (SimulatorState StmtIn U δ protocol × τ)),
      z ∈ support ((simulateQ (simulatorWith codec source)
        (simulateQ forwardSpongeToFull oa)).run w) →
      z.2.1.table.QueriesFresh → z.2.1.table.CollisionFree →
      (simulateQ (spongeTableImplOn z.2.1.table inputs) oa).isSome →
      ∀ e ∈ z.2.1.programmed, e ∈ w.1.programmed ∨
        ∃ x ∈ inputs, honestSqueezeInput codec z.2.1.table e.1 = some x := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w z hz _ _ _ e he
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl he
  | query_bind q next ih =>
    intro w z hz hfresh hcf hsome e he
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨⟨newer, hnewer⟩, -⟩ := simulatorRun_replay codec source hcoins (next p.1) p.2 z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query] at hsome
    obtain ⟨a, ha, hnext⟩ : ∃ a, spongeTableImplOn z.2.1.table inputs q = some a ∧
        (simulateQ (spongeTableImplOn z.2.1.table inputs) (next a)).isSome := by
      cases hq : spongeTableImplOn z.2.1.table inputs q with
      | none => rw [hq] at hsome; simp at hsome
      | some a => rw [hq] at hsome; exact ⟨a, rfl, by simpa using hsome⟩
    -- the step's answer is the final table's answer, and its programming is honest
    have hstep : a = p.1 ∧ ∀ e ∈ p.2.1.programmed, e ∈ w.1.programmed ∨
        ∃ x ∈ inputs, honestSqueezeInput codec z.2.1.table e.1 = some x := by
      rcases q with stmt | input
      · rw [show forwardSpongeToFull (.inl stmt) =
          query (spec := duplexSpongeOracle StmtIn U) (.inl stmt) from rfl] at hp
        simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, LawfulFunctor.id_map] at hp
        have hrecord : p.2.1.table.hashLookup stmt = some p.1 ∧
            p.2.1.programmed = w.1.programmed := by
          rcases simulatorWith_hash_support codec source hcoins stmt w hp with
            ⟨h, he⟩ | ⟨-, he⟩
          · rw [he]; exact ⟨h, rfl⟩
          · rw [he]
            exact ⟨by simp [SpongeTable.hashLookup], rfl⟩
        rw [hnewer] at hfresh
        change z.2.1.table.hashLookup stmt = some a at ha
        rw [hnewer, SpongeTable.hashLookup_append hfresh hrecord.1, Option.some.injEq] at ha
        exact ⟨ha.symm, fun e he => Or.inl (hrecord.2 ▸ he)⟩
      · rw [show forwardSpongeToFull (.inr input) =
          query (spec := duplexSpongeOracle StmtIn U) (.inr (.inl input)) from rfl] at hp
        simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, LawfulFunctor.id_map] at hp
        change (if input ∈ inputs then z.2.1.table.forwardLookup input else none) = some a at ha
        split_ifs at ha with hin
        have hfresh' := hfresh
        have hcf' := hcf
        rw [hnewer] at hfresh' hcf'
        rcases simulatorWith_forward_support codec source hcoins input w hp with
          ⟨h, he⟩ | ⟨-, -, he⟩ | ⟨-, key, hkey, rate, capacity, -, -, he⟩
        · have hlook : p.2.1.table.forwardLookup input = some p.1 := by rw [he]; exact h
          rw [hnewer, SpongeTable.forwardLookup_append hfresh' hcf' hlook,
            Option.some.injEq] at ha
          exact ⟨ha.symm, fun e he' => Or.inl (by rw [he] at he'; exact he')⟩
        · have hlook : p.2.1.table.forwardLookup input = some p.1 := by
            rw [he]; simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?]
          rw [hnewer, SpongeTable.forwardLookup_append hfresh' hcf' hlook,
            Option.some.injEq] at ha
          refine ⟨ha.symm, fun e he' => Or.inl ?_⟩
          rw [he] at he'
          exact he'
        · have hlook : p.2.1.table.forwardLookup input = some p.1 := by
            rw [he]; simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?]
          rw [hnewer, SpongeTable.forwardLookup_append hfresh' hcf' hlook,
            Option.some.injEq] at ha
          refine ⟨ha.symm, fun e he' => ?_⟩
          rw [he] at he'
          rcases List.mem_cons.mp he' with rfl | hold
          · refine Or.inr ⟨input, hin, ?_⟩
            have hhonest : honestSqueezeInput codec w.1.table key = some input :=
              honestSqueezeInput_of_parseSqueezeKey
              (parseSqueezeKey_of_freshSqueezeKey hkey)
            have htable : z.2.1.table = (newer ++ [.forward input p.1]) ++ w.1.table := by
              rw [hnewer, he]; simp
            rw [htable] at hfresh hcf ⊢
            exact honestSqueezeInput_append codec hfresh hcf hhonest
          · exact Or.inl hold
    obtain ⟨rfl, hprog⟩ := hstep
    rcases ih p.1 p.2 z hz hfresh hcf hnext e he with hold | hnew
    · exact hprog e hold
    · exact Or.inr hnew

end Programmed

end Interactive.DuplexSponge
