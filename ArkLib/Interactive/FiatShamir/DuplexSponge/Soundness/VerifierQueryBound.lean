/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestBudget
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticCodec
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.CollisionHazard
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.Defs
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifier

/-!
# The sponge-query budget of the duplex-sponge verifier

For a static codec, the DSFS verifier's sponge work does not depend on the proof: it makes one
hash query, absorbs the `δ` salt units, and then absorbs or squeezes the fixed number of units of
each move. An absorb or squeeze of `n` units makes at most `⌈n / R⌉` permutation calls, from any
cursor position. `StaticCodec.verifierQueryCount` adds these per-move bounds. The sum over the
moves is the honest budget `honestBudget` of the zero-knowledge proof at the fixed sizes
`StaticCodec.sizes`, so `verifierQueryCount` is one hash query plus the honest permutation budget
`⌈δ / R⌉ + honestBudget` of `HonestBudget.runProverFromStartTagged_bound`.

## Main statements

* `StaticCodec.hasSizes_toCodec`: the codec of a static codec has the sizes `StaticCodec.sizes`.
* `StaticCodec.verifierQueryCount`: `1 + ⌈δ / R⌉ + Σ ⌈size / R⌉`, the sum ranging over the fixed
  encoded sizes of all moves of the schedule.
* `completeFromStart_isTotalQueryBound`: the DSFS transcript completion makes at most
  `verifierQueryCount` hash and permutation queries.
* `isQueryBoundP_liftPublic_dsfsSoundnessCore`: an adversary with at most `Q` public sponge
  queries, followed by the DSFS verifier, makes at most `Q + verifierQueryCount` sponge queries
  in the hybrid interface.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

section Lifts

variable {ι κ α : Type} {spec : OracleSpec ι} {superSpec : OracleSpec κ}

/-- Mapping the output preserves a total query bound. -/
private theorem isTotalQueryBound_map {β : Type} {oa : OracleComp spec α} {n : Nat} (f : α → β)
    (h : IsTotalQueryBound oa n) : IsTotalQueryBound (f <$> oa) n := by
  rw [map_eq_bind_pure_comp]
  exact isTotalQueryBound_bind (n₂ := 0) h fun _ => trivial

/-- A single query makes one query. -/
theorem isTotalQueryBound_liftM_query (t : spec.Domain) :
    IsTotalQueryBound (liftM (spec.query t) : OracleComp spec _) 1 := by
  rw [← _root_.bind_pure (liftM (spec.query t) : OracleComp spec _)]
  exact isTotalQueryBound_query_bind_iff.mpr ⟨Nat.one_pos, fun _ => trivial⟩

/-- Lifting along a query-level inclusion preserves a total query bound. -/
theorem isTotalQueryBound_liftComp [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    {oa : OracleComp spec α} {n : Nat} (h : IsTotalQueryBound oa n) :
    IsTotalQueryBound (liftComp oa superSpec) n := by
  rw [liftComp_eq_mapLens_liftLens]
  exact h.mapLens _

end Lifts

section Sponge

variable {U C : Type} [SpongeUnit U] [SpongeSize U] [SpongeState U C]

/-- Absorbing `n` units from absorb cursor `a` makes at most `(a + n - 1) / R` permutation
calls. -/
private theorem absorb_isTotalQueryBound_cursor (sponge : DuplexSponge U C) (xs : List U) :
    IsTotalQueryBound (sponge.absorb xs)
      ((sponge.absorbPos + xs.length - 1) / SpongeSize.R U) := by
  have hR := SpongeSize.R_pos U
  induction xs generalizing sponge with
  | nil => exact trivial
  | cons x xs ih =>
    have hle := sponge.absorbPos.is_le
    unfold DuplexSponge.absorb
    split
    · rename_i h
      refine isTotalQueryBound_query_bind_iff.mpr ⟨?_, fun _ => (ih _).mono (le_of_eq ?_)⟩
      · rw [h]; exact Nat.div_pos (by simp) hR
      · have h1 : (((1 : Fin (SpongeSize.R U + 1)) : Nat)) = 1 :=
          Nat.mod_eq_of_lt (by omega : 1 < SpongeSize.R U + 1)
        change ((((1 : Fin (SpongeSize.R U + 1)) : Nat)) + xs.length - 1) / _ = _
        rw [h1, h, List.length_cons,
          show SpongeSize.R U + (xs.length + 1) - 1 = (1 + xs.length - 1) + SpongeSize.R U * 1 by
            omega, Nat.add_mul_div_left _ _ hR]
        exact (Nat.add_sub_cancel _ _).symm
    · rename_i h
      refine (ih _).mono (le_of_eq ?_)
      have hlt : sponge.absorbPos < Fin.last (SpongeSize.R U) := by
        rw [Fin.lt_def, Fin.val_last]
        omega
      change (((sponge.absorbPos + 1 : Fin (SpongeSize.R U + 1)) : Nat) + xs.length - 1) / _ = _
      rw [Fin.val_add_one_of_lt hlt, List.length_cons]
      congr 1
      omega

/-- Squeezing `n` units from squeeze cursor `s` makes at most `(s + n - 1) / R` permutation
calls. -/
private theorem squeeze_isTotalQueryBound_cursor (sponge : DuplexSponge U C) (n : Nat) :
    IsTotalQueryBound (sponge.squeeze n)
      ((sponge.squeezePos + n - 1) / SpongeSize.R U) := by
  have hR := SpongeSize.R_pos U
  induction n generalizing sponge with
  | zero => exact trivial
  | succ n ih =>
    have hle := sponge.squeezePos.is_le
    unfold DuplexSponge.squeeze
    dsimp only
    split_ifs with h
    · simp only [LawfulMonad.pure_bind]
      refine isTotalQueryBound_query_bind_iff.mpr ⟨?_, fun _ => ?_⟩
      · rw [h]; exact Nat.div_pos (by omega) hR
      · have h1 : (((0 + 1 : Fin (SpongeSize.R U + 1)) : Nat)) = 1 :=
          by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega : 1 < SpongeSize.R U + 1)
        simp only [LawfulMonad.bind_pure_comp]
        refine (isTotalQueryBound_map _ (ih _)).mono (le_of_eq ?_)
        change ((((0 + 1 : Fin (SpongeSize.R U + 1)) : Nat)) + n - 1) / _ = _
        rw [h1, h,
          show SpongeSize.R U + (n + 1) - 1 = (1 + n - 1) + SpongeSize.R U * 1 by
            omega, Nat.add_mul_div_left _ _ hR]
        exact (Nat.add_sub_cancel _ _).symm
    · simp only [LawfulMonad.pure_bind, LawfulMonad.bind_pure_comp]
      refine (isTotalQueryBound_map _ (ih _)).mono (le_of_eq ?_)
      have hlt : sponge.squeezePos < Fin.last (SpongeSize.R U) := by
        rw [Fin.lt_def, Fin.val_last]
        omega
      change (((sponge.squeezePos + 1 : Fin (SpongeSize.R U + 1)) : Nat) + n - 1) / _ = _
      rw [Fin.val_add_one_of_lt hlt]
      congr 1
      omega

/-- Absorbing `n` units makes at most `⌈n / R⌉` permutation calls, from any cursor. -/
private theorem absorb_isTotalQueryBound_rateBlocks (sponge : DuplexSponge U C) (xs : List U) :
    IsTotalQueryBound (sponge.absorb xs) (rateBlocks U xs.length) :=
  (absorb_isTotalQueryBound_cursor sponge xs).mono
    (Nat.div_le_div_right (by have := sponge.absorbPos.is_le; omega))

/-- Squeezing `n` units makes at most `⌈n / R⌉` permutation calls, from any cursor. -/
private theorem squeeze_isTotalQueryBound_rateBlocks (sponge : DuplexSponge U C) (n : Nat) :
    IsTotalQueryBound (sponge.squeeze n) (rateBlocks U n) :=
  (squeeze_isTotalQueryBound_cursor sponge n).mono
    (Nat.div_le_div_right (by have := sponge.squeezePos.is_le; omega))

end Sponge

namespace StaticCodec

variable {U : Type}

/-- The fixed encoded sizes of a static codec, in schedule order. -/
def sizes : {schedule : StaticProtocol} → StaticCodec U schedule → schedule.Sizes
  | _, .done => ()
  | _, .message size _ _ next => (size, next.sizes)
  | _, .challenge size _ _ next => (size, next.sizes)

/-- Every encoded length of a static codec is its fixed size, whatever the earlier messages. -/
theorem hasSizes_toCodec [SpongeUnit U] : ∀ {schedule : StaticProtocol}
    (sc : StaticCodec U schedule), Codec.HasSizes schedule (toCodec schedule sc) sc.sizes
  | _, .done => trivial
  | _, .message _ _ _ next => ⟨rfl, fun _ => hasSizes_toCodec next⟩
  | _, .challenge _ _ _ next => ⟨rfl, hasSizes_toCodec next⟩

variable [SpongeSize U]

/-- A bound on the sponge queries of the DSFS verifier with salt length `δ`: one hash query,
`⌈δ / R⌉` permutation calls to absorb the salt, and the honest budget `honestBudget U schedule
sc.sizes = Σ ⌈size / R⌉` of the zero-knowledge proof for the moves. Each absorb and squeeze is
rounded up to whole rate blocks separately, so this may exceed the exact count by at most one per
move. -/
def verifierQueryCount {schedule : StaticProtocol} (sc : StaticCodec U schedule) (δ : Nat) :
    Nat :=
  1 + rateBlocks U δ + honestBudget U schedule sc.sizes

end StaticCodec

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- Completing a static path makes at most `honestBudget` permutation calls. -/
private theorem completeSponge_isTotalQueryBound : {schedule : StaticProtocol} →
    (sc : StaticCodec U schedule) → (path : Path schedule.toProtocol) →
    (sponge : CanonicalDuplexSponge U) →
    IsTotalQueryBound (completeSponge schedule.toProtocol (StaticCodec.toCodec schedule sc) path
      sponge) (honestBudget U schedule sc.sizes)
  | _, .done, _, _ => trivial
  | _, .message size encode _ next, ⟨message, path⟩, sponge => by
    simp only [StaticCodec.sizes, honestBudget]
    refine isTotalQueryBound_bind ((absorb_isTotalQueryBound_rateBlocks sponge _).mono
      (le_of_eq (by rw [Vector.length_toList]; rfl))) fun next' => ?_
    rw [← Nat.add_zero (honestBudget U _ next.sizes)]
    exact isTotalQueryBound_bind (completeSponge_isTotalQueryBound next path next') fun _ =>
      (trivial : IsTotalQueryBound (pure _) 0)
  | _, .challenge size decode _ next, ⟨⟨⟩, path⟩, sponge => by
    simp only [StaticCodec.sizes, honestBudget]
    refine isTotalQueryBound_bind (squeeze_isTotalQueryBound_rateBlocks _ _) fun z => ?_
    rw [← Nat.add_zero (honestBudget U _ next.sizes)]
    exact isTotalQueryBound_bind (completeSponge_isTotalQueryBound next path z.2) fun _ =>
      (trivial : IsTotalQueryBound (pure _) 0)

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : Protocol}
  {StmtOut : Type}

/-- Starting the sponge makes one hash query. -/
private theorem start_isTotalQueryBound {α : Type} (a : α) :
    IsTotalQueryBound (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) a) 1 := by
  unfold DuplexSponge.start
  exact isTotalQueryBound_query_bind_iff.mpr ⟨Nat.one_pos, fun _ => trivial⟩

/-- The DSFS transcript completion makes at most `verifierQueryCount` sponge queries. -/
theorem completeFromStart_isTotalQueryBound (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path schedule.toProtocol) :
    IsTotalQueryBound (completeFromStart schedule.toProtocol (StaticCodec.toCodec schedule sc)
      stmt salt path) (sc.verifierQueryCount δ) := by
  unfold completeFromStart StaticCodec.verifierQueryCount
  rw [Nat.add_assoc]
  refine isTotalQueryBound_bind (isTotalQueryBound_liftComp (start_isTotalQueryBound stmt))
    fun _ => isTotalQueryBound_bind (isTotalQueryBound_liftComp
      ((absorb_isTotalQueryBound_rateBlocks _ salt.toList).mono
        (le_of_eq (by rw [Vector.length_toList])))) fun _ =>
    isTotalQueryBound_liftComp (completeSponge_isTotalQueryBound sc path _)

omit [SpongeUnit U] in
/-- Embedding a program in the hybrid interface turns its public sponge queries into the hybrid
sponge queries. -/
theorem isQueryBoundP_liftPublic {codec : Codec protocol U} {α : Type}
    {program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α} {Q : Nat}
    (hQ : program.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    (liftPublic (δ := δ) (codec := codec) program).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol))
      Q := by
  refine hQ.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with n | q | q
    · exact absurd ht id
    · exact absurd ht id
    · simp [hybridSpongeCounts]
  · rcases t with n | q | q
    · simp [hybridSpongeCounts]
    · simp [hybridSpongeCounts]
    · exact absurd trivial ht

/-- The DSFS sponge view makes at most `verifierQueryCount` sponge queries. -/
private theorem isQueryBoundP_spongeView (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol) :
    (spongeView (ambient := ambient) (StaticCodec.toCodec schedule sc) stmt proof).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := schedule.toProtocol)) (sc.verifierQueryCount δ) := by
  refine IsTotalQueryBound.isQueryBoundP ?_
  refine IsTotalQueryBound.simulateQ_of_step ?_ fun _ => isTotalQueryBound_liftM_query _
  refine isTotalQueryBound_map _ ?_
  refine IsTotalQueryBound.simulateQ_of_step (completeFromStart_isTotalQueryBound _ _ _ _ _)
    fun t => ?_
  rcases t with t | t <;> exact isTotalQueryBound_liftM_query _

omit [SpongeUnit U] in
/-- An ambient program makes no sponge query in the hybrid interface. -/
private theorem isQueryBoundP_liftAmbientHybrid {codec : Codec protocol U} {α : Type}
    (program : OracleComp ambient α) :
    (liftAmbientHybrid (StmtIn := StmtIn) (δ := δ) codec program).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := protocol)) 0 :=
  isQueryBoundP_simulateQ_zero program fun _ => by simp [hybridSpongeCounts]

/-- The DSFS soundness core of an adversary with at most `Q` public sponge queries makes at most
`Q + verifierQueryCount` sponge queries in the hybrid interface. -/
theorem isQueryBoundP_liftPublic_dsfsSoundnessCore (schedule : StaticProtocol)
    (sc : StaticCodec U schedule)
    {ProverOut : Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) → Type}
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : Nat}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (liftPublic (δ := δ) (codec := StaticCodec.toCodec schedule sc)
      (dsfsSoundnessCore V (StaticCodec.toCodec schedule sc) adv)).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := schedule.toProtocol)) (Q + sc.verifierQueryCount δ) := by
  rw [liftPublic_dsfsSoundnessCore]
  refine isQueryBoundP_bind (isQueryBoundP_liftPublic hQ) fun x _ => ?_
  rw [← Nat.add_zero (sc.verifierQueryCount δ)]
  refine isQueryBoundP_bind (isQueryBoundP_spongeView schedule sc _ _) fun view _ => ?_
  exact isQueryBoundP_liftAmbientHybrid _

end Interactive.DuplexSponge
