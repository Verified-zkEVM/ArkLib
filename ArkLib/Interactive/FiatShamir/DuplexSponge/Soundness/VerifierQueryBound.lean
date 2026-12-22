/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Budget
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticCodec
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.CollisionHazard
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.Defs
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifier
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds
public import ArkLib.Security.DuplexSponge.Lookahead

/-!
# The sponge-query budget of the duplex-sponge verifier

For a static codec, the DSFS verifier's sponge work does not depend on the proof: it makes one
hash query, absorbs the `δ` salt units, and then absorbs or squeezes the fixed number of units of
each move. An absorb or squeeze of `n` units makes at most `⌈n / R⌉` permutation calls.
The verifier budget adds these bounds over the schedule, plus the salt absorption and the
initial hash query.

## Main definitions

* `StaticCodec.permutationQueryCount`: the sum of `⌈size / R⌉` over the fixed encoded sizes
  of the interaction's moves.
* `StaticCodec.verifierQueryCount`: `1 + ⌈δ / R⌉ + permutationQueryCount`.

## Main results

* `completeFromStart_isTotalQueryBound`: the DSFS transcript completion makes at most
  `verifierQueryCount` hash and permutation queries.
* `isQueryBoundP_liftPublic_dsfsSoundnessCore`: an adversary with at most `Q` public sponge
  queries, followed by the DSFS verifier, makes at most `Q + verifierQueryCount` sponge queries
  in the hybrid interface.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS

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

namespace StaticCodec

variable {U : Type} [SpongeSize U]

/-- The sum of rate blocks for the fixed encoded sizes of the interaction's moves. -/
def permutationQueryCount : {schedule : StaticProtocol} → StaticCodec U schedule → Nat
  | _, .done => 0
  | _, .message size _ _ _ _ next => Lookahead.numBlocks (U := U) size + next.permutationQueryCount
  | _, .challenge size _ _ next => Lookahead.numBlocks (U := U) size + next.permutationQueryCount

/-- A bound on the sponge queries of the DSFS verifier with salt length `δ`: one hash query,
`⌈δ / R⌉` permutation calls to absorb the salt, and `sc.permutationQueryCount` for the moves. Each
absorb and squeeze is rounded up separately, so the bound can exceed the exact
count by at most one per move. -/
def verifierQueryCount {schedule : StaticProtocol} (sc : StaticCodec U schedule) (δ : Nat) :
    Nat :=
  1 + Lookahead.numBlocks (U := U) δ + sc.permutationQueryCount

end StaticCodec

variable {U : Type} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- Completing a static path makes at most `sc.permutationQueryCount` permutation calls. -/
private theorem StaticCodec.hasHonestBudget_permutationQueryCount : {schedule : StaticProtocol} →
    (sc : StaticCodec U schedule) →
    Codec.HasHonestBudget schedule.toProtocol (StaticCodec.toCodec schedule sc)
      sc.permutationQueryCount
  | _, .done => trivial
  | _, .message size _ _ _ _ next =>
      ⟨Nat.le_add_right (rateBlocks U size) _, fun _ => by
        have hsub : Lookahead.numBlocks (U := U) size + next.permutationQueryCount -
            rateBlocks U size = next.permutationQueryCount := Nat.add_sub_cancel_left _ _
        change Codec.HasHonestBudget _ (StaticCodec.toCodec _ next)
          (Lookahead.numBlocks (U := U) size + next.permutationQueryCount - rateBlocks U size)
        rw [hsub]
        exact StaticCodec.hasHonestBudget_permutationQueryCount next⟩
  | _, .challenge size _ _ next =>
      ⟨Nat.le_add_right (rateBlocks U size) _, by
        have hsub : Lookahead.numBlocks (U := U) size + next.permutationQueryCount -
            rateBlocks U size = next.permutationQueryCount := Nat.add_sub_cancel_left _ _
        change Codec.HasHonestBudget _ (StaticCodec.toCodec _ next)
          (Lookahead.numBlocks (U := U) size + next.permutationQueryCount - rateBlocks U size)
        rw [hsub]
        exact StaticCodec.hasHonestBudget_permutationQueryCount next⟩

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
  {StmtOut : Type}

/-- Starting the sponge makes one hash query. -/
private theorem start_isTotalQueryBound {α : Type} (a : α) :
    IsTotalQueryBound (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) a) 1 := by
  unfold DuplexSponge.start
  exact isTotalQueryBound_query_bind_iff.mpr ⟨Nat.one_pos, fun _ => trivial⟩

/-- The DSFS transcript completion makes at most `verifierQueryBound U δ H` sponge queries
whenever `Codec.HasHonestBudget protocol codec H`. -/
theorem Codec.completeFromStart_isTotalQueryBound (codec : Codec protocol U) {H : Nat}
    (hBudget : Codec.HasHonestBudget protocol codec H) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path protocol) :
    IsTotalQueryBound (completeFromStart protocol codec stmt salt path)
      (verifierQueryBound U δ H) := by
  unfold completeFromStart verifierQueryBound
  rw [Nat.add_assoc]
  refine isTotalQueryBound_bind (isTotalQueryBound_liftComp (start_isTotalQueryBound stmt))
    fun _ => isTotalQueryBound_bind (isTotalQueryBound_liftComp
      ((DuplexSponge.absorb_isTotalQueryBound_blocks _ salt.toList).mono
        (le_of_eq (by simp only [Vector.length_toList, rateBlocks])))) fun _ =>
    isTotalQueryBound_liftComp (completeSponge_isTotalQueryBound codec hBudget path _)

/-- Static wrapper forwarding to `Codec.completeFromStart_isTotalQueryBound`. -/
theorem completeFromStart_isTotalQueryBound (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path schedule.toProtocol) :
    IsTotalQueryBound (completeFromStart schedule.toProtocol (StaticCodec.toCodec schedule sc)
      stmt salt path) (sc.verifierQueryCount δ) :=
  Codec.completeFromStart_isTotalQueryBound (StaticCodec.toCodec schedule sc)
    (StaticCodec.hasHonestBudget_permutationQueryCount sc) stmt salt path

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

/-- The DSFS sponge view makes at most `verifierQueryBound U δ H` sponge queries. -/
private theorem isQueryBoundP_spongeView (codec : Codec protocol U) {H : Nat}
    (hBudget : Codec.HasHonestBudget protocol codec H)
    (stmt : StmtIn) (proof : Proof U δ protocol) :
    (spongeView (ambient := ambient) codec stmt proof).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := protocol)) (verifierQueryBound U δ H) := by
  refine IsTotalQueryBound.isQueryBoundP ?_
  refine IsTotalQueryBound.simulateQ_of_step ?_ fun _ => isTotalQueryBound_liftM_query _
  refine isTotalQueryBound_map _ ?_
  refine IsTotalQueryBound.simulateQ_of_step
    (Codec.completeFromStart_isTotalQueryBound codec hBudget _ _ _) fun t => ?_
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
`Q + verifierQueryBound U δ H` sponge queries in the hybrid interface. -/
theorem Codec.isQueryBoundP_liftPublic_dsfsSoundnessCore (codec : Codec protocol U) {H : Nat}
    (hBudget : Codec.HasHonestBudget protocol codec H)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : Nat}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (liftPublic (δ := δ) (codec := codec)
      (dsfsSoundnessCore V codec adv)).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := protocol)) (Q + verifierQueryBound U δ H) := by
  rw [liftPublic_dsfsSoundnessCore]
  refine isQueryBoundP_bind (isQueryBoundP_liftPublic hQ) fun x _ => ?_
  rw [← Nat.add_zero (verifierQueryBound U δ H)]
  refine isQueryBoundP_bind (isQueryBoundP_spongeView codec hBudget _ _) fun view _ => ?_
  exact isQueryBoundP_liftAmbientHybrid _

/-- Static wrapper forwarding to `Codec.isQueryBoundP_liftPublic_dsfsSoundnessCore`. -/
theorem isQueryBoundP_liftPublic_dsfsSoundnessCore (schedule : StaticProtocol)
    (sc : StaticCodec U schedule)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : Nat}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (liftPublic (δ := δ) (codec := StaticCodec.toCodec schedule sc)
      (dsfsSoundnessCore V (StaticCodec.toCodec schedule sc) adv)).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := schedule.toProtocol)) (Q + sc.verifierQueryCount δ) :=
  Codec.isQueryBoundP_liftPublic_dsfsSoundnessCore (StaticCodec.toCodec schedule sc)
    (StaticCodec.hasHonestBudget_permutationQueryCount sc) V adv hQ

end Interactive.DuplexSponge
