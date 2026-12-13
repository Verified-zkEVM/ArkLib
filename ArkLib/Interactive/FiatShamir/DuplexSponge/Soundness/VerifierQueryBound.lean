/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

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

/-- Completing a static path makes at most `sc.permutationQueryCount` permutation calls. -/
private theorem completeSponge_isTotalQueryBound : {schedule : StaticProtocol} →
    (sc : StaticCodec U schedule) → (path : Path schedule.toProtocol) →
    (sponge : CanonicalDuplexSponge U) →
    IsTotalQueryBound (completeSponge schedule.toProtocol (StaticCodec.toCodec schedule sc) path
      sponge) (sc.permutationQueryCount)
  | _, .done, _, _ => trivial
  | _, .message size encode _ _ _ next, ⟨message, path⟩, sponge => by
    simp only [StaticCodec.permutationQueryCount]
    refine isTotalQueryBound_bind ((DuplexSponge.absorb_isTotalQueryBound_blocks sponge _).mono
      (le_of_eq (by rw [Vector.length_toList]; rfl))) fun next' => ?_
    rw [← Nat.add_zero (next.permutationQueryCount)]
    exact isTotalQueryBound_bind (completeSponge_isTotalQueryBound next path next') fun _ =>
      (trivial : IsTotalQueryBound (pure _) 0)
  | _, .challenge size decode _ next, ⟨⟨⟩, path⟩, sponge => by
    simp only [StaticCodec.permutationQueryCount]
    refine isTotalQueryBound_bind (DuplexSponge.squeeze_isTotalQueryBound_blocks _ _) fun z => ?_
    rw [← Nat.add_zero (next.permutationQueryCount)]
    exact isTotalQueryBound_bind (completeSponge_isTotalQueryBound next path z.2) fun _ =>
      (trivial : IsTotalQueryBound (pure _) 0)

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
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
      ((DuplexSponge.absorb_isTotalQueryBound_blocks _ salt.toList).mono
        (le_of_eq (by simp only [Vector.length_toList, Lookahead.numBlocks])))) fun _ =>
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
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) {Q : Nat}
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
