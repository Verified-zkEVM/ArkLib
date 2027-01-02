/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Completeness.QuantitativeHelpers

/-!
# Quantitative completeness of duplex-sponge Fiat–Shamir
Against `randomSpongeOracle`, duplex-sponge Fiat–Shamir preserves completeness up to the
capacity-collision loss `min 1 (T² / |U|^C)` (where `T = rateBlocks U δ + H` counts the salt
and codec walk) and the total decoder bias `bias.total`, for an arbitrary stateful ambient world
and an arbitrary private-coin salt sampler.
## Main results
* `Reduction.duplexSpongeFiatShamir_completeness`: if the source reduction is complete with
  error `ε` against `world.prod (.fresh _)`, then the compiled reduction is complete with error
  `ε + min 1 (T² / |U|^C) + bias.total` against `world.prod (randomSpongeOracle StmtIn U)`.
-/
@[expose] public section

namespace Interactive.DuplexSponge.Quantitative
open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open MeasureTheory PermutationProgramming ProgrammedHonestSponge ProgrammedSqueeze
open scoped ENNReal NNReal
variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
section StatefulBias
variable [VCVCompatible U] [FinEnum U] [Nonempty U]
/-- Stateful hybrid prover run: ambient queries and private coins execute against `impl`,
message absorbs read `p`, and challenge squeezes draw independent fresh full states. -/
noncomputable def hybridRunTranscript {Out σ : Type}
    (impl : QueryImpl (unifSpec + ambient) (StateT σ ProbComp))
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) → (s : σ) →
    ProbComp ((Transcript protocol × Out) × σ)
  | .pure _, _, prover, _, s => do
    let (out, s') ← (simulateQ impl prover).run s
    pure ((⟨⟩, out), s')
  | .liftBind (.message _) rest, codec, prover, sponge, s => do
    let (step, s1) ← (simulateQ impl prover).run s
    let root : MessageNode (.liftBind (.message _) rest) := ⟨.inl (), rfl⟩
    let next ← simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
    let ((tr, out), s') ← hybridRunTranscript impl p (rest step.1) (codec.child step.1)
      step.2 next s1
    pure ((⟨step.1, tr⟩, out), s')
  | .liftBind (.challenge _) rest, codec, prover, sponge, s => do
    let (continuations, s1) ← (simulateQ impl prover).run s
    let root : ChallengeNode plainRoles (.liftBind (.challenge _) rest) := ⟨.inl (), rfl⟩
    let squeezed ← recordedSqueeze sponge (codec.challengeSize root)
    let message := codec.decode root squeezed.1
    let ((tr, out), s') ← hybridRunTranscript impl p (rest ()) (codec.child ())
      (continuations message) squeezed.2.sponge s1
    pure ((⟨message, tr⟩, out), s')
/-- Stateful source prover run drawing verifier messages from `draw`. -/
def sourceRunTranscript {Out σ : Type}
    (impl : QueryImpl (unifSpec + ambient) (StateT σ ProbComp)) :
    (protocol : ProtocolSpec) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (s : σ) → ProbComp ((Transcript protocol × Out) × σ)
  | .pure _, prover, _, s => do
    let (out, s') ← (simulateQ impl prover).run s
    pure ((⟨⟩, out), s')
  | .liftBind (.message _) rest, prover, draw, s => do
    let (step, s1) ← (simulateQ impl prover).run s
    let ((tr, out), s') ← sourceRunTranscript impl (rest step.1) step.2
      (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩) s1
    pure ((⟨step.1, tr⟩, out), s')
  | .liftBind (.challenge _) rest, prover, draw, s => do
    let (continuations, s1) ← (simulateQ impl prover).run s
    let message ← draw ⟨.inl (), rfl⟩
    let ((tr, out), s') ← sourceRunTranscript impl (rest ()) (continuations message)
      (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) s1
    pure ((⟨message, tr⟩, out), s')
/-- Helper for message-step continuation wrapping. -/
private def wrapMsg {Out σ : Type} {X : Type} {rest : X → ProtocolSpec}
    (m : X) (r : (Transcript (rest m) × Out) × σ) :
    (Transcript (.liftBind (.message X) rest) × Out) × σ :=
  ((⟨m, r.1.1⟩, r.1.2), r.2)
/-- Helper for challenge-step continuation wrapping. -/
private def wrapChal {Out σ : Type} {C : Type} {rest : Unit → ProtocolSpec}
    (m : C) (r : (Transcript (rest ()) × Out) × σ) :
    (Transcript (.liftBind (.challenge C) rest) × Out) × σ :=
  ((⟨m, r.1.1⟩, r.1.2), r.2)
/-- Uniform-in-state decoder-bias bound between `hybridRunTranscript` and `sourceRunTranscript`.
At each challenge node, the proof first switches the continuation to `sourceRunTranscript`
uniformly over the recorded `(encoded, next.sponge)` pair, and only then marginalizes
`next.sponge` to apply the node's decoder bias. -/
private theorem hybridRunTranscript_tv_sourceRunTranscript_le {Out σ : Type}
    (impl : QueryImpl (unifSpec + ambient) (StateT σ ProbComp))
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (sponge : CanonicalDuplexSponge U) → (s : σ) →
    (bound : ChallengeNode plainRoles protocol → ℝ≥0) →
    (allowances : List ℝ≥0) →
    (∀ node, discreteTVDist (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node))))
      (draw node) ≤ bound node) →
    Codec.PositionBudget protocol bound allowances →
    alternatingSchedule protocol →
    (∀ node : MessageNode protocol, 0 < codec.messageSize node) →
    (startsWithChallenge protocol → sponge.squeezePos = Fin.last (SpongeSize.R U)) →
    discreteTVDist (hybridRunTranscript impl p protocol codec prover sponge s)
      (sourceRunTranscript impl protocol prover draw s) ≤ allowances.sum
  | .pure _, _, _, _, _, _, _, allowances, _, _, _, _, _ => by
    simpa only [hybridRunTranscript, sourceRunTranscript, discreteTVDist.self] using
      (NNReal.coe_nonneg allowances.sum)
  | .liftBind (.message _) rest, codec, prover, draw, sponge, s, bound, allowances,
      hdraw, hcover, hsep, hsize, _ => by
    have hnonneg : (0 : ℝ) ≤ allowances.sum := NNReal.coe_nonneg _
    simp only [hybridRunTranscript, sourceRunTranscript]
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun pair => ?_
    obtain ⟨step, s1⟩ := pair
    have hne : (codec.encode ⟨.inl (), rfl⟩ step.1).toList ≠ [] := by
      have hpos := hsize ⟨.inl (), rfl⟩
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [Vector.length_toList, List.length_nil] at hlen
      omega
    let srcTail := wrapMsg (Out := Out) (σ := σ) (rest := rest) step.1 <$>
      sourceRunTranscript impl (rest step.1) step.2
        (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩) s1
    have hbound : ∀ next ∈ support (simulateQ (fixedForward p)
        (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ step.1).toList)),
        discreteTVDist
          (wrapMsg (Out := Out) (σ := σ) (rest := rest) step.1 <$>
            hybridRunTranscript impl p (rest step.1) (codec.child step.1) step.2 next s1)
          srcTail ≤ allowances.sum := by
      intro next hnext
      refine (discreteTVDist.map_le _ _ _).trans ?_
      exact hybridRunTranscript_tv_sourceRunTranscript_le impl p (rest step.1)
        (codec.child step.1) step.2 _ next s1
        (fun node => bound ⟨.inr ⟨step.1, node.val⟩, node.property⟩) allowances
        (fun node => hdraw ⟨.inr ⟨step.1, node.val⟩, node.property⟩)
        (hcover step.1) (hsep step.1).2
        (fun node => hsize ⟨.inr ⟨step.1, node.val⟩, node.property⟩)
        (fun _ => absorb_squeezePos p _ sponge (Or.inl hne) next hnext)
    let absComp := simulateQ (fixedForward p)
      (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ step.1).toList)
    have hconst := discreteTVDist.bind_bind_le_of_support absComp
      (fun next => wrapMsg (Out := Out) (σ := σ) (rest := rest) step.1 <$>
        hybridRunTranscript impl p (rest step.1) (codec.child step.1) step.2 next s1)
      (fun _ => srcTail) allowances.sum hbound
    refine le_of_eq_of_le ?_ hconst
    refine discreteTVDist.congr_evalDistEq ?_ ?_
    · change (absComp >>= fun next =>
        hybridRunTranscript impl p (rest step.1) (codec.child step.1) step.2 next s1 >>=
          fun r => pure (wrapMsg (Out := Out) (σ := σ) (rest := rest) step.1 r)) =ᵈ _
      simp only [map_eq_bind_pure_comp, Function.comp_def]
      exact EvalDistEq.rfl
    · refine (EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const absComp srcTail).symm)
      simp only [srcTail, map_eq_bind_pure_comp, Function.comp_def]
      exact EvalDistEq.rfl
  | .liftBind (.challenge C) rest, codec, prover, draw, sponge, s, bound, allowances,
      hdraw, hcover, hsep, hsize, halign => by
    cases allowances with
    | nil => exact False.elim hcover
    | cons head tail =>
      have hnonneg : (0 : ℝ) ≤ (head :: tail : List ℝ≥0).sum := NNReal.coe_nonneg _
      have haligned := halign trivial
      simp only [hybridRunTranscript, sourceRunTranscript]
      refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun pair => ?_
      obtain ⟨continuations, s1⟩ := pair
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let len := codec.challengeSize root
      let tailSrc (message : C) := wrapChal (Out := Out) (σ := σ) (rest := rest) message <$>
        sourceRunTranscript impl (rest ()) (continuations message)
          (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) s1
      let mixed := do
        let squeezed ← recordedSqueeze sponge len
        tailSrc (codec.decode root squeezed.1)
      rw [List.sum_cons, NNReal.coe_add, add_comm]
      refine (discreteTVDist.triangle _ mixed _).trans (add_le_add ?_ ?_)
      · refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ (NNReal.coe_nonneg _)
          fun squeezed => ?_
        let w := wrapChal (Out := Out) (σ := σ) (rest := rest) (codec.decode root squeezed.1)
        refine (le_of_eq (discreteTVDist.congr_evalDistEq
          (mx' := w <$> hybridRunTranscript impl p (rest ()) (codec.child ())
            (continuations (codec.decode root squeezed.1)) squeezed.2.sponge s1)
          (by simp only [w, map_eq_bind_pure_comp, Function.comp_def, wrapChal]
              exact EvalDistEq.rfl)
          EvalDistEq.rfl)).trans ?_
        refine (discreteTVDist.map_le _ _ w).trans ?_
        exact hybridRunTranscript_tv_sourceRunTranscript_le impl p (rest ()) (codec.child ())
          (continuations (codec.decode root squeezed.1)) _ squeezed.2.sponge s1
          (fun node => bound ⟨.inr ⟨(), node.val⟩, node.property⟩) tail
          (fun node => hdraw ⟨.inr ⟨(), node.val⟩, node.property⟩) hcover.2 hsep.2
          (fun node => hsize ⟨.inr ⟨(), node.val⟩, node.property⟩)
          (fun hstart => (hsep.1 hstart).elim)
      · let : MeasurableSpace ((Transcript (.liftBind (.challenge C) rest) × Out) × σ) := ⊤
        have hlaw := evalDist_uniform_programBlocks_bind len sponge (Or.inl haligned)
          (fun encoded _ => tailSrc (codec.decode root encoded))
        have hmixed : mixed =ᵈ (codec.decode root <$> ($ᵗ (Vector U len))) >>= tailSrc := by
          have hdrop := EvalDistEq.bind_right (m := ProbComp)
            (@uniformSample (Vector U len)
              (@instSampleableTypeVector U len (ProgrammedSqueeze.instSampleableType_arkLib)))
            fun encoded => OracleComp.EvalDistEq.bind_const
              (programBlocks len sponge encoded) (tailSrc (codec.decode root encoded))
          have hu : (@uniformSample (Vector U len)
              (@instSampleableTypeVector U len (ProgrammedSqueeze.instSampleableType_arkLib))) =ᵈ
            ($ᵗ (Vector U len)) := by
            let : MeasurableSpace (Vector U len) := ⊤
            exact evalDistEq_iff_evalDist_eq.mpr
              (SampleableType.evalDist_uniformSample_inst_irrel _ _)
          refine (EvalDistEq.trans (evalDistEq_iff_evalDist_eq.mpr hlaw.symm) hdrop).trans ?_
          have hbind : (codec.decode root <$> ($ᵗ (Vector U len))) >>= tailSrc =
              (do let enc ← $ᵗ (Vector U len); tailSrc (codec.decode root enc)) := by
            dsimp only [root]; exact bind_map_left _ _ _
          exact hbind ▸ hu.bind_left (fun enc => tailSrc (codec.decode root enc))
        have heq_tv := discreteTVDist.congr_evalDistEq hmixed
          (my' := draw root >>= tailSrc)
          (by simp only [tailSrc, map_eq_bind_pure_comp, Function.comp_def, wrapChal]
              exact EvalDistEq.rfl)
        exact heq_tv.trans_le ((discreteTVDist.bind_le _ _ tailSrc).trans
          ((hdraw root).trans (by exact_mod_cast hcover.1)))
omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- Interpreting `proverWithCoins` under `withChallenges impl draw` yields `impl`. -/
private theorem simulateQ_withChallenges_prover {protocol : ProtocolSpec} {σ α : Type}
    (impl : QueryImpl (unifSpec + ambient) (StateT σ ProbComp))
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c))
    (oa : OracleComp (unifSpec + ambient) α) (s : σ) :
    (simulateQ (withChallenges impl draw) (simulateQ QueryImpl.proverWithCoins oa)).run s =
      (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hq : ∀ (t : (unifSpec + ambient).Domain),
        (simulateQ (withChallenges impl draw)
          (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol) t)).run s =
        (impl t).run s := by
      rintro (t | t) <;>
        simp [QueryImpl.proverWithCoins, QueryImpl.restrictLeft_apply,
          QueryImpl.reassocRight_apply_inl_inr, withChallenges]
    change (do
      let r ← (simulateQ (withChallenges impl draw)
        (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol) q)).run s
      (simulateQ (withChallenges impl draw)
        (simulateQ QueryImpl.proverWithCoins (k r.1))).run r.2) =
      (do let r ← (impl q).run s; (simulateQ impl (k r.1)).run r.2)
    rw [hq q]
    exact bind_congr fun r => ih r.1 r.2
omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
private theorem withChallenges_proverWithCoins_eq {protocol : ProtocolSpec} {σ : Type}
    (impl : QueryImpl (unifSpec + ambient) (StateT σ ProbComp))
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) :
    (⟨fun q => simulateQ (withChallenges impl draw)
      (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol) q)⟩ :
      QueryImpl (unifSpec + ambient) (StateT σ ProbComp)) = impl := by
  ext q st
  have h := simulateQ_withChallenges_prover impl draw (liftM (OracleSpec.query q)) st
  change (simulateQ (withChallenges impl draw)
      (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol) q)).run st =
    (impl q).run st
  exact (by simpa [simulateQ_spec_query] using h)
omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- Relating `sourceRunTranscript` to `Interaction.TwoParty.Lens.run` against `sampler`. -/
private theorem sourceRunTranscript_eq_run_bind {Out σ β : Type}
    (impl : QueryImpl (unifSpec + ambient) (StateT σ ProbComp)) :
    (protocol : ProtocolSpec) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (s : σ) →
    (g : (Transcript protocol × Out) × σ → ProbComp β) →
    ((simulateQ (withChallenges impl draw)
        (Interaction.TwoParty.Lens.run protocol
          (prover.simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol QueryImpl.challengeWithCoins))).run s >>=
      fun z => g ((z.1.1, z.1.2.1), z.2)) =
    (sourceRunTranscript impl protocol prover draw s >>= g)
  | .pure u, prover, draw, s, g => by
    cases u
    rw [Interaction.TwoParty.Lens.run_pure]
    simp only [sourceRunTranscript, sampler, PureEnd.toStrategy, PureEnd.mapOutput, samplerEnd,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
      LawfulMonad.pure_bind]
    have hsim := simulateQ_withChallenges_prover impl draw prover s
    change ((simulateQ (withChallenges impl draw)
      (simulateQ QueryImpl.proverWithCoins prover)).run s >>= _) = _
    rw [hsim]
  | .liftBind (.message X) rest, prover, draw, s, g => by
    rw [simulateQ_run_simulate_sampler, withChallenges_proverWithCoins_eq]
    have hstep := run_sampler_sender (roles := plainRoles) rfl (prover.simulate impl)
      (fun c => simulateQ (withChallenges impl draw) (QueryImpl.challengeWithCoins c))
      (fun r => (pure r : StateT σ ProbComp _))
    simp only [_root_.bind_pure] at hstep
    rw [hstep, Generic.ProverStrategy.simulate_node, StateT.run_bind]
    rw [show (cast _ _ : StateT σ ProbComp _) =
        (Choice.map .focal .sender (fun _ next => Generic.ProverStrategy.simulate impl next) <$>
          simulateQ impl prover) from rfl, StateT.run_map, bind_map_left]
    simp only [StateT.run_bind, bind_assoc, sourceRunTranscript]
    refine bind_congr fun ⟨step, s1⟩ => ?_
    have hr := sourceRunTranscript_eq_run_bind impl (rest step.1) step.2
      (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩) s1
      (fun r => g ((⟨step.1, r.1.1⟩, r.1.2), r.2))
    rw [simulateQ_run_simulate_sampler] at hr
    erw [withChallenges_proverWithCoins_eq (protocol := rest step.1)] at hr
    simp only [Choice.map, StateT.run_pure, LawfulMonad.pure_bind] at hr ⊢
    have hdraw_eq :
        (fun c : ChallengeNode plainRoles (rest step.1) =>
          simulateQ (withChallenges impl draw)
            (QueryImpl.challengeWithCoins (ambient := ambient)
              (chal := challengeSpec plainRoles (FreeM.liftBind (PlainPos.message X) rest))
              ⟨.inr ⟨step.1, c.val⟩, c.property⟩)) =
        (fun c =>
          simulateQ (withChallenges impl fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩)
            (QueryImpl.challengeWithCoins (ambient := ambient)
              (chal := challengeSpec plainRoles (rest step.1)) c)) := by
      funext c; erw [simulateQ_spec_query]
    exact (congrArg (fun d => (Interaction.TwoParty.Lens.run (rest step.1)
      (step.2.simulate impl) (sampler plainRoles (rest step.1) d)).run s1 >>=
      fun z => g ((⟨step.1, z.1.1⟩, z.1.2.1), z.2)) hdraw_eq).trans hr
  | .liftBind (.challenge C) rest, prover, draw, s, g => by
    let p' : ProtocolSpec := FreeM.liftBind (PlainPos.challenge C) rest
    rw [simulateQ_run_simulate_sampler, withChallenges_proverWithCoins_eq]
    have hstep := run_sampler_receiver (roles := plainRoles) rfl (prover.simulate impl)
      (fun c => simulateQ (withChallenges impl draw) (QueryImpl.challengeWithCoins c))
      (fun r => (pure r : StateT σ ProbComp _))
    simp only [_root_.bind_pure] at hstep
    rw [hstep, Generic.ProverStrategy.simulate_node, StateT.run_bind]
    rw [show (cast _ _ : StateT σ ProbComp _) =
        (Choice.map .focal .receiver (fun _ next => Generic.ProverStrategy.simulate impl next) <$>
          simulateQ impl prover) from rfl, StateT.run_map, bind_map_left]
    simp only [StateT.run_bind, bind_assoc, sourceRunTranscript]
    refine bind_congr fun ⟨continuations, s1⟩ => ?_
    have hq : (simulateQ (withChallenges impl draw)
        (QueryImpl.challengeWithCoins (ambient := ambient)
          (chal := challengeSpec plainRoles p') ⟨.inl (), rfl⟩)).run s1 =
        (·, s1) <$> draw ⟨.inl (), rfl⟩ := by
      simp only [QueryImpl.challengeWithCoins, QueryImpl.restrictRight_apply, withChallenges,
        QueryImpl.reassocRight_apply_inr]
      erw [simulateQ_spec_query]; rfl
    rw [hq, bind_map_left]
    refine bind_congr fun message => ?_
    have hr := sourceRunTranscript_eq_run_bind impl (rest ()) (continuations message)
      (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) s1
      (fun r => g ((⟨message, r.1.1⟩, r.1.2), r.2))
    rw [simulateQ_run_simulate_sampler] at hr
    erw [withChallenges_proverWithCoins_eq (protocol := rest ())] at hr
    simp only [Choice.map, StateT.run_pure, LawfulMonad.pure_bind] at hr ⊢
    have hdraw_eq :
        (fun c : ChallengeNode plainRoles (rest ()) =>
          simulateQ (withChallenges impl draw)
            (QueryImpl.challengeWithCoins (ambient := ambient)
              (chal := challengeSpec plainRoles (FreeM.liftBind (PlainPos.challenge C) rest))
              ⟨.inr ⟨(), c.val⟩, c.property⟩)) =
        (fun c =>
          simulateQ (withChallenges impl fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩)
            (QueryImpl.challengeWithCoins (ambient := ambient)
              (chal := challengeSpec plainRoles (rest ())) c)) := by
      funext c; erw [simulateQ_spec_query]
    exact (congrArg (fun d => (Interaction.TwoParty.Lens.run (rest ())
      ((continuations message).simulate impl) (sampler plainRoles (rest ()) d)).run s1 >>=
      fun z => g ((⟨message, z.1.1⟩, z.1.2.1), z.2)) hdraw_eq).trans hr
end StatefulBias
/-! ## Connecting hybrid handler to `hybridRunTranscript` -/
section HybridBridge
variable [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] [FinEnum U] [Nonempty U]
noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _
omit [VCVCompatible StmtIn] [DecidableEq U] [FinEnum U] [Nonempty U] in
/-- Routing `liftAmbient` through `hybridHandler` executes `world.withImports.impl` and leaves
the programmed edge list untouched. -/
private theorem hybridHandler_liftAmbient
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (unifSpec + ambient) α) (s : world.State) (l : PermutationProgram U) :
    (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
      (simulateQ TaggedProver.route (liftAmbient (StmtIn := StmtIn) (U := U) x))).run (s, l) =
    (fun z => (z.1, (z.2, l))) <$> (simulateQ world.withImports.impl x).run s := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure a => simp [liftAmbient, StateT.run_pure]
  | query_bind q k ih =>
    have hq : ∀ (t : (unifSpec + ambient).Domain),
        (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
          (simulateQ TaggedProver.route (liftAmbient (StmtIn := StmtIn) (U := U)
            (liftM (OracleSpec.query t))))).run (s, l) =
        (fun z => (z.1, (z.2, l))) <$> (world.withImports.impl t).run s := by
      rintro (t | t) <;>
        simp [liftAmbient, HybridHandler.hybridHandler, ProgrammingRoute.route,
          TaggedProver.route, StatefulOracle.withImports, OracleSpec.passthrough,
          Functor.map_map]
    have hstep : liftAmbient (StmtIn := StmtIn) (U := U) (liftM (OracleSpec.query q) >>= k) =
        liftAmbient (StmtIn := StmtIn) (U := U) (liftM (OracleSpec.query q)) >>=
          fun r => liftAmbient (StmtIn := StmtIn) (U := U) (k r) := by
      simp [liftAmbient, simulateQ_bind]
    rw [hstep, simulateQ_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind, hq q,
      bind_map_left]
    erw [simulateQ_spec_query]
    rw [StateT.run_bind, _root_.map_bind]
    exact bind_congr fun z => ih z.1 z.2
omit [VCVCompatible StmtIn] [DecidableEq U] [FinEnum U] [Nonempty U] in
/-- Routing normal forward calls through `hybridHandler` evaluates `p` without changing state. -/
private theorem hybridHandler_liftForward_normal
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α)
    (s : world.State) (l : PermutationProgram U) :
    (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
      (simulateQ TaggedProver.route
        (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) x))).run (s, l) =
    (fun r => (r, (s, l))) <$> simulateQ (fixedForward p) x := by
  induction x using OracleComp.inductionOn with
  | pure a => simp [liftForwardPermutation, StateT.run_pure]
  | query_bind q k ih =>
    exact (LawfulMonad.pure_bind _ _).trans (ih (p q))
omit [VCVCompatible StmtIn] [DecidableEq U] [FinEnum U] in
/-- Routing programmed forward calls through `hybridHandler` agrees with `runRecorded`. -/
private theorem hybridHandler_liftForward_program
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α)
    (s : world.State) (l : PermutationProgram U) :
    (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
      (simulateQ TaggedProver.routeProgram
        (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) x))).run (s, l) =ᵈ
    (fun r => (r.1, (s, l ++ r.2))) <$> runRecorded x := by
  induction x using OracleComp.inductionOn generalizing l with
  | pure a => rw [runRecorded_pure]; simp [liftForwardPermutation]
  | query_bind q f ih =>
    rw [runRecorded_bind]
    erw [runRecorded_query q]
    have hl : (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
        (simulateQ TaggedProver.routeProgram
          (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn)
            (liftM (OracleSpec.query q) >>= f)))).run (s, l) =ᵈ
      (($ᵗ CanonicalSpongeState U) >>= fun y =>
        (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
          (simulateQ TaggedProver.routeProgram
            (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) (f y)))).run
          (s, l ++ [(q, y)])) := by
      simp only [liftForwardPermutation, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      erw [simulateQ_spec_query]
      simp only [HybridHandler.hybridHandler, ProgrammingRoute.route,
        TaggedProver.routeProgram, QueryImpl.compose_apply]
      let qProg : OracleComp (ProgrammingRoute.Target (ambient := ambient)
          (StmtIn := StmtIn) (U := U)) (CanonicalSpongeState U) :=
        liftM (OracleSpec.query
          (spec := ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
          (Sum.inr (Sum.inr q)))
      let : MeasurableSpace (CanonicalSpongeState U) := ⊤
      have : MeasurableSingletonClass (CanonicalSpongeState U) := ⟨fun _ => trivial⟩
      let : MeasurableSpace (CanonicalSpongeState U × world.State × PermutationProgram U) := ⊤
      let tgt := ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U)
      let : MeasurableSpace (tgt.Range (Sum.inr (Sum.inr q))) := ⊤
      have hq_run :
          (simulateQ (HybridHandler.hybridHandler world hash p) qProg).run (s, l) =ᵈ
          (($ᵗ CanonicalSpongeState U : ProbComp _) >>= fun y =>
            pure (y, s, l ++ [(q, y)])) := by
        simp only [qProg, simulateQ_spec_query, HybridHandler.hybridHandler, StateT.run_mk,
          map_eq_bind_pure_comp, Function.comp_def]
        exact EvalDistEq.bind_left (m := ProbComp)
          (evalDistEq_iff_evalDist_eq.mpr
            (SampleableType.evalDist_uniformSample_inst_irrel _ _)) _
      let : MeasurableSpace (α × world.State × PermutationProgram U) := ⊤
      refine (EvalDistEq.bind_left (m := ProbComp) hq_run _).trans ?_
      rw [bind_assoc]
      have hflat :
          (($ᵗ CanonicalSpongeState U : ProbComp _) >>= fun y =>
            (pure (y, s, l ++ [(q, y)]) >>= fun p_1 =>
              (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
                (simulateQ TaggedProver.routeProgram
                  (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn)
                    (f p_1.1)))).run p_1.2)) =
          (($ᵗ CanonicalSpongeState U : ProbComp _) >>= fun y =>
            (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
              (simulateQ TaggedProver.routeProgram
                (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) (f y)))).run
              (s, l ++ [(q, y)])) :=
        bind_congr fun _ => LawfulMonad.pure_bind _ _
      exact (evalDistEq_iff_evalDist_eq.mpr (congrArg evalDist hflat)).trans
        (EvalDistEq.bind_left (m := ProbComp)
          (evalDistEq_iff_evalDist_eq.mpr
            (SampleableType.evalDist_uniformSample_inst_irrel _ _)) _)
    refine hl.trans ((EvalDistEq.bind_right (m := ProbComp) _ fun y =>
      ih y (l ++ [(q, y)])).trans ?_)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, LawfulMonad.pure_bind,
      List.append_assoc]
    refine EvalDistEq.bind_left (m := ProbComp) ?_ _
    let : MeasurableSpace (CanonicalSpongeState U) := ⊤
    exact evalDistEq_iff_evalDist_eq.mpr
      (SampleableType.evalDist_uniformSample_inst_irrel _ _)
omit [VCVCompatible StmtIn] [DecidableEq U] [FinEnum U] in
/-- Running `runProverSpongeTranscriptTagged` under `hybridHandler` and forgetting the recorded
program yields `hybridRunTranscript`. -/
private theorem hybridHandler_sponge_run (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) → {Out : Type} →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) → (s : world.State) → (l : PermutationProgram U) →
    (fun z => (z.1, z.2.1)) <$> (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ
        ProgrammingRoute.route)
      (runProverSpongeTranscriptTagged (StmtIn := StmtIn) protocol codec prover sponge)).run
      (s, l) =ᵈ
    hybridRunTranscript world.withImports.impl p protocol codec prover sponge s
  | .pure _, _, _, prover, _, s, l => by
    simp only [runProverSpongeTranscriptTagged, hybridRunTranscript, simulateQ_bind,
      StateT.run_bind, _root_.map_bind, hybridHandler_liftAmbient, bind_map_left,
      simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure]
    exact EvalDistEq.rfl
  | .liftBind (.message _) rest, codec, Out, prover, sponge, s, l => by
    rw [runProverSpongeTranscriptTagged, hybridRunTranscript]
    simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind,
      hybridHandler_liftAmbient, bind_map_left]
    refine EvalDistEq.bind_right (m := ProbComp) _ fun ⟨⟨message, nextProver⟩, s1⟩ => ?_
    dsimp only
    rw [simulateQ_bind, StateT.run_bind, hybridHandler_liftForward_normal, bind_map_left,
      _root_.map_bind]
    refine EvalDistEq.bind_right (m := ProbComp) _ fun next => ?_
    have ih := (hybridHandler_sponge_run world hash p (rest message) (codec.child message)
      nextProver next s1 l).bind_left
      (fun r => (pure ((⟨message, r.1.1⟩, r.1.2), r.2) :
        ProbComp ((Transcript (FreeM.liftBind (PlainPos.message _) rest) × _) × world.State)))
    rw [bind_map_left] at ih
    let tagOut := fun (x : Transcript (rest message) × Out) =>
      ((⟨message, x.1⟩, x.2) : Transcript (FreeM.liftBind (PlainPos.message _) rest) × Out)
    have hstep_eq : (fun z => (z.1, z.2.1)) <$> (do
        let a ← (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
          (runProverSpongeTranscriptTagged (rest message) (codec.child message)
            nextProver next)).run
          (s1, l)
        (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
          (pure (tagOut a.1))).run a.2) =
      ((simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
        (runProverSpongeTranscriptTagged (rest message) (codec.child message) nextProver next)).run
        (s1, l) >>= fun a => pure (tagOut a.1, a.2.1)) := by
      rw [_root_.map_bind]
      refine bind_congr fun a => ?_
      rw [simulateQ_pure, StateT.run_pure]
      rfl
    let : MeasurableSpace
        ((Transcript (FreeM.liftBind (PlainPos.message _) rest) × Out) × world.State) := ⊤
    refine EvalDistEq.trans ?_ ih
    refine evalDistEq_iff_evalDist_eq.mpr (congrArg evalDist ?_)
    refine (congrArg ((fun z :
        (Transcript (FreeM.liftBind (PlainPos.message _) rest) × Out) ×
          (world.State × PermutationProgram U) => (z.1, z.2.1)) <$> ·) ?_).trans hstep_eq
    rw [simulateQ_bind, StateT.run_bind]
  | .liftBind (.challenge _) rest, codec, _, prover, sponge, s, l => by
    simp only [runProverSpongeTranscriptTagged, hybridRunTranscript, simulateQ_bind,
      StateT.run_bind, _root_.map_bind, hybridHandler_liftAmbient, bind_map_left]
    refine EvalDistEq.bind_right (m := ProbComp) _ fun pair => ?_
    obtain ⟨continuations, s1⟩ := pair
    refine (EvalDistEq.bind_left (hybridHandler_liftForward_program world hash p _ s1 l) _).trans ?_
    simp only [bind_map_left, recordedSqueeze, bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right (m := ProbComp) _ fun result => ?_
    have ih := (hybridHandler_sponge_run world hash p (rest ()) (codec.child ())
      (continuations (codec.decode ⟨.inl (), rfl⟩ result.1.1)) result.1.2 s1
        (l ++ result.2)).bind_left
      (fun r => (pure ((⟨codec.decode ⟨.inl (), rfl⟩ result.1.1, r.1.1⟩, r.1.2), r.2) :
        ProbComp ((Transcript (.liftBind (.challenge _) rest) × _) × world.State)))
    simpa only [bind_map_left, simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure] using ih
end HybridBridge
/-! ## Quantitative completeness theorem -/
section Main
variable [VCVCompatible StmtIn] [VCVCompatible U] [FinEnum U] [Nonempty U]
noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _
noncomputable local instance : SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _
/-- Run the source verifier after a transcript-producing prover run, packaging the outcome
with the sent salt and prover-message path. -/
private def finishVerify {protocol : ProtocolSpec} {δ : Nat}
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (res : (Vector U δ × Transcript protocol) × (StmtOut × WitOut)) (s' : world.State) :
    ProbComp (Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol))
      (fun _ => StmtOut × WitOut) StmtOut) := do
  let verdict ← (simulateQ world.withImports.impl
    (liftComp (R.verifier.verify stmt res.1.2).run (unifSpec + ambient))).run' s'
  pure (ofOutcome res.1.1 ⟨res.1.2, res.2, verdict⟩)
omit [FinEnum U] in
/-- Capacity-collision bad-table bound for the first hybrid endpoint from an empty chooser. -/
private theorem hop1_bad_bound {protocol : ProtocolSpec} {δ : Nat}
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (sampleSalt : ProbComp (Vector U δ))
    (stmt : StmtIn) (wit : WitIn) (H : Nat)
    (hBudget : Codec.HasHonestBudget protocol codec H)
    (s : world.State)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    let T : Nat := rateBlocks U δ + H
    let core := (simulateQ (FixedWorld.route hash)
      (simulateQ ProgrammingRoute.route
        (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt
          (R.prover stmt wit)))).run s
    Pr{let z ← Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world) core}[
        ¬KilledMass.Good z.1.2] ≤
      ((T ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U) := by
  intro T core
  have hbad1 := LazyTable.hybrid_bad_eq_history_bad (FixedWorld.auxImpl world) core
  rw [hbad1]
  unfold LazyTable.completed
  refine (FirstHybridBound.prEvent_bind_le_of_outputs _ _
    (fun z => ¬KilledMass.Good (EagerTable.tables
      (CapacityMonitor.toHistory z.2.1 z.2.2))) _ ?_).trans ?_
  · intro z _ w hw hbad
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨_, -, rfl⟩ := hw
    exact hbad
  have heq_log := logImpl_withQueryLog_erase (FixedWorld.auxImpl world) core
    (PermutationTrace.emptyTrace, [])
  let mLog := (simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world))
    core.withQueryLog).run (PermutationTrace.emptyTrace, [])
  let mPlain := (simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world)) core).run
    (PermutationTrace.emptyTrace, [])
  let badH := fun w : (((Vector U δ × Transcript protocol) × (StmtOut × WitOut)) ×
      world.State) × LazyTable.State (CanonicalSpongeState U) =>
    ¬KilledMass.Good (EagerTable.tables (CapacityMonitor.toHistory w.2.1 w.2.2))
  have hm : Pr{let w ← (fun z => (z.1.1, z.2)) <$> mLog}[badH w] =
      Pr{let z ← mLog}[badH (z.1.1, z.2)] :=
    prEvent_map mLog (fun z => (z.1.1, z.2)) badH
  have hpr_log : Pr{let z ← mLog}[badH (z.1.1, z.2)] = Pr{let w ← mPlain}[badH w] := by
    have : mPlain = (fun z => (z.1.1, z.2)) <$> mLog := heq_log.symm
    rw [this]
    exact hm.symm
  refine hpr_log.le.trans ?_
  have hproj := map_path_runProverFromStartTranscriptTagged codec
    (liftM sampleSalt) stmt (R.prover stmt wit)
  have hmap_bad :
      Pr{let z ← (simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world)) core).run
          (PermutationTrace.emptyTrace, [])}[
        ¬KilledMass.Good (EagerTable.tables (CapacityMonitor.toHistory z.2.1 z.2.2))] =
      Pr{let z ← (simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world))
          ((simulateQ (FixedWorld.route hash)
            (simulateQ ProgrammingRoute.route
              (TaggedProver.runProverFromStartTagged codec (liftM sampleSalt) stmt
                (R.prover stmt wit)))).run s)).run
          (PermutationTrace.emptyTrace, [])}[
        ¬KilledMass.Good (EagerTable.tables (CapacityMonitor.toHistory z.2.1 z.2.2))] := by
    rw [← hproj, simulateQ_map, simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map,
      prEvent_map]
  rw [hmap_bad]
  have hH : (TaggedProver.runProverFromStartTagged codec (liftM sampleSalt) stmt
      (R.prover stmt wit)).IsQueryBoundP (fun q => q.isRight = true) T :=
    HonestBudget.runProverFromStartTagged_bound codec H hBudget _ stmt (R.prover stmt wit)
  simpa only [sq] using FirstHybridBound.prover_bad_le_empty_chooser world hash protocol codec
    stmt (liftM sampleSalt) (R.prover stmt wit) T hH s (PermutationTrace.emptyTrace, [])
    rfl rfl

omit [VCVCompatible StmtIn] [FinEnum U] in
/-- Identify the eager hybrid endpoint (followed by `finishVerify`) with `hybridRunTranscript`. -/
private theorem hhyb_eq_hybRun {protocol : ProtocolSpec} {δ : Nat}
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (sampleSalt : ProbComp (Vector U δ))
    (stmt : StmtIn) (wit : WitIn) (s : world.State)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    let core := (simulateQ (FixedWorld.route hash)
      (simulateQ ProgrammingRoute.route
        (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt
          (R.prover stmt wit)))).run s
    let post := fun z : ((((Vector U δ × Transcript protocol) × (StmtOut × WitOut)) ×
        world.State) × KilledProgramming.Tables (CanonicalSpongeState U)) ×
        Equiv.Perm (CanonicalSpongeState U) => finishVerify R world stmt z.1.1.1 z.1.1.2
    (Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world) core >>= post) =ᵈ (do
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      let salt ← sampleSalt
      let sp0 := evalWithAnswerFn hash (_root_.DuplexSponge.start stmt)
      let sp ← simulateQ (fixedForward p) (sp0.absorb salt.toList)
      let r ← hybridRunTranscript world.withImports.impl p protocol codec
        (R.prover stmt wit) sp s
      finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2) := by
  intro core post
  unfold Endpoints.eagerHybridWithAux Endpoints.eagerHybridFinishWithAux
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun p => ?_
  have hbridge : ∀ q s' t',
      (fun z => (z.1.1, (z.1.2, z.2.programmed))) <$>
        (simulateQ (Endpoints.withAuxTotal (FixedWorld.auxImpl world)
          (Endpoints.eagerHybridImpl p)) ((FixedWorld.route hash q).run s')).run t' =
      (HybridHandler.hybridHandler world hash p q).run (s', t'.programmed) := by
    rintro ((priv | (amb | st)) | ((x | y) | x)) s' t' <;>
      simp [FixedWorld.route, HybridHandler.hybridHandler, Endpoints.withAuxTotal,
        Endpoints.eagerHybridImpl, FixedWorld.auxImpl,
        KilledProgramming.Tables.recordNormal, KilledProgramming.Tables.recordProgram]
  have hnest : ∀ {α : Type} (oa : OracleComp (ProgrammingRoute.Target
        (ambient := ambient) (StmtIn := StmtIn) (U := U)) α)
      (s' : world.State) (t' : KilledProgramming.Tables (CanonicalSpongeState U)),
      (fun z => (z.1.1, (z.1.2, z.2.programmed))) <$>
        (simulateQ (Endpoints.withAuxTotal (FixedWorld.auxImpl world)
          (Endpoints.eagerHybridImpl p))
          ((simulateQ (FixedWorld.route hash) oa).run s')).run t' =
      (simulateQ (HybridHandler.hybridHandler world hash p) oa).run (s', t'.programmed) := by
    intro α oa s' t'
    induction oa using OracleComp.inductionOn generalizing s' t' with
    | pure x => simp [StateT.run_pure]
    | query_bind q f ih =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, _root_.map_bind]
      rw [← hbridge q s' t', bind_map_left]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
  have h0 := hnest (simulateQ ProgrammingRoute.route
    (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt (R.prover stmt wit)))
    s Endpoints.emptyTables
  have h0_eq : (fun z => (z.1.1, z.1.2)) <$>
      (simulateQ (Endpoints.withAuxTotal (FixedWorld.auxImpl world)
        (Endpoints.eagerHybridImpl p)) core).run Endpoints.emptyTables =
      (fun z => (z.1, z.2.1)) <$>
        (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
          (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt
            (R.prover stmt wit))).run (s, []) := by
    have hproj := congrArg ((fun w => (w.1, w.2.1)) <$> ·) h0
    simp only [Functor.map_map] at hproj
    have hcomp : simulateQ (HybridHandler.hybridHandler world hash p)
        (simulateQ ProgrammingRoute.route
          (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt
            (R.prover stmt wit))) =
      simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
        (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt
          (R.prover stmt wit)) := (QueryImpl.simulateQ_compose _ _ _).symm
    rw [hcomp] at hproj
    exact hproj
  have hl : (simulateQ (Endpoints.withAuxTotal (FixedWorld.auxImpl world)
      (Endpoints.eagerHybridImpl p)) core).run Endpoints.emptyTables >>=
      (fun z => finishVerify R world stmt z.1.1 z.1.2) =
    ((fun z => (z.1, z.2.1)) <$>
      (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
        (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt
          (R.prover stmt wit))).run (s, [])) >>=
      (fun r => finishVerify R world stmt r.1 r.2) := by
    rw [← h0_eq, bind_map_left]
  change ((simulateQ (Endpoints.withAuxTotal (FixedWorld.auxImpl world)
      (Endpoints.eagerHybridImpl p)) core).run Endpoints.emptyTables >>=
      fun z => finishVerify R world stmt z.1.1 z.1.2) =ᵈ _
  rw [hl]
  simp only [runProverFromStartTranscriptTagged, simulateQ_bind, StateT.run_bind,
    _root_.map_bind]
  have hstart : (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
      (simulateQ TaggedProver.route
        (liftM (_root_.DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run (s, []) =
    pure (evalWithAnswerFn hash (_root_.DuplexSponge.start stmt), (s, [])) := by
    unfold _root_.DuplexSponge.start
    simp only [_root_.liftM_bind, _root_.liftM_pure, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      evalWithAnswerFn_query]
    rfl
  rw [hstart, LawfulMonad.pure_bind]
  have hsalt : (simulateQ (HybridHandler.hybridHandler world hash p ∘ₛ ProgrammingRoute.route)
      (simulateQ TaggedProver.route (liftAmbient (StmtIn := StmtIn) (U := U)
        (liftM sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))))).run (s, []) =
    (fun salt => (salt, (s, []))) <$> sampleSalt := by
    rw [hybridHandler_liftAmbient, run_withImports_liftM_probComp, Functor.map_map]
  rw [hsalt, bind_map_left]
  simp only [bind_assoc]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun salt => ?_
  rw [hybridHandler_liftForward_normal, bind_map_left]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun sp => ?_
  have hsp := (hybridHandler_sponge_run world hash p protocol codec
    (R.prover stmt wit) sp s []).bind_left
    (fun r => finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2)
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure,
    LawfulMonad.pure_bind] at hsp ⊢
  exact hsp

/-- Fixed `(s, hash)` completeness lower bound over a random permutation and private-coin salt. -/
private theorem fixedPair_bound {protocol : ProtocolSpec} {δ : Nat}
    {WitIn StmtOut WitOut : Type}
    [sampleU : SampleableType U]
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (sampleSalt : ProbComp (Vector U δ))
    (outputRelation : Set (StmtOut × WitOut))
    (stmt : StmtIn) (wit : WitIn)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat)
    (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec)
    (s : world.State)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    let OutRes := Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol))
      (fun _ => StmtOut × WitOut) StmtOut
    let SrcRes := Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut
    let Pout : OutRes → Prop := OutputJudgement.ofPair.honest outputRelation
    let Psrc : SrcRes → Prop := OutputJudgement.ofPair.honest outputRelation
    let T : Nat := rateBlocks U δ + H
    let capTerm : ℝ≥0∞ := min 1 (((T ^ 2 : ℕ) : ℝ≥0∞) /
      (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U))
    let drawUniform : (c : ChallengeNode plainRoles protocol) →
        ProbComp (challengeSpec plainRoles protocol c) :=
      fun c => $ᵗ (challengeSpec plainRoles protocol c)
    let srcVerify (r : (Transcript protocol × (StmtOut × WitOut)) × world.State) :
        ProbComp SrcRes := do
      let verdict ← (simulateQ world.withImports.impl
        (liftComp (R.verifier.verify stmt r.1.1).run (unifSpec + ambient))).run' r.2
      pure (⟨r.1.1, r.1.2, verdict⟩ : SrcRes)
    let srcRun : ProbComp SrcRes := do
      let r ← (simulateQ (withChallenges world.withImports.impl drawUniform)
        (Interaction.TwoParty.Lens.run protocol
          ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol QueryImpl.challengeWithCoins))).run s
      srcVerify ((r.1.1, r.1.2.1), r.2)
    Pr{let o ← (do
        let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
        let salt ← sampleSalt
        let r ← (simulateQ world.withImports.impl
          (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
            (fixedSpongeStart (hash, p) stmt salt))).run s
        finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2)}[Pout o] ≥
      Pr{let o ← srcRun}[Psrc o] - (capTerm + (bias.total : ℝ≥0∞)) := by
  classical
  intro OutRes SrcRes Pout Psrc T capTerm drawUniform srcVerify srcRun
  let : MeasurableSpace OutRes := ⊤
  let : MeasurableSpace SrcRes := ⊤
  let core := (simulateQ (FixedWorld.route hash)
    (simulateQ ProgrammingRoute.route
      (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt
        (R.prover stmt wit)))).run s
  let realEnd := Endpoints.eagerRealWithAux (FixedWorld.auxImpl world) core
  let hybEnd := Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world) core
  let post := fun z : ((((Vector U δ × Transcript protocol) × (StmtOut × WitOut)) ×
      world.State) × KilledProgramming.Tables (CanonicalSpongeState U)) ×
      Equiv.Perm (CanonicalSpongeState U) => finishVerify R world stmt z.1.1.1 z.1.1.2
  have hhop1_bad : Pr{let z ← hybEnd}[¬KilledMass.Good z.1.2] ≤
      ((T ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U) :=
    hop1_bad_bound R world codec sampleSalt stmt wit H hBudget s hash
  have hhop1_tv : discreteTVDist (hybEnd >>= post) (realEnd >>= post) ≤ capTerm.toReal := by
    refine (discreteTVDist.bind_le _ _ post).trans ?_
    by_cases h1 : (((T ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) ≤ 1
    · have hcap_eq : capTerm =
          ((T ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U) := min_eq_right h1
      rw [hcap_eq]
      have hcmp := Comparison.tvDist_eagerWithAux_le_bad (FixedWorld.auxImpl world) core
      have hfin : ((T ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U) ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ (by simp))
      exact hcmp.trans (ENNReal.toReal_mono hfin hhop1_bad)
    · have hcap_eq : capTerm = 1 := min_eq_left (le_of_not_ge h1)
      rw [hcap_eq, ENNReal.toReal_one]
      exact discreteTVDist.le_one _ _
  have hreal_eq : realEnd >>= post = (do
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      let salt ← sampleSalt
      let r ← (simulateQ world.withImports.impl
        (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
          (fixedSpongeStart (hash, p) stmt salt))).run s
      finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2) := by
    have hp := congrArg (· >>= fun z => finishVerify R world stmt z.1.1 z.1.2)
      (FixedWorld.eagerReal_project (FixedWorld.auxImpl world) core)
    simp only [bind_map_left, bind_assoc] at hp
    change (realEnd >>= post) = _ at hp
    rw [hp]
    refine bind_congr fun p => ?_
    rw [FixedWorld.program_real, fixedSource_runProverFromStartTranscriptTagged]
    simp only [bind_assoc, LawfulMonad.pure_bind]
  let hybRun := do
    let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
    let salt ← sampleSalt
    let sp0 := evalWithAnswerFn hash (_root_.DuplexSponge.start stmt)
    let sp ← simulateQ (fixedForward p) (sp0.absorb salt.toList)
    let r ← hybridRunTranscript world.withImports.impl p protocol codec (R.prover stmt wit) sp s
    finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2
  have hhyb_eq : hybEnd >>= post =ᵈ hybRun :=
    hhyb_eq_hybRun R world codec sampleSalt stmt wit s hash
  have hstart_squeezePos :
      (evalWithAnswerFn hash (_root_.DuplexSponge.start (U := U)
        (C := CanonicalSpongeState U) stmt)).squeezePos = Fin.last (SpongeSize.R U) := by
    unfold _root_.DuplexSponge.start
    simp
  let srcWithSalt : ProbComp OutRes := do
    let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
    let salt ← sampleSalt
    let sp0 := evalWithAnswerFn hash (_root_.DuplexSponge.start stmt)
    let _ ← simulateQ (fixedForward p) (sp0.absorb salt.toList)
    let r ← sourceRunTranscript world.withImports.impl protocol (R.prover stmt wit)
      drawUniform s
    finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2
  have hhop2_tv : discreteTVDist hybRun srcWithSalt ≤ (bias.total : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (bias.total : ℝ) := NNReal.coe_nonneg _
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun p => ?_
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun salt => ?_
    refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun sp hsp => ?_
    refine (discreteTVDist.bind_le _ _ _).trans ?_
    have hsp_pos : sp.squeezePos = Fin.last (SpongeSize.R U) :=
      absorb_squeezePos p salt.toList _ (Or.inr hstart_squeezePos) sp hsp
    refine hybridRunTranscript_tv_sourceRunTranscript_le
      world.withImports.impl p protocol codec (R.prover stmt wit)
      drawUniform sp s bias.bound bias.allowances (fun node => ?_) bias.covers
      hrounds.alternates hrounds.messagePositive (fun _ => hsp_pos)
    refine (le_of_eq (discreteTVDist.comm _ _)).trans ?_
    refine (le_of_eq ?_).trans (bias.decode_isBiased node)
    refine discreteTVDist.congr_evalDistEq EvalDistEq.rfl (EvalDistEq.map_congr _ ?_)
    let : MeasurableSpace (Vector U (codec.challengeSize node)) := ⊤
    exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)
  have hsrc_salt_eq : Pr{let o ← srcWithSalt}[Pout o] =
      Pr{let o ← (sourceRunTranscript world.withImports.impl protocol (R.prover stmt wit)
        drawUniform s >>= srcVerify)}[Psrc o] := by
    have hdrop : Pr{let o ← srcWithSalt}[Pout o] =
        Pr{let o ← (do
          let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
          let salt ← sampleSalt
          let sp0 := evalWithAnswerFn hash (_root_.DuplexSponge.start stmt)
          let _ ← simulateQ (fixedForward p) (sp0.absorb salt.toList)
          let r ← sourceRunTranscript world.withImports.impl protocol (R.prover stmt wit)
            drawUniform s
          srcVerify r)}[Psrc o] := by
      unfold srcWithSalt finishVerify srcVerify
      simp only [prEvent_probComp_bind]
      refine tsum_congr fun p => congrArg (_ * ·) (tsum_congr fun salt => congrArg (_ * ·)
        (tsum_congr fun sp => congrArg (_ * ·) (tsum_congr fun r => congrArg (_ * ·) ?_)))
      simp only [prEvent_pure]
      rfl
    rw [hdrop]
    have heq_dist : (do
        let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
        let salt ← sampleSalt
        let sp0 := evalWithAnswerFn hash (_root_.DuplexSponge.start stmt)
        let _ ← simulateQ (fixedForward p) (sp0.absorb salt.toList)
        let r ← sourceRunTranscript world.withImports.impl protocol (R.prover stmt wit)
          drawUniform s
        srcVerify r) =ᵈ
      (sourceRunTranscript world.withImports.impl protocol (R.prover stmt wit)
        drawUniform s >>= srcVerify) := by
      refine (EvalDistEq.bind_right (m := ProbComp) _ fun _ => ?_).trans
        (OracleComp.EvalDistEq.bind_const _ _)
      refine (EvalDistEq.bind_right (m := ProbComp) _ fun _ => ?_).trans
        (OracleComp.EvalDistEq.bind_const _ _)
      exact OracleComp.EvalDistEq.bind_const _ _
    exact heq_dist.prEvent_eq Psrc
  have hsrc_eq_pr : Pr{let o ← srcRun}[Psrc o] =
      Pr{let o ← (sourceRunTranscript world.withImports.impl protocol (R.prover stmt wit)
        drawUniform s >>= srcVerify)}[Psrc o] := by
    have heq := sourceRunTranscript_eq_run_bind world.withImports.impl protocol
      (R.prover stmt wit) drawUniform s srcVerify
    exact congrArg (fun m => Pr{let o ← m}[Psrc o]) heq
  have hreal_ge : Pr{let o ← realEnd >>= post}[Pout o] +
      (capTerm + (bias.total : ℝ≥0∞)) ≥ Pr{let o ← srcRun}[Psrc o] := by
    have h1 := prEvent_le_of_discreteTVDist_le (hybEnd >>= post) (realEnd >>= post) Pout
      hhop1_tv le_rfl
    have h2' : discreteTVDist srcWithSalt hybRun ≤ (bias.total : ℝ) := by
      rw [discreteTVDist.comm]; exact hhop2_tv
    have h2 := prEvent_le_of_discreteTVDist_le srcWithSalt hybRun Pout h2' le_rfl
    have hhyb_pr : Pr{let o ← hybEnd >>= post}[Pout o] = Pr{let o ← hybRun}[Pout o] :=
      hhyb_eq.prEvent_eq Pout
    have hcap_eq : ENNReal.ofReal capTerm.toReal = capTerm :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    have hbias_eq : ENNReal.ofReal (bias.total : ℝ) = (bias.total : ℝ≥0∞) :=
      ENNReal.ofReal_coe_nnreal
    rw [hsrc_eq_pr, ← hsrc_salt_eq]
    calc
      Pr{let o ← srcWithSalt}[Pout o]
          ≤ Pr{let o ← hybRun}[Pout o] + ENNReal.ofReal (bias.total : ℝ) := h2
      _ = Pr{let o ← hybEnd >>= post}[Pout o] + (bias.total : ℝ≥0∞) := by
            rw [hhyb_pr, hbias_eq]
      _ ≤ (Pr{let o ← realEnd >>= post}[Pout o] + ENNReal.ofReal capTerm.toReal) +
            (bias.total : ℝ≥0∞) := add_le_add h1 le_rfl
      _ = Pr{let o ← realEnd >>= post}[Pout o] + (capTerm + (bias.total : ℝ≥0∞)) := by
            rw [hcap_eq, add_assoc]
  rw [← hreal_eq]
  exact tsub_le_iff_right.mpr hreal_ge

omit [FinEnum U] [Nonempty U] in
/-- Executing the compiled verifier under `fixedWorldHandler` reconstructs the transcript from
`completeSponge` and invokes the source verifier. -/
private theorem verify_fixed_eq {protocol : ProtocolSpec} {δ : Nat}
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (stmt : StmtIn)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (salt : Vector U δ) (path : Path protocol) (s' : world.State) :
    (simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (liftComp ((Verifier.duplexSpongeFiatShamir R.verifier codec δ).verify
        stmt ⟨(salt, path), ()⟩).run
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s' =
    (simulateQ world.withImports.impl
      (liftComp (R.verifier.verify stmt
        (evalWithAnswerFn (fwdImpl p)
          (completeSponge protocol codec path
            (fixedSpongeStart (hash, p) stmt salt))).1.val).run
        (unifSpec + ambient))).run s' := by
  have hlift : simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (liftComp
        (liftComp (simulateQ
          (QueryImpl.id' (ambient + duplexSpongeForwardOracle StmtIn U)).restrictRight
          (completeFromStart protocol codec stmt salt path))
          (ambient + duplexSpongeOracle StmtIn U))
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) =
    pure (evalWithAnswerFn (⟨fun
      | .inl st => hash st
      | .inr x => p x⟩ : QueryImpl (duplexSpongeForwardOracle StmtIn U) Id)
      (completeFromStart protocol codec stmt salt path)) := by
    rw [← simulateQ_pure_eq_evalWithAnswerFn]
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    rintro (q | q) <;> rfl
  have hcf : (simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (liftComp
        (liftComp (simulateQ
          (QueryImpl.id' (ambient + duplexSpongeForwardOracle StmtIn U)).restrictRight
          (completeFromStart protocol codec stmt salt path))
          (ambient + duplexSpongeOracle StmtIn U))
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s' =
    pure (evalWithAnswerFn (fwdImpl p)
      (completeSponge protocol codec path (fixedSpongeStart (hash, p) stmt salt)), s') := by
    rw [hlift, StateT.run_pure]
    congr 2
    simp only [completeFromStart, evalWithAnswerFn_bind, ← liftComp_eq_liftM,
      liftComp_def, evalWithAnswerFn_simulateQ, fixedSpongeStart]
    rfl
  simp only [Verifier.duplexSpongeFiatShamir, Verifier.liftWorld,
    Verifier.duplexSpongeFiatShamirForward, OptionT.run_mk, liftComp_bind,
    simulateQ_bind, StateT.run_bind]
  have hpe : ProtocolSpec.narg.pathEquiv (Generic.Transcript.path
      (⟨(salt, path), ()⟩ : Transcript (ProtocolSpec.narg (Proof U δ protocol)))) =
      (salt, path) := rfl
  rw [hpe]
  refine (congrArg (· >>= _) (?_ : _ = pure
    (evalWithAnswerFn (fwdImpl p)
      (completeSponge protocol codec path
        (fixedSpongeStart (hash, p) stmt salt)), s'))).trans ?_
  · rw [← hcf]
    congr 1
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    rintro (q | q) <;> rfl
  · rw [LawfulMonad.pure_bind]
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 2

omit [FinEnum U] [Nonempty U] in
/-- Expand the compiled random-sponge experiment into an average over `(s, hash, p, salt)`. -/
private theorem hexp_real_eq {protocol : ProtocolSpec} {δ : Nat}
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (sampleSalt : ProbComp (Vector U δ))
    (stmt : StmtIn) (wit : WitIn) :
    ((world.prod (randomSpongeOracle StmtIn U)).prod (.fresh _)).experiment
      ((Reduction.duplexSpongeFiatShamir R codec δ (liftM sampleSalt)).runOutcome stmt wit) =
    (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      let salt ← sampleSalt
      let r ← (simulateQ world.withImports.impl
        (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
          (fixedSpongeStart (hash, p) stmt salt))).run s
      finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2) := by
  let OutRes := Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol))
    (fun _ => StmtOut × WitOut) StmtOut
  rw [Interactive.Reduction.runOutcome, NARG.Verifier.runWithCoins_eq,
    ProtocolSpec.narg.experiment_prod (world.prod (randomSpongeOracle StmtIn U))
      (.fresh _) PUnit.unit rfl]
  unfold StatefulOracle.experiment StatefulOracle.runGame
  simp only [StateT.run'_eq]
  have hinit : (world.prod (randomSpongeOracle StmtIn U)).init = (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      pure (s, (hash, p))) := by
    change (do
      let s ← world.init
      let f ← DuplexSpongeOracleFamily.sample StmtIn U
      pure (s, f)) = _
    rw [DuplexSpongeOracleFamily.sample_eq]
    simp only [bind_assoc, LawfulMonad.pure_bind]
  simp only [DuplexSpongeOracleFamily.sample_eq, bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun s => bind_congr fun hash => bind_congr fun p => ?_
  let body : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) OutRes := do
    let ⟨proof, finish⟩ ←
      (Reduction.duplexSpongeFiatShamir R codec δ (liftM sampleSalt)).prover stmt wit
    let out ← finish
    let verdict ← liftComp
      ((Verifier.duplexSpongeFiatShamir R.verifier codec δ).verify stmt ⟨proof, ()⟩).run
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
    pure (⟨⟨proof, ()⟩, out, verdict⟩ : OutRes)
  have hfix : Prod.fst <$> (simulateQ
      (idealWorldWith world).toStatefulOracle.withImports.impl body).run (s, (hash, p)) =
    Prod.fst <$> (simulateQ (FixedWorld.fixedWorldHandler world hash p) body).run s := by
    have h := congrArg (Prod.fst <$> ·) (FixedWorld.idealWorld_fixed_run world hash p body s)
    rw [h]
    erw [Functor.map_map]
  change Prod.fst <$> (simulateQ
    (idealWorldWith world).toStatefulOracle.withImports.impl body).run (s, (hash, p)) = _
  rw [hfix]
  have hstart_f : (simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (liftM (_root_.DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
        OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) _)).run s =
    pure (evalWithAnswerFn hash (_root_.DuplexSponge.start stmt), s) := by
    unfold _root_.DuplexSponge.start
    simp only [_root_.liftM_bind, _root_.liftM_pure, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      evalWithAnswerFn_query]
    rfl
  have hsalt_f : (simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (liftAmbient (StmtIn := StmtIn) (U := U)
        (liftM sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)))).run s =
    (·, s) <$> sampleSalt := by
    have h1 : simulateQ (FixedWorld.fixedWorldHandler world hash p)
        (liftAmbient (StmtIn := StmtIn) (U := U)
          (liftM sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))) =
      simulateQ world.withImports.impl
        (liftM sampleSalt : OracleComp (unifSpec + ambient) _) := by
      induction (liftM sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
          using OracleComp.inductionOn with
      | pure a => rfl
      | query_bind q k ih =>
        simp only [liftAmbient, simulateQ_bind, simulateQ_spec_query]
        rcases q with q | q <;> (dsimp only; erw [simulateQ_spec_query]; exact bind_congr ih)
    rw [h1, run_withImports_liftM_probComp]
  have hfwd_f : ∀ {α : Type}
      (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α)
      (st : world.State),
      (simulateQ (FixedWorld.fixedWorldHandler world hash p)
        (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) x)).run st =
      pure (evalWithAnswerFn (fwdImpl p) x, st) := by
    intro α x st
    induction x using OracleComp.inductionOn with
    | pure a => rfl
    | query_bind q k ih =>
      simp only [liftForwardPermutation, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, evalWithAnswerFn_bind]
      exact (LawfulMonad.pure_bind _ _).trans (ih (p q))
  have hprover_f : (simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (runProverFromStart codec (liftM sampleSalt) stmt (R.prover stmt wit))).run s =
    (do
      let salt ← sampleSalt
      let r ← (simulateQ world.withImports.impl
        (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
          (fixedSpongeStart (hash, p) stmt salt))).run s
      pure (((salt, r.1.1.path), r.1.2), r.2)) := by
    unfold runProverFromStart
    simp only [simulateQ_bind, StateT.run_bind, hstart_f, LawfulMonad.pure_bind,
      hsalt_f, bind_map_left]
    refine bind_congr fun salt => ?_
    rw [hfwd_f, LawfulMonad.pure_bind]
    let ans := DuplexSpongeOracleFamily.realizationAnswer (hash, p)
    have htr := simulateQ_runProverSponge_eq_map world.withImports.impl
      ans protocol codec (R.prover stmt wit)
      (fixedSpongeStart (hash, p) stmt salt)
    have hf_eq : fixedSpongeImpl world.withImports.impl ans =
        FixedWorld.fixedWorldHandler world hash p := by
      ext q
      rcases q with q | q | (q | q | q) <;> rfl
    rw [hf_eq] at htr
    dsimp only [fixedSpongeStart] at htr
    erw [htr, StateT.run_map, bind_map_left]
    simp only [simulateQ_pure, StateT.run_pure, fixedForwardImpl, fixedSpongeStart]
    rfl
  have hverify_f := verify_fixed_eq (δ := δ) R world codec stmt hash p
  have hbody : (simulateQ (FixedWorld.fixedWorldHandler world hash p) body).run s =
    (do
      let salt ← sampleSalt
      let r ← (simulateQ world.withImports.impl
        (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
          (fixedSpongeStart (hash, p) stmt salt))).run s
      let verdict ← (simulateQ world.withImports.impl
        (liftComp (R.verifier.verify stmt r.1.1).run (unifSpec + ambient))).run r.2
      pure (ofOutcome salt ⟨r.1.1, r.1.2, verdict.1⟩, verdict.2)) := by
    dsimp only [body, Reduction.duplexSpongeFiatShamir]
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc, hprover_f]
    refine bind_congr fun salt => ?_
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
    rw [LawfulMonad.pure_bind]
    erw [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    dsimp only
    rw [LawfulMonad.pure_bind, simulateQ_bind, StateT.run_bind, hverify_f]
    have htr_mem : r.1 ∈ support (runProverTranscript (fwdImpl p) protocol codec
        (R.prover stmt wit) (fixedSpongeStart (hash, p) stmt salt)) := by
      have hsub : ∀ {α : Type} (oa : OracleComp (unifSpec + ambient) α) (st : world.State)
          (z : α × world.State),
          z ∈ support ((simulateQ world.withImports.impl oa).run st) → z.1 ∈ support oa := by
        intro α oa st z hz
        induction oa using OracleComp.inductionOn generalizing st with
        | pure a =>
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          rw [hz]
          simp
        | query_bind q k ih =>
          simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz ⊢
          obtain ⟨⟨v, st'⟩, _, hz'⟩ := hz
          exact ⟨v, mem_support_query q v, ih v st' hz'⟩
      exact hsub _ s r hr
    rw [completeSponge_eq_of_mem_support_runProverTranscript (fwdImpl p)
      protocol codec (R.prover stmt wit) (fixedSpongeStart (hash, p) stmt salt) htr_mem]
    simp only [ofOutcome]
    exact bind_congr fun _ => rfl
  rw [hbody]
  simp only [finishVerify, StateT.run'_eq, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_def, LawfulMonad.pure_bind]

omit [VCVCompatible StmtIn] in
/-- Expand the source experiment into an initial-state draw followed by `withChallenges`. -/
private theorem hexp_src_eq {protocol : ProtocolSpec}
    {WitIn StmtOut WitOut : Type}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (wit : WitIn) :
    let SrcRes := Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut
    let drawUniform : (c : ChallengeNode plainRoles protocol) →
        ProbComp (challengeSpec plainRoles protocol c) :=
      fun c => $ᵗ (challengeSpec plainRoles protocol c)
    (world.prod (.fresh _)).experiment (R.runOutcome stmt wit) =
    world.init >>= fun s => (do
      let r ← (simulateQ (withChallenges world.withImports.impl drawUniform)
        (Interaction.TwoParty.Lens.run protocol
          ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol QueryImpl.challengeWithCoins))).run s
      let verdict ← (simulateQ world.withImports.impl
        (liftComp (R.verifier.verify stmt r.1.1).run (unifSpec + ambient))).run' r.2
      pure (⟨r.1.1, r.1.2.1, verdict⟩ : SrcRes)) := by
  intro SrcRes drawUniform
  let srcVerify (r : (Transcript protocol × (StmtOut × WitOut)) × world.State) :
      ProbComp SrcRes := do
    let verdict ← (simulateQ world.withImports.impl
      (liftComp (R.verifier.verify stmt r.1.1).run (unifSpec + ambient))).run' r.2
    pure (⟨r.1.1, r.1.2, verdict⟩ : SrcRes)
  let srcRun (s : world.State) : ProbComp SrcRes := do
    let r ← (simulateQ (withChallenges world.withImports.impl drawUniform)
      (Interaction.TwoParty.Lens.run protocol
        ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
        (sampler plainRoles protocol QueryImpl.challengeWithCoins))).run s
    srcVerify ((r.1.1, r.1.2.1), r.2)
  unfold StatefulOracle.experiment StatefulOracle.runGame
  simp only [StateT.run'_eq]
  have hinit : (world.prod (.fresh (challengeSpec plainRoles protocol))).init =
      (fun s => (s, PUnit.unit)) <$> world.init := by
    change (do let s ← world.init; let u ← pure PUnit.unit; pure (s, u)) = _
    simp [map_eq_bind_pure_comp]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, LawfulMonad.pure_bind]
  refine bind_congr fun s => ?_
  have hbridge : ∀ {α : Type}
      (oa : OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) α)
      (st : world.State),
      (fun z => (z.1, z.2.1)) <$> (simulateQ
        (world.prod (.fresh (challengeSpec plainRoles protocol))).withImports.impl oa).run
          (st, PUnit.unit) =
      (simulateQ (withChallenges world.withImports.impl drawUniform) oa).run st := by
    intro α oa st
    induction oa using OracleComp.inductionOn generalizing st with
    | pure a => simp [StateT.run_pure]
    | query_bind q k ih =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, _root_.map_bind]
      have hq : ∀ (t : (unifSpec + (ambient + challengeSpec plainRoles protocol)).Domain),
          (fun z => (z.1, z.2.1)) <$>
            ((world.prod (.fresh (challengeSpec plainRoles protocol))).withImports.impl t).run
              (st, PUnit.unit) =
          (withChallenges world.withImports.impl drawUniform t).run st := by
        rintro (t | t | t) <;>
          simp [StatefulOracle.withImports, StatefulOracle.prod, StatefulOracle.fresh,
            StatefulOracle.ofStateless, StatefulOracle.ofHandler,
            QueryImpl.parallelStateT_apply, QueryImpl.Stateful.ofStateless,
            withChallenges, drawUniform, Functor.map_map]
      have hstep := congrArg (· >>= fun r =>
        (simulateQ (withChallenges world.withImports.impl drawUniform) (k r.1)).run r.2) (hq q)
      rw [bind_map_left] at hstep
      refine Eq.trans ?_ hstep
      refine bind_congr fun r => ?_
      obtain ⟨v, ⟨st', ⟨⟩⟩⟩ := r
      exact ih v st'
  have hb := hbridge (R.runOutcome stmt wit) s
  have hfst : Prod.fst <$> (simulateQ
      (world.prod (.fresh (challengeSpec plainRoles protocol))).withImports.impl
      (R.runOutcome stmt wit)).run (s, PUnit.unit) =
    Prod.fst <$> (simulateQ (withChallenges world.withImports.impl drawUniform)
      (R.runOutcome stmt wit)).run s := by
    rw [← hb, Functor.map_map]
  have hlhs : (do
      let x ← (simulateQ
        (world.prod (.fresh (challengeSpec plainRoles protocol))).withImports.impl
        (R.runOutcome stmt wit)).run (s, PUnit.unit)
      pure x.1) =
    Prod.fst <$> (simulateQ (withChallenges world.withImports.impl drawUniform)
      (R.runOutcome stmt wit)).run s := by
    rw [← hfst, map_eq_bind_pure_comp]
    rfl
  refine Eq.trans hlhs ?_
  unfold Reduction.runOutcome Verifier.runWithCoins
  simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, simulateQ_pure, StateT.run_pure,
    Verifier.liftWorld_self]
  refine bind_congr fun r => ?_
  have hver : ∀ {α : Type} (oa : OracleComp ambient α) (st : world.State),
      (simulateQ (withChallenges world.withImports.impl drawUniform)
        (simulateQ QueryImpl.verifierWithCoins oa)).run st =
      (simulateQ world.withImports.impl (liftM oa)).run st := by
    intro α oa st
    induction oa using OracleComp.inductionOn generalizing st with
    | pure a => rfl
    | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hq : (simulateQ (withChallenges world.withImports.impl drawUniform)
          (QueryImpl.verifierWithCoins (chal := challengeSpec plainRoles protocol) q)).run st =
          (world.withImports.impl (.inr q)).run st := by
        simp [QueryImpl.verifierWithCoins, QueryImpl.proverWithCoins,
          QueryImpl.restrictRight_apply, QueryImpl.restrictLeft_apply,
          QueryImpl.reassocRight_apply_inl_inr, withChallenges]
      change (do
        let z ← (simulateQ (withChallenges world.withImports.impl drawUniform)
          (QueryImpl.verifierWithCoins q)).run st
        (simulateQ (withChallenges world.withImports.impl drawUniform)
          (simulateQ QueryImpl.verifierWithCoins (k z.1))).run z.2) = _
      rw [hq]
      exact bind_congr fun z => ih z.1 z.2
  have hve := congrArg ((fun a => (⟨r.1.1, (r.1.2.1, a.1)⟩ : SrcRes)) <$> ·)
    (hver (R.verifier.verify stmt r.1.1).run r.2)
  simpa only [srcVerify, StateT.run'_eq, map_eq_bind_pure_comp, _root_.map_bind,
    bind_assoc, Function.comp_def, LawfulMonad.pure_bind, liftComp_eq_liftM] using hve

/-- **Quantitative completeness with a random sponge.** Let `R` be a reduction with source
completeness error `ε` in an arbitrary stateful ambient world `world`. Let `sampleSalt` be any
private-coin salt sampler (possibly nonuniform). Under `NondegenerateRounds`,
`Codec.HasHonestBudget protocol codec H`, and `bias : Codec.PathBias protocol codec`, the
compiled DSFS reduction against `randomSpongeOracle` has completeness error at most
`ε + min 1 (T² / |U|^C) + bias.total`, where `T = rateBlocks U δ + H`. -/
theorem _root_.Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir_completeness
    {protocol : ProtocolSpec} {δ : Nat} {WitIn StmtOut WitOut : Type}
    [sampleU : SampleableType U]
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (sampleSalt : ProbComp (Vector U δ))
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {ε : ℝ≥0∞}
    (hComplete : R.completeness world inputRelation outputRelation ε)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat)
    (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) :
    (Reduction.duplexSpongeFiatShamir R codec δ (liftM sampleSalt)).completeness
      (world.prod (randomSpongeOracle StmtIn U))
      inputRelation outputRelation
      (ε + min 1 ((((rateBlocks U δ + H) ^ 2 : ℕ) : ℝ≥0∞) /
          (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) +
        (bias.total : ℝ≥0∞)) := by
  classical
  intro stmt wit hrel
  let OutRes := Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol))
    (fun _ => StmtOut × WitOut) StmtOut
  let SrcRes := Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut
  let : MeasurableSpace OutRes := ⊤
  let : MeasurableSpace SrcRes := ⊤
  let Pout : OutRes → Prop := OutputJudgement.ofPair.honest outputRelation
  let Psrc : SrcRes → Prop := OutputJudgement.ofPair.honest outputRelation
  let T : Nat := rateBlocks U δ + H
  let capTerm : ℝ≥0∞ := min 1 (((T ^ 2 : ℕ) : ℝ≥0∞) /
    (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U))
  let drawUniform : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c) :=
    fun c => $ᵗ (challengeSpec plainRoles protocol c)
  let srcVerify (r : (Transcript protocol × (StmtOut × WitOut)) × world.State) :
      ProbComp SrcRes := do
    let verdict ← (simulateQ world.withImports.impl
      (liftComp (R.verifier.verify stmt r.1.1).run (unifSpec + ambient))).run' r.2
    pure (⟨r.1.1, r.1.2, verdict⟩ : SrcRes)
  let srcRun (s : world.State) : ProbComp SrcRes := do
    let r ← (simulateQ (withChallenges world.withImports.impl drawUniform)
      (Interaction.TwoParty.Lens.run protocol
        ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
        (sampler plainRoles protocol QueryImpl.challengeWithCoins))).run s
    srcVerify ((r.1.1, r.1.2.1), r.2)
  have hcomplete_pr : 1 - ε ≤ Pr{let o ← world.init >>= srcRun}[Psrc o] := by
    rw [← hexp_src_eq R world stmt wit, prEvent_eq_evalDist_of_discrete]
    exact hComplete stmt wit hrel
  change 1 - (ε + capTerm + (bias.total : ℝ≥0∞)) ≤
    𝒟[((world.prod (randomSpongeOracle StmtIn U)).prod (.fresh _)).experiment
      ((Reduction.duplexSpongeFiatShamir R codec δ (liftM sampleSalt)).runOutcome stmt wit)]
      {o | Pout o}
  rw [← prEvent_eq_evalDist_of_discrete, hexp_real_eq R world codec sampleSalt stmt wit]
  rw [add_assoc, ← tsub_tsub, tsub_le_iff_right]
  refine hcomplete_pr.trans ?_
  let err : ℝ≥0∞ := capTerm + (bias.total : ℝ≥0∞)
  calc
    Pr{let o ← world.init >>= srcRun}[Psrc o]
        = ∑' s, Pr{let x ← world.init}[x = s] * Pr{let o ← srcRun s}[Psrc o] :=
          prEvent_probComp_bind _ _ _
    _ ≤ ∑' s, Pr{let x ← world.init}[x = s] *
          ((∑' hash, Pr{let h ← duplexSpongeHashOracleDistribution StmtIn U}[h = hash] *
            Pr{let o ← (do
              let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
              let salt ← sampleSalt
              let r ← (simulateQ world.withImports.impl
                (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
                  (fixedSpongeStart (hash, p) stmt salt))).run s
              finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2)}[Pout o]) + err) := by
          refine tsum_le_tsum (fun s => by
            gcongr
            calc
              Pr{let o ← srcRun s}[Psrc o]
                  = ∑' hash, Pr{let h ← duplexSpongeHashOracleDistribution StmtIn U}[h = hash] *
                      Pr{let o ← srcRun s}[Psrc o] := by
                    rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_self, one_mul]
              _ ≤ ∑' hash, Pr{let h ← duplexSpongeHashOracleDistribution StmtIn U}[h = hash] *
                    (Pr{let o ← (do
                      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
                      let salt ← sampleSalt
                      let r ← (simulateQ world.withImports.impl
                        (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
                          (fixedSpongeStart (hash, p) stmt salt))).run s
                      finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2)}[Pout o] + err) :=
                    tsum_le_tsum fun hash => by
                      gcongr
                      exact tsub_le_iff_right.mp (fixedPair_bound R world codec sampleSalt
                        outputRelation stmt wit hrounds H hBudget bias s hash)
              _ = _ := by
                    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right,
                      tsum_prEvent_eq_self, one_mul])
    _ = Pr{let o ← world.init >>= fun s =>
          duplexSpongeHashOracleDistribution StmtIn U >>= fun hash => do
            let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
            let salt ← sampleSalt
            let r ← (simulateQ world.withImports.impl
              (runProverTranscript (fwdImpl p) protocol codec (R.prover stmt wit)
                (fixedSpongeStart (hash, p) stmt salt))).run s
            finishVerify R world stmt ((salt, r.1.1), r.1.2) r.2}[Pout o] + err := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_self,
            one_mul, prEvent_probComp_bind]
end Main
end Interactive.DuplexSponge.Quantitative
