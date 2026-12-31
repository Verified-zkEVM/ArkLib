/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Adaptive
public import ArkLib.Interactive.Security.RunPrivateDraws

/-!
# Query bounds with private challenge draws

An adaptive prover can sample the verifier's challenges privately without increasing its
world query budget, provided each draw stays within the original support.

## Main statements

* `AdaptiveProver.program_private_bound` transfers a world query bound to the interaction
  with challenges sampled by private coins.
* `run_private_bound_of_support` preserves a query bound when each new challenge draw
  can only return values in the support of the original draw.

## Implementation notes

The bound counts all selected world queries. Neither the number of private draws nor
their probabilities affect it. At each move, the continuation must respect whatever
budget remains after the prover's action.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive

open Interaction Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec ι} {q : ProtocolSpec} {X A : Type}
  {O : Transcript q → Type} {counts : ι → Prop} [DecidablePred counts] {t : ℕ}

/-- A challenge sampled with private coins spends no world queries. -/
theorem private_draw_bound (draw : ProbComp X) :
    IsQueryBoundP (liftCompLeft (extraSpec := ambient) draw) (publicQuerySelector counts) 0 := by
  unfold liftCompLeft
  rw [liftComp_def]
  apply isQueryBoundP_simulateQ_zero
  intro i
  exact (isQueryBoundP_query_iff (spec := unifSpec + ambient)
    _ (.inl i) _).mpr fun h => h.elim

/-- Replace a challenge by any private draw with smaller support. The original draw
need not be uniform. -/
theorem run_private_bound_of_support
    (P : ProverStrategy (unifSpec + ambient) q O)
    (draw draw' : QueryImpl (challengeSpec plainRoles q) ProbComp)
    (hdraw : ∀ i, support (draw' i) ⊆ support (draw i))
    (k : ((tr : Transcript q) × O tr × Unit) → OracleComp (unifSpec + ambient) A)
    (h : IsQueryBoundP (Interaction.TwoParty.Lens.run q P
      (sampler plainRoles q fun c => liftCompLeft (draw c)) >>= k)
      (publicQuerySelector counts) t) :
    IsQueryBoundP (Interaction.TwoParty.Lens.run q P
      (sampler plainRoles q fun c => liftCompLeft (draw' c)) >>= k)
      (publicQuerySelector counts) t := by
  induction q generalizing t with
  | pure => exact h
  | liftBind a next ih =>
    cases a with
    | message X =>
      rw [run_sampler_sender (roles := plainRoles) rfl] at h ⊢
      refine h.bind_mono_right fun r _ n hn => ?_
      exact ih r.1 r.2
        ⟨fun c => draw ⟨.inr ⟨r.1, c.val⟩, c.property⟩⟩
        ⟨fun c => draw' ⟨.inr ⟨r.1, c.val⟩, c.property⟩⟩
        (fun c => hdraw ⟨.inr ⟨r.1, c.val⟩, c.property⟩)
        (fun z => k ⟨⟨r.1, z.1⟩, z.2⟩) hn
    | challenge C =>
      rw [run_sampler_receiver (roles := plainRoles) rfl] at h ⊢
      refine h.bind_mono_right fun more _ n hn => ?_
      refine isQueryBoundP_bind_le (private_draw_bound _) ?_ (Nat.zero_add n).le
      intro x hx
      refine ih () (more x)
        ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        ⟨fun c => draw' ⟨.inr ⟨(), c.val⟩, c.property⟩⟩
        (fun c => hdraw ⟨.inr ⟨(), c.val⟩, c.property⟩)
        (fun z => k ⟨⟨x, z.1⟩, z.2⟩) ?_
      rw [isQueryBoundP_iff_isChargeBound] at hn ⊢
      apply hn.of_bind_right_of_mem_support (a := x)
      rw [liftCompLeft, support_liftComp] at hx ⊢
      exact hdraw ⟨.inl ⟨⟩, rfl⟩ hx

/-- Running a bounded adaptive prover with private challenge draws preserves its world
query budget. Erasing the output preserves the effects of the prover's terminal action. -/
theorem AdaptiveProver.program_private_bound
    (adv : AdaptiveProver ambient X q O)
    (draw : QueryImpl (challengeSpec plainRoles q) ProbComp)
    (h : IsQueryBoundP adv.program (AdaptiveProver.worldSelector counts) t) :
    IsQueryBoundP (do
      let r ← adv.choose
      let _ ← Interaction.TwoParty.Lens.run q
        (Strategy.mapOutput (fun _ _ => PUnit.unit) (adv.prover r.1 r.2))
        (sampler plainRoles _ fun c => liftCompLeft (draw c))
      pure PUnit.unit) (publicQuerySelector counts) t := by
  have hs : IsQueryBoundP (simulateQ (drawChallenges draw) adv.program)
      (publicQuerySelector counts) t := by
    apply h.simulateQ_of_step
    · rintro (i | i | i) hi
      · contradiction
      · exact (isQueryBoundP_query_iff (spec := unifSpec + ambient)
          _ (.inr i) _).mpr fun _ => Nat.zero_lt_one
      · contradiction
    · rintro (i | i | i) hi
      · exact (isQueryBoundP_query_iff (spec := unifSpec + ambient)
          _ (.inl i) _).mpr fun h => h.elim
      · exact (isQueryBoundP_query_iff (spec := unifSpec + ambient) _ (.inr i) _).mpr
          fun h => (hi h).elim
      · exact private_draw_bound _
  have hp : (⟨fun i => simulateQ (drawChallenges draw)
      (QueryImpl.proverWithCoins (ambient := ambient) i)⟩ :
        QueryImpl (unifSpec + ambient) (OracleComp (unifSpec + ambient))) =
      QueryImpl.id' (unifSpec + ambient) := by
    ext (i | i) : 1 <;> exact simulateQ_spec_query _ _
  have hc : (fun c => simulateQ (drawChallenges (ambient := ambient) draw)
      (QueryImpl.challengeWithCoins c)) = fun c => liftCompLeft (draw c) := by
    funext c
    exact simulateQ_spec_query _ _
  have hchoose : simulateQ (drawChallenges draw)
      (simulateQ QueryImpl.proverWithCoins adv.choose) = adv.choose := by
    conv_rhs => rw [← simulateQ_id' adv.choose]
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    rintro (i | i) <;> exact simulateQ_spec_query _ _
  refine (isQueryBoundP_iff_of_map_eq (f := fun _ => PUnit.unit) ?_).mp hs
  rw [AdaptiveProver.program, simulateQ_bind, hchoose, map_bind]
  refine bind_congr fun ⟨x, state⟩ => ?_
  rw [simulateQ_bind, simulateQ_run_simulate_sampler, hp, hc,
    Generic.ProverStrategy.simulate_id', run_mapOutput_focal, bind_map_left, map_bind]
  refine bind_congr fun ⟨tr, out, u⟩ => ?_
  simp only [simulateQ_pure, map_pure]

end Interactive
