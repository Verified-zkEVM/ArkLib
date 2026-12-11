/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.BadEvents

/-!
# Completeness with an error from bad events at challenge lines

`Choreo.PerfectlyComplete` says that every possible outcome of the honest joint run accepts. Some
protocols are complete only with an error: the honest prover fails on a few challenges. PLONK's
permutation argument is the standard example. Its honest prover fails only when the challenge pair
`(β, γ)` makes a denominator of the grand product vanish.

This module states such completeness on the joint run, outside named bad events. A family of
bad-event trees `bad`, indexed by the input claim, names one bad event at each challenge node of
the protocol. `Choreo.CompleteOutside s relIn relOut bad` says that every possible outcome of the
joint run whose transcript avoids the events of `bad stmt` accepts, and that the prover's output
lies in `relOut`. When the events are bounded by node errors `ε`, the projected oracle reduction is
complete with the error "the largest sum of `ε` along a path" (`CompleteOutside.completeness`).

The bad events read only the input claim and the transcript, never the prover's private state.
This restriction makes composition sound. In `CompleteOutside.bind` the events of the second
stage read the intermediate claim that `Choreo.evalClaim` recovers from the transcript of the first
stage. A family indexed by the prover's private state could pick a different event for each state,
and a transcript-only family that covers every state can have a much larger error.

## Main definitions

* `Choreo.evalClaim s d tr`: the output statement and output oracle data that `Choreo.eval`
  computes on the transcript `tr`.
* `Choreo.CompleteOutside s relIn relOut bad`: every possible outcome of the joint run whose
  transcript avoids the bad events accepts and lands in the output relation.

## Main statements

* `Choreo.support_jointRunAux_bindPath_append`: the decomposition of the possible outcomes of
  `s₁.bindPath s₂`, which also writes the transcript of the composition as the joined transcript of
  the two parts.
* `Choreo.jointRunAux_claim_eq_evalClaim`: on every possible outcome of a joint run, the prover's
  output claim is the claim that `Choreo.eval` recovers from the transcript.
* `Choreo.CompleteOutside.completeness`: bounded bad events give completeness of the projected
  oracle reduction, with the largest path sum of the node errors as the error.
* `Choreo.PerfectlyComplete.completeOutside`: perfect completeness is completeness outside the
  empty bad events (`BadEventTree.none`).
* `Choreo.CompleteOutside.bind`: completeness of a composition outside the appended bad events
  (`BadEventTree.append`).
* `Choreo.CompleteOutside.precompose`: a deterministic prover update before the script keeps
  completeness outside the same bad events.

## Implementation notes

`CompleteOutside.completeness` bounds the probability of failure by the probability that a bad
event occurs. It builds the round-by-round tree `RBRSoundnessTree.ofBadEvents` with initial state
`False`, whose state at a node records whether a bad event has occurred. Every transcript on which
an event occurs then has an escape (`escapeAlong_of_accepts`), and
`OracleVerifier.prEvent_run_le_of_escape` bounds the probability of an escape by the path sum. The
lower bound `1 - ε` on success follows from the failure bound by truncated subtraction in `ℝ≥0∞`.
It needs no case split on `ε ≥ 1`.

The bound on the bad events of a composition is a separate obligation, discharged with
`BadEventTree.bounded_append`. That law needs the bound of the second stage at the claim of every
clean prefix transcript, not only at claims in the intermediate relation.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19]
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

/-! ### The claim that evaluation recovers -/

/-- **The claim of a transcript.** The output statement and the output oracle data that
`Choreo.eval` computes from the oracle data `d` and the full transcript `tr`, without the checks.
On a possible outcome of the joint run this is the prover's output claim
(`jointRunAux_claim_eq_evalClaim`). -/
def evalClaim {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : m.Tree} (s : Choreo m c Out P Q StmtOut p) (d : c.bundle.Data)
    (tr : Generic.Transcript m.roles p) : StmtOut × Out.Data :=
  ((s.eval d tr).2.1, (s.eval d tr).2.2)

/-- **The prover's output claim is the claim of the transcript.** On every possible outcome `o` of
the joint run of `s`, the prover's output claim `o.2.1.1` is the claim that `Choreo.eval` recovers
from the transcript `o.1`. This holds whatever the running verdict: the leaf computes the claim the
same way in both. -/
theorem jointRunAux_claim_eq_evalClaim : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) → (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    ∀ o ∈ support (s.jointRunAux pState d ok), o.2.1.1 = s.evalClaim d o.1
  | _, _, _, _, _, _, _, .finish oo dec, q, d, ok, o, ho => by
      simp only [jointRunAux, mem_support_pure_iff] at ho
      subst ho
      rfl
  | .plain, _, _, _, _, _, _, .send X msg k, pState, d, ok, o, ho => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at ho
      obtain ⟨⟨x, p'⟩, -, res, hres, rfl⟩ := ho
      exact jointRunAux_claim_eq_evalClaim (k x) p' d ok res hres
  | .oracle, _, _, _, _, _, _, .send X msg k, pState, d, ok, o, ho => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at ho
      obtain ⟨⟨x, p'⟩, -, res, hres, rfl⟩ := ho
      exact jointRunAux_claim_eq_evalClaim (k x) p' d ok res hres
  | .oracle, c, _, _, _, _, _, .sendOracle X I msg k, pState, d, ok, o, ho => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalOracle, mem_support_pure_iff] at ho
      obtain ⟨⟨x, p'⟩, -, res, hres, rfl⟩ := ho
      exact jointRunAux_claim_eq_evalClaim (k (OracleMap.snd c.bundle (OracleBundle.of X I))) p'
        (d, x) ok res hres
  | .plain, _, _, _, _, _, _, .challenge C k, pState, d, ok, o, ho => by
      simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at ho
      obtain ⟨ch, -, res, hres, rfl⟩ := ho
      exact jointRunAux_claim_eq_evalClaim (k ch) pState d ok res hres
  | .oracle, _, _, _, _, _, _, .challenge C k, pState, d, ok, o, ho => by
      simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at ho
      obtain ⟨ch, -, res, hres, rfl⟩ := ho
      exact jointRunAux_claim_eq_evalClaim (k ch) pState d ok res hres
  | _, _, _, _, _, _, _, .proverUpdate step k, pState, d, ok, o, ho => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif] at ho
      obtain ⟨p', -, ho⟩ := ho
      exact jointRunAux_claim_eq_evalClaim k p' d ok o ho
  | _, _, _, _, _, _, _, .verifierRun prog k, pState, d, ok, o, ho => by
      rw [jointRunAux_verifierRun] at ho
      exact jointRunAux_claim_eq_evalClaim (k (prog.eval d).2) pState d _ o ho

/-! ### The transcripts of a composition -/

/-- **The possible outcomes of a composition, with transcripts.** Every possible outcome `obs` of
the joint run of `s₁.bindPath s₂` comes from a possible outcome `o₁` of `s₁` and a possible
outcome `o₂` of the run of `s₂` that starts from `o₁`, as in `support_jointRunAux_bindPath`. In
addition, the transcript of `obs` is the joined transcript of `o₁` and `o₂`. -/
theorem support_jointRunAux_bindPath_append : {m : Mode} → {c : OracleScope} →
    {Mid Out : OracleBundle} → {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} →
    {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    ∀ obs ∈ support ((s₁.bindPath s₂).jointRunAux pState d ok),
      ∃ o₁ ∈ support (s₁.jointRunAux pState d ok),
        ∃ o₂ ∈ support ((s₂ o₁.1.path o₁.2.1.1.1).jointRunAux o₁.2.1.2 o₁.2.1.1.2
            o₁.2.2.isSome),
          obs.1 = Generic.Transcript.append p₁ p₂ o₁.1 o₂.1 ∧ obs.2 = o₂.2
  | _, _, _, _, _, _, _, _, _, _, _, .finish oo dec, s₂, q, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, jointRunAux_mapBundle] at hobs
      refine ⟨_, (mem_support_pure_iff _ _).2 rfl, obs, ?_, rfl, rfl⟩
      cases h : ok && (dec.eval d).1.all VerifierCheck.holds <;> simpa [h] using hobs
  | .plain, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, hx, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, ht, he⟩ :=
        support_jointRunAux_bindPath_append (k x) (fun path => s₂ ⟨x, path⟩) p' d ok res hres
      refine ⟨⟨⟨x, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, ?_, he⟩
      · simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
          support_simulateQ_liftChalMessage, mem_support_pure_iff]
        exact ⟨⟨x, p'⟩, hx, o₁, h₁, rfl⟩
      · exact congrArg (Sigma.mk x) ht
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, hx, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, ht, he⟩ :=
        support_jointRunAux_bindPath_append (k x) (fun path => s₂ ⟨x, path⟩) p' d ok res hres
      refine ⟨⟨⟨x, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, ?_, he⟩
      · simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
          support_simulateQ_liftChalMessage, mem_support_pure_iff]
        exact ⟨⟨x, p'⟩, hx, o₁, h₁, rfl⟩
      · exact congrArg (Sigma.mk x) ht
  | .oracle, c, _, _, _, _, _, _, _, _, _, .sendOracle X I msg k, s₂, pState, d, ok, obs,
      hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalOracle, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, hx, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, ht, he⟩ :=
        support_jointRunAux_bindPath_append (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
          (fun path => s₂ ⟨⟨⟩, path⟩) p' (d, x) ok res hres
      refine ⟨⟨⟨x, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, ?_, he⟩
      · simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
          support_simulateQ_liftChalOracle, mem_support_pure_iff]
        exact ⟨⟨x, p'⟩, hx, o₁, h₁, rfl⟩
      · exact congrArg (Sigma.mk x) ht
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
      obtain ⟨ch, -, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, ht, he⟩ :=
        support_jointRunAux_bindPath_append (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) pState d ok res
          hres
      refine ⟨⟨⟨ch, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, ?_, he⟩
      · simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
          support_simulateQ_liftChalChallenge, mem_support_pure_iff]
        exact ⟨ch, Set.mem_univ _, o₁, h₁, rfl⟩
      · exact congrArg (Sigma.mk ch) ht
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
      obtain ⟨ch, -, res, hres, rfl⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, ht, he⟩ :=
        support_jointRunAux_bindPath_append (k ch) (fun path => s₂ ⟨⟨⟩, path⟩) pState d ok res
          hres
      refine ⟨⟨⟨ch, o₁.1⟩, o₁.2.1, o₁.2.2⟩, ?_, o₂, h₂, ?_, he⟩
      · simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
          support_simulateQ_liftChalChallenge, mem_support_pure_iff]
        exact ⟨ch, Set.mem_univ _, o₁, h₁, rfl⟩
      · exact congrArg (Sigma.mk ch) ht
  | _, _, _, _, _, _, _, _, _, _, _, .proverUpdate step k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux, mem_support_bind_iff, support_liftUnif] at hobs
      obtain ⟨p', hp', hobs⟩ := hobs
      obtain ⟨o₁, h₁, o₂, h₂, ht, he⟩ :=
        support_jointRunAux_bindPath_append k s₂ p' d ok obs hobs
      refine ⟨o₁, ?_, o₂, h₂, ht, he⟩
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif]
      exact ⟨p', hp', h₁⟩
  | _, _, _, _, _, _, _, _, _, _, _, .verifierRun prog k, s₂, pState, d, ok, obs, hobs => by
      simp only [bindPath, jointRunAux] at hobs ⊢
      exact support_jointRunAux_bindPath_append _ s₂ pState d _ obs hobs

/-! ### Completeness outside bad events -/

/-- **Completeness outside bad events.** For every input `(stmt, w) ∈ relIn`, every possible
outcome of the joint run whose transcript avoids the bad events `bad stmt` accepts the prover's
output claim, and that claim with the prover's final state lies in `relOut`. The bad events read
only the input claim and the transcript, not the prover's private state. -/
def CompleteOutside {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocol}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : Set ((StmtIn × In.Data) × P)) (relOut : Set ((StmtOut × Out.Data) × Q))
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p) : Prop :=
  ∀ stmt w, (stmt, w) ∈ relIn → ∀ obs ∈ support (jointRun s stmt.1 stmt.2 w),
    ¬ (bad stmt).Occurs obs.1 → obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut

/-- **Perfect completeness is completeness outside no bad events.** -/
theorem PerfectlyComplete.completeOutside {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : OracleProtocol} {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut : Set ((StmtOut × Out.Data) × Q)}
    (h : PerfectlyComplete s relIn relOut) :
    CompleteOutside s relIn relOut fun _ => BadEventTree.none p :=
  fun stmt w hrel obs hobs _ => h stmt w hrel obs hobs

namespace CompleteOutside

variable {In Mid Out : OracleBundle} {StmtIn P Q R StmtMid StmtOut : Type}

/-- **Completeness from bounded bad events.** Suppose `s` is complete outside the bad events `bad`,
and on every input in `relIn` the events of `bad stmt` are bounded by the node errors `ε` under the
challenge sampler `draw`. Then the projected oracle reduction, with challenges drawn by `draw`, is
complete with error the largest sum of `ε` over the challenge nodes along a path. -/
theorem completeness {p : OracleProtocol}
    {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut : Set ((StmtOut × Out.Data) × Q)}
    {bad : StmtIn × In.Data → BadEventTree oracleRoles p}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : CompleteOutside s relIn relOut bad)
    (hb : ∀ stmt w, (stmt, w) ∈ relIn → (bad stmt).Bounded draw ε) :
    (oracleReduction s).completeness (.ofStateless draw) relIn relOut
      (⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c) := by
  let : MeasurableSpace (Outcome oracleRoles p (fun _ => OracleVerifier.Output StmtOut Out × Q)
    (OracleVerifier.Output StmtOut Out)) := ⊤
  intro stmt w hrel
  let T := RBRSoundnessTree.ofBadEvents (curState := False) (accepts := (bad stmt).Occurs)
    (bad stmt) (fun _ => hb stmt w hrel) fun _ hocc => .inr hocc
  have hocc := OracleVerifier.prEvent_run_le_of_escape (oracleReduction s).verifier T.stateAt
    (fun _ _ pathPrefix h history => T.stateAt_challengeBound pathPrefix h history) stmt
    (fun obs => (bad stmt).Occurs obs.1)
    (fun tr _ hocc => escapeAlong_of_accepts oracleRoles p T.stateAt (bad stmt).Occurs
      (fun pathPrefix history hown hG x => T.stateAt_proverMove pathPrefix history hown hG x)
      (fun pathPrefix history hG => T.stateAt_fullTranscript pathPrefix history hG)
      (by rw [T.stateAt_root]; exact id) tr hocc)
    ((oracleReduction s).prover stmt.1 stmt.2 w)
  change _ - _ ≤ 𝒟[(StatefulOracle.ofStateless draw).experiment
    ((oracleReduction s).runOutcome stmt.1 stmt.2 w)] _
  rw [← prEvent_eq_evalDist_of_discrete]
  set mx := (StatefulOracle.ofStateless draw).experiment
    ((oracleReduction s).runOutcome stmt.1 stmt.2 w)
  have hfail : Pr{let obs ← mx}[¬ OutputJudgement.ofPair.honest relOut obs] ≤
      ⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c := by
    refine le_trans (prEvent_mono_of_support _ _ _ fun obs hobs hfail => ?_) hocc
    have hrun := StatefulOracle.support_experiment_subset _ _ hobs
    rw [oracleReduction_runOutcome_eq_jointRun] at hrun
    by_contra hclean
    obtain ⟨hverdict, hout⟩ := h stmt w hrel obs hrun hclean
    exact hfail (OutputJudgement.ofPair_honest_iff.mpr ⟨_, hverdict, rfl, hout⟩)
  rw [prEvent_not_eq_one_sub] at hfail
  exact le_trans (tsub_le_tsub_left hfail 1) tsub_tsub_le

/-- **Completeness outside bad events of a composition.** Suppose `s₁` is complete outside `bad₁`
from `relIn` to `relMid`, and `s₂` outside `bad₂` from `relMid` to `relOut`. Then `s₁` followed by
`s₂` is complete from `relIn` to `relOut` outside the appended bad events. After the prefix
transcript `tr₁`, those are the events of `bad₂` at the claim that `Choreo.evalClaim` recovers from
`tr₁`. -/
theorem bind {p₁ p₂ : OracleProtocol}
    {s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁}
    {s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂}
    {relIn : Set ((StmtIn × In.Data) × P)} {relMid : Set ((StmtMid × Mid.Data) × Q)}
    {relOut : Set ((StmtOut × Out.Data) × R)}
    {bad₁ : StmtIn × In.Data → BadEventTree oracleRoles p₁}
    {bad₂ : StmtMid × Mid.Data → BadEventTree oracleRoles p₂}
    (h₁ : CompleteOutside s₁ relIn relMid bad₁) (h₂ : CompleteOutside s₂ relMid relOut bad₂) :
    CompleteOutside (fun x => (s₁ x).bind s₂) relIn relOut
      fun q => (bad₁ q).append (p₂ := fun _ => p₂) fun tr₁ =>
        bad₂ (evalClaim (s₁ q.1) q.2 tr₁) := by
  intro stmt w hrel obs hobs hclean
  obtain ⟨o₁, ho₁, o₂, ho₂, ht, he⟩ :=
    support_jointRunAux_bindPath_append (p₂ := fun _ => p₂) (s₁ stmt.1) (fun _ => s₂) w stmt.2
      true obs hobs
  rw [ht, BadEventTree.occurs_append, not_or] at hclean
  obtain ⟨hv₁, hmid⟩ := h₁ stmt w hrel o₁ ho₁ hclean.1
  rw [hv₁, Option.isSome_some] at ho₂
  have hclaim := jointRunAux_claim_eq_evalClaim (s₁ stmt.1) w stmt.2 true o₁ ho₁
  rw [← hclaim] at hclean
  rw [he]
  exact h₂ o₁.2.1.1 o₁.2.1.2 hmid o₂ ho₂ hclean.2

/-- **Completeness after a deterministic prover update.** A deterministic prover update `step`
that maps `relIn'` into `relIn` keeps completeness outside the same bad events. The bad events read
the input claim, which the update does not change. -/
theorem precompose {P' : Type} {p : OracleProtocol}
    {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p}
    {relIn : Set ((StmtIn × In.Data) × P)} {relIn' : Set ((StmtIn × In.Data) × P')}
    {relOut : Set ((StmtOut × Out.Data) × Q)}
    {bad : StmtIn × In.Data → BadEventTree oracleRoles p}
    (h : CompleteOutside s relIn relOut bad)
    (step : (stmt : StmtIn × In.Data) → P' → P)
    (hstep : ∀ stmt w, (stmt, w) ∈ relIn' → (stmt, step stmt w) ∈ relIn) :
    CompleteOutside (fun x => .proverUpdate (fun w d => pure (step (x, d) w)) (s x))
      relIn' relOut bad := by
  intro stmt w hrel obs hobs hclean
  simp only [jointRun, jointRunAux_proverUpdate, liftUnif_pure] at hobs
  exact h stmt (step stmt w) (hstep stmt w hrel) obs hobs hclean

end CompleteOutside

end Interactive.Choreo
