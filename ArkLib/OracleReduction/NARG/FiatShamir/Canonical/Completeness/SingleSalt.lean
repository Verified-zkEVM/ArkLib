/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Completeness.Shared
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
public import ArkLib.OracleReduction.Security.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.Coercions.SubSpec.Routing
public import ArkLib.Security.PrivateCoins

/-!
# Single-salt Fiat–Shamir completeness proofs

Conditioning on the sampled salt reduces the honest run to the shared context compiler.
The fixed-oracle and random-oracle proofs use this execution law to establish completeness.
The typed and reduction-level compilers have the same completeness event.

## Main results

* `CanonicalFS.compileFiatShamir_outputs` relates the outputs conditional on the salt to
  those of the shared compiler.
* `CanonicalFS.emptySalt_run_eq` relates the zero-length and unsalted executions after
  erasing the empty salt from the keys and proof.
* `CanonicalFS.perfectCompleteness` and `CanonicalFS.completeness_randomOracle` prove the
  fixed-oracle and lazy random-oracle bounds.
* `InteractiveProtocol.Core.compileFiatShamir_completeness_iff` identifies the typed and
  reduction-level completeness events.
* `CanonicalFS.completeness_swapRight_uniform` transports completeness to the trailing
  private-coin oracle.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory

section Execution

namespace ProtocolSpec

/-- The challenge handler of a one-message, prover-only protocol. -/
def emptyChallengeImpl (Message : Type) (μ : Type → Type) :
    QueryImpl
      ([(⟨!v[.P_to_V], !v[Message]⟩ : ProtocolSpec 1).Challenge]ₒ'challengeOracleInterface) μ :=
  ⟨fun q => isEmptyElim q.1⟩

/-- Lifting a random challenge handler adds no behavior to a one-message protocol. -/
theorem addLift_challengeQueryImpl_eq_add_empty
    {ι : Type} {oSpec : OracleSpec ι} {μ : Type → Type} [MonadLiftT ProbComp μ]
    (handler : QueryImpl oSpec μ) (Message : Type)
    [∀ i, SampleableType ((⟨!v[.P_to_V], !v[Message]⟩ : ProtocolSpec 1).Challenge i)] :
    (handler.addLift challengeQueryImpl : QueryImpl
      (oSpec +
        [(⟨!v[.P_to_V], !v[Message]⟩ : ProtocolSpec 1).Challenge]ₒ'challengeOracleInterface) μ) =
      handler + emptyChallengeImpl Message μ := by
  ext q : 1
  rcases q with q | q
  · rfl
  · exact isEmptyElim q.1

end ProtocolSpec

namespace CanonicalFS

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt : Type}

variable [VCVCompatible Salt]

/-- Expose the honest public-salt execution before interpreting its oracle queries. -/
theorem compileFiatShamir_run_option
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (sampleSalt : OracleComp oSpec Salt) (stmt : StmtIn) (wit : WitIn) :
    ((R.compileFiatShamir sampleSalt).run stmt wit).run = (do
      let salt ← liftM sampleSalt
      let (messages, _, st) ← R.prover.runToRoundFS (Fin.last n) (stmt, salt)
        (R.prover.input (stmt, wit))
      let ctx ← liftM (R.prover.output st)
      let tr ← messages.toMessages.deriveTranscriptFS (oSpec := oSpec) (stmt, salt)
      let vr ← liftM (R.verifier.verify stmt tr).run
      pure (vr.map (fun v =>
        ((Fin.cons (salt, messages.toMessages) (fun i => i.elim0), ctx), v))) :
        OracleComp (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) _).liftComp
          (spec := oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)
          ((oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) +
            [(⟨!v[.P_to_V], !v[FSSaltedNARGString pSpec Salt]⟩ :
              ProtocolSpec 1).Challenge]ₒ'challengeOracleInterface)
          (h := ⟨fun q => ⟨Sum.inl q.input, q.cont⟩⟩) := by
  let : ProverOnly
      (⟨!v[.P_to_V], !v[FSSaltedNARGString pSpec Salt]⟩ : ProtocolSpec 1) :=
    { prover_first' := rfl }
  erw [Reduction.run_run_eq_bind,
    Prover.run_of_prover_first stmt wit (R.prover.compileFiatShamir sampleSalt)]
  simp only [Verifier.run, Reduction.compileFiatShamir, Prover.compileFiatShamir,
    Prover.compileFiatShamirWith, CanonicalFS.compileProof, Verifier.compileFiatShamir,
    fsSaltedVerify, Verifier.verifyFiatShamir,
    liftComp_eq_liftM, liftM_bind, liftM_pure,
    bind_assoc, pure_bind]
  simp only [← monadLift_liftM_OptionT, OptionT.run_bind, OptionT.run_monadLift,
    bind_assoc, Option.elimM, bind_map_left, Option.elim_some, monadLift_self, liftM_bind]
  congr 1
  funext salt
  congr 1
  funext x
  rcases x with ⟨messages, stmt', st⟩
  congr 1
  funext ctx
  congr 1
  funext tr
  congr 1
  funext vr
  cases vr <;> simp [Option.getM, funext_iff, Fin.forall_fin_one, MessagesUpTo.toMessages]

/-- Conditioning on the salt identifies the public compiler with the core context compiler. -/
theorem compileFiatShamir_outputs {μ : Type → Type} [Monad μ] [LawfulMonad μ]
    (handler : QueryImpl (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) μ)
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (sampleSalt : OracleComp oSpec Salt) (stmt : StmtIn) (wit : WitIn) :
    (Option.map (fun x => (x.1.2, x.2))) <$>
      simulateQ (handler + emptyChallengeImpl (FSSaltedNARGString pSpec Salt) μ)
        ((R.compileFiatShamir sampleSalt).run stmt wit).run = (do
      let salt ← simulateQ handler (sampleSalt.liftComp _)
      (Option.map (fun x => (x.1.2, x.2))) <$>
        simulateQ (handler + emptyChallengeImpl pSpec.Messages μ)
          ((R.fiatShamirWithContext (fun x => (x, salt))).run stmt wit).run) := by
  simp only [compileFiatShamir_run_option, Reduction.fiatShamirWithContext_run_option,
    liftComp_eq_liftM, QueryImpl.simulateQ_add_liftM_left, simulateQ_bind,
    simulateQ_pure, map_bind, map_pure, Option.map_map]
  rfl

section EmptySalt

variable {U : Type} {μ : Type → Type} [Monad μ] [LawfulMonad μ]

/-- Interpret a verifier-message query carrying an empty salt at its unsalted key. -/
def withEmptySalt (handler : QueryImpl (fsVerifierMessageOracle StmtIn pSpec) μ) :
    QueryImpl (canonicalFSOracle StmtIn pSpec U 0) μ where
  toFun | ⟨i, (stmt, _), messages⟩ => handler ⟨i, stmt, messages⟩

variable (base : QueryImpl oSpec μ) (challenge : QueryImpl (fsVerifierMessageOracle StmtIn pSpec) μ)

private theorem runToRoundFS_emptySalt
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin (n + 1)) (stmt : StmtIn) (st : P.PrvState 0) :
    simulateQ (base + withEmptySalt (U := U) challenge)
      (P.runToRoundFS i (stmt, #v[]) st) =
    (fun z => (z.1, (z.2.1, (#v[] : Vector U 0)), z.2.2)) <$>
      simulateQ (base + challenge) (P.runToRoundFS i stmt st) := by
  induction i using Fin.induction with
  | zero =>
    simp only [Prover.runToRoundFS, Fin.induction_zero, simulateQ_pure, map_pure]
  | succ j ih =>
    rw [Prover.runToRoundFS_succ, Prover.runToRoundFS_succ,
      Prover.processRoundFS_bind, Prover.processRoundFS_bind,
      simulateQ_bind, simulateQ_bind, ih, bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨messages, context, state⟩
    simp only [Prover.processRoundFS, pure_bind]
    split <;> simp only [simulateQ_bind, QueryImpl.simulateQ_add_liftM_left,
      HasQuery.instOfMonadLift_query, QueryImpl.simulateQ_add_liftM_query_right,
      withEmptySalt, simulateQ_pure, map_bind, map_pure]; rfl

private theorem deriveTranscript_emptySalt
    (stmt : StmtIn) (k : Fin (n + 1)) (messages : pSpec.MessagesUpTo k)
    (j : Fin (k + 1)) :
    simulateQ (base + withEmptySalt (U := U) challenge)
      (messages.deriveTranscriptSRAux (stmt, #v[]) k j) =
    simulateQ (base + challenge) (messages.deriveTranscriptSRAux stmt k j) := by
  induction j using Fin.induction with
  | zero => simp only [MessagesUpTo.deriveTranscriptSRAux_zero, simulateQ_pure]
  | succ j ih =>
    rw [MessagesUpTo.deriveTranscriptSRAux_succ, MessagesUpTo.deriveTranscriptSRAux_succ,
      simulateQ_bind, simulateQ_bind, ih]
    apply bind_congr
    intro tr
    split
    · simp only [simulateQ_bind, simulateQ_pure, HasQuery.instOfMonadLift_query,
        QueryImpl.simulateQ_add_liftM_query_right, withEmptySalt]
      rfl
    · rfl

private theorem deriveFullTranscript_emptySalt
    (stmt : StmtIn) (messages : pSpec.Messages) :
    simulateQ (base + withEmptySalt (U := U) challenge)
      (messages.deriveTranscriptFS (stmt, #v[])) =
    simulateQ (base + challenge) (messages.deriveTranscriptFS stmt) :=
  deriveTranscript_emptySalt base challenge stmt (Fin.last n) messages.asUpTo
    (Fin.last (Fin.last n))

/-- With a pure empty salt, the compiled executions agree under the same ambient handler and
the challenge handler with its keys relabelled. The result forgets the empty salt in the proof.
The target monad can retain arbitrary state and all oracle effects. -/
theorem emptySalt_run_eq [VCVCompatible U]
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    (Option.map (fun z => ((z.1.1 0).2, z.1.2, z.2))) <$>
      simulateQ ((base + withEmptySalt (U := U) challenge) +
        emptyChallengeImpl (FiatShamirNARGString pSpec U 0) μ)
        ((R.fiatShamirSalted 0 (pure #v[])).run stmt wit).run =
    (Option.map (fun z => (z.1.1 0, z.1.2, z.2))) <$>
      simulateQ ((base + challenge) + emptyChallengeImpl pSpec.Messages μ)
        (R.fiatShamir.run stmt wit).run := by
  simp only [Reduction.fiatShamirSalted, compileFiatShamir_run_option,
    Reduction.fiatShamir_run_option, liftM_pure, pure_bind, liftComp_eq_liftM,
    QueryImpl.simulateQ_add_liftM_left, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [runToRoundFS_emptySalt (U := U) base challenge, bind_map_left]
  apply bind_congr
  rintro ⟨messages, context, state⟩
  rw [deriveFullTranscript_emptySalt (U := U) base challenge stmt messages.toMessages]
  simp only [Option.map_map, Function.comp_def, Fin.cons_zero, Messages.fsTranscript]

end EmptySalt

end CanonicalFS

end Execution

namespace CanonicalFS

section Stateful

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut Salt σ : Type}
  [VCVCompatible Salt]

/-- Condition the compiled run on a salt sampled independently of the ambient state. -/
private theorem compileFiatShamir_run'_bind_salt {τ : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (challenge : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) (StateT τ ProbComp))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (sampleSalt : OracleComp oSpec Salt) (saltLaw : ProbComp Salt)
    (hSalt : ∀ s, (simulateQ impl sampleSalt).run s = (fun salt => (salt, s)) <$> saltLaw)
    (stmt : StmtIn) (wit : WitIn) (s : σ) (t : τ) :
    (Option.map (fun x => (x.1.2, x.2))) <$>
      (simulateQ (((impl.addLift challenge : QueryImpl _ (StateT (σ × τ) ProbComp)).addLift
          challengeQueryImpl) :
        QueryImpl _ (StateT (σ × τ) ProbComp))
        ((R.compileFiatShamir sampleSalt).run stmt wit).run).run' (s, t) =
      saltLaw >>= fun salt =>
        (Option.map (fun x => (x.1.2, x.2))) <$>
          (simulateQ (((impl.addLift challenge : QueryImpl _ (StateT (σ × τ) ProbComp)).addLift
          challengeQueryImpl) :
            QueryImpl _ (StateT (σ × τ) ProbComp))
            ((R.fiatShamirWithContext (fun x => (x, salt))).run stmt wit).run).run' (s, t) := by
  have h := compileFiatShamir_outputs (impl.addLift challenge : QueryImpl _
    (StateT (σ × τ) ProbComp)) R sampleSalt stmt wit
  erw [addLift_challengeQueryImpl_eq_add_empty
    (impl.addLift challenge : QueryImpl _ (StateT (σ × τ) ProbComp))
    (FSSaltedNARGString pSpec Salt),
    addLift_challengeQueryImpl_eq_add_empty
      (impl.addLift challenge : QueryImpl _ (StateT (σ × τ) ProbComp)) pSpec.Messages]
  have hr := congrArg (fun action => action.run' (s, t)) h
  simp only [StateT.run'_eq, StateT.run_map, StateT.run_bind, map_bind, Functor.map_map] at hr
  rw [liftComp_eq_liftM] at hr
  erw [show (simulateQ (impl.addLift challenge : QueryImpl (oSpec +
      fsVerifierMessageOracle (StmtIn × Salt) pSpec) (StateT (σ × τ) ProbComp))
      (liftM sampleSalt)).run (s, t) =
      (fun salt => (salt, s, t)) <$> saltLaw by
    rw [simulateQ_addLift_run_left, hSalt, bind_map_left]
    change (saltLaw >>= pure ∘ (fun salt => (salt, s, t))) = _
    exact bind_pure_comp (m := ProbComp) (fun salt => (salt, s, t)) saltLaw] at hr
  simpa only [bind_map_left, Function.comp_def, StateT.run'_eq, Functor.map_map] using hr

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- Stateful perfect completeness with an independent salt and a shared fixed challenge table. -/
theorem perfectCompleteness
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (fsInit : ProbComp (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (sampleSalt : OracleComp oSpec Salt) (saltLaw : ProbComp Salt)
    (hSalt : ∀ s, (simulateQ impl sampleSalt).run s = (fun salt => (salt, s)) <$> saltLaw)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (hComplete : R.perfectCompleteness init impl relIn relOut) :
    (R.compileFiatShamir sampleSalt).perfectCompleteness (do return (← init, ← fsInit))
      (impl.addLift fsChallengeQueryImpl') relIn relOut := by
  rw [Reduction.perfectCompleteness_eq_prob_one]
  intro stmt wit hin
  rw [OptionT.prEvent_mk_eq_one_iff]
  intro result hresult
  simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hresult
  obtain ⟨s, hs, f, _, hresult⟩ := hresult
  have hout := Set.mem_image_of_mem (Option.map (fun x => (x.1.2, x.2))) hresult
  rw [← support_map] at hout
  have hsplit := compileFiatShamir_run'_bind_salt impl fsChallengeQueryImpl' R
    sampleSalt saltLaw hSalt stmt wit s f
  let handler : QueryImpl (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)
      (StateT (σ × QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp) :=
    impl.addLift fsChallengeQueryImpl'
  let project (x : ((⟨!v[.P_to_V], !v[FSSaltedNARGString pSpec Salt]⟩ :
      ProtocolSpec 1).FullTranscript × StmtOut × WitOut) × StmtOut) := (x.1.2, x.2)
  have hout' : Option.map project result ∈
      support (Option.map project <$>
        (simulateQ (handler + emptyChallengeImpl (FSSaltedNARGString pSpec Salt)
          (StateT (σ × QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp))
          ((R.compileFiatShamir sampleSalt).run stmt wit).run).run' (s, f)) := by
    convert hout using 3
    congr 3
    ext q : 1
    exact isEmptyElim q.1
  erw [addLift_challengeQueryImpl_eq_add_empty handler (FSSaltedNARGString pSpec Salt),
    addLift_challengeQueryImpl_eq_add_empty handler pSpec.Messages] at hsplit
  erw [hsplit] at hout'
  obtain ⟨salt, _, hout⟩ := mem_support_bind_peel _ _ hout'
  obtain ⟨coreResult, hCoreResult, hSame⟩ := mem_support_map_peel _ _ hout
  have hCore := fiatShamirWithContext_perfectCompleteness init impl relIn relOut R
    (fun x => (x, salt)) hComplete f
  rw [Reduction.perfectCompleteness_eq_prob_one] at hCore
  have hGood := (OptionT.prEvent_mk_eq_one_iff _ _).mp (hCore stmt wit hin)
  obtain ⟨core, hSome, hRel, hAgree⟩ := hGood coreResult (by
    simp only [bind_assoc, pure_bind, mem_support_bind_iff]
    refine ⟨s, hs, ?_⟩
    convert hCoreResult using 1
    congr 3
    ext q : 1
    rcases q with q | q
    · rfl
    · exact isEmptyElim q.1)
  rw [hSome] at hSame
  cases result with
  | none => simp at hSame
  | some result =>
    refine ⟨result, rfl, ?_⟩
    have hPair : (core.1.2, core.2) = (result.1.2, result.2) := Option.some.inj hSame.symm
    obtain ⟨hOut, hVerdict⟩ := Prod.mk.inj hPair
    change (result.2, result.1.2.2) ∈ relOut ∧ result.1.2.1 = result.2
    rw [← hOut, ← hVerdict]
    exact ⟨hRel, hAgree⟩

open FiatShamir

local instance : ∀ q : (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain,
    SampleableType ((srVerifierMessageOracle (StmtIn × Salt) pSpec).Range q) :=
  fun q => inferInstanceAs (SampleableType (pSpec.Challenge q.1))

/-- A lazy challenge cache preserves completeness under stateful ambient oracles. -/
theorem completeness_randomOracle
    [DecidableEq (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain]
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (sampleSalt : OracleComp oSpec Salt) (saltLaw : ProbComp Salt)
    (hSalt : ∀ s, (simulateQ impl sampleSalt).run s = (fun salt => (salt, s)) <$> saltLaw)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut)) (ε : ℝ≥0)
    (hComplete : R.completeness init impl relIn relOut ε) :
    (R.compileFiatShamir sampleSalt).completeness
      (do return (← init, (∅ : (srVerifierMessageOracle (StmtIn × Salt) pSpec).QueryCache)))
      (fsRandomOracleImpl impl) relIn relOut ε := by
  intro stmt wit hin
  have hd := EvalDistEq.bind_right init fun s => show
    ((Option.map (fun x => (x.1.2, x.2))) <$>
      ((simulateQ ((fsRandomOracleImpl impl).addLift challengeQueryImpl : QueryImpl _
        (StateT (σ × (srVerifierMessageOracle (StmtIn × Salt) pSpec).QueryCache) ProbComp))
        ((R.compileFiatShamir sampleSalt).run stmt wit).run).run' (s, ∅))) =ᵈ
    ((Option.map (fun x => (x.1.2, x.2))) <$>
      ((simulateQ (impl.addLift challengeQueryImpl : QueryImpl _ (StateT σ ProbComp))
        (R.run stmt wit).run).run' s)) by
      rw [show fsRandomOracleImpl (Context := StmtIn × Salt) (pSpec := pSpec) impl =
          impl.addLift (srVerifierMessageOracle (StmtIn × Salt) pSpec).randomOracle from rfl,
        compileFiatShamir_run'_bind_salt impl
          (srVerifierMessageOracle (StmtIn × Salt) pSpec).randomOracle R sampleSalt saltLaw hSalt]
      apply EvalDistEq.trans (my := saltLaw >>= fun _ =>
        (Option.map (fun x => (x.1.2, x.2))) <$>
          ((simulateQ (impl.addLift challengeQueryImpl : QueryImpl _ (StateT σ ProbComp))
            (R.run stmt wit).run).run' s))
      · apply EvalDistEq.bind_right
        intro salt
        have he := R.fiatShamirWithContext_randomOracle_outputs impl
          (fun x => (x, salt)) stmt wit s
        let handler : QueryImpl (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)
            (StateT (σ × (srVerifierMessageOracle (StmtIn × Salt) pSpec).QueryCache) ProbComp) :=
          fsRandomOracleImpl impl
        erw [addLift_challengeQueryImpl_eq_add_empty handler pSpec.Messages] at he ⊢
        simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def] using he.map Prod.fst
      · let : MeasurableSpace (Option ((StmtOut × WitOut) × StmtOut)) := ⊤
        exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)
  have hp := hd.prEvent_eq (fun z => z.elim False (fun r =>
    (r.2, r.1.2) ∈ relOut ∧ r.1.1 = r.2))
  have hb := hComplete stmt wit hin
  simp only [OptionT.prEvent_mk, bind_assoc, pure_bind, map_bind] at hb ⊢
  simp only [map_bind, Functor.map_map, Option.elim_map, Function.comp_def] at hp ⊢
  convert hb.trans hp.ge using 1
  apply congrArg prEvent
  apply bind_congr
  intro s
  congr 3
  ext q : 1
  rcases q with q | q
  · rfl
  · exact isEmptyElim q.1

end Stateful
end CanonicalFS

section Application

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn Salt σ : Type}

/-- The typed and reduction-level compilers have the same completeness event. -/
theorem InteractiveProtocol.Core.compileFiatShamir_completeness_iff [VCVCompatible Salt]
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec Salt) (init : ProbComp σ)
    (impl : QueryImpl (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)
      (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) :
    (IP.toReduction.compileFiatShamir sampleSalt).completeness
        init impl relation acceptRejectRel ε ↔
      (IP.compileFiatShamir sampleSalt).completeness init impl relation ε := by
  simp only [Reduction.completeness, NonInteractiveArgument.completeness, OptionT.prEvent_eq_run]
  apply forall_congr'
  intro stmt
  apply forall_congr'
  intro wit
  apply imp_congr_right
  intro _
  rw [CanonicalFS.compileFiatShamir_run_option]
  simp only [liftComp_eq_liftM, QueryImpl.simulateQ_addLift_liftM_left]
  simp [InteractiveProtocol.Core.toReduction,
    InteractiveProver.toReductionProver, InteractiveVerifier.toReductionVerifier,
    NonInteractiveArgument.run, InteractiveProtocol.Core.compileFiatShamir,
    InteractiveProver.compileFiatShamir, InteractiveVerifier.compileFiatShamir,
    acceptRejectRel, OptionT.lift, MessagesUpTo.toMessages]

end Application

section UniformRouting

namespace CanonicalFS

variable {ι κ σ τ α : Type} {app : OracleSpec ι} {fs : OracleSpec κ}

/-- A routed ambient, private, or verifier-message query keeps its original interpretation. -/
theorem simulateQ_swapRight_uniform_apply (appImpl : QueryImpl app (StateT σ ProbComp))
    (fsImpl : QueryImpl fs (StateT τ ProbComp)) (q : ((app + unifSpec) + fs).Domain) :
    simulateQ ((appImpl.addLift fsImpl :
        QueryImpl (app + fs) (StateT (σ × τ) ProbComp)).withUniformCoins) (QueryImpl.swapRight q) =
      (appImpl.withUniformCoins.addLift fsImpl :
        QueryImpl ((app + unifSpec) + fs) (StateT (σ × τ) ProbComp)) q := by
  rcases q with (q | q) | q <;>
    simp only [QueryImpl.swapRight, simulateQ_HasQuery_query, QueryImpl.withUniformCoins,
      QueryImpl.addLift_def, QueryImpl.liftTarget_self,
      QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply]
  apply StateT.ext
  rintro ⟨s, t⟩
  let coin : ProbComp _ := liftM (unifSpec.query q)
  change (liftM coin : StateT (σ × τ) ProbComp _).run (s, t) =
    (liftM (liftM coin : StateT σ ProbComp _) : StateT (σ × τ) ProbComp _).run (s, t)
  rw [StateT.run_liftLeft, StateT.run_monadLift]
  change (do let a ← coin; pure (a, s, t)) = _
  simp only [monadLift_self, bind_assoc, pure_bind]

section Reduction

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Salt : Type}

/-- Moving the private-coin oracle after verifier messages preserves reduction completeness. -/
theorem compileFiatShamirUniform_completeness_iff
    [VCVCompatible Salt] [SampleableType Salt]
    (R : Reduction (app + unifSpec) StmtIn WitIn StmtOut WitOut pSpec)
    (init : ProbComp (σ × τ)) (impl : QueryImpl app (StateT σ ProbComp))
    (fsImpl : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) (StateT τ ProbComp))
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut)) (ε : ℝ≥0) :
    (R.compileFiatShamirUniform (Salt := Salt)).completeness init
        (impl.addLift fsImpl : QueryImpl _ (StateT (σ × τ) ProbComp)).withUniformCoins
        relIn relOut ε ↔
      (R.compileFiatShamir (sampleUniformRight Salt)).completeness init
        (impl.withUniformCoins.addLift fsImpl) relIn relOut ε := by
  apply (R.compileFiatShamir (sampleUniformRight Salt)).mapOracles_completeness_iff
  exact simulateQ_swapRight_uniform_apply impl fsImpl

end Reduction

/-- Moving the private-coin slot past the verifier-message oracle preserves both states. -/
theorem simulateQ_swapRight_uniform (appImpl : QueryImpl app (StateT σ ProbComp))
    (fsImpl : QueryImpl fs (StateT τ ProbComp))
    (oa : OracleComp ((app + unifSpec) + fs) α) :
    simulateQ ((appImpl.addLift fsImpl :
      QueryImpl (app + fs) (StateT (σ × τ) ProbComp)).withUniformCoins) oa.swapRight =
      simulateQ (appImpl.withUniformCoins.addLift fsImpl :
        QueryImpl ((app + unifSpec) + fs) (StateT (σ × τ) ProbComp)) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_swapRight_uniform_apply appImpl fsImpl) oa

/-- Routing the last oracle slots of both argument algorithms preserves completeness. -/
theorem completeness_swapRight_uniform {StmtIn WitIn ProofString : Type}
    (argument : NonInteractiveArgument ((app + unifSpec) + fs) StmtIn WitIn ProofString)
    (appImpl : QueryImpl app (StateT σ ProbComp)) (fsImpl : QueryImpl fs (StateT τ ProbComp))
    (init : ProbComp (σ × τ)) (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) :
    ({ prover := fun stmt wit => (argument.prover stmt wit).swapRight
       verifier := fun stmt proof => (argument.verifier stmt proof).swapRight } :
      NonInteractiveArgument ((app + fs) + unifSpec) StmtIn WitIn ProofString).completeness
      init ((appImpl.addLift fsImpl :
        QueryImpl (app + fs) (StateT (σ × τ) ProbComp)).withUniformCoins) relation ε ↔
    argument.completeness init (appImpl.withUniformCoins.addLift fsImpl) relation ε := by
  simp only [NonInteractiveArgument.completeness]
  apply forall_congr'
  intro stmt
  apply forall_congr'
  intro wit
  apply imp_congr_right
  intro _
  have hRun : (({ prover := fun stmt wit => (argument.prover stmt wit).swapRight
                  verifier := fun stmt proof => (argument.verifier stmt proof).swapRight } :
      NonInteractiveArgument ((app + fs) + unifSpec) StmtIn WitIn ProofString).run stmt wit) =
      (argument.run stmt wit).swapRight := by
    simp [NonInteractiveArgument.run, OracleComp.swapRight, simulateQ_bind]
  rw [hRun, simulateQ_swapRight_uniform]

end CanonicalFS

end UniformRouting
