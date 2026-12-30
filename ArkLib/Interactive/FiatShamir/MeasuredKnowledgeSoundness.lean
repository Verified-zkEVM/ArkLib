/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
public import ArkLib.Interactive.NonInteractive.MeasuredSecurity
public import ArkLib.Interactive.Security.StateRestoration.MeasuredOfRoundByRound

/-!
# Fiat–Shamir knowledge soundness with a measured extractor

`KnowledgeSoundness` turns an SR extractor `E` into the Fiat–Shamir extractor `E.toNARG`. That
extractor reads the completed view from the challenge entries of the verifier's log
(`completeFromLog`) and runs `E` on it. This file adds the cost of `E.toNARG` when `E` runs a
measured program.

## The program

`FiatShamir.viewProgram readCost stmt path` reads the view along `path`. It completes the path
with one read operation per challenge node, and the answer to the read at node `q` is the entry of
the verifier's log at the key `(stmt, q)`, if any. Each read costs `readCost`. The search for the
entry in the log is part of the uncharged answer, as for every operation of a
`PFunctor.FreeM.MeasuredProgram`. The program returns `none` at the first missing entry.

`FiatShamir.extractorProgram readCost program` runs `viewProgram` and then, on a present view, the
SR program `program` at that view on the output witness, the prover's log and the world portion
of the verifier's log. `E.toNARG` returns the run of this program when `E` returns the run of
`program` (`SRExtractor.toNARG_realizedByLogProgram`).

## The budget

With at most `k` challenge nodes on every path, the reads cost at most `k • readCost`. The SR
budget at the number of counted prover queries is unchanged, since `E.toNARG` passes the prover's
log to the SR program as it is. The Fiat–Shamir budget is therefore

```text
k • readCost + budget n stmt
```

for a budget monotone in `n` and nonnegative at `n = 0`, and for `0 ≤ readCost`. The second
condition covers the run that stops at a missing entry. That run is charged for every read up to
and including the failed one.

## Main definitions

* `FiatShamir.viewProgram`: read the completed view from the verifier's log.
* `FiatShamir.extractorProgram`: the program of `E.toNARG`.

## Main statements

* `FiatShamir.run_viewProgram`: the reading program returns `completeFromLog`.
* `SRExtractor.toNARG_realizedByLogProgram`: `E.toNARG` returns the run of `extractorProgram`.
* `Verifier.fiatShamir_knowledgeSoundnessWithResources_of_sr`: measured state-restoration
  knowledge soundness gives measured Fiat–Shamir knowledge soundness for `E.toNARG`, with the
  same error and the budget above.
* `Verifier.fiatShamir_knowledgeSoundnessWithResources_of_rbrKnowledgeSoundness`: a locally
  bounded measured knowledge state function gives measured Fiat–Shamir knowledge soundness with
  error `(Q + k) * e` at query budget `Q`.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

/-! ### Completion in another monad -/

/-- Completion commutes with every map between monads that preserves `pure` and `bind`. -/
theorem completeWith_natural {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n]
    [LawfulMonad n] (φ : ∀ {α : Type}, m α → n α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (q : ChallengeNode plainRoles protocol) → m (challengeSpec plainRoles protocol q)) :
    φ (completeWith protocol path draw) = completeWith protocol path fun q => φ (draw q) := by
  have hmap : ∀ {α β : Type} (f : α → β) (x : m α), φ (f <$> x) = f <$> φ x := by
    intro α β f x
    rw [map_eq_bind_pure_comp, hbind, map_eq_bind_pure_comp]
    simp only [Function.comp_apply, hpure]
    rfl
  induction protocol using FreeM.rec with
  | pure _ => cases path; exact hpure _
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, completeWith, hmap, ih]
      rfl
    | challenge C =>
      cases branch
      rw [completeWith, completeWith, hbind]
      congr 1
      funext value
      rw [hmap, ih]
      rfl

section Charge

variable {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
  {P : PFunctor.{0, 0}} (cost : P.A → ω)

private theorem charge_bind_le {α β : Type} (x : FreeM P α) (f : α → FreeM P β) {B C : ω}
    (hx : ∀ p : Path x, Path.charge cost x p ≤ B)
    (hf : ∀ a (q : Path (f a)), Path.charge cost (f a) q ≤ C) (q : Path (FreeM.bind x f)) :
    Path.charge cost (FreeM.bind x f) q ≤ B + C := by
  rw [Path.charge_splitBind]
  exact add_le_add (hx _) (hf _ _)

private theorem charge_optionT_map_le {α β : Type} (g : α → β) (y : OptionT (FreeM P) α) {B : ω}
    (hy : ∀ p : Path y.run, Path.charge cost y.run p ≤ B) (q : Path (g <$> y).run) :
    Path.charge cost (g <$> y).run q ≤ B := by
  have h := charge_bind_le cost y.run
    (fun o => match o with | some a => (pure (some (g a)) : FreeM P _) | none => pure none) hy
    (C := 0) (by rintro (_ | a) q <;> exact le_rfl) q
  rwa [add_zero] at h

/-- Completion in `OptionT (FreeM P)` charges at most the sum over the challenge nodes of the path
of the charges of the draws. -/
private theorem charge_completeWith_run_le (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (q : ChallengeNode plainRoles protocol) →
      OptionT (FreeM P) (challengeSpec plainRoles protocol q))
    (c : ChallengeNode plainRoles protocol → ω) (hc : ∀ q, 0 ≤ c q)
    (hdraw : ∀ q (p : Path (draw q).run), Path.charge cost (draw q).run p ≤ c q) :
    ∀ p : Path (completeWith protocol path draw).run,
      Path.charge cost (completeWith protocol path draw).run p ≤
        ∑ q ∈ challengeNodesOn plainRoles protocol path, c q := by
  induction protocol using FreeM.rec with
  | pure _ =>
    cases path
    intro p
    rw [challengeNodesOn, Finset.sum_empty]
    exact le_rfl
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, sum_challengeNodesOn_sender rfl]
      exact charge_optionT_map_le cost _ _
        (ih branch path _ _ (fun q => hc _) fun q => hdraw (ChallengeNode.child branch q))
    | challenge C =>
      cases branch
      rw [completeWith, sum_challengeNodesOn_receiver rfl]
      intro p
      refine charge_bind_le cost _ _ (hdraw ⟨.inl ⟨⟩, rfl⟩) ?_ p
      rintro (_ | value) q
      · exact Finset.sum_nonneg fun q _ => hc _
      · exact charge_optionT_map_le cost _ _
          (ih () path _ _ (fun q => hc _) fun q => hdraw ⟨.inr ⟨(), q.val⟩, q.property⟩) q

end Charge

private theorem output_map {P : PFunctor.{0, 0}} {α β : Type} (f : α → β) (x : FreeM P α)
    (q : Path (f <$> x)) :
    PFunctor.FreeM.output (f <$> x) q = f (PFunctor.FreeM.output x (Path.pullMap f x q)) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases q with ⟨b, q⟩
    exact ih b q

/-! ### The program of the Fiat–Shamir extractor -/

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {WitIn : Type} {WitOut : Transcript (ProtocolSpec.narg (Path protocol)) → Type}

local notation "World" => ambient + keyedChallengeSpec StmtIn protocol
local notation "compiled" => ProtocolSpec.narg (Path protocol)

namespace FiatShamir

/-- The interface of the reading program: one read per challenge node, answered by the recorded
challenge, if any. -/
abbrev readInterface (protocol : ProtocolSpec) : PFunctor.{0, 0} :=
  ⟨ChallengeNode plainRoles protocol, fun q => Option (challengeSpec plainRoles protocol q)⟩

/-- Complete `path` in the free monad of reads, drawing each challenge by one read and stopping at
the first missing answer. -/
def readView (protocol : ProtocolSpec) (path : Path protocol) :
    FreeM (readInterface protocol) (Option (TranscriptAt plainRoles protocol path)) :=
  (completeWith protocol path (m := OptionT (FreeM (readInterface protocol)))
    fun q => OptionT.mk (PFunctor.FreeM.liftBind (P := readInterface protocol) q
      PFunctor.FreeM.pure)).run

/-- The SR input that `SRExtractor.toNARG` passes on: the output witness, the prover's log and the
world portion of the verifier's log. -/
abbrev srInput (stmt : StmtIn) (path : Path protocol) :=
  (_ : TranscriptAt plainRoles protocol path) ×
    SRExtractor.ProgramInput ambient StmtIn protocol (fun _ path => WitOut ⟨path, ()⟩) stmt path

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]

/-- **The reading program.** At the statement `stmt` and path `path`, read the completed view from
the verifier's log with one read per challenge node, at price `readCost` each. The answer to the
read at node `q` is the verifier log's entry at `(stmt, q)`, if any. On success, return the view
with the output witness, the prover's log and the world portion of the verifier's log. -/
def viewProgram {ω : Type} (readCost : ω) (stmt : StmtIn) (path : Path protocol) :
    MeasuredProgram (WitOut ⟨path, ()⟩ × QueryLog World × QueryLog World)
      (Option (srInput (ambient := ambient) (WitOut := WitOut) stmt path)) ω where
  View := WitOut ⟨path, ()⟩ × QueryLog World × QueryLog World
  view := id
  Op := ChallengeNode plainRoles protocol
  spec _ q := Option (challengeSpec plainRoles protocol q)
  program x := Option.map (fun view => ⟨view, (x.1, x.2.1, QueryLog.fst x.2.2)⟩) <$>
    readView protocol path
  answer x q := (QueryLog.snd x.2.2).lookup? (stmt, q)
  cost _ := readCost

/-- The reading program returns the view that `completeFromLog` reads from the verifier's log. -/
theorem run_viewProgram {ω : Type} (readCost : ω) (stmt : StmtIn) (path : Path protocol)
    (x : WitOut ⟨path, ()⟩ × QueryLog World × QueryLog World) :
    (viewProgram readCost stmt path).run x =
      (completeFromLog stmt path x.2.2).map
        fun view => ⟨view, (x.1, x.2.1, QueryLog.fst x.2.2)⟩ := by
  let h : (q : ChallengeNode plainRoles protocol) →
      Id (Option (challengeSpec plainRoles protocol q)) :=
    fun q => pure ((QueryLog.snd x.2.2).lookup? (stmt, q))
  have hnat := completeWith_natural (m := OptionT (FreeM (readInterface protocol))) (n := Option)
    (fun y => (y.run.liftM h).run) (fun _ => rfl) ?_ protocol path
    (fun q => OptionT.mk (PFunctor.FreeM.liftBind (P := readInterface protocol) q
      PFunctor.FreeM.pure))
  · simp only [MeasuredProgram.run, viewProgram, FreeM.liftM_map]
    rw [completeFromLog, complete, simulateQ_completeWith]
    change Option.map _ (((readView protocol path).liftM h).run) = _
    rw [readView, hnat]
    refine congrArg _ (congrArg (completeWith protocol path) (funext fun q => ?_))
    simp only [keyByStatement, simulateQ_spec_query, QueryCache.toPartialImpl_apply]
    rfl
  · intro α β y f
    simp only [OptionT.run_bind, Option.elimM, FreeM.liftM_bind]
    generalize (y.run.liftM h) = r
    rcases r with _ | a <;> rfl

/-- **The program of the Fiat–Shamir extractor.** Read the completed view from the verifier's log
with `viewProgram`, then run the SR program `program` at that view. Return `none` if an entry is
missing. -/
def extractorProgram {ω : Type} (readCost : ω)
    (program : SRExtractor.Program ambient StmtIn protocol WitIn
      (fun _ path => WitOut ⟨path, ()⟩) ω) :
    Extractor.StraightLine.LogProgram World compiled StmtIn WitIn WitOut ω
  | stmt, ⟨path, ()⟩ =>
    (MeasuredProgram.sigma fun view => program stmt path view).optionBind.comp
      (viewProgram readCost stmt path)

end FiatShamir

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]

/-- If the SR extractor `E` returns the run of `program`, its Fiat–Shamir translation returns the
run of `FiatShamir.extractorProgram readCost program`. -/
theorem SRExtractor.toNARG_realizedByLogProgram {ω : Type}
    {E : SRExtractor ambient StmtIn protocol WitIn (fun _ path => WitOut ⟨path, ()⟩)}
    {program : SRExtractor.Program ambient StmtIn protocol WitIn
      (fun _ path => WitOut ⟨path, ()⟩) ω}
    (h : E.RealizedBy program) (readCost : ω) :
    E.toNARG.RealizedByLogProgram (FiatShamir.extractorProgram readCost program) := by
  rintro stmt ⟨path, ⟨⟩⟩ out proveLog verifyLog
  change _ = pure (((MeasuredProgram.sigma fun view => program stmt path view).optionBind.comp
    (FiatShamir.viewProgram readCost stmt path)).run (out, proveLog, verifyLog))
  rw [MeasuredProgram.run_comp, FiatShamir.run_viewProgram, MeasuredProgram.run_optionBind]
  simp only [SRExtractor.toNARG]
  cases completeFromLog stmt path verifyLog with
  | none => rfl
  | some view =>
    rw [Option.map_some, Option.bind_some, MeasuredProgram.run_sigma]
    exact h stmt path view out proveLog (QueryLog.fst verifyLog)

namespace FiatShamir

variable {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Every completed path of `readView` costs at most `readCost` per challenge node of the path. -/
theorem charge_readView_le {readCost : ω} (hread : 0 ≤ readCost) (path : Path protocol)
    (p : Path (readView protocol path)) :
    Path.charge (fun _ => readCost) (readView protocol path) p ≤
      (challengeNodesOn plainRoles protocol path).card • readCost := by
  rw [← Finset.sum_const]
  exact charge_completeWith_run_le (fun _ => readCost) protocol path _ (fun _ => readCost)
    (fun _ => hread) (by rintro q ⟨b, ⟨⟩⟩; exact (add_zero _).le) p

/-- With at most `k` challenge nodes on every path, every completed path of the reading program
costs at most `k • readCost`. -/
theorem viewProgram_costAtMost {readCost : ω} (hread : 0 ≤ readCost) {k : ℕ}
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) (stmt : StmtIn)
    (path : Path protocol) :
    (viewProgram (ambient := ambient) (WitOut := WitOut) readCost stmt path).CostAtMost
      (k • readCost) := fun _ p =>
  (Path.charge_pullMap _ _ p).trans_le ((charge_readView_le hread path _).trans
    (nsmul_le_nsmul_left hread (hcount path)))

/-- The number of counted prover queries in an optional SR input, `0` when it is absent. -/
def srInputSize (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
    [DecidablePred counts] {stmt : StmtIn} {path : Path protocol} :
    Option (srInput (ambient := ambient) (WitOut := WitOut) stmt path) → ℕ
  | none => 0
  | some y => SRExtractor.countedQueries counts y.2.2.1

omit [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω] in
/-- The output of the reading program has at most as many counted prover queries as its input.
A present view comes with the prover's log unchanged, and an absent one has size `0`. -/
theorem viewProgram_outputWithin
    (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
    [DecidablePred counts] (readCost : ω) (stmt : StmtIn) (path : Path protocol) :
    (viewProgram (ambient := ambient) (WitOut := WitOut) readCost stmt path).OutputWithin
      (fun x => NARG.countedQueries counts x.2.1) (srInputSize counts) id := fun x p => by
  have key : ∀ o : Option (TranscriptAt plainRoles protocol path),
      srInputSize counts (o.map fun view =>
        (⟨view, (x.1, x.2.1, QueryLog.fst x.2.2)⟩ : srInput stmt path)) ≤
        NARG.countedQueries counts x.2.1 := by
    rintro (_ | view)
    · exact Nat.zero_le _
    · exact le_rfl
  erw [output_map]
  exact key _

end FiatShamir

/-! ### Measured Fiat–Shamir knowledge soundness -/

variable [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  (world : StatefulOracle unifSpec ambient) (V : Verifier ambient protocol StmtIn StmtOut)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]
  {ProverOut : Transcript (ProtocolSpec.narg (Path protocol)) → Type} {DecodedWit : Type}
  {outputRelation : Set (StmtOut × DecodedWit)}

local notation "Decoder" => StmtIn → Extractor.OutputDecoder (protocol := compiled)
    (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit

/-- **Measured state-restoration knowledge soundness gives measured Fiat–Shamir knowledge
soundness.** Let `E` meet `Verifier.srKnowledgeSoundnessWithResources` with the translated
decoder, error `error`, program `program` and budget `budget`, monotone in the number of counted
queries and nonnegative at `0`. Let `0 ≤ readCost`, and let every path have at most `k` challenge
nodes. Then `E.toNARG`
makes the compiled verifier knowledge sound at every query budget `Q` with error `error Q`. It
returns the run of `FiatShamir.extractorProgram readCost program`, and every completed path of
that program costs at most `k • readCost + budget n stmt` on an input whose prover log has `n`
counted entries. -/
theorem Verifier.fiatShamir_knowledgeSoundnessWithResources_of_sr
    {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
    (inputRelation : Set (StmtIn × WitIn)) (D : Decoder)
    {E : SRExtractor ambient StmtIn protocol WitIn (fun _ path => WitOut ⟨path, ()⟩)}
    {error : ℕ → ℝ≥0∞}
    {program : SRExtractor.Program ambient StmtIn protocol WitIn
      (fun _ path => WitOut ⟨path, ()⟩) ω}
    {budget : ℕ → StmtIn → ω}
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation
      (FiatShamir.srClaim D) (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E error program
      budget)
    (hmono : ∀ stmt, Monotone fun n => budget n stmt) (hzero : ∀ stmt, 0 ≤ budget 0 stmt)
    {readCost : ω} (hread : 0 ≤ readCost) {k : ℕ}
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    NARG.Verifier.knowledgeSoundnessWithResources V.fiatShamir (world.prod (.cached _)) counts
      inputRelation outputRelation D E.toNARG error
      (FiatShamir.extractorProgram readCost program)
      (fun n stmt => k • readCost + budget n stmt) := by
  refine ⟨fun q => ?_, SRExtractor.toNARG_realizedByLogProgram h.2.1 readCost, ?_⟩
  · apply (V.fiatShamir_knowledgeSoundnessWithExtractor_iff_sr world counts q
      inputRelation D E.toNARG (error q)).mpr
    rw [SRExtractor.toSR_toNARG]
    exact h.1 q
  · rintro stmt ⟨path, ⟨⟩⟩
    have houter : (MeasuredProgram.sigma fun view => program stmt path view).optionBind.CostWithin
        (FiatShamir.srInputSize counts) (fun n => budget n stmt) := by
      rintro (_ | ⟨view, y⟩) p
      · exact hzero stmt
      · exact (Path.charge_pullMapLens _ _ p).trans_le (h.2.2 stmt path view y _)
    exact houter.comp (hmono stmt)
      ((FiatShamir.viewProgram_costAtMost hread hcount stmt path).costWithin _)
      (FiatShamir.viewProgram_outputWithin counts readCost stmt path)

/-- **Round-by-round knowledge soundness gives measured Fiat–Shamir knowledge soundness.** Under
the premises of `Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform` for
the translated decoder, the extractor `(M.srExtractor decode).toNARG` makes the compiled verifier
knowledge sound with error `(Q + k) * e` at every query budget `Q`. It returns the run of the
named program `FiatShamir.extractorProgram readCost (M.srProgram decodeProgram)`, and every
completed path of that program costs at most

```text
k • readCost + (decodeBound stmt + (leafBound + moves • stepBound + rootBound)).
```

The first term reads the `k` or fewer challenge entries from the verifier's log. The second is
the cost of decoding and of the backward maps of `M`. -/
theorem Verifier.fiatShamir_knowledgeSoundnessWithResources_of_rbrKnowledgeSoundness
    {inputRelation : Set (StmtIn × WitIn)} (D : Decoder) {W : StmtIn → Transcript protocol → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop}
    {Kind : Type} [Finite Kind]
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    {rootBound stepBound leafBound : Kind → ℕ} {decodeBound : StmtIn → Kind → ℕ} {moves : ℕ}
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation) (fun stmt tr wit =>
        V.validAcceptance world.impl stmt tr (Set.ofPred fun t => relOut stmt tr t wit)))
    (bounded : M.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (decode : ∀ stmt (tr : Transcript protocol), WitOut ⟨tr.path, ()⟩ → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hdecode : ∀ stmt tr, (decodeProgram stmt tr).budget ≤ decodeBound stmt)
    (hmoves : ∀ tr : Transcript protocol, (completeSpine plainRoles tr).length ≤ moves)
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k)
    (readCost : Kind → ℕ) :
    NARG.Verifier.knowledgeSoundnessWithResources V.fiatShamir (world.prod (.cached _)) counts
      inputRelation outputRelation D
      ((M.srExtractor (ambient := ambient) (WitOut := fun _ path => WitOut ⟨path, ()⟩)
        decode).toNARG)
      (fun Q => (Q + k : ℕ) * e)
      (FiatShamir.extractorProgram readCost (M.srProgram decodeProgram))
      (fun _ stmt => k • readCost +
        (decodeBound stmt + (leafBound + moves • stepBound + rootBound))) :=
  V.fiatShamir_knowledgeSoundnessWithResources_of_sr world counts inputRelation D
    (Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform
      (statement := FiatShamir.srClaim D) (witness := FiatShamir.srWitness D)
      (WitOut := fun _ path => WitOut ⟨path, ()⟩) M bounded budget decode decodeProgram hdecode
      hmoves hrel hcounts hε hcount)
    (fun _ => monotone_const) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _) hcount

end Interactive
