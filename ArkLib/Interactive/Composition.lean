/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Verifier
public import PolyFun.Interaction.TwoParty.Lens.Compose

/-!
# Sequential composition of protocol parties

Let `protocol₁` be a protocol and, for each path `path` of `protocol₁`, let `protocol₂ path` be a
protocol. The appended protocol `protocol₁.append protocol₂` runs `protocol₁` and then the protocol
`protocol₂ path` chosen by the path `path` that `protocol₁` took. This file appends the parties of
the two parts: the provers, the samplers and the verifiers.
`ArkLib.Interactive.Composition.Reduction` puts them together into `Reduction.append`, and
`ArkLib.Interactive.Security.Composition` proves that completeness and soundness compose.

* **Transcripts.** `Generic.Transcript.split` cuts a transcript of `protocol₁.append protocol₂` into
  a transcript of `protocol₁` and a transcript of the suffix. `TranscriptAt.split` does the same for
  a transcript at a given path, such as a verifier's view, and `PlainView.split` and `View.split`
  are its cases for the two kinds of verifier.
* **Provers.** `Generic.ProverStrategy.append p f` runs the prover `p` on `protocol₁`.
  When `p` finishes,
  the effectful function `f` computes the suffix prover from the prefix transcript and the prefix
  output.
* **Samplers.** `appendSampler` draws the challenges of `protocol₁`, then those of the suffix
  chosen by the prefix path. A family of challenge draws for `protocol₁.append protocol₂` is the
  same as one for `protocol₁` together with one for each suffix: `prefixDraw` and `suffixDraw`
  restrict a family to the two parts, and `combineDraw` puts two families together. Hence the
  sampler of the appended protocol is the append of the two samplers.
* **Plain verifiers.** `Verifier.append V₁ V₂` decides once the whole interaction has finished. It
  runs `V₁.decide` on the prefix view. If `V₁` accepts with an intermediate statement `mid`, it
  runs the decision of `V₂ path₁` from `mid` on the suffix view, and otherwise it rejects without
  running the second decision.
* **Oracle verifiers.** `OracleVerifier.append` runs the same two decisions, but these decisions
  query oracles. The prefix decision queries the input oracles and the prefix messages
  (`prefixRoute`). The input oracles of the suffix decision are the output oracles of `V₁`, so its
  queries to them go through `V₁.outputMap` (`suffixRoute`). The composed verifier also needs an
  output map. That map sees the statement, the path and the view, but not the intermediate
  statement, which the prefix decision computes and which may depend on ambient oracle answers. An
  `OutputCompatibility` supplies such a map with a proof that it agrees with the suffix's output map
  at every intermediate statement the prefix decision can accept.

## Main definitions

* `TranscriptAt.split`, `PlainView.split`, `View.split`: split a transcript at a path of the
  appended protocol.
* `Generic.ProverStrategy.append`: run a prover on `protocol₁`, then the suffix prover it computes.
* `appendSampler`: the sampler of `protocol₁` followed by the sampler of the suffix.
* `prefixDraw`, `suffixDraw`, `combineDraw`: restrict and combine families of challenge draws.
* `Verifier.append`: the prefix decision followed, on acceptance, by the suffix decision.
* `OracleVerifier.prefixRoute`, `OracleVerifier.suffixRoute`: where the oracle queries of the two
  decisions go in the oracles of the appended protocol.
* `OracleVerifier.OutputCompatibility`: an output map for the composed oracle verifier, with its
  agreement with the suffix's output map.
* `OracleVerifier.append`: the composed oracle verifier.

## Main statements

* `run_appendSampler`: running `Generic.ProverStrategy.append p f` against `appendSampler`
  runs `p` against
  the prefix sampler, then `f`, then the suffix prover against the suffix sampler.
* `run_splitSampler`: any prover of the appended protocol runs in the same way, through its prefix
  part `Focal.splitPrefix`.
* `plainSampler_append_eq`, `sampler_append_eq`: the sampler of an appended protocol is
  `appendSampler` of the restricted draws.
* `Verifier.append_decide_transcript`: on an appended transcript, `Verifier.append` decides on the
  two transcripts it was built from.
* `OracleVerifier.append_decideWith`: with its oracle queries answered, the composed oracle decision
  is the prefix decision followed by the suffix decision on the routed data.
* `Verifier.support_append`, `OracleVerifier.support_append`: an accepted result of the composed
  decision comes from an accepted result of the prefix decision and an accepted result of the suffix
  decision, run from the ambient state where the prefix decision ended.

## Implementation notes

`TranscriptAt.split` transports the split transcripts along `project_split`, so it does not reduce
on a concrete transcript. `TranscriptAt.split_val`, `TranscriptAt.split_pair` and
`TranscriptAt.split_append` give its value in the forms that proofs rewrite with.

The output types of the composed parties at a path of the appended protocol are those of the suffix
at the split path (`splitFamily`, `OracleVerifier.splitOutputs`). PolyFun's `Path.LiftAppend`
describes the same family. The split form lets a composed decision return the suffix's output
without a cast.
-/

@[expose] public section

universe u uA v w uV

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

/-! ### Splitting transcripts -/

-- `project_split` and `TranscriptAt.split` are generic in the polynomial and the lens; they are
-- candidates for PolyFun's path ledger, with `View.split` and `PlainView.split` remaining here.

/-- Splitting a transcript of `protocol₁.append protocol₂` and taking the paths of the two parts
gives the split of its path. -/
theorem project_split {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol₁ : FreeM P PUnit.{u + 1}) (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1})
    (tr : Generic.Transcript roles (protocol₁.append protocol₂)) :
    (let z := Generic.Transcript.split protocol₁ protocol₂ tr
     (⟨Generic.Transcript.path z.1, Generic.Transcript.path z.2⟩ :
       (path' : Path protocol₁) × Path (protocol₂ path'))) =
      Path.split protocol₁ protocol₂ tr.path := by
  let z := Generic.Transcript.split protocol₁ protocol₂ tr
  have h := congrArg (Path.split protocol₁ protocol₂)
    (Generic.Transcript.path_append protocol₁ protocol₂ z.1 z.2)
  simpa only [z, Generic.Transcript.append_split, Path.split_append] using h.symm

/-- The paths of the two parts of a split transcript are the split of its path. This is
`project_split` without its `let`, the form that rewriting needs. -/
theorem Generic.Transcript.split_paths_eq {P : PFunctor.{uA, u}} {roles : PFunctor.Lens
    P rolePoly.{u}}
    {protocol₁ : FreeM P PUnit.{u + 1}} {protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}}
    (tr : Generic.Transcript roles (protocol₁.append protocol₂)) :
    (⟨(Generic.Transcript.split protocol₁ protocol₂ tr).1.path, (Generic.Transcript.split
      protocol₁ protocol₂
      tr).2.path⟩ :
      (path' : Path protocol₁) × Path (protocol₂ path')) = Path.split protocol₁ protocol₂ tr.path :=
  project_split roles protocol₁ protocol₂ tr

/-- Split a transcript at a path `path` of `protocol₁.append protocol₂` into transcripts at the two
parts of `Path.split protocol₁ protocol₂ path`. The transcripts are those of
`Generic.Transcript.split`, transported along `project_split`. -/
def TranscriptAt.split {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol₁ : FreeM P PUnit.{u + 1}) (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1})
    (path' : Path (protocol₁.append protocol₂)) (v : TranscriptAt roles (protocol₁.append
      protocol₂) path') :
    TranscriptAt roles protocol₁ (Path.split protocol₁ protocol₂ path').1 ×
      TranscriptAt roles (protocol₂ (Path.split protocol₁ protocol₂ path').1) (Path.split protocol₁
        protocol₂ path').2 := by
  rcases v with ⟨tr, rfl⟩
  let z := Generic.Transcript.split protocol₁ protocol₂ tr
  have h := project_split roles protocol₁ protocol₂ tr
  exact h ▸ (show TranscriptAt roles protocol₁ (Generic.Transcript.path z.1) ×
    TranscriptAt roles (protocol₂ (Generic.Transcript.path z.1)) (Generic.Transcript.path z.2) from
      (⟨z.1, rfl⟩, ⟨z.2, rfl⟩))

/-- Splitting a transcript at a path of an appended shape splits the transcript itself, whatever
the proof that the transcript has that path.

`TranscriptAt.split` transports along a shape equality, so the split of a transcript at a path
built from a concrete transcript does not reduce. The transcripts it carries are those of
`Generic.Transcript.split`. -/
theorem TranscriptAt.split_val {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol₁ : FreeM P PUnit.{u + 1}) (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1})
    (path' : Path (protocol₁.append protocol₂)) (v : TranscriptAt roles (protocol₁.append
      protocol₂) path') :
    (TranscriptAt.split roles protocol₁ protocol₂ path' v).1.1 = (Generic.Transcript.split protocol₁
      protocol₂ v.1).1 ∧
      HEq (TranscriptAt.split roles protocol₁ protocol₂ path' v).2.1
        (Generic.Transcript.split protocol₁
        protocol₂ v.1).2 := by
  rcases v with ⟨tr, rfl⟩
  unfold TranscriptAt.split
  dsimp only
  generalize project_split roles protocol₁ protocol₂ tr = h
  revert h
  generalize Path.split protocol₁ protocol₂ tr.path = q
  rintro rfl
  exact ⟨rfl, HEq.rfl⟩

/-- `TranscriptAt.split`, paired with the split path, is `Generic.Transcript.split` paired with the
paths of its two parts. -/
theorem TranscriptAt.split_pair {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol₁ : FreeM P PUnit.{u + 1}) (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1})
    (path : Path (protocol₁.append protocol₂)) (v : TranscriptAt roles (protocol₁.append protocol₂)
      path) :
    (⟨Path.split protocol₁ protocol₂ path, TranscriptAt.split roles protocol₁ protocol₂ path v⟩ :
      (ps : (path₁ : Path protocol₁) × Path (protocol₂ path₁)) ×
        TranscriptAt roles protocol₁ ps.1 × TranscriptAt roles (protocol₂ ps.1) ps.2) =
      let z := Generic.Transcript.split protocol₁ protocol₂ v.val
      ⟨⟨Generic.Transcript.path z.1, Generic.Transcript.path z.2⟩, ⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩ := by
  rcases v with ⟨tr, rfl⟩
  dsimp only [TranscriptAt.split]
  apply Sigma.ext (project_split roles protocol₁ protocol₂ tr).symm
  exact eqRec_heq (φ := fun ps : (path₁ : Path protocol₁) × Path (protocol₂ path₁) =>
    TranscriptAt roles protocol₁ ps.1 × TranscriptAt roles (protocol₂ ps.1) ps.2) (project_split
      roles protocol₁ protocol₂ tr) _

/-- Splitting the transcript of an appended run, with its view, returns the prefix and suffix
transcripts and their own views. -/
theorem TranscriptAt.split_append {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol₁ : FreeM P PUnit.{u + 1}) (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1})
      {X : Sort*}
    (G : (path : Path protocol₁) → (q : Path (protocol₂ path)) → TranscriptAt roles protocol₁ path
      → TranscriptAt roles (protocol₂ path) q → X)
    (tr₁ : Generic.Transcript roles protocol₁) (tr₂ : Generic.Transcript roles
      (protocol₂ tr₁.path)) :
    G (Path.split protocol₁ protocol₂ (Generic.Transcript.path (Generic.Transcript.append
      protocol₁ protocol₂ tr₁
      tr₂))).1
      (Path.split protocol₁ protocol₂ (Generic.Transcript.path (Generic.Transcript.append
        protocol₁ protocol₂ tr₁
        tr₂))).2
      (TranscriptAt.split roles protocol₁ protocol₂ _ ⟨Generic.Transcript.append
        protocol₁ protocol₂ tr₁
        tr₂, rfl⟩).1
      (TranscriptAt.split roles protocol₁ protocol₂ _ ⟨Generic.Transcript.append
        protocol₁ protocol₂ tr₁
        tr₂, rfl⟩).2 =
    G tr₁.path tr₂.path ⟨tr₁, rfl⟩ ⟨tr₂, rfl⟩ := by
  have key : ∀ (tr : Generic.Transcript roles (protocol₁.append protocol₂)),
      G (Path.split protocol₁ protocol₂ tr.path).1
        (Path.split protocol₁ protocol₂ tr.path).2
        (TranscriptAt.split roles protocol₁ protocol₂ _ ⟨tr, rfl⟩).1 (TranscriptAt.split roles
          protocol₁ protocol₂ _ ⟨tr, rfl⟩).2 =
      G (Generic.Transcript.path (Generic.Transcript.split protocol₁ protocol₂ tr).1)
        (Generic.Transcript.path (Generic.Transcript.split protocol₁ protocol₂ tr).2)
        ⟨(Generic.Transcript.split protocol₁ protocol₂ tr).1, rfl⟩ ⟨(Generic.Transcript.split
          protocol₁ protocol₂
          tr).2, rfl⟩ := by
    intro tr
    simp only [TranscriptAt.split]
    generalize project_split roles protocol₁ protocol₂ tr = h
    generalize Path.split protocol₁ protocol₂ tr.path = w at h ⊢
    subst h
    rfl
  rw [key, Generic.Transcript.split_append]

/-- `TranscriptAt.split` for the views of oracle verifiers. -/
abbrev View.split := TranscriptAt.split viewRoles

/-- `TranscriptAt.split` for the views of plain verifiers. -/
abbrev PlainView.split := TranscriptAt.split plainRoles

/-! ### Appending plain verifiers -/

/-- The output family of an appended protocol: at a path of the appended tree, the suffix's
output at the split path. PolyFun's `Path.LiftAppend` is the same family by `liftAppend_split`;
the split form lets a composed decision return the suffix's output without a transport. -/
abbrev splitFamily {P : PFunctor.{uA, u}} {protocol₁ : FreeM P PUnit.{u + 1}}
    {protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}} (U : (path' : Path protocol₁) → Path
      (protocol₂ path') → Type uV)
    (path' : Path (protocol₁.append protocol₂)) : Type uV :=
  U (Path.split protocol₁ protocol₂ path').1 (Path.split protocol₁ protocol₂ path').2

/-- The plain verifier of `protocol₁.append protocol₂`. It decides once the whole interaction has
finished: it runs `V₁` on the prefix view and, if `V₁` accepts with an intermediate statement
`mid`, runs `V₂ path₁` from `mid` on the suffix view. If `V₁` rejects, the composed verifier
rejects without running `V₂`.

The intermediate statement type `StmtOut path₁` may depend on the prefix path `path₁`. The output
at a path of the appended protocol is the output of `V₂` at the split path (`splitFamily`). -/
def Verifier.append {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut : Path
      protocol₁ → Type}
    {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path)) :
    Verifier ambient (protocol₁.append protocol₂) StmtIn (splitFamily U) where
  decide stmt path v := do
    let z := Path.split protocol₁ protocol₂ path
    let views := PlainView.split protocol₁ protocol₂ path v
    let mid ← V₁.decide stmt z.1 views.1
    (V₂ z.1).decide mid z.2 views.2

/-- The decision of `Verifier.append`: the prefix decision on the prefix view, then, on acceptance,
the suffix decision on the suffix view. -/
theorem Verifier.append_decide {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type} {StmtOut : Path
      protocol₁ → Type}
    {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (stmt : StmtIn) (path : Path (protocol₁.append protocol₂)) (v : PlainView (protocol₁.append
      protocol₂) path) :
    (V₁.append V₂).decide stmt path v = (do
      let mid ← V₁.decide stmt (Path.split protocol₁ protocol₂ path).1 (PlainView.split protocol₁
        protocol₂ path v).1
      (V₂ (Path.split protocol₁ protocol₂ path).1).decide mid (Path.split protocol₁ protocol₂
        path).2
        (PlainView.split protocol₁ protocol₂ path v).2) := rfl

/-- On the view of an appended transcript `Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂`,
the decision of `Verifier.append` runs `V₁` on the view of `tr₁` and `V₂` on the view of `tr₂`. -/
theorem Verifier.append_decide_transcript {ι : Type}
    {ambient : OracleSpec.{0, 0} ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (stmt : StmtIn) (tr₁ : Transcript protocol₁)
    (tr₂ : Transcript (protocol₂ tr₁.path)) :
    (V₁.append V₂).decide stmt
        (Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (toPlainView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)) ≍ (do
      let mid ← V₁.decide stmt tr₁.path (toPlainView protocol₁ tr₁)
      (V₂ tr₁.path).decide mid tr₂.path
        (toPlainView _ tr₂)) := by
  let fold := fun z : (ps : (path₁ : Path protocol₁) × Path (protocol₂ path₁)) ×
      TranscriptAt plainRoles protocol₁ ps.1 × TranscriptAt plainRoles (protocol₂ ps.1) ps.2 =>
    (⟨z.1, (do
    let mid ← V₁.decide stmt z.1.1 z.2.1
    (V₂ z.1.1).decide mid z.1.2 z.2.2)⟩ :
      (ps : (path₁ : Path protocol₁) × Path (protocol₂ path₁)) × OptionT (OracleComp ambient)
        (U ps.1 ps.2))
  have h := TranscriptAt.split_pair plainRoles protocol₁ protocol₂ _
    (toPlainView _ (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
  dsimp only [toPlainView] at h
  rw [Generic.Transcript.split_append] at h
  exact (Sigma.mk.inj_iff.mp (congrArg fold h)).2

/-- With the ambient queries answered by a stateful handler, the decision of `Verifier.append` runs
the prefix decision and then, on acceptance, the suffix decision from the state where the prefix
decision ended. -/
theorem Verifier.simulateQ_append_run {ι : Type} {σ : Type} {ambient : OracleSpec ι}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (impl : QueryImpl ambient (StateT σ m)) (stmt : StmtIn)
    (path : Path (protocol₁.append protocol₂)) (v : PlainView (protocol₁.append protocol₂) path)
      (state : σ) :
    (simulateQ impl ((V₁.append V₂).decide stmt path v).run).run state =
      (simulateQ impl (V₁.decide stmt (Path.split protocol₁ protocol₂ path).1
        (PlainView.split protocol₁ protocol₂ path v).1).run).run state >>= fun
        | (none, state') => pure (none, state')
        | (some mid, state') => (simulateQ impl
            ((V₂ (Path.split protocol₁ protocol₂ path).1).decide mid (Path.split protocol₁
              protocol₂ path).2
              (PlainView.split protocol₁ protocol₂ path v).2).run).run state' := by
  simp only [Verifier.append, OptionT.run_bind, Option.elimM, simulateQ_bind, StateT.run_bind]
  congr 1
  funext result
  rcases result with ⟨_ | mid, state'⟩ <;> simp

/-- If the decision of `Verifier.append` can accept with output `out` and final state `final`, then
the prefix decision can accept with some `mid` and end in some state `between`, and the suffix
decision from `mid`, started in `between`, can accept with `out` and end in `final`. -/
theorem Verifier.support_append {ι : Type} {σ : Type} {ambient : OracleSpec ι}
    {m : Type → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type}
    {StmtOut : Path protocol₁ → Type} {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) (StmtOut path) (U path))
    (impl : QueryImpl ambient (StateT σ m)) (stmt : StmtIn)
    (path : Path (protocol₁.append protocol₂)) (v : PlainView (protocol₁.append protocol₂) path)
      (state final : σ)
    (out : splitFamily U path)
    (h : (some out, final) ∈ MonadAttach.support
      ((simulateQ impl ((V₁.append V₂).decide stmt path v).run).run state)) :
    ∃ mid between,
      (some mid, between) ∈ MonadAttach.support
        ((simulateQ impl (V₁.decide stmt (Path.split protocol₁ protocol₂ path).1
          (PlainView.split protocol₁ protocol₂ path v).1).run).run state) ∧
      (some out, final) ∈ MonadAttach.support
        ((simulateQ impl ((V₂ (Path.split protocol₁ protocol₂ path).1).decide mid
          (Path.split protocol₁ protocol₂ path).2 (PlainView.split protocol₁ protocol₂ path
            v).2).run).run between) := by
  rw [Verifier.simulateQ_append_run] at h
  obtain ⟨⟨_ | mid, between⟩, hmid, hout⟩ := LawfulMonadAttach.canReturn_bind_imp' h
  · have hn := LawfulMonadAttach.eq_of_canReturn_pure hout
    cases congrArg Prod.fst hn
  · exact ⟨mid, between, hmid, hout⟩

/-! ### Appending provers and samplers -/

/-- The prover of `protocol₁.append protocol₂`. `Generic.ProverStrategy.append p f` runs `p`
on `protocol₁`.
When `p` finishes with transcript `tr` and output `mid`, it runs `f tr mid`, which computes the
suffix prover, and then runs that prover on `protocol₂ tr.path`. This is PolyFun's `Focal.compFlat`.
-/
abbrev Generic.ProverStrategy.append := @Focal.compFlat

/-- The sampler of `protocol₁.append protocol₂`: it answers the challenges of `protocol₁` with
`draw₁`, then those of the suffix `protocol₂ path` with `draw₂ path`, where `path` is the prefix
path. -/
def appendSampler {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {m : Type → Type} [Monad m]
    (protocol₁ : FreeM P Unit) (protocol₂ : Path protocol₁ → FreeM P Unit)
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c))
    (draw₂ : (path' : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path')) → m
      (challengeSpec roles (protocol₂ path') c)) :
    Counterpart roles m (protocol₁.append protocol₂) (fun _ => PUnit) :=
  Counterpart.appendFlat (samplerEnd roles protocol₁ draw₁)
    (fun tr _ => sampler roles _ (draw₂ (Generic.Transcript.path tr)))

/-- Combine a family of challenge draws for `protocol₁` and, for each prefix path, one for the
suffix, into a family for `protocol₁.append protocol₂`. A challenge node of the appended protocol
is either a challenge node of `protocol₁` or a challenge node of one suffix. `combineDraw` is the
inverse of the pair `prefixDraw`, `suffixDraw`. -/
def combineDraw {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type v} :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    ((c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c)) →
    ((path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) → m (challengeSpec roles
      (protocol₂ path) c)) →
    (c : ChallengeNode roles (protocol₁.append protocol₂)) → m (challengeSpec roles
      (protocol₁.append protocol₂) c)
  | .pure _, _, _, draw₂, c => draw₂ ⟨⟩ c
  | .liftBind _ _, _, draw₁, _, ⟨.inl x, h⟩ => draw₁ ⟨.inl x, h⟩
  | .liftBind _ next, protocol₂, draw₁, draw₂, ⟨.inr ⟨b, c⟩, h⟩ =>
    combineDraw roles (next b) (fun path => protocol₂ ⟨b, path⟩)
      (fun c => draw₁ ⟨.inr ⟨b, c.val⟩, c.property⟩)
      (fun path => draw₂ ⟨b, path⟩) ⟨c, h⟩

/-- Restrict a family of challenge draws for `protocol₁.append protocol₂` to the challenge nodes of
`protocol₁`. -/
def prefixDraw {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type v} :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    ((c : ChallengeNode roles (protocol₁.append protocol₂)) → m (challengeSpec roles
      (protocol₁.append protocol₂) c)) →
    (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c)
  | .pure _, _, _, c => c.val.elim
  | .liftBind _ _, _, draw, ⟨.inl x, h⟩ => draw ⟨.inl x, h⟩
  | .liftBind _ next, protocol₂, draw, ⟨.inr ⟨b, c⟩, h⟩ =>
    prefixDraw roles (next b) (fun path' => protocol₂ ⟨b, path'⟩)
      (fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩) ⟨c, h⟩

/-- Restrict a family of challenge draws for `protocol₁.append protocol₂` to the challenge nodes of
the suffix `protocol₂ path`, for a prefix path `path`. -/
def suffixDraw {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {m : Type → Type v} :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    ((c : ChallengeNode roles (protocol₁.append protocol₂)) → m (challengeSpec roles
      (protocol₁.append protocol₂) c)) →
    (path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) → m (challengeSpec roles
      (protocol₂ path) c)
  | .pure _, _, draw, ⟨⟩, c => draw c
  | .liftBind _ next, protocol₂, draw, ⟨b, path⟩, c =>
    suffixDraw roles (next b) (fun path => protocol₂ ⟨b, path⟩)
      (fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩) path c

section draws
variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
  {m : Type → Type v} {m' : Type → Type w}

/-- Restricting challenge draws to the prefix commutes with applying a map to every draw. -/
theorem prefixDraw_comp (f : ∀ {α : Type}, m α → m' α) :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    (draw : (c : ChallengeNode roles (protocol₁.append protocol₂)) → m (challengeSpec roles
      (protocol₁.append protocol₂) c)) →
    (c : ChallengeNode roles protocol₁) →
    prefixDraw roles protocol₁ protocol₂ (fun c => f (draw c)) c = f (prefixDraw roles protocol₁
      protocol₂ draw c)
  | .pure _, _, _, c => c.val.elim
  | .liftBind _ _, _, _, ⟨.inl _, _⟩ => rfl
  | .liftBind _ next, protocol₂, draw, ⟨.inr ⟨b, c⟩, h⟩ =>
    prefixDraw_comp f (next b) (fun path => protocol₂ ⟨b, path⟩)
      (fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩) ⟨c, h⟩

/-- Restricting challenge draws to a suffix commutes with applying a map to every draw. -/
theorem suffixDraw_comp (f : ∀ {α : Type}, m α → m' α) :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    (draw : (c : ChallengeNode roles (protocol₁.append protocol₂)) → m (challengeSpec roles
      (protocol₁.append protocol₂) c)) →
    (path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) →
    suffixDraw roles protocol₁ protocol₂ (fun c => f (draw c)) path c = f (suffixDraw roles
      protocol₁ protocol₂ draw path c)
  | .pure _, _, _, ⟨⟩, _ => rfl
  | .liftBind _ next, protocol₂, draw, ⟨b, path⟩, c =>
    suffixDraw_comp f (next b) (fun path => protocol₂ ⟨b, path⟩)
      (fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩) path c
end draws

/-- Combining the prefix and suffix restrictions of a family of challenge draws gives the family
back. -/
theorem combineDraw_prefixDraw_suffixDraw {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0) {m : Type → Type v} :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    (draw : (c : ChallengeNode roles (protocol₁.append protocol₂)) → m (challengeSpec roles
      (protocol₁.append protocol₂) c)) →
    combineDraw roles protocol₁ protocol₂ (prefixDraw roles protocol₁ protocol₂ draw)
      (suffixDraw roles protocol₁ protocol₂ draw) = draw
  | .pure _, _, _ => rfl
  | .liftBind _ next, protocol₂, draw => by
    funext c
    rcases c with ⟨x | ⟨b, c⟩, h⟩
    · rfl
    · exact congrFun (combineDraw_prefixDraw_suffixDraw roles (next b) (fun path => protocol₂ ⟨b,
      path⟩)
        (fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩)) ⟨c, h⟩

/-- Restricting combined challenge draws to the prefix recovers the prefix draws. -/
@[simp] theorem prefixDraw_combineDraw {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0) {m : Type → Type v} :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c)) →
    (draw₂ : (path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) →
        m (challengeSpec roles (protocol₂ path) c)) →
    prefixDraw roles protocol₁ protocol₂ (combineDraw roles protocol₁ protocol₂ draw₁ draw₂) = draw₁
  | .pure _, _, _, _ => by
    funext c
    exact c.val.elim
  | .liftBind _ next, protocol₂, draw₁, draw₂ => by
    funext c
    rcases c with ⟨x | ⟨b, c⟩, h⟩
    · rfl
    · exact congrFun (prefixDraw_combineDraw roles (next b) (fun path => protocol₂ ⟨b, path⟩)
        (fun c => draw₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path => draw₂ ⟨b, path⟩)) ⟨c, h⟩

/-- Restricting combined challenge draws to each suffix recovers that suffix's draws. -/
@[simp] theorem suffixDraw_combineDraw {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0) {m : Type → Type v} :
    (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c)) →
    (draw₂ : (path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) →
        m (challengeSpec roles (protocol₂ path) c)) →
    suffixDraw roles protocol₁ protocol₂ (combineDraw roles protocol₁ protocol₂ draw₁ draw₂) = draw₂
  | .pure _, _, _, _ => rfl
  | .liftBind _ next, protocol₂, draw₁, draw₂ => by
    funext ⟨b, path⟩ c
    exact congrFun (congrFun
      (suffixDraw_combineDraw roles (next b) (fun path => protocol₂ ⟨b, path⟩)
        (fun c => draw₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path => draw₂ ⟨b, path⟩)) path) c

/-- For a plain protocol, `appendSampler` is the sampler of the appended protocol with the combined
challenge draws. -/
theorem appendSampler_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (protocol₁ : Protocol) (protocol₂ : Path protocol₁ → Protocol)
    (draw₁ : (c : ChallengeNode plainRoles protocol₁) → m (challengeSpec plainRoles protocol₁ c))
    (draw₂ : (path : Path protocol₁) → (c : ChallengeNode plainRoles (protocol₂ path)) →
      m (challengeSpec plainRoles (protocol₂ path) c)) :
    appendSampler protocol₁ protocol₂ draw₁ draw₂ = sampler plainRoles (protocol₁.append protocol₂)
      (combineDraw plainRoles protocol₁ protocol₂ draw₁ draw₂) := by
  induction protocol₁ using FreeM.rec with
  | pure a => rfl
  | liftBind a next ih =>
    cases a <;>
      simp only [appendSampler, Counterpart.appendFlat, sampler, samplerEnd,
        samplerNode, rootDraw,
        FreeM.append_liftBind, PureEnd.graft, PureEnd.toStrategy, PureEnd.mapOutput,
        owner, plainRoles, Choice, Move, Choice.map, combineDraw,
        LawfulApplicative.map_pure]
    · congr 1
      funext x
      exact ih x (fun path => protocol₂ ⟨x, path⟩)
        (fun c => draw₁ ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (fun path => draw₂ ⟨x, path⟩)
    · erw [Functor.map_map, Functor.map_map]
      congr 1
      funext x
      congr 1
      exact ih PUnit.unit (fun path => protocol₂ ⟨PUnit.unit, path⟩)
        (fun c => draw₁ ⟨.inr ⟨PUnit.unit, c.val⟩, c.property⟩)
        (fun path => draw₂ ⟨PUnit.unit, path⟩)

/-- For an oracle protocol, `appendSampler` is the sampler of the appended protocol with the
combined challenge draws. -/
theorem appendOracleSampler_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (protocol₁ : OracleProtocol) (protocol₂ : Path protocol₁ → OracleProtocol)
    (draw₁ : (c : ChallengeNode oracleRoles protocol₁) → m (challengeSpec oracleRoles protocol₁ c))
    (draw₂ : (path : Path protocol₁) → (c : ChallengeNode oracleRoles (protocol₂ path)) →
      m (challengeSpec oracleRoles (protocol₂ path) c)) :
    appendSampler protocol₁ protocol₂ draw₁ draw₂ = sampler oracleRoles (protocol₁.append protocol₂)
      (combineDraw oracleRoles protocol₁ protocol₂ draw₁ draw₂) := by
  induction protocol₁ using FreeM.rec with
  | pure a => rfl
  | liftBind a next ih =>
    cases a <;>
      simp only [appendSampler, Counterpart.appendFlat, sampler, samplerEnd,
        samplerNode, rootDraw,
        FreeM.append_liftBind, PureEnd.graft, PureEnd.toStrategy, PureEnd.mapOutput,
        owner, oracleRoles, Choice, Move, Choice.map, combineDraw,
        LawfulApplicative.map_pure]
    · congr 1
      funext x
      exact ih x (fun path => protocol₂ ⟨x, path⟩)
        (fun c => draw₁ ⟨.inr ⟨x, c.val⟩, c.property⟩)
        (fun path => draw₂ ⟨x, path⟩)
    · erw [Functor.map_map, Functor.map_map]
      congr 1
      funext x
      congr 1
      exact ih PUnit.unit (fun path => protocol₂ ⟨PUnit.unit, path⟩)
        (fun c => draw₁ ⟨.inr ⟨PUnit.unit, c.val⟩, c.property⟩)
        (fun path => draw₂ ⟨PUnit.unit, path⟩)
    · congr 1
      funext x
      exact ih PUnit.unit (fun path => protocol₂ ⟨PUnit.unit, path⟩)
        (fun c => draw₁ ⟨.inr ⟨PUnit.unit, c.val⟩, c.property⟩)
        (fun path => draw₂ ⟨PUnit.unit, path⟩)

/-- The sampler of an appended oracle protocol is `appendSampler` of its prefix and suffix
restrictions. -/
theorem sampler_append_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (protocol₁ : OracleProtocol) (protocol₂ : Path protocol₁ → OracleProtocol)
    (draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
      m (challengeSpec oracleRoles (protocol₁.append protocol₂) c)) :
    sampler oracleRoles (protocol₁.append protocol₂) draw = appendSampler protocol₁ protocol₂
      (prefixDraw oracleRoles protocol₁ protocol₂ draw) (suffixDraw oracleRoles protocol₁ protocol₂
        draw) := by
  rw [appendOracleSampler_eq, combineDraw_prefixDraw_suffixDraw]

/-- The sampler of an appended plain protocol is `appendSampler` of its prefix and suffix
restrictions. -/
theorem plainSampler_append_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (protocol₁ : Protocol) (protocol₂ : Path protocol₁ → Protocol)
    (draw : (c : ChallengeNode plainRoles (protocol₁.append protocol₂)) →
      m (challengeSpec plainRoles (protocol₁.append protocol₂) c)) :
    sampler plainRoles (protocol₁.append protocol₂) draw = appendSampler protocol₁ protocol₂
      (prefixDraw plainRoles protocol₁ protocol₂ draw) (suffixDraw plainRoles protocol₁ protocol₂
        draw) := by
  rw [appendSampler_eq, combineDraw_prefixDraw_suffixDraw]

/-- Running `Generic.ProverStrategy.append p f` against `appendSampler` runs `p` against the
prefix sampler,
then `f` on the prefix transcript and output, then the resulting suffix prover against the suffix
sampler. The effects happen in this order, and the transcript is the append of the two transcripts.
-/
theorem run_appendSampler {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
    {Mid : Generic.Transcript roles protocol₁ → Type} {ProverOut : Generic.Transcript roles
      (protocol₁.append
      protocol₂) → Type}
    (p : Focal roles m protocol₁ Mid)
    (f : (tr : Generic.Transcript roles protocol₁) → Mid tr → m (Focal roles m
      (protocol₂ tr.path) (fun tail => ProverOut (Generic.Transcript.append protocol₁
        protocol₂ tr tail))))
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c))
    (draw₂ : (path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) → m
      (challengeSpec roles (protocol₂ path) c)) :
    TwoParty.Lens.run (protocol₁.append protocol₂) (Generic.ProverStrategy.append p f)
      (appendSampler protocol₁
      protocol₂ draw₁ draw₂) =
      (do
        let ⟨tr, mid, _⟩ ← Interaction.TwoParty.Lens.run protocol₁ p (sampler roles protocol₁ draw₁)
        let next ← f tr mid
        let ⟨tail, out, terminal⟩ ← Interaction.TwoParty.Lens.run _ next
          (sampler roles _ (draw₂ (Generic.Transcript.path tr)))
        pure ⟨Generic.Transcript.append protocol₁ protocol₂ tr tail, out, terminal⟩) :=
  run_compFlat_appendFlat p f (samplerEnd roles protocol₁ draw₁) _

/-- Running any prover `p` of `protocol₁.append protocol₂` against `appendSampler` runs its prefix
part `Focal.splitPrefix p` against the prefix sampler, which returns the suffix prover, and then
runs that prover against the suffix sampler. The suffix prover keeps whatever state `p` carried
over from the prefix. -/
theorem run_splitSampler {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
    {ProverOut : Generic.Transcript roles (protocol₁.append protocol₂) → Type}
    (p : Focal roles m (protocol₁.append protocol₂) ProverOut)
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c))
    (draw₂ : (path' : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path')) → m
      (challengeSpec roles (protocol₂ path') c)) :
    Interaction.TwoParty.Lens.run (protocol₁.append protocol₂) p (appendSampler protocol₁ protocol₂
      draw₁ draw₂) = (do
      let ⟨tr, next, _⟩ ← TwoParty.Lens.run protocol₁ (Focal.splitPrefix p) (sampler roles
        protocol₁ draw₁)
      let ⟨tail, out, terminal⟩ ← Interaction.TwoParty.Lens.run _ next
        (sampler roles _ (draw₂ (Generic.Transcript.path tr)))
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ tr tail, out, terminal⟩) :=
  run_appendFlat_splitPrefix p (samplerEnd roles protocol₁ draw₁) _

/-! ### Routing oracle queries -/

/-- Split the oracle messages along a path of `protocol₁.append protocol₂` into those of the prefix
path and those of the suffix path. -/
def splitOracleMessages : (protocol₁ : OracleProtocol) → (protocol₂ : Path protocol₁ →
    OracleProtocol) →
    (path : Path (protocol₁.append protocol₂)) →
    OracleMap (oracleMessageBundle (protocol₁.append protocol₂) path)
      ((oracleMessageBundle protocol₁ (Path.split protocol₁ protocol₂ path).1).sum
        (oracleMessageBundle (protocol₂ (Path.split protocol₁ protocol₂ path).1)
          (Path.split protocol₁ protocol₂ path).2))
  | .pure _, protocol₂, path => oracleMessageBundle_split (.pure ⟨⟩) protocol₂ ⟨⟩ path
  | .liftBind (.message _) next, protocol₂, ⟨x, path⟩ =>
    splitOracleMessages (next x) (fun q => protocol₂ ⟨x, q⟩) path
  | .liftBind (.challenge _) next, protocol₂, ⟨x, path⟩ =>
    splitOracleMessages (next x) (fun q => protocol₂ ⟨x, q⟩) path
  | .liftBind (.oracle X I) next, protocol₂, ⟨x, path⟩ =>
    (OracleMap.sumAssocSymm (OracleBundle.of X I)
      (oracleMessageBundle (next x) (Path.split (next x) (fun q => protocol₂ ⟨x, q⟩) path).1)
      (oracleMessageBundle _ (Path.split (next x) (fun q => protocol₂ ⟨x, q⟩) path).2)).comp
      ((OracleMap.id (OracleBundle.of X I)).par
        (splitOracleMessages (next x) (fun q => protocol₂ ⟨x, q⟩) path))

/-- Answer queries to the ambient oracles and the bundle `Out` with queries to the ambient oracles
and the bundle `In`: ambient queries pass through, and bundle queries go through `route`. -/
@[simps -isSimp]
def OracleMap.withAmbient {ι : Type}
    (ambient : OracleSpec ι) {In : OracleBundle}
    {Out : OracleBundle}
    (route : OracleMap In Out) :
    QueryImpl (ambient + Out.spec) (OracleComp (ambient + In.spec)) where
  toFun
  | .inl q => liftM ((ambient + In.spec).query (.inl q))
  | .inr q => simulateQ
    ⟨fun r => liftM ((ambient + In.spec).query (.inr r))⟩ (route.impl q)

/-- Answering the bundle queries through `route` and then from data `x` is answering them from the
mapped data `route.f x`. This holds for any handler of the ambient queries. -/
theorem OracleMap.simulate_withAmbient_addLift {ι : Type}
    {ambient : OracleSpec ι} {m : Type → Type v} [Monad m] [LawfulMonad m]
    {In : OracleBundle} {Out : OracleBundle}
    (lift : QueryImpl ambient m) (route : OracleMap In Out) (x : In.Data)
    {α : Type} (program : OracleComp (ambient + Out.spec) α) :
    simulateQ (QueryImpl.addLift lift (In.answer x) :
        QueryImpl (ambient + In.spec) m)
        (simulateQ (route.withAmbient ambient) program) =
      simulateQ (QueryImpl.addLift lift (Out.answer (route.f x)) :
        QueryImpl (ambient + Out.spec) m) program := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) program
  rcases q with q | q
  · simp [OracleMap.withAmbient]
  · simp only [OracleMap.withAmbient, QueryImpl.addLift_def]
    rw [QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := (In.answer x).liftTarget m)
      (fun r => QueryImpl.simulateQ_add_query_right _ _ r), simulateQ_liftTarget, route.law]
    rfl

/-- `OracleMap.simulate_withAmbient_addLift` with the ambient queries left as queries. -/
theorem OracleMap.simulate_withAmbient {ι : Type}
    {ambient : OracleSpec ι} {In : OracleBundle}
    {Out : OracleBundle}
    (route : OracleMap In Out) (x : In.Data) {α : Type}
    (program : OracleComp (ambient + Out.spec) α) :
    simulateQ (QueryImpl.addLift (QueryImpl.id' ambient) (In.answer x) :
        QueryImpl (ambient + In.spec) (OracleComp ambient))
        (simulateQ (route.withAmbient ambient) program) =
      simulateQ (QueryImpl.addLift (QueryImpl.id' ambient)
        (Out.answer (route.f x)) :
        QueryImpl (ambient + Out.spec) (OracleComp ambient)) program :=
  OracleMap.simulate_withAmbient_addLift (QueryImpl.id' ambient) route x program

/-! ### Appending oracle verifiers -/

namespace OracleVerifier
variable {ι : Type} {ambient : OracleSpec ι}
  {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol} {StmtIn : Type}
  {StmtOut : Path protocol₁ → Type} {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type}
  {middle : Path protocol₁ → OracleBundle}
  {outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle}

/-- Split the oracles along a path of `protocol₁.append protocol₂`, which are the input oracles and
the messages, into those along the prefix path and the suffix messages. -/
def splitPathBundle (path : Path (protocol₁.append protocol₂)) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) path)
      ((pathBundle inputOracles protocol₁ (Path.split protocol₁ protocol₂ path).1).sum
        (oracleMessageBundle _ (Path.split protocol₁ protocol₂ path).2)) :=
  (OracleMap.sumAssocSymm inputOracles
    (oracleMessageBundle protocol₁ (Path.split protocol₁ protocol₂ path).1)
    (oracleMessageBundle _ (Path.split protocol₁ protocol₂ path).2)).comp
    ((OracleMap.id inputOracles).par (splitOracleMessages protocol₁ protocol₂ path))

/-- Answer the oracle queries of the prefix decision from the oracles of the appended protocol: the
input oracles and the prefix messages. -/
def prefixRoute (path : Path (protocol₁.append protocol₂)) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) path)
      (pathBundle inputOracles protocol₁ (Path.split protocol₁ protocol₂ path).1) :=
  (OracleMap.fst _ _).comp (splitPathBundle (inputOracles := inputOracles) path)

/-- Answer the oracle queries of the suffix decision from the oracles of the appended protocol. Its
input oracles are the output oracles of `V₁`, which `V₁.outputMap` computes from the prefix oracles.
Its messages are the suffix messages. -/
def suffixRoute (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (stmt : StmtIn) (path' : Path (protocol₁.append protocol₂)) (v : View (protocol₁.append
      protocol₂) path') :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) path')
      (pathBundle (middle (Path.split protocol₁ protocol₂ path').1) _ (Path.split protocol₁
        protocol₂ path').2) :=
  ((V₁.outputMap stmt (Path.split protocol₁ protocol₂ path').1 (View.split protocol₁ protocol₂
    path' v).1).par
    (OracleMap.id (oracleMessageBundle _ (Path.split protocol₁ protocol₂ path').2))).comp
      (splitPathBundle (inputOracles := inputOracles) path')

/-- The output oracles of an appended oracle protocol: at a path of the appended protocol, the
suffix's output oracles at the split path. -/
abbrev splitOutputs
    (outputOracles : (path₁ : Path protocol₁) → Path (protocol₂ path₁) → OracleBundle)
    (path' : Path (protocol₁.append protocol₂)) : OracleBundle :=
  outputOracles (Path.split protocol₁ protocol₂ path').1 (Path.split protocol₁ protocol₂ path').2

/-- An output map for the composed oracle verifier, together with a proof that it agrees with the
output map of the suffix verifier.

The output map of an oracle verifier sees only the statement, the path and the view. The suffix
verifier's output map also needs the intermediate statement, which the prefix decision computes and
which may depend on ambient oracle answers. So the composed output map must agree with the suffix's
at every intermediate statement that the prefix decision, with its oracle queries answered from the
routed data, can accept. Statements the prefix decision cannot accept impose no condition. -/
structure OutputCompatibility (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles
    middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier ambient (protocol₂ path') (StmtOut path')
      (U path') (middle path') (outputOracles path')) where
  /-- The composite output map, which sees only the statement, the path and the view. -/
  outputMap : StmtIn → (path' : Path (protocol₁.append protocol₂)) → View (protocol₁.append
    protocol₂) path' →
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) path') (splitOutputs
      outputOracles path')
  /-- On every accepted intermediate statement it agrees with the suffix's map after routing. -/
  agrees : ∀ stmt path' v data mid,
    some mid ∈ support (V₁.decideWith stmt (Path.split protocol₁ protocol₂ path').1
      (View.split protocol₁ protocol₂ path' v).1
      ((prefixRoute (inputOracles := inputOracles) path').f data)) →
    (outputMap stmt path' v).f data =
      ((V₂ (Path.split protocol₁ protocol₂ path').1).outputMap mid (Path.split protocol₁ protocol₂
        path').2
        (View.split protocol₁ protocol₂ path' v).2).f ((suffixRoute V₁ stmt path' v).f data)

/-- An `OutputCompatibility` for the case where a function `mid` of the statement, the path and the
view gives every intermediate statement the prefix decision can accept. The output map is the
suffix's output map at that statement. -/
def OutputCompatibility.ofStatement (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut
    inputOracles middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier ambient (protocol₂ path') (StmtOut path')
      (U path') (middle path') (outputOracles path'))
    (mid : StmtIn → (path' : Path (protocol₁.append protocol₂)) → View (protocol₁.append protocol₂)
      path' → StmtOut (Path.split protocol₁ protocol₂ path').1)
    (accepted : ∀ stmt path' v data t,
      some t ∈ support (V₁.decideWith stmt (Path.split protocol₁ protocol₂ path').1
        (View.split protocol₁ protocol₂ path' v).1
        ((prefixRoute (inputOracles := inputOracles) path').f data)) → t = mid stmt path' v) :
    OutputCompatibility V₁ V₂ where
  outputMap stmt path' v :=
    ((V₂ (Path.split protocol₁ protocol₂ path').1).outputMap (mid stmt path' v)
      (Path.split protocol₁ protocol₂ path').2
      (View.split protocol₁ protocol₂ path' v).2).comp (suffixRoute V₁ stmt path' v)
  agrees stmt path' v data t h := by
    rw [accepted stmt path' v data t h]
    rfl

/-- The oracle verifier of `protocol₁.append protocol₂`. Its decision runs the decision of `V₁`
with its oracle queries sent through `prefixRoute` and, if `V₁` accepts with an intermediate
statement `mid`, the decision of `V₂ path₁` from `mid` with its oracle queries sent through
`suffixRoute`. Its output map is the one in `compatible`.

The output statement and the output oracles at a path of the appended protocol are those of the
suffix at the split path. -/
def append (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂) :
    OracleVerifier ambient (protocol₁.append protocol₂) StmtIn (splitFamily U) inputOracles
      (splitOutputs outputOracles) where
  decide stmt path v := OptionT.mk do
    let z := Path.split protocol₁ protocol₂ path
    let views := View.split protocol₁ protocol₂ path v
    let mid ← simulateQ ((prefixRoute (inputOracles := inputOracles) path).withAmbient ambient)
      (V₁.decide stmt z.1 views.1).run
    match mid with
    | none => pure none
    | some mid => do
      simulateQ ((suffixRoute V₁ stmt path v).withAmbient ambient)
        ((V₂ z.1).decide mid z.2 views.2).run
  outputMap := compatible.outputMap

/-- With its oracle queries answered from data, the decision of the composed oracle verifier is the
prefix decision on the data routed by `prefixRoute`, followed, on acceptance, by the suffix decision
on the data routed by `suffixRoute`.

Ambient queries keep their order: those of the prefix decision come before those of the suffix
decision. -/
theorem append_decideWith (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn) (path : Path (protocol₁.append
      protocol₂))
    (v : View (protocol₁.append protocol₂) path)
    (data : (pathBundle inputOracles (protocol₁.append protocol₂) path).Data) :
    (V₁.append V₂ compatible).decideWith stmt path v data =
      V₁.decideWith stmt (Path.split protocol₁ protocol₂ path).1 (View.split protocol₁ protocol₂
        path v).1
          ((prefixRoute (inputOracles := inputOracles) path).f data) >>= fun
        | none => pure none
        | some mid => (V₂ (Path.split protocol₁ protocol₂ path).1).decideWith mid
          (Path.split protocol₁ protocol₂ path).2
            (View.split protocol₁ protocol₂ path v).2 ((suffixRoute V₁ stmt path v).f data) := by
  simp only [decideWith, append, OptionT.run_mk, simulateQ_bind]
  congr 1
  · exact OracleMap.simulate_withAmbient (prefixRoute (inputOracles := inputOracles) path) data _
  · funext mid
    cases mid with
    | none => simp
    | some mid => exact OracleMap.simulate_withAmbient (suffixRoute V₁ stmt path v) data _

/-- With the ambient queries answered by a stateful handler, the composed oracle decision runs the
prefix decision and then, on acceptance, the suffix decision from the state where the prefix
decision ended. -/
theorem simulateQ_append_run {σ : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂) (impl : QueryImpl ambient (StateT σ m))
    (stmt : StmtIn) (path : Path (protocol₁.append protocol₂)) (v : View (protocol₁.append
      protocol₂) path)
    (data : (pathBundle inputOracles (protocol₁.append protocol₂) path).Data) (state : σ) :
    (simulateQ impl ((V₁.append V₂ compatible).decideWith stmt path v data)).run state =
      (simulateQ impl (V₁.decideWith stmt (Path.split protocol₁ protocol₂ path).1
        (View.split protocol₁ protocol₂ path v).1 ((prefixRoute (inputOracles := inputOracles)
          path).f data))).run state >>= fun
        | (none, state') => pure (none, state')
        | (some mid, state') => (simulateQ impl
            ((V₂ (Path.split protocol₁ protocol₂ path).1).decideWith mid (Path.split protocol₁
              protocol₂ path).2
              (View.split protocol₁ protocol₂ path v).2 ((suffixRoute V₁ stmt path v).f data))).run
                state' := by
  rw [append_decideWith]
  simp only [simulateQ_bind, StateT.run_bind]
  congr 1
  funext result
  rcases result with ⟨_ | mid, state'⟩ <;> simp

/-- If the composed oracle decision can accept with output `out` and final state `final`, then the
prefix decision can accept with some `mid` and end in some state `between`, and the suffix decision
from `mid` on the routed data, started in `between`, can accept with `out` and end in `final`. -/
theorem support_append {σ : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
    [MonadAttach m] [LawfulMonadAttach m]
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) (StmtOut path) (U path)
      (middle path) (outputOracles path))
    (compatible : OutputCompatibility V₁ V₂) (impl : QueryImpl ambient (StateT σ m))
    (stmt : StmtIn) (path : Path (protocol₁.append protocol₂)) (v : View (protocol₁.append
      protocol₂) path)
    (data : (pathBundle inputOracles (protocol₁.append protocol₂) path).Data)
    (state final : σ) (out : splitFamily U path)
    (h : (some out, final) ∈ MonadAttach.support
      ((simulateQ impl ((V₁.append V₂ compatible).decideWith stmt path v data)).run state)) :
    ∃ mid between,
      (some mid, between) ∈ MonadAttach.support
        ((simulateQ impl (V₁.decideWith stmt (Path.split protocol₁ protocol₂ path).1
          (View.split protocol₁ protocol₂ path v).1 ((prefixRoute (inputOracles := inputOracles)
            path).f data))).run state) ∧
      (some out, final) ∈ MonadAttach.support
        ((simulateQ impl ((V₂ (Path.split protocol₁ protocol₂ path).1).decideWith mid
          (Path.split protocol₁ protocol₂ path).2 (View.split protocol₁ protocol₂ path v).2
          ((suffixRoute V₁ stmt path v).f data))).run between) := by
  rw [simulateQ_append_run] at h
  obtain ⟨⟨_ | mid, between⟩, hmid, hout⟩ := LawfulMonadAttach.canReturn_bind_imp' h
  · have hn := LawfulMonadAttach.eq_of_canReturn_pure hout
    cases congrArg Prod.fst hn
  · exact ⟨mid, between, hmid, hout⟩

end OracleVerifier
end Interactive
