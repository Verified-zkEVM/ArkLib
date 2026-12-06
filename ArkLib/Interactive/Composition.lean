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
  a transcript of `protocol₁` and a transcript of the suffix chosen by the prefix path. Both kinds
  of verifier split their transcript or view in this way.
* **Provers.** `Generic.ProverStrategy.append p f` runs the prover `p` on `protocol₁`. When `p`
  finishes, the effectful function `f` computes the suffix prover from the prefix transcript and the
  prefix output.
* **Samplers.** `appendSampler` draws the challenges of `protocol₁`, then those of the suffix
  chosen by the prefix path. A family of challenge draws for `protocol₁.append protocol₂` is the
  same as one for `protocol₁` together with one for each suffix: `prefixDraw` and `suffixDraw`
  restrict a family to the two parts, and `combineDraw` puts two families together. Hence the
  sampler of the appended protocol is the append of the two samplers.
* **Plain verifiers.** `Verifier.append V₁ V₂` decides once the whole interaction has finished. It
  runs `V₁.verify` on the prefix transcript. If `V₁` accepts with an intermediate statement `mid`,
  it runs the decision of `V₂ path₁` from `mid` on the suffix transcript, where `path₁` is the path
  of the prefix transcript, and otherwise it rejects without running the second decision.
* **Oracle verifiers.** `OracleVerifier.append` runs the same two decisions, but these decisions
  query oracles. The prefix decision queries the input oracles and the prefix messages
  (`prefixRoute`). The input oracles of the suffix decision are the output oracles of `V₁`, so its
  queries to them go through `V₁.outputMap` (`suffixRoute`). The composed verifier also needs an
  output map. That map sees the statement and the view, but not the intermediate
  statement, which the prefix decision computes and which may depend on ambient oracle answers. An
  `OutputCompatibility` supplies such a map with a proof that it agrees with the suffix's output map
  at every intermediate statement the prefix decision can accept.

## Main definitions

* `splitOracleMessages`: split the oracle messages along the path of a view of the appended
  protocol into those of the prefix view and those of the suffix view.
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

* `run_appendSampler`: running `Generic.ProverStrategy.append p f` against `appendSampler` runs `p`
  against the prefix sampler, then `f`, then the suffix prover against the suffix sampler.
* `run_splitSampler`: any prover of the appended protocol runs in the same way, through its prefix
  part `Focal.splitPrefix`.
* `plainSampler_append_eq`, `sampler_append_eq`: the sampler of an appended protocol is
  `appendSampler` of the restricted draws.
* `splitOracleMessages_eq_oracleMessageBundle_split`: on every view of the appended protocol,
  `splitOracleMessages` is the canonical split `oracleMessageBundle_split` at the paths of the two
  parts of the view.
* `Verifier.append_verify_transcript`: on an appended transcript, `Verifier.append` decides on the
  two transcripts it was built from.
* `OracleVerifier.append_verifyWith`: with its oracle queries answered, the composed oracle decision
  is the prefix decision followed by the suffix decision on the routed data.
* `Verifier.support_append`, `OracleVerifier.support_append`: an accepted result of the composed
  decision comes from an accepted result of the prefix decision and an accepted result of the suffix
  decision, run from the ambient state where the prefix decision ended.

## Implementation notes

The composed decisions split the transcript or view itself with `Generic.Transcript.split`, and
`splitOracleMessages` splits the oracle messages by recursion on the view. Neither splits the shape
path with `Path.split`, which agrees with the split transcripts only by a proof (`project_split`).

The suffix protocol and the suffix verifier depend on the prefix path, but the intermediate and
output statement types and the output oracles do not. A composed decision therefore returns the
suffix's output without a cast.
-/

@[expose] public section

universe u uA v w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

/-! ### Splitting transcripts -/

-- `project_split` is generic in the polynomial and the lens; it is a candidate for PolyFun's path
-- ledger.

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
theorem Generic.Transcript.split_paths_eq {P : PFunctor.{uA, u}}
    {roles : PFunctor.Lens P rolePoly.{u}} {protocol₁ : FreeM P PUnit.{u + 1}}
    {protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}}
    (tr : Generic.Transcript roles (protocol₁.append protocol₂)) :
    (⟨(Generic.Transcript.split protocol₁ protocol₂ tr).1.path,
      (Generic.Transcript.split protocol₁ protocol₂ tr).2.path⟩ :
      (path' : Path protocol₁) × Path (protocol₂ path')) = Path.split protocol₁ protocol₂ tr.path :=
  project_split roles protocol₁ protocol₂ tr

/-! ### Appending plain verifiers -/

/-- The plain verifier of `protocol₁.append protocol₂`. It decides once the whole interaction has
finished: it splits the transcript with `Generic.Transcript.split`, runs `V₁` on the prefix
transcript and, if `V₁` accepts with an intermediate statement `mid`, runs `V₂ path₁` from `mid` on
the suffix transcript, where `path₁` is the path of the prefix transcript. If `V₁` rejects, the
composed verifier rejects without running `V₂`.

The suffix protocol `protocol₂ path₁` and its verifier `V₂ path₁` depend on the prefix path
`path₁`. The intermediate statement type `StmtOut` and the output statement type `U` do not. -/
def Verifier.append {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U) :
    Verifier ambient (protocol₁.append protocol₂) StmtIn U where
  verify stmt tr := do
    let parts := Generic.Transcript.split protocol₁ protocol₂ tr
    let mid ← V₁.verify stmt parts.1
    (V₂ parts.1.path).verify mid parts.2

/-- The decision of `Verifier.append`: the prefix decision on the prefix transcript, then, on
acceptance, the suffix decision on the suffix transcript. -/
theorem Verifier.append_verify {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (stmt : StmtIn) (tr : Transcript (protocol₁.append protocol₂)) :
    (V₁.append V₂).verify stmt tr = (do
      let mid ← V₁.verify stmt (Generic.Transcript.split protocol₁ protocol₂ tr).1
      (V₂ (Generic.Transcript.split protocol₁ protocol₂ tr).1.path).verify mid
        (Generic.Transcript.split protocol₁ protocol₂ tr).2) := rfl

/-- On an appended transcript `Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂`, the decision
of `Verifier.append` runs `V₁` on `tr₁` and `V₂` on `tr₂`. -/
theorem Verifier.append_verify_transcript {ι : Type}
    {ambient : OracleSpec.{0, 0} ι}
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type}
    {StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (stmt : StmtIn) (tr₁ : Transcript protocol₁)
    (tr₂ : Transcript (protocol₂ tr₁.path)) :
    (V₁.append V₂).verify stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) = (do
      let mid ← V₁.verify stmt tr₁
      (V₂ tr₁.path).verify mid tr₂) := by
  rw [Verifier.append_verify, Generic.Transcript.split_append]

/-- With the ambient queries answered by a stateful handler, the decision of `Verifier.append` runs
the prefix decision and then, on acceptance, the suffix decision from the state where the prefix
decision ended. -/
theorem Verifier.simulateQ_append_run {ι : Type} {σ : Type} {ambient : OracleSpec ι}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    {protocol₁ : Protocol} {protocol₂ : Path protocol₁ → Protocol} {StmtIn : Type}
    {StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ m)) (stmt : StmtIn)
    (tr : Transcript (protocol₁.append protocol₂)) (state : σ) :
    (simulateQ impl ((V₁.append V₂).verify stmt tr).run).run state =
      (simulateQ impl (V₁.verify stmt (Generic.Transcript.split protocol₁ protocol₂ tr).1).run).run
        state >>= fun
        | (none, state') => pure (none, state')
        | (some mid, state') => (simulateQ impl
            ((V₂ (Generic.Transcript.split protocol₁ protocol₂ tr).1.path).verify mid
              (Generic.Transcript.split protocol₁ protocol₂ tr).2).run).run state' := by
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
    {StmtOut U : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut) (V₂ : (path : Path protocol₁)
      → Verifier ambient (protocol₂ path) StmtOut U)
    (impl : QueryImpl ambient (StateT σ m)) (stmt : StmtIn)
    (tr : Transcript (protocol₁.append protocol₂)) (state final : σ)
    (out : U)
    (h : (some out, final) ∈ MonadAttach.support
      ((simulateQ impl ((V₁.append V₂).verify stmt tr).run).run state)) :
    ∃ mid between,
      (some mid, between) ∈ MonadAttach.support
        ((simulateQ impl (V₁.verify stmt
          (Generic.Transcript.split protocol₁ protocol₂ tr).1).run).run state) ∧
      (some out, final) ∈ MonadAttach.support
        ((simulateQ impl ((V₂ (Generic.Transcript.split protocol₁ protocol₂ tr).1.path).verify mid
          (Generic.Transcript.split protocol₁ protocol₂ tr).2).run).run between) := by
  rw [Verifier.simulateQ_append_run] at h
  obtain ⟨⟨_ | mid, between⟩, hmid, hout⟩ := LawfulMonadAttach.canReturn_bind_imp' h
  · have hn := LawfulMonadAttach.eq_of_canReturn_pure hout
    cases congrArg Prod.fst hn
  · exact ⟨mid, between, hmid, hout⟩

/-! ### Appending provers and samplers -/

/-- The prover of `protocol₁.append protocol₂`. `Generic.ProverStrategy.append p f` runs `p` on
`protocol₁`. When `p` finishes with transcript `tr` and output `mid`, it runs `f tr mid`, which
computes the suffix prover, and then runs that prover on `protocol₂ tr.path`. This is PolyFun's
`Focal.compFlat`. -/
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

/-- Running `Generic.ProverStrategy.append p f` against `appendSampler` runs `p` against the prefix
sampler, then `f` on the prefix transcript and output, then the resulting suffix prover against the
suffix sampler. The effects happen in this order, and the transcript is the append of the two
transcripts. -/
theorem run_appendSampler {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
    {Mid : Generic.Transcript roles protocol₁ → Type}
    {ProverOut : Generic.Transcript roles (protocol₁.append protocol₂) → Type}
    (p : Focal roles m protocol₁ Mid)
    (f : (tr : Generic.Transcript roles protocol₁) → Mid tr →
      m (Focal roles m (protocol₂ tr.path)
        (fun tail => ProverOut (Generic.Transcript.append protocol₁ protocol₂ tr tail))))
    (draw₁ : (c : ChallengeNode roles protocol₁) → m (challengeSpec roles protocol₁ c))
    (draw₂ : (path : Path protocol₁) → (c : ChallengeNode roles (protocol₂ path)) →
      m (challengeSpec roles (protocol₂ path) c)) :
    TwoParty.Lens.run (protocol₁.append protocol₂) (Generic.ProverStrategy.append p f)
      (appendSampler protocol₁ protocol₂ draw₁ draw₂) =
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

/-- Split the oracle messages along the path of a view of `protocol₁.append protocol₂` into those
along the path of the prefix view and those along the path of the suffix view
(`Generic.Transcript.split`). -/
def splitOracleMessages : (protocol₁ : OracleProtocol) → (protocol₂ : Path protocol₁ →
    OracleProtocol) →
    (v : ViewTranscript (protocol₁.append protocol₂)) →
    OracleMap (oracleMessageBundle (protocol₁.append protocol₂) v.path)
      ((oracleMessageBundle protocol₁ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).sum
        (oracleMessageBundle (protocol₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path)
          (Generic.Transcript.split protocol₁ protocol₂ v).2.path))
  | .pure _, _, _ => OracleMap.emptyLeft _
  | .liftBind (.message _) next, protocol₂, ⟨x, v⟩ =>
    splitOracleMessages (next x) (fun q => protocol₂ ⟨x, q⟩) v
  | .liftBind (.challenge _) next, protocol₂, ⟨_, v⟩ =>
    splitOracleMessages (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v
  | .liftBind (.oracle X I) next, protocol₂, ⟨_, v⟩ =>
    (OracleMap.sumAssocSymm (OracleBundle.of X I)
      (oracleMessageBundle (next ⟨⟩)
        (Generic.Transcript.split (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v).1.path)
      (oracleMessageBundle _
        (Generic.Transcript.split (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v).2.path)).comp
      ((OracleMap.id (OracleBundle.of X I)).par
        (splitOracleMessages (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v))

/-- A path of the appended protocol `protocol₁.append protocol₂`, paired with an oracle map from
the oracle-message bundle at that path to the bundles at the paths of the two parts of the view
`v`. -/
abbrev SplitOracleMap (protocol₁ : OracleProtocol) (protocol₂ : Path protocol₁ → OracleProtocol)
    (v : ViewTranscript (protocol₁.append protocol₂)) :=
  (path : Path (protocol₁.append protocol₂)) ×
    OracleMap (oracleMessageBundle (protocol₁.append protocol₂) path)
      ((oracleMessageBundle protocol₁ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).sum
        (oracleMessageBundle (protocol₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path)
          (Generic.Transcript.split protocol₁ protocol₂ v).2.path))

/-- On every view `v` of an appended protocol, `splitOracleMessages` is the canonical split
`oracleMessageBundle_split` at the paths of the two parts of `v`: it splits every datum of the
bundle and answers every query as the canonical split does. The source bundles of the two maps
lie at `v.path` and at the append of the two part paths, which agree only propositionally, so each
map is paired with its source path. A caller with paths but no view uses the path-indexed
`oracleMessageBundle_split` directly. -/
theorem splitOracleMessages_eq_oracleMessageBundle_split : (protocol₁ : OracleProtocol) →
    (protocol₂ : Path protocol₁ → OracleProtocol) →
    (v : ViewTranscript (protocol₁.append protocol₂)) →
    (⟨v.path, splitOracleMessages protocol₁ protocol₂ v⟩ : SplitOracleMap protocol₁ protocol₂ v) =
      ⟨Path.append protocol₁ protocol₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path
          (Generic.Transcript.split protocol₁ protocol₂ v).2.path,
        oracleMessageBundle_split protocol₁ protocol₂
          (Generic.Transcript.split protocol₁ protocol₂ v).1.path
          (Generic.Transcript.split protocol₁ protocol₂ v).2.path⟩
  | .pure _, _, _ => rfl
  | .liftBind (.message X) next, protocol₂, ⟨x, v⟩ =>
    congrArg (fun z : SplitOracleMap (next x) (fun q => protocol₂ ⟨x, q⟩) v =>
        (⟨⟨x, z.1⟩, z.2⟩ : SplitOracleMap (.liftBind (.message X) next) protocol₂ ⟨x, v⟩))
      (splitOracleMessages_eq_oracleMessageBundle_split (next x) (fun q => protocol₂ ⟨x, q⟩) v)
  | .liftBind (.challenge X) next, protocol₂, ⟨c, v⟩ =>
    congrArg (fun z : SplitOracleMap (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v =>
        (⟨⟨⟨⟩, z.1⟩, z.2⟩ : SplitOracleMap (.liftBind (.challenge X) next) protocol₂ ⟨c, v⟩))
      (splitOracleMessages_eq_oracleMessageBundle_split (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v)
  | .liftBind (.oracle X I) next, protocol₂, ⟨u, v⟩ =>
    congrArg (fun z : SplitOracleMap (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v =>
        (⟨⟨⟨⟩, z.1⟩,
          (OracleMap.sumAssocSymm (OracleBundle.of X I)
            (oracleMessageBundle (next ⟨⟩)
              (Generic.Transcript.split (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v).1.path)
            (oracleMessageBundle _
              (Generic.Transcript.split (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v).2.path)).comp
            ((OracleMap.id (OracleBundle.of X I)).par z.2)⟩ :
          SplitOracleMap (.liftBind (.oracle X I) next) protocol₂ ⟨u, v⟩))
      (splitOracleMessages_eq_oracleMessageBundle_split (next ⟨⟩) (fun q => protocol₂ ⟨⟨⟩, q⟩) v)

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
  {StmtOut U : Type} {middle outputOracles : OracleBundle}

/-- Split the oracles along the path of a view of `protocol₁.append protocol₂`, which are the input
oracles and the messages, into those along the path of the prefix view and the messages along the
path of the suffix view. -/
def splitPathBundle (v : ViewTranscript (protocol₁.append protocol₂)) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) v.path)
      ((pathBundle inputOracles protocol₁
        (Generic.Transcript.split protocol₁ protocol₂ v).1.path).sum
        (oracleMessageBundle _ (Generic.Transcript.split protocol₁ protocol₂ v).2.path)) :=
  (OracleMap.sumAssocSymm inputOracles
    (oracleMessageBundle protocol₁ (Generic.Transcript.split protocol₁ protocol₂ v).1.path)
    (oracleMessageBundle _ (Generic.Transcript.split protocol₁ protocol₂ v).2.path)).comp
    ((OracleMap.id inputOracles).par (splitOracleMessages protocol₁ protocol₂ v))

/-- Answer the oracle queries of the prefix decision from the oracles of the appended protocol: the
input oracles and the prefix messages. -/
def prefixRoute (v : ViewTranscript (protocol₁.append protocol₂)) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) v.path)
      (pathBundle inputOracles protocol₁ (Generic.Transcript.split protocol₁ protocol₂ v).1.path) :=
  (OracleMap.fst _ _).comp (splitPathBundle (inputOracles := inputOracles) v)

/-- Answer the oracle queries of the suffix decision from the oracles of the appended protocol. Its
input oracles are the output oracles of `V₁` on the prefix view, which `V₁.outputMap` computes from
the prefix oracles. Its messages are the suffix messages. -/
def suffixRoute (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (stmt : StmtIn) (v : ViewTranscript (protocol₁.append protocol₂)) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) v.path)
      (pathBundle middle _ (Generic.Transcript.split protocol₁ protocol₂ v).2.path) :=
  ((V₁.outputMap stmt (Generic.Transcript.split protocol₁ protocol₂ v).1).par
    (OracleMap.id
      (oracleMessageBundle _ (Generic.Transcript.split protocol₁ protocol₂ v).2.path))).comp
      (splitPathBundle (inputOracles := inputOracles) v)

/-- An output map for the composed oracle verifier, together with a proof that it agrees with the
output map of the suffix verifier.

The output map of an oracle verifier sees only the statement and the view. The suffix verifier's
output map also needs the intermediate statement, which the prefix decision computes and which may
depend on ambient oracle answers. So the composed output map must agree with the suffix's at every
intermediate statement that the prefix decision, with its oracle queries answered from the routed
data, can accept. Statements the prefix decision cannot accept impose no condition. -/
structure OutputCompatibility (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles
    middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier ambient (protocol₂ path') StmtOut U middle
      outputOracles) where
  /-- The composite output map, which sees only the statement and the view. -/
  outputMap : StmtIn → (v : ViewTranscript (protocol₁.append protocol₂)) →
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) v.path) outputOracles
  /-- On every accepted intermediate statement it agrees with the suffix's map after routing. -/
  agrees : ∀ stmt v data mid,
    some mid ∈ support (V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
      ((prefixRoute (inputOracles := inputOracles) v).f data)) →
    (outputMap stmt v).f data =
      ((V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).outputMap mid
        (Generic.Transcript.split protocol₁ protocol₂ v).2).f ((suffixRoute V₁ stmt v).f data)

/-- An `OutputCompatibility` for the case where a function `mid` of the statement and the view
gives every intermediate statement the prefix decision can accept. The output map is the suffix's
output map at that statement. -/
def OutputCompatibility.ofStatement (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut
    inputOracles middle)
    (V₂ : (path' : Path protocol₁) → OracleVerifier ambient (protocol₂ path') StmtOut U middle
      outputOracles)
    (mid : StmtIn → ViewTranscript (protocol₁.append protocol₂) → StmtOut)
    (accepted : ∀ stmt v data t,
      some t ∈ support (V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
        ((prefixRoute (inputOracles := inputOracles) v).f data)) → t = mid stmt v) :
    OutputCompatibility V₁ V₂ where
  outputMap stmt v :=
    ((V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).outputMap (mid stmt v)
      (Generic.Transcript.split protocol₁ protocol₂ v).2).comp (suffixRoute V₁ stmt v)
  agrees stmt v data t h := by
    rw [accepted stmt v data t h]
    rfl

/-- The oracle verifier of `protocol₁.append protocol₂`. Its decision splits the view with
`Generic.Transcript.split`. It runs the decision of `V₁` on the prefix view with its oracle queries
sent through `prefixRoute` and, if `V₁` accepts with an intermediate statement `mid`, the decision
of `V₂ path₁` from `mid` on the suffix view with its oracle queries sent through `suffixRoute`,
where `path₁` is the path of the prefix view. Its output map is the one in `compatible`.

The output statement type `U` and the output oracles `outputOracles` are those of the suffix. -/
def append (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) StmtOut U middle
      outputOracles)
    (compatible : OutputCompatibility V₁ V₂) :
    OracleVerifier ambient (protocol₁.append protocol₂) StmtIn U inputOracles outputOracles where
  verify stmt v := OptionT.mk do
    let views := Generic.Transcript.split protocol₁ protocol₂ v
    let mid ← simulateQ ((prefixRoute (inputOracles := inputOracles) v).withAmbient ambient)
      (V₁.verify stmt views.1).run
    match mid with
    | none => pure none
    | some mid => do
      simulateQ ((suffixRoute V₁ stmt v).withAmbient ambient)
        ((V₂ views.1.path).verify mid views.2).run
  outputMap := compatible.outputMap

/-- With its oracle queries answered from data, the decision of the composed oracle verifier is the
prefix decision on the data routed by `prefixRoute`, followed, on acceptance, by the suffix decision
on the data routed by `suffixRoute`.

Ambient queries keep their order: those of the prefix decision come before those of the suffix
decision. -/
theorem append_verifyWith (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) StmtOut U middle
      outputOracles)
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn)
    (v : ViewTranscript (protocol₁.append protocol₂))
    (data : (pathBundle inputOracles (protocol₁.append protocol₂) v.path).Data) :
    (V₁.append V₂ compatible).verifyWith stmt v data =
      V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
          ((prefixRoute (inputOracles := inputOracles) v).f data) >>= fun
        | none => pure none
        | some mid => (V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).verifyWith mid
            (Generic.Transcript.split protocol₁ protocol₂ v).2
            ((suffixRoute V₁ stmt v).f data) := by
  simp only [verifyWith, append, OptionT.run_mk, simulateQ_bind]
  congr 1
  · exact OracleMap.simulate_withAmbient (prefixRoute (inputOracles := inputOracles) v) data _
  · funext mid
    cases mid with
    | none => simp
    | some mid => exact OracleMap.simulate_withAmbient (suffixRoute V₁ stmt v) data _

/-- With the ambient queries answered by a stateful handler, the composed oracle decision runs the
prefix decision and then, on acceptance, the suffix decision from the state where the prefix
decision ended. -/
theorem simulateQ_append_run {σ : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
    (V₁ : OracleVerifier ambient protocol₁ StmtIn StmtOut inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) StmtOut U middle
      outputOracles)
    (compatible : OutputCompatibility V₁ V₂) (impl : QueryImpl ambient (StateT σ m))
    (stmt : StmtIn) (v : ViewTranscript (protocol₁.append protocol₂))
    (data : (pathBundle inputOracles (protocol₁.append protocol₂) v.path).Data) (state : σ) :
    (simulateQ impl ((V₁.append V₂ compatible).verifyWith stmt v data)).run state =
      (simulateQ impl (V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
        ((prefixRoute (inputOracles := inputOracles) v).f data))).run state >>= fun
        | (none, state') => pure (none, state')
        | (some mid, state') => (simulateQ impl
            ((V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).verifyWith mid
              (Generic.Transcript.split protocol₁ protocol₂ v).2
              ((suffixRoute V₁ stmt v).f data))).run state' := by
  rw [append_verifyWith]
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
    (V₂ : (path : Path protocol₁) → OracleVerifier ambient (protocol₂ path) StmtOut U middle
      outputOracles)
    (compatible : OutputCompatibility V₁ V₂) (impl : QueryImpl ambient (StateT σ m))
    (stmt : StmtIn) (v : ViewTranscript (protocol₁.append protocol₂))
    (data : (pathBundle inputOracles (protocol₁.append protocol₂) v.path).Data)
    (state final : σ) (out : U)
    (h : (some out, final) ∈ MonadAttach.support
      ((simulateQ impl ((V₁.append V₂ compatible).verifyWith stmt v data)).run state)) :
    ∃ mid between,
      (some mid, between) ∈ MonadAttach.support
        ((simulateQ impl (V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
          ((prefixRoute (inputOracles := inputOracles) v).f data))).run state) ∧
      (some out, final) ∈ MonadAttach.support
        ((simulateQ impl ((V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).verifyWith
          mid (Generic.Transcript.split protocol₁ protocol₂ v).2
          ((suffixRoute V₁ stmt v).f data))).run between) := by
  rw [simulateQ_append_run] at h
  obtain ⟨⟨_ | mid, between⟩, hmid, hout⟩ := LawfulMonadAttach.canReturn_bind_imp' h
  · have hn := LawfulMonadAttach.eq_of_canReturn_pure hout
    cases congrArg Prod.fst hn
  · exact ⟨mid, between, hmid, hout⟩

end OracleVerifier
end Interactive
