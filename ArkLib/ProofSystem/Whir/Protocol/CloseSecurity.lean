/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Chain
public import ArkLib.ProofSystem.Whir.Protocol.SupportedFold

/-!
# Knowledge soundness of the closing stage of WHIR

The extractor recovers the final polynomial from the transcript and works backwards through
the folding rounds. The optional Sum-check operates on the low coefficients.

## Main definitions

* `Whir.CloseBounds` and `Whir.CloseSecurity` describe the search and its security hypotheses.
* `Whir.closeStageKnowledgeStateFunction` records bad events and extracts the input witness.

## Main statements

* `Whir.closeStageKnowledgeStateFunction_extractAlong` identifies the extracted message.
* `Whir.closeStageKnowledgeStateFunction_locallyBounded` bounds each challenge error.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor Finset
open scoped ENNReal NNReal

/-! ## Relations -/

section Relations

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {k n : ℕ}

/-- **The input relation of WHIR** with threshold `A`: the claim holds on the message, and the
message is a candidate for the committed word under the code `C` with `k` row bits. It is
`wordRel C k A`. -/
abbrev whirInRel (C : EvaluableCode F n ι) (k A : ℕ) :
    LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data → (Fin (2 ^ (k + n)) → F) → Prop :=
  wordRel C k A

/-- **The input relation unfolds** to the claim and the agreement: the claim holds on the message,
and the interleaved encoding of the message agrees with the committed word on at least `A`
positions. -/
theorem whirInRel_iff (C : EvaluableCode F n ι) (k A : ℕ)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) (m : Fin (2 ^ (k + n)) → F) :
    whirInRel C k A x m ↔
      x.1.Holds m ∧ A ≤ #(univ.filter fun y => C.interleavedWord k m y = x.2 y) := by
  simp [wordRel, CandidateRel, AllHold, and_comm]

omit [Fintype F] in
/-- **The output relation of WHIR** in the terminal mode `mode`: `terminalOutRel` with the output
witness `Unit` and no further condition. In the deferred mode the final claim holds on the sent
message, and in the direct mode, where the verifier has checked the claim, the relation asks
nothing. The output witness is `Unit` because the extractor reads the message from the
transcript. -/
def whirOutRel {B : OracleBundle} (mode : TerminalMode) :
    (LinearClaim F n × (Fin (2 ^ n) → F)) × B.Data → Unit → Prop :=
  terminalOutRel mode fun _ _ _ _ => True

end Relations

/-! ## Bad events of the Sum-check tail -/

section StateEvents

open Interaction.TwoParty.Lens

variable {X : Type} {p : OracleProtocolSpec} {Wit : X → Type}
  {rel : (x : X) → Wit x → Prop} {valid : X → OracleTranscript p → Unit → Prop}

/-- The bad challenges of a state function with a unit output witness, at every prefix. -/
def stateEvents : {p : OracleProtocolSpec} → {Wit : X → Type} →
    {rel : (x : X) → Wit x → Prop} → {valid : X → OracleTranscript p → Unit → Prop} →
    Interactive.KnowledgeStateFunction oracleRoles p X (fun _ _ => Unit) Wit rel valid →
    X → BadEventTree oracleRoles p
  | .pure _, _, _, _, _, _ => .done
  | .liftBind (.message _) _, _, _, _, K, x =>
    .proverMove rfl fun m => stateEvents (K.child m) x
  | .liftBind (.oracle _ _) _, _, _, _, K, x =>
    .proverMove rfl fun o => stateEvents (K.child o) x
  | .liftBind (.challenge _) _, _, _, _, K, x =>
    .challenge rfl (fun r => r ∈ K.badChallenge (.root _) ⟨⟩ x) fun r =>
      stateEvents (K.child r) x

/-- Every failed backward extraction on an accepted run crosses a bad transition. -/
private theorem stateEvents_of_failure
    (K : Interactive.KnowledgeStateFunction oracleRoles p X (fun _ _ => Unit) Wit rel valid)
    (x : X) (tr : OracleTranscript p) (h : K.BadChallengeAlong x tr ()) :
    (stateEvents K x).Occurs tr := by
  induction p generalizing Wit with
  | pure => exact False.elim h
  | liftBind a next ih =>
    obtain ⟨m, tr⟩ := tr
    rw [KnowledgeStateFunction.badChallengeAlong_liftBind] at h
    rcases h with ⟨ho, hb, ha⟩ | ht
    · cases a with
      | challenge => exact Or.inl ⟨_, hb, ha⟩
      | _ => cases ho
    · have h := ih _ (K.child m) tr ht
      cases a with
      | challenge => exact Or.inr h
      | _ => exact h

/-- A local bound controls the bad events of the same state function. -/
private theorem stateEvents_bounded
    (K : Interactive.KnowledgeStateFunction oracleRoles p X (fun _ _ => Unit) Wit rel valid)
    {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    (x : X) (h : K.BoundedAt draw e x) : (stateEvents K x).Bounded draw e := by
  induction p generalizing Wit with
  | pure => trivial
  | liftBind a next ih =>
    have child (m : Move oracleRoles a) :
        (stateEvents (K.child m) x).Bounded (drawChild oracleRoles draw m)
          (errChild oracleRoles e m) :=
      ih _ (K.child m) (h.child m)
    cases a with
    | message => exact child
    | oracle => exact child
    | challenge C =>
      refine ⟨?_, fun r _ => child r⟩
      have hr := h _ _ (.root _) rfl ⟨⟩
      have he : prefixSampleAt oracleRoles (PrefixDraw.ofNodes oracleRoles draw)
          (.root _) rfl ⟨⟩ = rootDraw oracleRoles _ _ draw rfl := LawfulFunctor.id_map _
      rw [he] at hr
      exact hr

/-- Every node of an oracle protocol with uniform challenges has uniform law. -/
private theorem uniform_draw_dist (u : UniformChallenges p) (c : ChallengeNode oracleRoles p)
    [MeasurableSpace (challengeSpec oracleRoles p c)]
    [MeasurableSingletonClass (challengeSpec oracleRoles p c)] :
    𝒟[u.draw c] = ProbabilityTheory.uniformOn Set.univ := by
  induction u with
  | done => exact c.1.elim
  | message X next ih =>
    rcases c with ⟨_ | ⟨x, n⟩, h⟩
    · exact nomatch h
    · exact @ih x ⟨n, h⟩ ‹_› ‹_›
  | oracle X I next ih =>
    rcases c with ⟨_ | ⟨_, n⟩, h⟩
    · exact nomatch h
    · exact @ih ⟨n, h⟩ ‹_› ‹_›
  | challenge C next ih =>
    rcases c with ⟨_ | ⟨_, n⟩, h⟩
    · exact @SampleableType.evalDist_uniformSample C _ ‹_› ‹_›
    · exact @ih ⟨n, h⟩ ‹_› ‹_›

/-- Replacing the uniform sampler preserves the local bound at every prefix. -/
private theorem stateEvents_uniform
    (K : Interactive.KnowledgeStateFunction oracleRoles p X (fun _ _ => Unit) Wit rel valid)
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} [u : HasUniformChallenges p]
    (h : K.LocallyBounded ⟨uniformDraw p⟩ e) (x : X) (v : UniformChallenges p) :
    (stateEvents K x).Bounded ⟨v.draw⟩ e := by
  apply stateEvents_bounded
  intro a next spine ho hist
  refine le_of_eq_of_le ?_ (h x a next spine ho hist)
  have he (c : ChallengeNode oracleRoles p) (event : challengeSpec oracleRoles p c → Prop) :
      Pr{let y ← v.draw c}[event y] = Pr{let y ← u.uniform.draw c}[event y] := by
    let : MeasurableSpace (challengeSpec oracleRoles p c) := ⊤
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
      uniform_draw_dist, uniform_draw_dist]
  simp only [prefixSampleAt, PrefixDraw.ofNodes]
  refine (prEvent_map _ _ _).trans (Eq.trans ?_ (prEvent_map _ _ _).symm)
  exact he (spineChallenge oracleRoles spine ho) _

end StateEvents

section Tail

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {O : OracleBundle}

/-- The tail's events are the bad transitions of its knowledge state function. -/
def closeEndEvents : (t : TailMode F n) →
    (LinearClaim F n × (Fin (2 ^ n) → F)) × O.Data → BadEventTree oracleRoles (tailSpec t)
  | .none, _ => .done
  | .sumcheck T, x =>
    (stateEvents (tailKnowledgeStateFunction (T.publicSummand O) T.grid T.codec T.rounds)
      (T.input O x.1.1 x.1.2, x.2)).append fun _ => .done

/-- The error at a tail challenge is the degree divided by the size of the field. -/
noncomputable def tailError [Fintype F] : (t : TailMode F n) →
    ChallengeNode oracleRoles (tailSpec t) → ℝ≥0∞
  | .none => fun _ => 0
  | .sumcheck T =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (T.codec.sumcheckProtocolSpec T.rounds)
      (fun _ => finalCheckSpec) (T.codec.sumcheckRbrError T.rounds) fun _ _ => 0

/-- The optional tail contributes one degree bound per round. -/
noncomputable def tailErrorSum [Fintype F] : TailMode F n → ℝ≥0∞
  | .none => 0
  | .sumcheck T =>
    T.rounds * (((T.degree : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

omit [DecidableEq F] in
/-- The error along every path is bounded by the sum of the per-round bounds. -/
theorem tailError_sum_le [Fintype F] (t : TailMode F n) (path : FreeM.Path (tailSpec t)) :
    ∑ c ∈ challengeNodesOn oracleRoles (tailSpec t) path, tailError t c ≤ tailErrorSum t := by
  cases t with
  | none => simp [tailError, tailErrorSum]
  | sumcheck T =>
    erw [tailError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, add_zero]
    exact T.codec.sum_challengeNodesOn_sumcheckRbrError_le T.rounds _

omit [DecidableEq F] in
/-- The Sum-check state function bounds the bad transitions in the optional tail. -/
theorem closeEndEvents_bounded [Fintype F] (t : TailMode F n)
    (x : (LinearClaim F n × (Fin (2 ^ n) → F)) × O.Data) (u : UniformChallenges (tailSpec t)) :
    (closeEndEvents (O := O) t x).Bounded ⟨u.draw⟩ (tailError t) := by
  cases t with
  | none => trivial
  | sumcheck T =>
    let := T.sample
    rw [closeEndEvents, tailError]
    refine boundedUniform_append (q := finalCheckSpec) (c := fun _ => .done)
      (f := fun _ => 0) ?_ (fun _ _ => trivial) u
    exact stateEvents_uniform _ (tailKnowledgeStateFunction_locallyBounded (T.publicSummand O)
      T.grid T.codec T.rounds) _

/-- The terminal check or the deferred output relation certifies the final claim. -/
private theorem terminal_holds (mode : TerminalMode) (cl : LinearClaim F n)
    (m : Fin (2 ^ n) → F) (o : O.Data) (w : Unit)
    (h : ∀ c ∈ ((terminal (B := O) (W := Fin (2 ^ n) → F) mode (cl, m)).eval o ⟨⟩).1,
      c.holds = true)
    (hout : whirOutRel (B := O) mode
      ((terminal (B := O) (W := Fin (2 ^ n) → F) mode (cl, m)).eval o ⟨⟩).2 w) :
    cl.Holds m := by
  rw [eval_terminal] at h hout
  have hc : mode = .deferred ∨ cl.Holds m := of_decide_eq_true (h _ List.mem_cons_self)
  rcases hc with hd | hc
  · unfold whirOutRel terminalOutRel at hout
    rw [ite_eq_left hd] at hout
    exact hout.2
  · exact hc

/-- If no tail transition is bad, an accepted terminal claim certifies the folded claim. -/
theorem closeEnd_knowledgeTerminal (mode : TerminalMode) (t : TailMode F n)
    (cl : LinearClaim F n) (m : Fin (2 ^ n) → F) (o : O.Data)
    (tr : OracleTranscript (tailSpec t)) (w : Unit)
    (h : ∀ c ∈ ((closeEnd (O := O) mode t (cl, m)).eval o tr).1, c.holds = true)
    (hout : whirOutRel (B := O) mode ((closeEnd (O := O) mode t (cl, m)).eval o tr).2 w)
    (hb : ¬ (closeEndEvents (O := O) t ((cl, m), o)).Occurs tr) :
    cl.Holds m := by
  cases t with
  | none => exact terminal_holds (O := O) mode cl m o w h hout
  | sumcheck T =>
    obtain ⟨t, ⟨⟩, rfl⟩ := split_stages (p := T.codec.sumcheckProtocolSpec T.rounds)
      (q := finalCheckSpec) tr
    simp only [tailSpec, closeEndEvents, BadEventTree.occurs_append] at hb
    simp only [tailSpec, closeEnd] at h hout
    erw [Choreo.eval_bind] at h hout
    let S := T.publicSummand O
    let x := T.input O cl m
    let R := tail S T.grid T.codec T.rounds (Fin (2 ^ n) → F)
    let y := ((R x).eval o t).2
    have hc := terminal_holds (O := O) mode (T.finish m ((y.1.1, y.1.2.1), y.1.2.2)) m y.2 w
      (fun c hc => h c (List.mem_append_right _ hc)) hout
    have hy : y ∈ S.language T.grid 0 :=
      (T.finish_iff m ((y.1.1, y.1.2.1), y.1.2.2)).mp hc
    have hv : (oracleVerifier R).validAcceptance (x, o) t (S.language T.grid 0) :=
      (oracleVerifier_validAcceptance_iff R x o t _).mpr
        ⟨fun c hc => h c (List.mem_append_left _ hc), hy⟩
    unfold R tail at hv
    rw [Sumcheck.Summand.oracleVerifier_sumcheckWith] at hv
    apply (T.start_iff cl m).mp
    by_contra hn
    apply hb
    left
    apply stateEvents_of_failure
    let K := tailKnowledgeStateFunction S T.grid T.codec T.rounds
    exact K.extraction_failure_implies_badChallengeAlong
      (x, o) t () hv (fun _ _ => hn)

end Tail

/-! ## The closing stage -/

section Close

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {k n : ℕ} {C : EvaluableCode F n ι} {A : ℕ}

/-- Computable extraction parameters for the closing stage with input threshold `A`. -/
structure CloseBounds (S : CloseSpec F k C) (A : ℕ) : Type where
  /-- The product encoding on working rows. -/
  E : ProductEncoding F S.p ι
  /-- The degree bound of the folding round. -/
  d : ℕ
  /-- The list size of the input of fold round `j`. -/
  foldList : ℕ → ℕ

/-- **The threshold of fold level `j`** of the closing stage: `foldThr A k loss j`. At the folded
word (`j = 0`) it is the read threshold. -/
def CloseBounds.thr {S : CloseSpec F k C} (_P : CloseBounds S A) (j : ℕ) : ℕ :=
  foldThr A k S.R.loss j

/-- The read claims selected by the batched check at a closing prefix. -/
def closePrefixClaims (S : CloseSpec F k C)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tf : OracleTranscript (foldLoopSpec S.R k)) (ch : S.PosChal)
    (tr : OracleTranscript readSpec) : List (LinearClaim F S.p) :=
  let fs := ((foldLoop (B := (wordSlot F ι k).bundle) S.R k
    ⟨S.initial x.1, []⟩).eval x.2 tf).2.1
  let rs := ((readColumnsWord (W := Fin (2 ^ S.p) → F) S.R S.dom S.work k
    ⟨fs.history, S.order.order ch, none, []⟩).eval x.2 tr).2.1
  rs.claims.take S.checkArity

/-- **The hypotheses of round-by-round knowledge soundness of the closing stage.** The encoding is
the code with the field values of the stage. The folding round has claim soundness, the mutual
correlated agreement bound and a supported witness lift at every round. Each fold has a
bounded candidate list. The sampler misses with probability at most `missErr`. In
the batched mode the schedule is zero evading and accepts the padded error vectors of the read
claims on the sent message.

With `S.ℓ > 0`, the field `lift` asks for `SupportedLift` at partial width, which the affine folds
can fail (see `CloseSpec.ℓ`). For such a stage with an affine fold this structure may have no
inhabitant, and the security theorems then say nothing. -/
structure CloseSecurity (S : CloseSpec F k C) (P : CloseBounds S A) (e : StageErrors) : Prop where
  /-- Enough positions agree after each fold to decode despite the possible losses. -/
  threshold : ∀ j < k, 2 ^ S.p + S.R.loss ≤ P.thr j
  /-- The encoding is the code. -/
  encoding : P.E.toEvaluableCode = S.work
  /-- The domain of the encoding has the field values of the stage. -/
  dom : ⇑P.E.dom = S.dom
  /-- Claim soundness at every round. -/
  claimSoundness : ∀ j < k, S.R.ClaimSoundness j
  /-- Mutual correlated agreement at every round. -/
  mca : ∀ j < k, S.R.McaEstimate P.E.dom j P.d (P.thr j) e
  /-- Each round lifts a supported output to a supported preimage. -/
  lift : ∀ j < k, S.R.SupportedLift P.E j P.d (P.thr j) (S.support (j + 1)) (S.support j)
  /-- The candidate lists of the fold rounds are bounded. -/
  foldList : ∀ j < k, ∀ y : FoldStmt S.R (j + 1 + S.p) × (wordSlot F ι k).bundle.Data,
    (candidates P.E.toEvaluableCode (j + 1) (P.thr (j + 1))
      (foldWord S.R S.dom (j + 1) y)).card ≤ P.foldList j
  /-- When `good` is below threshold, the probability that every sample lies in `good`,
  equivalently that the sampler misses its complement, is at most `missErr`. -/
  miss : ∀ good : Finset ι, good.card < P.thr 0 →
    (S.sampler.missCount good : ℝ≥0∞) / Fintype.card S.PosChal ≤ e.missErr
  /-- In the batched mode, the schedule is zero evading. -/
  zeroEvading : S.checkMode = .batched → S.checkBatch.IsZeroEvading
  /-- The padded error vector on the sent message is reachable at every closing prefix. -/
  reachable : S.checkMode = .batched → ∀ x tf (msg : Fin (2 ^ n + S.ℓ) → F) ch tr,
    S.checkBatch.Reachable fun i =>
      (LinearClaim.nth (closePrefixClaims S x tf ch tr) i).error (S.rejoin msg)

/-- **The virtual folded word** of the closing stage: the last word with every column folded by
the history `hist` to one value. -/
def closeVirtualWord (S : CloseSpec F k C) (hist : List (S.R.PreChal × S.R.Chal))
    (o : (wordSlot F ι k).bundle.Data) : ι → F :=
  fun y => S.R.foldList (S.dom y) hist (o y)

/-- **The bad event of the positions of the closing stage.** The sent message `msg` is not close
to the virtual folded word `vword` at threshold `A`, and its encoding agrees with `vword` at every
sampled position. -/
def closePositionsBadEvents {Ch : Type} {Sm : PositionSampler ι Ch} (O : PositionOrder Sm)
    (C : EvaluableCode F n ι) (A : ℕ) (vword : ι → F) (msg : Fin (2 ^ n) → F) :
    BadEventTree oracleRoles (positionsSpec Ch) :=
  .oracleChallenge (fun ch => ¬ CloseTo C A vword msg ∧ ∀ p ∈ O.order ch, C.enc msg p = vword p)
    fun _ => .done

/-- **The bad events of the closing check** in the mode `mode`: none in the direct mode, and a seed
under which a failing message satisfies the combined claim in the batched mode. -/
def closeCheckBadEvents {O : OracleBundle} {Ch : Type} {t : ℕ} (B : BatchSchedule F Ch t) :
    (mode : CheckMode) → (List (LinearClaim F n) × (Fin (2 ^ n) → F)) × O.Data →
      BadEventTree oracleRoles (closeCheckSpec Ch mode)
  | .direct, _ => .done
  | .batched, x =>
    finalCheckBatchedOfListBadEvents B ((⟨x.1.1.take t, List.length_take_le _ _⟩, x.1.2), x.2)

/-- **The bad events of the closing stage.** The bad events of the folding loop, then the miss of
the positions for the sent message, the bad seed of a batched check, and the bad transitions of
the optional Sum-check tail. Each stage uses the statement produced by the earlier stages. -/
def closeBadEvents (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data) :
    BadEventTree oracleRoles (closeSpec S) :=
  (BadEventTree.none OracleProtocolSpec.done).append fun _ =>
  (foldLoopBadEvents S.R P.E P.d P.thr S.dom mark k (⟨S.initial x.1, []⟩, x.2)).append fun tr₁ =>
  let fs := ((foldLoop (B := (wordSlot F ι k).bundle) S.R k
    ⟨S.initial x.1, []⟩).eval x.2 tr₁).2.1
  (BadEventTree.none (closeMessageSpec S)).append fun tr₂ =>
  let m := S.rejoin tr₂.1
  (closePositionsBadEvents S.order S.work (P.thr 0) (closeVirtualWord S fs.history x.2)
    m).append fun tr₃ =>
  (BadEventTree.none readSpec).append fun tr₄ =>
  let rs := ((readColumnsWord (W := Fin (2 ^ S.p) → F) S.R S.dom S.work k
    ⟨fs.history, S.order.order tr₃.1, none, []⟩).eval x.2 tr₄).2.1
  (closeCheckBadEvents S.checkBatch S.checkMode ((rs.claims, m), x.2)).append fun _ =>
  BadEventTree.append (p₂ := fun _ => tailSpec S.tailMode)
    (BadEventTree.none OracleProtocolSpec.done) fun _ =>
      closeEndEvents (O := (wordSlot F ι k).bundle) S.tailMode
        ((S.correct m fs.claim, S.low m), x.2)

/-- The extractor rejoins the low and high coefficients and searches backwards for supported
preimages. The input witness consists of just the committed coefficients. -/
def closeExtract [LinearOrder ι] (S : CloseSpec F k C) (P : CloseBounds S A)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (_w : Unit) : Fin (2 ^ (k + n)) → F :=
  let rest := (Generic.Transcript.split OracleProtocolSpec.done _ tr).2
  let sp := Generic.Transcript.split (foldLoopSpec S.R k) _ rest
  let msg := (Generic.Transcript.split (closeMessageSpec S) _ sp.2).1.1
  S.trim (supportedLoopExtract S.R P.E P.thr S.dom S.support k
    (⟨S.initial x.1, []⟩, x.2) sp.1 (S.rejoin msg))

omit [Fintype F] [Fintype ι] [DecidableEq ι] in
/-- With no bad seed, both closing checks certify every claim on the sent message. -/
private theorem closeCheck_spec {O : OracleBundle} {Ch : Type} {t : ℕ}
    (B : BatchSchedule F Ch t) (mode : CheckMode) (cls : List (LinearClaim F n))
    (m : Fin (2 ^ n) → F) (o : O.Data) (tr : OracleTranscript (closeCheckSpec Ch mode))
    (h : ∀ chk ∈ ((closeCheck (O := O) B mode (cls, m)).eval o tr).1, chk.holds = true)
    (hb : ¬ (closeCheckBadEvents (O := O) B mode ((cls, m), o)).Occurs tr) :
    ((closeCheck (O := O) B mode (cls, m)).eval o tr).2 = (m, o) ∧ AllHold cls m := by
  cases mode with
  | direct => exact ⟨rfl, of_decide_eq_true (h _ List.mem_cons_self)⟩
  | batched =>
    obtain ⟨seed, ⟨⟩⟩ := tr
    have hlen : cls.length ≤ t := of_decide_eq_true (h _ List.mem_cons_self)
    refine ⟨rfl, ?_⟩
    have hc : AllHold (cls.take t) m := by
      by_contra hn
      exact hb (.inl ⟨hn, of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
    rwa [List.take_of_length_le hlen] at hc

omit [Fintype F] [Fintype ι] [DecidableEq ι] in
/-- Passing the read claims gives agreement with the folded word at each sampled position. -/
private theorem close_agree (S : CloseSpec F k C) (hist : List (S.R.PreChal × S.R.Chal))
    (o : (wordSlot F ι k).bundle.Data) (pos : List ι) (m : Fin (2 ^ S.p) → F)
    (h : AllHold ((readColumnsWord (W := Fin (2 ^ S.p) → F) S.R S.dom S.work k
      ⟨hist, pos, none, []⟩).eval o ⟨⟩).2.1.claims m) :
    ∀ p ∈ pos, S.work.enc m p = closeVirtualWord S hist o p := by
  rw [readColumnsWord, eval_readColumns] at h
  change AllHold ([] ++ readClaims S.work (R := S.R) ⟨hist, pos, none, []⟩
    (List.ofFn fun i : Fin pos.length => closeVirtualWord S hist o pos[i.val])) m at h
  rw [List.nil_append, List.ofFn_getElem_eq_map, readClaims] at h
  dsimp only at h
  rw [← List.map_prod_left_eq_zip, List.map_map] at h
  exact fun _ hp => h _ (List.mem_map_of_mem hp)

omit [DecidableEq ι] in
/-- A supported working witness restricts to a committed witness at the same threshold. -/
theorem close_trim_word (S : CloseSpec F k C) (cl : LinearClaim F (k + n))
    (o : (wordSlot F ι k).bundle.Data) (v : Fin (2 ^ (k + S.p)) → F)
    (h : wordRel S.work k A (S.initial cl, o) v) (hs : RowsSupportLT k (S.support k) v) :
    wordRel C k A (cl, o) (S.trim v) := by
  have hc := (S.initial_iff _ _).mp (h.2 _ (List.mem_singleton_self _))
  refine ⟨?_, by simpa [AllHold] using hc⟩
  have hm := h.1
  rw [mem_candidates] at hm ⊢
  rw [← extendZero_interleavedWord S.width _ _ S.compatible]
  simp only [CloseSpec.support, Nat.sub_eq_zero_of_le S.excess, Nat.add_zero] at hs
  rw [CloseSpec.trim, extendZero_rows_restrict S.width k _ hs]
  exact hm

/-- **The terminal condition of the closing stage.** If every check of the stage holds and the
output satisfies `whirOutRel`, then the extracted message is a candidate for the last word that
satisfies the input claim, or a bad event of the stage occurs. -/
theorem closeStage_knowledgeTerminal [LinearOrder ι] (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (w : Unit)
    (hchk : ∀ chk ∈ ((closeStage S x.1).eval x.2 tr).1, chk.holds = true)
    (hout : whirOutRel S.terminalMode
      (((closeStage S x.1).eval x.2 tr).2.1, ((closeStage S x.1).eval x.2 tr).2.2) w) :
    wordRel C k A x (closeExtract S P x tr w) ∨ (closeBadEvents S P mark x).Occurs tr := by
  obtain ⟨e, hsec⟩ := hsec
  obtain ⟨⟨⟩, t, htr⟩ := split_stages tr
  subst tr
  obtain ⟨tf, u, rfl⟩ := split_stages t
  obtain ⟨⟨msg, ⟨⟩⟩, v, rfl⟩ := split_stages u
  obtain ⟨⟨ch, ⟨⟩⟩, y, rfl⟩ := split_stages v
  obtain ⟨⟨⟩, z, hy⟩ := split_stages y
  subst y
  obtain ⟨tc, u, rfl⟩ := split_stages z
  obtain ⟨⟨⟩, te, hu⟩ := split_stages u
  subst u
  refine or_iff_not_imp_right.mpr fun hb => ?_
  simp only [closeBadEvents, good_stages, Generic.Transcript.split_append, eval_foldLoop] at hb
  obtain ⟨-, hf, -, hp, -, hb, -, he⟩ := hb
  simp only [closeStage, eval_stages, Generic.Transcript.split_append, eval_foldLoop] at hchk hout
  let m := S.rejoin msg
  have hp₀ : ((closePad S x.1).eval x.2 ⟨⟩) = ([], S.initial x.1, x.2) := rfl
  erw [hp₀] at hchk hout
  have hp₁ (fs : FoldStmt S.R S.p) :
      ((closeMessage S fs).eval x.2 ⟨msg, ⟨⟩⟩) = ([], (fs, m), x.2) := rfl
  erw [hp₁, eval_positions] at hchk hout
  let fs := foldLoopEval S.R k ⟨S.initial x.1, []⟩ tf
  let rs := ((readColumnsWord (W := Fin (2 ^ S.p) → F) S.R S.dom S.work k
    ⟨fs.history, S.order.order ch, none, []⟩).eval x.2 ⟨⟩).2.1
  have hor : ((readColumnsWord (W := Fin (2 ^ S.p) → F) S.R S.dom S.work k
      ⟨fs.history, S.order.order ch, none, []⟩).eval x.2 ⟨⟩).2.2 = x.2 := by
    rw [readColumnsWord, eval_readColumns]
  erw [hor] at hchk hout
  obtain ⟨heq, hall⟩ := closeCheck_spec (O := (wordSlot F ι k).bundle) S.checkBatch
    S.checkMode rs.claims m x.2 tc (fun c h => hchk c (by
      simp only [List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inl h))))))) hb
  erw [heq] at hchk hout
  have hp₂ : (closeLow S (fs.claim, m)).eval x.2 ⟨⟩ =
      ([], (S.correct m fs.claim, S.low m), x.2) := rfl
  erw [hp₂] at hchk hout
  have hcl := closeEnd_knowledgeTerminal (O := (wordSlot F ι k).bundle)
    S.terminalMode S.tailMode (S.correct m fs.claim) (S.low m) x.2 te w
    (fun c h => hchk c (by
      simp only [List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))) hout he
  simp only [closeExtract, Generic.Transcript.split_append]
  have hw : CloseTo S.work (P.thr 0) (closeVirtualWord S fs.history x.2) m := by
    by_contra hn
    exact hp (.inl ⟨hn, close_agree S fs.history x.2 (S.order.order ch) m hall⟩)
  have hs : RowsSupportLT 0 (S.support 0) (castMsg (Nat.zero_add _).symm m) := by
    simp only [CloseSpec.support, zero_mul, Nat.sub_zero]
    exact extendZero_last S.size msg
  have h := supportedLoop_word S.R P.E hsec.encoding S.dom hsec.dom P.thr rfl S.support
    hsec.lift hsec.threshold (S.initial x.1, x.2) tf m ((S.correct_iff _ _).mp hcl) hw hs hf
  exact close_trim_word S x.1 x.2 _ h.1 h.2

/-- **The state function of the closing stage**, from `wordRel C k A` to `whirOutRel`: the
bad-event state function of `closeStage S` with the bad events `closeBadEvents` and the extractor
`closeExtract`. -/
def closeStageKnowledgeStateFunction [LinearOrder ι] (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e) :
    (oracleVerifier (closeStage S)).KnowledgeStateFunction
      (W := fun _ _ => Unit) (wordRel C k A)
      (fun _ _ => whirOutRel S.terminalMode) :=
  badEventsKnowledgeStateFunction (closeStage S) (wordRel C k A) (whirOutRel S.terminalMode)
    (closeBadEvents S P mark) (closeExtract S P)
    fun x tr w hchk hout => closeStage_knowledgeTerminal S P mark hsec x tr w hchk hout

/-- **The extractor of the state function of the closing stage is `closeExtract`**, along every
transcript. -/
theorem closeStageKnowledgeStateFunction_extractAlong [LinearOrder ι]
    (S : CloseSpec F k C) (P : CloseBounds S A)
    (mark : ℕ → ℝ≥0∞ → Prop) (hsec : ∃ e, CloseSecurity S P e)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (closeSpec S)) (w : Unit) :
    (closeStageKnowledgeStateFunction S P mark hsec).extractAlong x tr w =
      some (closeExtract S P x tr w) :=
  badEventsKnowledgeStateFunction_extractAlong (closeStage S) _ _ _ _ _ x tr w

/-- **The errors of the closing check** in the mode `mode`: none in the direct mode, and the
evasion error of the schedule at the seed in the batched mode. -/
noncomputable def closeCheckError {Ch : Type} [Fintype Ch] {t : ℕ} (B : BatchSchedule F Ch t) :
    (mode : CheckMode) → ChallengeNode oracleRoles (closeCheckSpec Ch mode) → ℝ≥0∞
  | .direct => fun _ => 0
  | .batched => fun _ => evasionError B

/-- The sum of the errors of the closing check along every path, in the mode `mode`. -/
noncomputable def closeCheckErrorSum {Ch : Type} [Fintype Ch] {t : ℕ}
    (B : BatchSchedule F Ch t) : CheckMode → ℝ≥0∞
  | .direct => 0
  | .batched => evasionError B

/-- **The round-by-round error of the closing stage**, node by node: the fold error at the
challenge of each fold round, the miss error at the positions, the error of the closing check
and the Sum-check error at each tail challenge. -/
noncomputable def closeRbrError (S : CloseSpec F k C) (P : CloseBounds S A) (e : StageErrors) :
    ChallengeNode oracleRoles (closeSpec S) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (foldLoopSpec S.R k) _
    (splitLoopError S.R k e P.foldList) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (closeMessageSpec S) _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (positionsSpec S.PosChal) _
    (fun _ => e.missErr) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles readSpec _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (closeCheckSpec S.CheckChal S.checkMode)
    _ (closeCheckError S.checkBatch S.checkMode) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles OracleProtocolSpec.done
    (fun _ => tailSpec S.tailMode) (fun _ => 0) fun _ =>
    tailError S.tailMode

/-- **The sum of the errors of the closing stage**: the fold errors of the `k` rounds, the miss
error, the error of the closing check and the errors of the optional tail. -/
noncomputable def closeErrorSum (S : CloseSpec F k C) (P : CloseBounds S A)
    (e : StageErrors) : ℝ≥0∞ :=
  ∑ j : Fin k, splitRoundSum S.R e P.foldList j + e.missErr +
    closeCheckErrorSum S.checkBatch S.checkMode + tailErrorSum S.tailMode

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- **The errors along a path of the closing stage** sum to at most `closeErrorSum`. -/
theorem closeRbrError_sum_le (S : CloseSpec F k C) (P : CloseBounds S A) (e : StageErrors)
    (path : FreeM.Path (closeSpec S)) :
    ∑ c ∈ challengeNodesOn oracleRoles (closeSpec S) path, closeRbrError S P e c ≤
      closeErrorSum S P e := by
  simp only [closeRbrError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add,
    closeErrorSum, add_assoc]
  have single {C : Type} (e : ℝ≥0∞) (p : FreeM.Path (positionsSpec C)) :
      ∑ _ ∈ challengeNodesOn oracleRoles (positionsSpec C) p, e ≤ e := by
    obtain ⟨_, ⟨⟩⟩ := p
    exact le_of_eq (by
      rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
        add_zero])
  refine add_le_add (foldLoopError_sum_le _ _ _ _ _) (add_le_add (single _ _) ?_)
  refine add_le_add ?_ (tailError_sum_le S.tailMode _)
  suffices ∀ (mode : CheckMode) (p : FreeM.Path (closeCheckSpec S.CheckChal mode)),
      ∑ c ∈ challengeNodesOn oracleRoles (closeCheckSpec S.CheckChal mode) p,
        closeCheckError S.checkBatch mode c ≤ closeCheckErrorSum S.checkBatch mode from this _ _
  rintro (_ | _) p
  · simp [closeCheckError, closeCheckErrorSum]
  · exact single _ p

/-- **The state function of the closing stage is locally bounded**, with the uniform sampler and
the errors `closeRbrError`. -/
theorem closeStageKnowledgeStateFunction_locallyBounded [LinearOrder ι] (S : CloseSpec F k C)
    [HasUniformChallenges (closeSpec S)] (P : CloseBounds S A) (e : StageErrors)
    (hsec : CloseSecurity S P e) :
    KnowledgeStateFunction.LocallyBounded
      (closeStageKnowledgeStateFunction S P e.mark ⟨e, hsec⟩)
      ⟨uniformDraw (closeSpec S)⟩ (closeRbrError S P e) := by
  unfold closeStageKnowledgeStateFunction
  refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ (fun x => ?_) _
  unfold closeBadEvents closeRbrError
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun _ => ?_) _
  refine boundedUniform_append
    (foldLoopBadEvents_bounded S.R P.E P.d A S.dom e P.foldList hsec.mca
      hsec.claimSoundness hsec.foldList k le_rfl _) (fun tr₁ => ?_)
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₂ => ?_)
  refine boundedUniform_append ?_ (fun tr₃ => ?_)
  · intro u
    obtain ⟨inst, _, rfl⟩ := uniform_next u
    refine ⟨?_, fun _ _ => trivial⟩
    let fs := ((foldLoop (B := (wordSlot F ι k).bundle) S.R k
      ⟨S.initial x.1, []⟩).eval x.2 tr₁).2.1
    let v := closeVirtualWord S fs.history x.2
    let good := univ.filter fun p => S.work.enc (S.rejoin tr₂.1) p = v p
    by_cases h : CloseTo S.work (P.thr 0) v (S.rejoin tr₂.1)
    · exact (prEvent_mono _ _ (fun _ => False) fun _ hb => hb.1 h).trans
        ((prEvent_false _).le.trans zero_le)
    refine le_trans ?_ (hsec.miss good (lt_of_not_ge h))
    refine (prEvent_mono _ _ (fun ch => ∀ p ∈ S.sampler.sample ch, p ∈ good) ?_).trans ?_
    · intro ch hb p hp
      rw [← S.order.sample_eq] at hp
      exact mem_filter.mpr ⟨mem_univ _, hb.2 p hp⟩
    · change Pr{let ch ← $ᵗ S.PosChal}[∀ p ∈ S.sampler.sample ch, p ∈ good] ≤ _
      rw [SampleableType.prEvent_uniformSample]
      apply le_of_eq
      unfold PositionSampler.missCount
      congr! 4
  refine boundedUniform_append (fun _ => BadEventTree.bounded_none _) (fun tr₄ => ?_)
  refine boundedUniform_append ?_ (fun _ =>
    boundedUniform_append (fun _ => BadEventTree.bounded_none _)
      (fun _ => closeEndEvents_bounded S.tailMode _))
  generalize hm : S.checkMode = mode
  cases mode with
  | direct => exact fun _ => trivial
  | batched =>
    intro u
    obtain ⟨inst, _, rfl⟩ := uniform_next u
    exact ⟨prob_finalCheckBatchedOfListBad_le (O := (wordSlot F ι k).bundle)
      S.checkBatch (hsec.zeroEvading hm) _ (hsec.reachable hm x tr₁ tr₂.1 tr₃.1 tr₄),
      fun _ _ => trivial⟩

end Close

end Whir
