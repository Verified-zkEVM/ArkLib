/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Oracle.ToPlain
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeBadEvents

/-!
# Knowledge state functions of an oracle protocol on its plain protocol

A knowledge state function `K` of an oracle protocol `p` names one extractor: the backward
extraction `K.extractAlong` along an oracle transcript. The state-restoration and Fiat–Shamir
theorems (`ArkLib.Interactive.Security.StateRestoration.OfRoundByRound`) ask for a knowledge state
function of the plain protocol `p.toPlain`. This module builds one from `K` that runs the same
extractor on the oracle transcript of a plain transcript (`KnowledgeStateFunction.toPlain`).

The construction goes through bad events (`ArkLib.Interactive.Security.RoundByRound.BadEvents`).
At each challenge of `p`, the bad challenges of `K` at the root of the remaining protocol form a
bad event (`KnowledgeStateFunction.badEvents`). A failed extraction on a valid output crosses one
of them (`KnowledgeStateFunction.badEvents_occurs`), and the local bound of `K` bounds their
probability (`KnowledgeStateFunction.badEvents_bounded`). The same events, read on the plain
protocol, give `KnowledgeStateFunction.plainBadEvents`. The plain state function is the
bad-event state function of these events with the leaf map of `K`.

## Main definitions

* `KnowledgeStateFunction.badEvents`: the bad events of a knowledge state function of an oracle
  protocol.
* `KnowledgeStateFunction.plainBadEvents`: the same bad events on the plain protocol.
* `KnowledgeStateFunction.toPlain`: the knowledge state function of `p.toPlain` with the
  extractor of `K` on the oracle transcript.

## Main statements

* `KnowledgeStateFunction.locallyBounded_of_prEvent_eq`: a local bound moves between two samplers
  that give every event at every node the same probability.
* `KnowledgeStateFunction.badEvents_bounded_uniform`: a local bound of `K` with the uniform sampler
  bounds its bad events under every uniform sampler.
* `KnowledgeStateFunction.extractAlong_toPlain`: the plain state function extracts as `K` does on
  the oracle transcript.
* `KnowledgeStateFunction.locallyBounded_toPlain`: the plain state function is locally bounded with
  the transported sampler and the errors of the erased nodes.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp OracleSpec MeasureTheory Interaction.TwoParty.Lens
open scoped ENNReal

universe uA

namespace KnowledgeStateFunction

/-! ### Changing the sampler -/

section Sampler

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly} {StmtIn : Type}
  {WitIn : StmtIn → Type} {protocol : FreeM P Unit}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)
  {draw draw' : QueryImpl (challengeSpec roles protocol) ProbComp}
  {ε : ChallengeNode roles protocol → ℝ≥0∞}

/-- **A local bound moves between samplers with the same event probabilities.** If the samplers
`draw` and `draw'` give every event at every challenge node the same probability, the bound of `F`
at `stmt` with `draw` gives it with `draw'`, with the same errors. -/
theorem boundedAt_of_prEvent_eq
    (hdraw : ∀ c (event : challengeSpec roles protocol c → Prop),
      Pr{let x ← draw c}[event x] = Pr{let x ← draw' c}[event x])
    {stmt : StmtIn} (h : F.BoundedAt draw ε stmt) : F.BoundedAt draw' ε stmt := by
  have hmap : ∀ c {β : Type} (f : challengeSpec roles protocol c → β) (event : β → Prop),
      Pr{let x ← f <$> draw c}[event x] = Pr{let x ← f <$> draw' c}[event x] := by
    intro c β f event
    rw [prEvent_map, prEvent_map]
    exact hdraw c (fun x => event (f x))
  intro a next pathPrefix hr history
  refine le_of_eq_of_le ?_ (h a next pathPrefix hr history)
  simp only [prefixSampleAt_ofNodes, sampleAt]
  exact (hmap (spineChallenge roles pathPrefix hr) _ _).symm

/-- **A local bound moves between samplers with the same event probabilities**, at every
statement (`boundedAt_of_prEvent_eq`). -/
theorem locallyBounded_of_prEvent_eq
    (hdraw : ∀ c (event : challengeSpec roles protocol c → Prop),
      Pr{let x ← draw c}[event x] = Pr{let x ← draw' c}[event x])
    (h : F.LocallyBounded draw ε) : F.LocallyBounded draw' ε :=
  fun stmt => F.boundedAt_of_prEvent_eq hdraw (h stmt)

end Sampler

/-! ### Bad events of an oracle protocol -/

section Oracle

variable {X : Type} {p : OracleProtocolSpec} {Wit : X → Type} {W : X → OracleTranscript p → Type}
  {rel : (x : X) → Wit x → Prop} {valid : (x : X) → (tr : OracleTranscript p) → W x tr → Prop}

/-- **The bad events of a knowledge state function of an oracle protocol.** At each challenge, the
bad event is the set of bad challenges of `K` at the root of the remaining protocol
(`KnowledgeStateFunction.badChallenge`). Prover moves have no bad event. -/
def badEvents : {p : OracleProtocolSpec} → {Wit : X → Type} →
    {W : X → OracleTranscript p → Type} → {rel : (x : X) → Wit x → Prop} →
    {valid : (x : X) → (tr : OracleTranscript p) → W x tr → Prop} →
    KnowledgeStateFunction oracleRoles p X W Wit rel valid → X → BadEventTree oracleRoles p
  | .pure _, _, _, _, _, _, _ => .done
  | .liftBind (.message _) _, _, _, _, _, K, x =>
    .proverMove rfl fun m => badEvents (K.child m) x
  | .liftBind (.oracle _ _) _, _, _, _, _, K, x =>
    .proverMove rfl fun o => badEvents (K.child o) x
  | .liftBind (.challenge _) _, _, _, _, _, K, x =>
    .challenge rfl (fun r => r ∈ K.badChallenge (.root _) ⟨⟩ x) fun r =>
      badEvents (K.child r) x

/-- **A failed extraction crosses a bad event.** A bad transition of the backward extraction of
`K` along a transcript (`KnowledgeStateFunction.BadChallengeAlong`) is a bad event of
`K.badEvents` on that transcript. -/
theorem badEvents_occurs (K : KnowledgeStateFunction oracleRoles p X W Wit rel valid)
    (x : X) (tr : OracleTranscript p) (w : W x tr) (h : K.BadChallengeAlong x tr w) :
    (K.badEvents x).Occurs tr := by
  induction p generalizing Wit with
  | pure => exact False.elim h
  | liftBind a next ih =>
    obtain ⟨m, tr⟩ := tr
    rcases (K.badChallengeAlong_liftBind x m tr w).mp h with ⟨ho, hb, ha⟩ | ht
    · cases a with
      | challenge => exact Or.inl ⟨_, hb, ha⟩
      | _ => cases ho
    · have h := ih _ (K.child m) tr _ ht
      cases a with
      | challenge => exact Or.inr h
      | _ => exact h

/-- **The local bound of `K` bounds its bad events.** If `K` is bounded at `x` with the draw `draw`
and the errors `e`, the bad events `K.badEvents x` are bounded with the same draw and errors. -/
theorem badEvents_bounded (K : KnowledgeStateFunction oracleRoles p X W Wit rel valid)
    {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    (x : X) (h : K.BoundedAt draw e x) : (K.badEvents x).Bounded draw e := by
  induction p generalizing Wit with
  | pure => trivial
  | liftBind a next ih =>
    have child (m : Move oracleRoles a) :
        ((K.child m).badEvents x).Bounded (drawChild oracleRoles draw m)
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

/-- **Two uniform samplers give every event the same probability.** At every challenge node of
`p`, the draws of two pieces of evidence `u` and `v` that the challenges of `p` are uniform give
every event the same probability. Both draws are uniform (`UniformChallenges.evalDist_draw`). -/
theorem _root_.Interactive.Choreo.UniformChallenges.prEvent_draw_eq
    (u v : UniformChallenges p) (c : ChallengeNode oracleRoles p)
    (event : challengeSpec oracleRoles p c → Prop) :
    Pr{let y ← u.draw c}[event y] = Pr{let y ← v.draw c}[event y] := by
  let : MeasurableSpace (challengeSpec oracleRoles p c) := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    UniformChallenges.evalDist_draw, UniformChallenges.evalDist_draw]

/-- **The bad events are bounded under every uniform sampler.** If `K` is locally bounded with the
uniform sampler `uniformDraw p` and the errors `e`, its bad events at every statement are bounded
with the draw of any evidence `v` that the challenges of `p` are uniform, and the same errors. -/
theorem badEvents_bounded_uniform (K : KnowledgeStateFunction oracleRoles p X W Wit rel valid)
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} [u : HasUniformChallenges p]
    (h : K.LocallyBounded ⟨uniformDraw p⟩ e) (x : X) (v : UniformChallenges p) :
    (K.badEvents x).Bounded ⟨v.draw⟩ e :=
  K.badEvents_bounded x (K.boundedAt_of_prEvent_eq (draw := ⟨uniformDraw p⟩)
    (fun c event => UniformChallenges.prEvent_draw_eq u.uniform v c event) (h x))

/-! ### Bad events on the plain protocol -/

/-- **The bad events of `K` on the plain protocol.** At each challenge of `p.toPlain`, the bad
event is the set of bad challenges of `K` at the root of the remaining oracle protocol. Each former
oracle message is a public message of the plain protocol, whose value selects the restriction of
`K` below it. -/
def plainBadEvents : {p : OracleProtocolSpec} → {Wit : X → Type} →
    {W : X → OracleTranscript p → Type} → {rel : (x : X) → Wit x → Prop} →
    {valid : (x : X) → (tr : OracleTranscript p) → W x tr → Prop} →
    KnowledgeStateFunction oracleRoles p X W Wit rel valid → X →
    BadEventTree plainRoles p.toPlain
  | .pure _, _, _, _, _, _, _ => .done
  | .liftBind (.message _) _, _, _, _, _, K, x =>
    .proverMove rfl fun m => plainBadEvents (K.child m) x
  | .liftBind (.oracle _ _) _, _, _, _, _, K, x =>
    .proverMove rfl fun o => plainBadEvents (K.child o) x
  | .liftBind (.challenge _) _, _, _, _, _, K, x =>
    .challenge rfl (fun r => r ∈ K.badChallenge (.root _) ⟨⟩ x) fun r =>
      plainBadEvents (K.child r) x

/-- **A failed extraction crosses a plain bad event.** A bad transition of the backward extraction
of `K` along the oracle transcript of a plain transcript `tr` is a bad event of `K.plainBadEvents`
on `tr`. -/
theorem plainBadEvents_occurs (K : KnowledgeStateFunction oracleRoles p X W Wit rel valid)
    (x : X) (tr : Transcript p.toPlain) (w : W x (p.ofPlainTranscript tr))
    (h : K.BadChallengeAlong x (p.ofPlainTranscript tr) w) : (K.plainBadEvents x).Occurs tr := by
  induction p generalizing Wit with
  | pure => exact False.elim h
  | liftBind a next ih =>
    cases a with
    | message _ =>
      obtain ⟨m, tr⟩ := tr
      have h' := (K.badChallengeAlong_liftBind x m
        (OracleProtocolSpec.ofPlainTranscript (next m) tr) w).mp h
      exact ih _ (K.child m) tr _ (h'.resolve_left fun h => by cases h.1)
    | oracle _ _ =>
      obtain ⟨m, tr⟩ := tr
      have h' := (K.badChallengeAlong_liftBind x m
        (OracleProtocolSpec.ofPlainTranscript (next ⟨⟩) tr) w).mp h
      exact ih _ (K.child m) tr _ (h'.resolve_left fun h => by cases h.1)
    | challenge _ =>
      obtain ⟨r, tr⟩ := tr
      rcases (K.badChallengeAlong_liftBind x r
          (OracleProtocolSpec.ofPlainTranscript (next ⟨⟩) tr) w).mp h with ⟨_, hn, hy⟩ | h
      · exact Or.inl ⟨_, hn, hy⟩
      · exact Or.inr (ih _ (K.child r) tr _ h)

/-- **The local bound of `K` bounds its plain bad events.** If `K` is bounded at `x` with the draw
`draw` and the errors `ε`, the plain bad events are bounded with the transported draw
`p.plainDrawImpl draw` and the error of the erased node at each plain challenge node. -/
theorem plainBadEvents_bounded (K : KnowledgeStateFunction oracleRoles p X W Wit rel valid)
    (x : X) (draw : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞) (h : K.BoundedAt draw ε x) :
    (K.plainBadEvents x).Bounded (p.plainDrawImpl draw) (fun c => ε c.erase) := by
  induction p generalizing Wit with
  | pure => trivial
  | liftBind a next ih =>
    cases a
    case message =>
      exact fun m => ih _ (K.child m) (drawChild oracleRoles draw m) (errChild oracleRoles ε m)
        (h.child m)
    case oracle =>
      exact fun m => ih _ (K.child m) (drawChild oracleRoles draw m) (errChild oracleRoles ε m)
        (h.child m)
    case challenge =>
      refine ⟨?_, fun r _ =>
        ih _ (K.child r) (drawChild oracleRoles draw r) (errChild oracleRoles ε r) (h.child r)⟩
      have h₀ := h _ _ (.root _) rfl ⟨⟩
      simp only [prefixSampleAt, PrefixDraw.ofNodes] at h₀
      have hid {T : Type} (d : ProbComp T) (q : T → Prop) :
          Pr{let y ← (fun y => y) <$> d}[q y] = Pr{let y ← d}[q y] := by
        rw [prEvent_map]
      refine le_of_eq_of_le ?_ h₀
      exact (hid _ _).symm

end Oracle

/-! ### The plain knowledge state function -/

/-- **The bad-event state function extracts with its leaf map.** Along every transcript, the
backward extraction of `ofBadEvents relIn validOutput bad leaf hterminal` returns `some` of the
leaf map at the output witness. -/
theorem extractAlong_ofBadEvents {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {StmtIn Wit : Type} {protocol : FreeM P Unit}
    {W : StmtIn → Generic.Transcript roles protocol → Type} (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) (w : W stmt tr) :
    (ofBadEvents relIn validOutput bad leaf hterminal).extractAlong stmt tr w =
      some (leaf stmt tr w) := by
  let K := ofBadEvents relIn validOutput bad leaf hterminal
  have aux (t : FreeM P Unit) (path : Cursor.Spine protocol t)
      (hist : PartialTranscriptAt roles path) (rest : Generic.Transcript roles t)
      (w : W stmt (PartialTranscriptAt.completeWith roles path hist rest)) :
      K.extractFrom stmt path hist rest w =
        leaf stmt (PartialTranscriptAt.completeWith roles path hist rest) w := by
    induction t with
    | pure => rfl
    | lift_bind a next ih =>
      obtain ⟨y, rest⟩ := rest
      exact ih _ _ (PartialTranscriptAt.snoc roles path hist y) rest w
  have key : ∀ (tr' : Generic.Transcript roles protocol) (_ : tr' = tr) (w' : W stmt tr'),
      HEq w' w → leaf stmt tr' w' = leaf stmt tr w := by
    rintro _ rfl w' hw
    rw [eq_of_heq hw]
  have e := PartialTranscriptAt.completeWith_root roles tr
  exact congrArg some
    ((aux protocol (.root protocol) ⟨⟩ tr (cast (congrArg (W stmt) e.symm) w)).trans
      (key _ e _ (cast_heq _ _)))

section ToPlain

variable {X Wit : Type} {p : OracleProtocolSpec} {W : X → OracleTranscript p → Type}
  {relIn : X → Wit → Prop} {validOutput : (x : X) → (tr : OracleTranscript p) → W x tr → Prop}
  (K : KnowledgeStateFunction oracleRoles p X W (fun _ => Wit) relIn validOutput)
  (leaf : (x : X) → (tr : OracleTranscript p) → W x tr → Wit)
  (hleaf : ∀ x tr w, K.extractAlong x tr w = some (leaf x tr w))
  (validPlain : (x : X) → (tr : Transcript p.toPlain) → W x (p.ofPlainTranscript tr) → Prop)
  (hvalid : ∀ x tr w, validPlain x tr w → validOutput x (p.ofPlainTranscript tr) w)

/-- **The plain knowledge state function of `K`.** Let the extraction of `K` along every oracle
transcript return `some` of the leaf map `leaf` (`hleaf`), and let every valid plain output be valid
for `K` at the oracle transcript (`hvalid`). The plain state function is the bad-event state
function of `K.plainBadEvents` with the leaf map `leaf` at the oracle transcript. Its extraction is
the extraction of `K` on the oracle transcript (`extractAlong_toPlain`). -/
def toPlain :
    KnowledgeStateFunction plainRoles p.toPlain X (fun x tr => W x (p.ofPlainTranscript tr))
      (fun _ => Wit) relIn validPlain :=
  ofBadEvents relIn validPlain K.plainBadEvents (fun x tr => leaf x (p.ofPlainTranscript tr))
    fun x tr w hv => or_iff_not_imp_left.mpr fun hf =>
      K.plainBadEvents_occurs x tr w (K.extraction_failure_implies_badChallengeAlong x _ w
        (hvalid x tr w hv) fun y hy => by
          rw [hleaf] at hy
          cases hy
          exact hf)

/-- **The plain state function extracts as `K` does** on the oracle transcript of the plain
transcript. -/
theorem extractAlong_toPlain (x : X) (tr : Transcript p.toPlain)
    (w : W x (p.ofPlainTranscript tr)) :
    (K.toPlain leaf hleaf validPlain hvalid).extractAlong x tr w =
      K.extractAlong x (p.ofPlainTranscript tr) w := by
  unfold KnowledgeStateFunction.toPlain
  rw [extractAlong_ofBadEvents]
  exact (hleaf x _ w).symm

/-- **The plain state function is locally bounded.** If `K` is locally bounded with the draw `draw`
and the errors `ε`, the plain state function is locally bounded with the transported draw
`p.plainDrawImpl draw` and the error of the erased node at each plain challenge node. -/
theorem locallyBounded_toPlain {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞} (h : K.LocallyBounded draw ε) :
    (K.toPlain leaf hleaf validPlain hvalid).LocallyBounded (p.plainDrawImpl draw)
      (fun c => ε c.erase) :=
  locallyBounded_ofBadEvents relIn validPlain K.plainBadEvents _
    (fun x => K.plainBadEvents_bounded x draw ε (h x)) _

end ToPlain

end KnowledgeStateFunction

end Interactive
