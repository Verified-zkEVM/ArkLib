/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Compiler
public import ArkLib.Interactive.BCS.General.Prover

/-!
# BCS with functional commitments as a special case of general BCS

`ArkLib.Interactive.BCS.Compiler` commits to every oracle message with a functional commitment and
compiles an oracle protocol to a plain protocol (`BCS.protocol`). This file proves that it is the
special case of the general compiler in which the commit plan commits to every oracle message with
`InteractiveCommitment.ofFunctionalCommitment` and the opening phase is the sequential one. The
compiled protocols, verifiers and honest provers agree.

## Main definitions

* `CommitPlan.ofSchemes`: the commit plan that commits to every oracle message with the functional
  commitment that `BCS.Schemes` assigns to it.

## Main statements

* `protocolWith_ofSchemes_eq_toOracle_protocol`: the two compiled protocols are equal, when the
  plain one is read as an oracle protocol without oracle messages.
* `toPlain_protocolWith_ofSchemes_eq_protocol`: the same as an equality of plain protocols.
* `verifier_ofSchemes_toPlain_verify`: on every transcript, the general compiled verifier makes the
  decision of `BCS.verifier`, with the same ambient queries in the same order.
* `protocol_verifier_ofSchemes_eq`: the protocol together with the verifier is equal to
  `BCS.protocol` together with `BCS.verifier`.
* `compile_ofSchemes_prover_heq`: the general compiled prover is the prover of `BCS.compile`.

## Implementation notes

The general compiler returns an `OracleProtocolSpec` and `BCS.protocol` returns a `ProtocolSpec`.
The first theorem compares them through `ProtocolSpec.toOracle`, which states in addition that the
general protocol has no oracle message in this case. `OracleProtocolSpec.toPlain` in the second
theorem would also turn an oracle message into a public one.

The two claims messages have equal types (`claims_ofSchemes_eq`), but the types are equal only by
recursion on the source protocol. The lemmas about openings therefore relate claims by `HEq`.

The two verifiers decide on transcripts of different types. `verifier_ofSchemes_toPlain_verify`
transports the transcript along the protocol equality. `protocol_verifier_ofSchemes_eq` states an
equality of pairs of a protocol and a verifier, without a cast. Rewriting with it turns a property
of `BCS.verifier`, stated for an arbitrary protocol and verifier, into a property of the general
compiled verifier. Its statement drops the output data, which are trivial because the source
reduction has no output oracles.

The strategy types of the two provers also differ, and `compile_ofSchemes_prover_heq` relates the
provers by `HEq` at every input.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- Reading plain protocols as oracle protocols commutes with running one after the other. -/
theorem ProtocolSpec.toOracle_append (q₂ : ProtocolSpec) : (q₁ : ProtocolSpec) →
    toOracle (q₁.append fun _ => q₂) = q₁.toOracle.append fun _ => q₂.toOracle
  | .pure _ => rfl
  | .liftBind (.message X) next =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message X))
      (funext fun x => toOracle_append q₂ (next x))
  | .liftBind (.challenge C) next =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.challenge C))
      (funext fun _ => toOracle_append q₂ (next ⟨⟩))

namespace BCS.General

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- The commit plan that commits to every oracle message with the functional commitment, the public
parameters and the query comparison that `s` assigns to it. -/
@[implicit_reducible]
def CommitPlan.ofSchemes : {p : OracleProtocolSpec} → BCS.Schemes ambient p → CommitPlan ambient p
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, s => fun x => ofSchemes (p := next x) (s x)
  | .liftBind (.challenge _) next, s => ofSchemes (p := next ()) s
  | .liftBind (.oracle _ _) next, s =>
    (.commit (.ofFunctionalCommitment s.1.fc s.1.pp) s.1.eqQ, ofSchemes (p := next ()) s.2)

/-- The claims for the commit plan `CommitPlan.ofSchemes s` are the claims for `s`. -/
theorem claims_ofSchemes_eq : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (r : Path p) → Claims (CommitPlan.ofSchemes s) r = BCS.Claims s r
  | .pure _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩ => claims_ofSchemes_eq (p := next x) (s x) r
  | .liftBind (.challenge _) next, s, ⟨_, r⟩ => claims_ofSchemes_eq (p := next ()) s r
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩ =>
    congrArg (BCS.Claim I × ·) (claims_ofSchemes_eq (p := next ()) s.2 r)

/-- Pairs that are equal up to an equality of the second types have equal components. -/
private theorem fst_eq_and_snd_heq {A B B' : Type} (types : B = B') {c : A × B} {c' : A × B'}
    (h : HEq c c') : c.1 = c'.1 ∧ HEq c.2 c'.2 := by
  subst types
  cases h
  exact ⟨rfl, HEq.rfl⟩

/-- Two protocols that start with a public message are equal if the message types are equal and the
protocols agree after equal messages. -/
private theorem message_congr {A A' : Type} (types : A = A') {k : A → OracleProtocolSpec}
    {k' : A' → OracleProtocolSpec} (h : ∀ x x', HEq x x' → k x = k' x') :
    OracleProtocolSpec.message A k = OracleProtocolSpec.message A' k' := by
  subst types
  exact congrArg (OracleProtocolSpec.message A) (funext fun x => h x x HEq.rfl)

/-- On equal claims, the sequential openings for `CommitPlan.ofSchemes s` are the openings for
`s`. -/
theorem sequentialOpenings_ofSchemes_eq : {p : OracleProtocolSpec} →
    (s : BCS.Schemes ambient p) → (r : Path p) →
    (commitments : Commitments (CommitPlan.ofSchemes s) r) →
    (c : Claims (CommitPlan.ofSchemes s) r) → (c' : BCS.Claims s r) → HEq c c' →
    sequentialOpenings (CommitPlan.ofSchemes s) r commitments c = (BCS.openings s r c').toOracle
  | .pure _, _, _, _, _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, c, c', h =>
    sequentialOpenings_ofSchemes_eq (p := next x) (s x) r commitments c c' h
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, c, c', h =>
    sequentialOpenings_ofSchemes_eq (p := next ()) s r commitments c c' h
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩, commitments, c, c', h => by
    obtain ⟨first, rest⟩ :=
      fst_eq_and_snd_heq (A := BCS.Claim I) (claims_ofSchemes_eq (p := next ()) s.2 r) h
    refine Eq.trans ?_ (ProtocolSpec.toOracle_append _ _).symm
    refine congrArg₂ (fun (q₁ q₂ : OracleProtocolSpec) => q₁.append fun _ => q₂) ?_
      (sequentialOpenings_ofSchemes_eq (p := next ()) s.2 r commitments.2 c.2 c'.2 rest)
    exact congrArg
      (fun claim : BCS.Claim I => (s.1.fc.sequentialBatch.openProtocolSpec claim.1).toOracle) first

/-- If the continuations agree, the commit phases for `CommitPlan.ofSchemes s` are the commit phase
of `BCS.commitPhase` for `s`. -/
theorem commitPhase_ofSchemes_eq : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (k : (r : Path p) → Commitments (CommitPlan.ofSchemes s) r → OracleProtocolSpec) →
    (k' : Path p → ProtocolSpec) → (∀ r commitments, k r commitments = (k' r).toOracle) →
    commitPhase (CommitPlan.ofSchemes s) k = (BCS.commitPhase s k').toOracle
  | .pure _, _, _, _, h => h _ _
  | .liftBind (.message X) next, s, k, k', h =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message X)) (funext fun x =>
      commitPhase_ofSchemes_eq (p := next x) (s x) (fun r commitments => k ⟨x, r⟩ commitments)
        (fun r => k' ⟨x, r⟩) fun r commitments => h ⟨x, r⟩ commitments)
  | .liftBind (.challenge C) next, s, k, k', h =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.challenge C)) (funext fun _ =>
      commitPhase_ofSchemes_eq (p := next ()) s (fun r commitments => k ⟨(), r⟩ commitments)
        (fun r => k' ⟨(), r⟩) fun r commitments => h ⟨(), r⟩ commitments)
  | .liftBind (.oracle _ _) next, s, k, k', h =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message s.1.fc.Cm)) (funext fun cm =>
      commitPhase_ofSchemes_eq (p := next ()) s.2
        (fun r commitments => k ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments))
        (fun r => k' ⟨(), r⟩) fun r commitments => h ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments))

/-- BCS with functional commitments is a special case of general BCS. If the commit plan commits to
every oracle message with its functional commitment and the openings run one after the other, the
general compiled protocol is `BCS.protocol s`. In particular it has no oracle message. -/
theorem protocolWith_ofSchemes_eq_toOracle_protocol {p : OracleProtocolSpec}
    (s : BCS.Schemes ambient p) :
    protocolWith (CommitPlan.ofSchemes s) (sequentialOpeningPhase _) =
      (BCS.protocol s).toOracle :=
  commitPhase_ofSchemes_eq s _ _ fun r commitments =>
    message_congr (claims_ofSchemes_eq s r) fun c c' h =>
      sequentialOpenings_ofSchemes_eq s r commitments c c' h

/-- BCS with functional commitments is a special case of general BCS, as an equality of plain
protocols. -/
theorem toPlain_protocolWith_ofSchemes_eq_protocol {p : OracleProtocolSpec}
    (s : BCS.Schemes ambient p) :
    (protocolWith (CommitPlan.ofSchemes s) (sequentialOpeningPhase _)).toPlain =
      BCS.protocol s := by
  rw [protocolWith_ofSchemes_eq_toOracle_protocol, ProtocolSpec.toPlain_toOracle]

/-! ### The compiled verifier -/

/-- Read a view of an oracle protocol as a transcript of an equal plain protocol. -/
private def readPlain {p : OracleProtocolSpec} {q : ProtocolSpec} (h : p = q.toOracle)
    (v : ViewTranscript p) : Transcript q :=
  q.ofViewTranscript (cast (congrArg ViewTranscript h) v)

private theorem cast_message_transcript {X : Type} {f g : X → ProtocolSpec} (h : f = g)
    (types : Transcript (.message X f) = Transcript (.message X g)) (x : X)
    (rest : Transcript (f x)) :
    cast types ⟨x, rest⟩ =
      (⟨x, cast (congrArg (fun k : X → ProtocolSpec => Transcript (k x)) h) rest⟩ :
        Transcript (.message X g)) := by
  subst h
  rfl

private theorem cast_challenge_transcript {C : Type} {f g : Unit → ProtocolSpec} (h : f = g)
    (types : Transcript (.liftBind (.challenge C) f) = Transcript (.liftBind (.challenge C) g))
    (c : C) (rest : Transcript (f ())) :
    cast types ⟨c, rest⟩ =
      (⟨c, cast (congrArg (fun k : Unit → ProtocolSpec => Transcript (k ())) h) rest⟩ :
        Transcript (.liftBind (.challenge C) g)) := by
  subst h
  rfl

private theorem ofViewTranscript_toView : (q : ProtocolSpec) →
    (types : Transcript q.toOracle.toPlain = Transcript q) → (tr : Transcript q.toOracle.toPlain) →
    cast types tr = q.ofViewTranscript (toView _ (q.toOracle.ofPlainTranscript tr))
  | .pure _, _, _ => rfl
  | .liftBind (.message _) next, types, ⟨x, tr⟩ =>
    (cast_message_transcript (funext fun x => ProtocolSpec.toPlain_toOracle (next x)) types x
      tr).trans (congrArg (Sigma.mk x) (ofViewTranscript_toView (next x) _ tr))
  | .liftBind (.challenge _) next, types, ⟨c, tr⟩ =>
    (cast_challenge_transcript (funext fun _ => ProtocolSpec.toPlain_toOracle (next ())) types c
      tr).trans (congrArg (Sigma.mk c) (ofViewTranscript_toView (next ()) _ tr))

private theorem cast_eq_readPlain {p : OracleProtocolSpec} {q : ProtocolSpec} (h : p = q.toOracle)
    (types : Transcript p.toPlain = Transcript q) (tr : Transcript p.toPlain) :
    cast types tr = readPlain h (toView p (p.ofPlainTranscript tr)) := by
  subst h
  exact ofViewTranscript_toView q types tr

private theorem readPlain_message {X : Type} {f : X → OracleProtocolSpec} {g : X → ProtocolSpec}
    (next : ∀ x, f x = (g x).toOracle) (h : OracleProtocolSpec.message X f =
      (ProtocolSpec.message X g).toOracle) (x : X) (rest : ViewTranscript (f x)) :
    readPlain h ⟨x, rest⟩ = (⟨x, readPlain (next x) rest⟩ : Transcript (.message X g)) := by
  obtain rfl : f = fun x => (g x).toOracle := funext next
  rfl

private theorem readPlain_challenge {C : Type} {f : Unit → OracleProtocolSpec}
    {g : Unit → ProtocolSpec} (next : ∀ u, f u = (g u).toOracle)
    (h : (.liftBind (.challenge C) f : OracleProtocolSpec) =
      ProtocolSpec.toOracle (.liftBind (.challenge C) g)) (c : C) (rest : ViewTranscript (f ())) :
    readPlain h ⟨c, rest⟩ =
      (⟨c, readPlain (next ()) rest⟩ : Transcript (.liftBind (.challenge C) g)) := by
  obtain rfl : f = fun u => (g u).toOracle := funext next
  rfl

private theorem readPlain_message_of_heq {A A' : Type} (types : A = A')
    {f : A → OracleProtocolSpec} {g : A' → ProtocolSpec}
    (next : ∀ a a', HEq a a' → f a = (g a').toOracle)
    (h : OracleProtocolSpec.message A f = (ProtocolSpec.message A' g).toOracle)
    {a : A} {a' : A'} (values : HEq a a') (rest : ViewTranscript (f a)) :
    readPlain h ⟨a, rest⟩ =
      (⟨a', readPlain (next a a' values) rest⟩ : Transcript (.message A' g)) := by
  subst types
  cases values
  exact readPlain_message (fun a => next a a HEq.rfl) h a rest

private theorem split_readPlain {q₂' : OracleProtocolSpec} {q₂ : ProtocolSpec}
    (second : q₂' = q₂.toOracle) : (q₁ : ProtocolSpec) →
    (h : q₁.toOracle.append (fun _ => q₂') = ProtocolSpec.toOracle (q₁.append fun _ => q₂)) →
    (v : ViewTranscript (q₁.toOracle.append fun _ => q₂')) →
    Generic.Transcript.split q₁ (fun _ => q₂) (readPlain h v) =
      ⟨q₁.ofViewTranscript (Generic.Transcript.split q₁.toOracle (fun _ => q₂') v).1,
        readPlain second (Generic.Transcript.split q₁.toOracle (fun _ => q₂') v).2⟩
  | .pure _, _, _ => rfl
  | .liftBind (.message _) next, h, ⟨x, v⟩ => by
    have tail (x) : (ProtocolSpec.toOracle (next x)).append (fun _ => q₂') =
        ProtocolSpec.toOracle ((next x).append fun _ => q₂) := by
      rw [ProtocolSpec.toOracle_append, second]
    refine (congrArg (Generic.Transcript.split (ProtocolSpec.message _ next) fun _ => q₂)
      (readPlain_message (g := fun x => (next x).append fun _ => q₂) tail h x v)).trans ?_
    exact congrArg (fun z : (_ : Transcript (next x)) × Transcript q₂ =>
      (⟨⟨x, z.1⟩, z.2⟩ : (_ : Transcript (.liftBind (.message _) next)) × Transcript q₂))
        (split_readPlain second (next x) (tail x) v)
  | .liftBind (.challenge _) next, h, ⟨c, v⟩ => by
    have tail (u) : (ProtocolSpec.toOracle (next u)).append (fun _ => q₂') =
        ProtocolSpec.toOracle ((next u).append fun _ => q₂) := by
      rw [ProtocolSpec.toOracle_append, second]
    refine (congrArg (Generic.Transcript.split
      (.liftBind (.challenge _) next : ProtocolSpec) fun _ => q₂)
      (readPlain_challenge (g := fun u => (next u).append fun _ => q₂) tail h c v)).trans ?_
    exact congrArg (fun z : (_ : Transcript (next ())) × Transcript q₂ =>
      (⟨⟨c, z.1⟩, z.2⟩ : (_ : Transcript (.liftBind (.challenge _) next)) × Transcript q₂))
        (split_readPlain second (next ()) (tail ()) v)

/-- The claims for `CommitPlan.ofSchemes s` as claims for `s`. -/
private def schemeClaims : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) → (r : Path p) →
    Claims (CommitPlan.ofSchemes s) r → BCS.Claims s r
  | .pure _, _, _, _ => ()
  | .liftBind (.message _) next, s, ⟨x, r⟩, c => schemeClaims (p := next x) (s x) r c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c => schemeClaims (p := next ()) s r c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c => (c.1, schemeClaims (p := next ()) s.2 r c.2)

private theorem prod_heq {A B B' : Type} (types : B = B') (a : A) {b : B} {b' : B'}
    (h : HEq b b') : HEq (a, b) (a, b') := by
  subst types
  cases h
  rfl

private theorem heq_schemeClaims : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (r : Path p) → (c : Claims (CommitPlan.ofSchemes s) r) → HEq c (schemeClaims s r c)
  | .pure _, _, _, _ => HEq.rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, c => heq_schemeClaims (p := next x) (s x) r c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c => heq_schemeClaims (p := next ()) s r c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c =>
    prod_heq (claims_ofSchemes_eq (p := next ()) s.2 r) c.1
      (heq_schemeClaims (p := next ()) s.2 r c.2)

/-- The commitments in the views of the commit phases for `CommitPlan.ofSchemes s`. -/
private def schemeCommitments : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (r : Path p) → CommitmentViews (CommitPlan.ofSchemes s) r → BCS.Commitments s r
  | .pure _, _, _, _ => ()
  | .liftBind (.message _) next, s, ⟨x, r⟩, views => schemeCommitments (p := next x) (s x) r views
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, views => schemeCommitments (p := next ()) s r views
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, views =>
    (views.1.1, schemeCommitments (p := next ()) s.2 r views.2)

private theorem claimedAnswersWith_ofSchemes : {p : OracleProtocolSpec} →
    (s : BCS.Schemes ambient p) → (r : Path p) →
    (commitments : Commitments (CommitPlan.ofSchemes s) r) →
    (oracles : (commitmentOracles (CommitPlan.ofSchemes s) r commitments).Data) →
    (c : Claims (CommitPlan.ofSchemes s) r) →
    claimedAnswersWith (CommitPlan.ofSchemes s) r commitments oracles c =
      BCS.answers s r (schemeClaims s r c)
  | .pure _, _, _, _, _, _ => QueryImpl.ext fun q => nomatch q
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, oracles, c =>
    claimedAnswersWith_ofSchemes (p := next x) (s x) r commitments oracles c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, oracles, c =>
    claimedAnswersWith_ofSchemes (p := next ()) s r commitments oracles c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, commitments, oracles, c =>
    QueryImpl.ext fun
      | .inl q => claimedAnswersWith_oracle_inl (p := next ()) (CommitPlan.ofSchemes s) r
          commitments oracles c q
      | .inr q => (claimedAnswersWith_oracle_inr (p := next ()) (CommitPlan.ofSchemes s) r
          commitments oracles c q).trans (congrArg (fun f => f q)
            (claimedAnswersWith_ofSchemes (p := next ()) s.2 r commitments.2 oracles.2 c.2))

private theorem exactDomains_ofSchemes : {p : OracleProtocolSpec} →
    (s : BCS.Schemes ambient p) → (r : Path p) → (c : Claims (CommitPlan.ofSchemes s) r) →
    (queries : List (oracleMessageBundle p r).Query) →
    exactDomains (CommitPlan.ofSchemes s) r c queries =
      BCS.exactDomains s r (schemeClaims s r c) queries
  | .pure _, _, _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, c, queries =>
    exactDomains_ofSchemes (p := next x) (s x) r c queries
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c, queries =>
    exactDomains_ofSchemes (p := next ()) s r c queries
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c, _ =>
    congrArg (_ && ·) (exactDomains_ofSchemes (p := next ()) s.2 r c.2 _)

private theorem sequentialOpenVerifier_ofSchemes : {p : OracleProtocolSpec} →
    (s : BCS.Schemes ambient p) → (r : Path p) →
    (views : CommitmentViews (CommitPlan.ofSchemes s) r) →
    (c : Claims (CommitPlan.ofSchemes s) r) →
    (h : sequentialOpenings (CommitPlan.ofSchemes s) r views.toCommitments c =
      (BCS.openings s r (schemeClaims s r c)).toOracle) →
    (v : ViewTranscript (sequentialOpenings (CommitPlan.ofSchemes s) r views.toCommitments c)) →
    (data : (pathBundle (commitmentOracles (CommitPlan.ofSchemes s) r views.toCommitments)
      (sequentialOpenings (CommitPlan.ofSchemes s) r views.toCommitments c) v.path).Data) →
    (sequentialOpenVerifier (CommitPlan.ofSchemes s) r views c).verifyWith ⟨⟩ v data =
      (BCS.openVerifier s r (schemeClaims s r c) (schemeCommitments s r views)).verify ⟨⟩
        (readPlain h v)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, views, c, h, v, data =>
    sequentialOpenVerifier_ofSchemes (p := next x) (s x) r views c h v data
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, views, c, h, v, data =>
    sequentialOpenVerifier_ofSchemes (p := next ()) s r views c h v data
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, views, c, h, v, data => by
    have rest := sequentialOpenings_ofSchemes_eq (p := next ()) s.2 r
      (CommitmentViews.toCommitments (p := next ()) views.2) c.2 _
      (heq_schemeClaims (p := next ()) s.2 r c.2)
    have parts := split_readPlain rest (s.1.fc.sequentialBatch.openProtocolSpec c.1.1) h v
    refine (AmbientOracleVerifier.append_verifyWith _ _ _ _ v data).trans ?_
    refine Eq.trans ?_ (congrArg (fun z : (_ : Transcript _) × Transcript _ => do
      let mid ← (s.1.fc.sequentialBatch.verifier c.1.1).verify (s.1.pp, views.1.1, c.1.2) z.1
      (BCS.openVerifier (p := next ()) s.2 r (schemeClaims (p := next ()) s.2 r c.2)
        (schemeCommitments (p := next ()) s.2 r views.2)).verify mid z.2) parts).symm
    refine congrArg₂ (· >>= ·) ?_ (funext fun _ =>
      sequentialOpenVerifier_ofSchemes (p := next ()) s.2 r views.2 c.2 rest _ _)
    exact (AmbientOracleVerifier.passThrough_verifyWith _ _ _ _ _).trans
      (AmbientOracleVerifier.ofVerifier_verifyWith _ _ _ _)

private theorem parse_ofSchemes : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (k : (r : Path p) → Commitments (CommitPlan.ofSchemes s) r → OracleProtocolSpec) →
    (k' : Path p → ProtocolSpec) → (next : ∀ r commitments, k r commitments = (k' r).toOracle) →
    (h : commitPhase (CommitPlan.ofSchemes s) k = (BCS.commitPhase s k').toOracle) →
    (v : ViewTranscript (commitPhase (CommitPlan.ofSchemes s) k)) →
    let parts := parse (CommitPlan.ofSchemes s) k v
    BCS.parse s k' (readPlain h v) =
      ⟨parts.1, schemeCommitments s _ parts.2.1, readPlain (next _ _) parts.2.2⟩
  | .pure _, _, _, _, _, _, _ => rfl
  | .liftBind (.message _) rest, s, k, k', next, h, ⟨x, v⟩ => by
    have tail (x) := commitPhase_ofSchemes_eq (p := rest x) (s x)
      (fun r commitments => k ⟨x, r⟩ commitments) (fun r => k' ⟨x, r⟩)
      fun r commitments => next ⟨x, r⟩ commitments
    refine (congrArg (BCS.parse s k') (readPlain_message tail h x v)).trans ?_
    exact congrArg (fun z : (v : ViewTranscript (rest x)) × BCS.Commitments (s x) v.path ×
        Transcript (k' ⟨x, v.path⟩) =>
      (⟨⟨x, z.1⟩, z.2.1, z.2.2⟩ : (v : ViewTranscript (.liftBind (.message _) rest)) ×
        BCS.Commitments (p := .liftBind (.message _) rest) s v.path × Transcript (k' v.path)))
      (parse_ofSchemes (p := rest x) (s x) _ _ (fun r commitments => next ⟨x, r⟩ commitments)
        (tail x) v)
  | .liftBind (.challenge _) rest, s, k, k', next, h, ⟨c, v⟩ => by
    have tail (_ : Unit) := commitPhase_ofSchemes_eq (p := rest ()) s
      (fun r commitments => k ⟨(), r⟩ commitments) (fun r => k' ⟨(), r⟩)
      fun r commitments => next ⟨(), r⟩ commitments
    refine (congrArg (BCS.parse s k') (readPlain_challenge tail h c v)).trans ?_
    exact congrArg (fun z : (v : ViewTranscript (rest ())) × BCS.Commitments (p := rest ()) s v.path
        × Transcript (k' ⟨(), v.path⟩) =>
      (⟨⟨c, z.1⟩, z.2.1, z.2.2⟩ : (v : ViewTranscript (.liftBind (.challenge _) rest)) ×
        BCS.Commitments (p := .liftBind (.challenge _) rest) s v.path × Transcript (k' v.path)))
      (parse_ofSchemes (p := rest ()) s _ _ (fun r commitments => next ⟨(), r⟩ commitments)
        (tail ()) v)
  | .liftBind (.oracle _ _) rest, s, k, k', next, h, ⟨cm, v⟩ => by
    have tail (cm : s.1.fc.Cm) := commitPhase_ofSchemes_eq (p := rest ()) s.2
      (fun r commitments => k ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments)) (fun r => k' ⟨(), r⟩)
      fun r commitments => next ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments)
    refine (congrArg (BCS.parse s k') (readPlain_message tail h cm v)).trans ?_
    exact congrArg (fun z : (v : ViewTranscript (rest ())) × BCS.Commitments (p := rest ()) s.2
        v.path × Transcript (k' ⟨(), v.path⟩) =>
      (⟨⟨(), z.1⟩, (cm, z.2.1), z.2.2⟩ : (v : ViewTranscript (.liftBind (.oracle _ _) rest)) ×
        BCS.Commitments (p := .liftBind (.oracle _ _) rest) s v.path × Transcript (k' v.path)))
      (parse_ofSchemes (p := rest ()) s.2 _ _
        (fun r commitments => next ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments)) (tail cm) v)

variable {p : OracleProtocolSpec} {S T : Type} {B : OracleBundle}

private theorem verifier_ofSchemes_verifyWith (s : BCS.Schemes ambient p)
    (V : OracleVerifier p S T B .empty) (stmt : S) (data : B.Data)
    (v : ViewTranscript (protocolWith (CommitPlan.ofSchemes s) (sequentialOpeningPhase _)))
    (messages : (oracleMessageBundle _ v.path).Data) :
    (verifier (CommitPlan.ofSchemes s) (sequentialOpeningPhase _) V).verifyWith stmt v
      (data, messages) = (BCS.verifier s V).verify (stmt, data)
        (readPlain (protocolWith_ofSchemes_eq_toOracle_protocol s) v) := by
  let phase := sequentialOpeningPhase (CommitPlan.ofSchemes s)
  let parsed := parseView (CommitPlan.ofSchemes s) phase v
  let c := schemeClaims s parsed.source.path parsed.claims
  have openings := sequentialOpenings_ofSchemes_eq s parsed.source.path
    parsed.commitmentViews.toCommitments parsed.claims c (heq_schemeClaims s _ _)
  have parts : BCS.parse s (BCS.openingPhase s) (readPlain
      (q := BCS.commitPhase s (BCS.openingPhase s))
        (protocolWith_ofSchemes_eq_toOracle_protocol s) v) =
        ⟨parsed.source, schemeCommitments s _ parsed.commitmentViews,
          ⟨c, readPlain openings parsed.opening⟩⟩ := by
    refine (parse_ofSchemes s (claimsThenOpening _ phase) (BCS.openingPhase s)
      (fun r commitments => message_congr (claims_ofSchemes_eq s r) fun c c' h =>
        sequentialOpenings_ofSchemes_eq s r commitments c c' h) _ v).trans ?_
    exact congrArg (fun z : Transcript (BCS.openingPhase s parsed.source.path) =>
      (⟨parsed.source, schemeCommitments s _ parsed.commitmentViews, z⟩ :
        (v : ViewTranscript p) × BCS.Commitments s v.path ×
          Transcript (BCS.openingPhase s v.path)))
      (readPlain_message_of_heq (claims_ofSchemes_eq s _)
        (fun c c' h => sequentialOpenings_ofSchemes_eq s _ _ c c' h) _ (heq_schemeClaims s _ _)
          parsed.opening)
  have replayed (oracles) :
      (simulateQ ((B.sum (commitmentOracles _ parsed.source.path
        parsed.commitmentViews.toCommitments)).answer (data, oracles))
        (checkedReplay (CommitPlan.ofSchemes s) V stmt parsed.source
          parsed.commitmentViews.toCommitments parsed.claims).run : Id (Option T)) =
        BCS.replay s V (stmt, data) parsed.source c := by
    rw [simulateQ_checkedReplay, claimedAnswersWith_ofSchemes,
      funext (exactDomains_ofSchemes s parsed.source.path parsed.claims)]
    rfl
  refine (verifier_verifyWith _ phase V stmt v (data, messages)).trans ?_
  let decide : (v : ViewTranscript p) × BCS.Commitments s v.path ×
      Transcript (BCS.openingPhase s v.path) → OracleComp ambient (Option T) :=
    fun ⟨v, commitments, c, proof⟩ =>
      match BCS.replay s V (stmt, data) v c with
      | none => pure none
      | some out => do
        let accepted ← ((BCS.openVerifier s v.path c commitments).verify ⟨⟩ proof).run
        return accepted.map fun _ => out
  refine Eq.trans (congrArg OptionT.mk ?_) (congrArg (fun z => OptionT.mk (decide z)) parts).symm
  refine (congrArg (fun verdict : Option T => match verdict with
    | none => pure none
    | some out => Option.map (fun _ => out) <$> ((phase.verifier parsed.source.path
        parsed.commitmentViews parsed.claims).verifyWith ⟨⟩ parsed.opening
          ((openingRoute _ phase B v).f (data, messages))).run) (replayed _)).trans ?_
  dsimp only [decide]
  cases BCS.replay s V (stmt, data) parsed.source c with
  | none => rfl
  | some out =>
    dsimp only
    rw [map_eq_pure_bind]
    exact congrArg (fun program => OptionT.run program >>= fun accepted =>
      pure (accepted.map fun _ => out)) (sequentialOpenVerifier_ofSchemes s parsed.source.path
        parsed.commitmentViews parsed.claims openings parsed.opening _)

/-- **Agreement with BCS for functional commitments.** If the commit plan commits to every oracle
message with its functional commitment and the openings run one after the other, the compiled
verifier makes the same decision as `BCS.verifier`, with the same ambient queries in the same order.
This holds on every transcript, also if the prover is dishonest.

The transcript `tr` belongs to the general compiled protocol, read as a plain protocol. The equality
`toPlain_protocolWith_ofSchemes_eq_protocol` turns it into a transcript of `BCS.protocol s`. An
output of `AmbientOracleVerifier.toPlain` also contains the data of the output oracles, which is
trivial here. -/
theorem verifier_ofSchemes_toPlain_verify (s : BCS.Schemes ambient p)
    (V : OracleVerifier p S T B .empty) (input : S × B.Data)
    (tr : Transcript
      (protocolWith (CommitPlan.ofSchemes s) (sequentialOpeningPhase _)).toPlain) :
    (verifier (CommitPlan.ofSchemes s) (sequentialOpeningPhase _) V).toPlain.verify input tr =
      (fun out => (out, ())) <$> (BCS.verifier s V).verify input
        (cast (congrArg Transcript (toPlain_protocolWith_ofSchemes_eq_protocol s)) tr) := by
  refine congrArg ((fun out => (out, ())) <$> ·) ?_
  rw [cast_eq_readPlain (protocolWith_ofSchemes_eq_toOracle_protocol s)]
  exact verifier_ofSchemes_verifyWith s V input.1 input.2 _ _

/-- Verifiers of equal protocols are equal as pairs of a protocol and a verifier if they make the
same decision on every transcript. -/
private theorem sigma_verifier_eq {q q' : ProtocolSpec} {A : Type} (h : q = q')
    {V : Verifier ambient q A T} {V' : Verifier ambient q' A T}
    (decisions : ∀ input tr, V.verify input tr =
      V'.verify input (cast (congrArg Transcript h) tr)) :
    (⟨q, V⟩ : (q : ProtocolSpec) × Verifier ambient q A T) = ⟨q', V'⟩ := by
  subst h
  exact congrArg (Sigma.mk q) (congrArg Verifier.mk (funext₂ decisions))

/-- **BCS for functional commitments is a special case of general BCS.** As pairs of a plain
protocol and a verifier for it, the compiled protocol with its verifier and `BCS.protocol s` with
`BCS.verifier s V` are equal.

The two verifiers have types that differ by the protocol equality, and this pair form avoids a cast.
A theorem about `BCS.verifier s V` is a property of the pair on the right, so rewriting with this
equality gives the same property of the general compiled verifier, for example a soundness bound. -/
theorem protocol_verifier_ofSchemes_eq (s : BCS.Schemes ambient p)
    (V : OracleVerifier p S T B .empty) :
    (⟨(protocolWith (CommitPlan.ofSchemes s) (sequentialOpeningPhase _)).toPlain,
      ⟨fun input tr => Prod.fst <$>
        (verifier (CommitPlan.ofSchemes s) (sequentialOpeningPhase _) V).toPlain.verify input tr⟩⟩ :
        (q : ProtocolSpec) × Verifier ambient q (S × B.Data) T) =
      ⟨BCS.protocol s, BCS.verifier s V⟩ :=
  sigma_verifier_eq (toPlain_protocolWith_ofSchemes_eq_protocol s) fun input tr => by
    dsimp only
    rw [verifier_ofSchemes_toPlain_verify, Functor.map_map]
    exact id_map _

/-! ### The compiled prover -/

section Prover

variable {κ : Type} {spec : OracleSpec.{0, 0} κ} {α D D' : Type}

/-- A prover of `.message X f` that samples its message and the rest of its strategy. -/
private theorem heq_message_step {X X' : Type} (types : X = X') {f : X → OracleProtocolSpec}
    {g : X' → ProtocolSpec} (next : ∀ x x', HEq x x' → f x = (g x').toOracle)
    (m : OracleComp spec α) {x : α → X} {x' : α → X'} (sent : ∀ z, HEq (x z) (x' z))
    {u : ∀ z, OracleProverStrategy spec (f (x z)) fun _ => D}
    {v : ∀ z, ProverStrategy spec (g (x' z)) fun _ => D}
    (rest : ∀ z, HEq (u z) (ProverStrategy.toOracle _ (v z))) :
    HEq (show OracleProverStrategy spec (.message X f) fun _ => D from
        m >>= fun z => pure ⟨x z, u z⟩)
      (ProverStrategy.toOracle (.message X' g) (m >>= fun z => pure ⟨x' z, v z⟩)) := by
  subst types
  obtain rfl : f = fun x => (g x).toOracle := funext fun x => next x x HEq.rfl
  obtain rfl : x = x' := funext fun z => eq_of_heq (sent z)
  obtain rfl : u = fun z => ProverStrategy.toOracle _ (v z) := funext fun z => eq_of_heq (rest z)
  refine heq_of_eq (Eq.symm ?_)
  refine (bind_assoc _ _ _).trans (bind_congr fun z => ?_)
  exact LawfulMonad.pure_bind _ _

private theorem heq_challenge_step {C : Type} {f : Unit → OracleProtocolSpec}
    {g : Unit → ProtocolSpec} (next : ∀ u, f u = (g u).toOracle) (m : OracleComp spec α)
    {u : α → C → OracleProverStrategy spec (f ()) fun _ => D}
    {v : α → C → ProverStrategy spec (g ()) fun _ => D}
    (rest : ∀ z c, HEq (u z c) (ProverStrategy.toOracle _ (v z c))) :
    HEq (show OracleProverStrategy spec (.liftBind (.challenge C) f) fun _ => D from
        m >>= fun z => pure (u z))
      (ProverStrategy.toOracle (.liftBind (.challenge C) g) (m >>= fun z => pure (v z))) := by
  obtain rfl : f = fun u => (g u).toOracle := funext next
  obtain rfl : u = fun z c => ProverStrategy.toOracle _ (v z c) :=
    funext₂ fun z c => eq_of_heq (rest z c)
  refine heq_of_eq (Eq.symm ?_)
  refine (bind_assoc _ _ _).trans (bind_congr fun z => ?_)
  exact LawfulMonad.pure_bind _ _

private theorem joinSlot_pure : (p : OracleProtocolSpec) →
    (P : OracleProverStrategy spec p fun _ => D) →
    Strategy.joinSlot (pure P : OracleComp spec (OracleProverStrategy spec p fun _ => D)) = P
  | .pure _, _ => LawfulMonad.pure_bind _ _
  | .liftBind _ _, _ => LawfulMonad.pure_bind _ _

private theorem heq_joinSlot {p : OracleProtocolSpec} {q : ProtocolSpec} (h : p = q.toOracle)
    (m : OracleComp spec α) {u : α → OracleProverStrategy spec p fun _ => D}
    {v : α → ProverStrategy spec q fun _ => D}
    (same : ∀ z, HEq (u z) (ProverStrategy.toOracle _ (v z))) :
    HEq (show OracleProverStrategy spec p fun _ => D from Strategy.joinSlot (u <$> m))
      (ProverStrategy.toOracle q (Strategy.joinSlot (v <$> m))) := by
  subst h
  obtain rfl : u = fun z => ProverStrategy.toOracle _ (v z) := funext fun z => eq_of_heq (same z)
  refine heq_of_eq ?_
  cases q with
  | pure _ =>
    exact (bind_map_left _ _ _).trans (bind_map_left _ _ _).symm
  | liftBind a next =>
    cases a with
    | message X =>
      refine (bind_map_left _ _ _).trans (Eq.symm ?_)
      exact (congrArg (· >>= _) (bind_map_left _ _ _)).trans (bind_assoc _ _ _)
    | challenge C =>
      refine (bind_map_left _ _ _).trans (Eq.symm ?_)
      exact (congrArg (· >>= _) (bind_map_left _ _ _)).trans (bind_assoc _ _ _)

private theorem toOracle_mapOutput (e : D → D') : (q : ProtocolSpec) →
    (P : ProverStrategy spec q fun _ => D) →
    ProverStrategy.toOracle q (Strategy.mapOutput (fun _ => e) P) =
      Strategy.mapOutput (fun _ => e) (ProverStrategy.toOracle q P)
  | .pure _, _ => rfl
  | .liftBind (.message _) next, P => by
    refine (bind_map_left _ _ _).trans
      (Eq.trans (bind_congr fun z => ?_) (_root_.map_bind _ _ _).symm)
    refine Eq.trans (congrArg pure ?_) (LawfulApplicative.map_pure _ _).symm
    exact congrArg (Sigma.mk z.1) (toOracle_mapOutput e (next z.1) z.2)
  | .liftBind (.challenge _) next, P => by
    refine (bind_map_left _ _ _).trans
      (Eq.trans (bind_congr fun z => ?_) (_root_.map_bind _ _ _).symm)
    refine Eq.trans (congrArg pure ?_) (LawfulApplicative.map_pure _ _).symm
    exact funext fun c => toOracle_mapOutput e (next ()) (z c)

private theorem mapOutput_joinSlot (e : D → D') (q : ProtocolSpec)
    (v : α → ProverStrategy spec q fun _ => D) (m : OracleComp spec α) :
    (show ProverStrategy spec q fun _ => D' from
      Strategy.mapOutput (fun _ => e) (Strategy.joinSlot (v <$> m))) =
      Strategy.joinSlot ((fun z => (show ProverStrategy spec q fun _ => D' from
        Strategy.mapOutput (fun _ => e) (v z))) <$> m) := by
  cases q with
  | pure _ =>
    refine Eq.trans ?_ (bind_map_left _ _ _).symm
    exact (congrArg (_ <$> ·) (bind_map_left _ _ _)).trans (_root_.map_bind _ _ _)
  | liftBind a next =>
    refine Eq.trans ?_ (bind_map_left _ _ _).symm
    exact (congrArg (_ <$> ·) (bind_map_left _ _ _)).trans (_root_.map_bind _ _ _)

private theorem mapOutput_const (e : D → D') (out : D) : (q : ProtocolSpec) →
    (P : ProverStrategy spec q fun _ => α) →
    Strategy.mapOutput (fun _ => e) (Strategy.mapOutput (fun _ _ => out) P) =
      Strategy.mapOutput (fun _ _ => e out) P
  | .pure _, _ => Functor.map_map _ _ _
  | .liftBind (.message _) next, P => by
    refine (Functor.map_map _ _ _).trans (congrArg (· <$> P) (funext fun z => ?_))
    exact congrArg (Sigma.mk z.1) (mapOutput_const e out (next z.1) z.2)
  | .liftBind (.challenge _) next, P => by
    refine (Functor.map_map _ _ _).trans (congrArg (· <$> P) (funext fun z => ?_))
    exact funext fun c => mapOutput_const e out (next ()) (z c)

private theorem heq_mapOutput {p : OracleProtocolSpec} {q : ProtocolSpec} (h : p = q.toOracle)
    (e : D → D') {P : OracleProverStrategy spec p fun _ => D}
    {P' : ProverStrategy spec q fun _ => D} (same : HEq P (ProverStrategy.toOracle q P')) :
    HEq (show OracleProverStrategy spec p fun _ => D' from Strategy.mapOutput (fun _ => e) P)
      (ProverStrategy.toOracle q (Strategy.mapOutput (fun _ => e) P')) := by
  subst h
  cases same
  exact heq_of_eq (toOracle_mapOutput e q P').symm

private theorem heq_andThen {q₂' : OracleProtocolSpec} {q₂ : ProtocolSpec}
    (second : q₂' = q₂.toOracle) {u : α → OracleProverStrategy spec q₂' fun _ => D}
    {v : α → ProverStrategy spec q₂ fun _ => D}
    (same : ∀ z, HEq (u z) (ProverStrategy.toOracle _ (v z))) : (q₁ : ProtocolSpec) →
    (P : ProverStrategy spec q₁ fun _ => α) →
    HEq (OracleProverStrategy.andThen q₁.toOracle (fun _ => q₂') (ProverStrategy.toOracle q₁ P)
        fun _ => u)
      (ProverStrategy.toOracle (q₁.append fun _ => q₂)
        (Generic.ProverStrategy.append (s₁ := q₁) (s₂ := fun _ => q₂) (Out := fun _ => D) P
          fun _ z => pure (v z)))
  | .pure _, P =>
    (heq_joinSlot second P same).trans (heq_of_eq
      (congrArg (fun m => ProverStrategy.toOracle q₂ (Strategy.joinSlot m))
        (LawfulMonad.bind_pure_comp v P).symm))
  | .liftBind (.message _) next, P => by
    have tail (x) : (ProtocolSpec.toOracle (next x)).append (fun _ => q₂') =
        ProtocolSpec.toOracle ((next x).append fun _ => q₂) := by
      rw [ProtocolSpec.toOracle_append, second]
    refine (heq_of_eq ?_).trans ((heq_message_step (g := fun x => (next x).append fun _ => q₂) rfl
      (fun x x' h => by cases h; exact tail x) P (x := Sigma.fst) (x' := Sigma.fst)
      (fun _ => HEq.rfl) fun z => heq_andThen second same (next z.1) z.2).trans
        (heq_of_eq (congrArg (ProverStrategy.toOracle _) (LawfulMonad.bind_pure_comp _ P))))
    exact (bind_assoc _ _ _).trans (bind_congr fun z => LawfulMonad.pure_bind _ _)
  | .liftBind (.challenge _) next, P => by
    have tail (u) : (ProtocolSpec.toOracle (next u)).append (fun _ => q₂') =
        ProtocolSpec.toOracle ((next u).append fun _ => q₂) := by
      rw [ProtocolSpec.toOracle_append, second]
    refine (heq_of_eq ?_).trans ((heq_challenge_step (g := fun u => (next u).append fun _ => q₂)
      tail P fun z c => heq_andThen second same (next ()) (z c)).trans
        (heq_of_eq (congrArg (ProverStrategy.toOracle _) (LawfulMonad.bind_pure_comp _ P))))
    exact (bind_assoc _ _ _).trans (bind_congr fun z => LawfulMonad.pure_bind _ _)

end Prover

/-- The private states of the committers for `CommitPlan.ofSchemes s`. -/
private def schemeAux : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (r : Path p) → CommitterStates (CommitPlan.ofSchemes s) r → BCS.Aux s r
  | .pure _, _, _, _ => ()
  | .liftBind (.message _) next, s, ⟨x, r⟩, states => schemeAux (p := next x) (s x) r states
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, states => schemeAux (p := next ()) s r states
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, states =>
    (states.1.2, schemeAux (p := next ()) s.2 r states.2)

private theorem schemeClaims_claimsFor : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (r : Path p) → (messages : (oracleMessageBundle p r).Data) →
    (queries : List (oracleMessageBundle p r).Query) →
    schemeClaims s r (claimsFor (CommitPlan.ofSchemes s) r messages queries) =
      BCS.claimsFor s r messages queries
  | .pure _, _, _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, messages, queries =>
    schemeClaims_claimsFor (p := next x) (s x) r messages queries
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, messages, queries =>
    schemeClaims_claimsFor (p := next ()) s r messages queries
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, messages, _ =>
    congrArg (Prod.mk _) (schemeClaims_claimsFor (p := next ()) s.2 r messages.2 _)

private theorem sequentialOpenProver_ofSchemes : {p : OracleProtocolSpec} →
    (s : BCS.Schemes ambient p) → (r : Path p) → (messages : (oracleMessageBundle p r).Data) →
    (states : CommitterStates (CommitPlan.ofSchemes s) r) →
    (c : Claims (CommitPlan.ofSchemes s) r) →
    HEq (sequentialOpenProver (CommitPlan.ofSchemes s) r messages states c)
      (ProverStrategy.toOracle _ (BCS.openProver s r (schemeClaims s r c)
        (schemeCommitments s r states.toViews) (schemeAux s r states) messages))
  | .pure _, _, _, _, _, _ => HEq.rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, messages, states, c =>
    sequentialOpenProver_ofSchemes (p := next x) (s x) r messages states c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, messages, states, c =>
    sequentialOpenProver_ofSchemes (p := next ()) s r messages states c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, messages, states, c =>
    heq_andThen (sequentialOpenings_ofSchemes_eq (p := next ()) s.2 r
      (CommitterStates.toViews (p := next ()) states.2).toCommitments c.2 _
      (heq_schemeClaims (p := next ()) s.2 r c.2))
      (fun _ => sequentialOpenProver_ofSchemes (p := next ()) s.2 r messages.2 states.2 c.2) _ _

private theorem heq_commitProver {A D D' : Type} (e : D → D') : {p : OracleProtocolSpec} →
    (s : BCS.Schemes ambient p) →
    (k : (r : Path p) → Commitments (CommitPlan.ofSchemes s) r → OracleProtocolSpec) →
    (k' : Path p → ProtocolSpec) → (next : ∀ r commitments, k r commitments = (k' r).toOracle) →
    (f : (v : ViewTranscript p) → (oracleMessageBundle p v.path).Data →
      (states : CommitterStates (CommitPlan.ofSchemes s) v.path) → A →
      OracleProverStrategy (unifSpec + ambient) (k v.path states.toViews.toCommitments)
        (fun _ => D')) →
    (f' : (v : ViewTranscript p) → (oracleMessageBundle p v.path).Data →
      BCS.Commitments s v.path → BCS.Aux s v.path → A →
      ProverStrategy (unifSpec + ambient) (k' v.path) (fun _ => D)) →
    (∀ v messages states out, HEq (f v messages states out) (ProverStrategy.toOracle _
      (Strategy.mapOutput (fun _ => e) (f' v messages (schemeCommitments s v.path states.toViews)
        (schemeAux s v.path states) out)))) →
    (P : OracleProverStrategy unifSpec p fun _ => A) →
    HEq (commitProver (CommitPlan.ofSchemes s) k f P) (ProverStrategy.toOracle _
      (Strategy.mapOutput (fun _ => e) (BCS.commitProver s k' f' P)))
  | .pure _, s, k, k', next, f, f', same, P => by
    exact (heq_joinSlot (next ⟨⟩ ⟨⟩) _ (same ⟨⟩ () ⟨⟩)).trans (heq_of_eq
      (congrArg (ProverStrategy.toOracle _) (mapOutput_joinSlot e (k' ⟨⟩) _ _).symm))
  | .liftBind (.message _) rest, s, k, k', next, f, f', same, P => by
    refine (heq_message_step (x := Sigma.fst) (x' := Sigma.fst) rfl (fun x x' h => by
      cases h
      exact commitPhase_ofSchemes_eq (p := rest x) (s x) _ _ fun r => next ⟨x, r⟩)
      (liftComp (show ProbComp _ from P) (unifSpec + ambient)) (fun _ => HEq.rfl)
      fun z => heq_commitProver e (p := rest z.1) (s z.1) _ _ (fun r => next ⟨z.1, r⟩) _
        (fun v => f' ⟨z.1, v⟩) (fun v => same ⟨z.1, v⟩) z.2).trans
          (heq_of_eq (congrArg (ProverStrategy.toOracle _) ?_))
    refine Eq.trans ?_ (_root_.map_bind _ _ _).symm
    exact bind_congr fun _ => (LawfulApplicative.map_pure _ _).symm
  | .liftBind (.challenge _) rest, s, k, k', next, f, f', same, P => by
    refine (heq_challenge_step (fun _ => commitPhase_ofSchemes_eq (p := rest ()) s _ _
      fun r => next ⟨(), r⟩)
      (liftComp (show ProbComp _ from P) (unifSpec + ambient))
      fun z c => heq_commitProver e (p := rest ()) s _ _
        (fun r => next ⟨(), r⟩) _ (fun v => f' ⟨c, v⟩) (fun v => same ⟨c, v⟩) (z c)).trans
          (heq_of_eq (congrArg (ProverStrategy.toOracle _) ?_))
    refine Eq.trans ?_ (_root_.map_bind _ _ _).symm
    refine bind_congr fun _ => Eq.trans ?_ (LawfulApplicative.map_pure _ _).symm
    rfl
  | .liftBind (.oracle _ _) rest, s, k, k', next, f, f', same, P => by
    let m := liftComp (show ProbComp _ from P) (unifSpec + ambient) >>= fun sent =>
      (s.1.fc.commit s.1.pp sent.1) >>= fun committed => pure (sent, committed)
    have step := heq_message_step (x := fun z => z.2.1) (x' := fun z => z.2.1) rfl
      (fun cm cm' h => by
        cases h
        exact commitPhase_ofSchemes_eq (p := rest ()) s.2
          (fun r commitments => k ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments)) (fun r => k' ⟨(), r⟩)
          fun r commitments => next ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments)) m
      (fun _ => HEq.rfl) fun z => heq_commitProver e (p := rest ()) s.2 _ _
        (fun r commitments => next ⟨(), r⟩ (⟨z.2.1, ⟨⟩⟩, commitments))
        (fun v messages states => f ⟨(), v⟩ (z.1.1, messages) (⟨⟨z.2.1, ⟨⟩⟩, z.2.2⟩, states))
        (fun v messages commitments aux => f' ⟨(), v⟩ (z.1.1, messages) (z.2.1, commitments)
          (z.2.2, aux))
        (fun v messages states => same ⟨(), v⟩ (z.1.1, messages) (⟨⟨z.2.1, ⟨⟩⟩, z.2.2⟩, states))
        z.1.2
    refine (heq_of_eq ?_).trans (step.trans
      (heq_of_eq (congrArg (ProverStrategy.toOracle _) ?_)))
    · refine (bind_map_left _ _ _).trans
        (Eq.trans (bind_congr fun sent => ?_) (bind_assoc _ _ _).symm)
      refine (bind_assoc _ _ _).trans
        (Eq.trans (bind_congr fun committed => ?_) (bind_assoc _ _ _).symm)
      refine (LawfulMonad.pure_bind _ _).trans (Eq.trans ?_ (LawfulMonad.pure_bind _ _).symm)
      refine congrArg pure (congrArg (Sigma.mk committed.1) ?_)
      refine (congrArg Strategy.joinSlot (LawfulApplicative.map_pure _ _)).trans ?_
      exact joinSlot_pure _ _
    · refine (bind_assoc _ _ _).trans
        (Eq.trans (bind_congr fun sent => ?_) (_root_.map_bind _ _ _).symm)
      refine (bind_assoc _ _ _).trans
        (Eq.trans (bind_congr fun committed => ?_) (_root_.map_bind _ _ _).symm)
      exact (LawfulMonad.pure_bind _ _).trans (LawfulApplicative.map_pure _ _).symm

variable {W U : Type}

/-- **Agreement of the honest provers.** If the commit plan commits to every oracle message with its
functional commitment and the openings run one after the other, the compiled prover is the prover of
`BCS.compile`, read as a prover of an oracle protocol without oracle messages
(`ProverStrategy.toOracle`). The two protocols are equal by
`protocolWith_ofSchemes_eq_toOracle_protocol`, and `HEq` compares the provers along this equality.

An output of the general prover also contains the data of the output oracles, which is trivial
here. -/
theorem compile_ofSchemes_prover_heq (s : BCS.Schemes ambient p)
    (R : OracleReduction p S B W T .empty U) (stmt : S) (data : B.Data) (wit : W) :
    HEq ((compile (CommitPlan.ofSchemes s) (sequentialOpeningPhase _) R).prover stmt data wit)
      (ProverStrategy.toOracle _ (Strategy.mapOutput (fun _ out => ((out.1, ()), out.2))
        ((BCS.compile s R).prover (stmt, data) wit))) := by
  refine heq_commitProver (fun out : T × U => (((out.1, ()) : T × Unit), out.2)) s _
    (BCS.openingPhase s) (fun r commitments => message_congr (claims_ofSchemes_eq s r)
      fun c c' h => sequentialOpenings_ofSchemes_eq s r commitments c c' h) _ _ ?_ _
  intro v messages states out
  let c := claimsFor (CommitPlan.ofSchemes s) v.path messages
    (sourceQueries R.verifier stmt data v messages)
  have claims : schemeClaims s v.path c = BCS.claimsFor s v.path messages
    (sourceQueries R.verifier stmt data v messages) := schemeClaims_claimsFor s _ _ _
  have rest : ∀ c', schemeClaims s v.path c = c' →
      HEq (show OracleProverStrategy (unifSpec + ambient) _ (fun _ => (T × Unit) × U) from
          Strategy.mapOutput (fun _ _ => out)
            (sequentialOpenProver (CommitPlan.ofSchemes s) v.path messages states c))
        (ProverStrategy.toOracle _ (Strategy.mapOutput
          (fun _ (out : T × U) => (((out.1, ()) : T × Unit), out.2))
          (Strategy.mapOutput (fun _ _ => (out.1.1, out.2)) (BCS.openProver s v.path c'
            (schemeCommitments s v.path states.toViews) (schemeAux s v.path states)
              messages)))) := by
    rintro _ rfl
    refine (heq_mapOutput (sequentialOpenings_ofSchemes_eq s v.path _ c _ (heq_schemeClaims s _ c))
      (fun _ => out) (sequentialOpenProver_ofSchemes s v.path messages states c)).trans ?_
    exact heq_of_eq (congrArg (ProverStrategy.toOracle _) (mapOutput_const
      (fun out : T × U => (((out.1, ()) : T × Unit), out.2)) (out.1.1, out.2) _ _).symm)
  have step := heq_message_step (spec := unifSpec + ambient) (claims_ofSchemes_eq s v.path)
    (fun c c' h => sequentialOpenings_ofSchemes_eq s v.path states.toViews.toCommitments c c' h)
    (pure ()) (x := fun _ => c) (fun _ => (heq_schemeClaims s v.path c).trans (heq_of_eq claims))
    fun _ => rest _ claims
  refine (heq_of_eq (LawfulMonad.pure_bind _ _).symm).trans (step.trans (heq_of_eq
    (congrArg (ProverStrategy.toOracle _) ?_)))
  exact (LawfulMonad.pure_bind _ _).trans (LawfulApplicative.map_pure _ _).symm

end BCS.General

end Interactive
