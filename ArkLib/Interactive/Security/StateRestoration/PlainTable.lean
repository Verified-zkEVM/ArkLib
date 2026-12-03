/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import ArkLib.Interactive.Security.StateRestoration.Keyed

/-!
# Challenge prefixes in a plain answer table

A plain challenge node fixes the preceding prover messages. An answer table supplies the
preceding challenges. Changing the answer at the node itself leaves that prefix unchanged.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle MeasureTheory
open scoped ENNReal

/-- A total answer table for the statement-keyed oracle of a plain protocol. -/
abbrev PlainTable (S : Type) (s : Protocol) :=
  (key : S × ChallengeNode plainRoles s) → keyedChallengeSpec S s key

private abbrev NodeTable (s : Protocol) :=
  (q : ChallengeNode plainRoles s) → challengeSpec plainRoles s q

/-- The history selected by a table at a given challenge node. -/
private structure PlainTablePrefix (s : Protocol) (q : ChallengeNode plainRoles s) where
  next : PlainPoly.B (q.val.position s) → Protocol
  spine : Cursor.Spine s (.liftBind (q.val.position s) next)
  history : PartialTranscriptAt plainRoles spine
  node_eq : spineChallenge plainRoles spine q.property = q

private def PlainTablePrefix.prepend {a : PlainPos} {next : PlainPoly.B a → Protocol}
    (x : Move plainRoles a) {q : ChallengeNode plainRoles (next (plainRoles.toFunB a x))}
    (tail : PlainTablePrefix (next (plainRoles.toFunB a x)) q) :
    PlainTablePrefix (.liftBind a next) (ChallengeNode.child (plainRoles.toFunB a x) q) :=
  ⟨tail.next, .down _ tail.spine, ⟨⟨x, rfl⟩, tail.history⟩,
    congrArg (ChallengeNode.child (plainRoles.toFunB a x)) tail.node_eq⟩

private def plainTablePrefix : (s : Protocol) → NodeTable s →
    (q : ChallengeNode plainRoles s) → PlainTablePrefix s q
  | .pure _, _, ⟨q, _⟩ => q.elim
  | .liftBind _ next, _, ⟨.inl _, _⟩ => ⟨next, .root _, ⟨⟩, rfl⟩
  | .liftBind (.message X) next, table, ⟨.inr ⟨msg, q⟩, h⟩ =>
    (plainTablePrefix (next msg) (fun n => table (ChallengeNode.child msg n)) ⟨q, h⟩).prepend
      (a := .message X) (next := next) msg
  | .liftBind (.challenge C) next, table, ⟨.inr ⟨⟨⟩, q⟩, h⟩ =>
    (plainTablePrefix (next ()) (fun n => table (ChallengeNode.child (l := plainRoles)
      (a := PlainPos.challenge C) (next := next) () n)) ⟨q, h⟩).prepend
      (a := .challenge C) (next := next) (table ⟨.inl ⟨⟩, rfl⟩)

private theorem plainTablePrefix_congr (s : Protocol) (q : ChallengeNode plainRoles s)
    (table other : NodeTable s) (hagrees : ∀ n, n ≠ q → table n = other n) :
    plainTablePrefix s table q = plainTablePrefix s other q := by
  induction s using FreeM.rec with
  | pure _ => exact q.val.elim
  | liftBind a next ih =>
    rcases q with ⟨q | ⟨b, q⟩, h⟩
    · cases a <;> simp only [plainTablePrefix]
    · have ht := ih b ⟨q, h⟩ (fun n => table (ChallengeNode.child b n))
        (fun n => other (ChallengeNode.child b n))
        (fun n hn => hagrees (ChallengeNode.child b n)
          (fun eq => hn ((ChallengeNode.child b).injective eq)))
      cases a with
      | message X =>
        simp only [plainTablePrefix]
        rw [ht]
      | challenge C =>
        cases b
        simp only [plainTablePrefix]
        rw [ht, hagrees _ (Ne.symm (ChallengeNode.child_ne_root (l := plainRoles)
          (a := PlainPos.challenge C) (next := next) () ⟨q, h⟩ rfl))]

private theorem sampleAt_plainTablePrefix {s : Protocol}
    [∀ q, SampleableType (challengeSpec plainRoles s q)]
    (table : NodeTable s) (q : ChallengeNode plainRoles s) :
    sampleAt plainRoles (challengeQueryImpl plainRoles s) (plainTablePrefix s table q).spine
      q.property = ($ᵗ challengeSpec plainRoles s q : ProbComp _) := by
  let pfx := plainTablePrefix s table q
  let n := spineChallenge plainRoles pfx.spine q.property
  have transport (c d : ChallengeNode plainRoles s) (h : c = d) :
      (fun x : challengeSpec plainRoles s c => cast (congrArg (challengeSpec plainRoles s) h) x) <$>
        challengeQueryImpl plainRoles s c = ($ᵗ challengeSpec plainRoles s d : ProbComp _) := by
    subst d
    exact LawfulFunctor.id_map _
  exact transport n q pfx.node_eq

variable {S : Type} {s : Protocol}

/-- Test the answer at a node against a predicate of the full prefix reconstructed from the
table. -/
private def badPlainEntry
    (B : ∀ (_stmt : S) {a next} (sp : Cursor.Spine s (.liftBind a next)),
      PartialTranscriptAt plainRoles sp → Move plainRoles a → Prop)
    (key : S × ChallengeNode plainRoles s) (table : PlainTable S s) : Prop :=
  let p := plainTablePrefix s (fun n => table (key.1, n)) key.2
  B key.1 p.spine p.history (table key)

private theorem badPlainEntry_resample_bound
    [DecidableEq (S × ChallengeNode plainRoles s)] [∀ q, SampleableType (challengeSpec plainRoles s
      q)]
    (B : ∀ (_stmt : S) {a next} (sp : Cursor.Spine s (.liftBind a next)),
      PartialTranscriptAt plainRoles sp → Move plainRoles a → Prop)
    (ε : ChallengeNode plainRoles s → ENNReal)
    (key : S × ChallengeNode plainRoles s) (table : PlainTable S s)
    (bound : ∀ a next (sp : Cursor.Spine s (.liftBind a next)) (h : owner plainRoles a = .receiver)
      (history : PartialTranscriptAt plainRoles sp),
      Pr{let x ← sampleAt plainRoles (challengeQueryImpl plainRoles s) sp h}[B key.1 sp history x] ≤
        ε (spineChallenge plainRoles sp h)) :
    Pr{let u ← $ᵗ keyedChallengeSpec S s key}[
      badPlainEntry B key (Function.update table key u)] ≤ ε key.2 := by
  let p := plainTablePrefix s (fun n => table (key.1, n)) key.2
  have hevent : ∀ u, badPlainEntry B key (Function.update table key u) ↔
      B key.1 p.spine p.history u := by
    intro u
    unfold badPlainEntry
    have hprefix : plainTablePrefix s (fun n => Function.update table key u (key.1, n)) key.2 =
        p := plainTablePrefix_congr s key.2 _ _ fun n hn =>
      Function.update_of_ne (fun h => hn (congrArg Prod.snd h)) u table
    rw [hprefix, Function.update_self]
  simp_rw [hevent]
  have h := bound _ _ p.spine key.2.property p.history
  change Pr{let x ← sampleAt plainRoles (challengeQueryImpl plainRoles s) p.spine key.2.property}[
    B key.1 p.spine p.history x] ≤ ε (spineChallenge plainRoles p.spine key.2.property) at h
  rw [sampleAt_plainTablePrefix, p.node_eq] at h
  exact h

private abbrev PrefixTest (s : Protocol) :=
  ∀ {a next} (sp : Cursor.Spine s (.liftBind a next)),
    PartialTranscriptAt plainRoles sp → Move plainRoles a → Prop

private def PrefixTest.child {a : PlainPos} {next : PlainPoly.B a → Protocol}
    (B : PrefixTest (.liftBind a next)) (x : Move plainRoles a) :
    PrefixTest (next (plainRoles.toFunB a x)) :=
  fun {_ _} sp history y => B (.down (plainRoles.toFunB a x) sp) ⟨⟨x, rfl⟩, history⟩ y

private def PrefixTest.Along : (s : Protocol) → PrefixTest s → Transcript plainRoles s → Prop
  | .pure _, _, _ => False
  | .liftBind a next, B, ⟨x, tr⟩ =>
    (owner plainRoles a = .receiver ∧ B (.root _) ⟨⟩ x) ∨
      Along (next (plainRoles.toFunB a x)) (B.child x) tr

private theorem PrefixTest.Along.exists_entry (s : Protocol) (B : PrefixTest s)
    (tr : Transcript plainRoles s) (table : NodeTable s)
    (hit : ∀ e ∈ tr.challengeEntries, table e.1 = e.2)
    (bad : PrefixTest.Along s B tr) :
    ∃ e ∈ tr.challengeEntries,
      let p := plainTablePrefix s table e.1
      B p.spine p.history (table e.1) := by
  induction s using FreeM.rec with
  | pure _ => exact bad.elim
  | liftBind a next ih =>
    obtain ⟨x, tr⟩ := tr
    cases a with
    | message X =>
      change Transcript plainRoles (next x) at tr
      change ∀ e ∈ tr.challengeEntries.map (ChallengeNode.liftEntry
        (l := plainRoles) (a := PlainPos.message X) (next := next) x), table e.1 = e.2 at hit
      change ∃ e ∈ tr.challengeEntries.map (ChallengeNode.liftEntry
        (l := plainRoles) (a := PlainPos.message X) (next := next) x), _
      change (TwoParty.Role.sender = .receiver ∧ _) ∨ _ at bad
      obtain ⟨e, he, hb⟩ := ih x (B.child x) tr (fun n =>
        table (ChallengeNode.child (l := plainRoles) (a := PlainPos.message X) (next := next) x n))
        (fun e he => hit (ChallengeNode.liftEntry x e) (List.mem_map_of_mem he))
        (bad.resolve_left (fun h => nomatch h.1))
      refine ⟨ChallengeNode.liftEntry x e, List.mem_map_of_mem he, ?_⟩
      obtain ⟨⟨q, h⟩, value⟩ := e
      simp only [ChallengeNode.liftEntry, ChallengeNode.child, Function.Embedding.coeFn_mk,
        plainTablePrefix, PlainTablePrefix.prepend, Node.position]
      exact hb
    | challenge C =>
      change Transcript plainRoles (next ()) at tr
      let root : ChallengeNode plainRoles (.liftBind (PlainPos.challenge C) next) := ⟨.inl ⟨⟩, rfl⟩
      let lift := ChallengeNode.liftEntry (l := plainRoles) (a := PlainPos.challenge C)
        (next := next) ()
      change ∀ e ∈ ⟨root, x⟩ :: tr.challengeEntries.map lift, table e.1 = e.2 at hit
      change ∃ e ∈ ⟨root, x⟩ :: tr.challengeEntries.map lift, _
      have hx : table root = x := hit ⟨root, x⟩ List.mem_cons_self
      rw [PrefixTest.Along] at bad
      obtain h | h := bad
      · refine ⟨⟨root, x⟩, List.mem_cons_self, ?_⟩
        change B (.root _) ⟨⟩ (table root)
        rw [hx]
        exact h.2
      · obtain ⟨e, he, hb⟩ := ih () (B.child x) tr (fun n =>
          table (ChallengeNode.child (l := plainRoles) (a := PlainPos.challenge C)
            (next := next) () n))
          (fun e he => hit (lift e) (List.mem_cons_of_mem _ (List.mem_map_of_mem he))) h
        refine ⟨lift e, List.mem_cons_of_mem _ (List.mem_map_of_mem he), ?_⟩
        obtain ⟨⟨q, hq⟩, value⟩ := e
        simp only [lift, ChallengeNode.liftEntry, ChallengeNode.child, Function.Embedding.coeFn_mk,
          plainTablePrefix, PlainTablePrefix.prepend]
        rw [show table ⟨.inl ⟨⟩, rfl⟩ = x from hx]
        exact hb

private def flipTest
    (G : ∀ {t}, (sp : Cursor.Spine s t) → PartialTranscriptAt plainRoles sp → Prop) :
    PrefixTest s :=
  fun {_ _} sp history x => ¬ G sp history ∧
    G (sp.comp (.down (plainRoles.toFunB _ x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles sp history x)

private theorem escapeAlong_toPrefixTest (s : Protocol)
    (G : ∀ {t}, (sp : Cursor.Spine s t) → PartialTranscriptAt plainRoles sp → Prop)
    (tr : Transcript plainRoles s) (bad : EscapeAlong plainRoles s G tr) :
    PrefixTest.Along s (flipTest G) tr := by
  induction s using FreeM.rec with
  | pure _ => exact bad
  | liftBind a next ih =>
    obtain ⟨x, tr⟩ := tr
    rw [EscapeAlong] at bad
    rw [PrefixTest.Along]
    exact bad.imp id (ih (plainRoles.toFunB a x) _ tr)

namespace StateFunction

variable {admissible language : S → Prop} {accepts : S → Transcript plainRoles s → Prop}

/-- Holds when the key's statement is admissible and false and the table's answer
changes the state from false to true at that key's challenge prefix. -/
@[no_expose] def badPlainKey (F : StateFunction plainRoles s S admissible language accepts)
    (key : S × ChallengeNode plainRoles s) (table : PlainTable S s) : Prop :=
  admissible key.1 ∧ ¬ language key.1 ∧
    badPlainEntry (fun stmt => flipTest (fun sp history => F.toFun sp history stmt)) key table

/-- The probability that a key is bad after uniform resampling is at most its node
error, with all other table entries fixed. -/
theorem badPlainKey_resample_bound
    [DecidableEq (S × ChallengeNode plainRoles s)] [∀ q, SampleableType (challengeSpec plainRoles s
      q)]
    {F : StateFunction plainRoles s S admissible language accepts}
    {ε : ChallengeNode plainRoles s → ENNReal}
    (bounded : ∀ stmt, admissible stmt → ¬ language stmt →
      ∀ (a : PlainPos) (next : PlainPoly.B a → Protocol)
        (sp : Cursor.Spine s (.liftBind a next)) (h : owner plainRoles a = .receiver)
        (history : PartialTranscriptAt plainRoles sp),
        let : MeasurableSpace (Move plainRoles a) := ⊤
        𝒟[sampleAt plainRoles (challengeQueryImpl plainRoles s) sp h]
          {x | ¬ F.toFun sp history stmt ∧
            F.toFun (sp.comp (.down (plainRoles.toFunB a x) (.root _)))
              (PartialTranscriptAt.snoc plainRoles sp history x) stmt} ≤
          ε (spineChallenge plainRoles sp h))
    (key : S × ChallengeNode plainRoles s) (table : PlainTable S s) :
    Pr{let u ← $ᵗ keyedChallengeSpec S s key}[
      F.badPlainKey key (Function.update table key u)] ≤ ε key.2 := by
  by_cases ha : admissible key.1
  · by_cases hl : language key.1
    · simp [badPlainKey, hl]
    · simp only [badPlainKey, ha, hl, not_false_eq_true, true_and]
      apply badPlainEntry_resample_bound _ _ key table
      intro a next sp h history
      let : MeasurableSpace (Move plainRoles a) := ⊤
      rw [prEvent_eq_evalDist_of_discrete]
      exact bounded key.1 ha hl a next sp h history
  · simp [badPlainKey, ha]

/-- An accepted transcript for an admissible false statement contains a bad answer in every
table that agrees with the transcript's challenge entries. -/
theorem exists_badPlainKey (F : StateFunction plainRoles s S admissible language accepts)
    {stmt : S} {tr : Transcript plainRoles s} (table : PlainTable S s)
    (hit : ∀ e ∈ tr.challengeEntries, table (stmt, e.1) = e.2)
    (ha : admissible stmt) (hl : ¬ language stmt) (hv : accepts stmt tr) :
    ∃ e ∈ tr.challengeEntries, F.badPlainKey (stmt, e.1) table := by
  obtain ⟨e, he, hb⟩ := PrefixTest.Along.exists_entry s
    (flipTest fun sp history => F.toFun sp history stmt) tr (fun q => table (stmt, q))
    hit (escapeAlong_toPrefixTest s _ tr (F.escapeAlong plainRoles ha hl hv))
  exact ⟨e, he, ha, hl, hb⟩

end StateFunction

namespace KnowledgeStateFunction

variable {Win : S → Type} {W : S → Transcript plainRoles s → Type} {admissible : S → Prop}
  {relIn : ∀ stmt, Win stmt → Prop}
  {validOutput : ∀ stmt tr, W stmt tr → Prop}

private theorem badChallengeAlong_toPrefixTest
    (F : KnowledgeStateFunction plainRoles s S W Win admissible relIn validOutput)
    (stmt : S) (tr : Transcript plainRoles s) (w : W stmt tr) (bad : F.BadChallengeAlong stmt tr w)
      :
    PrefixTest.Along s (fun sp history x => x ∈ F.badChallenge sp history stmt) tr := by
  induction s using FreeM.rec generalizing Win admissible with
  | pure _ => exact bad
  | liftBind a next ih =>
    obtain ⟨x, tr⟩ := tr
    rw [PrefixTest.Along]
    obtain ⟨h, hprev, hnext⟩ | h := (F.badChallengeAlong_liftBind stmt x tr w).mp bad
    · exact Or.inl ⟨h, _, hprev, hnext⟩
    · exact Or.inr (ih (plainRoles.toFunB a x) (F.child x) tr w h)

/-- Holds when the key's statement is admissible and the table's answer belongs to the
knowledge state function's bad challenge set at that key's challenge prefix. -/
@[no_expose] def badPlainKey
    (F : KnowledgeStateFunction plainRoles s S W Win admissible relIn validOutput)
    (key : S × ChallengeNode plainRoles s) (table : PlainTable S s) : Prop :=
  admissible key.1 ∧
    badPlainEntry (fun stmt {_ _} sp history x => x ∈ F.badChallenge sp history stmt) key table

/-- The probability that a key is bad for the knowledge state function after uniform
resampling is at most its node error, with all other table entries fixed. -/
theorem badPlainKey_resample_bound
    [DecidableEq (S × ChallengeNode plainRoles s)] [∀ q, SampleableType (challengeSpec plainRoles s
      q)]
    {F : KnowledgeStateFunction plainRoles s S W Win admissible relIn validOutput}
    {ε : ChallengeNode plainRoles s → ENNReal}
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles s) ε)
    (key : S × ChallengeNode plainRoles s) (table : PlainTable S s) :
    Pr{let u ← $ᵗ keyedChallengeSpec S s key}[
      F.badPlainKey key (Function.update table key u)] ≤ ε key.2 := by
  by_cases ha : admissible key.1
  · simp only [badPlainKey, ha, true_and]
    apply badPlainEntry_resample_bound _ _ key table
    intro a next sp h history
    let : MeasurableSpace (Move plainRoles a) := ⊤
    rw [prEvent_eq_evalDist_of_discrete]
    exact bounded key.1 ha a next sp h history
  · simp [badPlainKey, ha]

/-- If backward extraction gives an invalid input witness for an admissible statement
with a valid output witness, every table that agrees with the transcript has a bad key
among those transcript entries. -/
theorem exists_badPlainKey
    (F : KnowledgeStateFunction plainRoles s S W Win admissible relIn validOutput)
    {stmt : S} {tr : Transcript plainRoles s} (table : PlainTable S s)
    (hit : ∀ e ∈ tr.challengeEntries, table (stmt, e.1) = e.2)
    (w : W stmt tr) (ha : admissible stmt) (hv : validOutput stmt tr w)
    (hf : ¬ relIn stmt (F.extractAlong stmt tr w)) :
    ∃ e ∈ tr.challengeEntries, F.badPlainKey (stmt, e.1) table := by
  obtain ⟨e, he, hb⟩ := PrefixTest.Along.exists_entry s
    (fun sp history x => x ∈ F.badChallenge sp history stmt) tr (fun q => table (stmt, q)) hit
    (badChallengeAlong_toPrefixTest F stmt tr w
      (F.extraction_failure_implies_badChallengeAlong stmt tr w ha hv hf))
  exact ⟨e, he, ha, hb⟩

end KnowledgeStateFunction

end Interactive
