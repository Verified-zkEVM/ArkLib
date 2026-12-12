/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.ChallengeReplay
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import ArkLib.Interactive.Security.StateRestoration.Game

/-!
# Step 2: acceptance with an output in the output language on a false input lands on a bad key

This is the second step of the proof of `Verifier.srSoundness_of_rbrSoundness`. An `AnswerTable`
is a total table of answers for the keyed challenge oracle. A challenge node fixes the preceding
prover messages, and the table supplies the preceding challenges. Changing the answer at the node
itself leaves that prefix unchanged.

A key is bad (`StateFunction.badKey`) when its statement is outside the input language and the
table's answer flips the state function from false to true at the key's prefix.

* `StateFunction.exists_badKey`: if the state function's predicate `accepts` holds on a transcript
  for a false input, the transcript has a bad key among its challenge entries, in every table that
  agrees with the transcript. `Verifier.srSoundness_of_rbrSoundness` applies it with `accepts`
  meaning acceptance with an output in the output language.
* `StateFunction.badKey_resample_bound`: resampling one key makes it bad with probability at most
  its node error, with the other entries fixed.

`KnowledgeStateFunction.badKey` and its two lemmas do the same for a knowledge state function,
where the transcript ends in a valid output witness and backward extraction fails.
Step 3 (`OfRoundByRound/Charge`) turns these two facts into the error bound.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- A total answer table for the statement-keyed oracle of a plain protocol. -/
abbrev AnswerTable (StmtIn : Type) (protocol : ProtocolSpec) :=
  (key : StmtIn × ChallengeNode plainRoles protocol) → keyedChallengeSpec StmtIn protocol key

private abbrev NodeTable (protocol : ProtocolSpec) :=
  (q : ChallengeNode plainRoles protocol) → challengeSpec plainRoles protocol q

/-- The history selected by a table at a given challenge node. -/
private structure PlainTablePrefix (protocol : ProtocolSpec) (q : ChallengeNode plainRoles
    protocol) where
  next : PlainPoly.B (q.val.position protocol) → ProtocolSpec
  spine : Cursor.Spine protocol (.liftBind (q.val.position protocol) next)
  history : PartialTranscriptAt plainRoles spine
  node_eq : spineChallenge plainRoles spine q.property = q

private def PlainTablePrefix.prepend {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (x : Move plainRoles a) {q : ChallengeNode plainRoles (next (plainRoles.toFunB a x))}
    (tail : PlainTablePrefix (next (plainRoles.toFunB a x)) q) :
    PlainTablePrefix (.liftBind a next) (ChallengeNode.child (plainRoles.toFunB a x) q) :=
  ⟨tail.next, .down _ tail.spine, ⟨⟨x, rfl⟩, tail.history⟩,
    congrArg (ChallengeNode.child (plainRoles.toFunB a x)) tail.node_eq⟩

private def plainTablePrefix : (protocol : ProtocolSpec) → NodeTable protocol →
    (q : ChallengeNode plainRoles protocol) → PlainTablePrefix protocol q
  | .pure _, _, ⟨q, _⟩ => q.elim
  | .liftBind _ next, _, ⟨.inl _, _⟩ => ⟨next, .root _, ⟨⟩, rfl⟩
  | .liftBind (.message X) next, table, ⟨.inr ⟨msg, q⟩, h⟩ =>
    (plainTablePrefix (next msg) (fun n => table (ChallengeNode.child msg n)) ⟨q, h⟩).prepend
      (a := .message X) (next := next) msg
  | .liftBind (.challenge C) next, table, ⟨.inr ⟨⟨⟩, q⟩, h⟩ =>
    (plainTablePrefix (next ()) (fun n => table (ChallengeNode.child (roles := plainRoles)
      (a := PlainPos.challenge C) (next := next) () n)) ⟨q, h⟩).prepend
      (a := .challenge C) (next := next) (table ⟨.inl ⟨⟩, rfl⟩)

private theorem plainTablePrefix_congr (protocol : ProtocolSpec)
    (q : ChallengeNode plainRoles protocol)
    (table other : NodeTable protocol) (hagrees : ∀ n, n ≠ q → table n = other n) :
    plainTablePrefix protocol table q = plainTablePrefix protocol other q := by
  induction protocol using FreeM.rec with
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
        rw [ht, hagrees _ (Ne.symm (ChallengeNode.child_ne_root (roles := plainRoles)
          (a := PlainPos.challenge C) (next := next) () ⟨q, h⟩ rfl))]

private theorem sampleAt_plainTablePrefix {protocol : ProtocolSpec}
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (table : NodeTable protocol) (q : ChallengeNode plainRoles protocol) :
    sampleAt plainRoles (challengeQueryImpl plainRoles protocol) (plainTablePrefix protocol table
      q).spine
      q.property = ($ᵗ challengeSpec plainRoles protocol q : ProbComp _) := by
  let pfx := plainTablePrefix protocol table q
  let n := spineChallenge plainRoles pfx.spine q.property
  have transport (c d : ChallengeNode plainRoles protocol) (h : c = d) :
      (fun x : challengeSpec plainRoles protocol c => cast (congrArg (challengeSpec plainRoles
        protocol) h) x) <$>
        challengeQueryImpl plainRoles protocol c = ($ᵗ challengeSpec plainRoles protocol d :
          ProbComp _) := by
    subst d
    exact LawfulFunctor.id_map _
  exact transport n q pfx.node_eq

variable {StmtIn : Type} {protocol : ProtocolSpec}

/-- Test the answer at a node against a predicate of the full prefix reconstructed from the
table. -/
private def badPlainEntry
    (B : ∀ (_stmt : StmtIn) {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)),
      PartialTranscriptAt plainRoles pathPrefix → Move plainRoles a → Prop)
    (key : StmtIn × ChallengeNode plainRoles protocol) (table : AnswerTable StmtIn protocol) :
      Prop :=
  let p := plainTablePrefix protocol (fun n => table (key.1, n)) key.2
  B key.1 p.spine p.history (table key)

private theorem badPlainEntry_resample_bound
    [DecidableEq (StmtIn × ChallengeNode plainRoles protocol)] [∀ q, SampleableType (challengeSpec
      plainRoles protocol
      q)]
    (B : ∀ (_stmt : StmtIn) {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)),
      PartialTranscriptAt plainRoles pathPrefix → Move plainRoles a → Prop)
    (ε : ChallengeNode plainRoles protocol → ENNReal)
    (key : StmtIn × ChallengeNode plainRoles protocol) (table : AnswerTable StmtIn protocol)
    (bound : ∀ a next (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner plainRoles
      a = .receiver)
      (history : PartialTranscriptAt plainRoles pathPrefix),
      Pr{let x ← sampleAt plainRoles (challengeQueryImpl plainRoles protocol) pathPrefix h}[B key.1
        pathPrefix history x] ≤
        ε (spineChallenge plainRoles pathPrefix h)) :
    Pr{let u ← $ᵗ keyedChallengeSpec StmtIn protocol key}[
      badPlainEntry B key (Function.update table key u)] ≤ ε key.2 := by
  let p := plainTablePrefix protocol (fun n => table (key.1, n)) key.2
  have hevent : ∀ u, badPlainEntry B key (Function.update table key u) ↔
      B key.1 p.spine p.history u := by
    intro u
    unfold badPlainEntry
    have hprefix : plainTablePrefix protocol (fun n => Function.update table key u (key.1, n))
      key.2 =
        p := plainTablePrefix_congr protocol key.2 _ _ fun n hn =>
      Function.update_of_ne (fun h => hn (congrArg Prod.snd h)) u table
    rw [hprefix, Function.update_self]
  simp_rw [hevent]
  have h := bound _ _ p.spine key.2.property p.history
  change Pr{let x ←
    sampleAt plainRoles (challengeQueryImpl plainRoles protocol) p.spine key.2.property}[
    B key.1 p.spine p.history x] ≤ ε (spineChallenge plainRoles p.spine key.2.property) at h
  rw [sampleAt_plainTablePrefix, p.node_eq] at h
  exact h

private abbrev PrefixTest (protocol : ProtocolSpec) :=
  ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)),
    PartialTranscriptAt plainRoles pathPrefix → Move plainRoles a → Prop

private def PrefixTest.child {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (B : PrefixTest (.liftBind a next)) (x : Move plainRoles a) :
    PrefixTest (next (plainRoles.toFunB a x)) :=
  fun {_ _} pathPrefix history y => B (.down (plainRoles.toFunB a x) pathPrefix) ⟨⟨x, rfl⟩,
    history⟩ y

private def PrefixTest.Along : (protocol : ProtocolSpec) → PrefixTest protocol → Transcript
    protocol → Prop
  | .pure _, _, _ => False
  | .liftBind a next, B, ⟨x, tr⟩ =>
    (owner plainRoles a = .receiver ∧ B (.root _) ⟨⟩ x) ∨
      Along (next (plainRoles.toFunB a x)) (B.child x) tr

private theorem PrefixTest.Along.exists_entry (protocol : ProtocolSpec) (B : PrefixTest protocol)
    (tr : Transcript protocol) (table : NodeTable protocol)
    (hit : ∀ e ∈ tr.challengeEntries, table e.1 = e.2)
    (bad : PrefixTest.Along protocol B tr) :
    ∃ e ∈ tr.challengeEntries,
      let p := plainTablePrefix protocol table e.1
      B p.spine p.history (table e.1) := by
  induction protocol using FreeM.rec with
  | pure _ => exact bad.elim
  | liftBind a next ih =>
    obtain ⟨x, tr⟩ := tr
    cases a with
    | message X =>
      change Transcript (next x) at tr
      change ∀ e ∈ tr.challengeEntries.map (ChallengeNode.liftEntry
        (roles := plainRoles) (a := PlainPos.message X) (next := next) x), table e.1 = e.2 at hit
      change ∃ e ∈ tr.challengeEntries.map (ChallengeNode.liftEntry
        (roles := plainRoles) (a := PlainPos.message X) (next := next) x), _
      change (TwoParty.Role.sender = .receiver ∧ _) ∨ _ at bad
      obtain ⟨e, he, hb⟩ := ih x (B.child x) tr (fun n =>
        table (ChallengeNode.child (roles := plainRoles) (a := PlainPos.message X) (next := next)
          x n))
        (fun e he => hit (ChallengeNode.liftEntry x e) (List.mem_map_of_mem he))
        (bad.resolve_left (fun h => nomatch h.1))
      refine ⟨ChallengeNode.liftEntry x e, List.mem_map_of_mem he, ?_⟩
      obtain ⟨⟨q, h⟩, value⟩ := e
      simp only [ChallengeNode.liftEntry, ChallengeNode.child, Function.Embedding.coeFn_mk,
        plainTablePrefix, PlainTablePrefix.prepend, Node.position]
      exact hb
    | challenge C =>
      change Transcript (next ()) at tr
      let root : ChallengeNode plainRoles (.liftBind (PlainPos.challenge C) next) := ⟨.inl ⟨⟩, rfl⟩
      let lift := ChallengeNode.liftEntry (roles := plainRoles) (a := PlainPos.challenge C)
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
          table (ChallengeNode.child (roles := plainRoles) (a := PlainPos.challenge C)
            (next := next) () n))
          (fun e he => hit (lift e) (List.mem_cons_of_mem _ (List.mem_map_of_mem he))) h
        refine ⟨lift e, List.mem_cons_of_mem _ (List.mem_map_of_mem he), ?_⟩
        obtain ⟨⟨q, hq⟩, value⟩ := e
        simp only [lift, ChallengeNode.liftEntry, ChallengeNode.child, Function.Embedding.coeFn_mk,
          plainTablePrefix, PlainTablePrefix.prepend]
        rw [show table ⟨.inl ⟨⟩, rfl⟩ = x from hx]
        exact hb

private def flipTest
    (G : ∀ {t}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt plainRoles pathPrefix
      → Prop) :
    PrefixTest protocol :=
  fun {_ _} pathPrefix history x => ¬ G pathPrefix history ∧
    G (pathPrefix.comp (.down (plainRoles.toFunB _ x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles pathPrefix history x)

private theorem escapeAlong_toPrefixTest (protocol : ProtocolSpec)
    (G : ∀ {t}, (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt plainRoles pathPrefix
      → Prop)
    (tr : Transcript protocol) (bad : EscapeAlong plainRoles protocol G tr) :
    PrefixTest.Along protocol (flipTest G) tr := by
  induction protocol using FreeM.rec with
  | pure _ => exact bad
  | liftBind a next ih =>
    obtain ⟨x, tr⟩ := tr
    rw [EscapeAlong] at bad
    rw [PrefixTest.Along]
    exact bad.imp id (ih (plainRoles.toFunB a x) _ tr)

namespace StateFunction

variable {language : Set StmtIn} {accepts : StmtIn → Transcript protocol →
    Prop}

/-- Holds when the key's statement is outside the input language and the table's answer
changes the state from false to true at that key's challenge prefix. -/
@[no_expose] def badKey (F : StateFunction plainRoles protocol StmtIn language
    accepts)
    (key : StmtIn × ChallengeNode plainRoles protocol) (table : AnswerTable StmtIn protocol) :
      Prop :=
  key.1 ∉ language ∧
    badPlainEntry (fun stmt => flipTest (fun pathPrefix history => F.toFun pathPrefix history
      stmt)) key table

/-- The probability that a key is bad after uniform resampling is at most its node
error, with all other table entries fixed. -/
theorem badKey_resample_bound
    [DecidableEq (StmtIn × ChallengeNode plainRoles protocol)] [∀ q, SampleableType (challengeSpec
      plainRoles protocol
      q)]
    {F : StateFunction plainRoles protocol StmtIn language accepts}
    {ε : ChallengeNode plainRoles protocol → ENNReal}
    (bounded : ∀ stmt ∉ language,
      ∀ (a : PlainPos) (next : PlainPoly.B a → ProtocolSpec)
        (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner plainRoles a = .receiver)
        (history : PartialTranscriptAt plainRoles pathPrefix),
        Pr{let x ←
            sampleAt plainRoles (challengeQueryImpl plainRoles protocol)
              pathPrefix h}[¬ F.toFun pathPrefix history stmt ∧
            F.toFun (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
              (PartialTranscriptAt.snoc plainRoles pathPrefix history x) stmt] ≤
          ε (spineChallenge plainRoles pathPrefix h))
    (key : StmtIn × ChallengeNode plainRoles protocol) (table : AnswerTable StmtIn protocol) :
    Pr{let u ← $ᵗ keyedChallengeSpec StmtIn protocol key}[
      F.badKey key (Function.update table key u)] ≤ ε key.2 := by
  by_cases hl : key.1 ∈ language
  · simp [badKey, hl]
  · simp only [badKey, hl, not_false_eq_true, true_and]
    exact badPlainEntry_resample_bound _ _ key table (bounded key.1 hl)

/-- An accepted transcript for a statement outside the input language contains a bad answer
in every table that agrees with the transcript's challenge entries. -/
theorem exists_badKey (F : StateFunction plainRoles protocol StmtIn language
    accepts)
    {stmt : StmtIn} {tr : Transcript protocol} (table : AnswerTable StmtIn protocol)
    (hit : ∀ e ∈ tr.challengeEntries, table (stmt, e.1) = e.2)
    (hl : stmt ∉ language) (hv : accepts stmt tr) :
    ∃ e ∈ tr.challengeEntries, F.badKey (stmt, e.1) table := by
  obtain ⟨e, he, hb⟩ := PrefixTest.Along.exists_entry protocol
    (flipTest fun pathPrefix history => F.toFun pathPrefix history stmt) tr (fun q => table (stmt,
      q))
    hit (escapeAlong_toPrefixTest protocol _ tr (F.escapeAlong plainRoles hl hv))
  exact ⟨e, he, hl, hb⟩

end StateFunction

namespace KnowledgeStateFunction

variable {WitIn : StmtIn → Type} {W : StmtIn → Transcript protocol → Type}
  {relIn : ∀ stmt, WitIn stmt → Prop}
  {validOutput : ∀ stmt tr, W stmt tr → Prop}

private theorem badChallengeAlong_toPrefixTest
    (F : KnowledgeStateFunction plainRoles protocol StmtIn W WitIn relIn validOutput)
    (stmt : StmtIn) (tr : Transcript protocol) (w : W stmt tr)
      (bad : F.BadChallengeAlong stmt tr w) :
    PrefixTest.Along protocol (fun pathPrefix history x => x ∈ F.badChallenge pathPrefix history
      stmt) tr := by
  induction protocol using FreeM.rec generalizing WitIn with
  | pure _ => exact bad
  | liftBind a next ih =>
    obtain ⟨x, tr⟩ := tr
    rw [PrefixTest.Along]
    obtain ⟨h, hprev, hnext⟩ | h := (F.badChallengeAlong_liftBind stmt x tr w).mp bad
    · exact Or.inl ⟨h, _, hprev, hnext⟩
    · exact Or.inr (ih (plainRoles.toFunB a x) (F.child x) tr w h)

/-- Holds when the table's answer belongs to the
knowledge state function's bad challenge set at that key's challenge prefix. -/
@[no_expose] def badKey
    (F : KnowledgeStateFunction plainRoles protocol StmtIn W WitIn relIn validOutput)
    (key : StmtIn × ChallengeNode plainRoles protocol) (table : AnswerTable StmtIn protocol) :
      Prop :=
  badPlainEntry (fun stmt {_ _} pathPrefix history x => x ∈ F.badChallenge pathPrefix history
      stmt) key table

/-- The probability that a key is bad for the knowledge state function after uniform
resampling is at most its node error, with all other table entries fixed. -/
theorem badKey_resample_bound
    [DecidableEq (StmtIn × ChallengeNode plainRoles protocol)] [∀ q, SampleableType (challengeSpec
      plainRoles protocol
      q)]
    {F : KnowledgeStateFunction plainRoles protocol StmtIn W WitIn relIn validOutput}
    {ε : ChallengeNode plainRoles protocol → ENNReal}
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles protocol) ε)
    (key : StmtIn × ChallengeNode plainRoles protocol) (table : AnswerTable StmtIn protocol) :
    Pr{let u ← $ᵗ keyedChallengeSpec StmtIn protocol key}[
      F.badKey key (Function.update table key u)] ≤ ε key.2 :=
  badPlainEntry_resample_bound _ _ key table (bounded key.1)

/-- If backward extraction gives no valid input witness for a statement
with a valid output witness, every table that agrees with the transcript has a bad key
among those transcript entries. -/
theorem exists_badKey
    (F : KnowledgeStateFunction plainRoles protocol StmtIn W WitIn relIn validOutput)
    {stmt : StmtIn} {tr : Transcript protocol} (table : AnswerTable StmtIn protocol)
    (hit : ∀ e ∈ tr.challengeEntries, table (stmt, e.1) = e.2)
    (w : W stmt tr) (hv : validOutput stmt tr w)
    (hf : ∀ wit ∈ F.extractAlong stmt tr w, ¬ relIn stmt wit) :
    ∃ e ∈ tr.challengeEntries, F.badKey (stmt, e.1) table := by
  obtain ⟨e, he, hb⟩ := PrefixTest.Along.exists_entry protocol
    (fun pathPrefix history x => x ∈ F.badChallenge pathPrefix history stmt) tr (fun q => table
      (stmt, q)) hit
    (badChallengeAlong_toPrefixTest F stmt tr w
      (F.extraction_failure_implies_badChallengeAlong stmt tr w hv hf))
  exact ⟨e, he, hb⟩

end KnowledgeStateFunction

end Interactive
