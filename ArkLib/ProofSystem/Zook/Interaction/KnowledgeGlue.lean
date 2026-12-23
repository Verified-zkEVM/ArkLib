/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.Interactive.Security.RoundByRound.SoundnessOfKnowledge

/-! # ZOOK: rules for round-by-round knowledge soundness

Three rules for round-by-round knowledge soundness of an oracle verifier whose relations read the
claim and the witness. None is specific to ZOOK.

* `rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing`: knowledge soundness gives soundness for the
  languages of the relations.
* `rbrKnowledgeSoundnessUsing_of_imp`: the input relation may be weakened and the output relation
  strengthened, along maps of the witnesses.
* `rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`: soundness gives knowledge soundness, with an
  extractor that chooses a witness. The notion bounds no running time, so it does not tell such an
  extractor from one that computes.
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped ENNReal

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type} {In Out : OracleBundle}
  {V : OracleVerifier protocol StmtIn StmtOut In Out}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}

/-- Round-by-round knowledge soundness gives round-by-round soundness for the languages of the
relations. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing {WitIn WitOut : Type}
    {relIn : StmtIn × In.Data → WitIn → Prop}
    {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}
    (h : V.rbrKnowledgeSoundnessUsing relIn (fun _ _ ↦ relOut) draw ε) :
    V.rbrSoundnessUsing {x | ∃ w, relIn x w} {y | ∃ w, relOut y w} draw ε := by
  rw [OracleVerifier.rbrSoundnessUsing_iff]
  obtain ⟨F, bound⟩ := (V.rbrKnowledgeSoundnessUsing_iff ..).mp h
  refine ⟨{ toFun := fun q hist s ↦ ∃ w, F.toFun s q hist w
            emptyTranscript := ?_
            proverMove := ?_
            fullTranscript := ?_ }, ?_⟩
  · rintro s ⟨w, hw⟩
    obtain ⟨wi, -, hrel⟩ := F.emptyTranscript s w hw
    exact ⟨wi, hrel⟩
  · rintro a k q hist s hs hn x ⟨w, hw⟩
    exact hn ⟨_, F.proverMove q hist s hs x w hw⟩
  · rintro q hist s hn ⟨out, hdec, w, hw⟩
    exact hn ⟨_, F.fullTranscript q hist s w ⟨out, hdec, hw⟩⟩
  · intro s _ a k q hr hist
    refine le_trans (prEvent_mono _ _ _ ?_) (bound s a k q hr hist)
    rintro c ⟨hn, w, hw⟩
    exact ⟨w, fun hg ↦ hn ⟨_, hg⟩, hw⟩

/-- The consequence rule of round-by-round knowledge soundness: map the input witness forwards
and the output witness backwards. -/
theorem rbrKnowledgeSoundnessUsing_of_imp {WitIn WitIn' WitOut WitOut' : Type}
    {relIn : StmtIn × In.Data → WitIn → Prop} {relIn' : StmtIn × In.Data → WitIn' → Prop}
    {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}
    {relOut' : OracleVerifier.Output StmtOut Out → WitOut' → Prop}
    (fIn : StmtIn × In.Data → WitIn → WitIn') (fOut : WitOut' → WitOut)
    (hIn : ∀ x w, relIn x w → relIn' x (fIn x w))
    (hOut : ∀ y w, relOut' y w → relOut y (fOut w))
    (h : V.rbrKnowledgeSoundnessUsing relIn (fun _ _ ↦ relOut) draw ε) :
    V.rbrKnowledgeSoundnessUsing relIn' (fun _ _ ↦ relOut') draw ε := by
  obtain ⟨F, hF⟩ := (V.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp h
  refine (V.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨(F.comap id fIn (fun _ _ w ↦ fOut w)
        (validOutput' := fun x tr (w : WitOut') ↦ V.validAcceptance x tr {out | relOut' out w})
        (fun _ _ w ⟨out, hdec, hw⟩ ↦ ⟨out, hdec, hOut out w hw⟩)).weakenInput
        (fun x w ⟨v, hv, e⟩ ↦ e ▸ hIn x v hv),
      fun x ↦ (hF x).comap.weakenInput⟩

/-- Round-by-round soundness gives round-by-round knowledge soundness for relations with these
languages. The extractor chooses a witness of the input relation. -/
theorem rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing {WitIn WitOut : Type}
    [Nonempty WitIn]
    {relIn : StmtIn × In.Data → WitIn → Prop}
    {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}
    (h : V.rbrSoundnessUsing {x | ∃ w, relIn x w} {y | ∃ w, relOut y w} draw ε) :
    V.rbrKnowledgeSoundnessUsing relIn (fun _ _ ↦ relOut) draw ε :=
  rbrKnowledgeSoundnessUsing_of_imp (fun x (_ : Unit) ↦ Classical.epsilon (relIn x))
    (fun _ ↦ ()) (fun _ _ hx ↦ Classical.epsilon_spec hx) (fun _ w hw ↦ ⟨w, hw⟩)
    (OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing h)

end Zook

end Whir
