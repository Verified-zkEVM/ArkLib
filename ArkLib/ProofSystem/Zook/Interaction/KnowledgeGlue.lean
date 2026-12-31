/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents

/-! # ZOOK: a consequence rule for round-by-round knowledge soundness

`rbrKnowledgeSoundnessUsing_of_imp` is the consequence rule for an oracle verifier whose relations
read the claim and the witness: the input relation may be weakened and the output relation
strengthened, along maps of the witnesses. The rule is not specific to ZOOK. -/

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

/-- The consequence rule of round-by-round knowledge soundness: map the input witness forwards
and the output witness backwards. -/
theorem rbrKnowledgeSoundnessUsing_of_imp {WitIn WitIn' WitOut WitOut' : Type}
    {relIn : Set ((StmtIn × In.Data) × WitIn)} {relIn' : Set ((StmtIn × In.Data) × WitIn')}
    {relOut : Set (OracleVerifier.Output StmtOut Out × WitOut)}
    {relOut' : Set (OracleVerifier.Output StmtOut Out × WitOut')}
    (fIn : StmtIn × In.Data → WitIn → WitIn') (fOut : WitOut' → WitOut)
    (hIn : ∀ x w, (x, w) ∈ relIn → (x, fIn x w) ∈ relIn')
    (hOut : ∀ y w, (y, w) ∈ relOut' → (y, fOut w) ∈ relOut)
    (h : V.rbrKnowledgeSoundnessUsing draw relIn relOut ε) :
    V.rbrKnowledgeSoundnessUsing draw relIn' relOut' ε := by
  obtain ⟨F, hF⟩ := (V.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mp h
  refine (V.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨(F.comap id fIn (fun _ _ w ↦ fOut w)
        (validOutput' := fun x tr (w : WitOut') ↦ V.validAcceptance x tr {out | (out, w) ∈ relOut'})
        (fun _ _ w ⟨out, hdec, hw⟩ ↦ ⟨out, hdec, hOut out w hw⟩)).weakenInput
        (fun x w ⟨v, hv, e⟩ ↦ e ▸ hIn x v hv),
      fun x ↦ (hF x).comap.weakenInput⟩

end Zook

end Whir
