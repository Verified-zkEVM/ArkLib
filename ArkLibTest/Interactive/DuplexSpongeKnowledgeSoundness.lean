/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Aleksei Voskresenskii
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness

/-!
# Single-salt duplex-sponge Fiat–Shamir knowledge soundness

The source protocol has one Boolean challenge. Statements range over a type `S`, and a
predicate `good : S → Bool` marks the true statements. The verifier accepts a true statement
unconditionally and accepts a false statement exactly when the challenge is false.

We test the uniform composition theorem with local knowledge error `1/2`, one salt unit
and an unbiased codec over a polymorphic sponge alphabet. The resulting knowledge error
is the sum of `(Q + 1) * (1/2)` and the capacity collision bound.

The source knowledge state function and its local bound are parameters of the test.
We also check that the state-restoration extractor makes zero queries for arbitrary logs.

Authors: Alexander Hicks, Aleksei Voskresenskii

Parts of this file were produced with Codex (OpenAI) and Gemini (Google).
-/

namespace Interactive.Tests.DuplexSpongeKnowledgeSoundness

open Interactive.DuplexSponge OracleComp OracleSpec Interaction PFunctor FreeM
  Interaction.TwoParty.Lens
open scoped ENNReal

attribute [local instance] sampleableSaltedProtocol

/-! ## Statements, witnesses and ambient queries -/

private abbrev ambient : OracleSpec PEmpty.{1} := []ₒ

/-- A true statement together with the witness `true`. -/
private def inputRelation {S : Type} (good : S → Bool) : Set (S × Bool) :=
  {p | good p.1 = true ∧ p.2 = true}

private def outputRelation : Set (Unit × Unit) := Set.univ

private def ambientCounts (_ : PEmpty.{1}) : Prop := False

private instance : DecidablePred ambientCounts :=
  fun _ => isFalse id

/-! ## A single Boolean challenge -/

private abbrev schedule : StaticProtocol := .challenge Bool .done

private abbrev base : ProtocolSpec := schedule.toProtocol

example : base = .challenge Bool .done := rfl

example (U : Type) :
    saltedProtocol U 1 base = .message (Vector U 1) fun _ => base := rfl

private abbrev challenge : ChallengeNode plainRoles base := ⟨.inl ⟨⟩, rfl⟩

private theorem challenge_eq (c : ChallengeNode plainRoles base) : c = challenge := by
  obtain ⟨(⟨⟩ | ⟨_, impossible⟩), _⟩ := c
  · rfl
  · nomatch impossible

private instance (c : ChallengeNode plainRoles base) :
    SampleableType (challengeSpec plainRoles base c) := by
  rw [challenge_eq c]
  exact (inferInstance : SampleableType Bool)

private instance : DecidableEq (ChallengeNode plainRoles base) :=
  fun a b => isTrue ((challenge_eq a).trans (challenge_eq b).symm)

private theorem card_le (path : Path base) :
    (challengeNodesOn plainRoles base path).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a _ b _
  exact (challenge_eq a).trans (challenge_eq b).symm

/-! ## Source verifier -/

private def check (stmt coin : Bool) : Option Unit :=
  if stmt || !coin then some () else none

example (coin : Bool) : check true coin = some () := rfl

example : check false false = some () := rfl

example : check false true = none := rfl

private def verifier {S : Type} (good : S → Bool) :
    Interactive.Verifier ambient base S Unit :=
  ⟨fun stmt tr => OptionT.mk (pure (check (good stmt) tr.1))⟩

private abbrev SourceState {S : Type} (good : S → Bool)
    (world : StatefulOracle unifSpec ambient) :=
  KnowledgeStateFunction plainRoles base S (fun _ _ => Unit) (fun _ => Bool)
    (fun stmt wit => (stmt, wit) ∈ inputRelation good)
    fun stmt tr w =>
      (verifier good).validAcceptance world stmt tr {t | (t, w) ∈ outputRelation}

/-! ## State-restoration extraction query budget -/

-- The extractor is pure for every transcript and every pair of query logs.
example (U : Type) (good : Bool → Bool) (world : StatefulOracle unifSpec ambient)
    (F : SourceState good world) (stmt : Bool)
    (path : Path (saltedProtocol U 1 base))
    (tr : TranscriptAt plainRoles (saltedProtocol U 1 base) path)
    (w : Unit)
    (log : (ambient + keyedChallengeSpec Bool (saltedProtocol U 1 base)).QueryLog)
    (aux : ambient.QueryLog) :
    ∃ result : Option Bool,
      ((prependSaltSRExtractor (ambient := ambient) (U := U) (δ := 1) F).extract
        stmt path tr w log aux).run = pure result := by
  cases path
  exact ⟨_, rfl⟩

/-! ## Single-salt knowledge soundness -/

private abbrev argumentProtocol (U : Type) : ProtocolSpec :=
  ProtocolSpec.narg (Interactive.DuplexSponge.Proof U 1 base)

-- The sole challenge contributes `1/2` to the path bound. Both codec biases vanish.
-- The conclusion retains the explicit translated extractor and its cost certificate.
example {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [SampleableType U]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U 1 base))]
    {S : Type} [VCVCompatible S] (good : S → Bool)
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc))
    (hmax : bias.max = 0) (htotal : bias.total = 0)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    {ProverOut : Transcript (argumentProtocol U) → Type}
    (D : S → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := argumentProtocol U) (ProverOut := ProverOut) Unit Unit)
    (F : SourceState good world)
    (bounded : F.LocallyBounded (challengeQueryImpl plainRoles base) (fun _ => 1 / 2))
    (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWithExtractor
      (Verifier.duplexSpongeFiatShamir (verifier good) (StaticCodec.toCodec schedule sc) 1)
      (idealWorldWith (StmtIn := S) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := PEmpty.{1}) (StmtIn := S) (U := U) ambientCounts)
      (inputRelation good) outputRelation Q D
      (d2sExtractor (StaticCodec.toCodec schedule sc)
        (prependSaltSRExtractor (ambient := ambient) (U := U) (δ := 1) F).toNARG)
      ((Q + 1 : ℕ) * (1 / 2 : ℝ≥0∞) +
        ((Q + sc.verifierQueryCount 1 : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U) := by
  have h :=
    Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor_of_rbr_uniform
      (U := U) (StmtIn := S)
      schedule sc haligned hpos bias 1 (verifier good) world ambientCounts
      (inputRelation good) outputRelation D F bounded Q
      (ε := fun _ => 1 / 2) (k := 1) (e := 1 / 2)
      (fun _ => le_rfl) card_le
  simpa [hmax, htotal] using h

end Interactive.Tests.DuplexSpongeKnowledgeSoundness
