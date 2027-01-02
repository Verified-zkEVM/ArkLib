/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TranslatedProver
import ArkLib.Interactive.FiatShamir.DuplexSponge.ChallengeSampler

/-!
# Executable acceptance checks for `d2sProver` and `codecBridge`

Exercises all six computable duplex-to-standard prover definitions outside any `noncomputable`
section with a non-injective projection decoder (`decode #v[c, r] = c`) and an `O(1)` executable
fiber sampler that avoids enumerating the decoder fiber. Also checks:

1. `SamplesUniformPreimages` for the direct projection sampler.
2. Fresh squeeze vs repeated squeeze through `d2sProgram` (output, 1 vs 2 keyed queries, and equal
   private-coin consumption).
3. Direct `codecBridge` execution on keys `a, a, b` with controlled coins (first two words match,
   `b` consumes the next fresh draw, exact query and draw counts).
-/

namespace Interactive.Tests.DuplexSpongeD2SExecutable

open Interactive.DuplexSponge OracleComp OracleSpec MeasureTheory
open Interaction.TwoParty.Lens
open scoped ENNReal

/-! ## Non-injective projection codec and direct `O(1)` sampler -/

private instance : SpongeSize Bool where
  N := 3
  R := 1

private instance : SpongeUnit Bool where
  zero := false

private abbrev Word := Vector Bool 2

/-- One message bit, followed by one challenge bit encoded inside a two-bit word. -/
private abbrev projProtocol : ProtocolSpec :=
  .message Bool fun _ => .challenge Bool .done

/-- Encode a message bit as `#v[m]`, and decode a two-bit word by projecting its first bit. -/
private def projCodec : Codec projProtocol Bool where
  messageSize _ := 1
  challengeSize _ := 2
  encode := fun ⟨node, h⟩ m =>
    match node with
    | .inl _ => #v[m]
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => some (word[0]'(by decide))
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse_encode := fun ⟨node, h⟩ _ =>
    match node with
    | .inl _ => rfl
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  encode_of_parse_eq_some := fun ⟨node, h⟩ v _ hp =>
    match node with
    | .inl _ => by
      ext i hi
      have : i = 0 := by omega
      subst this
      simp [(Option.some.inj hp).symm]
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v[0]'(by decide)
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ c =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => ⟨#v[c, false], rfl⟩
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private instance : DecidableEq (ChallengeNode plainRoles projProtocol) := fun a b =>
  match a, b with
  | ⟨.inl _, ha⟩, _ => nomatch ha
  | _, ⟨.inl _, hb⟩ => nomatch hb
  | ⟨.inr ⟨m₁, .inl _⟩, _⟩, ⟨.inr ⟨m₂, .inl _⟩, _⟩ =>
    match (m₁ : Bool), (m₂ : Bool) with
    | false, false => isTrue rfl
    | true, true => isTrue rfl
    | false, true => isFalse (fun h => by cases h)
    | true, false => isFalse (fun h => by cases h)
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩, _ => nomatch n
  | _, ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => nomatch n

/-- Sample a uniform preimage of `c` under `v ↦ v[0]` by drawing only the unconstrained second
coordinate, without enumerating the fiber. -/
private def projSampler : ChallengeSampler projProtocol projCodec where
  sample node challenge :=
    match node with
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => do
      let free ← $ᵗ Bool
      pure ⟨#v[challenge, free], rfl⟩
    | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => nomatch n

/-- The direct `O(1)` sampler matches `preimageSampler` exactly at every challenge node. -/
theorem projSampler_samplesUniformPreimages :
    SamplesUniformPreimages projCodec projSampler := by
  intro node challenge
  rcases node with ⟨node, h⟩
  match node with
  | .inl _ => exact nomatch h
  | .inr ⟨m, .inl ()⟩ =>
    classical
    let chNode : ChallengeNode plainRoles projProtocol := ⟨.inr ⟨m, .inl ()⟩, h⟩
    let : MeasurableSpace (Vector Bool (projCodec.challengeSize chNode)) := ⊤
    let : MeasurableSpace Word := ⊤
    have h0lt : 0 < projCodec.challengeSize chNode := by simp [projCodec]
    have h1lt : 1 < projCodec.challengeSize chNode := by simp [projCodec]
    rw [evalDistEq_iff_evalDist_eq]
    apply Measure.ext_of_singleton
    intro w
    have hcard : Fintype.card
        (UniformPreimage.Preimage (projCodec.decode chNode) challenge) = 2 := by
      let e : UniformPreimage.Preimage (projCodec.decode chNode) challenge ≃ Bool :=
        { toFun := fun x => x.val[1]'h1lt
          invFun := fun b => ⟨#v[challenge, b], rfl⟩
          left_inv := fun ⟨v, hv⟩ => by
            apply Subtype.ext
            ext i hi
            match i with
            | 0 => exact hv.symm
            | 1 => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]
      decide
    have hright : 𝒟[preimageSampler projCodec chNode challenge] {w} =
        if w[0]'h0lt = challenge then (2 : ℝ≥0∞)⁻¹ else 0 := by
      unfold preimageSampler
      rw [UniformPreimage.sampleUniformPreimage_apply]
      have hcard' : (Fintype.card
          (UniformPreimage.Preimage (projCodec.decode chNode) challenge) : ℝ≥0∞) = 2 := by
        exact_mod_cast hcard
      convert_to (if projCodec.decode chNode w = challenge then
        (Fintype.card (UniformPreimage.Preimage (projCodec.decode chNode) challenge) : ℝ≥0∞)⁻¹
        else 0) = if w[0]'h0lt = challenge then (2 : ℝ≥0∞)⁻¹ else 0
      rw [hcard']
      rfl
    have hleft :
        𝒟[Subtype.val <$> projSampler.sample chNode challenge] {w} =
        if w[0]'h0lt = challenge then (2 : ℝ≥0∞)⁻¹ else 0 := by
      let f : Bool → Vector Bool (projCodec.challengeSize chNode) :=
        fun free => #v[(challenge : Bool), free]
      have hprog : Subtype.val <$> projSampler.sample chNode challenge = f <$> ($ᵗ Bool) := by
        change Subtype.val <$> (do
          let free ← $ᵗ Bool
          pure ⟨#v[(challenge : Bool), free], rfl⟩) = _
        rw [map_eq_bind_pure_comp, bind_assoc]
        simp only [pure_bind, Function.comp_def, f]
        exact (LawfulMonad.bind_pure_comp f ($ᵗ Bool))
      rw [hprog, evalDist_map_of_discrete,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hpre :
          (f ⁻¹' {w}) = if w[0]'h0lt = (challenge : Bool) then {w[1]'h1lt} else ∅ := by
        ext free
        dsimp only [Set.mem_preimage, Set.mem_singleton_iff, f]
        split_ifs with h0
        · constructor
          · intro heq
            have h1 := congrArg (fun v : Vector Bool (projCodec.challengeSize chNode) => v[1]'h1lt)
              heq
            exact h1
          · intro hf
            ext i hi
            match i with
            | 0 => exact h0.symm
            | 1 => exact hf
        · simp only [Set.mem_empty_iff_false, iff_false]
          intro heq
          have h0eq := congrArg (fun v : Vector Bool (projCodec.challengeSize chNode) => v[0]'h0lt)
            heq
          exact h0 h0eq.symm
      rw [hpre]
      split_ifs with h0
      · rw [SampleableType.evalDist_uniformSample_singleton]
        simp
      · exact measure_empty
    exact hleft.trans hright.symm
  | .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩ => exact nomatch n

/-! ## Computable callers of all six definitions (outside any `noncomputable` section) -/

private abbrev ambient : OracleSpec PEmpty := []ₒ

private def callBridge :=
  codecBridge (StmtIn := Bool) (δ := 1) projCodec projSampler

private def callTransform {α : Type}
    (program : OracleComp (unifSpec + (ambient + challengeWordSpec Bool Bool 1 projCodec)) α) :=
  codecTransform (ι := PEmpty) (ambient := ambient) (StmtIn := Bool) (δ := 1)
    projCodec projSampler program

private def callAlgo {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle Bool Bool)) α) :=
  d2sAlgo (ι := PEmpty) (ambient := ambient) (StmtIn := Bool) (δ := 1)
    projCodec projSampler program

private def callAlgoTotal {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle Bool Bool)) α) :=
  d2sAlgoTotal (ι := PEmpty) (ambient := ambient) (StmtIn := Bool) (δ := 1)
    projCodec projSampler program

private def callProgram {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle Bool Bool)) α) :=
  d2sProgram (ι := PEmpty) (ambient := ambient) (StmtIn := Bool) (δ := 1)
    projCodec projSampler program

private def callProver
    {ProverOut : Transcript (ProtocolSpec.narg (DuplexSponge.Proof Bool 1 projProtocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle Bool Bool) Bool
      (ProtocolSpec.narg (DuplexSponge.Proof Bool 1 projProtocol)) ProverOut) :=
  d2sProver (ι := PEmpty) (ambient := ambient) (StmtIn := Bool) (δ := 1)
    projCodec projSampler adv

/-! ## Direct `codecBridge` test on keys `a, a, b` with controlled coins -/

private structure BridgeState where
  coins : List Bool
  draws : Nat
  queries : Nat
  deriving Repr, BEq

private def challengeNode (m : Bool) : ChallengeNode plainRoles projProtocol :=
  ⟨.inr ⟨m, .inl ()⟩, rfl⟩

private def keyA : Bool × Vector Bool 1 × ChallengeNode plainRoles projProtocol :=
  (false, #v[false], challengeNode false)

private def keyB : Bool × Vector Bool 1 × ChallengeNode plainRoles projProtocol :=
  (false, #v[false], challengeNode true)

private def answerFor (key : Bool × Vector Bool 1 × ChallengeNode plainRoles projProtocol) :
    Move plainRoles (key.2.2.val.position projProtocol) :=
  match key with
  | (_, _, ⟨.inl _, h⟩) => nomatch h
  | (_, _, ⟨.inr ⟨m, .inl ()⟩, _⟩) => !(m : Bool)
  | (_, _, ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩) => nomatch n

private def drawCoin (coins : List Bool) (n : Nat) : Fin (n + 1) × List Bool :=
  -- `FinEnum Bool` maps index `0` to `true` and `1` to `false`, so encode `b` directly.
  match coins with
  | b :: rest =>
    (if b then ⟨0, Nat.succ_pos n⟩ else ⟨1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, rest)
  | [] => (⟨0, Nat.succ_pos n⟩, [])

private def bridgeTestHandler :
    QueryImpl (TraceTransform.targetSpec Bool Bool 1 projProtocol + unifSpec)
      (StateM BridgeState) where
  toFun
  | .inl key => fun st => (answerFor key, { st with queries := st.queries + 1 })
  | .inr n => fun st =>
    let (val, rest) := drawCoin st.coins n
    (val, { st with coins := rest, draws := st.draws + 1 })

run_cmd do
  let program : OracleComp (TraceTransform.targetSpec Bool Bool 1 projProtocol + unifSpec)
      ((Bool × Word) × (Bool × Word) × (Bool × Word)) := do
    let (r₁, m₁) ← (callBridge keyA).run []
    let (r₂, m₂) ← (callBridge keyA).run m₁
    let (r₃, _) ← (callBridge keyB).run m₂
    pure (r₁, r₂, r₃)
  let ((r₁, r₂, r₃), st) := (simulateQ bridgeTestHandler program).run
    { coins := [false, true], draws := 0, queries := 0 }
  unless r₁ == (true, #v[true, false]) do
    throwError "unexpected first reply for keyA: {repr r₁}"
  unless r₂ == r₁ do
    throwError "repeated keyA did not reuse memoized word: {repr r₂} vs {repr r₁}"
  unless r₃ == (false, #v[false, true]) do
    throwError "keyB did not consume the next fresh coin draw: {repr r₃}"
  unless st.queries == 3 do
    throwError "expected 3 keyed queries for (a, a, b), got {st.queries}"
  unless st.draws == 2 do
    throwError "expected 2 coin draws for (a, a, b), got {st.draws}"

/-! ## Fresh squeeze vs repeated squeeze through `d2sProgram` -/

private structure ProgramState where
  coins : List Bool
  draws : Nat
  keyed : Nat
  deriving Repr, BEq

private def saltedAnswer
    (q : Bool × ChallengeNode plainRoles (saltedProtocol Bool 1 projProtocol)) :
    keyedChallengeSpec Bool (saltedProtocol Bool 1 projProtocol) q :=
  match q with
  | (_, ⟨.inl (), h⟩) => nomatch h
  | (_, ⟨.inr ⟨_, .inl _⟩, h⟩) => nomatch h
  | (_, ⟨.inr ⟨_, .inr ⟨_, .inl ()⟩⟩, _⟩) => true
  | (_, ⟨.inr ⟨_, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩, _⟩) => nomatch n

private def programTestHandler :
    QueryImpl (unifSpec + (ambient + keyedChallengeSpec Bool (saltedProtocol Bool 1 projProtocol)))
      (StateM ProgramState) where
  toFun
  | .inl n => fun st =>
    let (val, rest) := drawCoin st.coins n
    (val, { st with coins := rest, draws := st.draws + 1 })
  | .inr (.inl q) => nomatch q
  | .inr (.inr q) => fun st => (saltedAnswer q, { st with keyed := st.keyed + 1 })

private def spongeProgram (repeatSqueeze : Bool) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle Bool Bool))
      (CanonicalSpongeState Bool × Option (CanonicalSpongeState Bool)) := do
  let cap : Vector Bool 2 ← query (spec := unifSpec + (ambient + duplexSpongeOracle Bool Bool))
    (.inr (.inr (.inl false)))
  let sSalt : CanonicalSpongeState Bool := #v[false, cap[0]'(by decide), cap[1]'(by decide)]
  let oSalt : CanonicalSpongeState Bool ←
    query (spec := unifSpec + (ambient + duplexSpongeOracle Bool Bool))
      (.inr (.inr (.inr (.inl sSalt))))
  let sMsg : CanonicalSpongeState Bool := #v[false, oSalt[1]'(by decide), oSalt[2]'(by decide)]
  let out₁ : CanonicalSpongeState Bool ←
    query (spec := unifSpec + (ambient + duplexSpongeOracle Bool Bool))
      (.inr (.inr (.inr (.inl sMsg))))
  if repeatSqueeze then
    let out₂ : CanonicalSpongeState Bool ←
      query (spec := unifSpec + (ambient + duplexSpongeOracle Bool Bool))
        (.inr (.inr (.inr (.inl sMsg))))
    pure (out₁, some out₂)
  else
    pure (out₁, none)

run_cmd do
  -- Two capacity bits give three distinct capacities: `cap = #v[false, false]` (coins 0–1),
  -- `oSalt.cap = #v[false, true]` (coins 2–4), and `out₁.cap = #v[true, false]` (coins 6–7,
  -- after coin 5 draws the free bit of `projSampler`), so `sMsg` never forks on either call.
  let initCoins : List Bool := [false, false, true, false, true, true, true, false]
  let ((out₁A, out₂A), stA) :=
    (simulateQ programTestHandler (callProgram (spongeProgram false))).run
      { coins := initCoins, draws := 0, keyed := 0 }
  let ((out₁B, out₂B), stB) :=
    (simulateQ programTestHandler (callProgram (spongeProgram true))).run
      { coins := initCoins, draws := 0, keyed := 0 }
  unless out₂A.isNone && out₂B == some out₁B && out₁A == out₁B do
    let msgA := (repr out₁A, repr out₂A, repr stA)
    let msgB := (repr out₁B, repr out₂B, repr stB)
    throwError "unexpected squeeze outputs: {msgA} vs {msgB}"
  unless stA.keyed == 1 && stB.keyed == 2 do
    throwError "expected 1 vs 2 keyed queries, got {stA.keyed} vs {stB.keyed}"
  unless stA.draws == stB.draws do
    throwError "expected equal coin draws, got {stA.draws} vs {stB.draws}"

end Interactive.Tests.DuplexSpongeD2SExecutable
