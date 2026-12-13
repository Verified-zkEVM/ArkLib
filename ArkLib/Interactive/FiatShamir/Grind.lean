/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
public import ArkLib.Interactive.Security.StateRestoration.Grind

/-!
# Fiat–Shamir with grinding

The Fiat–Shamir transform of the verifier `V.withGrinding g Nonce`
(`ArkLib.Interactive.ProtocolSpec.Grind`) is the argument with grinding. Its random oracle is keyed
by the input statement and a challenge node of the protocol with grinding (`keyedChallengeSpec`).
The node records the prover messages before it, including the nonce sent right before it. Each
answer carries a proof-of-work word next to the challenge, and the verifier rejects unless every
word passes the test of its check `g c`.

## Soundness

The soundness and knowledge soundness bounds are those of `V` with each node error `ε c` scaled by
the pass probability `Pr[(g c).pass w]` of a uniform word `w`: with scaled node error at most `e`
and at most `k` challenges on every path of `p`, the error at budget `Q` is `(Q + k) * e`. With
`ε c ≤ e` and a pass probability of at most `(2 ^ bits)⁻¹` at every node, the error is at most
`(Q + k) * (e * (2 ^ bits)⁻¹)`. The check `GrindingCheck.powWord (b c)` has the pass probability
`(2 ^ b c)⁻¹` (`GrindingCheck.prEvent_powWord_pass`).

## Searching for a nonce

An honest prover with grinding must find, at each challenge node, a nonce whose answer has a
passing word. It tries nonces one after another: each new nonce gives a new key
(`ChallengeNode.replaceInserted_injective`), and the answer at a new key is a fresh uniform draw.
`FiatShamir.searchNonce stmt c nonces` queries the keys of the nonces in `nonces` in order and
stops at the first answer with a passing word. When the nonces are distinct and none of their keys
is in the cache, the search fails with probability exactly `(1 - δ) ^ T`, where `δ` is the pass
probability of the check at `c.original` and `T` is the number of nonces
(`FiatShamir.prEvent_searchNonce_eq_none`). The search may also
start from a cache that holds other keys, which is the situation in the middle of a run. A key
that is already in the cache returns its cached answer and is not a fresh attempt.

The generic part does not depend on grinding: `FiatShamir.searchKeys` queries a list of keys of
any random oracle, and `FiatShamir.prEvent_searchKeys_eq_none` computes the probability that no
answer passes a check when the keys are distinct and fresh.

This file bounds the search at one node. It does not build the full Fiat–Shamir prover with
grinding, which would run the search at every node, or prove its completeness.

## Main definitions

* `FiatShamir.searchKeys`: query keys of a random oracle in order until an answer passes a check.
* `FiatShamir.grindPasses`: the proof-of-work word of a random-oracle answer passes its test.
* `FiatShamir.searchNonce`: the nonce search at one challenge node.

## Main statements

* `Verifier.fiatShamir_soundness_withGrinding`,
  `Verifier.fiatShamir_soundness_withGrinding_of_le_bits`: Fiat–Shamir soundness of
  `V.withGrinding g Nonce` from round-by-round soundness of `V`.
* `Verifier.fiatShamir_knowledgeSoundness_withGrinding`,
  `Verifier.fiatShamir_knowledgeSoundness_withGrinding_of_le_bits`: Fiat–Shamir knowledge
  soundness of `V.withGrinding g Nonce` from round-by-round knowledge soundness of `V`.
* `Verifier.fiatShamir_knowledgeSoundnessWith_withGrinding`: the same for the extractor built from
  a knowledge state function `F` of `V`, which runs `F` along the transcript without grinding.
* `FiatShamir.prEvent_searchKeys_eq_none`: on distinct fresh keys, the search fails with the
  product of the per-key failure probabilities.
* `FiatShamir.prEvent_searchNonce_eq_none`: the nonce search with `T` distinct fresh nonces fails
  with probability `(1 - δ) ^ T`, where `δ` is the pass probability of the check.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

/-! ### Soundness -/

section Soundness

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
  {g : ChallengeNode plainRoles p → GrindingCheck} {Nonce : ChallengeNode plainRoles p → Type}
  {StmtOut : Type}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.withGrinding g Nonce))]
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.withGrinding g Nonce) c)]
  (world : StatefulOracle unifSpec ambient) (V : Verifier ambient p StmtIn StmtOut)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (p.withGrinding g Nonce))) → Prop)
  [DecidablePred counts]

/-- **Fiat–Shamir soundness with grinding.** Let `V` be round-by-round sound with uniform
challenges and error `ε c` at each challenge node `c`, with `ε c * Pr[(g c).pass w] ≤ e`, and let
every path of `p` have at most `k` challenge nodes. Then the Fiat–Shamir transform of
`V.withGrinding g Nonce` is sound with error `(Q + k) * e` at budget `Q`, when every keyed
challenge query counts. -/
theorem Verifier.fiatShamir_soundness_withGrinding [Nonempty world.State] (Q : ℕ)
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.soundness (V.withGrinding g Nonce).fiatShamir (world.prod (.cached _)) counts
      inputLanguage outputLanguage Q ((Q + k : ℕ) * e) :=
  (V.withGrinding g Nonce).fiatShamir_soundness_of_rbrSoundness counts Q world
    (V.rbrSoundness_withGrinding h) hcounts (fun c => hε c.original)
    fun path => (card_challengeNodesOn_insertMessages path).trans_le (hcount _)

/-- **Fiat–Shamir soundness with grinding, minimum bit count.** With `ε c ≤ e` and a pass
probability `Pr[(g c).pass w]` of at most `(2 ^ bits)⁻¹` at every challenge node of `p`, the
Fiat–Shamir transform of `V.withGrinding g Nonce` is sound with error
`(Q + k) * (e * (2 ^ bits)⁻¹)` at budget `Q`. -/
theorem Verifier.fiatShamir_soundness_withGrinding_of_le_bits [Nonempty world.State] (Q : ℕ)
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k bits : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hpass : ∀ c, Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤
      ((2 : ℝ≥0∞) ^ bits)⁻¹)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.soundness (V.withGrinding g Nonce).fiatShamir (world.prod (.cached _)) counts
      inputLanguage outputLanguage Q ((Q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  V.fiatShamir_soundness_withGrinding world counts Q h hcounts
    (fun c => mul_le_mul' (hε c) (hpass c)) hcount

variable {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path (p.withGrinding g Nonce))) → Type}
  {WitIn DecodedWit : Type} {outputRelation : Set (StmtOut × DecodedWit)}

/-- **Fiat–Shamir knowledge soundness with grinding, with the extractor.** Let `F` be a knowledge
state function of `V` with uniform challenges and local error `ε c` at each challenge node `c`
(`bounded`), with `ε c * Pr[(g c).pass w] ≤ e`, and let every path of `p` have at most `k` challenge
nodes. Let the decoder `decode` give, from a valid compiled output witness of an accepted run of
`V.withGrinding g Nonce` on `tr`, a witness that satisfies `relOut` on the transcript without
grinding (`hrel`). Then at every budget `Q` the Fiat–Shamir transform of `V.withGrinding g Nonce`
meets the error `(Q + k) * e` with the extractor that decodes the output witness and runs `F`
backwards along the transcript without grinding (`KnowledgeStateFunction.extractAlong_ofInserted`).
Every keyed prover query counts toward `Q`. -/
theorem Verifier.fiatShamir_knowledgeSoundnessWith_withGrinding [Nonempty world.State]
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path (p.withGrinding g Nonce))) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (F : KnowledgeStateFunction plainRoles p StmtIn W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world.impl stmt tr {t | relOut stmt tr t w})
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding g Nonce)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding g Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith (V.withGrinding g Nonce).fiatShamir
      (world.prod (.cached _)) counts inputRelation outputRelation Q D
      ((F.ofInserted bounded (fun _ x => x.2) (fun c x => (g c).pass x.1)
        ProtocolSpec.InsertBound.withGrinding).srExtractor
        (WitOut := fun _ path => WitOut ⟨path, ()⟩) decode).toNARG ((Q + k : ℕ) * e) := by
  apply ((V.withGrinding g Nonce).fiatShamir_knowledgeSoundness_iff_sr world counts Q
    inputRelation D _ _).mpr
  rw [SRExtractor.toSR_toNARG]
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
    (V := V.withGrinding g Nonce) (world := world) (inputRelation := inputRelation)
    (outputRelation := outputRelation) (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) (readWitness := FiatShamir.srReadOut D)
    (WitOut := fun _ path => WitOut ⟨path, ()⟩) _
    (F.locallyBoundedOfNodes_ofInserted bounded _ _ ProtocolSpec.InsertBound.withGrinding) decode
    hrel hcounts Q
  exact (V.withGrinding g Nonce).srKnowledgeSoundnessWith_mono world counts hs le_rfl
    (srError_le_uniform (fun c => hε c.original)
      fun path => (card_challengeNodesOn_insertMessages path).trans_le (hcount _))

/-- **Fiat–Shamir knowledge soundness with grinding.** Let `V` be round-by-round knowledge sound
with uniform challenges and error `ε c` at each challenge node `c`, with
`ε c * Pr[(g c).pass w] ≤ e`, and let every path of `p` have at most `k` challenge nodes. Let the
decoder `decode` give, from a valid compiled output witness of an accepted run of
`V.withGrinding g Nonce` on `tr`, a witness that satisfies `relOut` on the transcript without
grinding (`hrel`). Then the Fiat–Shamir transform of `V.withGrinding g Nonce` has one extractor
with error `(Q + k) * e` at every budget `Q`, when every keyed prover query counts. The extractor
is that of `Verifier.fiatShamir_knowledgeSoundnessWith_withGrinding`: it decodes the output
witness and runs the extractor of `V` backwards along the transcript without grinding. -/
theorem Verifier.fiatShamir_knowledgeSoundness_withGrinding [Nonempty world.State]
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path (p.withGrinding g Nonce))) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding g Nonce)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding g Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, ε c * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness (V.withGrinding g Nonce).fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation D (fun q => (q + k : ℕ) * e) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨_, V.fiatShamir_knowledgeSoundnessWith_withGrinding world counts D F bounded decode hrel
    hcounts hε hcount⟩

/-- **Fiat–Shamir knowledge soundness with grinding, minimum bit count.** With `ε c ≤ e` and a
pass probability `Pr[(g c).pass w]` of at most `(2 ^ bits)⁻¹` at every challenge node of `p`, the
extractor of `Verifier.fiatShamir_knowledgeSoundness_withGrinding` has error
`(Q + k) * (e * (2 ^ bits)⁻¹)` at every budget `Q`, when every keyed prover query counts. -/
theorem Verifier.fiatShamir_knowledgeSoundness_withGrinding_of_le_bits [Nonempty world.State]
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path (p.withGrinding g Nonce))) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k bits : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding g Nonce)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding g Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hpass : ∀ c, Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤
      ((2 : ℝ≥0∞) ^ bits)⁻¹)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness (V.withGrinding g Nonce).fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation D
        (fun q => (q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  V.fiatShamir_knowledgeSoundness_withGrinding world counts D h decode hrel hcounts
    (fun c => mul_le_mul' (hε c) (hpass c)) hcount

end Soundness

/-! ### Searching for a nonce -/

namespace FiatShamir

section SearchKeys

variable {δ : Type} {spec : OracleSpec.{0, 0} δ}

/-- Query the keys `keys` of a random oracle in order, and return the first key whose answer
passes `ok`, together with that answer. Return `none` when no answer passes. -/
def searchKeys (ok : ∀ t, spec.Range t → Bool) :
    List δ → OracleComp spec (Option ((t : δ) × spec.Range t))
  | [] => pure none
  | t :: ts => do
    let u ← liftM (spec.query t)
    if ok t u then pure (some ⟨t, u⟩) else searchKeys ok ts

variable [DecidableEq δ] [∀ t, SampleableType (spec.Range t)]

/-- One step of the search on a fresh key: the random oracle draws a uniform answer `u`, caches
it, and the search continues from the updated cache unless `u` passes. -/
theorem searchKeys_cons_run (ok : ∀ t, spec.Range t → Bool) (t : δ) (ts : List δ)
    (cache : spec.QueryCache) (ht : cache t = none) :
    (simulateQ spec.randomOracle (searchKeys ok (t :: ts))).run cache =
      ($ᵗ spec.Range t) >>= fun u =>
        (simulateQ spec.randomOracle
          (if ok t u then pure (some ⟨t, u⟩) else searchKeys ok ts)).run
            (cache.cacheQuery t u) := by
  simp [searchKeys, ht]

/-- **A search over fresh keys.** If the keys are distinct and none of them is in the cache, the
search finds no passing answer with probability the product over the keys of the probability
that a uniform answer fails `ok`. -/
theorem prEvent_searchKeys_eq_none (ok : ∀ t, spec.Range t → Bool) :
    ∀ (keys : List δ), keys.Nodup → ∀ (cache : spec.QueryCache), (∀ t ∈ keys, cache t = none) →
      Pr{let r ← (simulateQ spec.randomOracle (searchKeys ok keys)).run cache}[r.1 = none] =
        (keys.map fun t => Pr{let u ← $ᵗ spec.Range t}[ok t u = false]).prod
  | [], _, cache, _ => by simp [searchKeys]
  | t :: ts, hnd, cache, hc => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ t' ∈ ts, cache t' = none := fun t' ht' => hc t' (List.mem_cons_of_mem _ ht')
    have hnext (u : spec.Range t) : ∀ t' ∈ ts, (cache.cacheQuery t u) t' = none :=
      fun t' ht' => (QueryCache.cacheQuery_of_ne _ _ (ne_of_mem_of_not_mem ht' hnot)).trans
        (hrest t' ht')
    rw [searchKeys_cons_run ok t ts cache (hc t List.mem_cons_self), List.map_cons,
      List.prod_cons, ← prEvent_searchKeys_eq_none ok ts hnd' cache hrest]
    refine prEvent_bind_eq_mul_of_ite _ _ (fun u => ok t u = false) _ _ _ fun u => ?_
    cases hu : ok t u
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [prEvent_searchKeys_eq_none ok ts hnd' _ (hnext u),
        prEvent_searchKeys_eq_none ok ts hnd' cache hrest]
    · simp

end SearchKeys

variable {StmtIn : Type} {p : ProtocolSpec} {g : ChallengeNode plainRoles p → GrindingCheck}
  {Nonce : ChallengeNode plainRoles p → Type}

/-- The proof-of-work word of a random-oracle answer at a key of the protocol with grinding passes
the test of the check at the challenge node of the key. -/
def grindPasses (key : StmtIn × ChallengeNode plainRoles (p.withGrinding g Nonce))
    (u : keyedChallengeSpec StmtIn (p.withGrinding g Nonce) key) : Bool :=
  (g key.2.original).pass (cast (ChallengeNode.challengeSpec_withGrinding key.2) u).1

/-- **The nonce search at one challenge node.** Try the nonces `nonces` in order at the challenge
node `c` for the statement `stmt`, and stop at the first answer whose proof-of-work word passes.
The key of a nonce `n` is `(stmt, c.replaceInserted n)`: the same moves as `c` with `n` as the
nonce right before the challenge. -/
def searchNonce (stmt : StmtIn) (c : ChallengeNode plainRoles (p.withGrinding g Nonce))
    (nonces : List (Nonce c.original)) :
    OracleComp (keyedChallengeSpec StmtIn (p.withGrinding g Nonce))
      (Option ((key : StmtIn × ChallengeNode plainRoles (p.withGrinding g Nonce)) ×
        keyedChallengeSpec StmtIn (p.withGrinding g Nonce) key)) :=
  searchKeys grindPasses (nonces.map fun n => (stmt, c.replaceInserted n))

variable [∀ c, SampleableType (challengeSpec plainRoles p c)]

/-- A fresh answer at a key fails the proof-of-work check with probability one minus the pass
probability of the check `g c.original`, where `c` is the challenge node of the key. -/
theorem prEvent_grindPasses_eq_false
    (key : StmtIn × ChallengeNode plainRoles (p.withGrinding g Nonce)) :
    Pr{let u ← $ᵗ (keyedChallengeSpec StmtIn (p.withGrinding g Nonce) key)}[
      grindPasses key u = false] =
      1 - Pr{let w ← $ᵗ (g key.2.original).Word}[(g key.2.original).pass w = true] := by
  refine (prEvent_uniformSample_cast (α := keyedChallengeSpec StmtIn (p.withGrinding g Nonce) key)
    (ChallengeNode.challengeSpec_withGrinding key.2)
    (fun y => (g key.2.original).pass y.1 = false)).trans ?_
  simp only [← Bool.not_eq_true]
  rw [prEvent_not_eq_one_sub, GrindingCheck.prEvent_pass_fst]

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.withGrinding g Nonce))]

/-- **The nonce search fails with probability `(1 - δ) ^ T`.** Let `nonces` be `T` distinct
nonces at the challenge node `c`, and let none of their keys be in the cache. Then the search finds
no passing word with probability `(1 - δ) ^ T`, where `δ` is the probability that a uniform word of
the check `g c.original` passes. Each nonce gives a new key, and each new key gets a fresh uniform
answer. For `GrindingCheck.powWord bits` the pass probability is `(2 ^ bits)⁻¹`. -/
theorem prEvent_searchNonce_eq_none (stmt : StmtIn)
    (c : ChallengeNode plainRoles (p.withGrinding g Nonce)) (nonces : List (Nonce c.original))
    (hn : nonces.Nodup) (cache : (keyedChallengeSpec StmtIn (p.withGrinding g Nonce)).QueryCache)
    (hfresh : ∀ n ∈ nonces, cache (stmt, c.replaceInserted n) = none) :
    Pr{let r ← (simulateQ (keyedChallengeSpec StmtIn (p.withGrinding g Nonce)).randomOracle
        (searchNonce stmt c nonces)).run cache}[r.1 = none] =
      (1 - Pr{let w ← $ᵗ (g c.original).Word}[(g c.original).pass w = true]) ^
        nonces.length := by
  rw [searchNonce, prEvent_searchKeys_eq_none _ _
    (hn.map fun _ _ h => c.replaceInserted_injective (congrArg Prod.snd h)) cache
    fun t ht => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
      exact hfresh n hn]
  simp only [List.map_map, Function.comp_def, prEvent_grindPasses_eq_false]
  rw [List.map_congr_left fun n _ =>
      congrArg (fun c' => 1 - Pr{let w ← $ᵗ (g c').Word}[(g c').pass w = true])
        (c.original_replaceInserted n),
    List.map_const', List.prod_replicate]

end FiatShamir

end Interactive
