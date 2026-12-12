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

The Fiat–Shamir transform of the verifier `V.withGrinding b Nonce`
(`ArkLib.Interactive.ProtocolSpec.Grind`) is the argument with grinding. Its random oracle is keyed
by the input statement and a challenge node of the protocol with grinding (`keyedChallengeSpec`).
The node records the prover messages before it, including the nonce sent right before it. Each
answer carries a proof-of-work word next to the challenge, and the verifier rejects unless every
word is zero.

## Soundness

The soundness and knowledge soundness bounds are those of `V` with each node error `ε c` scaled by
`(2 ^ b c)⁻¹`: with scaled node error at most `e` and at most `k` challenges on every path of `p`,
the error at budget `Q` is `(Q + k) * e`. With `ε c ≤ e` and at least `bits` bits at every node,
the error is at most `(Q + k) * (e * (2 ^ bits)⁻¹)`.

## Searching for a nonce

An honest prover with grinding must find, at each challenge node, a nonce whose answer has a zero
word. It tries nonces one after another: each new nonce gives a new key
(`ChallengeNode.replaceInserted_injective`), and the answer at a new key is a fresh uniform draw.
`FiatShamir.searchNonce stmt c nonces` queries the keys of the nonces in `nonces` in order and
stops at the first answer with a zero word. When the nonces are distinct and none of their keys is
in the cache, the search fails with probability exactly `(1 - (2 ^ b c.original)⁻¹) ^ T`, where
`T` is the number of nonces (`FiatShamir.prEvent_searchNonce_eq_none`). The search may also
start from a cache that holds other keys, which is the situation in the middle of a run. A key
that is already in the cache returns its cached answer and is not a fresh attempt.

The generic part does not depend on grinding: `FiatShamir.searchKeys` queries a list of keys of
any random oracle, and `FiatShamir.prEvent_searchKeys_eq_none` computes the probability that no
answer passes a check when the keys are distinct and fresh.

This file bounds the search at one node. It does not build the full Fiat–Shamir prover with
grinding, which would run the search at every node, or prove its completeness.

## Main definitions

* `FiatShamir.searchKeys`: query keys of a random oracle in order until an answer passes a check.
* `FiatShamir.powPasses`: the proof-of-work word of a random-oracle answer is zero.
* `FiatShamir.searchNonce`: the nonce search at one challenge node.

## Main statements

* `Verifier.fiatShamir_soundness_withGrinding`,
  `Verifier.fiatShamir_soundness_withGrinding_of_le_bits`: Fiat–Shamir soundness of
  `V.withGrinding b Nonce` from round-by-round soundness of `V`.
* `Verifier.fiatShamir_knowledgeSoundness_withGrinding`,
  `Verifier.fiatShamir_knowledgeSoundness_withGrinding_of_le_bits`: Fiat–Shamir knowledge
  soundness of `V.withGrinding b Nonce` from round-by-round knowledge soundness of `V`.
* `Verifier.fiatShamir_knowledgeSoundnessWith_withGrinding`: the same for the extractor built from
  a knowledge state function `F` of `V`, which runs `F` along the transcript without grinding.
* `FiatShamir.prEvent_searchKeys_eq_none`: on distinct fresh keys, the search fails with the
  product of the per-key failure probabilities.
* `FiatShamir.prEvent_searchNonce_eq_none`: the nonce search with `T` distinct fresh nonces fails
  with probability `(1 - (2 ^ b c.original)⁻¹) ^ T`.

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
  {b : ChallengeNode plainRoles p → ℕ} {Nonce : ChallengeNode plainRoles p → Type}
  {StmtOut : Type}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.withGrinding b Nonce))]
  [∀ c, SampleableType (challengeSpec plainRoles p c)]
  [∀ c, SampleableType (challengeSpec plainRoles (p.withGrinding b Nonce) c)]
  (world : StatefulOracle unifSpec ambient) (V : Verifier ambient p StmtIn StmtOut)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (p.withGrinding b Nonce))) → Prop)
  [DecidablePred counts]

/-- **Fiat–Shamir soundness with grinding.** Let `V` be round-by-round sound with uniform
challenges and error `ε c` at each challenge node `c`, with `ε c * (2 ^ b c)⁻¹ ≤ e`, and let every
path of `p` have at most `k` challenge nodes. Then the Fiat–Shamir transform of
`V.withGrinding b Nonce` is sound with error `(Q + k) * e` at budget `Q`, when every keyed
challenge query counts. -/
theorem Verifier.fiatShamir_soundness_withGrinding [Nonempty world.State] (Q : ℕ)
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.soundness (V.withGrinding b Nonce).fiatShamir (world.prod (.cached _)) counts
      inputLanguage outputLanguage Q ((Q + k : ℕ) * e) :=
  (V.withGrinding b Nonce).fiatShamir_soundness_of_rbrSoundness counts Q world
    (V.rbrSoundness_withGrinding h) hcounts (fun c => hε c.original)
    fun path => (card_challengeNodesOn_insertMessages path).trans_le (hcount _)

/-- **Fiat–Shamir soundness with grinding, minimum bit count.** With `ε c ≤ e` and at least
`bits` bits at every challenge node of `p`, the Fiat–Shamir transform of `V.withGrinding b Nonce`
is sound with error `(Q + k) * (e * (2 ^ bits)⁻¹)` at budget `Q`. -/
theorem Verifier.fiatShamir_soundness_withGrinding_of_le_bits [Nonempty world.State] (Q : ℕ)
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k bits : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage (challengeQueryImpl plainRoles p) ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e) (hb : ∀ c, bits ≤ b c)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.soundness (V.withGrinding b Nonce).fiatShamir (world.prod (.cached _)) counts
      inputLanguage outputLanguage Q ((Q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  V.fiatShamir_soundness_withGrinding world counts Q h hcounts (grindError_le hε hb) hcount

variable {ProverOut WitOut : Transcript (ProtocolSpec.narg (Path (p.withGrinding b Nonce))) → Type}
  {WitIn DecodedWit : Type} {outputRelation : Set (StmtOut × DecodedWit)}

/-- **Fiat–Shamir knowledge soundness with grinding, with the extractor.** Let `F` be a knowledge
state function of `V` with uniform challenges and local error `ε c` at each challenge node `c`
(`bounded`), with `ε c * (2 ^ b c)⁻¹ ≤ e`, and let every path of `p` have at most `k` challenge
nodes. Let the decoder `decode` give, from a valid compiled output witness of an accepted run of
`V.withGrinding b Nonce` on `tr`, a witness that satisfies `relOut` on the transcript without
grinding (`hrel`). Then at every budget `Q` the Fiat–Shamir transform of `V.withGrinding b Nonce`
meets the error `(Q + k) * e` with the extractor that decodes the output witness and runs `F`
backwards along the transcript without grinding (`KnowledgeStateFunction.extractAlong_ofInserted`).
Every keyed prover query counts toward `Q`. -/
theorem Verifier.fiatShamir_knowledgeSoundnessWith_withGrinding [Nonempty world.State]
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path (p.withGrinding b Nonce))) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (F : KnowledgeStateFunction plainRoles p StmtIn W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      fun stmt tr w => V.validAcceptance world.impl stmt tr {t | relOut stmt tr t w})
    (bounded : F.LocallyBoundedOfNodes (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding b Nonce)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding b Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith (V.withGrinding b Nonce).fiatShamir
      (world.prod (.cached _)) counts inputRelation outputRelation Q D
      ((F.ofInserted bounded (fun _ x => x.2) (fun _ x => decide (x.1 = 0))
        ProtocolSpec.InsertBound.withGrinding_decide).srExtractor
        (WitOut := fun _ path => WitOut ⟨path, ()⟩) decode).toNARG ((Q + k : ℕ) * e) := by
  apply ((V.withGrinding b Nonce).fiatShamir_knowledgeSoundness_iff_sr world counts Q
    inputRelation D _ _).mpr
  rw [SRExtractor.toSR_toNARG]
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
    (V := V.withGrinding b Nonce) (world := world) (inputRelation := inputRelation)
    (outputRelation := outputRelation) (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) (readWitness := FiatShamir.srReadOut D)
    (WitOut := fun _ path => WitOut ⟨path, ()⟩) _
    (F.locallyBoundedOfNodes_ofInserted bounded _ _
      ProtocolSpec.InsertBound.withGrinding_decide) decode hrel hcounts Q
  exact (V.withGrinding b Nonce).srKnowledgeSoundnessWith_mono world counts hs le_rfl
    (srError_le_uniform (fun c => hε c.original)
      fun path => (card_challengeNodesOn_insertMessages path).trans_le (hcount _))

/-- **Fiat–Shamir knowledge soundness with grinding.** Let `V` be round-by-round knowledge sound
with uniform challenges and error `ε c` at each challenge node `c`, with
`ε c * (2 ^ b c)⁻¹ ≤ e`, and let every path of `p` have at most `k` challenge nodes. Let the
decoder `decode` give, from a valid compiled output witness of an accepted run of
`V.withGrinding b Nonce` on `tr`, a witness that satisfies `relOut` on the transcript without
grinding (`hrel`). Then the Fiat–Shamir transform of `V.withGrinding b Nonce` has one extractor
with error `(Q + k) * e` at every budget `Q`, when every keyed prover query counts. The extractor
is that of `Verifier.fiatShamir_knowledgeSoundnessWith_withGrinding`: it decodes the output
witness and runs the extractor of `V` backwards along the transcript without grinding. -/
theorem Verifier.fiatShamir_knowledgeSoundness_withGrinding [Nonempty world.State]
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path (p.withGrinding b Nonce))) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding b Nonce)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding b Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c * ((2 : ℝ≥0∞) ^ b c)⁻¹ ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness (V.withGrinding b Nonce).fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation D (fun q => (q + k : ℕ) * e) := by
  obtain ⟨F, bounded⟩ := h
  exact ⟨_, V.fiatShamir_knowledgeSoundnessWith_withGrinding world counts D F bounded decode hrel
    hcounts hε hcount⟩

/-- **Fiat–Shamir knowledge soundness with grinding, minimum bit count.** With `ε c ≤ e` and at
least `bits` bits at every challenge node of `p`, the extractor of
`Verifier.fiatShamir_knowledgeSoundness_withGrinding` has error `(Q + k) * (e * (2 ^ bits)⁻¹)` at
every budget `Q`, when every keyed prover query counts. -/
theorem Verifier.fiatShamir_knowledgeSoundness_withGrinding_of_le_bits [Nonempty world.State]
    {inputRelation : Set (StmtIn × WitIn)}
    (D : StmtIn → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path (p.withGrinding b Nonce))) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := WitOut) StmtOut DecodedWit)
    {W : StmtIn → Transcript p → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} {k bits : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl (fun stmt wit => (stmt, wit) ∈ inputRelation)
      relOut (challengeQueryImpl plainRoles p) ε)
    (decode : ∀ stmt (tr : Transcript (p.withGrinding b Nonce)), WitOut ⟨tr.path, ()⟩ →
      Option (W stmt (Transcript.dropGrinding tr)))
    (hrel : ∀ stmt tr t w,
      (V.withGrinding b Nonce).validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt (Transcript.dropGrinding tr) t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e) (hb : ∀ c, bits ≤ b c)
    (hcount : ∀ path, (challengeNodesOn plainRoles p path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness (V.withGrinding b Nonce).fiatShamir (world.prod (.cached _))
      counts inputRelation outputRelation D
        (fun q => (q + k : ℕ) * (e * ((2 : ℝ≥0∞) ^ bits)⁻¹)) :=
  V.fiatShamir_knowledgeSoundness_withGrinding world counts D h decode hrel hcounts
    (grindError_le hε hb) hcount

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

variable {StmtIn : Type} {p : ProtocolSpec} {b : ChallengeNode plainRoles p → ℕ}
  {Nonce : ChallengeNode plainRoles p → Type}

/-- The proof-of-work word of a random-oracle answer at a key of the protocol with grinding is
zero. -/
def powPasses (key : StmtIn × ChallengeNode plainRoles (p.withGrinding b Nonce))
    (u : keyedChallengeSpec StmtIn (p.withGrinding b Nonce) key) : Bool :=
  decide ((cast (ChallengeNode.challengeSpec_withGrinding key.2) u).1 = 0)

/-- **The nonce search at one challenge node.** Try the nonces `nonces` in order at the challenge
node `c` for the statement `stmt`, and stop at the first answer whose proof-of-work word is zero.
The key of a nonce `n` is `(stmt, c.replaceInserted n)`: the same moves as `c` with `n` as the
nonce right before the challenge. -/
def searchNonce (stmt : StmtIn) (c : ChallengeNode plainRoles (p.withGrinding b Nonce))
    (nonces : List (Nonce c.original)) :
    OracleComp (keyedChallengeSpec StmtIn (p.withGrinding b Nonce))
      (Option ((key : StmtIn × ChallengeNode plainRoles (p.withGrinding b Nonce)) ×
        keyedChallengeSpec StmtIn (p.withGrinding b Nonce) key)) :=
  searchKeys powPasses (nonces.map fun n => (stmt, c.replaceInserted n))

variable [∀ c, SampleableType (challengeSpec plainRoles p c)]

/-- A fresh answer at a key fails the proof-of-work check with probability
`1 - (2 ^ b c.original)⁻¹`, where `c` is the challenge node of the key. -/
theorem prEvent_powPasses_eq_false
    (key : StmtIn × ChallengeNode plainRoles (p.withGrinding b Nonce)) :
    Pr{let u ← $ᵗ (keyedChallengeSpec StmtIn (p.withGrinding b Nonce) key)}[
      powPasses key u = false] = 1 - ((2 : ℝ≥0∞) ^ b key.2.original)⁻¹ := by
  refine (prEvent_uniformSample_cast (α := keyedChallengeSpec StmtIn (p.withGrinding b Nonce) key)
    (ChallengeNode.challengeSpec_withGrinding key.2)
    (fun y => decide (y.1 = 0) = false)).trans ?_
  simp only [decide_eq_false_iff_not]
  rw [prEvent_not_eq_one_sub, prEvent_powWord_eq_zero]

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (p.withGrinding b Nonce))]

/-- **The nonce search fails with probability `(1 - (2 ^ b)⁻¹) ^ T`.** Let `nonces` be `T`
distinct nonces at the challenge node `c`, and let none of their keys be in the cache. Then the
search finds no zero word with probability `(1 - (2 ^ b c.original)⁻¹) ^ T`. Each nonce gives a
new key, and each new key gets a fresh uniform answer. -/
theorem prEvent_searchNonce_eq_none (stmt : StmtIn)
    (c : ChallengeNode plainRoles (p.withGrinding b Nonce)) (nonces : List (Nonce c.original))
    (hn : nonces.Nodup) (cache : (keyedChallengeSpec StmtIn (p.withGrinding b Nonce)).QueryCache)
    (hfresh : ∀ n ∈ nonces, cache (stmt, c.replaceInserted n) = none) :
    Pr{let r ← (simulateQ (keyedChallengeSpec StmtIn (p.withGrinding b Nonce)).randomOracle
        (searchNonce stmt c nonces)).run cache}[r.1 = none] =
      (1 - ((2 : ℝ≥0∞) ^ b c.original)⁻¹) ^ nonces.length := by
  rw [searchNonce, prEvent_searchKeys_eq_none _ _
    (hn.map fun _ _ h => c.replaceInserted_injective (congrArg Prod.snd h)) cache
    fun t ht => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
      exact hfresh n hn]
  simp [List.map_map, Function.comp_def, prEvent_powPasses_eq_false]

end FiatShamir

end Interactive
