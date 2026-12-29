/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGames

/-!
# Fresh blocks and blocks of cached words

The simulator programs each squeeze key at most once. Programming it with a fresh uniform block
(`freshBlockSource`) or with the block of a cached uniform challenge word
(`challengeWordSource` over `wordSampler`) therefore gives the same joint law of the program output
and the simulator table (`playGame_freshBlock_eq_playWordGame`): the blocks of one word are
disjoint segments of a uniform word, and the pad past its end is fresh.

## Proof

The probabilistic state map `fillWordState` reads a word-game state off a fresh-block game state:
uniform words at the keys of the programmed blocks (`sampleWords`), with the programmed blocks
written in (`patchCache`, `revealedWord`). It intertwines the two games
(`intertwines_fillWordState`). The only step that touches the words is a programmed forward
query; there a block read from a uniform word with a uniform pad is a uniform block, and the word
is the uniform word with that block written in.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction

variable {U : Type} [SpongeSize U] [SpongeUnit U]

/-! ## Blocks of a word -/

section Blocks

/-- A word with the units of block `block` replaced by `units`, read from the start. -/
def overwriteBlock {n : Nat} (block : Nat) (word : Vector U n) (units : List U) : Vector U n :=
  Vector.ofFn fun p =>
    if p.val / SpongeSize.R U = block then units.getD (p.val % SpongeSize.R U) 0 else word[p]

/-- Block `block` of a word, completed by a pad past the end of the word, as
`challengeWordBlock` reads it. -/
def readBlock {n : Nat} (block : Nat) (word : Vector U n) (pad : Vector U (SpongeSize.R U)) :
    Vector U (SpongeSize.R U) :=
  Vector.ofFn fun i => ((word.toList.drop (block * SpongeSize.R U)) ++ pad.toList).getD i.val 0

/-- A unit of an overwritten word. -/
private theorem getElem_overwriteBlock {n : Nat} (block : Nat) (word : Vector U n) (units : List U)
    (p : Nat) (hp : p < n) :
    (overwriteBlock block word units)[p] =
      if p / SpongeSize.R U = block then units.getD (p % SpongeSize.R U) 0 else word[p] := by
  simp [overwriteBlock]

omit [SpongeUnit U] in
/-- A position inside a block, in block and offset form. -/
private theorem div_mod_rate {block i : Nat} (hi : i < SpongeSize.R U) :
    (block * SpongeSize.R U + i) / SpongeSize.R U = block ∧
      (block * SpongeSize.R U + i) % SpongeSize.R U = i := by
  have hR : 0 < SpongeSize.R U := Nat.pos_of_neZero _
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- A unit of a block read: a unit of the word inside the word, a pad unit past its end. -/
theorem getElem_readBlock {n : Nat} (block : Nat) (word : Vector U n)
    (pad : Vector U (SpongeSize.R U)) (i : Nat) (hi : i < SpongeSize.R U) :
    (readBlock block word pad)[i] =
      if h : block * SpongeSize.R U + i < n then word[block * SpongeSize.R U + i]
      else pad[i - (n - block * SpongeSize.R U)]'(by omega) := by
  simp only [readBlock, Vector.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 h2
  · simp [List.getElem?_drop, h2]
  · simp at h1; omega
  · simp at h1; omega
  · simp at h1
    simp only [List.length_drop, Vector.length_toList, Vector.getElem?_toList]
    rw [Vector.getElem?_eq_getElem (by omega)]
    rfl

omit [SpongeUnit U] in
/-- A position is its block start plus its offset. -/
private theorem div_add_mod_rate (p : Nat) :
    p / SpongeSize.R U * SpongeSize.R U + p % SpongeSize.R U = p :=
  Nat.div_add_mod' p _

omit [SpongeUnit U] in
/-- An offset lies inside a block. -/
private theorem mod_rate_lt (p : Nat) : p % SpongeSize.R U < SpongeSize.R U :=
  Nat.mod_lt _ (Nat.pos_of_neZero _)

/-- A unit of a word inside block `block` is the corresponding unit of the block read. -/
private theorem getElem_readBlock_mod {n : Nat} (block : Nat) (word : Vector U n)
    (pad : Vector U (SpongeSize.R U)) (p : Nat) (hp : p < n)
    (hb : p / SpongeSize.R U = block) :
    (readBlock block word pad)[p % SpongeSize.R U]'(mod_rate_lt p) = word[p] := by
  have h := div_add_mod_rate (U := U) p
  rw [hb] at h
  have hlt : block * SpongeSize.R U + p % SpongeSize.R U < n := by omega
  rw [getElem_readBlock _ _ _ _ (mod_rate_lt p)]
  simp only [h, hp, ↓reduceDIte]

omit [SpongeSize U] in
/-- A unit of a vector read through its list. -/
private theorem getD_toList_vector {m : Nat} (v : Vector U m) (i : Nat) (hi : i < m) :
    v.toList.getD i 0 = v[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Writing back the block read from a word leaves the word unchanged. -/
private theorem overwriteBlock_readBlock {n : Nat} (block : Nat) (word : Vector U n)
    (pad : Vector U (SpongeSize.R U)) :
    overwriteBlock block word (readBlock block word pad).toList = word := by
  ext p hp
  rw [getElem_overwriteBlock _ _ _ _ hp]
  split_ifs with hb
  · rw [getD_toList_vector _ _ (mod_rate_lt p), getElem_readBlock_mod _ _ _ _ hp hb]
  · rfl

/-- The block read from a word and a pad, and the rest of both: the word outside the block, with
the unread pad units stored in the block. -/
def splitBlock {n : Nat} (block : Nat) (x : Vector U n × Vector U (SpongeSize.R U)) :
    Vector U (SpongeSize.R U) × Vector U n :=
  (readBlock block x.1 x.2,
    overwriteBlock block x.1 (x.2.toList.drop (SpongeSize.R U - (n - block * SpongeSize.R U))))

/-- The block and the rest of a word and a pad determine both. -/
private theorem splitBlock_injective {n : Nat} (block : Nat) :
    Function.Injective (splitBlock (U := U) (n := n) block) := by
  rintro ⟨w, pad⟩ ⟨w', pad'⟩ h
  simp only [splitBlock, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hw : w = w' := by
    ext p hp
    by_cases hb : p / SpongeSize.R U = block
    · have := congrArg (fun v : Vector U (SpongeSize.R U) => v[p % SpongeSize.R U]'(mod_rate_lt p))
        h1
      simpa only [getElem_readBlock_mod _ _ _ _ hp hb] using this
    · have := congrArg (fun v : Vector U n => v[p]) h2
      simpa only [getElem_overwriteBlock _ _ _ _ hp, hb, ↓reduceIte] using this
  subst hw
  simp only [Prod.mk.injEq, true_and]
  ext k hk
  by_cases hk' : k < SpongeSize.R U - (n - block * SpongeSize.R U)
  · have := congrArg (fun v : Vector U (SpongeSize.R U) =>
      v[k + (n - block * SpongeSize.R U)]'(by omega)) h1
    simp only [getElem_readBlock _ _ _ _ (show k + (n - block * SpongeSize.R U) <
      SpongeSize.R U by omega), show ¬ (block * SpongeSize.R U +
        (k + (n - block * SpongeSize.R U)) < n) by omega, ↓reduceDIte] at this
    simpa only [Nat.add_sub_cancel] using this
  · set d := SpongeSize.R U - (n - block * SpongeSize.R U) with hd
    have hi : k - d < SpongeSize.R U := by omega
    obtain ⟨hdiv, hmod⟩ := div_mod_rate (U := U) (block := block) hi
    have hpn : block * SpongeSize.R U + (k - d) < n := by omega
    have := congrArg (fun v : Vector U n => v[block * SpongeSize.R U + (k - d)]'hpn) h2
    simp only [getElem_overwriteBlock _ _ _ _ hpn, hdiv, hmod, ↓reduceIte] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
      List.getElem?_drop, show d + (k - d) = k by omega] at this
    simpa [hk] using this

/-- A completed split carries the new block in the block of the word. -/
private theorem fst_eq_overwriteBlock_of_splitBlock_eq {n : Nat} (block : Nat)
    {x y : Vector U n × Vector U (SpongeSize.R U)} {r : Vector U (SpongeSize.R U)}
    (h : splitBlock block y = (r, (splitBlock block x).2)) :
    y.1 = overwriteBlock block x.1 r.toList := by
  simp only [splitBlock, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext p hp
  rw [getElem_overwriteBlock _ _ _ _ hp]
  split_ifs with hb
  · rw [getD_toList_vector _ _ (mod_rate_lt p), ← h1, getElem_readBlock_mod _ _ _ _ hp hb]
  · have := congrArg (fun v : Vector U n => v[p]) h2
    simpa only [getElem_overwriteBlock _ _ _ _ hp, hb, ↓reduceIte] using this

/-- A block read from a uniform word with a uniform pad is a uniform block, and the word is the
uniform word with that block written in. -/
private theorem readBlock_evalDistEq [Finite U] [∀ n, SampleableType (Vector U n)] {n : Nat}
    (block : Nat) {γ : Type}
    (f : Vector U (SpongeSize.R U) → Vector U n → ProbComp γ) :
    ($ᵗ (Vector U n) >>= fun w => $ᵗ (Vector U (SpongeSize.R U)) >>= fun pad =>
        f (readBlock block w pad) w) =ᵈ
      ($ᵗ (Vector U (SpongeSize.R U)) >>= fun r => $ᵗ (Vector U n) >>= fun w =>
        f r (overwriteBlock block w r.toList)) := by
  have := Fintype.ofFinite U
  have hbij : Function.Bijective (splitBlock (U := U) (n := n) block) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨splitBlock_injective block, by simp [Fintype.card_prod, Nat.mul_comm]⟩
  let e := Equiv.ofBijective _ hbij
  let : MeasurableSpace γ := ⊤
  have h := SampleableType.evalDist_uniformSample_bind_equiv_symm e (fun r x => f r x.1)
  have hsymm : ∀ (r : Vector U (SpongeSize.R U)) (x : Vector U n × Vector U (SpongeSize.R U)),
      (e.symm (r, (e x).2)).1 = overwriteBlock block x.1 r.toList := fun r x =>
    fst_eq_overwriteBlock_of_splitBlock_eq block (by
      change e (e.symm (r, (e x).2)) = _
      rw [Equiv.apply_symm_apply]; rfl)
  simp only [hsymm] at h
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind] at h
  refine EvalDistEq.trans (EvalDistEq.of_evalDist_eq ?_) (EvalDistEq.bind_right _ fun r =>
    EvalDistEq.bind_right _ fun w => EvalDistEq.bind_const ($ᵗ (Vector U (SpongeSize.R U)))
      (f r (overwriteBlock block w r.toList)))
  rw [h]
  simp [e, splitBlock]

end Blocks

/-! ## Words revealed by programmed blocks -/

section Words

variable {StmtIn : Type} {δ : Nat} {protocol : ProtocolSpec}

/-- The challenge-word key of a squeeze key: its statement, salt and node. -/
def SqueezeKey.wordKey (key : SqueezeKey StmtIn U δ protocol) :
    StmtIn × Vector U δ × ChallengeNode plainRoles protocol :=
  (key.stmt, key.salt, key.node)

variable [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]

/-- A word with the rate units of every programmed block of its key written in, newest last. -/
def revealedWord {n : Nat} :
    List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U) →
      StmtIn × Vector U δ × ChallengeNode plainRoles protocol → Vector U n → Vector U n
  | [], _, word => word
  | entry :: rest, key, word =>
      if entry.1.wordKey = key then
        overwriteBlock entry.1.block (revealedWord rest key word) entry.2.toList
      else revealedWord rest key word

/-- A unit of a revealed word depends only on the same unit of the word. -/
private theorem getElem_revealedWord_congr {n : Nat}
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) {word word' : Vector U n}
    (p : Nat) (hp : p < n) (h : word[p] = word'[p]) :
    (revealedWord programmed key word)[p] = (revealedWord programmed key word')[p] := by
  induction programmed with
  | nil => exact h
  | cons entry rest ih =>
      simp only [revealedWord]
      split_ifs
      · simp only [getElem_overwriteBlock _ _ _ _ hp]
        split_ifs
        · rfl
        · exact ih
      · exact ih

/-- A unit of a block that no programmed entry of the key reveals is the unit of the word. -/
private theorem getElem_revealedWord_of_fresh {n : Nat}
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) (word : Vector U n)
    (p : Nat) (hp : p < n)
    (hfresh : ∀ entry ∈ programmed, entry.1.wordKey = key →
      entry.1.block ≠ p / SpongeSize.R U) :
    (revealedWord programmed key word)[p] = word[p] := by
  induction programmed with
  | nil => rfl
  | cons entry rest ih =>
      have ih := ih fun e he => hfresh e (List.mem_cons_of_mem _ he)
      simp only [revealedWord]
      split_ifs with hk
      · have hb := hfresh entry List.mem_cons_self hk
        simp only [getElem_overwriteBlock _ _ _ _ hp, Ne.symm hb, ↓reduceIte, ih]
      · exact ih

/-- Reading a block that no programmed entry of the key reveals reads the word. -/
private theorem readBlock_revealedWord_of_fresh {n : Nat}
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) (word : Vector U n)
    (block : Nat) (pad : Vector U (SpongeSize.R U))
    (hfresh : ∀ entry ∈ programmed, entry.1.wordKey = key → entry.1.block ≠ block) :
    readBlock block (revealedWord programmed key word) pad = readBlock block word pad := by
  ext i hi
  simp only [getElem_readBlock _ _ _ _ hi]
  split_ifs with h
  · obtain ⟨hdiv, -⟩ := div_mod_rate (U := U) (block := block) hi
    exact getElem_revealedWord_of_fresh _ _ _ _ h fun e he hk => by
      rw [hdiv]; exact hfresh e he hk
  · rfl

/-- Without programmed entries of the key, the revealed word is the word. -/
private theorem revealedWord_of_forall_ne {n : Nat}
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) (word : Vector U n)
    (hne : ∀ entry ∈ programmed, entry.1.wordKey ≠ key) :
    revealedWord programmed key word = word := by
  induction programmed with
  | nil => rfl
  | cons entry rest ih =>
      simp only [revealedWord, hne entry List.mem_cons_self, ↓reduceIte]
      exact ih fun e he => hne e (List.mem_cons_of_mem _ he)

/-- Overwriting a block after revealing forgets that block of the word. -/
private theorem overwriteBlock_revealedWord_overwriteBlock {n : Nat}
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) (word : Vector U n)
    (block : Nat) (units units' : List U) :
    overwriteBlock block (revealedWord programmed key (overwriteBlock block word units)) units' =
      overwriteBlock block (revealedWord programmed key word) units' := by
  ext p hp
  simp only [getElem_overwriteBlock _ _ _ _ hp]
  split_ifs with hb
  · rfl
  · exact getElem_revealedWord_congr _ _ _ hp (by
      simp only [getElem_overwriteBlock _ _ _ _ hp, hb, ↓reduceIte])

/-- The answer of the challenge-word oracle carrying a word: its decoding and the word. -/
def wordAnswer (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (word : Vector U (codec.challengeSize key.2.2)) :
    (challengeWordSpec StmtIn U δ codec).Range key :=
  (codec.decode key.2.2 word, word)

/-- The word of an answer of the challenge-word oracle. -/
def answerWord {codec : Codec protocol U}
    {key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol}
    (answer : (challengeWordSpec StmtIn U δ codec).Range key) :
    Vector U (codec.challengeSize key.2.2) :=
  answer.2

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The word of the answer carrying a word is that word. -/
@[simp] private theorem answerWord_wordAnswer (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (word : Vector U (codec.challengeSize key.2.2)) :
    answerWord (wordAnswer codec key word) = word := rfl

/-- A word cache with every word revealed by the programmed blocks, and decoded again. -/
def patchCache (codec : Codec protocol U)
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (challengeWordSpec StmtIn U δ codec).QueryCache :=
  QueryCache.ofFn fun key => (cache key).map fun answer =>
    wordAnswer codec key (revealedWord programmed key (answerWord answer))

variable [∀ n, SampleableType (Vector U n)]

/-- Independent uniform words at a list of keys. -/
def sampleWords (codec : Codec protocol U) :
    List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol) →
      ProbComp (challengeWordSpec StmtIn U δ codec).QueryCache
  | [] => pure ∅
  | key :: keys => do
      let cache ← sampleWords codec keys
      let answer ← wordSampler codec key
      pure (cache.cacheQuery key answer)

/-- The word cache that the word hybrid could hold at a simulator state: uniform words at the keys
of the programmed blocks, with those blocks revealed. -/
def fillWords (codec : Codec protocol U) (sim : SimulatorState StmtIn U δ protocol) :
    ProbComp (challengeWordSpec StmtIn U δ codec).QueryCache :=
  patchCache codec sim.programmed <$>
    sampleWords codec (sim.programmed.map fun entry => entry.1.wordKey)

omit [SpongeSize U] [SpongeUnit U] in
/-- Sampled words are cached only at the sampled keys. -/
private theorem sampleWords_eq_none {codec : Codec protocol U}
    {keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol)}
    {cache : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hcache : cache ∈ support (sampleWords codec keys))
    {key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol} (hkey : key ∉ keys) :
    cache key = none := by
  induction keys generalizing cache with
  | nil =>
      simp only [sampleWords, support_pure, Set.mem_singleton_iff] at hcache
      subst hcache
      rfl
  | cons k keys ih =>
      simp only [sampleWords, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hcache
      obtain ⟨c, hc, a, -, rfl⟩ := hcache
      rw [List.mem_cons, not_or] at hkey
      rw [QueryCache.cacheQuery_of_ne _ _ hkey.1]
      exact ih hc hkey.2

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- Caching twice at a key keeps the second answer. -/
private theorem cacheQuery_cacheQuery_self {codec : Codec protocol U}
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (answer answer' : (challengeWordSpec StmtIn U δ codec).Range key) :
    (cache.cacheQuery key answer).cacheQuery key answer' = cache.cacheQuery key answer' := by
  refine QueryCache.ext fun k => ?_
  by_cases hk : k = key
  · subst hk
    simp only [QueryCache.cacheQuery_self]
  · simp only [QueryCache.cacheQuery_of_ne _ _ hk]

omit [SpongeSize U] [SpongeUnit U] in
/-- Resampling the word at a sampled key leaves the law of the sampled cache unchanged. -/
private theorem sampleWords_evalDistEq_resample (codec : Codec protocol U)
    {keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol)}
    {key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol} (hkey : key ∈ keys) :
    sampleWords codec keys =ᵈ (do
      let cache ← sampleWords codec keys
      let answer ← wordSampler codec key
      pure (cache.cacheQuery key answer)) := by
  induction keys with
  | nil => simp at hkey
  | cons k keys ih =>
      by_cases hk : k = key
      · subst hk
        simp only [sampleWords, bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun c => ?_
        simp only [cacheQuery_cacheQuery_self]
        exact (EvalDistEq.bind_const _ _).symm
      · have hmem : key ∈ keys := by
          rcases List.mem_cons.mp hkey with h | h
          · exact absurd h.symm hk
          · exact h
        simp only [sampleWords, bind_assoc, pure_bind]
        refine ((ih hmem).bind_left _).trans ?_
        simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun c => ?_
        simp only [QueryCache.cacheQuery_comm _ (Ne.symm hk)]
        exact EvalDistEq.bind_bind_swap _ _ _

end Words

/-! ## One step of the simulator -/

section Step

/-- A source that answers private coins by private coins runs a lifted coin program on an
unchanged state. -/
theorem run_simulateQ_liftComp {ι' : Type} {spec' : OracleSpec ι'} {τ β : Type}
    (source : QueryImpl (spec' + unifSpec) (StateT τ ProbComp))
    (hsource : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (program : ProbComp β) (state : τ) :
    (simulateQ source (liftComp program (spec' + unifSpec))).run state =
      (·, state) <$> program :=
  QueryImpl.Stateful.simulateQ_liftComp_run_of_query source (fun n s => by
    change (simulateQ source (liftM ((spec' + unifSpec).query (.inr n)) :
      OracleComp (spec' + unifSpec) _)).run s = _
    simp [hsource]) program state

omit [SpongeSize U] [SpongeUnit U] in
/-- Two independent samples commute. -/
private theorem bind_map_swap_evalDistEq {α β γ : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → γ) :
    (mx >>= fun a => (f a ·) <$> my) =ᵈ (my >>= fun b => (f · b) <$> mx) := by
  simp only [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_bind_swap _ _ _

variable {StmtIn : Type} {δ : Nat} {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)]

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- A block of the fresh-block source is a uniform block. -/
private theorem freshBlockSource_block_run_bind (key : SqueezeKey StmtIn U δ protocol) {γ : Type}
    (g : squeezeBlockSpec StmtIn U δ protocol key × Unit → ProbComp γ) :
    (freshBlockSource (.inl key)).run () >>= g =
      $ᵗ (Vector U (SpongeSize.R U)) >>= fun r => g (r, ()) := by
  change ((($ᵗ (Vector U (SpongeSize.R U))) >>= fun a => pure (a, ())) >>= g) = _
  exact (bind_assoc _ _ _).trans (congrArg _ (funext fun a => pure_bind _ _))

/-- A block of the cached word source: the cached or freshly sampled word at the key, read at
the key's block with a fresh pad. -/
private theorem challengeWordSource_block_run_bind (codec : Codec protocol U)
    (key : SqueezeKey StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) {γ : Type}
    (g : squeezeBlockSpec StmtIn U δ protocol key ×
      (challengeWordSpec StmtIn U δ codec).QueryCache → ProbComp γ) :
    (challengeWordSource codec (wordSampler codec).withCaching (.inl key)).run cache >>= g =
      ((wordSampler codec).withCaching key.wordKey).run cache >>= fun z =>
        $ᵗ (Vector U (SpongeSize.R U)) >>= fun pad =>
          g (readBlock key.block (answerWord z.1) pad, z.2) := by
  have h₂ := run_simulateQ_liftComp
    (spec' := challengeWordSpec StmtIn U δ codec) (β := Vector U (SpongeSize.R U))
    ((wordSampler codec).withCaching +
      ({ toFun := fun n => StateT.lift (query (spec := unifSpec) n) } :
        QueryImpl unifSpec (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp)))
    (fun _ => by rw [QueryImpl.add_apply_inr])
  simp only [challengeWordSource, challengeWordBlock, simulateQ_bind, StateT.run_bind, h₂,
    bind_assoc, bind_map_left]
  simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, QueryImpl.add_apply_inl]
  rfl

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The simulator handler on a pair state runs the simulator, then the source. -/
private theorem simulatorWith_run {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (q : (duplexSpongeOracle StmtIn U).Domain) (sim : SimulatorState StmtIn U δ protocol)
    (state : τ) :
    (simulatorWith codec source q).run (sim, state) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ source ((simulatorImpl codec q).run sim)).run state := by
  simp only [simulatorWith, StateT.run_mk, map_eq_bind_pure_comp]
  rfl

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- A forward query at a fresh input whose squeeze key is not yet programmed reads the key's
block from the source and samples a capacity. -/
private theorem simulatorForward_run_of_fresh {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hsource : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (input : CanonicalSpongeState U) (sim : SimulatorState StmtIn U δ protocol)
    (key : SqueezeKey StmtIn U δ protocol) (hlookup : sim.table.forwardLookup input = none)
    (hkey : freshSqueezeKey codec sim input = some key) (state : τ) :
    (simulateQ source ((simulatorForward codec input).run sim)).run state =
      (source (.inl key)).run state >>= fun z =>
        (fun capacity => ((joinSpongeState z.1 capacity,
          { table := .forward input (joinSpongeState z.1 capacity) :: sim.table
            programmed := (key, joinSpongeState z.1 capacity) :: sim.programmed }), z.2)) <$>
          ($ᵗ (Vector U (SpongeSize.C U))) := by
  have h := fun {β : Type} (program : ProbComp β) (state : τ) => by
    have := run_simulateQ_liftComp source hsource program state
    rw [OracleComp.liftComp_eq_liftM] at this
    exact this
  simp [simulatorForward, hlookup, hkey, simulatorUniform, h]


end Step

/-! ## A programmed block -/

section Programmed

variable {StmtIn : Type} {δ : Nat} {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)]

omit [DecidableEq U] [∀ n, SampleableType (Vector U n)] in
/-- The rate units of a joined state are those of its rate block. -/
private theorem overwriteBlock_joinSpongeState {n : Nat} (block : Nat) (word : Vector U n)
    (rate : Vector U (SpongeSize.R U)) (capacity : Vector U (SpongeSize.C U)) :
    overwriteBlock block word (joinSpongeState rate capacity).toList =
      overwriteBlock block word rate.toList := by
  ext p hp
  simp only [getElem_overwriteBlock _ _ _ _ hp]
  split_ifs
  · have h := mod_rate_lt (U := U) p
    simp [joinSpongeState, List.getD_eq_getElem?_getD, Vector.getElem?_append, h]
  · rfl

omit [∀ n, SampleableType (Vector U n)] in
/-- Revealing commutes with caching a word. -/
private theorem patchCache_cacheQuery (codec : Codec protocol U)
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (answer : (challengeWordSpec StmtIn U δ codec).Range key) :
    patchCache codec programmed (cache.cacheQuery key answer) =
      (patchCache codec programmed cache).cacheQuery key
        (wordAnswer codec key (revealedWord programmed key (answerWord answer))) := by
  refine QueryCache.ext fun k => ?_
  by_cases hk : k = key
  · subst hk
    rw [QueryCache.cacheQuery_self]
    simp [patchCache]
  · rw [QueryCache.cacheQuery_of_ne _ _ hk]
    simp [patchCache, QueryCache.cacheQuery_of_ne _ _ hk]

omit [∀ n, SampleableType (Vector U n)] in
/-- A newly programmed block of a key is written into the word cached at the key. -/
private theorem patchCache_cons_cacheQuery (codec : Codec protocol U)
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (key : SqueezeKey StmtIn U δ protocol) (output : CanonicalSpongeState U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (answer : (challengeWordSpec StmtIn U δ codec).Range key.wordKey) :
    patchCache codec ((key, output) :: programmed) (cache.cacheQuery key.wordKey answer) =
      (patchCache codec programmed cache).cacheQuery key.wordKey
        (wordAnswer codec key.wordKey (overwriteBlock key.block
          (revealedWord programmed key.wordKey (answerWord answer)) output.toList)) := by
  refine QueryCache.ext fun k => ?_
  by_cases hk : k = key.wordKey
  · subst hk
    rw [QueryCache.cacheQuery_self]
    simp [patchCache, revealedWord]
  · rw [QueryCache.cacheQuery_of_ne _ _ hk]
    simp [patchCache, QueryCache.cacheQuery_of_ne _ _ hk, revealedWord, Ne.symm hk]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The word sampler decodes a uniform word. -/
private theorem wordSampler_apply (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :
    wordSampler codec key =
      wordAnswer codec key <$> ($ᵗ (Vector U (codec.challengeSize key.2.2))) := by
  simp only [wordSampler, map_eq_bind_pure_comp]
  rfl

/-- A block programmed at a fresh squeeze key: fresh uniform block and capacity, then uniform
words with the programmed blocks revealed, against the cached word source after uniform words
with the earlier blocks revealed. -/
private theorem programmedStep_evalDistEq [Finite U] (codec : Codec protocol U)
    (programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U))
    (key : SqueezeKey StmtIn U δ protocol) (hfresh : ∀ entry ∈ programmed, entry.1 ≠ key)
    {γ : Type} (F : Vector U (SpongeSize.R U) → Vector U (SpongeSize.C U) →
      (challengeWordSpec StmtIn U δ codec).QueryCache → γ) :
    ($ᵗ (Vector U (SpongeSize.R U)) >>= fun r => $ᵗ (Vector U (SpongeSize.C U)) >>= fun cap =>
      (fun w => F r cap (patchCache codec ((key, joinSpongeState r cap) :: programmed) w)) <$>
        sampleWords codec (key.wordKey :: programmed.map fun entry => entry.1.wordKey)) =ᵈ
    (sampleWords codec (programmed.map fun entry => entry.1.wordKey) >>= fun w =>
      ((wordSampler codec).withCaching key.wordKey).run (patchCache codec programmed w) >>=
        fun z => $ᵗ (Vector U (SpongeSize.R U)) >>= fun pad =>
          (fun cap => F (readBlock key.block (answerWord z.1) pad) cap z.2) <$>
            ($ᵗ (Vector U (SpongeSize.C U)))) := by
  have hblock : ∀ entry ∈ programmed, entry.1.wordKey = key.wordKey →
      entry.1.block ≠ key.block := by
    rintro ⟨k, out⟩ he hk hb
    refine hfresh _ he ?_
    cases k
    cases key
    simp only [SqueezeKey.wordKey, Prod.mk.injEq] at hk hb
    obtain ⟨rfl, rfl, rfl⟩ := hk
    subst hb
    rfl
  have hreveal : ∀ (word : Vector U (codec.challengeSize key.wordKey.2.2))
      (pad : Vector U (SpongeSize.R U)),
      overwriteBlock key.block (revealedWord programmed key.wordKey word)
        (readBlock key.block word pad).toList = revealedWord programmed key.wordKey word :=
    fun word pad => by
      rw [← readBlock_revealedWord_of_fresh programmed key.wordKey word key.block pad hblock,
        overwriteBlock_readBlock]
  have hR : (sampleWords codec (programmed.map fun entry => entry.1.wordKey) >>= fun w =>
      ((wordSampler codec).withCaching key.wordKey).run (patchCache codec programmed w) >>=
        fun z => $ᵗ (Vector U (SpongeSize.R U)) >>= fun pad =>
          (fun cap => F (readBlock key.block (answerWord z.1) pad) cap z.2) <$>
            ($ᵗ (Vector U (SpongeSize.C U)))) =ᵈ
      (sampleWords codec (programmed.map fun entry => entry.1.wordKey) >>= fun w =>
        $ᵗ (Vector U (codec.challengeSize key.wordKey.2.2)) >>= fun word =>
          $ᵗ (Vector U (SpongeSize.R U)) >>= fun pad =>
            (fun cap => F (readBlock key.block word pad) cap
              ((patchCache codec programmed w).cacheQuery key.wordKey
                (wordAnswer codec key.wordKey (revealedWord programmed key.wordKey word)))) <$>
              ($ᵗ (Vector U (SpongeSize.C U)))) := by
    by_cases hk : key.wordKey ∈ programmed.map fun entry => entry.1.wordKey
    · refine ((sampleWords_evalDistEq_resample codec hk).bind_left _).trans ?_
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun w => ?_
      rw [wordSampler_apply]
      simp only [bind_map_left]
      refine EvalDistEq.bind_right _ fun word => ?_
      rw [patchCache_cacheQuery,
        QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self _ _ _), pure_bind]
      simp only [answerWord_wordAnswer, readBlock_revealedWord_of_fresh _ _ _ _ _ hblock]
      exact EvalDistEq.rfl
    · refine EvalDistEq.bind_congr_of_support _ fun w hw => ?_
      have hnone : patchCache codec programmed w key.wordKey = none := by
        simp [patchCache, sampleWords_eq_none hw hk]
      have hne : ∀ entry ∈ programmed, entry.1.wordKey ≠ key.wordKey :=
        fun entry he h => hk (List.mem_map.mpr ⟨entry, he, h⟩)
      rw [QueryImpl.withCaching_run_none _ hnone, wordSampler_apply]
      simp only [Functor.map_map, bind_map_left, answerWord_wordAnswer,
        revealedWord_of_forall_ne _ _ _ hne]
      exact EvalDistEq.rfl
  refine EvalDistEq.trans ?_ hR.symm
  simp only [sampleWords, wordSampler_apply, map_bind, bind_map_left, map_pure,
    patchCache_cons_cacheQuery, overwriteBlock_joinSpongeState, answerWord_wordAnswer]
  refine (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun w => EvalDistEq.bind_right _ fun r =>
    EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  simp only [bind_pure_comp]
  have := readBlock_evalDistEq (n := codec.challengeSize key.wordKey.2.2) key.block
    (fun r word => (fun cap => F r cap ((patchCache codec programmed w).cacheQuery key.wordKey
      (wordAnswer codec key.wordKey (overwriteBlock key.block
        (revealedWord programmed key.wordKey word) r.toList)))) <$>
      ($ᵗ (Vector U (SpongeSize.C U))))
  simp only [overwriteBlock_revealedWord_overwriteBlock, hreveal] at this
  exact this.symm

/-- The word state map intertwines one query of the fresh-block simulator with one query of
the simulator programmed from cached words. -/
private theorem spongeStep_evalDistEq [Finite U] (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain) (sim : SimulatorState StmtIn U δ protocol) :
    ((simulatorWith codec freshBlockSource q).run (sim, ()) >>= fun z =>
        (fun c => (z.1, (z.2.1, c))) <$> fillWords codec z.2.1) =ᵈ
      (fillWords codec sim >>= fun c =>
        (simulatorWith codec (challengeWordSource codec (wordSampler codec).withCaching) q).run
          (sim, c)) := by
  have h₁ : ∀ {β : Type} (program : ProbComp β) (state : Unit),
      (simulateQ (freshBlockSource (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol))
        (liftM program : OracleComp (squeezeBlockSpec StmtIn U δ protocol + unifSpec) β)).run
          state = (·, state) <$> program := fun program state => by
    rw [← OracleComp.liftComp_eq_liftM]
    exact run_simulateQ_liftComp _ (fun _ => rfl) program state
  have h₂ : ∀ {β : Type} (program : ProbComp β)
      (state : (challengeWordSpec StmtIn U δ codec).QueryCache),
      (simulateQ (challengeWordSource codec (wordSampler codec).withCaching)
        (liftM program : OracleComp (squeezeBlockSpec StmtIn U δ protocol + unifSpec) β)).run
          state = (·, state) <$> program := fun program state => by
    rw [← OracleComp.liftComp_eq_liftM]
    exact run_simulateQ_liftComp _ (fun _ => rfl) program state
  rcases q with stmt | input | output
  · simp only [simulatorWith, simulatorImpl, simulatorHash, StateT.run_mk]
    cases h : sim.table.hashLookup stmt
    · simp only [add_apply_inl, simulatorUniform, liftComp_eq_liftM, bind_pure_comp,
        StateT.run_bind, StateT.run_get, pure_bind, h, StateT.run_lift, StateT.run_map,
        StateT.run_set, map_pure, Functor.map_map, simulateQ_map, h₁, fillWords, bind_map_left,
        h₂]
      exact bind_map_swap_evalDistEq _ _ _
    · simp [h]
  · cases h : sim.table.forwardLookup input with
    | some out => simp [simulatorWith, simulatorImpl, simulatorForward, h]
    | none =>
      cases hk : freshSqueezeKey codec sim input with
      | none =>
        simp only [add_apply_inr, add_apply_inl, simulatorWith, simulatorImpl, simulatorForward,
          HasQuery.instOfMonadLift_query, simulatorUniform, liftComp_eq_liftM, bind_pure_comp,
          QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_mk, h, hk,
          StateT.run_lift, StateT.run_map, StateT.run_set, map_pure, Functor.map_map, simulateQ_map,
          h₁, fillWords, bind_map_left, h₂]
        exact bind_map_swap_evalDistEq _ _ _
      | some key =>
        simp only [simulatorWith_run, simulatorImpl]
        rw [simulatorForward_run_of_fresh codec _ (fun _ => rfl) input sim key h hk,
          freshBlockSource_block_run_bind]
        simp only [simulatorForward_run_of_fresh codec
          (challengeWordSource codec (wordSampler codec).withCaching) (fun _ => rfl) input sim key
          h hk, challengeWordSource_block_run_bind]
        have hfresh : ∀ entry ∈ sim.programmed, entry.1 ≠ key := by
          intro entry he hek
          subst hek
          simp only [freshSqueezeKey, Option.filter_eq_some_iff, Bool.not_eq_eq_eq_not,
            Bool.not_true, List.any_eq_false, decide_eq_true_eq, Prod.forall] at hk
          exact hk.2 _ _ he rfl
        simp only [fillWords, map_bind, bind_assoc, bind_map_left, Functor.map_map, List.map_cons]
        exact programmedStep_evalDistEq codec sim.programmed key hfresh
          (fun r cap c => (joinSpongeState r cap,
            ({ table := .forward input (joinSpongeState r cap) :: sim.table
               programmed := (key, joinSpongeState r cap) :: sim.programmed } :
              SimulatorState StmtIn U δ protocol), c))
  · simp only [simulatorWith, simulatorImpl, simulatorInverse, StateT.run_mk]
    cases h : sim.table.inverseLookup output
    · simp only [add_apply_inr, simulatorUniform, liftComp_eq_liftM, bind_pure_comp,
        StateT.run_bind, StateT.run_get, pure_bind, h, StateT.run_lift, StateT.run_map,
        StateT.run_set, map_pure, Functor.map_map, simulateQ_map, h₁, fillWords, bind_map_left,
        h₂]
      exact bind_map_swap_evalDistEq _ _ _
    · simp [h]

end Programmed

/-! ## The fresh-block game and the word game -/

section Games

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

/-- The word-game state that a fresh-block game state could correspond to: the same ambient and
simulator state, with uniform words revealed by the programmed blocks. -/
def fillWordState (codec : Codec protocol U) {σ : Type}
    (state : σ × (SimulatorState StmtIn U δ protocol × Unit)) :
    ProbComp (σ × WordState StmtIn U δ codec) :=
  (fun cache => (state.1, (state.2.1, cache))) <$> fillWords codec state.2.1

/-- The word state map intertwines the fresh-block game with the word game. -/
theorem intertwines_fillWordState [Finite U] (codec : Codec protocol U) {σ : Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp)) :
    QueryImpl.Intertwines (fillWordState (δ := δ) codec)
      (gameImpl ambientImpl (simulatorWith codec
        (freshBlockSource (StmtIn := StmtIn) (U := U) (δ := δ) (protocol := protocol))))
      (gameImpl ambientImpl
        (simulatorWith codec (challengeWordSource codec (wordSampler codec).withCaching))) := by
  refine fun t s => QueryImpl.IntertwinesOn.of_evalDistEq (inv := fun _ => True)
    (fun t s _ => ?_) t s trivial
  obtain ⟨a, sim, ⟨⟩⟩ := s
  rcases t with n | q | q
  · simp only [add_apply_inl, gameImpl, HasQuery.instOfMonadLift_query, add_apply_inr,
      bind_pure_comp, QueryImpl.mk_apply, StateT.run_lift, fillWordState, Functor.map_map,
      bind_map_left]
    exact bind_map_swap_evalDistEq _ _ _
  · simp only [add_apply_inr, add_apply_inl, gameImpl, HasQuery.instOfMonadLift_query,
      bind_pure_comp, QueryImpl.mk_apply, StateT.run_mk, fillWordState, Functor.map_map,
      bind_map_left]
    exact bind_map_swap_evalDistEq _ _ _
  · have := (spongeStep_evalDistEq codec q sim).map fun z => (z.1, (a, z.2))
    simpa [gameImpl, fillWordState] using this

/-- Programming squeeze blocks from fresh uniform blocks or from blocks of cached uniform words
gives the same joint law of the program output and the simulator table. -/
theorem playGame_freshBlock_eq_playWordGame [Finite U] (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    (fun z => (z.1, z.2.1.table)) <$>
        playGame world (simulatorWith (δ := δ) codec freshBlockSource) ({}, ()) program =ᵈ
      (fun z => (z.1, z.2.1.table)) <$>
        playWordGame (δ := δ) codec world (wordSampler codec) (liftPublic program) := by
  have hlift : simulateQ (wordGameImpl codec world.impl (wordSampler (δ := δ) codec))
      (liftPublic program) =
      simulateQ (gameImpl world.impl
        (simulatorWith codec (challengeWordSource codec (wordSampler codec).withCaching)))
        program := by
    unfold liftPublic
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) program
    rcases t with n | q | q <;> simp <;> rfl
  simp only [playGame, playWordGame, hlift, map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun a => ?_
  let : MeasurableSpace (α × SpongeTable StmtIn U) := ⊤
  have key := (intertwines_fillWordState (δ := δ) codec world.impl).evalDist_simulateQ_run program
    (a, ({}, ())) (fun out state => (pure (out, state.2.1.table) : ProbComp _))
  have hstart : fillWordState codec (a, (({} : SimulatorState StmtIn U δ protocol), ())) =
      pure (a, ({}, ∅)) := by
    simp only [fillWordState, fillWords, sampleWords, List.map_nil, map_pure]
    congr
  have hfill : ∀ z : α × (world.State × (SimulatorState StmtIn U δ protocol × Unit)),
      (fillWordState codec z.2 >>= fun state => (pure (z.1, state.2.1.table) : ProbComp _)) =ᵈ
        (pure (z.1, z.2.2.1.table) : ProbComp _) := fun z => by
    simp only [fillWordState, bind_map_left]
    exact EvalDistEq.bind_const _ _
  rw [hstart, pure_bind] at key
  refine EvalDistEq.of_evalDist_eq ?_
  rw [← key, ((EvalDistEq.bind_right _ hfill)).evalDist_eq]

end Games

end Interactive.DuplexSponge
