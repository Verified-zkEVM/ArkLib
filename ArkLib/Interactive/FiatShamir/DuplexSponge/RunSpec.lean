/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Budget
public import ArkLib.Interactive.FiatShamir.DuplexSponge.DecoderBias
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Nondegeneracy

/-!
# Internal run-packed view of arbitrary duplex-sponge protocol trees

An arbitrary `ProtocolSpec` tree can contain zero-length prover messages (`P(0)`), zero-length
verifier challenges (`V(0)`), and consecutive verifier challenges (`V → V`, including across
inhabited `P(0)` or `V(0)` moves). This module builds an internal normalized interaction tree
`packSpec protocol codec` that:

1. skips inhabited `P(0)` moves (unique via `Codec.encode_injective` and
   `Codec.encode_of_parse_eq_some`) while retaining dead `P(0)` branches (`parse #v[] = none`);
2. strips `V(0)` moves (unique via `Codec.decode_surjective`);
3. merges each maximal run of consecutive positive-length challenges (`0 < challengeSize`) into a
   single `.challenge (Vector U totalLen)` move with `decode := id`.

The normalized codec unconditionally satisfies `ChallengesAligned`, has strictly positive challenge
lengths, and preserves `Codec.HasHonestBudget` with the same bound `H`. Its challenge nodes record
the contiguous original positive-length challenge nodes and offsets (`packNodeEntries`), whose
length is bounded by `Codec.HasMaxPosRunLen protocol codec k`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {U : Type}

/-! ## Rate-block subadditivity -/

section RateBlocks

variable [SpongeSize U]

/-- Zero units consume zero rate blocks. -/
@[simp]
theorem rateBlocks_zero : rateBlocks U 0 = 0 := by
  unfold rateBlocks
  exact Nat.div_eq_of_lt (by have := SpongeSize.R_pos U; omega)

/-- The ceiling rate-block count is subadditive. -/
theorem rateBlocks_add_le (a b : Nat) :
    rateBlocks U (a + b) ≤ rateBlocks U a + rateBlocks U b := by
  unfold rateBlocks
  have hR := SpongeSize.R_pos U
  set R := SpongeSize.R U
  have hle : ∀ n : Nat, n ≤ ((n + R - 1) / R) * R := fun n => by
    have hdiv := Nat.div_add_mod (n + R - 1) R
    have hmod := Nat.mod_lt (n + R - 1) hR
    rw [Nat.mul_comm] at hdiv
    omega
  have ha := hle a
  have hb := hle b
  apply Nat.le_of_lt_succ
  apply Nat.div_lt_of_lt_mul
  have hmul : R * ((a + R - 1) / R + (b + R - 1) / R).succ =
      ((a + R - 1) / R) * R + ((b + R - 1) / R) * R + R := by
    rw [Nat.succ_eq_add_one, Nat.mul_comm, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [hmul]
  omega

end RateBlocks

/-! ## Zero-length move lemmas and maximum positive run length -/

namespace Codec

/-- Any prover message with encoded length `0` is unique once `#v[]` parses. -/
theorem eq_of_messageSize_zero_parse_some {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U)
    (hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0)
    (m₀ : X) (hp : codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) = some m₀)
    (m : X) : m = m₀ := by
  have heq : codec.encode ⟨.inl (), rfl⟩ m = codec.encode ⟨.inl (), rfl⟩ m₀ := by
    rw [codec.encode_of_parse_eq_some ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) m₀ hp]
    ext i hi
    omega
  exact codec.encode_injective ⟨.inl (), rfl⟩ heq

/-- A prover message with encoded length `0` is empty when `#v[]` fails to parse. -/
theorem isEmpty_of_messageSize_zero_parse_none {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U)
    (hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0)
    (hp : codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) = none) :
    IsEmpty X := by
  refine ⟨fun m => ?_⟩
  have heq : codec.encode ⟨.inl (), rfl⟩ m = #v[].cast hsz.symm := by ext i hi; omega
  have hparse := codec.parse_encode ⟨.inl (), rfl⟩ m
  rw [heq, hp] at hparse
  cases hparse

/-- A zero-length verifier challenge is uniquely determined by decoding `#v[]`. -/
theorem eq_of_challengeSize_zero {C : Type} {rest : PUnit → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge C) rest) U)
    (hsz : codec.challengeSize ⟨.inl (), rfl⟩ = 0) (c : C) :
    c = codec.decode ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) := by
  obtain ⟨v, rfl⟩ := codec.decode_surjective ⟨.inl (), rfl⟩ c
  congr 1
  ext i hi
  omega

/-- Along every reachable branch, starting with `cur` consecutive positive-length challenges
already seen in the current run, at most `k` positive-length challenges occur consecutively when
skipping inhabited `P(0)` and `V(0)` moves. Dead `P(0)` branches terminate the run. -/
def HasMaxPosRunLenFrom (k : Nat) : Nat → (protocol : ProtocolSpec) → Codec protocol U → Prop
  | cur, .pure _, _ => cur ≤ k
  | cur, .liftBind (.message X) rest, codec =>
      let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
      if h : codec.messageSize root = 0 then
        match codec.parse root (#v[].cast h.symm) with
        | some m₀ => HasMaxPosRunLenFrom k cur (rest m₀) (codec.child m₀)
        | none => cur ≤ k
      else
        cur ≤ k ∧ ∀ m : X, HasMaxPosRunLenFrom k 0 (rest m) (codec.child m)
  | cur, .liftBind (.challenge _) rest, codec =>
      let root : ChallengeNode plainRoles (.liftBind (.challenge _) rest) := ⟨.inl (), rfl⟩
      let cur' := if 0 < codec.challengeSize root then cur + 1 else cur
      cur' ≤ k ∧ HasMaxPosRunLenFrom k cur' (rest ()) (codec.child ())

/-- Every branch of `protocol` contains at most `k` consecutive positive-length verifier
challenges when skipping inhabited `P(0)` and `V(0)` moves. -/
def HasMaxPosRunLen (protocol : ProtocolSpec) (codec : Codec protocol U) (k : Nat) : Prop :=
  HasMaxPosRunLenFrom k 0 protocol codec

/-- Monotonicity of `HasMaxPosRunLenFrom` in both `k` and `cur`. -/
theorem hasMaxPosRunLenFrom_mono :
    ∀ {protocol : ProtocolSpec} {codec : Codec protocol U} {k₁ k₂ cur₁ cur₂ : Nat},
      HasMaxPosRunLenFrom k₁ cur₁ protocol codec →
      k₁ ≤ k₂ → cur₂ + k₁ ≤ cur₁ + k₂ → cur₂ ≤ cur₁ →
      HasMaxPosRunLenFrom k₂ cur₂ protocol codec
  | .pure _, _, _, _, cur₁, cur₂, h, _, hk, _ => by
      change cur₁ ≤ _ at h; change cur₂ ≤ _; omega
  | .liftBind (.message _) _, codec, _, _, _, _, h, hkle, hk, hcur => by
      unfold HasMaxPosRunLenFrom at h ⊢
      by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
      · simp only [hsz, ↓reduceDIte] at h ⊢
        cases hp : codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) with
        | some m₀ => rw [hp] at h; exact hasMaxPosRunLenFrom_mono h hkle hk hcur
        | none => rw [hp] at h; omega
      · simp only [hsz, ↓reduceDIte] at h ⊢
        exact ⟨by omega, fun m => hasMaxPosRunLenFrom_mono (h.2 m) hkle (by omega) le_rfl⟩
  | .liftBind (.challenge _) _, codec, _, _, _, _, h, hkle, hk, hcur => by
      unfold HasMaxPosRunLenFrom at h ⊢
      by_cases hsz : 0 < codec.challengeSize ⟨.inl (), rfl⟩
      · simp only [hsz, ↓reduceIte] at h ⊢
        exact ⟨by omega, hasMaxPosRunLenFrom_mono h.2 hkle (by omega) (by omega)⟩
      · simp only [hsz, ↓reduceIte] at h ⊢
        exact ⟨by omega, hasMaxPosRunLenFrom_mono h.2 hkle hk hcur⟩

/-- Raising the run-length bound preserves `HasMaxPosRunLen`. -/
theorem hasMaxPosRunLen_mono {protocol : ProtocolSpec} {codec : Codec protocol U}
    {k₁ k₂ : Nat} (h : HasMaxPosRunLen protocol codec k₁) (hk : k₁ ≤ k₂) :
    HasMaxPosRunLen protocol codec k₂ :=
  hasMaxPosRunLenFrom_mono h hk (by omega) le_rfl

private theorem hasMaxPosRunLenFrom_of_alignedFrom :
    ∀ {protocol : ProtocolSpec} {codec : Codec protocol U} {fresh : Bool},
      AlignedFrom protocol fresh codec →
      HasMaxPosRunLenFrom 1 (if fresh then 0 else 1) protocol codec
  | .pure _, _, fresh, _ => by cases fresh <;> simp [HasMaxPosRunLenFrom]
  | .liftBind (.message _) _, codec, fresh, h => by
      change ∀ m, AlignedFrom _ _ _ at h
      unfold HasMaxPosRunLenFrom
      by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
      · simp only [hsz, ↓reduceDIte]
        cases hp : codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) with
        | some m₀ =>
            have hm := h m₀
            have hor : (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) = fresh := by
              rw [decide_eq_false (by omega), Bool.or_false]
            rw [hor] at hm
            exact hasMaxPosRunLenFrom_of_alignedFrom hm
        | none => dsimp only; cases fresh <;> decide
      · simp only [hsz, ↓reduceDIte]
        refine ⟨by cases fresh <;> decide, fun m => ?_⟩
        have hm := h m
        have hor : (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) = true := by
          rw [decide_eq_true (Nat.pos_of_ne_zero hsz), Bool.or_true]
        rw [hor] at hm
        exact hasMaxPosRunLenFrom_of_alignedFrom hm
  | .liftBind (.challenge _) _, codec, fresh, h => by
      obtain ⟨rfl, hrest⟩ := h
      unfold HasMaxPosRunLenFrom
      have hih := hasMaxPosRunLenFrom_of_alignedFrom hrest
      by_cases hsz : 0 < codec.challengeSize ⟨.inl (), rfl⟩
      · simp only [hsz, ↓reduceIte]; exact ⟨le_rfl, hih⟩
      · simp only [hsz, ↓reduceIte]
        exact ⟨Nat.zero_le 1, hasMaxPosRunLenFrom_mono hih le_rfl (by omega) (by omega)⟩

/-- Every rate-aligned codec has at most one positive-length challenge per run. -/
theorem hasMaxPosRunLen_one_of_challengesAligned {protocol : ProtocolSpec}
    (codec : Codec protocol U) (h : codec.ChallengesAligned) :
    HasMaxPosRunLen protocol codec 1 :=
  hasMaxPosRunLenFrom_of_alignedFrom h

private theorem hasMaxPosRunLenFrom_of_positionBudget :
    ∀ {protocol : ProtocolSpec} {codec : Codec protocol U}
      {bound : ChallengeNode plainRoles protocol → NNReal} {allowances : List NNReal}
      {cur : Nat},
      PositionBudget protocol bound allowances →
      HasMaxPosRunLenFrom (cur + allowances.length) cur protocol codec
  | .pure _, _, _, _, _, _ => by simp [HasMaxPosRunLenFrom]
  | .liftBind (.message _) _, codec, _, _, cur, h => by
      change ∀ x, PositionBudget _ _ _ at h
      unfold HasMaxPosRunLenFrom
      by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
      · simp only [hsz, ↓reduceDIte]
        cases codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) with
        | some m₀ => exact hasMaxPosRunLenFrom_of_positionBudget (h m₀)
        | none => omega
      · simp only [hsz, ↓reduceDIte]
        exact ⟨by omega, fun m =>
          hasMaxPosRunLenFrom_mono (hasMaxPosRunLenFrom_of_positionBudget (cur := 0) (h m))
            (by omega) (by omega) le_rfl⟩
  | .liftBind (.challenge _) _, _, _, [], _, h => False.elim h
  | .liftBind (.challenge _) _, codec, _, _ :: _, cur, h => by
      unfold HasMaxPosRunLenFrom
      have hih := hasMaxPosRunLenFrom_of_positionBudget (codec := codec.child ())
        (cur := if 0 < codec.challengeSize ⟨.inl (), rfl⟩ then cur + 1 else cur) h.2
      by_cases hsz : 0 < codec.challengeSize ⟨.inl (), rfl⟩
      · simp only [hsz, ↓reduceIte, List.length_cons] at hih ⊢
        exact ⟨by omega, hasMaxPosRunLenFrom_mono hih (by omega) (by omega) le_rfl⟩
      · simp only [hsz, ↓reduceIte, List.length_cons] at hih ⊢
        exact ⟨by omega, hasMaxPosRunLenFrom_mono hih (by omega) (by omega) le_rfl⟩

/-- Any codec equipped with a `PositionBudget` has a finite positive run-length bound. -/
theorem hasMaxPosRunLen_of_positionBudget {protocol : ProtocolSpec} (codec : Codec protocol U)
    {bound : ChallengeNode plainRoles protocol → NNReal} {allowances : List NNReal}
    (h : PositionBudget protocol bound allowances) :
    HasMaxPosRunLen protocol codec allowances.length := by
  unfold HasMaxPosRunLen
  have := hasMaxPosRunLenFrom_of_positionBudget (codec := codec) (cur := 0) h
  simpa only [Nat.zero_add] using this

/-- Every `PathBias` gives a finite positive run-length bound `bias.allowances.length`. -/
theorem PathBias.hasMaxPosRunLen {protocol : ProtocolSpec} {codec : Codec protocol U}
    [SampleableType U] [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (bias : PathBias protocol codec) :
    HasMaxPosRunLen protocol codec bias.allowances.length :=
  hasMaxPosRunLen_of_positionBudget codec bias.covers

end Codec

/-! ## Packed runs and their metadata -/

/-- A positive-length verifier challenge occurring at offset `off` within a packed run. -/
structure RunEntry {protocol : ProtocolSpec} (codec : Codec protocol U) where
  node : ChallengeNode plainRoles protocol
  off : Nat
  pos : 0 < codec.challengeSize node

namespace RunEntry

/-- Lift a run entry from a child subtree into the parent protocol. -/
def liftChild {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {parent : Codec (.liftBind a next) U} (branch : PlainPoly.B a)
    (e : RunEntry (parent.child branch)) : RunEntry parent where
  node := ⟨.inr ⟨branch, e.node.val⟩, e.node.property⟩
  off := e.off
  pos := e.pos

/-- Contiguous layout of run entries covering `[off, total)`. -/
def Contiguous {protocol : ProtocolSpec} {codec : Codec protocol U} :
    Nat → List (RunEntry codec) → Nat → Prop
  | off, [], total => off = total
  | off, e :: rest, total =>
      e.off = off ∧ Contiguous (off + codec.challengeSize e.node) rest total

theorem contiguous_liftChild {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {parent : Codec (.liftBind a next) U} (branch : PlainPoly.B a) :
    ∀ {off total : Nat} {entries : List (RunEntry (parent.child branch))},
      Contiguous off entries total → Contiguous off (entries.map (liftChild branch)) total
  | _, _, [], h => h
  | _, _, _ :: _, ⟨hoff, hrest⟩ => ⟨hoff, contiguous_liftChild branch hrest⟩

theorem liftChild_node_ne_root {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {parent : Codec (.liftBind a next) U} (branch : PlainPoly.B a)
    (e : RunEntry (parent.child branch))
    (h : owner plainRoles (Node.position (.liftBind a next) (.inl ())) = .receiver) :
    (liftChild branch e).node ≠ ⟨.inl (), h⟩ := fun heq =>
  nomatch congrArg Subtype.val heq

theorem liftChild_node_inj {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {parent : Codec (.liftBind a next) U} (branch : PlainPoly.B a)
    {e₁ e₂ : RunEntry (parent.child branch)}
    (h : (liftChild branch e₁).node = (liftChild branch e₂).node) : e₁.node = e₂.node :=
  Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2)

theorem liftChild_nodup {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {parent : Codec (.liftBind a next) U} (branch : PlainPoly.B a)
    {entries : List (RunEntry (parent.child branch))}
    (h : (entries.map RunEntry.node).Nodup) :
    ((entries.map (liftChild branch)).map RunEntry.node).Nodup := by
  let f : ChallengeNode plainRoles (next branch) → ChallengeNode plainRoles (.liftBind a next) :=
    fun n => ⟨.inr ⟨branch, n.val⟩, n.property⟩
  have hf : Function.Injective f := fun _ _ heq =>
    Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val heq))).2)
  have heq : (entries.map (liftChild branch)).map RunEntry.node =
      (entries.map RunEntry.node).map f := by
    simp only [List.map_map, Function.comp_def, f, liftChild]
  rw [heq]
  exact h.map hf

end RunEntry

/-- The packed protocol spec, its codec, and the original positive-length challenge nodes mapped
to each packed challenge node. -/
structure PackedData (U : Type) (protocol : ProtocolSpec) (origCodec : Codec protocol U) :
    Type 1 where
  spec : ProtocolSpec
  codec : Codec spec U
  entries : ChallengeNode plainRoles spec → List (RunEntry origCodec)

/-- One maximal challenge run starting at offset `off`, with its packed continuation subtree. -/
structure RunData (U : Type) (protocol : ProtocolSpec) (origCodec : Codec protocol U) :
    Type 1 where
  totalLen : Nat
  entries : List (RunEntry origCodec)
  tail : PackedData U protocol origCodec

/-- Lift `PackedData` from a child branch into a parent protocol. -/
def PackedData.liftChild {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {parent : Codec (.liftBind a next) U} (branch : PlainPoly.B a)
    (d : PackedData U (next branch) (parent.child branch)) :
    PackedData U (.liftBind a next) parent where
  spec := d.spec
  codec := d.codec
  entries q := (d.entries q).map (RunEntry.liftChild branch)

/-- Keep a prover-message root while packing each branch. -/
def PackedData.mkMessage {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U)
    (children : ∀ m : X, PackedData U (rest m) (codec.child m)) :
    PackedData U (.liftBind (.message X) rest) codec where
  spec := .liftBind (.message X) fun m => (children m).spec
  codec :=
    { messageSize := fun
        | ⟨.inl (), _⟩ => codec.messageSize ⟨.inl (), rfl⟩
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.messageSize ⟨n, h⟩
      challengeSize := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.challengeSize ⟨n, h⟩
      encode := fun
        | ⟨.inl (), _⟩ => codec.encode ⟨.inl (), rfl⟩
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.encode ⟨n, h⟩
      parse := fun
        | ⟨.inl (), _⟩ => codec.parse ⟨.inl (), rfl⟩
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.parse ⟨n, h⟩
      parse_encode := fun
        | ⟨.inl (), _⟩ => codec.parse_encode ⟨.inl (), rfl⟩
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.parse_encode ⟨n, h⟩
      encode_of_parse_eq_some := fun
        | ⟨.inl (), _⟩ => codec.encode_of_parse_eq_some ⟨.inl (), rfl⟩
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.encode_of_parse_eq_some ⟨n, h⟩
      decode := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.decode ⟨n, h⟩
      decode_surjective := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨m, n⟩, h⟩ => (children m).codec.decode_surjective ⟨n, h⟩ }
  entries
    | ⟨.inl (), h⟩ => nomatch h
    | ⟨.inr ⟨m, n⟩, h⟩ => ((children m).entries ⟨n, h⟩).map (RunEntry.liftChild m)

/-- Wrap a nonempty collected run as one `.challenge (Vector U r.totalLen)` node. -/
def RunData.toPacked {protocol : ProtocolSpec} {origCodec : Codec protocol U}
    (r : RunData U protocol origCodec) : PackedData U protocol origCodec where
  spec := .liftBind (.challenge (Vector U r.totalLen)) fun _ => r.tail.spec
  codec :=
    { messageSize := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.messageSize ⟨n, h⟩
      challengeSize := fun
        | ⟨.inl (), _⟩ => r.totalLen
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.challengeSize ⟨n, h⟩
      encode := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.encode ⟨n, h⟩
      parse := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.parse ⟨n, h⟩
      parse_encode := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.parse_encode ⟨n, h⟩
      encode_of_parse_eq_some := fun
        | ⟨.inl (), h⟩ => nomatch h
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.encode_of_parse_eq_some ⟨n, h⟩
      decode := fun
        | ⟨.inl (), _⟩ => id
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.decode ⟨n, h⟩
      decode_surjective := fun
        | ⟨.inl (), _⟩ => Function.surjective_id
        | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.codec.decode_surjective ⟨n, h⟩ }
  entries
    | ⟨.inl (), _⟩ => r.entries
    | ⟨.inr ⟨(), n⟩, h⟩ => r.tail.entries ⟨n, h⟩

/-- Step a `RunData` past a leading verifier challenge at offset `0`. -/
def RunData.consChallenge {C : Type} {rest : PUnit → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge C) rest) U)
    (r : RunData U (rest ()) (codec.child ())) :
    RunData U (.liftBind (.challenge C) rest) codec :=
  let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
  if h : 0 < codec.challengeSize root then
    { totalLen := r.totalLen
      entries := ⟨root, 0, h⟩ :: r.entries.map (RunEntry.liftChild (a := .challenge C) ())
      tail := r.tail.liftChild (a := .challenge C) () }
  else
    { totalLen := r.totalLen
      entries := r.entries.map (RunEntry.liftChild (a := .challenge C) ())
      tail := r.tail.liftChild (a := .challenge C) () }

mutual

/-- Build the internal run-packed specification, codec, and node map in one structural pass. -/
def packData : (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    PackedData U protocol codec
  | .pure A, codec => { spec := .pure A, codec := codec, entries := fun q => q.val.elim }
  | .liftBind (.message X) rest, codec =>
      let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
      if h : codec.messageSize root = 0 then
        match codec.parse root (#v[].cast h.symm) with
        | some m₀ => (packData (rest m₀) (codec.child m₀)).liftChild m₀
        | none => PackedData.mkMessage codec fun m => packData (rest m) (codec.child m)
      else
        PackedData.mkMessage codec fun m => packData (rest m) (codec.child m)
  | .liftBind (.challenge _) rest, codec =>
      let len := codec.challengeSize ⟨.inl (), rfl⟩
      let r := (collectRun len (rest ()) (codec.child ())).consChallenge codec
      if 0 < r.totalLen then r.toPacked else r.tail

/-- Collect one maximal run of positive-length challenges starting at offset `off`, skipping
`V(0)` and inhabited `P(0)`, and pack the continuation subtree. -/
def collectRun (off : Nat) : (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    RunData U protocol codec
  | .pure A, codec =>
      { totalLen := off
        entries := []
        tail := { spec := .pure A, codec := codec, entries := fun q => q.val.elim } }
  | .liftBind (.message X) rest, codec =>
      let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
      if h : codec.messageSize root = 0 then
        match codec.parse root (#v[].cast h.symm) with
        | some m₀ =>
            let r := collectRun off (rest m₀) (codec.child m₀)
            { totalLen := r.totalLen
              entries := r.entries.map (RunEntry.liftChild (a := .message X) m₀)
              tail := r.tail.liftChild (a := .message X) m₀ }
        | none =>
            { totalLen := off
              entries := []
              tail := PackedData.mkMessage codec fun m => packData (rest m) (codec.child m) }
      else
        { totalLen := off
          entries := []
          tail := PackedData.mkMessage codec fun m => packData (rest m) (codec.child m) }
  | .liftBind (.challenge C) rest, codec =>
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let r := collectRun (off + codec.challengeSize root) (rest ()) (codec.child ())
      if h : 0 < codec.challengeSize root then
        { totalLen := r.totalLen
          entries := ⟨root, off, h⟩ :: r.entries.map (RunEntry.liftChild (a := .challenge C) ())
          tail := r.tail.liftChild (a := .challenge C) () }
      else
        { totalLen := r.totalLen
          entries := r.entries.map (RunEntry.liftChild (a := .challenge C) ())
          tail := r.tail.liftChild (a := .challenge C) () }

end

/-- The internal run-packed protocol specification. -/
abbrev packSpec (protocol : ProtocolSpec) (codec : Codec protocol U) : ProtocolSpec :=
  (packData protocol codec).spec

/-- The internal run-packed codec. -/
abbrev packCodec (protocol : ProtocolSpec) (codec : Codec protocol U) :
    Codec (packSpec protocol codec) U :=
  (packData protocol codec).codec

/-- The original positive-length challenge nodes and byte offsets covered by one packed challenge
node. -/
abbrev packNodeEntries (protocol : ProtocolSpec) (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) : List (RunEntry codec) :=
  (packData protocol codec).entries q

/-! ## Bundled structural invariants -/

section Invariants

variable [SpongeSize U]

private theorem hasHonestBudget_mono :
    ∀ {protocol : ProtocolSpec} {codec : Codec protocol U} {H₁ H₂ : Nat},
      Codec.HasHonestBudget protocol codec H₁ → H₁ ≤ H₂ →
      Codec.HasHonestBudget protocol codec H₂
  | .pure _, _, _, _, _, _ => trivial
  | .liftBind (.message _) _, _, _, _, ⟨hcost, hrest⟩, hle =>
      ⟨hcost.trans hle, fun m => hasHonestBudget_mono (hrest m) (by omega)⟩
  | .liftBind (.challenge _) _, _, _, _, ⟨hcost, hrest⟩, hle =>
      ⟨hcost.trans hle, hasHonestBudget_mono hrest (by omega)⟩

/-- All structural invariants carried by a `PackedData` node. -/
private structure PackedInv {protocol : ProtocolSpec} {codec : Codec protocol U}
    (d : PackedData U protocol codec) : Prop where
  aligned : d.codec.ChallengesAligned
  pos : ∀ q, 0 < d.codec.challengeSize q
  budget : ∀ {H}, Codec.HasHonestBudget protocol codec H →
    Codec.HasHonestBudget d.spec d.codec H
  contiguous : ∀ q, RunEntry.Contiguous 0 (d.entries q) (d.codec.challengeSize q)
  len_le : ∀ {k}, Codec.HasMaxPosRunLen protocol codec k → ∀ q, (d.entries q).length ≤ k
  nodup : ∀ q, ((d.entries q).map RunEntry.node).Nodup
  disjoint : ∀ {q₁ q₂ e₁ e₂},
    e₁ ∈ d.entries q₁ → e₂ ∈ d.entries q₂ → e₁.node = e₂.node → q₁ = q₂

/-- All structural invariants carried by a `RunData` segment starting at `(off, cur)`. -/
private structure RunInv (off cur : Nat) {protocol : ProtocolSpec} {codec : Codec protocol U}
    (r : RunData U protocol codec) : Prop where
  off_le : off ≤ r.totalLen
  tail_alignedT : Codec.AlignedFrom r.tail.spec true r.tail.codec
  tail_alignedF : Codec.AlignedFrom r.tail.spec false r.tail.codec
  tail_pos : ∀ q, 0 < r.tail.codec.challengeSize q
  budget : ∀ {H}, Codec.HasHonestBudget protocol codec H →
    rateBlocks U (r.totalLen - off) ≤ H ∧
      Codec.HasHonestBudget r.tail.spec r.tail.codec (H - rateBlocks U (r.totalLen - off))
  contiguous : RunEntry.Contiguous off r.entries r.totalLen
  tail_contiguous : ∀ q, RunEntry.Contiguous 0 (r.tail.entries q) (r.tail.codec.challengeSize q)
  len_le : ∀ {k}, Codec.HasMaxPosRunLenFrom k cur protocol codec → cur + r.entries.length ≤ k
  tail_len_le : ∀ {k}, Codec.HasMaxPosRunLenFrom k cur protocol codec →
    ∀ q, (r.tail.entries q).length ≤ k
  nodup : (r.entries.map RunEntry.node).Nodup
  tail_nodup : ∀ q, ((r.tail.entries q).map RunEntry.node).Nodup
  disjoint_run_tail : ∀ {q e₁ e₂},
    e₁ ∈ r.entries → e₂ ∈ r.tail.entries q → e₁.node ≠ e₂.node
  disjoint_tail : ∀ {q₁ q₂ e₁ e₂},
    e₁ ∈ r.tail.entries q₁ → e₂ ∈ r.tail.entries q₂ → e₁.node = e₂.node → q₁ = q₂

private theorem PackedInv.liftChild {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {parent : Codec (.liftBind a next) U} (branch : PlainPoly.B a)
    {d : PackedData U (next branch) (parent.child branch)} (hd : PackedInv d)
    (hbudget : ∀ {H}, Codec.HasHonestBudget (.liftBind a next) parent H →
      Codec.HasHonestBudget (next branch) (parent.child branch) H)
    (hrun : ∀ {k}, Codec.HasMaxPosRunLen (.liftBind a next) parent k →
      Codec.HasMaxPosRunLen (next branch) (parent.child branch) k) :
    PackedInv (d.liftChild branch) where
  aligned := hd.aligned
  pos := hd.pos
  budget hB := hd.budget (hbudget hB)
  contiguous q := RunEntry.contiguous_liftChild branch (hd.contiguous q)
  len_le hR q := by simpa only [PackedData.liftChild, List.length_map] using hd.len_le (hrun hR) q
  nodup q := RunEntry.liftChild_nodup branch (hd.nodup q)
  disjoint h₁ h₂ heq := by
    obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
    obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
    exact hd.disjoint h₁' h₂' (RunEntry.liftChild_node_inj branch heq)

private theorem PackedInv.mkMessage_aligned {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U)
    (children : ∀ m : X, PackedData U (rest m) (codec.child m))
    (hchildren : ∀ m, PackedInv (children m))
    (hdead : codec.messageSize ⟨.inl (), rfl⟩ = 0 → IsEmpty X) (fresh : Bool) :
    Codec.AlignedFrom (PackedData.mkMessage codec children).spec fresh
      (PackedData.mkMessage codec children).codec := by
  intro m
  by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
  · exact (hdead hsz).elim m
  · have hor : (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) = true := by
      rw [decide_eq_true (Nat.pos_of_ne_zero hsz), Bool.or_true]
    change Codec.AlignedFrom (children m).spec
      (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) (children m).codec
    rw [hor]
    exact (hchildren m).aligned

private theorem PackedInv.mkMessage {X : Type} {rest : X → ProtocolSpec}
    (codec : Codec (.liftBind (.message X) rest) U)
    (children : ∀ m : X, PackedData U (rest m) (codec.child m))
    (hchildren : ∀ m, PackedInv (children m))
    (hdead : codec.messageSize ⟨.inl (), rfl⟩ = 0 → IsEmpty X) :
    PackedInv (PackedData.mkMessage codec children) where
  aligned := PackedInv.mkMessage_aligned codec children hchildren hdead true
  pos q := by
    rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨m, n⟩
    · exact nomatch h
    · exact (hchildren m).pos ⟨n, h⟩
  budget hB := ⟨hB.1, fun m => (hchildren m).budget (hB.2 m)⟩
  contiguous q := by
    rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨m, n⟩
    · exact nomatch h
    · exact RunEntry.contiguous_liftChild m ((hchildren m).contiguous ⟨n, h⟩)
  len_le {k} hR q := by
    rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨m, n⟩
    · exact nomatch h
    · change ((children m).entries ⟨n, h⟩ |>.map (RunEntry.liftChild m)).length ≤ k
      rw [List.length_map]
      by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
      · exact False.elim ((hdead hsz).false m)
      · have hrm : Codec.HasMaxPosRunLen (rest m) (codec.child m) k := by
          unfold Codec.HasMaxPosRunLen Codec.HasMaxPosRunLenFrom at hR
          simp only [hsz, ↓reduceDIte] at hR
          exact hR.2 m
        exact (hchildren m).len_le hrm ⟨n, h⟩
  nodup q := by
    rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨m, n⟩
    · exact nomatch h
    · exact RunEntry.liftChild_nodup m ((hchildren m).nodup ⟨n, h⟩)
  disjoint {q₁ q₂ _ _} h₁ h₂ heq := by
    rcases q₁ with ⟨qv₁, hp₁⟩; rcases qv₁ with ⟨⟩ | ⟨m₁, n₁⟩
    · exact nomatch hp₁
    rcases q₂ with ⟨qv₂, hp₂⟩; rcases qv₂ with ⟨⟩ | ⟨m₂, n₂⟩
    · exact nomatch hp₂
    obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
    obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
    have hm : m₁ = m₂ := (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val heq))).1
    subst hm
    cases (hchildren m₁).disjoint h₁' h₂' (RunEntry.liftChild_node_inj m₁ heq)
    rfl

private theorem RunInv.stopMessage {X : Type} {rest : X → ProtocolSpec}
    (off cur : Nat) (codec : Codec (.liftBind (.message X) rest) U)
    (children : ∀ m : X, PackedData U (rest m) (codec.child m))
    (hchildren : ∀ m, PackedInv (children m))
    (hdead : codec.messageSize ⟨.inl (), rfl⟩ = 0 → IsEmpty X)
    (hcur_le : ∀ {k}, Codec.HasMaxPosRunLenFrom k cur (.liftBind (.message X) rest) codec →
      cur ≤ k)
    (hchild_run : ∀ {k}, Codec.HasMaxPosRunLenFrom k cur (.liftBind (.message X) rest) codec →
      ∀ m : X, Codec.HasMaxPosRunLen (rest m) (codec.child m) k) :
    RunInv off cur (U := U)
      { totalLen := off, entries := [], tail := PackedData.mkMessage codec children } where
  off_le := le_rfl
  tail_alignedT := PackedInv.mkMessage_aligned codec children hchildren hdead true
  tail_alignedF := PackedInv.mkMessage_aligned codec children hchildren hdead false
  tail_pos := (PackedInv.mkMessage codec children hchildren hdead).pos
  budget hB := by
    simp only [Nat.sub_self, rateBlocks_zero, Nat.zero_le, Nat.sub_zero, true_and]
    exact (PackedInv.mkMessage codec children hchildren hdead).budget hB
  contiguous := rfl
  tail_contiguous := (PackedInv.mkMessage codec children hchildren hdead).contiguous
  len_le hR := by simpa using hcur_le hR
  tail_len_le hR q := by
    rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨m, n⟩
    · exact nomatch h
    · change (((children m).entries ⟨n, h⟩).map (RunEntry.liftChild m)).length ≤ _
      rw [List.length_map]
      exact (hchildren m).len_le (hchild_run hR m) ⟨n, h⟩
  nodup := List.nodup_nil
  tail_nodup := (PackedInv.mkMessage codec children hchildren hdead).nodup
  disjoint_run_tail h₁ := nomatch h₁
  disjoint_tail := (PackedInv.mkMessage codec children hchildren hdead).disjoint

private theorem RunInv.consChallenge {C : Type} {rest : PUnit → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge C) rest) U)
    {r : RunData U (rest ()) (codec.child ())}
    (hr : RunInv (codec.challengeSize ⟨.inl (), rfl⟩)
      (if 0 < codec.challengeSize ⟨.inl (), rfl⟩ then 1 else 0) r) :
    RunInv 0 0 (r.consChallenge codec) := by
  let len := codec.challengeSize ⟨.inl (), rfl⟩
  have hcons_body :
      ∀ (entries : List (RunEntry codec))
        (hcont : RunEntry.Contiguous 0 entries r.totalLen)
        (hlen : ∀ {k}, Codec.HasMaxPosRunLen (.liftBind (.challenge C) rest) codec k →
          entries.length ≤ k)
        (hnd : (entries.map RunEntry.node).Nodup)
        (hdisj : ∀ {q e₁ e₂}, e₁ ∈ entries →
          e₂ ∈ (r.tail.liftChild (a := .challenge C) ()).entries q →
          e₁.node ≠ e₂.node),
      RunInv 0 0 (U := U)
        { totalLen := r.totalLen, entries := entries,
          tail := r.tail.liftChild (a := .challenge C) () } := by
    intro entries hcont hlen hnd hdisj
    refine
      { off_le := Nat.zero_le _
        tail_alignedT := hr.tail_alignedT
        tail_alignedF := hr.tail_alignedF
        tail_pos := hr.tail_pos
        budget := fun {H} ⟨hcost, hrest⟩ => by
          have hge := hr.off_le
          obtain ⟨hsubCost, hsubTail⟩ := hr.budget hrest
          have hsplit : rateBlocks U r.totalLen ≤
              rateBlocks U (codec.challengeSize ⟨.inl (), rfl⟩) +
                rateBlocks U (r.totalLen - codec.challengeSize ⟨.inl (), rfl⟩) := by
            have hsum : r.totalLen = codec.challengeSize ⟨.inl (), rfl⟩ +
                (r.totalLen - codec.challengeSize ⟨.inl (), rfl⟩) := by omega
            conv_lhs => rw [hsum]
            exact rateBlocks_add_le (U := U) _ _
          change rateBlocks U (r.totalLen - 0) ≤ H ∧
            Codec.HasHonestBudget r.tail.spec r.tail.codec (H - rateBlocks U (r.totalLen - 0))
          rw [Nat.sub_zero]
          exact ⟨by omega, hasHonestBudget_mono hsubTail (by omega)⟩
        contiguous := hcont
        tail_contiguous := fun q =>
          RunEntry.contiguous_liftChild (a := .challenge C) () (hr.tail_contiguous q)
        len_le := fun hR => by simpa using hlen hR
        tail_len_le := fun {k} hR q => by
          have hrest : Codec.HasMaxPosRunLenFrom k
              (if 0 < codec.challengeSize ⟨.inl (), rfl⟩ then 1 else 0)
              (rest ()) (codec.child ()) := by
            unfold Codec.HasMaxPosRunLenFrom at hR
            exact hR.2
          change ((r.tail.entries q).map (RunEntry.liftChild (a := .challenge C) ())).length ≤ k
          rw [List.length_map]
          exact hr.tail_len_le hrest q
        nodup := hnd
        tail_nodup := fun q =>
          RunEntry.liftChild_nodup (a := .challenge C) () (hr.tail_nodup q)
        disjoint_run_tail := hdisj
        disjoint_tail := fun h₁ h₂ heq => by
          obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
          obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
          exact hr.disjoint_tail h₁' h₂' (RunEntry.liftChild_node_inj (a := .challenge C) () heq) }
  unfold RunData.consChallenge
  by_cases hpos : 0 < len
  · have hpos' : 0 < codec.challengeSize ⟨.inl (), rfl⟩ := hpos
    simp only [hpos', ↓reduceDIte]
    refine hcons_body _ ⟨rfl, by simpa [Nat.zero_add] using
        RunEntry.contiguous_liftChild (a := .challenge C) () hr.contiguous⟩ ?_ ?_ ?_
    · intro k hR
      have hrest : Codec.HasMaxPosRunLenFrom k 1 (rest ()) (codec.child ()) := by
        unfold Codec.HasMaxPosRunLen Codec.HasMaxPosRunLenFrom at hR
        simpa only [hpos', ↓reduceIte] using hR.2
      have hle := hr.len_le (by simpa only [len, hpos', ↓reduceIte] using hrest)
      simp only [hpos', ↓reduceIte] at hle
      simp only [List.length_cons, List.length_map]
      omega
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_,
        RunEntry.liftChild_nodup (a := .challenge C) () hr.nodup⟩
      simp only [List.map_map] at hmem
      obtain ⟨e, _, heq⟩ := List.mem_map.mp hmem
      simp only [Function.comp_def, RunEntry.liftChild] at heq
      cases congrArg Subtype.val heq
    · intro q e₁ e₂ h₁ h₂
      obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
      rcases List.mem_cons.mp h₁ with he₁ | h₁'
      · rw [he₁]
        exact (RunEntry.liftChild_node_ne_root (a := .challenge C) () e₂' rfl).symm
      · obtain ⟨e₁', h₁'', rfl⟩ := List.mem_map.mp h₁'
        exact fun heq => hr.disjoint_run_tail h₁'' h₂'
          (RunEntry.liftChild_node_inj (a := .challenge C) () heq)
  · have hpos' : ¬ 0 < codec.challengeSize ⟨.inl (), rfl⟩ := hpos
    have hlen0 : codec.challengeSize ⟨.inl (), rfl⟩ = 0 := Nat.eq_zero_of_not_pos hpos'
    simp only [hpos', ↓reduceDIte]
    have hcont0 : RunEntry.Contiguous 0
        (r.entries.map (RunEntry.liftChild (a := .challenge C) ())) r.totalLen := by
      have hc := RunEntry.contiguous_liftChild (a := .challenge C) () hr.contiguous
      rwa [hlen0] at hc
    refine hcons_body _ hcont0 ?_
      (RunEntry.liftChild_nodup (a := .challenge C) () hr.nodup) ?_
    · intro k hR
      have hrest : Codec.HasMaxPosRunLenFrom k 0 (rest ()) (codec.child ()) := by
        unfold Codec.HasMaxPosRunLen Codec.HasMaxPosRunLenFrom at hR
        simpa only [hpos', ↓reduceIte] using hR.2
      have hle := hr.len_le (by simpa only [len, hpos', ↓reduceIte] using hrest)
      simp only [hpos', ↓reduceIte, Nat.zero_add] at hle
      rw [List.length_map]
      exact hle
    · intro q e₁ e₂ h₁ h₂
      obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
      obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
      exact fun heq => hr.disjoint_run_tail h₁' h₂'
        (RunEntry.liftChild_node_inj (a := .challenge C) () heq)

private theorem RunInv.toPacked_or_tail {protocol : ProtocolSpec} {codec : Codec protocol U}
    {r : RunData U protocol codec} (hr : RunInv 0 0 r) :
    PackedInv (if 0 < r.totalLen then r.toPacked else r.tail) := by
  by_cases htot : 0 < r.totalLen
  · simp only [htot, ↓reduceIte]
    refine
      { aligned := ⟨rfl, hr.tail_alignedF⟩
        pos := fun q => by
          rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨⟨⟩, n⟩
          · exact htot
          · exact hr.tail_pos ⟨n, h⟩
        budget := fun hB => by
          have ⟨hcost, htail⟩ := hr.budget hB
          change rateBlocks U r.totalLen ≤ _ ∧ Codec.HasHonestBudget r.tail.spec r.tail.codec _
          rw [Nat.sub_zero] at hcost htail
          exact ⟨hcost, htail⟩
        contiguous := fun q => by
          rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨⟨⟩, n⟩
          · exact hr.contiguous
          · exact hr.tail_contiguous ⟨n, h⟩
        len_le := fun hR q => by
          rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨⟨⟩, n⟩
          · change r.entries.length ≤ _
            simpa only [Nat.zero_add] using hr.len_le hR
          · exact hr.tail_len_le hR ⟨n, h⟩
        nodup := fun q => by
          rcases q with ⟨qv, h⟩; rcases qv with ⟨⟩ | ⟨⟨⟩, n⟩
          · exact hr.nodup
          · exact hr.tail_nodup ⟨n, h⟩
        disjoint := fun {q₁ q₂ _ _} h₁ h₂ heq => by
          rcases q₁ with ⟨qv₁, hp₁⟩; rcases q₂ with ⟨qv₂, hp₂⟩
          rcases qv₁ with ⟨⟩ | ⟨⟨⟩, n₁⟩ <;> rcases qv₂ with ⟨⟩ | ⟨⟨⟩, n₂⟩
          · rfl
          · exact False.elim (hr.disjoint_run_tail h₁ h₂ heq)
          · exact False.elim (hr.disjoint_run_tail h₂ h₁ heq.symm)
          · cases hr.disjoint_tail h₁ h₂ heq
            rfl }
  · simp only [htot, ↓reduceIte]
    exact
      { aligned := hr.tail_alignedT
        pos := hr.tail_pos
        budget := fun hB => hasHonestBudget_mono (hr.budget hB).2 (Nat.sub_le _ _)
        contiguous := hr.tail_contiguous
        len_le := fun hR q => hr.tail_len_le hR q
        nodup := hr.tail_nodup
        disjoint := hr.disjoint_tail }

mutual

private theorem packData_inv :
    ∀ {protocol : ProtocolSpec} {codec : Codec protocol U},
      PackedInv (packData protocol codec)
  | .pure _, _ =>
      { aligned := trivial
        pos := fun q => q.val.elim
        budget := fun _ => trivial
        contiguous := fun q => q.val.elim
        len_le := fun _ q => q.val.elim
        nodup := fun q => q.val.elim
        disjoint := fun {q₁} _ _ _ => q₁.val.elim }
  | .liftBind (.message X) rest, codec => by
      rw [packData.eq_def]
      dsimp only
      by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
      · simp only [hsz, ↓reduceDIte]
        cases hp : codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) with
        | some m₀ =>
            refine (packData_inv (protocol := rest m₀) (codec := codec.child m₀)).liftChild
              (a := .message X) m₀ ?_ ?_
            · intro H hB
              have hc0 : rateBlocks U (codec.messageSize ⟨.inl (), rfl⟩) = 0 := by
                rw [hsz, rateBlocks_zero]
              simpa only [hc0, Nat.sub_zero] using hB.2 m₀
            · intro k hR
              unfold Codec.HasMaxPosRunLen Codec.HasMaxPosRunLenFrom at hR
              simp only [hsz, ↓reduceDIte, hp] at hR
              exact hR
        | none =>
            exact PackedInv.mkMessage codec _ (fun m => packData_inv (protocol := rest m))
              (fun _ => Codec.isEmpty_of_messageSize_zero_parse_none codec hsz hp)
      · simp only [hsz, ↓reduceDIte]
        exact PackedInv.mkMessage codec _ (fun m => packData_inv (protocol := rest m))
          (fun h => absurd h hsz)
  | .liftBind (.challenge _) rest, codec => by
      rw [packData.eq_def]
      dsimp only
      set len := codec.challengeSize ⟨.inl (), rfl⟩
      have hr := collectRun_inv len (if 0 < len then 1 else 0) (rest ()) (codec.child ())
      exact (RunInv.consChallenge codec hr).toPacked_or_tail

private theorem collectRun_inv (off cur : Nat) :
    ∀ (protocol : ProtocolSpec) (codec : Codec protocol U),
      RunInv off cur (collectRun off protocol codec)
  | .pure _, _ =>
      { off_le := le_rfl
        tail_alignedT := trivial
        tail_alignedF := trivial
        tail_pos := fun q => q.val.elim
        budget := fun _ => by
          rw [collectRun.eq_def]
          dsimp only
          simp only [Nat.sub_self, rateBlocks_zero, Nat.zero_le, Nat.sub_zero, true_and]
          trivial
        contiguous := rfl
        tail_contiguous := fun q => q.val.elim
        len_le := fun hR => by
          rw [collectRun.eq_def]
          change cur ≤ _ at hR
          change cur + 0 ≤ _
          omega
        tail_len_le := fun _ q => q.val.elim
        nodup := List.nodup_nil
        tail_nodup := fun q => q.val.elim
        disjoint_run_tail := fun h₁ => nomatch h₁
        disjoint_tail := fun {q₁} _ _ _ => q₁.val.elim }
  | .liftBind (.message X) rest, codec => by
      rw [collectRun.eq_def]
      dsimp only
      by_cases hsz : codec.messageSize ⟨.inl (), rfl⟩ = 0
      · simp only [hsz, ↓reduceDIte]
        cases hp : codec.parse ⟨.inl (), rfl⟩ (#v[].cast hsz.symm) with
        | some m₀ =>
            have hr := collectRun_inv off cur (rest m₀) (codec.child m₀)
            refine
              { off_le := hr.off_le
                tail_alignedT := hr.tail_alignedT
                tail_alignedF := hr.tail_alignedF
                tail_pos := hr.tail_pos
                budget := fun hB => by
                  have hc0 : rateBlocks U (codec.messageSize ⟨.inl (), rfl⟩) = 0 := by
                    rw [hsz, rateBlocks_zero]
                  exact hr.budget (by simpa only [hc0, Nat.sub_zero] using hB.2 m₀)
                contiguous := RunEntry.contiguous_liftChild (a := .message X) m₀ hr.contiguous
                tail_contiguous := fun q =>
                  RunEntry.contiguous_liftChild (a := .message X) m₀ (hr.tail_contiguous q)
                len_le := fun hR => by
                  unfold Codec.HasMaxPosRunLenFrom at hR
                  simp only [hsz, ↓reduceDIte, hp] at hR
                  dsimp only
                  rw [List.length_map]
                  exact hr.len_le hR
                tail_len_le := fun hR q => by
                  unfold Codec.HasMaxPosRunLenFrom at hR
                  simp only [hsz, ↓reduceDIte, hp] at hR
                  dsimp only [PackedData.liftChild]
                  rw [List.length_map]
                  exact hr.tail_len_le hR q
                nodup := RunEntry.liftChild_nodup (a := .message X) m₀ hr.nodup
                tail_nodup := fun q =>
                  RunEntry.liftChild_nodup (a := .message X) m₀ (hr.tail_nodup q)
                disjoint_run_tail := fun h₁ h₂ => by
                  obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
                  obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
                  exact fun heq => hr.disjoint_run_tail h₁' h₂'
                    (RunEntry.liftChild_node_inj (a := .message X) m₀ heq)
                disjoint_tail := fun h₁ h₂ heq => by
                  obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
                  obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
                  exact hr.disjoint_tail h₁' h₂'
                    (RunEntry.liftChild_node_inj (a := .message X) m₀ heq) }
        | none =>
            have hempty := Codec.isEmpty_of_messageSize_zero_parse_none codec hsz hp
            exact RunInv.stopMessage off cur codec _ (fun m => packData_inv (protocol := rest m))
              (fun _ => hempty)
              (fun hR => by
                unfold Codec.HasMaxPosRunLenFrom at hR
                simpa only [hsz, ↓reduceDIte, hp] using hR)
              (fun _ m => hempty.elim m)
      · simp only [hsz, ↓reduceDIte]
        exact RunInv.stopMessage off cur codec _ (fun m => packData_inv (protocol := rest m))
          (fun h => absurd h hsz)
          (fun hR => by
            unfold Codec.HasMaxPosRunLenFrom at hR
            simp only [hsz, ↓reduceDIte] at hR
            exact hR.1)
          (fun hR m => by
            unfold Codec.HasMaxPosRunLenFrom at hR
            simp only [hsz, ↓reduceDIte] at hR
            exact hR.2 m)
  | .liftBind (.challenge C) rest, codec => by
      dsimp only [collectRun]
      have hstep_budget : ∀ {cur' : Nat}
          (hr : RunInv (off + codec.challengeSize ⟨.inl (), rfl⟩) cur'
            (collectRun (off + codec.challengeSize ⟨.inl (), rfl⟩) (rest ()) (codec.child ())))
          {H}, Codec.HasHonestBudget (.liftBind (.challenge C) rest) codec H →
          rateBlocks U
              ((collectRun (off + codec.challengeSize ⟨.inl (), rfl⟩)
                (rest ()) (codec.child ())).totalLen - off) ≤ H ∧
            Codec.HasHonestBudget
              (collectRun (off + codec.challengeSize ⟨.inl (), rfl⟩)
                (rest ()) (codec.child ())).tail.spec
              (collectRun (off + codec.challengeSize ⟨.inl (), rfl⟩)
                (rest ()) (codec.child ())).tail.codec
              (H - rateBlocks U
                ((collectRun (off + codec.challengeSize ⟨.inl (), rfl⟩)
                  (rest ()) (codec.child ())).totalLen - off)) := by
        intro cur' hr H ⟨hcost, hrest⟩
        set len := codec.challengeSize ⟨.inl (), rfl⟩
        set r := collectRun (off + len) (rest ()) (codec.child ())
        have hge : off + len ≤ r.totalLen := hr.off_le
        obtain ⟨hsubCost, hsubTail⟩ := hr.budget hrest
        have hsplit : rateBlocks U (r.totalLen - off) ≤
            rateBlocks U len + rateBlocks U (r.totalLen - (off + len)) := by
          have hsum : r.totalLen - off = len + (r.totalLen - (off + len)) := by omega
          rw [hsum]
          exact rateBlocks_add_le (U := U) len (r.totalLen - (off + len))
        exact ⟨by omega, hasHonestBudget_mono hsubTail (by omega)⟩
      split
      · rename_i hpos
        have hr := collectRun_inv
          (off + codec.challengeSize ⟨.inl (), rfl⟩) (cur + 1) (rest ()) (codec.child ())
        refine
          { off_le := by dsimp only; have := hr.off_le; omega
            tail_alignedT := hr.tail_alignedT
            tail_alignedF := hr.tail_alignedF
            tail_pos := hr.tail_pos
            budget := fun hB => hstep_budget hr hB
            contiguous := ⟨rfl, RunEntry.contiguous_liftChild (a := .challenge C) () hr.contiguous⟩
            tail_contiguous := fun q =>
              RunEntry.contiguous_liftChild (a := .challenge C) () (hr.tail_contiguous q)
            len_le := fun hR => by
              unfold Codec.HasMaxPosRunLenFrom at hR
              simp only [hpos, ↓reduceIte] at hR
              have hle := hr.len_le hR.2
              dsimp only
              rw [List.length_cons, List.length_map]
              omega
            tail_len_le := fun hR q => by
              unfold Codec.HasMaxPosRunLenFrom at hR
              simp only [hpos, ↓reduceIte] at hR
              dsimp only [PackedData.liftChild]
              rw [List.length_map]
              exact hr.tail_len_le hR.2 q
            nodup := by
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_,
                RunEntry.liftChild_nodup (a := .challenge C) () hr.nodup⟩
              simp only [List.map_map] at hmem
              obtain ⟨e, _, heq⟩ := List.mem_map.mp hmem
              simp only [Function.comp_def, RunEntry.liftChild] at heq
              cases congrArg Subtype.val heq
            tail_nodup := fun q =>
              RunEntry.liftChild_nodup (a := .challenge C) () (hr.tail_nodup q)
            disjoint_run_tail := fun h₁ h₂ => by
              obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
              rcases List.mem_cons.mp h₁ with he₁ | h₁'
              · rw [he₁]
                exact (RunEntry.liftChild_node_ne_root (a := .challenge C) () e₂' rfl).symm
              · obtain ⟨e₁', h₁'', rfl⟩ := List.mem_map.mp h₁'
                exact fun heq => hr.disjoint_run_tail h₁'' h₂'
                  (RunEntry.liftChild_node_inj (a := .challenge C) () heq)
            disjoint_tail := fun h₁ h₂ heq => by
              obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
              obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
              exact hr.disjoint_tail h₁' h₂'
                (RunEntry.liftChild_node_inj (a := .challenge C) () heq) }
      · rename_i hpos
        have hlen0 : codec.challengeSize ⟨.inl (), rfl⟩ = 0 := Nat.eq_zero_of_not_pos hpos
        have hr := collectRun_inv
          (off + codec.challengeSize ⟨.inl (), rfl⟩) cur (rest ()) (codec.child ())
        refine
          { off_le := by dsimp only; have := hr.off_le; omega
            tail_alignedT := hr.tail_alignedT
            tail_alignedF := hr.tail_alignedF
            tail_pos := hr.tail_pos
            budget := fun hB => hstep_budget hr hB
            contiguous := by
              have hadd : off + codec.challengeSize ⟨.inl (), rfl⟩ = off := by omega
              have hc := RunEntry.contiguous_liftChild (a := .challenge C) () hr.contiguous
              change RunEntry.Contiguous off
                ((collectRun (off + codec.challengeSize ⟨.inl (), rfl⟩)
                  (rest ()) (codec.child ())).entries.map
                    (RunEntry.liftChild (a := .challenge C) ()))
                (collectRun (off + codec.challengeSize ⟨.inl (), rfl⟩)
                  (rest ()) (codec.child ())).totalLen
              rw [hadd]
              exact RunEntry.contiguous_liftChild (a := .challenge C) () (hadd ▸ hr.contiguous)
            tail_contiguous := fun q =>
              RunEntry.contiguous_liftChild (a := .challenge C) () (hr.tail_contiguous q)
            len_le := fun hR => by
              unfold Codec.HasMaxPosRunLenFrom at hR
              simp only [hpos, ↓reduceIte] at hR
              dsimp only
              rw [List.length_map]
              exact hr.len_le hR.2
            tail_len_le := fun hR q => by
              unfold Codec.HasMaxPosRunLenFrom at hR
              simp only [hpos, ↓reduceIte] at hR
              dsimp only [PackedData.liftChild]
              rw [List.length_map]
              exact hr.tail_len_le hR.2 q
            nodup := RunEntry.liftChild_nodup (a := .challenge C) () hr.nodup
            tail_nodup := fun q =>
              RunEntry.liftChild_nodup (a := .challenge C) () (hr.tail_nodup q)
            disjoint_run_tail := fun h₁ h₂ => by
              obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
              obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
              exact fun heq => hr.disjoint_run_tail h₁' h₂'
                (RunEntry.liftChild_node_inj (a := .challenge C) () heq)
            disjoint_tail := fun h₁ h₂ heq => by
              obtain ⟨e₁', h₁', rfl⟩ := List.mem_map.mp h₁
              obtain ⟨e₂', h₂', rfl⟩ := List.mem_map.mp h₂
              exact hr.disjoint_tail h₁' h₂'
                (RunEntry.liftChild_node_inj (a := .challenge C) () heq) }

end

/-! ## Public corollaries -/

/-- The packed codec is unconditionally rate-aligned. -/
theorem packCodec_challengesAligned (protocol : ProtocolSpec) (codec : Codec protocol U) :
    (packCodec protocol codec).ChallengesAligned :=
  (packData_inv (protocol := protocol) (codec := codec)).aligned

/-- Every challenge node of `packCodec` has strictly positive encoded length. -/
theorem packCodec_pos (protocol : ProtocolSpec) (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    0 < (packCodec protocol codec).challengeSize q :=
  (packData_inv (protocol := protocol) (codec := codec)).pos q

/-- Packing preserves `Codec.HasHonestBudget` with the same bound `H`. -/
theorem packCodec_hasHonestBudget {protocol : ProtocolSpec} (codec : Codec protocol U) {H : Nat}
    (hB : Codec.HasHonestBudget protocol codec H) :
    Codec.HasHonestBudget (packSpec protocol codec) (packCodec protocol codec) H :=
  (packData_inv (protocol := protocol) (codec := codec)).budget hB

/-- Entry lists of every packed challenge node cover `[0, challengeSize q)` contiguously. -/
theorem packNodeEntries_contiguous (protocol : ProtocolSpec) (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    RunEntry.Contiguous 0 (packNodeEntries protocol codec q)
      ((packCodec protocol codec).challengeSize q) :=
  (packData_inv (protocol := protocol) (codec := codec)).contiguous q

/-- Every packed challenge node contains at least one positive-length original challenge node. -/
theorem packNodeEntries_length_pos (protocol : ProtocolSpec) (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    0 < (packNodeEntries protocol codec q).length := by
  have hc := packNodeEntries_contiguous protocol codec q
  have hpos := packCodec_pos protocol codec q
  cases hes : packNodeEntries protocol codec q with
  | nil => rw [hes] at hc; change 0 = _ at hc; omega
  | cons _ _ => simp

/-- Under `HasMaxPosRunLen protocol codec k`, each packed node covers at most `k` entries. -/
theorem packNodeEntries_length_le {protocol : ProtocolSpec} {codec : Codec protocol U} {k : Nat}
    (hrun : Codec.HasMaxPosRunLen protocol codec k)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    (packNodeEntries protocol codec q).length ≤ k :=
  (packData_inv (protocol := protocol) (codec := codec)).len_le hrun q

/-- The original nodes listed in one packed challenge node are pairwise distinct. -/
theorem packNodeEntries_nodup (protocol : ProtocolSpec) (codec : Codec protocol U)
    (q : ChallengeNode plainRoles (packSpec protocol codec)) :
    ((packNodeEntries protocol codec q).map RunEntry.node).Nodup :=
  (packData_inv (protocol := protocol) (codec := codec)).nodup q

/-- Distinct packed challenge nodes cover disjoint sets of original challenge nodes. -/
theorem packNodeEntries_disjoint {protocol : ProtocolSpec} {codec : Codec protocol U}
    {q₁ q₂ : ChallengeNode plainRoles (packSpec protocol codec)}
    {e₁ e₂ : RunEntry codec}
    (h₁ : e₁ ∈ packNodeEntries protocol codec q₁)
    (h₂ : e₂ ∈ packNodeEntries protocol codec q₂)
    (heq : e₁.node = e₂.node) : q₁ = q₂ :=
  (packData_inv (protocol := protocol) (codec := codec)).disjoint h₁ h₂ heq

end Invariants

end Interactive.DuplexSponge
