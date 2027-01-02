/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.SpecialSoundness.Composition

/-!
# Special soundness of composed scripts

This module proves that `Choreo.bindPath`, `Choreo.bind`, `Choreo.repeatUp` and
`Choreo.repeatDown` preserve special soundness of the oracle verifier. It is the special-soundness
counterpart of `ArkLib.Interactive.Choreo.Knowledge`, with tree extractors in place of knowledge
state functions, and its proofs follow the same pattern. The verifier of
`fun stmt => (s₁ stmt).bindPath s₂` agrees with `OracleVerifier.append` of the verifiers of the
parts (`Choreo.bindPath_oracleVerifier_agrees_append`).
`OracleVerifier.specialSoundnessWithExtractor_append` composes the certificates of the parts, and
the agreement turns the result into a certificate of the composed script
(`OracleVerifier.Agrees.validAcceptance_iff`).

The composite extractors and tree shapes have names. A loop's extractor iterates
`TreeExtractor.append` in the recursion of the loop, so it is computable whenever the extractors
of the rounds are.

## Main definitions

* `Choreo.bindPathTreeExtractor`, `Choreo.bindTreeExtractor`: the extractor of a composition.
* `Choreo.repeatTreeShape`, `Choreo.repeatDownTreeShape`: the tree shape of a loop, from the
  shapes of its rounds and of its tail.
* `Choreo.repeatUpTreeExtractor`, `Choreo.repeatDownTreeExtractor`: the extractor of a loop.

## Main statements

* `Choreo.specialSoundnessWithExtractor_bindPath`, `Choreo.specialSoundnessWithExtractor_bind`:
  special soundness of a composition from that of its parts, which meet at an intermediate
  relation `midRelation`.
* `Choreo.specialSoundnessWithExtractor_repeatUp`: special soundness of a loop from that of each
  round, with a relation `rel i` and a witness type `Wit i` at each boundary.
* `Choreo.specialSoundnessWithExtractor_repeatDown`: the same for a loop that counts down, where
  round `k` goes from `rel (k + 1)` to `rel k`.

## Implementation notes

The hypotheses follow `Choreo.rbrKnowledgeSoundnessUsing_bindPath` and its loop forms. As in
`OracleVerifier.specialSoundnessWithExtractor_append`, every shape of a second part must have a
leaf (`TreeShape.HasLeaf`): the certificate reads "the first verifier accepted" from a leaf of the
second tree. For a loop, the shapes of the rounds after the first must have leaves, and so must
the shape of the tail when the loop has at least one round. The shape of the first round needs
no leaf, since it is never the second part of a composition.

## References

* [Attema, T., Fehr, S., and Klooß, M., *Fiat–Shamir Transformation of Multi-Round Interactive
    Proofs*, TCC 2022, ePrint 2021/1377][AFK22]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp

namespace Choreo

/-! ### Tree shapes of loops -/

section shapes

variable {Pf : PFunctor.{1, 0}} {roles : PFunctor.Lens Pf rolePoly0} {p : ℕ → FreeM Pf Unit}

/-- **The tree shape of a loop.** From shapes `S i` of the rounds and a shape `Stail` of the tail,
this is a shape of `repeatProtocolSpec p n q`. It recurses as `Choreo.repeatUp` does: the shape
of the last round is appended to the shape of the tail, which gives a new tail. -/
def repeatTreeShape : (n : ℕ) → {q : FreeM Pf Unit} → (S : (i : Fin n) → TreeShape roles (p i)) →
    (Stail : TreeShape roles q) → TreeShape roles (repeatProtocolSpec p n q)
  | 0, _, _, Stail => Stail
  | n + 1, _, S, Stail =>
      repeatTreeShape n (fun i => S i.castSucc) ((S (Fin.last n)).append fun _ => Stail)

/-- **The tree shape of a loop that counts down.** From shapes `S k` of the rounds and a shape
`Stail` of the tail, this is a shape of `repeatDownProtocolSpec p n q`. It recurses as
`Choreo.repeatDown` does: the shape of the first round is appended to the shape of the rest of
the loop. -/
def repeatDownTreeShape : (n : ℕ) → {q : FreeM Pf Unit} →
    (S : (k : Fin n) → TreeShape roles (p k)) → (Stail : TreeShape roles q) →
    TreeShape roles (repeatDownProtocolSpec p n q)
  | 0, _, _, Stail => Stail
  | n + 1, _, S, Stail =>
      (S (Fin.last n)).append fun _ => repeatDownTreeShape n (fun k => S k.castSucc) Stail

/-- The shape of a loop has a leaf if the shapes of the rounds and of the tail have leaves. -/
theorem hasLeaf_repeatTreeShape : (n : ℕ) → {q : FreeM Pf Unit} →
    {S : (i : Fin n) → TreeShape roles (p i)} → {Stail : TreeShape roles q} →
    (∀ i, (S i).HasLeaf) → Stail.HasLeaf → (repeatTreeShape n S Stail).HasLeaf
  | 0, _, _, _, _, hStail => hStail
  | n + 1, _, _, _, hS, hStail =>
      hasLeaf_repeatTreeShape n (fun i => hS i.castSucc)
        (TreeShape.hasLeaf_append (hS (Fin.last n)) fun _ => hStail)

/-- The shape of a loop that counts down has a leaf if the shapes of the rounds and of the tail
have leaves. -/
theorem hasLeaf_repeatDownTreeShape : (n : ℕ) → {q : FreeM Pf Unit} →
    {S : (k : Fin n) → TreeShape roles (p k)} → {Stail : TreeShape roles q} →
    (∀ k, (S k).HasLeaf) → Stail.HasLeaf → (repeatDownTreeShape n S Stail).HasLeaf
  | 0, _, _, _, _, hStail => hStail
  | n + 1, _, _, _, hS, hStail =>
      TreeShape.hasLeaf_append (hS (Fin.last n)) fun _ =>
        hasLeaf_repeatDownTreeShape n (fun k => hS k.castSucc) hStail

end shapes

/-! ### Composition -/

section bind

variable {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
  {WitIn WitMid WitOut : Type} {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
  {midRelation : Set (OracleVerifier.Output StmtMid Mid × WitMid)}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × WitOut)}

/-- **The extractor of `bindPath`.** The extractors `E₂ path` of the second parts run on the
intermediate claim that the verifier of `s₁` computes (`Choreo.oracleAccepts`), and `E₁` runs on
the tree of their outputs (`TreeExtractor.appendAt`). -/
def bindPathTreeExtractor {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    {S₁ : TreeShape oracleRoles p₁} {S₂ : (path : Path p₁) → TreeShape oracleRoles (p₂ path)}
    (E₁ : TreeExtractor oracleRoles p₁ S₁ (StmtIn × In.Data) (fun _ _ => WitMid)
      (fun _ => WitIn))
    (E₂ : (path : Path p₁) → TreeExtractor oracleRoles (p₂ path) (S₂ path)
      (StmtMid × Mid.Data) (fun _ _ => WitOut) (fun _ => WitMid)) :
    TreeExtractor oracleRoles (p₁.append p₂) (S₁.append S₂) (StmtIn × In.Data)
      (fun _ _ => WitOut) (fun _ => WitIn) :=
  E₁.appendAt (oracleAccepts s₁).claim E₂

/-- **Special soundness of `bindPath`.** Let the verifier of `s₁` be special sound for trees of
shape `S₁` from `inputRelation` to `midRelation` with the extractor `E₁`. For every path of `s₁`'s
protocol, let the verifier of `s₂ path` be special sound for trees of shape `S₂ path` from
`midRelation` to `outputRelation` with `E₂ path`, and let `S₂ path` have a leaf. Then the verifier
of `s₁` followed by `s₂` is special sound for trees of shape `S₁.append S₂` with the extractor
`bindPathTreeExtractor s₁ E₁ E₂`. -/
theorem specialSoundnessWithExtractor_bindPath {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {S₁ : TreeShape oracleRoles p₁} {S₂ : (path : Path p₁) → TreeShape oracleRoles (p₂ path)}
    {E₁ : TreeExtractor oracleRoles p₁ S₁ (StmtIn × In.Data) (fun _ _ => WitMid)
      (fun _ => WitIn)}
    {E₂ : (path : Path p₁) → TreeExtractor oracleRoles (p₂ path) (S₂ path)
      (StmtMid × Mid.Data) (fun _ _ => WitOut) (fun _ => WitMid)}
    (hS₂ : ∀ path, (S₂ path).HasLeaf)
    (h₁ : (oracleVerifier s₁).specialSoundnessWithExtractor S₁ inputRelation midRelation E₁)
    (h₂ : ∀ path, (oracleVerifier (s₂ path)).specialSoundnessWithExtractor (S₂ path) midRelation
      outputRelation (E₂ path)) :
    (oracleVerifier fun stmt => (s₁ stmt).bindPath s₂).specialSoundnessWithExtractor
      (S₁.append S₂) inputRelation outputRelation (bindPathTreeExtractor s₁ E₁ E₂) :=
  Interactive.specialSoundnessWithExtractor.restrictOutput
    (fun stmt tr _ h => ((bindPath_oracleVerifier_agrees_append s₁ s₂ _).validAcceptance_iff stmt
      tr _).mp h)
    (OracleVerifier.specialSoundnessWithExtractor_append (oracleVerifier s₁)
      (fun path => oracleVerifier (s₂ path))
      (OracleVerifier.OutputCompatibility.ofAccepts (oracleVerifier s₁)
        (fun path => oracleVerifier (s₂ path)) (oracleAccepts s₁))
      (oracleAccepts s₁) hS₂ h₁ h₂)

/-- **The extractor of `bind`**: `bindPathTreeExtractor` with the same second part on every
path. -/
def bindTreeExtractor {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    {S₁ : TreeShape oracleRoles p₁} {S₂ : TreeShape oracleRoles p₂}
    (E₁ : TreeExtractor oracleRoles p₁ S₁ (StmtIn × In.Data) (fun _ _ => WitMid)
      (fun _ => WitIn))
    (E₂ : TreeExtractor oracleRoles p₂ S₂ (StmtMid × Mid.Data) (fun _ _ => WitOut)
      (fun _ => WitMid)) :
    TreeExtractor oracleRoles (p₁.append fun _ => p₂) (S₁.append fun _ => S₂) (StmtIn × In.Data)
      (fun _ _ => WitOut) (fun _ => WitIn) :=
  bindPathTreeExtractor (p₂ := fun _ => p₂) s₁ E₁ fun _ => E₂

/-- **Special soundness of `bind`.** If the verifier of `s₁` is special sound for trees of shape
`S₁` from `inputRelation` to `midRelation` with `E₁`, and the verifier of `s₂` for trees of shape
`S₂` from `midRelation` to `outputRelation` with `E₂`, and `S₂` has a leaf, then the verifier of
`s₁` followed by `s₂` is special sound for trees of shape `S₁.append fun _ => S₂` with the
extractor `bindTreeExtractor s₁ E₁ E₂`. -/
theorem specialSoundnessWithExtractor_bind {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {S₁ : TreeShape oracleRoles p₁} {S₂ : TreeShape oracleRoles p₂}
    {E₁ : TreeExtractor oracleRoles p₁ S₁ (StmtIn × In.Data) (fun _ _ => WitMid)
      (fun _ => WitIn)}
    {E₂ : TreeExtractor oracleRoles p₂ S₂ (StmtMid × Mid.Data) (fun _ _ => WitOut)
      (fun _ => WitMid)}
    (hS₂ : S₂.HasLeaf)
    (h₁ : (oracleVerifier s₁).specialSoundnessWithExtractor S₁ inputRelation midRelation E₁)
    (h₂ : (oracleVerifier s₂).specialSoundnessWithExtractor S₂ midRelation outputRelation E₂) :
    (oracleVerifier fun stmt => (s₁ stmt).bind s₂).specialSoundnessWithExtractor
      (S₁.append fun _ => S₂) inputRelation outputRelation (bindTreeExtractor s₁ E₁ E₂) :=
  specialSoundnessWithExtractor_bindPath (p₂ := fun _ => p₂) s₁ (fun _ => s₂) (fun _ => hS₂) h₁
    fun _ => h₂

end bind

/-! ### Loops -/

section repeatUp

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type} {Wit : ℕ → Type} {WitOut : Type}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × WitOut)}

/-- **The extractor of a loop.** From extractors `Ebody i` of the rounds, with input witnesses of
type `Wit i` and output witnesses of type `Wit (i + 1)`, and an extractor `Etail` of the tail,
this is an extractor of `repeatUp n body tail` for trees of shape `repeatTreeShape n S Stail`. It
recurses as `repeatUp` does: the last round and the tail compose with `bindTreeExtractor` into a
new tail, so the extractor iterates `TreeExtractor.append`. -/
def repeatUpTreeExtractor : (n : ℕ) → {q : OracleProtocolSpec} →
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    {S : (i : Fin n) → TreeShape oracleRoles (p i)} → {Stail : TreeShape oracleRoles q} →
    (Ebody : (i : Fin n) → TreeExtractor oracleRoles (p i) (S i) (T i × (B i).Data)
      (fun _ _ => Wit (i + 1)) (fun _ => Wit i)) →
    (Etail : TreeExtractor oracleRoles q Stail (T n × (B n).Data) (fun _ _ => WitOut)
      (fun _ => Wit n)) →
    TreeExtractor oracleRoles (repeatProtocolSpec p n q) (repeatTreeShape n S Stail)
      (T 0 × (B 0).Data) (fun _ _ => WitOut) (fun _ => Wit 0)
  | 0, _, _, _, _, _, Etail => Etail
  | n + 1, _, body, _, _, Ebody, Etail =>
      repeatUpTreeExtractor n (fun i => body i.castSucc) (fun i => Ebody i.castSucc)
        (bindTreeExtractor (body (Fin.last n)) (Ebody (Fin.last n)) Etail)

/-- **Special soundness of a loop.** For every `i < n`, let the verifier of round `i` be special
sound for trees of shape `S i` from the relation `rel i` to `rel (i + 1)`, with the extractor
`Ebody i`. The relation `rel i` relates the claims at boundary `i` to the witnesses of type
`Wit i`. Let the verifier of the tail be special sound for trees of shape `Stail` from `rel n` to
`outputRelation` with `Etail`. Let the shapes of the rounds after the first have leaves, and the
shape of the tail too if there is at least one round. Then the verifier of the loop is special
sound for trees of shape `repeatTreeShape n S Stail` from `rel 0` to `outputRelation`, with the
extractor `repeatUpTreeExtractor n body Ebody Etail`. The shape of round `0` needs no leaf: it
is never the second part of a composition. -/
theorem specialSoundnessWithExtractor_repeatUp (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (rel : (i : ℕ) → Set ((T i × (B i).Data) × Wit i))
    {S : (i : Fin n) → TreeShape oracleRoles (p i)} {Stail : TreeShape oracleRoles q}
    {Ebody : (i : Fin n) → TreeExtractor oracleRoles (p i) (S i) (T i × (B i).Data)
      (fun _ _ => Wit (i + 1)) (fun _ => Wit i)}
    {Etail : TreeExtractor oracleRoles q Stail (T n × (B n).Data) (fun _ _ => WitOut)
      (fun _ => Wit n)}
    (hS : ∀ i : Fin n, 0 < i.val → (S i).HasLeaf) (hStail : 0 < n → Stail.HasLeaf)
    (hbody : ∀ i : Fin n, (oracleVerifier (body i)).specialSoundnessWithExtractor (S i) (rel i)
      (rel (i + 1)) (Ebody i))
    (htail : (oracleVerifier tail).specialSoundnessWithExtractor Stail (rel n) outputRelation
      Etail) :
    (oracleVerifier (repeatUp n body tail)).specialSoundnessWithExtractor
      (repeatTreeShape n S Stail) (rel 0) outputRelation
      (repeatUpTreeExtractor n body Ebody Etail) := by
  induction n generalizing q with
  | zero => exact htail
  | succ n ih =>
    have hStail' : Stail.HasLeaf := hStail (Nat.succ_pos n)
    exact ih (body := fun i => body i.castSucc) (hS := fun i hi => hS i.castSucc hi)
      (hStail := fun hn => TreeShape.hasLeaf_append (hS (Fin.last n) hn) fun _ => hStail')
      (hbody := fun i => hbody i.castSucc)
      (htail := specialSoundnessWithExtractor_bind _ _ hStail' (hbody (Fin.last n)) htail)

end repeatUp

section repeatDown

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type} {Wit : ℕ → Type} {WitOut : Type}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × WitOut)}

/-- **The extractor of a loop that counts down.** From extractors `Ebody k` of the rounds, with
input witnesses of type `Wit (k + 1)` and output witnesses of type `Wit k`, and an extractor
`Etail` of the tail, this is an extractor of `repeatDown n body tail` for trees of shape
`repeatDownTreeShape n S Stail`. It recurses as `repeatDown` does: the extractor of the first
round composes with the extractor of the rest of the loop (`bindTreeExtractor`). -/
def repeatDownTreeExtractor : (n : ℕ) → {q : OracleProtocolSpec} →
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)) →
    {S : (k : Fin n) → TreeShape oracleRoles (p k)} → {Stail : TreeShape oracleRoles q} →
    (Ebody : (k : Fin n) → TreeExtractor oracleRoles (p k) (S k) (T (k + 1) × (B (k + 1)).Data)
      (fun _ _ => Wit k) (fun _ => Wit (k + 1))) →
    (Etail : TreeExtractor oracleRoles q Stail (T 0 × (B 0).Data) (fun _ _ => WitOut)
      (fun _ => Wit 0)) →
    TreeExtractor oracleRoles (repeatDownProtocolSpec p n q) (repeatDownTreeShape n S Stail)
      (T n × (B n).Data) (fun _ _ => WitOut) (fun _ => Wit n)
  | 0, _, _, _, _, _, Etail => Etail
  | n + 1, _, body, _, _, Ebody, Etail =>
      bindTreeExtractor (body (Fin.last n)) (Ebody (Fin.last n))
        (repeatDownTreeExtractor n (fun k => body k.castSucc) (fun k => Ebody k.castSucc) Etail)

/-- **Special soundness of a loop that counts down.** For every `k < n`, let the verifier of round
`k` be special sound for trees of shape `S k` from the relation `rel (k + 1)` to `rel k`, with the
extractor `Ebody k`. Let the verifier of the tail be special sound for trees of shape `Stail` from
`rel 0` to `outputRelation` with `Etail`. Let the shapes of the rounds after the first, those of
rounds `k` with `k + 1 < n`, have leaves, and the shape of the tail too if there is at least one
round. Then the verifier of the loop is special sound for trees of shape
`repeatDownTreeShape n S Stail` from `rel n` to `outputRelation`, with the extractor
`repeatDownTreeExtractor n body Ebody Etail`. The shape of the first round, round `n - 1`, needs
no leaf: it is never the second part of a composition. -/
theorem specialSoundnessWithExtractor_repeatDown (n : ℕ) {q : OracleProtocolSpec}
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → Set ((T k × (B k).Data) × Wit k))
    {S : (k : Fin n) → TreeShape oracleRoles (p k)} {Stail : TreeShape oracleRoles q}
    {Ebody : (k : Fin n) → TreeExtractor oracleRoles (p k) (S k) (T (k + 1) × (B (k + 1)).Data)
      (fun _ _ => Wit k) (fun _ => Wit (k + 1))}
    {Etail : TreeExtractor oracleRoles q Stail (T 0 × (B 0).Data) (fun _ _ => WitOut)
      (fun _ => Wit 0)}
    (hS : ∀ k : Fin n, k.val + 1 < n → (S k).HasLeaf) (hStail : 0 < n → Stail.HasLeaf)
    (hbody : ∀ k : Fin n, (oracleVerifier (body k)).specialSoundnessWithExtractor (S k)
      (rel (k + 1)) (rel k) (Ebody k))
    (htail : (oracleVerifier tail).specialSoundnessWithExtractor Stail (rel 0) outputRelation
      Etail) :
    (oracleVerifier (repeatDown n body tail)).specialSoundnessWithExtractor
      (repeatDownTreeShape n S Stail) (rel n) outputRelation
      (repeatDownTreeExtractor n body Ebody Etail) := by
  induction n with
  | zero => exact htail
  | succ n ih =>
    exact specialSoundnessWithExtractor_bind (body (Fin.last n))
      (repeatDown n (fun k => body k.castSucc) tail)
      (hasLeaf_repeatDownTreeShape n (fun k => hS k.castSucc (Nat.succ_lt_succ k.isLt))
        (hStail (Nat.succ_pos n)))
      (hbody (Fin.last n))
      (ih (body := fun k => body k.castSucc)
        (hS := fun k hk => hS k.castSucc (Nat.lt_succ_of_lt hk))
        (hStail := fun _ => hStail (Nat.succ_pos n)) (hbody := fun k => hbody k.castSucc))

end repeatDown

end Choreo

end Interactive
