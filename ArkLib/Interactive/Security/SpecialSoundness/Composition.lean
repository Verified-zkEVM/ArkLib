/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.SpecialSoundness.Basic
public import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness

/-!
# Sequential composition of special soundness

Let a protocol be special sound into a middle relation, and let every protocol that may follow it
be special sound from that middle relation. Then their sequential composition is special sound,
and its extractor is built from theirs: split a tree of the composed protocol into a tree of the
first protocol whose leaves hold trees of the second (`TranscriptTree.appendEquiv`), run the
second extractor at every leaf, and run the first extractor on the tree of middle witnesses that
results. [AFK22] and [FMN24] reason about multi-round special soundness round by round. This file
states the composition once, for any two protocols, in the form of the round-by-round composition
theorems (`rbrKnowledgeSoundnessUsing_append` and its verifier forms), with tree extractors in
place of knowledge state functions.

An extractor may return a break of a computational assumption instead of a witness, as in the
lattice-based protocols of [FMN24]. The section *Breaks of computational assumptions* gives the
relation "a valid witness or a break" (`orBreak`) and the extractor `TreeExtractor.withBreaks`,
which passes a break found at a leaf up to the root. The certificate of a composition with breaks
is the composition theorem applied to `withBreaks` of the first extractor. No second composition
theorem is needed.

## Main definitions

* `TreeExtractor.append`: the extractor of an appended protocol.
* `TreeExtractor.appendAt`: the same, where the second extractors run on a middle statement
  computed from the input and the first transcript. It is the extractor of `V₁.append V₂` for
  plain and oracle verifiers.
* `orBreak`, `orBreakRelation`: "a valid witness or a break", as a predicate and as a set.
* `TreeExtractor.withBreaks`, `TreeExtractor.mapBreak`, `TreeExtractor.toOrBreak`,
  `TreeExtractor.ReturnsBreak`: extractors that return breaks.

## Main statements

* `specialSoundnessWithExtractor_append`: special soundness composes along `FreeM.append`, with
  the shape `TreeShape.append` and the extractor `TreeExtractor.append`.
* `specialSoundnessWithExtractor_append_of_mid`: the same when a function `mid` computes the
  statement of the second protocol, with witness maps at the seam.
* `Verifier.specialSoundnessWithExtractor_append`,
  `OracleVerifier.specialSoundnessWithExtractor_append`: the composition of plain and oracle
  verifiers.
* `specialSoundnessWithExtractor_iff_of_isEmpty_challengeNode`: for a protocol without
  challenges, special soundness for any shape is extraction from one accepting transcript.
* `specialSoundnessWithExtractor.withBreaks`, `specialSoundnessWithExtractor_append_orBreak`,
  `Verifier.specialSoundnessWithExtractor.withBreaks`,
  `OracleVerifier.specialSoundnessWithExtractor.withBreaks`: certificates with breaks.

## Implementation notes

The hypotheses follow `rbrKnowledgeSoundnessUsing_append`. The second protocol's input relation
`relMid tr₁` may depend on the first transcript, and `glue` turns it into the first protocol's
condition `validMid` on its leaves. The prototype statement of the design notes has
`relMid tr₁ stmt := validMid stmt tr₁` and `glue` the identity.

A verifier may reject the first transcript, and the second verifier runs on the statement that the
first one accepts. The verifier forms read "the first verifier accepted `tr₁`" from a leaf of the
second tree, so they ask every shape of the second protocol to have a leaf (`TreeShape.HasLeaf`).
The generic theorems need no such condition.

No `_append_of_pure` form is given for plain verifiers. In the round-by-round file it is a
corollary of `Verifier.rbrKnowledgeSoundnessUsing_append` that derives `accepted` from a pure
decision, and the same derivation applies here verbatim.

## References

* [Attema, T., Fehr, S., and Klooß, M., *Fiat–Shamir Transformation of Multi-Round Interactive
    Proofs*, TCC 2022, ePrint 2021/1377][AFK22]
* [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
    Asymptotic and Concrete Efficiency*][FMN24]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-! ### The extractor of an appended protocol -/

section Append

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {S₁ : TreeShape roles protocol₁}
  {S₂ : (path : Path protocol₁) → TreeShape roles (protocol₂ path)} {StmtIn : Type}
  {WitIn : StmtIn → Type} {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type}

/-- **The extractor of an appended protocol.** Split the tree of `protocol₁.append protocol₂` into
a tree of `protocol₁` whose leaf with transcript `tr₁` holds a tree of `protocol₂ tr₁.path`
(`TranscriptTree.appendEquiv`). Run the suffix extractor `E₂ tr₁` at every leaf, which turns the
prefix tree into a tree of middle witnesses, and run the prefix extractor `E₁` on it. -/
def TreeExtractor.append (E₁ : TreeExtractor roles protocol₁ S₁ StmtIn Wmid WitIn)
    (E₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      TreeExtractor roles (protocol₂ tr₁.path) (S₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)) :
    TreeExtractor roles (protocol₁.append protocol₂) (S₁.append S₂) StmtIn W WitIn :=
  fun stmt tree => E₁ stmt
    ((TranscriptTree.appendEquiv protocol₁ protocol₂ S₁ S₂ (W stmt) tree).map
      fun tr₁ sub => E₂ tr₁ stmt sub)

/-- **The extractor of an appended protocol whose second part reads a middle statement.** The
suffix extractor `E₂ tr₁.path` runs on the statement `mid stmt tr₁`. The witness types do not
depend on the statement or the transcript, as in the verifier forms. -/
def TreeExtractor.appendAt {StmtMid WitIn WitMid WitOut : Type}
    (mid : StmtIn → Generic.Transcript roles protocol₁ → StmtMid)
    (E₁ : TreeExtractor roles protocol₁ S₁ StmtIn (fun _ _ => WitMid) (fun _ => WitIn))
    (E₂ : (path : Path protocol₁) → TreeExtractor roles (protocol₂ path) (S₂ path) StmtMid
      (fun _ _ => WitOut) (fun _ => WitMid)) :
    TreeExtractor roles (protocol₁.append protocol₂) (S₁.append S₂) StmtIn (fun _ _ => WitOut)
      (fun _ => WitIn) :=
  E₁.append fun tr₁ stmt sub => E₂ tr₁.path (mid stmt tr₁) sub

variable {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂)) →
    W stmt tr → Prop}

/-- **Special soundness composes along `append`.** Let the prefix be special sound for trees of
shape `S₁`, from leaves that satisfy `validMid` to `relIn`, with the extractor `E₁`. After each
prefix transcript `tr₁`, let the suffix be special sound for trees of shape `S₂ tr₁.path`, from
the valid outputs of the composed protocol to `relMid tr₁`, with the extractor `E₂ tr₁`. If
`relMid tr₁` implies `validMid` at `tr₁` (`glue`), the composed protocol is special sound for
trees of shape `S₁.append S₂` with the extractor `E₁.append E₂`. No condition on the shapes is
needed. -/
theorem specialSoundnessWithExtractor_append
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
    {E₁ : TreeExtractor roles protocol₁ S₁ StmtIn Wmid WitIn}
    {E₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      TreeExtractor roles (protocol₂ tr₁.path) (S₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)}
    (h₁ : specialSoundnessWithExtractor roles S₁ relIn validMid E₁)
    (h₂ : ∀ tr₁, specialSoundnessWithExtractor roles (S₂ tr₁.path) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)
      (E₂ tr₁))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    specialSoundnessWithExtractor roles (S₁.append S₂) relIn validOutput (E₁.append E₂) := by
  intro stmt tree hconf hacc
  have hconf' := (TranscriptTree.conforms_appendEquiv_iff protocol₁ protocol₂ S₁ S₂ tree).mp hconf
  have hacc' := (TranscriptTree.allLeaves_appendEquiv_iff protocol₁ protocol₂ S₁ S₂
    (validOutput stmt) tree).mp hacc
  refine h₁ stmt _ ((TranscriptTree.conforms_map _ _).mpr hconf'.1)
    ((TranscriptTree.allLeaves_map _ _ _).mpr ?_)
  exact (hconf'.2.and hacc').imp fun tr₁ sub h => glue tr₁ stmt _ (h₂ tr₁ stmt sub h.1 h.2)

/-- **Composition when a function computes the middle statement.** After the prefix transcript
`tr₁`, the suffix runs on the statement `mid stmt tr₁` of type `T tr₁`, with its own witness types.
`midWitness` and `outWitness` translate the witnesses at the seam, and the composed extractor runs
the suffix extractors through `TreeExtractor.comap`. This is the counterpart of
`rbrKnowledgeSoundnessUsing_append_of_mid`. -/
theorem specialSoundnessWithExtractor_append_of_mid
    {T : Generic.Transcript roles protocol₁ → Type}
    (mid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → T tr)
    {Wmid₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ → Type}
    {W₂ : (tr₁ : Generic.Transcript roles protocol₁) → T tr₁ →
      Generic.Transcript roles (protocol₂ tr₁.path) → Type}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) → Wmid₂ tr₁ t → Prop}
    {validOutput₂ : (tr₁ : Generic.Transcript roles protocol₁) → (t : T tr₁) →
      (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) → W₂ tr₁ t tr₂ → Prop}
    {E₁ : TreeExtractor roles protocol₁ S₁ StmtIn Wmid WitIn}
    {E₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      TreeExtractor roles (protocol₂ tr₁.path) (S₂ tr₁.path) (T tr₁) (W₂ tr₁) (Wmid₂ tr₁)}
    (h₁ : specialSoundnessWithExtractor roles S₁ relIn validMid E₁)
    (h₂ : ∀ tr₁, specialSoundnessWithExtractor roles (S₂ tr₁.path) (relMid tr₁)
      (validOutput₂ tr₁) (E₂ tr₁))
    (midWitness : ∀ stmt tr₁, Wmid₂ tr₁ (mid stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂,
      W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) → W₂ tr₁ (mid stmt tr₁) tr₂)
    (glue : ∀ tr₁ stmt w, relMid tr₁ (mid stmt tr₁) w →
      validMid stmt tr₁ (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ w, validOutput stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w →
      validOutput₂ tr₁ (mid stmt tr₁) tr₂ (outWitness stmt tr₁ tr₂ w)) :
    specialSoundnessWithExtractor roles (S₁.append S₂) relIn validOutput
      (E₁.append fun tr₁ => (E₂ tr₁).comap (fun stmt => mid stmt tr₁)
        (fun stmt => midWitness stmt tr₁) (fun stmt tr₂ => outWitness stmt tr₁ tr₂)) :=
  specialSoundnessWithExtractor_append (relMid := fun tr₁ stmt w => validMid stmt tr₁ w) h₁
    (fun tr₁ => (h₂ tr₁).comap _ _ _ (fun stmt w hw => glue tr₁ stmt w hw)
      fun stmt tr₂ w hw => hout stmt tr₁ tr₂ w hw)
    fun _ _ _ h => h

end Append

/-! ### Verifier forms -/

/-- **Special soundness composes along `Verifier.append`.** Let `V₁` be special sound for trees of
shape `S₁` from `inputRelation` to `midRelation` with the extractor `E₁`, and every `V₂ path` for
trees of shape `S₂ path` from `midRelation` to `outputRelation` with `E₂ path`. If every statement
that `V₁` accepts on `tr₁` is `mid stmt tr₁` (`accepted`) and every suffix shape has a leaf, then
`V₁.append V₂` is special sound for trees of shape `S₁.append S₂` with the extractor
`E₁.appendAt mid E₂`. The prefix decision may make ambient queries. -/
theorem Verifier.specialSoundnessWithExtractor_append {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol₁ : ProtocolSpec} {protocol₂ : Path protocol₁ → ProtocolSpec}
    {StmtOut : Type} {U : Type} {WitIn WitMid WitOut : Type}
    (V₁ : Verifier ambient protocol₁ StmtIn StmtOut)
    (V₂ : (path : Path protocol₁) → Verifier ambient (protocol₂ path) StmtOut U)
    (world : StatefulOracle unifSpec ambient)
    {S₁ : TreeShape plainRoles protocol₁}
    {S₂ : (path : Path protocol₁) → TreeShape plainRoles (protocol₂ path)}
    {inputRelation : Set (StmtIn × WitIn)} {midRelation : Set (StmtOut × WitMid)}
    {outputRelation : Set (U × WitOut)}
    {E₁ : TreeExtractor plainRoles protocol₁ S₁ StmtIn (fun _ _ => WitMid) (fun _ => WitIn)}
    {E₂ : (path : Path protocol₁) →
      TreeExtractor plainRoles (protocol₂ path) (S₂ path) StmtOut (fun _ _ => WitOut)
        (fun _ => WitMid)}
    (mid : (stmt : StmtIn) → (tr₁ : Transcript protocol₁) → StmtOut)
    (accepted : ∀ stmt tr state t final,
      (some t, final) ∈ support ((simulateQ world.impl (V₁.verify stmt tr).run).run state) →
      t = mid stmt tr)
    (hS₂ : ∀ path, (S₂ path).HasLeaf)
    (h₁ : V₁.specialSoundnessWithExtractor world S₁ inputRelation midRelation E₁)
    (h₂ : ∀ path, (V₂ path).specialSoundnessWithExtractor world (S₂ path) midRelation
      outputRelation (E₂ path)) :
    (V₁.append V₂).specialSoundnessWithExtractor world (S₁.append S₂) inputRelation outputRelation
      (E₁.appendAt mid E₂) := by
  let gate := fun (tr₁ : Transcript protocol₁) stmt =>
    V₁.validAcceptance world stmt tr₁ {t | t = mid stmt tr₁}
  have decompose : ∀ stmt tr₁ tr₂ w,
      (V₁.append V₂).validAcceptance world stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) {out | (out, w) ∈ outputRelation} →
      gate tr₁ stmt ∧ (V₂ tr₁.path).validAcceptance world (mid stmt tr₁) tr₂
        {out | (out, w) ∈ outputRelation} := by
    intro stmt tr₁ tr₂ w h
    obtain ⟨state, t, between, out, final, original, hp, hs, he, ho⟩ :=
      V₁.validAcceptance_append V₂ world.impl stmt tr₁ tr₂ _ h
    obtain rfl := accepted stmt tr₁ state t between hp
    exact ⟨(Verifier.validAcceptance_iff_support ..).mpr ⟨state, _, between, hp, rfl⟩,
      (Verifier.validAcceptance_iff_support ..).mpr
        ⟨between, out, final, hs, (eq_of_heq he).symm ▸ ho⟩⟩
  refine Interactive.specialSoundnessWithExtractor_append
    (relMid := fun tr₁ stmt w => gate tr₁ stmt ∧ (mid stmt tr₁, w) ∈ midRelation) h₁ ?_ ?_
  · intro tr₁ stmt sub hconf hacc
    obtain ⟨⟨tr₂, w⟩, -, hw⟩ := TranscriptTree.exists_leaf_of_allLeaves (hS₂ tr₁.path) sub hacc
    exact ⟨(decompose stmt tr₁ tr₂ w hw).1, h₂ tr₁.path (mid stmt tr₁) sub hconf
      (hacc.imp fun tr₂ w hw => (decompose stmt tr₁ tr₂ w hw).2)⟩
  · rintro tr₁ stmt w ⟨hg, hv⟩
    obtain ⟨state, t, final, hp, ht⟩ := (Verifier.validAcceptance_iff_support ..).mp hg
    exact (Verifier.validAcceptance_iff_support ..).mpr ⟨state, t, final, hp, ht.symm ▸ hv⟩

/-- **Special soundness composes along `OracleVerifier.append`.** Let `V₁` be special sound for
trees of shape `S₁` from `inputRelation` to `midRelation` with the extractor `E₁`, and every
`V₂ path` for trees of shape `S₂ path` from `midRelation` to `outputRelation` with `E₂ path`. If
every suffix shape has a leaf, then `V₁.append V₂ compatible` is special sound for trees of shape
`S₁.append S₂` with the extractor `E₁.appendAt acc₁.claim E₂`: the suffix extractors run on the
claim that `acc₁ : V₁.Accepts` names. -/
theorem OracleVerifier.specialSoundnessWithExtractor_append {StmtIn StmtMid StmtOut : Type}
    {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
    {inputOracles middle outputOracles : OracleBundle} {WitIn WitMid WitOut : Type}
    (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
      middle outputOracles)
    (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
    {S₁ : TreeShape oracleRoles protocol₁}
    {S₂ : (path : Path protocol₁) → TreeShape oracleRoles (protocol₂ path)}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {midRelation : Set (OracleVerifier.Output StmtMid middle × WitMid)}
    {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut)}
    {E₁ : TreeExtractor oracleRoles protocol₁ S₁ (StmtIn × inputOracles.Data) (fun _ _ => WitMid)
      (fun _ => WitIn)}
    {E₂ : (path : Path protocol₁) →
      TreeExtractor oracleRoles (protocol₂ path) (S₂ path) (StmtMid × middle.Data)
        (fun _ _ => WitOut) (fun _ => WitMid)}
    (hS₂ : ∀ path, (S₂ path).HasLeaf)
    (h₁ : V₁.specialSoundnessWithExtractor S₁ inputRelation midRelation E₁)
    (h₂ : ∀ path, (V₂ path).specialSoundnessWithExtractor (S₂ path) midRelation outputRelation
      (E₂ path)) :
    (V₁.append V₂ compatible).specialSoundnessWithExtractor (S₁.append S₂) inputRelation
      outputRelation (E₁.appendAt acc₁.claim E₂) := by
  let gate := fun (tr₁ : OracleTranscript protocol₁) (stmt : StmtIn × inputOracles.Data) =>
    V₁.validAcceptance stmt tr₁ {y | y = acc₁.claim stmt tr₁}
  refine Interactive.specialSoundnessWithExtractor_append
    (relMid := fun tr₁ stmt w => gate tr₁ stmt ∧ (acc₁.claim stmt tr₁, w) ∈ midRelation) h₁ ?_ ?_
  · intro tr₁ stmt sub hconf hacc
    obtain ⟨⟨tr₂, w⟩, -, hw⟩ := TranscriptTree.exists_leaf_of_allLeaves (hS₂ tr₁.path) sub hacc
    exact ⟨(V₁.validAcceptance_append_split V₂ compatible acc₁ _ stmt tr₁ tr₂ hw).1,
      h₂ tr₁.path (acc₁.claim stmt tr₁) sub hconf (hacc.imp fun tr₂ w hw =>
        (V₁.validAcceptance_append_split V₂ compatible acc₁ _ stmt tr₁ tr₂ hw).2)⟩
  · rintro tr₁ stmt w ⟨⟨y, hy, rfl⟩, hmid⟩
    exact ⟨acc₁.claim stmt tr₁, hy, hmid⟩

/-! ### Protocols without challenges -/

/-- **Special soundness of a protocol without challenges is extraction from one transcript.**
Such a protocol has only the path shape (`TreeShape.eq_path_of_isEmpty`), so special soundness for
any shape `S` says that the extractor, applied to the tree of one accepting transcript, returns a
valid witness (`specialSoundnessWithExtractor_path_iff`). A link of a composition that makes no
challenge enters the composition through this statement. -/
theorem specialSoundnessWithExtractor_iff_of_isEmpty_challengeNode {protocol : FreeM P Unit}
    [IsEmpty (ChallengeNode roles protocol)] {StmtIn : Type}
    {W : StmtIn → Generic.Transcript roles protocol → Type} {WitIn : StmtIn → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {S : TreeShape roles protocol} {E : TreeExtractor roles protocol S StmtIn W WitIn} :
    specialSoundnessWithExtractor roles S relIn validOutput E ↔
      ∀ stmt tr w, validOutput stmt tr w →
        relIn stmt (E stmt (TranscriptTree.ofTranscript tr w)) := by
  obtain rfl := TreeShape.eq_path_of_isEmpty inferInstance S
  exact specialSoundnessWithExtractor_path_iff

/-! ### Breaks of computational assumptions -/

/-!
A lemma such as "from an accepting tree one can extract a witness or find a short vector" is a
special-soundness certificate whose extractor returns a witness or a *break*: a value that
refutes a computational assumption, such as a short vector in a Module-SIS instance or two
openings of one commitment. The extractor has the witness type `fun stmt => WitIn stmt ⊕ Break stmt`
and the input relation `orBreak relIn breaks`, where `breaks stmt b` says that `b` is a valid break
at the statement `stmt`.

In a composition, the suffix extractors return middle witnesses or breaks, so the prefix tree has
leaves of type `Mid ⊕ Break`. `TreeExtractor.withBreaks E` returns the first break among these
leaves, in the order of `TranscriptTree.leaves`, and otherwise runs `E` on the middle witnesses.
`specialSoundnessWithExtractor.withBreaks` is its certificate, and
`specialSoundnessWithExtractor_append` applied to it is the certificate of the composition
(`specialSoundnessWithExtractor_append_orBreak`). A link with its own break type joins through
`TreeExtractor.mapBreak`, and a link without breaks through `TreeExtractor.toOrBreak`.

Three rules keep a certificate with breaks meaningful.

1. **It names its extractor.** No theorem here states `specialSoundness` with an existential
   extractor and a nonempty set of breaks. When breaks exist, as collisions of a compressing
   commitment always do, a constant extractor that returns one satisfies such a statement.
2. **The extractor is computable.** It uses no `Classical.choice`, and it tests equality through
   `DecidableEq` instances. `TreeExtractor.withBreaks` searches the computable list
   `TranscriptTree.leaves`.
3. **The cost of the extractor is outside these statements**, as for every extractor in
   `Interactive/Security`. A reduction to the assumption must also bound the running time of the
   extractor, and measured extraction attaches such budgets separately.
-/

section Breaks

variable {protocol : FreeM P Unit} {S : TreeShape roles protocol} {StmtIn : Type}
  {W Mid : StmtIn → Generic.Transcript roles protocol → Type} {WitIn Break Break' : StmtIn → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop} {breaks : (stmt : StmtIn) → Break stmt → Prop}

/-- **A valid witness or a break.** `orBreak relIn breaks stmt` holds at `.inl w` when
`relIn stmt w` does, and at `.inr b` when `b` is a valid break at `stmt`. -/
def orBreak (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (breaks : (stmt : StmtIn) → Break stmt → Prop) :
    (stmt : StmtIn) → WitIn stmt ⊕ Break stmt → Prop :=
  fun stmt => Sum.elim (relIn stmt) (breaks stmt)

/-- `orBreak` at a witness is the relation. -/
@[simp]
theorem orBreak_inl (stmt : StmtIn) (w : WitIn stmt) :
    orBreak relIn breaks stmt (.inl w) ↔ relIn stmt w := Iff.rfl

/-- `orBreak` at a break is the set of breaks. -/
@[simp]
theorem orBreak_inr (stmt : StmtIn) (b : Break stmt) :
    orBreak relIn breaks stmt (.inr b) ↔ breaks stmt b := Iff.rfl

/-- **A valid witness or a break, as a set of pairs**, for the verifier forms, whose relations are
sets of statements and witnesses of fixed types. -/
def orBreakRelation {Stmt Wit Brk : Type} (relation : Set (Stmt × Wit))
    (breakSet : Set (Stmt × Brk)) : Set (Stmt × (Wit ⊕ Brk)) :=
  {p | orBreak (fun stmt w => (stmt, w) ∈ relation) (fun stmt b => (stmt, b) ∈ breakSet) p.1 p.2}

/-- If no leaf value is a break (`Sum.getRight?` finds none), every leaf value is a witness. -/
theorem TranscriptTree.allLeaves_isLeft_of_findSome?_eq_none {stmt : StmtIn}
    {tree : TranscriptTree roles protocol S fun tr => Mid stmt tr ⊕ Break stmt}
    (h : tree.leaves.findSome? (fun l => l.2.getRight?) = none) :
    tree.AllLeaves fun _ x => x.isLeft = true :=
  (TranscriptTree.allLeaves_iff_forall_mem_leaves _ tree).mpr fun l hl =>
    Sum.getRight?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h l hl)

/-- **Pass breaks found at the leaves up to the root.** On a tree whose leaves hold middle
witnesses or breaks, return the first break in the order of `TranscriptTree.leaves`. If there is
none, run `E` on the tree of middle witnesses. `E` may itself return a break. -/
def TreeExtractor.withBreaks
    (E : TreeExtractor roles protocol S StmtIn Mid fun stmt => WitIn stmt ⊕ Break stmt) :
    TreeExtractor roles protocol S StmtIn (fun stmt tr => Mid stmt tr ⊕ Break stmt)
      fun stmt => WitIn stmt ⊕ Break stmt :=
  fun stmt tree =>
    match h : tree.leaves.findSome? (fun l => l.2.getRight?) with
    | some b => .inr b
    | none => E stmt (tree.pmap (fun _ x hx => x.getLeft hx)
        (TranscriptTree.allLeaves_isLeft_of_findSome?_eq_none h))

/-- **Move the breaks of an extractor to another break type** along `g`, for example into the
break type of the protocol that the link is part of. -/
def TreeExtractor.mapBreak
    (E : TreeExtractor roles protocol S StmtIn W fun stmt => WitIn stmt ⊕ Break stmt)
    (g : ∀ stmt, Break stmt → Break' stmt) :
    TreeExtractor roles protocol S StmtIn W fun stmt => WitIn stmt ⊕ Break' stmt :=
  E.mapInput fun stmt => Sum.map id (g stmt)

/-- **An extractor without breaks as one with breaks**: it always returns a witness. -/
def TreeExtractor.toOrBreak (E : TreeExtractor roles protocol S StmtIn W WitIn) :
    TreeExtractor roles protocol S StmtIn W fun stmt => WitIn stmt ⊕ Break stmt :=
  E.mapInput fun _ => Sum.inl

/-- **The event that the extractor returns a break** on the statement `stmt` and the tree `tree`.
The event records only the constructor `.inr`, not whether the break is valid. The break is
valid under a special-soundness certificate into `orBreak relIn breaks`, on a tree that conforms
to its shape and whose leaves are all valid: the certificate then gives `orBreak`, which at
`.inr b` is `breaks stmt b`. On a tree that does not conform, or that has an invalid leaf, the
extractor may return a break that is not valid. A reduction to the assumption runs the extractor
on a valid tree and succeeds on this event. -/
def TreeExtractor.ReturnsBreak
    (E : TreeExtractor roles protocol S StmtIn W fun stmt => WitIn stmt ⊕ Break stmt)
    (stmt : StmtIn) (tree : TranscriptTree roles protocol S (W stmt)) : Prop :=
  ∃ b, E stmt tree = .inr b

/-- **`withBreaks` returns a break when a leaf holds one.** -/
theorem TreeExtractor.returnsBreak_withBreaks_of_mem_leaves
    (E : TreeExtractor roles protocol S StmtIn Mid fun stmt => WitIn stmt ⊕ Break stmt)
    {stmt : StmtIn} {tree : TranscriptTree roles protocol S fun tr => Mid stmt tr ⊕ Break stmt}
    {l : (tr : Generic.Transcript roles protocol) × (Mid stmt tr ⊕ Break stmt)}
    (hl : l ∈ tree.leaves) {b : Break stmt} (hb : l.2 = .inr b) :
    E.withBreaks.ReturnsBreak stmt tree := by
  unfold TreeExtractor.ReturnsBreak TreeExtractor.withBreaks
  split
  · exact ⟨_, rfl⟩
  · rename_i hnone
    have := List.findSome?_eq_none_iff.mp hnone l hl
    rw [hb] at this
    simp at this

/-- **The certificate of `withBreaks`.** If `E` is special sound into `orBreak relIn breaks` from
leaves that satisfy `validMid`, then `E.withBreaks` is special sound into `orBreak relIn breaks`
from leaves that hold a middle witness satisfying `validMid` or a valid break. -/
theorem specialSoundnessWithExtractor.withBreaks
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → Mid stmt tr → Prop}
    {E : TreeExtractor roles protocol S StmtIn Mid fun stmt => WitIn stmt ⊕ Break stmt}
    (h : specialSoundnessWithExtractor roles S (orBreak relIn breaks) validMid E) :
    specialSoundnessWithExtractor roles S (orBreak relIn breaks)
      (fun stmt tr => Sum.elim (validMid stmt tr) (breaks stmt)) E.withBreaks := by
  intro stmt tree hconf hacc
  unfold TreeExtractor.withBreaks
  split
  · rename_i b hb
    obtain ⟨l, hl, hlb⟩ := List.exists_of_findSome?_eq_some hb
    have hvalid := (TranscriptTree.allLeaves_iff_forall_mem_leaves _ tree).mp hacc l hl
    rw [Sum.getRight?_eq_some_iff.mp hlb] at hvalid
    exact hvalid
  · refine h stmt _ ((TranscriptTree.conforms_pmap _ _ _).mpr hconf)
      ((TranscriptTree.allLeaves_pmap _ _ _ _).mpr (hacc.imp fun tr x hx hl => ?_))
    cases x with
    | inl m => exact hx
    | inr b => simp at hl

/-- The certificate of `mapBreak`: if `g` sends valid breaks to valid breaks, the mapped extractor
is special sound into `orBreak relIn breaks'`. -/
theorem specialSoundnessWithExtractor.mapBreak
    {breaks' : (stmt : StmtIn) → Break' stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {E : TreeExtractor roles protocol S StmtIn W fun stmt => WitIn stmt ⊕ Break stmt}
    (g : ∀ stmt, Break stmt → Break' stmt) (hg : ∀ stmt b, breaks stmt b → breaks' stmt (g stmt b))
    (h : specialSoundnessWithExtractor roles S (orBreak relIn breaks) validOutput E) :
    specialSoundnessWithExtractor roles S (orBreak relIn breaks') validOutput (E.mapBreak g) :=
  h.mapInput _ fun stmt x hx => match x, hx with
    | .inl _, hx => hx
    | .inr b, hx => hg stmt b hx

/-- The certificate of `toOrBreak`: an extractor without breaks is special sound into
`orBreak relIn breaks` for every set of breaks. -/
theorem specialSoundnessWithExtractor.toOrBreak (breaks : (stmt : StmtIn) → Break stmt → Prop)
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {E : TreeExtractor roles protocol S StmtIn W WitIn}
    (h : specialSoundnessWithExtractor roles S relIn validOutput E) :
    specialSoundnessWithExtractor roles S (orBreak relIn breaks) validOutput
      (E.toOrBreak (Break := Break)) :=
  h.mapInput _ fun _ _ hw => hw

/-- **Composition with breaks.** Let the prefix extractor `E₁` be special sound into
`orBreak relIn breaks`, and every suffix extractor `E₂ tr₁` into `orBreak (relMid tr₁) breaks`.
Then the composed extractor `E₁.withBreaks.append E₂`, which returns the first break of the suffix
extractors and otherwise runs `E₁`, is special sound into `orBreak relIn breaks`. It is
`specialSoundnessWithExtractor_append` applied to `specialSoundnessWithExtractor.withBreaks`. -/
theorem specialSoundnessWithExtractor_append_orBreak {protocol₁ : FreeM P Unit}
    {protocol₂ : Path protocol₁ → FreeM P Unit} {S₁ : TreeShape roles protocol₁}
    {S₂ : (path : Path protocol₁) → TreeShape roles (protocol₂ path)}
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type}
    {Wout : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type}
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂)) →
      Wout stmt tr → Prop}
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
    {E₁ : TreeExtractor roles protocol₁ S₁ StmtIn Wmid fun stmt => WitIn stmt ⊕ Break stmt}
    {E₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      TreeExtractor roles (protocol₂ tr₁.path) (S₂ tr₁.path) StmtIn
        (fun stmt tr₂ => Wout stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁ ⊕ Break stmt)}
    (h₁ : specialSoundnessWithExtractor roles S₁ (orBreak relIn breaks) validMid E₁)
    (h₂ : ∀ tr₁, specialSoundnessWithExtractor roles (S₂ tr₁.path) (orBreak (relMid tr₁) breaks)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)
      (E₂ tr₁))
    (glue : ∀ tr₁ stmt w, relMid tr₁ stmt w → validMid stmt tr₁ w) :
    specialSoundnessWithExtractor roles (S₁.append S₂) (orBreak relIn breaks) validOutput
      (E₁.withBreaks.append E₂) :=
  specialSoundnessWithExtractor_append h₁.withBreaks h₂ fun tr₁ stmt x hx => match x, hx with
    | .inl w, hx => glue tr₁ stmt w hx
    | .inr _, hx => hx

/-- **The certificate of `withBreaks` for a plain verifier.** Let `V` be special sound from
`orBreakRelation inputRelation breaksIn` to `outputRelation` with `E`. Suppose that whenever `V`
accepts `tr` with an output statement at which `b` is a valid break (`breaksOut`), `b` is a valid
break at the input statement (`breaksIn`). Then `E.withBreaks` is special sound from
`orBreakRelation inputRelation breaksIn` to `orBreakRelation outputRelation breaksOut`.
`Verifier.specialSoundnessWithExtractor_append` with this certificate as its prefix gives the
composition with breaks. -/
theorem Verifier.specialSoundnessWithExtractor.withBreaks {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn StmtOut WitIn WitOut Brk : Type}
    {V : Verifier ambient protocol StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
    {S : TreeShape plainRoles protocol} {inputRelation : Set (StmtIn × WitIn)}
    {outputRelation : Set (StmtOut × WitOut)} {breaksIn : Set (StmtIn × Brk)}
    {breaksOut : Set (StmtOut × Brk)}
    {E : TreeExtractor plainRoles protocol S StmtIn (fun _ _ => WitOut) fun _ => WitIn ⊕ Brk}
    (hbreaks : ∀ stmt tr b, V.validAcceptance world stmt tr {t | (t, b) ∈ breaksOut} →
      (stmt, b) ∈ breaksIn)
    (h : V.specialSoundnessWithExtractor world S (orBreakRelation inputRelation breaksIn)
      outputRelation E) :
    V.specialSoundnessWithExtractor world S (orBreakRelation inputRelation breaksIn)
      (orBreakRelation outputRelation breaksOut) E.withBreaks := by
  refine Interactive.specialSoundnessWithExtractor.restrictOutput ?_
    (Interactive.specialSoundnessWithExtractor.withBreaks
      (relIn := fun stmt w => (stmt, w) ∈ inputRelation)
      (breaks := fun stmt b => (stmt, b) ∈ breaksIn) h)
  intro stmt tr x hx
  cases x with
  | inl w => exact hx
  | inr b => exact hbreaks stmt tr b hx

/-- **The certificate of `withBreaks` for an oracle verifier**, as
`Verifier.specialSoundnessWithExtractor.withBreaks`: if every break at an output that `V` accepts
is a break at the input, `E.withBreaks` is special sound from
`orBreakRelation inputRelation breaksIn` to `orBreakRelation outputRelation breaksOut`. -/
theorem OracleVerifier.specialSoundnessWithExtractor.withBreaks {protocol : OracleProtocolSpec}
    {StmtIn StmtOut WitIn WitOut Brk : Type} {inputOracles outputOracles : OracleBundle}
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {S : TreeShape oracleRoles protocol}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut)}
    {breaksIn : Set ((StmtIn × inputOracles.Data) × Brk)}
    {breaksOut : Set (OracleVerifier.Output StmtOut outputOracles × Brk)}
    {E : TreeExtractor oracleRoles protocol S (StmtIn × inputOracles.Data) (fun _ _ => WitOut)
      fun _ => WitIn ⊕ Brk}
    (hbreaks : ∀ stmt tr b, V.validAcceptance stmt tr {t | (t, b) ∈ breaksOut} →
      (stmt, b) ∈ breaksIn)
    (h : V.specialSoundnessWithExtractor S (orBreakRelation inputRelation breaksIn)
      outputRelation E) :
    V.specialSoundnessWithExtractor S (orBreakRelation inputRelation breaksIn)
      (orBreakRelation outputRelation breaksOut) E.withBreaks := by
  refine Interactive.specialSoundnessWithExtractor.restrictOutput ?_
    (Interactive.specialSoundnessWithExtractor.withBreaks
      (relIn := fun stmt w => (stmt, w) ∈ inputRelation)
      (breaks := fun stmt b => (stmt, b) ∈ breaksIn) h)
  intro stmt tr x hx
  cases x with
  | inl w => exact hx
  | inr b => exact hbreaks stmt tr b hx

end Breaks

end Interactive
