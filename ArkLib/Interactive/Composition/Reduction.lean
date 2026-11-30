/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Execution
public import ArkLib.Interactive.LiftContext
public import ArkLib.Interactive.Oracle.Reassociation
public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.Interactive.Reduction

/-!
# Sequential composition of reductions

`Reduction.append R₁ R₂` runs the reduction `R₁` on a prefix protocol `s₁` and then, at the
prefix path `p`, the reduction `R₂ p` on the suffix protocol `s₂ p`.

* **Verifier.** The composed verifier is `Verifier.append`: it decides as `R₁.verifier` on the
  prefix transcript and, after acceptance, as `(R₂ p).verifier` on the suffix transcript, starting
  from the accepted intermediate statement.
* **Prover.** The prefix prover ends by handing over a pair `⟨t, w⟩` of an intermediate statement
  `t : T p` and a witness `w : W₂ p t`, whose type may depend on `t`. The composed prover is
  `Prover.append` of the prefix prover and the suffix prover `(R₂ p).prover t w`.
* **Output types.** The intermediate statement type `T p`, the suffix output statement type
  `U p q` and the suffix prover output `Out p tail` may all depend on the paths and transcripts
  of the run. At a transcript of the appended protocol, the composed reduction outputs the suffix's
  types at the split transcript (`splitFamily` for statements and `splitOut` for prover outputs).
  On an appended transcript `Transcript.append s₁ s₂ tr₁ tr₂` these types agree with the suffix's
  types at `tr₂` only up to the equation `Transcript.split_append`. The composed prover therefore
  casts its output along it (`splitOut.ofAppend`).

`Reduction.append_runOutcome` states the composed run: the prefix interaction, the suffix
interaction against the handed-over suffix prover, the prefix decision, and the suffix decision
after acceptance.

`OracleReduction.append R₁ R₂ compatible` is the same construction for oracle reductions. The
prefix prover hands over a claim, an intermediate statement with its oracle data, and a witness
for that claim. The verifier is `OracleVerifier.append` with the output-map certificate
`compatible`. `OracleReduction.append_runOutcome` states the composed run with the composed
decision and output data. `OracleReduction.append_runOutcome_eq_onAccept` restates it with the
suffix decision taken on the accepted claim (`OracleVerifier.decideOnAccept`), where an accepted
run outputs the suffix output data. `OracleVerifier.runOnAccept` is the oracle form of
`Verifier.onAccept`.

The completeness of both compositions is in
`ArkLib/Interactive/Security/Composition/Completeness.lean`.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ## Transport along split transcripts -/

/-- Transport a value of a two-index family along an equality of index pairs. -/
def sigmaCast {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (v : F x.1 x.2) : F y.1 y.2 :=
  cast (congrArg (fun z => F z.1 z.2) h) v

/-- Along a reflexive equation, `sigmaCast` is the identity. -/
@[simp] theorem sigmaCast_rfl {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    (x : (a : A) × B a) (v : F x.1 x.2) : sigmaCast F rfl v = v := rfl

/-- A transported value is heterogeneously equal to the original value. -/
theorem sigmaCast_heq {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (v : F x.1 x.2) : HEq (sigmaCast F h v) v := by
  subst h
  rfl

/-- Transporting an optional value is heterogeneously equal to the original value. -/
theorem option_map_sigmaCast_heq {A : Type _} {B : A → Type _} (F : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (v : Option (F x.1 x.2)) :
    HEq (v.map (sigmaCast F h)) v := by
  subst h
  cases v <;> rfl

section split

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
  {s₁ : FreeM P Unit} {s₂ : Path s₁ → FreeM P Unit}

/-- The paths of the two parts of an appended transcript are the split of its path. -/
theorem Transcript.paths_eq_split_append (tr₁ : Transcript l s₁)
    (tr₂ : Transcript l (s₂ tr₁.path)) :
    (⟨tr₁.path, tr₂.path⟩ : (p : Path s₁) × Path (s₂ p)) =
      Path.split s₁ s₂ (Transcript.append s₁ s₂ tr₁ tr₂).path := by
  rw [Transcript.path_append, Path.split_append]

/-- The prover output family of an appended protocol: at a transcript of the appended protocol,
the suffix's output family at the split transcript. -/
abbrev splitOut (Out : (p : Path s₁) → Transcript l (s₂ p) → Type)
    (tr : Transcript l (s₁.append s₂)) : Type :=
  Out (Transcript.split s₁ s₂ tr).1.path (Transcript.split s₁ s₂ tr).2

/-- A suffix output after the parts `tr₁` and `tr₂` is an output of `splitOut` at their append.
The cast follows `Transcript.split_append`. -/
def splitOut.ofAppend (Out : (p : Path s₁) → Transcript l (s₂ p) → Type)
    (tr₁ : Transcript l s₁) (tr₂ : Transcript l (s₂ tr₁.path)) (out : Out tr₁.path tr₂) :
    splitOut Out (Transcript.append s₁ s₂ tr₁ tr₂) :=
  sigmaCast (fun (t : Transcript l s₁) (u : Transcript l (s₂ t.path)) => Out t.path u)
    (Transcript.split_append s₁ s₂ tr₁ tr₂).symm out

/-- `splitOut.ofAppend` only transports its argument. -/
theorem splitOut.ofAppend_heq (Out : (p : Path s₁) → Transcript l (s₂ p) → Type)
    (tr₁ : Transcript l s₁) (tr₂ : Transcript l (s₂ tr₁.path)) (out : Out tr₁.path tr₂) :
    HEq (splitOut.ofAppend Out tr₁ tr₂ out) out := by
  unfold splitOut.ofAppend
  exact sigmaCast_heq _ _ _

end split

/-! ## Simulating an appended prover -/

section simulate

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
  {ι : Type} {ambient : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Simulating an appended prover simulates the prefix prover, the construction of the suffix
prover, and the suffix prover. -/
theorem Prover.simulate_append (impl : QueryImpl ambient m) :
    (s₁ : FreeM P Unit) → (s₂ : Path s₁ → FreeM P Unit) →
    {Mid : Transcript l s₁ → Type} → {Out : Transcript l (s₁.append s₂) → Type} →
    (p : Prover l ambient s₁ Mid) →
    (f : (tr : Transcript l s₁) → Mid tr → OracleComp ambient
      (Prover l ambient (s₂ tr.path) (fun tail => Out (Transcript.append s₁ s₂ tr tail)))) →
    Prover.simulate impl (Prover.append p f) =
      Prover.append (Prover.simulate impl p)
        (fun tr mid => Prover.simulate impl <$> simulateQ impl (f tr mid))
  | .pure ⟨⟩, s₂, _, _, p, f =>
    (Prover.simulate_joinSlot (s := s₂ ⟨⟩) impl (p >>= f ⟨⟩)).trans
      (by rw [simulateQ_bind, _root_.map_bind]; rfl)
  | .liftBind a next, s₂, Mid, Out, p, f => by
    simp only [Prover.append, Focal.compFlat, PureEnd.graft, Prover.simulate_node,
      simulateQ_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) v).symm
    exact congrArg (fun g => Choice.map .focal (owner l a) g v)
      (funext fun x => funext fun r => Prover.simulate_append impl (next (l.toFunB a x))
        (fun q => s₂ ⟨l.toFunB a x, q⟩) (Mid := fun tr => Mid ⟨x, tr⟩)
        (Out := fun tr => Out ⟨x, tr⟩) r (fun tr => f ⟨x, tr⟩))

end simulate

/-! ## Appending reductions -/

section reduction

variable {ι : Type} {ambient : OracleSpec ι} {s₁ : Protocol} {s₂ : Path s₁ → Protocol}
  {S : Type} {W : S → Type} {T : Path s₁ → Type} {W₂ : (p : Path s₁) → T p → Type}
  {U : (p : Path s₁) → Path (s₂ p) → Type}
  {Out : (p : Path s₁) → Transcript plainSig (s₂ p) → Type}

/-- Sequential composition of reductions. The prefix reduction `R₁` ends with its prover handing
over an intermediate statement `t` and a witness for it. At the prefix path `p`, the suffix
reduction `R₂ p` continues from that statement and witness.

The verifier is `Verifier.append`. The prover is `Prover.append` of the prefix prover and the
suffix prover `(R₂ p).prover t w`, with its output cast into `splitOut Out`. -/
def Reduction.append
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p)) :
    Reduction ambient (s₁.append s₂) S W (splitFamily U) (splitOut Out) where
  prover stmt w := Prover.append (R₁.prover stmt w) fun tr mid =>
    pure (Strategy.mapOutput (fun tail => splitOut.ofAppend Out tr tail)
      ((R₂ (Transcript.path tr)).prover mid.1 mid.2))
  verifier := R₁.verifier.append fun p => (R₂ p).verifier

/-- Sequential composition of proofs: the prefix reduction hands over an intermediate statement
and witness, and the suffix is a proof. -/
abbrev Proof.append {ι : Type} {ambient : OracleSpec ι} {s₁ : Protocol}
    {s₂ : Path s₁ → Protocol} {S : Type} {W : S → Type} {T : Path s₁ → Type}
    {W₂ : (p : Path s₁) → T p → Type}
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Proof ambient (s₂ p) (T p) (W₂ p)) :
    Proof ambient (s₁.append s₂) S W :=
  Reduction.append R₁ R₂

/-- On an appended transcript, the composed decision is the prefix decision followed by the
suffix decision, with the suffix output transported to the split path. -/
theorem Verifier.append_decide_run_append {S : Type}
    (V₁ : Verifier ambient s₁ S T) (V₂ : (p : Path s₁) → Verifier ambient (s₂ p) (T p) (U p))
    (stmt : S) (tr₁ : Transcript plainSig s₁) (tr₂ : Transcript plainSig (s₂ tr₁.path)) :
    ((V₁.append V₂).decide stmt (Transcript.append s₁ s₂ tr₁ tr₂).path
        (toPlainView _ (Transcript.append s₁ s₂ tr₁ tr₂))).run =
      Option.map (sigmaCast U (Transcript.paths_eq_split_append tr₁ tr₂)) <$>
        (V₁.decide stmt tr₁.path (toPlainView s₁ tr₁) >>= fun mid =>
          (V₂ tr₁.path).decide mid tr₂.path (toPlainView _ tr₂)).run := by
  have key : ∀ {x y : (p : Path s₁) × Path (s₂ p)} (h : x = y)
      (a : OptionT (OracleComp ambient) (U y.1 y.2))
      (b : OptionT (OracleComp ambient) (U x.1 x.2)), HEq a b →
      a.run = Option.map (sigmaCast U h) <$> b.run := by
    intro x y h a b hab
    subst h
    cases hab
    have hid : Option.map (sigmaCast U (rfl : x = x)) = id := funext fun v => by cases v <;> rfl
    rw [hid, LawfulFunctor.id_map]
  exact key _ _ _ (Verifier.append_decide_transcript V₁ V₂ stmt tr₁ tr₂)

/-- A run of an appended reduction is the prefix interaction, the suffix interaction against the
handed-over suffix prover, the prefix decision, and the suffix decision after acceptance. -/
theorem Reduction.append_runOutcome
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (stmt : S) (w : W stmt) :
    let full := ambient + challengeSpec plainSig (s₁.append s₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode plainSig (s₁.append s₂)) →
        OracleComp full (challengeSpec plainSig (s₁.append s₂) c) :=
      fun c => liftM (full.query (.inr c))
    (R₁.append R₂).runOutcome stmt w = (do
      let o ← Interaction.TwoParty.Lens.run s₁ (Prover.simulate toFull (R₁.prover stmt w))
        (sampler plainSig s₁ (prefixDraw plainSig s₁ s₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Prover.simulate toFull ((R₂ (Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
        (sampler plainSig _ (suffixDraw plainSig s₁ s₂ draw (Transcript.path o.1)))
      let mid ← liftComp (R₁.verifier.decide stmt (Transcript.path o.1)
        (toPlainView s₁ o.1)).run full
      let v ← liftComp ((R₂ (Transcript.path o.1)).verifier.onAccept.decide mid
        (Transcript.path r.1) (toPlainView _ r.1)).run full
      pure ⟨Transcript.append s₁ s₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
        v.map (sigmaCast U (Transcript.paths_eq_split_append o.1 r.1))⟩) := by
  intro full toFull draw
  simp only [Reduction.runOutcome, Verifier.run, Reduction.append]
  rw [plainSampler_append_eq]
  rw [Prover.simulate_append]
  rw [run_appendSampler, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with ⟨tr₁, mid, ⟨⟩⟩
  simp only [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  rw [Prover.simulate_mapOutput]
  conv_lhs => rw [← Strategy.mapOutput_id (sampler plainSig _ _), run_mapOutput_mapOutput]
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr₂, out, ⟨⟩⟩
  dsimp only
  rw [Verifier.append_decide_run_append]
  simp only [OptionT.run_bind, Verifier.onAccept, Option.elimM, liftComp_bind, bind_assoc,
    map_eq_bind_pure_comp]
  refine bind_congr fun mid => ?_
  cases mid <;> simp

end reduction

/-! ## Oracle decisions on an optional claim -/

/-- Casting a pair along an equality of indices casts each component. -/
theorem sigmaCast_prod {A : Type _} {B : A → Type _} (F G : (a : A) → B a → Type _)
    {x y : (a : A) × B a} (h : x = y) (a : F x.1 x.2) (b : G x.1 x.2) :
    sigmaCast (fun a b => F a b × G a b) h (a, b) = (sigmaCast F h a, sigmaCast G h b) := by
  subst h
  rfl

section onAccept

variable {ι : Type} {ambient : OracleSpec ι} {s : OracleProtocol} {S : Type}
  {T : Path s → Type} {inputs : OracleBundle} {outputs : Path s → OracleBundle}
  {Out : Transcript oracleSig s → Type}

/-- The decision of an oracle verifier on an optional input claim, a statement with its input
oracle data. On `none` it rejects without queries. On `some c` it decides on `tr` from `c` and
pairs an accepted statement with the output data. This is the oracle form of the decision of
`Verifier.onAccept`. -/
def OracleVerifier.decideOnAccept (V : OracleVerifier ambient s S T inputs outputs)
    (claim : Option (S × inputs.Data)) (tr : Transcript oracleSig s) :
    OracleComp ambient (Option (OracleVerifier.Output T outputs tr.path)) :=
  match claim with
  | none => pure none
  | some c => Option.map (fun t => (t, V.outputOn c.1 c.2 tr)) <$> V.decideOn c.1 c.2 tr

/-- Run a prover against an oracle verifier on an optional input claim: the interaction, then
`OracleVerifier.decideOnAccept`. On `some c` this is `V.run c.1 c.2`
(`OracleVerifier.runOnAccept_some`). On `none` the prover still interacts and the run rejects.
This is the oracle form of `Verifier.onAccept`. -/
def OracleVerifier.runOnAccept (V : OracleVerifier ambient s S T inputs outputs)
    (claim : Option (S × inputs.Data)) (prover : Prover oracleSig ambient s Out) :
    OracleComp (ambient + challengeSpec oracleSig s)
      (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run s
    (prover.simulate ⟨fun q => liftM ((ambient + challengeSpec oracleSig s).query (.inl q))⟩)
    (sampler oracleSig s fun c => liftM ((ambient + challengeSpec oracleSig s).query (.inr c)))
  let verdict ← simulateQ
    (⟨fun q => liftM ((ambient + challengeSpec oracleSig s).query (.inl q))⟩ :
      QueryImpl ambient (OracleComp (ambient + challengeSpec oracleSig s)))
    (V.decideOnAccept claim tr)
  pure ⟨tr, out, verdict⟩

/-- On an accepted claim, `OracleVerifier.runOnAccept` is the run from that claim. -/
theorem OracleVerifier.runOnAccept_some (V : OracleVerifier ambient s S T inputs outputs)
    (c : S × inputs.Data) (prover : Prover oracleSig ambient s Out) :
    V.runOnAccept (some c) prover = V.run c.1 c.2 prover := by
  rw [OracleVerifier.run_eq_decideWith, OracleVerifier.runOnAccept]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  simp only [OracleVerifier.decideOnAccept, OracleVerifier.decideOn, OracleVerifier.outputOn,
    simulateQ_map, bind_map_left]

end onAccept

/-! ## Appending oracle reductions -/

section oracleReduction

variable {ι : Type} {ambient : OracleSpec ι} {inputs : OracleBundle}
  {s₁ : OracleProtocol} {s₂ : Path s₁ → OracleProtocol}
  {S : Type} {W : S × inputs.Data → Type} {T : Path s₁ → Type}
  {middle : Path s₁ → OracleBundle}
  {W₂ : (p : Path s₁) → T p × (middle p).Data → Type}
  {U : (p : Path s₁) → Path (s₂ p) → Type}
  {outputs : (p : Path s₁) → Path (s₂ p) → OracleBundle}
  {Out : (p : Path s₁) → Transcript oracleSig (s₂ p) → Type}

/-- Sequential composition of oracle reductions. The prefix reduction `R₁` ends with its prover
handing over an intermediate claim `c`, a statement with its oracle data, and a witness for it.
At the prefix path `p`, the suffix reduction `R₂ p` continues from that claim and witness.

The verifier is `OracleVerifier.append` with the output-map certificate `compatible`. The prover
is `Prover.append` of the prefix prover and the suffix prover `(R₂ p).prover c.1 c.2 w`, with its
output cast into `splitOut Out`. -/
def OracleReduction.append
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier) :
    OracleReduction ambient (s₁.append s₂) S inputs W (splitFamily U)
      (OracleVerifier.splitOutputs outputs) (splitOut Out) where
  prover stmt data w := Prover.append (R₁.prover stmt data w) fun tr mid =>
    pure (Strategy.mapOutput (fun tail => splitOut.ofAppend Out tr tail)
      ((R₂ (Transcript.path tr)).prover mid.1.1 mid.1.2 mid.2))
  verifier := R₁.verifier.append (fun p => (R₂ p).verifier) compatible

/-- Sequential composition of oracle proofs: the prefix oracle reduction hands over an
intermediate claim and witness, and the suffix is an oracle proof. -/
abbrev OracleProof.append
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) → OracleProof ambient (s₂ p) (T p) (middle p) (W₂ p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier) :
    OracleProof ambient (s₁.append s₂) S inputs W :=
  OracleReduction.append R₁ R₂ compatible

/-- The prefix decision on `tr₁` followed, after acceptance, by the suffix decision on `tr₂`
from the prefix output data. -/
def OracleVerifier.appendDecideOn
    (V₁ : OracleVerifier ambient s₁ S T inputs middle)
    (V₂ : (p : Path s₁) → OracleVerifier ambient (s₂ p) (T p) (U p) (middle p) (outputs p))
    (stmt : S) (data : inputs.Data)
    (tr₁ : Transcript oracleSig s₁) (tr₂ : Transcript oracleSig (s₂ tr₁.path)) :
    OracleComp ambient (Option (U tr₁.path tr₂.path)) :=
  V₁.decideOn stmt data tr₁ >>= fun
    | none => pure none
    | some mid => (V₂ tr₁.path).decideOn mid (V₁.outputOn stmt data tr₁) tr₂

/-- On an appended transcript, the composed oracle decision is the prefix decision followed,
after acceptance, by the suffix decision from the prefix output data. The suffix output is
transported to the split path. -/
theorem OracleVerifier.append_decideOn_append
    (V₁ : OracleVerifier ambient s₁ S T inputs middle)
    (V₂ : (p : Path s₁) → OracleVerifier ambient (s₂ p) (T p) (U p) (middle p) (outputs p))
    (compatible : OracleVerifier.OutputCompatibility V₁ V₂) (stmt : S) (data : inputs.Data)
    (tr₁ : Transcript oracleSig s₁) (tr₂ : Transcript oracleSig (s₂ tr₁.path)) :
    (V₁.append V₂ compatible).decideOn stmt data (Transcript.append s₁ s₂ tr₁ tr₂) =
      Option.map (sigmaCast U (Transcript.paths_eq_split_append tr₁ tr₂)) <$>
        OracleVerifier.appendDecideOn V₁ V₂ stmt data tr₁ tr₂ := by
  have key : ∀ {x y : (p : Path s₁) × Path (s₂ p)} (h : x = y)
      (a : OracleComp ambient (Option (U y.1 y.2)))
      (b : OracleComp ambient (Option (U x.1 x.2))), HEq a b →
      a = Option.map (sigmaCast U h) <$> b := by
    intro x y h a b hab
    subst h
    cases hab
    have hid : Option.map (sigmaCast U (rfl : x = x)) = id := funext fun v => by cases v <;> rfl
    rw [hid, LawfulFunctor.id_map]
  exact key _ _ _ (OracleVerifier.append_decideOn V₁ V₂ compatible stmt data tr₁ tr₂)

/-- A run of an appended oracle reduction is the prefix interaction, the suffix interaction
against the handed-over suffix prover, the prefix decision, and the suffix decision after
acceptance. The output data is the composed verifier's output data on the whole transcript. -/
theorem OracleReduction.append_runOutcome
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (stmt : S) (data : inputs.Data) (w : W (stmt, data)) :
    let full := ambient + challengeSpec oracleSig (s₁.append s₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode oracleSig (s₁.append s₂)) →
        OracleComp full (challengeSpec oracleSig (s₁.append s₂) c) :=
      fun c => liftM (full.query (.inr c))
    (R₁.append R₂ compatible).runOutcome stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run s₁ (Prover.simulate toFull (R₁.prover stmt data w))
        (sampler oracleSig s₁ (prefixDraw oracleSig s₁ s₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Prover.simulate toFull
          ((R₂ (Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleSig _ (suffixDraw oracleSig s₁ s₂ draw (Transcript.path o.1)))
      let v ← simulateQ toFull (OracleVerifier.appendDecideOn R₁.verifier
        (fun p => (R₂ p).verifier) stmt data o.1 r.1)
      pure ⟨Transcript.append s₁ s₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
        v.map fun u => (sigmaCast U (Transcript.paths_eq_split_append o.1 r.1) u,
          (R₁.verifier.append (fun p => (R₂ p).verifier) compatible).outputOn stmt data
            (Transcript.append s₁ s₂ o.1 r.1))⟩) := by
  intro full toFull draw
  simp only [OracleReduction.runOutcome, OracleVerifier.run_eq_decideWith, OracleReduction.append]
  rw [sampler_append_eq]
  rw [Prover.simulate_append]
  rw [run_appendSampler, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with ⟨tr₁, mid, ⟨⟩⟩
  simp only [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  rw [Prover.simulate_mapOutput]
  conv_lhs => rw [← Strategy.mapOutput_id (sampler oracleSig _ _), run_mapOutput_mapOutput]
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr₂, out, ⟨⟩⟩
  dsimp only
  have hd := OracleVerifier.append_decideOn_append R₁.verifier (fun p => (R₂ p).verifier)
    compatible stmt data tr₁ tr₂
  simp only [OracleVerifier.decideOn] at hd
  rw [hd, simulateQ_map, map_eq_bind_pure_comp, bind_assoc]
  simp only [OracleVerifier.outputOn, Function.comp_apply, LawfulMonad.pure_bind, Option.map_map]
  rfl

/-- A run of an appended oracle reduction with the two decisions separated: the prefix
interaction, the suffix interaction, the prefix decision, and the suffix decision on the
accepted claim (`OracleVerifier.decideOnAccept`). The claim pairs the accepted intermediate
statement with the prefix output data. The output data of an accepted run is the suffix output
data, transported to the split path. This form does not mention the certificate `compatible`:
the certificate fixes the composed output data only off the accepted runs. -/
theorem OracleReduction.append_runOutcome_eq_onAccept
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (stmt : S) (data : inputs.Data) (w : W (stmt, data)) :
    let full := ambient + challengeSpec oracleSig (s₁.append s₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode oracleSig (s₁.append s₂)) →
        OracleComp full (challengeSpec oracleSig (s₁.append s₂) c) :=
      fun c => liftM (full.query (.inr c))
    (R₁.append R₂ compatible).runOutcome stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run s₁ (Prover.simulate toFull (R₁.prover stmt data w))
        (sampler oracleSig s₁ (prefixDraw oracleSig s₁ s₂ draw))
      let r ← Interaction.TwoParty.Lens.run _
        (Prover.simulate toFull
          ((R₂ (Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleSig _ (suffixDraw oracleSig s₁ s₂ draw (Transcript.path o.1)))
      let mid ← simulateQ toFull (R₁.verifier.decideOn stmt data o.1)
      let v ← simulateQ toFull ((R₂ (Transcript.path o.1)).verifier.decideOnAccept
        (mid.map fun t => (t, R₁.verifier.outputOn stmt data o.1)) r.1)
      pure ⟨Transcript.append s₁ s₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
        v.map (sigmaCast (fun p q => OracleVerifier.Output (U p) (outputs p) q)
          (Transcript.paths_eq_split_append o.1 r.1))⟩) := by
  intro full toFull draw
  rw [OracleReduction.append_runOutcome]
  refine bind_congr fun o => bind_congr fun r => ?_
  simp only [OracleVerifier.appendDecideOn, simulateQ_bind, bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun mid hmid => ?_
  cases mid with
  | none =>
    simp only [Option.map_none, OracleVerifier.decideOnAccept, simulateQ_pure,
      LawfulMonad.pure_bind]
  | some m =>
    have hm : some m ∈ support (R₁.verifier.decideOn stmt data o.1) :=
      support_simulateQ_subset _ _ hmid
    have hout := OracleVerifier.append_outputOn R₁.verifier (fun p => (R₂ p).verifier)
      compatible stmt data o.1 r.1 m hm
    simp only [Option.map_some, OracleVerifier.decideOnAccept, simulateQ_map, bind_map_left,
      Option.map_map]
    have hf : (fun u => (sigmaCast U (Transcript.paths_eq_split_append o.1 r.1) u,
        (R₁.verifier.append (fun p => (R₂ p).verifier) compatible).outputOn stmt data
          (Transcript.append s₁ s₂ o.1 r.1))) =
        sigmaCast (fun p q => OracleVerifier.Output (U p) (outputs p) q)
          (Transcript.paths_eq_split_append o.1 r.1) ∘ fun t =>
            (t, (R₂ (Transcript.path o.1)).verifier.outputOn m
              (R₁.verifier.outputOn stmt data o.1) r.1) := by
      funext u
      rw [Function.comp_apply, sigmaCast_prod (fun p q => U p q) (fun p q => (outputs p q).Data)]
      refine congrArg _ (eq_of_heq (hout.trans ?_))
      exact (sigmaCast_heq (fun p q => (outputs p q).Data)
        (Transcript.paths_eq_split_append o.1 r.1) _).symm
    rw [hf]

end oracleReduction

end Interactive
