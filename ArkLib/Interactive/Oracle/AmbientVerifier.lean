/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Oracle.ToPlain

/-!
# Oracle verifiers with an ambient oracle

An `OracleVerifier` queries the input oracles and the prover's oracle messages, and nothing else. A
plain `Verifier ambient` queries a shared oracle `ambient`, for example a random oracle, and reads
every message. A compiled protocol in which the prover commits to some oracle messages and sends
the others as oracles needs both at once: its verifier recomputes hashes and also queries oracle
messages. `AmbientOracleVerifier` is that verifier.

`AmbientOracleVerifier.verifyWith` answers the queries to the input oracles and the oracle messages
from given data and leaves the ambient queries. What remains is a computation over `ambient`, as in
a plain verifier. The theorems below describe each construction through `verifyWith`.

## Main definitions

* `AmbientOracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles`: an oracle
  verifier whose decision may also query `ambient`.
* `AmbientOracleVerifier.verifyWith`: the decision, with the queries to the input oracles and the
  oracle messages answered from data.
* `AmbientOracleVerifier.ofOracleVerifier`: an oracle verifier, which makes no ambient query.
* `AmbientOracleVerifier.ofVerifier`: a plain verifier, whose protocol has no oracle messages.
* `AmbientOracleVerifier.toPlain`: the plain verifier over `ambient` that reads the oracle messages
  from the transcript.
* `AmbientOracleVerifier.passThrough`: the same decision beside further input oracles, which become
  the output oracles.
* `AmbientOracleVerifier.append`: the verifier of an appended protocol.
* `AmbientOracleVerifier.keepInputs`: a verifier without output oracles, changed to output its
  input oracles, so that a later verifier can read them.
* `AmbientOracleVerifier.acceptMessage`: the verifier of one public message that accepts it.
* `AmbientOracleVerifier.toOracleVerifier`: an ambient oracle verifier for the empty ambient
  oracle, read as an oracle verifier.
* `OracleVerifier.appendUnitCompatibility`: the output compatibility of two oracle verifiers whose
  second verifier has no output oracles: there is nothing to compute.
* `ofViewMessages`: the full transcript with a given view and given oracle messages.
* `AmbientOracleReduction`: an honest prover that may query `ambient`, with such a verifier.
* `AmbientOracleReduction.runWith`: the run of the two against each other.

## Main statements

* `AmbientOracleVerifier.ofOracleVerifier_verifyWith`: an embedded oracle verifier decides as
  before, without an ambient query.
* `AmbientOracleVerifier.ofVerifier_verifyWith`: an embedded plain verifier decides as before, with
  the same ambient queries.
* `AmbientOracleVerifier.ofOracleVerifier_toPlain_verify`: `toPlain` of an embedded oracle verifier
  makes the same decision as `OracleVerifier.toPlain`.
* `AmbientOracleVerifier.passThrough_verifyWith`: the further input oracles do not change the
  decision.
* `AmbientOracleVerifier.append_verifyWith`: with its oracle queries answered, the appended decision
  is the first decision and, if that accepts, the second decision on the routed data.
* `AmbientOracleVerifier.toOracleVerifier_verifyWith`,
  `AmbientOracleVerifier.toOracleVerifier_verifyWith_eq`: the decision of the oracle verifier is the
  ambient decision with no ambient query left.
* `AmbientOracleVerifier.toOracleVerifier_append_verifyWith`: without an ambient oracle, the
  appended ambient verifier decides as the appended oracle verifier.
* `ofViewMessages_toView`: a full transcript is determined by its view and its oracle messages.

## Implementation notes

The ambient oracle is a parameter of a separate structure, not of `OracleVerifier`. The theory of
`OracleVerifier` uses that a decision with its oracle queries answered is a value
(`OracleVerifier.verifyWith`), which is false here: ambient queries remain.

The output map makes no ambient query, so output oracles stay functions of the oracle data.

`AmbientOracleVerifier.append` follows `OracleVerifier.append`. It reuses the routing maps
`OracleVerifier.prefixRoute` and `OracleVerifier.splitPathBundle`, which depend only on the view.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} (ambient : OracleSpec.{0, 0} ι)

/-! ### Oracle maps and oracle data beside an ambient oracle -/

/-- Answer each query to `Out` by the queries to `In` that the oracle map `m` prescribes, and
forward each ambient query unchanged. -/
def OracleMap.implWithAmbient {In Out : OracleBundle} (m : OracleMap In Out) :
    QueryImpl (ambient + Out.spec) (OracleComp (ambient + In.spec)) :=
  ⟨fun
    | .inl q => liftM ((ambient + In.spec).query (.inl q))
    | .inr q => liftCompRight (m.impl q)⟩

/-- Answer each query to the bundle `B` from `data`, and leave each ambient query as a query. -/
def OracleBundle.answerWithAmbient (B : OracleBundle) (data : B.Data) :
    QueryImpl (ambient + B.spec) (OracleComp ambient) :=
  QueryImpl.id' ambient + (B.answer data).liftTarget (OracleComp ambient)

variable {ambient}

/-- A computation that only queries `ambient` is unchanged when the queries to `B` are answered. -/
theorem OracleBundle.simulateQ_answerWithAmbient_liftCompLeft (B : OracleBundle) (data : B.Data)
    {α : Type} (oa : OracleComp ambient α) :
    simulateQ (B.answerWithAmbient ambient data) (liftCompLeft (extraSpec := B.spec) oa) = oa :=
  (QueryImpl.simulateQ_add_liftComp_left _ _ oa).trans (simulateQ_id' oa)

/-- A computation that only queries `B` becomes a value when the queries to `B` are answered. -/
theorem OracleBundle.simulateQ_answerWithAmbient_liftCompRight (B : OracleBundle) (data : B.Data)
    {α : Type} (oa : OracleComp B.spec α) :
    simulateQ (B.answerWithAmbient ambient data) (liftCompRight (extraSpec := ambient) oa) =
      pure (simulateQ (B.answer data) oa : Id α) :=
  (QueryImpl.simulateQ_add_liftComp_right _ _ oa).trans (simulateQ_liftTarget _ oa)

/-- Routing the queries of a computation through an oracle map `m` and answering them from `data`
is answering them from `m.f data`. -/
theorem OracleMap.simulateQ_implWithAmbient {In Out : OracleBundle} (m : OracleMap In Out)
    (data : In.Data) {α : Type} (oa : OracleComp (ambient + Out.spec) α) :
    simulateQ (In.answerWithAmbient ambient data) (simulateQ (m.implWithAmbient ambient) oa) =
      simulateQ (Out.answerWithAmbient ambient (m.f data)) oa := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply ?_ oa
  rintro (q | q)
  · exact simulateQ_spec_query _ _
  · exact (In.simulateQ_answerWithAmbient_liftCompRight data (m.impl q)).trans
      (congrArg pure (m.law data q))

/-! ### The verifier -/

variable (ambient) in
/-- An oracle verifier of the oracle protocol `protocol` that may also query the ambient oracle
`ambient`. After the interaction, its decision reads the input statement and the view of the run,
in which each oracle message is only a marker. It may query `ambient`, the input oracles and the
oracle messages on the view's path, and it rejects or outputs a statement. Its output oracles are
computed from the input oracles and the oracle messages. -/
structure AmbientOracleVerifier (protocol : OracleProtocolSpec) (StmtIn StmtOut : Type)
    (inputOracles outputOracles : OracleBundle) where
  /-- The decision on the input statement and the view, with queries to the ambient oracle, the
  input oracles and the oracle messages on the view's path. -/
  verify : StmtIn → (v : ViewTranscript protocol) →
    OptionT (OracleComp (ambient + (pathBundle inputOracles protocol v.path).spec)) StmtOut
  /-- The output oracles, as an oracle map from the input oracles and the oracle messages on the
  view's path. It makes no ambient query. -/
  outputMap : StmtIn → (v : ViewTranscript protocol) →
    OracleMap (pathBundle inputOracles protocol v.path) outputOracles

/-- Read the plain transcript from a view of a protocol without oracle messages. Such a view hides
nothing. -/
def ProtocolSpec.ofViewTranscript : (q : ProtocolSpec) → ViewTranscript q.toOracle → Transcript q
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, v⟩ => ⟨x, ofViewTranscript (next x) v⟩
  | .liftBind (.challenge _) next, ⟨c, v⟩ => ⟨c, ofViewTranscript (next ⟨⟩) v⟩

namespace AmbientOracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
  {inputOracles outputOracles : OracleBundle}

/-- The decision with its queries to the input oracles and the oracle messages answered from
`data`. Its ambient queries remain. -/
def verifyWith
    (V : AmbientOracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (v : ViewTranscript protocol)
    (data : (pathBundle inputOracles protocol v.path).Data) :
    OptionT (OracleComp ambient) StmtOut :=
  OptionT.mk (simulateQ ((pathBundle inputOracles protocol v.path).answerWithAmbient ambient data)
    (V.verify stmt v).run)

/-- An oracle verifier as an oracle verifier beside `ambient`. It makes no ambient query. -/
def ofOracleVerifier (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) :
    AmbientOracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles where
  verify stmt v := OptionT.mk (liftCompRight (V.verify stmt v).run)
  outputMap := V.outputMap

/-- With its oracle queries answered, an embedded oracle verifier returns the value that the oracle
verifier decides on the same data. -/
theorem ofOracleVerifier_verifyWith
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (v : ViewTranscript protocol)
    (data : (pathBundle inputOracles protocol v.path).Data) :
    (ofOracleVerifier (ambient := ambient) V).verifyWith stmt v data =
      OptionT.mk (pure (V.verifyWith stmt v data)) :=
  congrArg OptionT.mk (OracleBundle.simulateQ_answerWithAmbient_liftCompRight _ data _)

/-- A plain verifier of `q` as a verifier of the same protocol without oracle messages. It queries
only `ambient`. It may run beside any input oracles, which it never queries, and it has no output
oracles. -/
def ofVerifier {q : ProtocolSpec} (V : Verifier ambient q StmtIn StmtOut) :
    AmbientOracleVerifier ambient q.toOracle StmtIn StmtOut inputOracles OracleBundle.empty where
  verify stmt v := OptionT.mk (liftCompLeft (V.verify stmt (q.ofViewTranscript v)).run)
  outputMap _ _ := OracleMap.toEmpty _

/-- An embedded plain verifier makes the decision of the plain verifier on the transcript that the
view contains, with the same ambient queries. -/
theorem ofVerifier_verifyWith {q : ProtocolSpec} (V : Verifier ambient q StmtIn StmtOut)
    (stmt : StmtIn) (v : ViewTranscript q.toOracle)
    (data : (pathBundle inputOracles q.toOracle v.path).Data) :
    (ofVerifier (inputOracles := inputOracles) V).verifyWith stmt v data =
      V.verify stmt (q.ofViewTranscript v) :=
  OracleBundle.simulateQ_answerWithAmbient_liftCompLeft _ data _

/-- The plain verifier over `ambient` that makes the decision of `V`. Its input is a statement with
the data of the input oracles, and it reads the full transcript, oracle messages included. It
answers the queries to the input oracles and the oracle messages itself and makes the ambient
queries of `V`. An accepted decision outputs the output statement with the data of the output
oracles. -/
def toPlain
    (V : AmbientOracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) :
    Verifier ambient protocol.toPlain (StmtIn × inputOracles.Data)
      (OracleVerifier.Output StmtOut outputOracles) where
  verify stmt tr :=
    let full := protocol.ofPlainTranscript tr
    (fun out => (out, (V.outputMap stmt.1 (toView protocol full)).f
      (stmt.2, viewMessages protocol full))) <$>
        V.verifyWith stmt.1 (toView protocol full) (stmt.2, viewMessages protocol full)

/-- The plain verifier of an embedded oracle verifier makes the decision of
`OracleVerifier.toPlain`, without an ambient query. -/
theorem ofOracleVerifier_toPlain_verify
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript protocol.toPlain) :
    ((ofOracleVerifier (ambient := ambient) V).toPlain.verify stmt tr).run =
      pure (V.decisionOn stmt (protocol.ofPlainTranscript tr)) := by
  simp only [toPlain, ofOracleVerifier_verifyWith, OptionT.run_map, OptionT.run_mk]
  rfl

/-- The decision of `V` beside further input oracles `others`, which it never queries and returns
unchanged as its output oracles. The output oracles of `V` are dropped. Appending a verifier after
`V.passThrough others` lets that verifier query `others`. -/
def passThrough
    (V : AmbientOracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (others : OracleBundle) :
    AmbientOracleVerifier ambient protocol StmtIn StmtOut (inputOracles.sum others) others where
  verify stmt v := OptionT.mk (simulateQ
    (((OracleMap.fst inputOracles others).par
      (OracleMap.id (oracleMessageBundle protocol v.path))).implWithAmbient ambient)
    (V.verify stmt v).run)
  outputMap _ _ := (OracleMap.snd inputOracles others).comp (OracleMap.fst _ _)

/-- The further input oracles of `V.passThrough others` do not change the decision of `V`. -/
theorem passThrough_verifyWith
    (V : AmbientOracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (others : OracleBundle)
    (stmt : StmtIn) (v : ViewTranscript protocol)
    (data : (pathBundle (inputOracles.sum others) protocol v.path).Data) :
    (V.passThrough others).verifyWith stmt v data = V.verifyWith stmt v (data.1.1, data.2) :=
  congrArg OptionT.mk (OracleMap.simulateQ_implWithAmbient _ data _)

/-! ### Appending verifiers -/

variable {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {StmtMid : Type} {middleOracles : OracleBundle}

/-- Answer the oracle queries of the second decision from the oracles of the appended protocol. Its
input oracles are the output oracles of `V₁` on the first part of the view, and its messages are the
oracle messages of the second part. -/
def suffixRoute
    (V₁ : AmbientOracleVerifier ambient protocol₁ StmtIn StmtMid inputOracles middleOracles)
    (stmt : StmtIn) (v : ViewTranscript (protocol₁.append protocol₂)) :
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) v.path)
      (pathBundle middleOracles _ (Generic.Transcript.split protocol₁ protocol₂ v).2.path) :=
  ((V₁.outputMap stmt (Generic.Transcript.split protocol₁ protocol₂ v).1).par
    (OracleMap.id
      (oracleMessageBundle _ (Generic.Transcript.split protocol₁ protocol₂ v).2.path))).comp
      (OracleVerifier.splitPathBundle (inputOracles := inputOracles) v)

/-- An output map for the appended verifier, together with a proof that it agrees with the output
map of the second verifier.

An output map sees only the statement and the view. The output map of the second verifier also needs
the intermediate statement, which the first decision computes from the answers to its queries. So
the composed map must agree with it at every intermediate statement that the first decision can
accept with, for some answers of the ambient oracle. -/
structure OutputCompatibility
    (V₁ : AmbientOracleVerifier ambient protocol₁ StmtIn StmtMid inputOracles middleOracles)
    (V₂ : (path : Path protocol₁) → AmbientOracleVerifier ambient (protocol₂ path) StmtMid StmtOut
      middleOracles outputOracles) where
  /-- The output map of the appended verifier, which sees only the statement and the view. -/
  outputMap : StmtIn → (v : ViewTranscript (protocol₁.append protocol₂)) →
    OracleMap (pathBundle inputOracles (protocol₁.append protocol₂) v.path) outputOracles
  /-- At every intermediate statement that the first decision can accept with, the output map agrees
  with the output map of the second verifier on the routed data. -/
  agrees : ∀ stmt v data mid,
    some mid ∈ support (V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data)).run →
    (outputMap stmt v).f data =
      ((V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).outputMap mid
        (Generic.Transcript.split protocol₁ protocol₂ v).2).f ((suffixRoute V₁ stmt v).f data)

/-- The output compatibility of verifiers without output oracles: there is nothing to compute. -/
def OutputCompatibility.ofEmpty
    (V₁ : AmbientOracleVerifier ambient protocol₁ StmtIn StmtMid inputOracles middleOracles)
    (V₂ : (path : Path protocol₁) → AmbientOracleVerifier ambient (protocol₂ path) StmtMid StmtOut
      middleOracles OracleBundle.empty) :
    OutputCompatibility V₁ V₂ where
  outputMap _ _ := OracleMap.toEmpty _
  agrees _ _ _ _ _ := rfl

/-- The verifier of `protocol₁.append protocol₂`. It splits the view, runs the decision of `V₁` on
the first part and, if `V₁` accepts with an intermediate statement, runs the decision of `V₂` at
the path of the first part on the second part. The input oracles of `V₂` are the output oracles of
`V₁`. If `V₁` rejects, no query of `V₂` is made. -/
def append
    (V₁ : AmbientOracleVerifier ambient protocol₁ StmtIn StmtMid inputOracles middleOracles)
    (V₂ : (path : Path protocol₁) → AmbientOracleVerifier ambient (protocol₂ path) StmtMid StmtOut
      middleOracles outputOracles)
    (compatible : OutputCompatibility V₁ V₂) :
    AmbientOracleVerifier ambient (protocol₁.append protocol₂) StmtIn StmtOut inputOracles
      outputOracles where
  verify stmt v := OptionT.mk do
    let views := Generic.Transcript.split protocol₁ protocol₂ v
    let mid ← simulateQ
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).implWithAmbient ambient)
      (V₁.verify stmt views.1).run
    match mid with
    | none => pure none
    | some mid =>
      simulateQ ((suffixRoute V₁ stmt v).implWithAmbient ambient)
        ((V₂ views.1.path).verify mid views.2).run
  outputMap := compatible.outputMap

/-- With its oracle queries answered from `data`, the decision of the appended verifier is the
decision of `V₁` on the data of the first part followed, on acceptance, by the decision of `V₂` on
the routed data. -/
theorem append_verifyWith
    (V₁ : AmbientOracleVerifier ambient protocol₁ StmtIn StmtMid inputOracles middleOracles)
    (V₂ : (path : Path protocol₁) → AmbientOracleVerifier ambient (protocol₂ path) StmtMid StmtOut
      middleOracles outputOracles)
    (compatible : OutputCompatibility V₁ V₂) (stmt : StmtIn)
    (v : ViewTranscript (protocol₁.append protocol₂))
    (data : (pathBundle inputOracles (protocol₁.append protocol₂) v.path).Data) :
    (V₁.append V₂ compatible).verifyWith stmt v data = (do
      let mid ← V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
        ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data)
      (V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).verifyWith mid
        (Generic.Transcript.split protocol₁ protocol₂ v).2 ((suffixRoute V₁ stmt v).f data)) := by
  refine OptionT.ext ?_
  simp only [verifyWith, append, OptionT.run_mk, simulateQ_bind, OptionT.run_bind, Option.elimM]
  refine congrArg₂ (· >>= ·) (OracleMap.simulateQ_implWithAmbient _ data _) (funext fun mid => ?_)
  rcases mid with _ | mid
  · rfl
  · exact OracleMap.simulateQ_implWithAmbient (suffixRoute V₁ stmt v) data _

end AmbientOracleVerifier

/-! ### Verifiers that keep their input oracles -/

namespace AmbientOracleVerifier

variable {q : OracleProtocolSpec} {S T : Type} {In : OracleBundle}

/-- The verifier `V`, which has no output oracles, changed to output its input oracles. Its
decision is that of `V`. A verifier appended after it reads the same input oracles as `V`. -/
def keepInputs (V : AmbientOracleVerifier ambient q S T In OracleBundle.empty) :
    AmbientOracleVerifier ambient q S T In In where
  verify := V.verify
  outputMap _ v := OracleMap.fst In (oracleMessageBundle q v.path)

/-- Keeping the input oracles does not change the decision. -/
theorem keepInputs_verifyWith (V : AmbientOracleVerifier ambient q S T In OracleBundle.empty)
    (stmt : S) (v : ViewTranscript q) (data : (pathBundle In q v.path).Data) :
    V.keepInputs.verifyWith stmt v data = V.verifyWith stmt v data :=
  rfl

variable (ambient) in
/-- The verifier of a protocol with one public message of type `A`: it accepts every message. -/
def acceptMessage (A : Type) (In : OracleBundle) :
    AmbientOracleVerifier ambient (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)
      PUnit PUnit In OracleBundle.empty where
  verify _ _ := pure ⟨⟩
  outputMap _ _ := OracleMap.toEmpty _

/-- The verifier `acceptMessage` accepts. -/
theorem acceptMessage_verifyWith (A : Type) (stmt : PUnit)
    (v : ViewTranscript (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done))
    (data : (pathBundle In (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)
      v.path).Data) :
    (acceptMessage ambient A In).verifyWith stmt v data = pure ⟨⟩ :=
  congrArg OptionT.mk (simulateQ_pure _ _)

end AmbientOracleVerifier

/-! ### Ambient verifiers without an ambient oracle -/

namespace AmbientOracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}

/-- An ambient oracle verifier for the empty ambient oracle, read as an oracle verifier. It has no
ambient query to make. -/
def toOracleVerifier (V : AmbientOracleVerifier []ₒ protocol S T In Out) :
    OracleVerifier protocol S T In Out where
  verify stmt v := OptionT.mk (simulateQ
    (QueryImpl.empty (m := OracleComp (pathBundle In protocol v.path).spec) +
      QueryImpl.id' (pathBundle In protocol v.path).spec) (V.verify stmt v).run)
  outputMap := V.outputMap

/-- The decision of `V.toOracleVerifier` on given oracle data is the decision of `V` on the same
data, in which no ambient query remains. -/
theorem toOracleVerifier_verifyWith (V : AmbientOracleVerifier []ₒ protocol S T In Out) (stmt : S)
    (v : ViewTranscript protocol) (data : (pathBundle In protocol v.path).Data) :
    V.toOracleVerifier.verifyWith stmt v data =
      (simulateQ QueryImpl.empty (V.verifyWith stmt v data).run : Id (Option T)) := by
  unfold OracleVerifier.verifyWith toOracleVerifier verifyWith
  rw [OptionT.run_mk, OptionT.run_mk,
    QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data),
    QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data)]
  · rintro (q | q)
    · exact q.elim
    · simp [OracleBundle.answerWithAmbient]
      rfl
  · rintro (q | q)
    · exact q.elim
    · simp

/-- Without an ambient oracle, the decision of `V.toOracleVerifier` on given data runs the decision
of `V` with each query to the input oracles and the oracle messages answered from the data. -/
theorem toOracleVerifier_verifyWith_eq (V : AmbientOracleVerifier []ₒ protocol S T In Out)
    (stmt : S) (v : ViewTranscript protocol) (data : (pathBundle In protocol v.path).Data) :
    V.toOracleVerifier.verifyWith stmt v data =
      (simulateQ (QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data)
        (V.verify stmt v).run : Id (Option T)) := by
  rw [toOracleVerifier_verifyWith]
  unfold verifyWith
  rw [OptionT.run_mk, QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data)]
  rintro (q | q)
  · exact q.elim
  · simp [OracleBundle.answerWithAmbient]
    rfl

end AmbientOracleVerifier

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}
  {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {M : Type} {Mid : OracleBundle}

/-- The output compatibility of two oracle verifiers whose second verifier has no output oracles:
there is nothing to compute. -/
def appendUnitCompatibility (V₁ : OracleVerifier protocol₁ S M In Mid)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) M T Mid OracleBundle.empty) :
    OutputCompatibility V₁ V₂ where
  outputMap _ _ := OracleMap.toEmpty _
  agrees _ _ _ _ _ := rfl

end OracleVerifier

namespace AmbientOracleVerifier

variable {S T M : Type} {In Mid Out : OracleBundle}
  {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}

/-- Without an ambient oracle, the appended ambient verifier, read as an oracle verifier, makes the
decision of the appended oracle verifier. -/
theorem toOracleVerifier_append_verifyWith
    (V₁ : AmbientOracleVerifier []ₒ protocol₁ S M In Mid)
    (V₂ : (path : Path protocol₁) →
      AmbientOracleVerifier []ₒ (protocol₂ path) M T Mid OracleBundle.empty)
    (stmt : S) (v : ViewTranscript (protocol₁.append protocol₂))
    (data : (pathBundle In (protocol₁.append protocol₂) v.path).Data) :
    (V₁.append V₂ (.ofEmpty V₁ V₂)).toOracleVerifier.verifyWith stmt v data =
      (V₁.toOracleVerifier.append (fun path => (V₂ path).toOracleVerifier)
        (OracleVerifier.appendUnitCompatibility _ _)).verifyWith stmt v data := by
  rw [OracleVerifier.append_verifyWith, toOracleVerifier_verifyWith, append_verifyWith,
    toOracleVerifier_verifyWith]
  simp only [OptionT.run_bind, Option.elimM, simulateQ_bind, toOracleVerifier_verifyWith]
  generalize (simulateQ (r := Id) QueryImpl.empty
    (V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
      ((OracleVerifier.prefixRoute (inputOracles := In) v).f data)).run : Option M) = result
  rcases result with _ | mid
  · rfl
  · rfl

end AmbientOracleVerifier

/-! ### Transcripts from views and oracle messages -/

/-- The full transcript with the view `v` and the oracle messages `messages` on its path. -/
def ofViewMessages : (q : OracleProtocolSpec) → (v : ViewTranscript q) →
    (oracleMessageBundle q v.path).Data → OracleTranscript q
  | .pure _, _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, v⟩, messages => ⟨x, ofViewMessages (next x) v messages⟩
  | .liftBind (.challenge _) next, ⟨c, v⟩, messages => ⟨c, ofViewMessages (next ()) v messages⟩
  | .liftBind (.oracle _ _) next, ⟨_, v⟩, messages =>
    ⟨messages.1, ofViewMessages (next ()) v messages.2⟩

/-- A full transcript is determined by its view and its oracle messages. -/
theorem ofViewMessages_toView : (q : OracleProtocolSpec) → (tr : OracleTranscript q) →
    ofViewMessages q (toView q tr) (viewMessages q tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
    congrArg (fun rest => (⟨x, rest⟩ : OracleTranscript (.liftBind (.message _) next)))
      (ofViewMessages_toView (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
    congrArg (fun rest => (⟨c, rest⟩ : OracleTranscript (.liftBind (.challenge _) next)))
      (ofViewMessages_toView (next ()) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
    congrArg (fun rest => (⟨x, rest⟩ : OracleTranscript (.liftBind (.oracle _ _) next)))
      (ofViewMessages_toView (next ()) tr)

/-! ### Reductions -/

/-- An honest oracle reduction beside an ambient oracle: an honest prover with private coins that
may query `ambient`, and an `AmbientOracleVerifier`. It is the counterpart of `OracleReduction`,
whose parties make no ambient query. -/
structure AmbientOracleReduction {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (protocol : OracleProtocolSpec) (StmtIn : Type) (inputOracles : OracleBundle) (WitIn : Type)
    (StmtOut : Type) (outputOracles : OracleBundle) (WitOut : Type) where
  /-- The honest prover. It reads the input statement, the data of the input oracles and the
  witness, and it outputs a statement, the data of the output oracles and a witness. -/
  prover : StmtIn → inputOracles.Data → WitIn →
    OracleProverStrategy (unifSpec + ambient) protocol
      (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
  /-- The verifier. -/
  verifier : AmbientOracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles

/-- Run the honest prover against the verifier, with the challenges drawn by `draw` from private
coins. The result contains the full transcript, the output of the prover and the verdict, where
`none` is a rejection. The verifier decides after the interaction. The ambient queries of both
parties remain as queries. -/
def AmbientOracleReduction.runWith {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : OracleProtocolSpec} {StmtIn WitIn StmtOut WitOut : Type}
    {inputOracles outputOracles : OracleBundle}
    (R : AmbientOracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles
      WitOut)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (stmt : StmtIn) (data : inputOracles.Data) (wit : WitIn) :
    OracleComp (unifSpec + ambient)
      (Outcome oracleRoles protocol (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
        (OracleVerifier.Output StmtOut outputOracles)) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol (R.prover stmt data wit)
    (sampler oracleRoles protocol fun c => liftCompLeft (draw c))
  let v := toView protocol tr
  let oracles := (data, viewMessages protocol tr)
  let verdict ← liftCompRight (R.verifier.verifyWith stmt v oracles).run
  return ⟨tr, out, verdict.map fun t => (t, (R.verifier.outputMap stmt v).f oracles)⟩

end Interactive
