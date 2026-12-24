/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Legacy.Verifier
public import ArkLib.Interactive.Oracle.Verifier

/-!
# Legacy oracle reductions on oracle trees

A legacy oracle reduction runs on the oracle tree of its protocol, where each prover message is
an oracle payload with its legacy query interface. This file embeds its two parties.

* The oracle prover is a legacy prover, embedded slot for slot as in `Legacy.Prover`.
* The oracle verifier's sampler draws legacy challenges, as for plain verifiers.
* The decision reads the challenges off the verifier's view and runs legacy `verify`. Its
  queries to input statement oracles and to prover messages become queries to the oracle family
  of the completed path. An oracle verifier of the interaction layer has no shared oracles, so
  `embedOracleVerifier` takes a legacy verifier over the empty spec `[]ₒ`.
* The output map has the legacy materialization as its data map `f`. Its query implementation is
  legacy `simulateOutputQuery`, which covers both legacy output representations. Its agreement
  equation is legacy `simulateOutputQuery_eq`.

Legacy `simulateOutputQuery` of a verifier over `[]ₒ` is typed with access to the empty spec,
which has no queries. `dropAmbient` removes that summand, so the output query implementation of
the interaction layer queries only the input and path oracles.
-/

@[expose] public section

namespace Interactive.Legacy
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec

/-! ### Removing the empty shared-oracle spec -/

section DropAmbient

variable {κ : Type} {spec : OracleSpec κ}

/-- Answer the queries of a program over `[]ₒ + spec`, all of which are queries of `spec`. -/
def dropAmbient : QueryImpl (emptySpec0 + spec) (OracleComp spec) :=
  QueryImpl.add ⟨fun t => PEmpty.elim t⟩ (QueryImpl.id' spec)

/-- If a computation simulates to `pure x` while its `[]ₒ` summand is passed through, then
removing that summand leaves the value `x`. -/
theorem simulateQ_dropAmbient_of_eq_pure (g : QueryImpl spec Id) {α : Type}
    (oa : OracleComp (emptySpec0 + spec) α) (x : α)
    (h : simulateQ (QueryImpl.addLift (QueryImpl.id emptySpec0) g :
      QueryImpl (emptySpec0 + spec) (OracleComp emptySpec0)) oa = pure x) :
    simulateQ g (simulateQ dropAmbient oa) = x := by
  let fallback : QueryImpl emptySpec0 Id := ⟨fun t => PEmpty.elim t⟩
  have routed : QueryImpl.compose g dropAmbient =
      QueryImpl.compose fallback (QueryImpl.addLift (QueryImpl.id emptySpec0) g) := by
    ext t : 1
    rcases t with t | t
    · exact PEmpty.elim t
    · simp [QueryImpl.compose, dropAmbient, QueryImpl.addLift_def, QueryImpl.add, fallback]
      rfl
  rw [← QueryImpl.simulateQ_compose, routed, QueryImpl.simulateQ_compose, h]
  rfl

/-- The empty spec `[]ₒ` has no queries, so every answer type is vacuously inhabited. -/
instance emptySpec_range_inhabited (t : emptySpec0.Domain) : Inhabited (emptySpec0.Range t) :=
  PEmpty.elim t

/-- The value of a program over the empty spec `[]ₒ`, which makes no query. -/
abbrev emptyValue {α : Type} (oa : OracleComp emptySpec0 α) : α :=
  simulateQ (QueryImpl.empty : QueryImpl emptySpec0 Id) oa

/-- A program over the empty spec `[]ₒ` returns its value. -/
theorem eq_pure_emptyValue {α : Type} (oa : OracleComp emptySpec0 α) :
    oa = pure (emptyValue oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t _ _ => exact PEmpty.elim t

/-- Every implementation of the empty spec `[]ₒ` runs a program as its value. -/
theorem simulateQ_emptySpec0 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl emptySpec0 m) {α : Type} (oa : OracleComp emptySpec0 α) :
    simulateQ impl oa = pure (emptyValue oa) := by
  conv_lhs => rw [eq_pure_emptyValue oa]
  exact simulateQ_pure _ _

/-- Lifting a program over the empty spec `[]ₒ` into any spec returns its value. -/
theorem liftComp_emptySpec0 {κ : Type} (spec : OracleSpec.{0, 0} κ)
    [MonadLiftT (OracleQuery emptySpec0) (OracleQuery spec)] {α : Type}
    (oa : OracleComp emptySpec0 α) :
    liftComp oa spec = pure (emptyValue oa) := by
  rw [liftComp_def]
  exact simulateQ_emptySpec0 (m := OracleComp spec) _ oa

/-- The value of a mapped program over the empty spec `[]ₒ` is the mapped value. -/
theorem emptyValue_map {α β : Type} (f : α → β) (oa : OracleComp emptySpec0 α) :
    emptyValue (f <$> oa) = f (emptyValue oa) := by
  simp only [emptyValue, simulateQ_map]
  rfl

end DropAmbient

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n} [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]

/-! ### The oracle prover and sampler -/

/-- A receiver node of the oracle tree is a challenge round. -/
theorem oracle_dir_eq_of_owner {j : Fin n} : {d : Direction} → {hd : pSpec.dir j = d} →
    owner oracleRoles (oraclePos pSpec j d hd) = .receiver → d = .V_to_P
  | .P_to_V, _, h => nomatch h
  | .V_to_P, _, _ => rfl

/-- A challenge round's node in the oracle tree belongs to the receiver. -/
theorem oracle_owner_of_dir {j : Fin n} : {d : Direction} → {hd : pSpec.dir j = d} →
    d = .V_to_P → owner oracleRoles (oraclePos pSpec j d hd) = .receiver
  | .V_to_P, _, _ => rfl

/-- The oracle tree as a layout. -/
abbrev oracleLayout (pSpec : _root_.ProtocolSpec n) [∀ i, OracleInterface (pSpec.Message i)] :
    Layout pSpec where
  P := OraclePoly
  l := oracleRoles
  pos := oracleRound pSpec
  move j := oracleMoveEquiv pSpec j _ rfl
  owner_iff _ := ⟨oracle_dir_eq_of_owner, oracle_owner_of_dir⟩

/-- The legacy challenge index of a challenge node in the oracle tree from round `k`. -/
abbrev oracleChallengeRound : (k m : ℕ) → (h : k + m = n) →
    ChallengeNode oracleRoles (oracleSuffix pSpec k m h) → pSpec.ChallengeIdx :=
  (oracleLayout pSpec).challengeRound

/-- The move at a challenge node of the oracle tree is the legacy challenge of its round. -/
abbrev oracleChallengeMove : (k m : ℕ) → (h : k + m = n) →
    (c : ChallengeNode oracleRoles (oracleSuffix pSpec k m h)) →
    challengeSpec oracleRoles (oracleSuffix pSpec k m h) c ≃
      pSpec.Challenge (oracleChallengeRound k m h c) :=
  (oracleLayout pSpec).challengeMove

/-- Draw at a challenge node of the oracle tree from a source of legacy challenges. -/
abbrev oracleLegacyDraw {M : Type → Type} [Functor M]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) (k m : ℕ) (h : k + m = n)
    (c : ChallengeNode oracleRoles (oracleSuffix pSpec k m h)) :
    M (challengeSpec oracleRoles (oracleSuffix pSpec k m h) c) :=
  (oracleLayout pSpec).draw src k m h c

/-- The public-coin sampler of the oracle tree, drawing each challenge from `src`. -/
abbrev oracleLegacySampler {M : Type → Type} [Monad M] (pSpec : _root_.ProtocolSpec n)
    [∀ i, OracleInterface (pSpec.Message i)]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) :
    Counterpart oracleRoles M (oracleProtocol pSpec) (fun _ => PUnit) :=
  sampler oracleRoles (oracleProtocol pSpec) (oracleLegacyDraw src 0 n (Nat.zero_add n))

section Prover

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn WitIn StmtOut WitOut : Type}

/-- The prover's node slot at round `j` of the oracle tree, for direction `d`. -/
def oracleRoundSlot (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n) :
    (d : Direction) → (hd : pSpec.dir j = d) → P.PrvState j.castSucc →
    OracleComp oSpec (Choice .focal (owner oracleRoles (oraclePos pSpec j d hd))
      (Move oracleRoles (oraclePos pSpec j d hd)) (fun _ => P.PrvState j.succ))
  | .P_to_V, hd, st => (fun r => ⟨r.1, r.2⟩) <$> P.sendMessage ⟨j, hd⟩ st
  | .V_to_P, hd, st => P.receiveChallenge ⟨j, hd⟩ st

/-- The embedded prover on the oracle tree from round `k`. -/
def embedOracleFrom (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    (k m : ℕ) → (h : k + m = n) → P.PrvState ⟨k, by omega⟩ →
    Interactive.OracleProverStrategy oSpec (oracleSuffix pSpec k m h) (fun _ => StmtOut × WitOut)
  | k, 0, h, st => P.output (cast (congrArg P.PrvState (Fin.ext h)) st)
  | k, m + 1, h, st =>
    Choice.map .focal _ (fun _ st' => embedOracleFrom P (k + 1) m (by omega) st') <$>
      oracleRoundSlot P ⟨k, by omega⟩ (pSpec.dir ⟨k, by omega⟩) rfl st

end Prover

/-! ### The verifier's view -/

/-- The verifier's per-round view: the challenge, or a marker for an oracle payload. -/
abbrev viewSpec (pSpec : _root_.ProtocolSpec n) [∀ i, OracleInterface (pSpec.Message i)] :
    _root_.ProtocolSpec n :=
  ⟨pSpec.dir, fun j => Move viewRoles (oracleRound pSpec j)⟩

/-- The verifier's views of a run are its per-round views. -/
def viewEquiv (pSpec : _root_.ProtocolSpec n) [∀ i, OracleInterface (pSpec.Message i)] :
    ViewTranscript (oracleProtocol pSpec) ≃ FullTranscript (viewSpec pSpec) :=
  chainEquiv (pSpec := viewSpec pSpec) viewRoles (oracleRound pSpec) (fun _ => Equiv.refl _)

/-- The challenge in the view of a challenge round. -/
def viewChallenge (j : Fin n) : (d : Direction) → (hd : pSpec.dir j = d) → d = .V_to_P →
    Move viewRoles (oraclePos pSpec j d hd) → pSpec.«Type» j
  | .V_to_P, _, _, x => x
  | .P_to_V, _, h, _ => nomatch h

/-- The challenges in a verifier view. -/
def viewChallenges (v : ViewTranscript (oracleProtocol pSpec)) : pSpec.Challenges :=
  fun i => viewChallenge i.val _ rfl i.property (viewEquiv pSpec v i.val)


/-! ### Messages on the oracle bundle of a path -/

/-- Queries to the right summand of a sum bundle. -/
def liftRight (a b : OracleBundle) : QueryImpl b.spec (OracleComp (a.sum b).spec) :=
  (OracleMap.snd a b).impl

omit Oₘ in
/-- A message round `i` at or after a challenge round `j` lies strictly after `j`. -/
theorem lt_of_challenge {j : Fin n} (hd : pSpec.dir j = .V_to_P) (i : pSpec.MessageIdx)
    (hi : j.val ≤ i.val.val) : j.val < i.val.val := by
  refine Nat.lt_of_le_of_ne hi fun h => ?_
  have := i.property
  rw [show i.val = j from Fin.ext h.symm, hd] at this
  cases this

/-- Read message `i` at the node of round `j`, or from the rest of the path. -/
def readMsgNode (j : Fin n) (rest : OracleProtocolSpec)
    (recur : (path' : Path rest) → (oracleMessageBundle rest path').Data → (i : pSpec.MessageIdx) →
      j.val < i.val.val → pSpec.Message i) :
    (d : Direction) → (hd : pSpec.dir j = d) →
    (path' : Path (FreeM.liftBind (oraclePos pSpec j d hd) (fun _ => rest))) →
    (oracleMessageBundle _ path').Data → (i : pSpec.MessageIdx) → j.val ≤ i.val.val →
      pSpec.Message i
  | .P_to_V, _, ⟨_, path'⟩, x, i, hi =>
    if hij : i.val.val = j.val then cast (congrArg pSpec.«Type» (Fin.ext hij).symm) x.1
    else recur path' x.2 i (by omega)
  | .V_to_P, hd, ⟨_, path'⟩, x, i, hi => recur path' x i (lt_of_challenge hd i hi)

/-- Query message `i` at the node of round `j`, or in the rest of the path. -/
def queryMsgNode (j : Fin n) (rest : OracleProtocolSpec)
    (recur : (path' : Path rest) → (i : pSpec.MessageIdx) → j.val < i.val.val →
      (q : (Oₘ i).Query) → OracleComp (oracleMessageSpec rest path') ((Oₘ i).Response q)) :
    (d : Direction) → (hd : pSpec.dir j = d) →
    (path' : Path (FreeM.liftBind (oraclePos pSpec j d hd) (fun _ => rest))) →
    (i : pSpec.MessageIdx) → j.val ≤ i.val.val → (q : (Oₘ i).Query) →
    OracleComp (oracleMessageSpec _ path') ((Oₘ i).Response q)
  | .P_to_V, hd, ⟨b, path'⟩, i, hi, q =>
    if hij : i.val.val = j.val then
      match i, (Subtype.ext (Fin.ext hij) : i = ⟨j, hd⟩), q with
      | _, rfl, q => liftM ((oracleMessageSpec
          (FreeM.liftBind (oraclePos pSpec j .P_to_V hd) (fun _ => rest)) ⟨b, path'⟩).query
            (.inl q))
    else simulateQ (liftRight _ _) (recur path' i (by omega) q)
  | .V_to_P, hd, ⟨_, path'⟩, i, hi, q => recur path' i (lt_of_challenge hd i hi) q

/-- If `query` answers like `read` on the rest of the path, then `queryMsgNode` answers like
`readMsgNode` at the node of round `j`. -/
theorem simulateQ_queryMsgNode_eq (j : Fin n) (rest : OracleProtocolSpec)
    (read : (path' : Path rest) → (oracleMessageBundle rest path').Data → (i : pSpec.MessageIdx) →
      j.val < i.val.val → pSpec.Message i)
    (query : (path' : Path rest) → (i : pSpec.MessageIdx) → j.val < i.val.val →
      (q : (Oₘ i).Query) → OracleComp (oracleMessageSpec rest path') ((Oₘ i).Response q))
    (simulateQ_query_eq : ∀ path' x i hi q, simulateQ ((oracleMessageBundle rest path').answer x)
      (query path' i hi q) = (Oₘ i).answer (read path' x i hi) q) :
    ∀ (d : Direction) (hd : pSpec.dir j = d) path' x i hi q,
      simulateQ ((oracleMessageBundle _ path').answer x)
          (queryMsgNode j rest query d hd path' i hi q) =
        (Oₘ i).answer (readMsgNode j rest read d hd path' x i hi) q
  | .P_to_V, hd, ⟨b, path'⟩, x, i, hi, q => by
    by_cases hij : i.val.val = j.val
    · obtain ⟨⟨iv, hiv⟩, i2⟩ := i
      simp only at hij
      subst hij
      simp only [queryMsgNode, readMsgNode, ↓reduceDIte]
      rfl
    · simp only [queryMsgNode, readMsgNode, hij, ↓reduceDIte]
      exact (QueryImpl.simulateQ_simulateQ_eq_of_apply
        (impl := (oracleMessageBundle rest path').answer x.2)
        (fun _ => rfl) _).trans (simulateQ_query_eq path' _ i _ q)
  | .V_to_P, hd, ⟨_, path'⟩, x, i, hi, q => simulateQ_query_eq path' x i _ q

/-- Read message `i` from the oracle data of a path through the tree from round `k`. -/
def readMsg : (k m : ℕ) → (h : k + m = n) → (path' : Path (oracleSuffix pSpec k m h)) →
    (oracleMessageBundle _ path').Data → (i : pSpec.MessageIdx) → k ≤ i.val.val → pSpec.Message i
  | k, 0, h, _, _, i, hi => absurd i.val.isLt (by omega)
  | k, m + 1, h, path', x, i, hi =>
    readMsgNode ⟨k, by omega⟩ (oracleSuffix pSpec (k + 1) m (by omega))
      (fun path' x i hi => readMsg (k + 1) m (by omega) path' x i hi) _ rfl path' x i hi

/-- Query message `i` in the oracle bundle of a path through the tree from round `k`. -/
def queryMsg : (k m : ℕ) → (h : k + m = n) → (path' : Path (oracleSuffix pSpec k m h)) →
    (i : pSpec.MessageIdx) → k ≤ i.val.val → (q : (Oₘ i).Query) →
    OracleComp (oracleMessageSpec _ path') ((Oₘ i).Response q)
  | k, 0, h, _, i, hi, _ => absurd i.val.isLt (by omega)
  | k, m + 1, h, path', i, hi, q =>
    queryMsgNode ⟨k, by omega⟩ (oracleSuffix pSpec (k + 1) m (by omega))
      (fun path' i hi q => queryMsg (k + 1) m (by omega) path' i hi q) _ rfl path' i hi q

/-- On the oracle data of a path from round `k`, the answer to `queryMsg` is the legacy answer on
the message that `readMsg` reads. -/
theorem simulateQ_queryMsg_eq : (k m : ℕ) → (h : k + m = n) → (path' : Path (oracleSuffix pSpec k m
    h))
    →
    (x : (oracleMessageBundle _ path').Data) → (i : pSpec.MessageIdx) → (hi : k ≤ i.val.val) →
    (q : (Oₘ i).Query) →
    simulateQ ((oracleMessageBundle _ path').answer x) (queryMsg k m h path' i hi q) =
      (Oₘ i).answer (readMsg k m h path' x i hi) q
  | k, 0, h, _, _, i, hi, _ => absurd i.val.isLt (by omega)
  | k, m + 1, h, path', x, i, hi, q =>
    simulateQ_queryMsgNode_eq ⟨k, by omega⟩ (oracleSuffix pSpec (k + 1) m (by omega)) _ _
      (fun path' x i hi q => simulateQ_queryMsg_eq (k + 1) m (by omega) path' x i hi q)
        _ rfl path' x i hi q

/-- The legacy messages held by the oracle data of a completed path. -/
def pathMessages (path : Path (oracleProtocol pSpec)) (x : (oracleMessageBundle _ path).Data) :
    pSpec.Messages :=
  fun i => readMsg 0 n _ path x i (Nat.zero_le _)

section Verifier

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn StmtOut : Type}
  {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]

/-- The indexed oracle bundle given by the legacy instances. -/
abbrev family {I : Type} (T : I → Type) [O : ∀ i, OracleInterface (T i)] :
    OracleBundle := OracleBundle.ofIndexed T O

/-- Route legacy input-statement and message queries to the oracle bundle of a path. -/
def pathBundleImpl (path : Path (oracleProtocol pSpec)) :
    QueryImpl ([OStmtIn]ₒ + [pSpec.Message]ₒ)
      (OracleComp (pathBundle (family OStmtIn) (oracleProtocol pSpec) path).spec) :=
  QueryImpl.add
    (OracleMap.fst (family OStmtIn) (oracleMessageBundle (oracleProtocol pSpec) path)).impl
    ⟨fun q => simulateQ
      (OracleMap.snd (family OStmtIn) (oracleMessageBundle (oracleProtocol pSpec) path)).impl
      (queryMsg 0 n _ path q.1 (Nat.zero_le _) q.2)⟩

/-- Routing answers each legacy query from the statement data and the path's messages. -/
theorem simulateQ_pathBundleImpl_eq (path : Path (oracleProtocol pSpec))
    (r : (pathBundle (family OStmtIn) (oracleProtocol pSpec) path).Data)
    (q : ([OStmtIn]ₒ + [pSpec.Message]ₒ).Domain) :
    simulateQ ((pathBundle (family OStmtIn) (oracleProtocol pSpec) path).answer r)
        (pathBundleImpl path q) =
      QueryImpl.add (OracleInterface.simOracle0 OStmtIn r.1)
        (OracleInterface.simOracle0 pSpec.Message (pathMessages path r.2)) q := by
  rcases q with q | q
  · rfl
  · exact (QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := (oracleMessageBundle _ path).answer r.2)
      (fun _ => rfl) _).trans (simulateQ_queryMsg_eq 0 n _ path _ q.1 _ q.2)

/-- Route all legacy decision queries. The empty shared-oracle spec `[]ₒ` has no queries, and
the input-statement and message queries go to the oracle bundle of the path. -/
def decisionImpl (path' : Path (oracleProtocol pSpec)) :
    QueryImpl (emptySpec0 + ([OStmtIn]ₒ + [pSpec.Message]ₒ))
      (OracleComp (pathBundle (family OStmtIn) (oracleProtocol pSpec) path').spec) :=
  QueryImpl.add ⟨fun q => PEmpty.elim q⟩ (pathBundleImpl path')

/-- The output map of a legacy output-oracle simulation, for the challenges of a run. Its data
map is the legacy materialization on the input data and the path's messages, and its queries
follow legacy `simulateOutputQuery`, routed to the input and path oracles. -/
def _root_.Interactive.OracleMap.ofLegacySimulation
    (S : OracleOutputSimulation emptySpec0 OStmtIn OStmtOut pSpec)
    (challenges : pSpec.Challenges) (path' : Path (oracleProtocol pSpec)) :
    OracleMap (pathBundle (family OStmtIn) (oracleProtocol pSpec) path')
      (family OStmtOut) where
  f r := S.materializeOutput challenges r.1 (pathMessages path' r.2)
  impl.toFun q :=
    simulateQ (pathBundleImpl path') (simulateQ dropAmbient (S.simulateOutputQuery challenges q))
  law r q := by
    rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_pathBundleImpl_eq path' r)]
    exact simulateQ_dropAmbient_of_eq_pure _ _ _
      (S.simulateOutputQuery_eq challenges _ _ q)

/-- **Agreement with the legacy simulation.** The answer to a query of the output map from
realized input and path data is the answer of legacy `simulateOutputQuery` under `simOracle2` on
the input data and the path's messages. -/
theorem simulateQ_ofLegacySimulation_impl
    (S : OracleOutputSimulation emptySpec0 OStmtIn OStmtOut pSpec)
    (challenges : pSpec.Challenges) (path : Path (oracleProtocol pSpec))
    (r : (pathBundle (family OStmtIn) (oracleProtocol pSpec) path).Data)
    (q : [OStmtOut]ₒ.Domain) :
    (pure (simulateQ ((pathBundle (family OStmtIn) (oracleProtocol pSpec) path).answer r)
        ((OracleMap.ofLegacySimulation S challenges path).impl q)) : OracleComp emptySpec0 _) =
      simulateQ (OracleInterface.simOracle2 (T₁ := OStmtIn) (T₂ := pSpec.Message) emptySpec0
        r.1 (pathMessages path r.2))
        (S.simulateOutputQuery challenges q) := by
  rw [(OracleMap.ofLegacySimulation S challenges path).law]
  exact (S.simulateOutputQuery_eq challenges r.1 (pathMessages path r.2) q).symm

/-- The output map of a legacy oracle verifier, for the challenges of a run: the output map of
its output-oracle semantics read as a simulation. -/
def legacyOutputMap
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (challenges : pSpec.Challenges) (path : Path (oracleProtocol pSpec)) :
    OracleMap (pathBundle (family OStmtIn) (oracleProtocol pSpec) path)
      (family OStmtOut) :=
  OracleMap.ofLegacySimulation ⟨V.materializeOutput, V.simulateOutputQuery,
    V.simulateOutputQuery_eq⟩ challenges path

/-- The embedded oracle verifier of a legacy oracle verifier with no shared oracles. It decides by
running legacy `verify` on the challenges of its view, and outputs the legacy output oracles. -/
def embedOracleVerifier
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) :
    Interactive.OracleVerifier (oracleProtocol pSpec) StmtIn StmtOut
      (family OStmtIn) (family OStmtOut) where
  verify stmt view :=
    OptionT.mk (simulateQ (decisionImpl view.path) (V.verify stmt (viewChallenges view)).run)
  outputMap _ view := legacyOutputMap V (viewChallenges view) view.path

/-- The embedded oracle prover, started on the input statement, its oracle data and the
witness. Its output keeps the legacy output statement, output oracle data and witness. -/
def embedOracleProver {WitIn WitOut : Type}
    (P : OracleProver oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    Interactive.OracleProverStrategy oSpec (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) :=
  embedOracleFrom P 0 n (Nat.zero_add n) (P.input ((stmt, oStmt), wit))

end Verifier

end Interactive.Legacy
