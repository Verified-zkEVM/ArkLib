/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Legacy.Execution

/-!
# Execution of embedded legacy oracle reductions

The oracle tree and the plain tree of a legacy protocol have the same rounds, owners and runtime
moves; they differ only in how a prover message is recorded. This file relates runs of the
embedded oracle verifier on the oracle tree to legacy oracle reduction runs. The embedded oracle
verifier comes from a legacy verifier over the empty spec `[]ₒ`, so its decision is a value. The
prover's spec is a parameter of the runs.

* Transport. `toPlainFrom` sends an oracle-tree strategy of either participant to the plain
  tree. The runner commutes with it (`runWith_toPlainFrom`), as do
  `Generic.ProverStrategy.simulate`, the sampler and the embedded honest prover
  (`toPlainFrom_embedOracleProver`). `toOraclePath` reads a plain runtime path back on the oracle
  tree.
* Transcript. On the runtime path of an actual run, the verifier's challenges
  (`viewChallenges_toView`) and the message oracles' data (`pathMessages_viewMessages`) are the
  components of the decoded legacy transcript.
* Decision. Routing the legacy decision to the input and path oracles and answering them from
  the run's data gives the value of legacy `simOracle2` on the input data and decoded messages
  (`simulateQ_decisionImpl`, `embedOracleVerifier_verifyWith`); the output data are the
  legacy materialization (`embedOracleVerifier_outputMap_f`).
* Experiments. A world over `[]ₒ` answers no query, so it contributes only its initial draw
  (`evalDist_experiment_prod_emptySpec0`, `evalDist_experiment_withImports_emptySpec0`).
* Outcome. `oracleObserveWith` is the run of an oracle verifier with legacy-indexed
  challenges, under a chosen schedule. The run of `embedOracleVerifier V` is the plain run of
  `V.toVerifier` against the transported prover (`oracleObserveWith_embed`,
  `oracleObserveWith_embed_coins`, `simulateQ_embedOracleVerifier_run`,
  `experiment_embedOracleVerifier_run`).
* Result. `oracleFinalize` decodes an accepted oracle outcome into the legacy result,
  keeping the prover's output statement, output oracle data and witness, and the verifier's
  output statement and output oracle data. The counterpart-first program equality
  (`oracleFinalize_observeWith_counterpartFirst`) holds for every legacy oracle reduction; the
  default-schedule form assumes pure challenge slots (`simulateQ_oracleFinalize_run`); the
  distributional and measure forms hold for every reduction
  (`experiment_oracleFinalize_run_evalDistEq`, `evalDist_experiment_oracleFinalize_run`).
-/

@[expose] public section

namespace Interactive.Legacy

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n} [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]

/-! ### Transport from the oracle tree to the plain tree -/

/-- A plain round's runtime move as the oracle round's runtime move. -/
def toOracleMove (j : Fin n) : (D : Direction) → (hD : pSpec.dir j = D) →
    Move plainRoles (plainPos D (pSpec.«Type» j)) → Move oracleRoles (oraclePos pSpec j D hD)
  | .P_to_V, _, x => x
  | .V_to_P, _, x => x

/-- A runtime path of the plain tree from round `k` as a runtime path of the oracle tree. -/
def toOraclePath : (k m : ℕ) → (h : k + m = n) → Transcript (suffix pSpec k m h) →
    OracleTranscript (oracleSuffix pSpec k m h)
  | _, 0, _, _ => ⟨⟩
  | k, m + 1, _, ⟨x, tr⟩ => ⟨toOracleMove ⟨k, by omega⟩ _ rfl x, toOraclePath (k + 1) m _ tr⟩

/-- Transport a slot payload at an oracle round to the plain round of the same direction. -/
def toPlainChoice (agent : Participant) (j : Fin n) : (D : Direction) → (hD : pSpec.dir j = D) →
    {A : Move oracleRoles (oraclePos pSpec j D hD) → Type} →
    {B : Move plainRoles (plainPos D (pSpec.«Type» j)) → Type} →
    (∀ x, A (toOracleMove j D hD x) → B x) →
    Choice agent (owner oracleRoles (oraclePos pSpec j D hD))
      (Move oracleRoles (oraclePos pSpec j D hD)) A →
    Choice agent (owner plainRoles (plainPos D (pSpec.«Type» j)))
      (Move plainRoles (plainPos D (pSpec.«Type» j))) B
  | .P_to_V, _, _, _, f => Choice.map agent .sender f
  | .V_to_P, _, _, _, f => Choice.map agent .receiver f

/-- Transport a participant's strategy on the oracle tree from round `k` to the plain tree. -/
def toPlainFrom {M : Type → Type} [Functor M] (agent : Participant) :
    (k m : ℕ) → (h : k + m = n) → {ProverOut : OracleTranscript (oracleSuffix pSpec k m h)
      → Type} →
    PureEnd oracleRoles M agent (oracleSuffix pSpec k m h) ProverOut →
    PureEnd plainRoles M agent (suffix pSpec k m h) (fun tr => ProverOut (toOraclePath k m h tr))
  | _, 0, _, _, p => p
  | k, m + 1, h, _, p =>
    toPlainChoice agent ⟨k, by omega⟩ _ rfl
      (fun _ q => toPlainFrom agent (k + 1) m (by omega) q) <$> p

/-- With `m + 1` rounds left, `toPlainFrom` transports the first slot with `toPlainChoice` and
the rest of the strategy with `toPlainFrom` from round `k + 1`. -/
theorem toPlainFrom_succ {M : Type → Type} [Functor M] (agent : Participant) (k m : ℕ)
    (h : k + (m + 1) = n) {ProverOut : OracleTranscript (oracleSuffix pSpec k (m + 1) h)
      → Type}
    (p : PureEnd oracleRoles M agent (oracleSuffix pSpec k (m + 1) h) ProverOut) :
    toPlainFrom agent k (m + 1) h p =
      toPlainChoice agent ⟨k, by omega⟩ _ rfl
        (fun _ q => toPlainFrom agent (k + 1) m (by omega) q) <$> p := rfl

/-- Mapping the result of a local exchange moves inside the exchange. -/
theorem map_step {M : Type → Type} [Monad M] [LawfulMonad M] {X : Type} {A B : X → Type}
    {R R' : Type} (role : TwoParty.Role) (order : Schedule) (p : M (Choice .focal role X A))
    (c : M (Choice .counterpart role X B)) (k : ∀ x, A x → B x → M R) (f : R → R') :
    f <$> step role order p c k = step role order p c (fun x a b => f <$> k x a b) := by
  simp only [map_eq_bind_pure_comp, step_bind]

/-- Mapping the result of a sequenced pair of slots moves inside the continuation. -/
theorem map_seq {M : Type → Type} [Monad M] [LawfulMonad M] (order : Schedule) {A B R R' : Type}
    (p : M A) (c : M B) (k : A → B → M R) (f : R → R') :
    f <$> order.seq p c k = order.seq p c (fun a b => f <$> k a b) := by
  cases order <;> simp [Schedule.seq]

/-- A pure post-processing step followed by a pure continuation is a single map. -/
theorem bind_pure_bind_pure {M : Type → Type} [Monad M] [LawfulMonad M] {α β γ δ : Type}
    (x : M α) (f : α → β) (k : β → γ) (F : δ → γ) (k' : α → δ) (h : ∀ a, k (f a) = F (k' a)) :
    (x >>= fun a => (pure (f a) : M β) >>= fun b => pure (k b)) =
      F <$> (x >>= fun a => pure (k' a)) := by
  simp [h]

/-- One node of the runner commutes with the transport, given that the rest of the tree does. -/
theorem runWith_node_toPlain {M : Type → Type} [Monad M] [LawfulMonad M] (order : Schedule)
    (j : Fin n) (D : Direction) (hD : pSpec.dir j = D) (restO : OracleProtocolSpec)
    (restP : ProtocolSpec) (g : Transcript restP → OracleTranscript restO)
    {OutP OutC : OracleTranscript (.liftBind (oraclePos pSpec j D hD) fun _ => restO) → Type}
    (p : Focal oracleRoles M (.liftBind (oraclePos pSpec j D hD) fun _ => restO) OutP)
    (c : Counterpart oracleRoles M (.liftBind (oraclePos pSpec j D hD) fun _ => restO) OutC)
    (TP : ∀ x, Focal oracleRoles M restO (fun tr => OutP ⟨toOracleMove j D hD x, tr⟩) →
      Focal plainRoles M restP (fun tr => OutP ⟨toOracleMove j D hD x, g tr⟩))
    (TC : ∀ x, Counterpart oracleRoles M restO (fun tr => OutC ⟨toOracleMove j D hD x, tr⟩) →
      Counterpart plainRoles M restP (fun tr => OutC ⟨toOracleMove j D hD x, g tr⟩))
    (ih : ∀ x pn cn, runWith order restO pn cn =
      (fun r => (⟨g r.1, r.2.1, r.2.2⟩ : (tr : OracleTranscript restO) ×
        OutP ⟨toOracleMove j D hD x, tr⟩ × OutC ⟨toOracleMove j D hD x, tr⟩)) <$>
        runWith order restP (TP x pn) (TC x cn)) :
    runWith order (.liftBind (oraclePos pSpec j D hD) fun _ => restO) p c =
      (fun r : (tr : Transcript (.liftBind (plainPos D (pSpec.«Type» j))
        fun _ => restP)) ×
          OutP ⟨toOracleMove j D hD tr.1, g tr.2⟩ × OutC ⟨toOracleMove j D hD tr.1, g tr.2⟩ =>
        (⟨⟨toOracleMove j D hD r.1.1, g r.1.2⟩, r.2.1, r.2.2⟩ :
          (tr : OracleTranscript (.liftBind (oraclePos pSpec j D hD) fun _ => restO)) ×
            OutP tr × OutC tr)) <$>
        runWith order (.liftBind (plainPos D (pSpec.«Type» j)) fun _ => restP)
          (toPlainChoice .focal j D hD TP <$> p) (toPlainChoice .counterpart j D hD TC <$> c) := by
  cases D with
  | P_to_V =>
    rw [Interaction.TwoParty.Lens.runWith_node, Interaction.TwoParty.Lens.runWith_node]
    simp only [interaction]
    change step .sender order p c _ = _ <$> step .sender order
      (Choice.map .focal .sender TP <$> p) (Choice.map .counterpart .sender TC <$> c) _
    erw [step_map_left, step_map_right, map_step]
    refine congrArg _ (funext fun x => funext fun a => funext fun b => ?_)
    erw [ih x a b, map_eq_bind_pure_comp, bind_assoc]
    exact bind_pure_bind_pure _ _ _ _ _ fun _ => rfl
  | V_to_P =>
    rw [Interaction.TwoParty.Lens.runWith_node, Interaction.TwoParty.Lens.runWith_node]
    simp only [interaction]
    change step .receiver order p c _ = _ <$> step .receiver order
      (Choice.map .focal .receiver TP <$> p) (Choice.map .counterpart .receiver TC <$> c) _
    erw [step_map_left, step_map_right, map_step]
    refine congrArg _ (funext fun x => funext fun a => funext fun b => ?_)
    erw [ih x a b, map_eq_bind_pure_comp, bind_assoc]
    exact bind_pure_bind_pure _ _ _ _ _ fun _ => rfl

/-- **The runner commutes with the transport.** Running two strategies on the oracle tree is
running their transports on the plain tree, with the runtime path read back on the oracle
tree. -/
theorem runWith_toPlainFrom {M : Type → Type} [Monad M] [LawfulMonad M] (order : Schedule) :
    (k m : ℕ) → (h : k + m = n) →
    {OutP OutC : OracleTranscript (oracleSuffix pSpec k m h) → Type} →
    (p : Focal oracleRoles M (oracleSuffix pSpec k m h) OutP) →
    (c : Counterpart oracleRoles M (oracleSuffix pSpec k m h) OutC) →
    runWith order (oracleSuffix pSpec k m h) p c =
      (fun r => (⟨toOraclePath k m h r.1, r.2.1, r.2.2⟩ :
        (tr : OracleTranscript (oracleSuffix pSpec k m h)) × OutP tr × OutC tr)) <$>
        runWith order (suffix pSpec k m h) (toPlainFrom .focal k m h p)
          (toPlainFrom .counterpart k m h c)
  | k, 0, h, _, _, p, c => by
    erw [runWith_done, runWith_done, map_seq]
    exact congrArg (order.seq p c) (funext fun _ => funext fun _ => by
      erw [LawfulApplicative.map_pure]; rfl)
  | k, m + 1, h, _, _, p, c =>
    runWith_node_toPlain order ⟨k, by omega⟩ _ rfl _ _ (toOraclePath (k + 1) m (by omega)) p c
      (fun _ q => toPlainFrom .focal (k + 1) m (by omega) q)
      (fun _ q => toPlainFrom .counterpart (k + 1) m (by omega) q)
      (fun _ pn cn => runWith_toPlainFrom order (k + 1) m (by omega) pn cn)

/-- Transporting a mapped slot payload is transporting the payload with the composed map. -/
theorem toPlainChoice_map (agent : Participant) (j : Fin n) (D : Direction)
    (hD : pSpec.dir j = D) {A A' : Move oracleRoles (oraclePos pSpec j D hD) → Type}
    {B : Move plainRoles (plainPos D (pSpec.«Type» j)) → Type}
    (f : ∀ x, A' (toOracleMove j D hD x) → B x) (g : ∀ x, A x → A' x)
    (v : Choice agent (owner oracleRoles (oraclePos pSpec j D hD))
      (Move oracleRoles (oraclePos pSpec j D hD)) A) :
    toPlainChoice agent j D hD f (Choice.map agent _ g v) =
      toPlainChoice agent j D hD (fun x a => f x (g _ a)) v := by
  cases D <;> cases agent <;> rfl

/-- Mapping a transported slot payload is transporting it with the composed map. -/
theorem map_toPlainChoice (agent : Participant) (j : Fin n) (D : Direction)
    (hD : pSpec.dir j = D) {A : Move oracleRoles (oraclePos pSpec j D hD) → Type}
    {B B' : Move plainRoles (plainPos D (pSpec.«Type» j)) → Type}
    (f : ∀ x, A (toOracleMove j D hD x) → B x) (g : ∀ x, B x → B' x)
    (v : Choice agent (owner oracleRoles (oraclePos pSpec j D hD))
      (Move oracleRoles (oraclePos pSpec j D hD)) A) :
    Choice.map agent _ g (toPlainChoice agent j D hD f v) =
      toPlainChoice agent j D hD (fun x a => g x (f x a)) v := by
  cases D <;> cases agent <;> rfl

/-- **Simulation commutes with the transport.** Transporting a simulated prover to the plain tree
is simulating its transport. -/
theorem toPlainFrom_simulate {κ κ' : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    (F : QueryImpl spec (OracleComp spec')) :
    (k m : ℕ) → (h : k + m = n) → {ProverOut : OracleTranscript (oracleSuffix pSpec k m h)
      → Type} →
    (p : Interactive.OracleProverStrategy spec (oracleSuffix pSpec k m h) ProverOut) →
    toPlainFrom .focal k m h (Generic.ProverStrategy.simulate F p) =
      Generic.ProverStrategy.simulate F (toPlainFrom .focal k m h p)
  | _, 0, _, _, _ => rfl
  | k, m + 1, h, _, p => by
    erw [Generic.ProverStrategy.simulate_node, Generic.ProverStrategy.simulate_node,
      toPlainFrom_succ, toPlainFrom_succ, simulateQ_map, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> simulateQ F p) (funext fun v => ?_)
    erw [toPlainChoice_map, map_toPlainChoice]
    congr 1
    funext _ q
    exact toPlainFrom_simulate F (k + 1) m _ q

/-! ### Challenge nodes -/

/-- The branch of an oracle round: oracle payloads and challenges have a single branch. -/
def oracleBranch (j : Fin n) : (D : Direction) → (hD : pSpec.dir j = D) →
    OraclePoly.B (oraclePos pSpec j D hD)
  | .P_to_V, _ => ⟨⟩
  | .V_to_P, _ => ⟨⟩

/-- An oracle round's runtime move as the plain round's runtime move. -/
def toPlainMove (j : Fin n) : (D : Direction) → (hD : pSpec.dir j = D) →
    Move oracleRoles (oraclePos pSpec j D hD) → Move plainRoles (plainPos D (pSpec.«Type» j))
  | .P_to_V, _, x => x
  | .V_to_P, _, x => x

/-- `toPlainMove` sends the oracle move of a legacy payload to the plain move of the same
payload. -/
theorem toPlainMove_symm (j : Fin n) : (D : Direction) → (hD : pSpec.dir j = D) →
    (y : pSpec.«Type» j) →
    toPlainMove j D hD ((oracleMoveEquiv pSpec j D hD).symm y) = (plainMoveEquiv D _).symm y
  | .P_to_V, _, _ => rfl
  | .V_to_P, _, _ => rfl

/-- The oracle-tree challenge node of a plain-tree challenge node from round `k`. -/
def toOracleNode : (k m : ℕ) → (h : k + m = n) → ChallengeNode plainRoles (suffix pSpec k m h) →
    ChallengeNode oracleRoles (oracleSuffix pSpec k m h)
  | _, 0, _, c => c.val.elim
  | _, _ + 1, _, ⟨.inl u, hc⟩ => ⟨.inl u, oracle_owner_of_dir (dir_eq_of_owner hc)⟩
  | k, m + 1, _, ⟨.inr ⟨_, c⟩, hc⟩ =>
    ⟨.inr ⟨oracleBranch ⟨k, by omega⟩ _ rfl, (toOracleNode (k + 1) m _ ⟨c, hc⟩).val⟩,
      (toOracleNode (k + 1) m _ ⟨c, hc⟩).property⟩

/-- The move at an oracle-tree challenge node as the move at its plain-tree node. -/
def nodeMove : (k m : ℕ) → (h : k + m = n) → (c : ChallengeNode plainRoles (suffix pSpec k m h)) →
    challengeSpec oracleRoles (oracleSuffix pSpec k m h) (toOracleNode k m h c) →
      challengeSpec plainRoles (suffix pSpec k m h) c
  | _, 0, _, c => c.val.elim
  | k, _ + 1, _, ⟨.inl _, _⟩ => toPlainMove ⟨k, by omega⟩ _ rfl
  | k, m + 1, _, ⟨.inr ⟨_, c⟩, hc⟩ => nodeMove (k + 1) m _ ⟨c, hc⟩

/-- Reading a legacy challenge at the oracle node is reading it at the plain node. -/
theorem map_oracleLegacyDraw {M : Type → Type} [Functor M] [LawfulFunctor M]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) :
    (k m : ℕ) → (h : k + m = n) → (c : ChallengeNode plainRoles (suffix pSpec k m h)) →
    nodeMove k m h c <$> oracleLegacyDraw src k m h (toOracleNode k m h c) =
      legacyDraw src k m h c
  | _, 0, _, c => c.val.elim
  | k, _ + 1, _, ⟨.inl _, _⟩ => by
    simp only [oracleLegacyDraw, legacyDraw, Layout.draw, Functor.map_map]
    exact congrArg (· <$> _) (funext fun y => toPlainMove_symm ⟨k, by omega⟩ _ rfl y)
  | k, m + 1, _, ⟨.inr ⟨_, c⟩, hc⟩ => map_oracleLegacyDraw src (k + 1) m _ ⟨c, hc⟩

/-! ### The sampler -/

/-- At an oracle payload node, the sampler returns, without effect, the sampler of the rest of
the tree. -/
theorem oracle_sampler_payload {M : Type → Type} [Monad M] [LawfulMonad M] (j : Fin n)
    (hD : pSpec.dir j = .P_to_V) (rest : OracleProtocolSpec)
    (draw : (c : ChallengeNode oracleRoles
        (.liftBind (oraclePos pSpec j .P_to_V hD) fun _ => rest)) →
      M (challengeSpec oracleRoles (.liftBind (oraclePos pSpec j .P_to_V hD) fun _ => rest) c)) :
    sampler oracleRoles (.liftBind (oraclePos pSpec j .P_to_V hD) fun _ => rest) draw =
      pure (fun _ => sampler oracleRoles rest (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)) := by
  change Choice.map .counterpart .sender _ <$> pure _ = _
  erw [LawfulApplicative.map_pure]
  rfl

/-- At a challenge node of the oracle tree, the sampler draws the challenge with `draw` and pairs
it with the sampler of the rest of the tree. -/
theorem oracle_sampler_challenge {M : Type → Type} [Monad M] [LawfulMonad M] (j : Fin n)
    (hD : pSpec.dir j = .V_to_P) (rest : OracleProtocolSpec)
    (draw : (c : ChallengeNode oracleRoles
        (.liftBind (oraclePos pSpec j .V_to_P hD) fun _ => rest)) →
      M (challengeSpec oracleRoles (.liftBind (oraclePos pSpec j .V_to_P hD) fun _ => rest) c)) :
    sampler oracleRoles (.liftBind (oraclePos pSpec j .V_to_P hD) fun _ => rest) draw =
      (fun x => ⟨x, sampler oracleRoles rest (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)⟩) <$>
        draw ⟨.inl ⟨⟩, rfl⟩ := by
  change Choice.map .counterpart .receiver _ <$> (_ <$> _) = _
  erw [Functor.map_map]
  rfl

/-- One node of the sampler commutes with the transport. -/
theorem sampler_node_toPlain {M : Type → Type} [Monad M] [LawfulMonad M] (j : Fin n)
    (D : Direction) (hD : pSpec.dir j = D) (restO : OracleProtocolSpec) (restP : ProtocolSpec)
    (drawO : (c : ChallengeNode oracleRoles (.liftBind (oraclePos pSpec j D hD) fun _ => restO)) →
      M (challengeSpec oracleRoles (.liftBind (oraclePos pSpec j D hD) fun _ => restO) c))
    (drawP : (c : ChallengeNode plainRoles
        (.liftBind (plainPos D (pSpec.«Type» j)) fun _ => restP)) →
      M (challengeSpec plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) fun _ => restP) c))
    (T : Move plainRoles (plainPos D (pSpec.«Type» j)) →
      Counterpart oracleRoles M restO (fun _ => PUnit) →
        Counterpart plainRoles M restP (fun _ => PUnit))
    (hroot : ∀ hc hc', drawP ⟨.inl ⟨⟩, hc⟩ = toPlainMove j D hD <$> drawO ⟨.inl ⟨⟩, hc'⟩)
    (hrest : ∀ x, T x (sampler oracleRoles restO
        (fun c => drawO ⟨.inr ⟨oracleBranch j D hD, c.val⟩, c.property⟩)) =
      sampler plainRoles restP (fun c => drawP ⟨.inr ⟨plainRoles.toFunB _ x, c.val⟩, c.property⟩)) :
    toPlainChoice .counterpart j D hD (fun x q => T x q) <$>
        sampler oracleRoles (.liftBind (oraclePos pSpec j D hD) fun _ => restO) drawO =
      sampler plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) fun _ => restP) drawP := by
  cases D with
  | P_to_V =>
    rw [oracle_sampler_payload]
    erw [sampler_message]
    erw [LawfulApplicative.map_pure]
    exact congrArg pure (funext fun x => hrest x)
  | V_to_P =>
    rw [oracle_sampler_challenge]
    erw [sampler_challenge, hroot _ rfl, Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun x => congrArg (Sigma.mk x) (hrest x))

/-- **The sampler commutes with the transport.** The transported oracle sampler is the plain
sampler that draws at each plain node what the oracle sampler draws at its oracle node. -/
theorem toPlainFrom_sampler {M : Type → Type} [Monad M] [LawfulMonad M] :
    (k m : ℕ) → (h : k + m = n) →
    (drawO : (c : ChallengeNode oracleRoles (oracleSuffix pSpec k m h)) →
      M (challengeSpec oracleRoles (oracleSuffix pSpec k m h) c)) →
    toPlainFrom .counterpart k m h (sampler oracleRoles (oracleSuffix pSpec k m h) drawO) =
      sampler plainRoles (suffix pSpec k m h)
        (fun c => nodeMove k m h c <$> drawO (toOracleNode k m h c))
  | _, 0, _, _ => rfl
  | k, m + 1, h, drawO => by
    rw [toPlainFrom_succ]
    exact sampler_node_toPlain ⟨k, by omega⟩ _ rfl (oracleSuffix pSpec (k + 1) m (by omega))
      (suffix pSpec (k + 1) m (by omega)) drawO
      (fun c => nodeMove k (m + 1) h c <$> drawO (toOracleNode k (m + 1) h c))
      (fun _ q => toPlainFrom .counterpart (k + 1) m (by omega) q) (fun _ _ => rfl)
      (fun _ => toPlainFrom_sampler (k + 1) m (by omega) _)

/-- The transported legacy sampler of the oracle tree is the legacy sampler of the plain tree. -/
theorem toPlainFrom_oracleLegacySampler {M : Type → Type} [Monad M] [LawfulMonad M]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) :
    toPlainFrom .counterpart 0 n (Nat.zero_add n) (oracleLegacySampler pSpec src) =
      legacySampler pSpec src := by
  rw [toPlainFrom_sampler]
  exact congrArg _ (funext fun c => map_oracleLegacyDraw src 0 n _ c)

/-! ### The honest prover -/

section Prover

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn WitIn StmtOut WitOut : Type}

/-- The plain round slot is the transported oracle round slot. -/
theorem roundSlot_eq_map (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n) :
    (D : Direction) → (hD : pSpec.dir j = D) → (st : P.PrvState j.castSucc) →
    roundSlot P j D hD st =
      toPlainChoice .focal j D hD (fun _ s => s) <$> oracleRoundSlot P j D hD st
  | .P_to_V, _, _ => by
    simp only [roundSlot, oracleRoundSlot]
    erw [Functor.map_map]
    rfl
  | .V_to_P, _, _ => (id_map _).symm

/-- The transported embedded oracle prover is the embedded plain prover. -/
theorem toPlainFrom_embedOracleFrom (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    (k m : ℕ) → (h : k + m = n) → (st : P.PrvState ⟨k, by omega⟩) →
    toPlainFrom .focal k m h (embedOracleFrom P k m h st) = embedFrom P k m h st
  | _, 0, _, _ => rfl
  | k, m + 1, h, st => by
    have hk : k < n := by omega
    have hk' : k + 1 + m = n := by omega
    change toPlainChoice .focal ⟨k, hk⟩ _ rfl
        (fun _ q => toPlainFrom .focal (k + 1) m hk' q) <$>
          (Choice.map .focal _ (fun _ st' => embedOracleFrom P (k + 1) m hk' st') <$>
            oracleRoundSlot P ⟨k, hk⟩ (pSpec.dir ⟨k, hk⟩) rfl st) =
        Choice.map .focal _ (fun _ st' => embedFrom P (k + 1) m hk' st') <$>
          roundSlot P ⟨k, hk⟩ (pSpec.dir ⟨k, hk⟩) rfl st
    rw [Functor.map_map, roundSlot_eq_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    erw [toPlainChoice_map, map_toPlainChoice]
    exact congrArg (fun f => toPlainChoice .focal ⟨k, hk⟩ _ rfl f v)
      (funext fun _ => funext fun st' => toPlainFrom_embedOracleFrom P (k + 1) m hk' st')

end Prover

/-! ### The legacy transcript of an oracle run -/

section Transcript

omit Oₘ in
/-- Decoding a path that starts with move `d` at round `k` appends the decoded `d` to the prefix
and decodes the rest from round `k + 1`. -/
theorem decodeFrom_succ {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    (pos : Fin n → P.A) (e : (j : Fin n) → Move roles (pos j) ≃ pSpec.«Type» j) (k m : ℕ)
    (h : k + (m + 1) = n) (pre : _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ pSpec)
      (d : Move roles (pos ⟨k, by omega⟩))
    (rest : Generic.Transcript roles (chain pos (k + 1) m (by omega))) :
    decodeFrom roles pos e k (m + 1) h pre ⟨d, rest⟩ =
      decodeFrom roles pos e (k + 1) m (by omega)
        (_root_.ProtocolSpec.Transcript.concat (m := ⟨k, by omega⟩) (e ⟨k, by omega⟩ d) pre) rest :=
        rfl

omit Oₘ in
/-- The round read at a node is its move. -/
theorem decodeFrom_succ_self {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    (pos : Fin n → P.A) (e : (j : Fin n) → Move roles (pos j) ≃ pSpec.«Type» j) (k m : ℕ)
    (h : k + (m + 1) = n) (pre : _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ pSpec)
      (d : Move roles (pos ⟨k, by omega⟩))
    (rest : Generic.Transcript roles (chain pos (k + 1) m (by omega))) :
    decodeFrom roles pos e k (m + 1) h pre ⟨d, rest⟩ ⟨k, by omega⟩ = e ⟨k, by omega⟩ d := by
  rw [decodeFrom_succ, decodeFrom_lt roles pos e (k + 1) m (by omega) _ rest ⟨k, by omega⟩
    (by simp)]
  exact eq_of_heq (_root_.ProtocolSpec.Transcript.concat_apply_last (m := ⟨k, by omega⟩) pre _ k
    rfl _)

/-- `toOracleMove` sends the plain move of a legacy payload to the oracle move of the same
payload. -/
theorem toOracleMove_symm (j : Fin n) : (D : Direction) → (hD : pSpec.dir j = D) →
    (y : pSpec.«Type» j) →
    toOracleMove j D hD ((plainMoveEquiv D _).symm y) = (oracleMoveEquiv pSpec j D hD).symm y
  | .P_to_V, _, _ => rfl
  | .V_to_P, _, _ => rfl

/-- Reading the plain encoding of a legacy transcript on the oracle tree gives its oracle
encoding. -/
theorem toOraclePath_encodeFrom (T : FullTranscript pSpec) : (k m : ℕ) → (h : k + m = n) →
    toOraclePath k m h
        (encodeFrom plainRoles (plainRound pSpec) (fun _ => plainMoveEquiv _ _) T k m h) =
      encodeFrom oracleRoles (oracleRound pSpec) (fun j => oracleMoveEquiv pSpec j _ rfl) T k m h
  | _, 0, _ => rfl
  | k, m + 1, h => by
    simp only [encodeFrom, toOraclePath]
    rw [toOracleMove_symm, toOraclePath_encodeFrom T (k + 1) m]

/-- **The oracle path of a plain run decodes to the same legacy transcript.** -/
theorem oracleDecode_toOraclePath (tr : Transcript (protocol pSpec)) :
    oracleDecode pSpec (toOraclePath 0 n (Nat.zero_add n) tr) = decode pSpec tr := by
  have htr : tr = encodeFrom plainRoles (plainRound pSpec) (fun _ => plainMoveEquiv _ _)
      (decode pSpec tr) 0 n (Nat.zero_add n) := ((transcriptEquiv pSpec).left_inv tr).symm
  conv_lhs => rw [htr]
  rw [toOraclePath_encodeFrom]
  exact (oracleTranscriptEquiv pSpec).right_inv _

/-- The challenge in the view of a challenge round's move is the legacy challenge of that
move. -/
theorem viewChallenge_eraseOracle (j : Fin n) : (D : Direction) → (hD : pSpec.dir j = D) →
    (hV : D = .V_to_P) → (d : Move oracleRoles (oraclePos pSpec j D hD)) →
    viewChallenge j D hD hV (eraseOracle.map _ d) = oracleMoveEquiv pSpec j D hD d
  | .V_to_P, _, _, _ => rfl

omit Oₘ in
/-- Mapping the moves of a chain path maps its first move and then the moves of the rest. -/
theorem mapMoves_chain_succ {P : PFunctor.{1, 0}} {roles roles' : PFunctor.Lens P rolePoly0}
    (g : PathAlong.MoveMap roles roles') (pos : Fin n → P.A) (k m : ℕ) (h : k + (m + 1) = n)
    (d : Move roles (pos ⟨k, by omega⟩)) (rest : Generic.Transcript roles (chain pos (k + 1) m
      (by omega))) :
    Generic.Transcript.mapMoves g (s := (chain pos k (m + 1) h)) ⟨d, rest⟩ =
      ⟨g.map _ d, Generic.Transcript.mapMoves g rest⟩ := rfl

/-- The challenges of the verifier's view of a path from round `k` are the decoded ones. -/
theorem viewChallenge_decodeFrom : (k m : ℕ) → (h : k + m = n) →
    (preV : _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ (viewSpec pSpec)) →
      (pre : _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ pSpec) →
    (tr : OracleTranscript (oracleSuffix pSpec k m h)) → (i : pSpec.ChallengeIdx) →
    k ≤ i.val.val →
    viewChallenge i.val _ rfl i.property (decodeFrom viewRoles (oracleRound pSpec)
      (fun _ => Equiv.refl _)
        k m h preV (Generic.Transcript.mapMoves eraseOracle tr) i.val) =
      decodeFrom oracleRoles (oracleRound pSpec) (fun j => oracleMoveEquiv pSpec j _ rfl)
        k m h pre tr i.val
  | k, 0, h, _, _, _, i, hi => absurd i.val.isLt (by omega)
  | k, m + 1, h, preV, pre, ⟨d, tr⟩, i, hi => by
    rw [mapMoves_chain_succ]
    by_cases hik : i.val.val = k
    · obtain ⟨⟨iv, hiv⟩, hdir⟩ := i
      simp only at hik
      subst hik
      rw [decodeFrom_succ_self, decodeFrom_succ_self]
      exact viewChallenge_eraseOracle _ _ rfl hdir d
    · rw [decodeFrom_succ, decodeFrom_succ]
      exact viewChallenge_decodeFrom (k + 1) m (by omega) _ _ tr i (by omega)

/-- **The verifier's view of an oracle run carries its legacy challenges.** -/
theorem viewChallenges_toView (tr : OracleTranscript (oracleProtocol pSpec)) :
    viewChallenges (toView _ tr) = (oracleDecode pSpec tr).challenges :=
  funext fun i => viewChallenge_decodeFrom 0 n _ default default tr i (Nat.zero_le _)

/-- One node of the message reader reads the decoded transcript. -/
theorem readMsgNode_decode (j : Fin n) (D : Direction) (hD : pSpec.dir j = D)
    (rest : OracleProtocolSpec)
    (recur : (path' : Path rest) → (oracleMessageBundle rest path').Data → (i : pSpec.MessageIdx) →
      j.val < i.val.val → pSpec.Message i)
    (x : Move oracleRoles (oraclePos pSpec j D hD)) (tr : OracleTranscript rest)
    (T : FullTranscript pSpec) (hhead : T j = oracleMoveEquiv pSpec j D hD x)
    (hrec : ∀ i hi,
      recur tr.path (oracleMessages rest tr) i hi = T i.val) :
    ∀ i hi, readMsgNode j rest recur D hD
        (Generic.Transcript.path (roles := oracleRoles) (s := (.liftBind (oraclePos pSpec j D hD)
          fun _ => rest))
          ⟨x, tr⟩)
        (oracleMessages (.liftBind (oraclePos pSpec j D hD) fun _ => rest) ⟨x, tr⟩) i hi =
          T i.val := by
  cases D with
  | P_to_V =>
    intro i hi
    by_cases hij : i.val.val = j.val
    · obtain ⟨⟨iv, hiv⟩, hdir⟩ := i
      obtain ⟨jv, hjv⟩ := j
      simp only at hij
      subst hij
      exact (dite_eq_left (rfl : iv = iv)).trans hhead.symm
    · exact (dite_eq_right hij).trans (hrec i _)
  | V_to_P => exact fun i _ => hrec i _

/-- The messages held by the oracle data of a path from round `k` are the decoded ones. -/
theorem readMsg_decodeFrom : (k m : ℕ) → (h : k + m = n) →
    (pre : _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ pSpec) →
    (tr : OracleTranscript (oracleSuffix pSpec k m h)) → (i : pSpec.MessageIdx) →
    (hi : k ≤ i.val.val) →
    readMsg k m h tr.path (oracleMessages _ tr) i hi =
      decodeFrom oracleRoles (oracleRound pSpec) (fun j => oracleMoveEquiv pSpec j _ rfl)
        k m h pre tr i.val
  | k, 0, h, _, _, i, hi => absurd i.val.isLt (by omega)
  | k, m + 1, h, pre, ⟨x, tr⟩, i, hi =>
    readMsgNode_decode ⟨k, by omega⟩ _ rfl _ _ x tr _
      (decodeFrom_succ_self oracleRoles (oracleRound pSpec) _ k m h pre x tr)
      (fun i hi => readMsg_decodeFrom (k + 1) m (by omega) _ tr i hi) i hi

/-- **The oracle data of an oracle run carries its legacy messages.** -/
theorem pathMessages_oracleMessages (tr : OracleTranscript (oracleProtocol pSpec)) :
    pathMessages tr.path (oracleMessages _ tr) =
      (oracleDecode pSpec tr).messages :=
  funext fun i => readMsg_decodeFrom 0 n _ default tr i (Nat.zero_le _)

/-- The message oracles' data at the path of the run's view are the messages of the decoded
transcript. -/
theorem pathMessages_viewMessages (tr : OracleTranscript (oracleProtocol pSpec)) :
    pathMessages (toView _ tr).path (viewMessages _ tr) =
      (oracleDecode pSpec tr).messages :=
  (congrArg (fun d : PathWithOracleMessages (oracleProtocol pSpec) => pathMessages d.1 d.2)
    (viewMessages_eq _ tr)).trans (pathMessages_oracleMessages tr)

end Transcript

/-! ### The decision of an embedded oracle verifier -/

section Decision

variable {StmtIn StmtOut : Type}
  {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]

/-- Routing the legacy decision's queries to the oracle bundle of a path and answering them from
concrete data gives the value of legacy `simOracle2` on the input data and the path's messages. -/
theorem simulateQ_decisionImpl (path : Path (oracleProtocol pSpec))
    (r : (pathBundle (family OStmtIn) (oracleProtocol pSpec) path).Data) {α : Type}
    (x : OracleComp (emptySpec0 + ([OStmtIn]ₒ + [pSpec.Message]ₒ)) α) :
    simulateQ ((pathBundle (family OStmtIn) (oracleProtocol pSpec) path).answer r)
        (simulateQ (decisionImpl path) x) =
      emptyValue (simulateQ (OracleInterface.simOracle2 (T₁ := OStmtIn) (T₂ := pSpec.Message)
        emptySpec0 r.1 (pathMessages path r.2)) x) := by
  have key : ∀ t, simulateQ ((pathBundle (family OStmtIn) (oracleProtocol pSpec) path).answer r)
        (decisionImpl path t) =
      simulateQ (QueryImpl.empty : QueryImpl emptySpec0 Id)
        (OracleInterface.simOracle2 (T₁ := OStmtIn) (T₂ := pSpec.Message)
          emptySpec0 r.1 (pathMessages path r.2) t) := by
    rintro (q | q)
    · exact PEmpty.elim q
    · change simulateQ _ (pathBundleImpl path q) = _
      rw [simulateQ_pathBundleImpl_eq]
      change _ = simulateQ _ (pure _)
      rw [simulateQ_pure]
      rfl
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply key x]
  exact (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) x).symm

end Decision

/-! ### Running the oracle tree -/

section Run

variable {ι : Type} {oSpec : OracleSpec ι}

/-- Answer the challenge queries of the oracle tree with the legacy challenge oracle. -/
abbrev oracleChallengeReindex (oSpec : OracleSpec ι) (pSpec : _root_.ProtocolSpec n)
    [∀ i, OracleInterface (pSpec.Message i)] :
    QueryImpl (oSpec + challengeSpec oracleRoles (oracleProtocol pSpec))
      (OracleComp (oSpec + [pSpec.Challenge]ₒ)) :=
  (oracleLayout pSpec).challengeReindex oSpec

/-- The challenge implementation of the oracle tree induced by a legacy challenge
implementation. -/
abbrev oracleChallengeImpl (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) :
    QueryImpl (challengeSpec oracleRoles (oracleProtocol pSpec)) ProbComp :=
  (oracleLayout pSpec).challengeImpl chImpl

/-- Read an outcome of the plain tree as an outcome of the oracle tree. -/
def toOracleOutcome {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type} {T : Type}
    (r : Outcome plainRoles (protocol pSpec) (fun tr => ProverOut (toOraclePath 0 n _ tr))
      T) :
    Outcome oracleRoles (oracleProtocol pSpec) ProverOut T :=
  ⟨toOraclePath 0 n (Nat.zero_add n) r.1, r.2.1, r.2.2⟩

/-- **A run of the oracle tree is a run of the plain tree.** Against the legacy sampler, the
run of a simulated prover on the oracle tree is the run of its transport on the plain tree,
with the runtime path read back on the oracle tree. -/
theorem runWith_oracleLegacySampler {κ : Type} {spec : OracleSpec κ}
    (F : QueryImpl oSpec (OracleComp spec)) (order : Schedule)
    {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy oSpec (oracleProtocol pSpec) ProverOut)
    (src : (i : pSpec.ChallengeIdx) → OracleComp spec (pSpec.Challenge i)) :
    runWith order (oracleProtocol pSpec) (p.simulate F) (oracleLegacySampler pSpec src) =
      (fun r : (tr : Transcript (protocol pSpec)) × ProverOut (toOraclePath 0 n _ tr)
        × PUnit =>
        (⟨toOraclePath 0 n _ r.1, r.2.1, r.2.2⟩ :
          (tr : OracleTranscript (oracleProtocol pSpec)) × ProverOut tr × PUnit)) <$>
        runWith order (protocol pSpec)
          (Generic.ProverStrategy.simulate F (toPlainFrom .focal 0 n _ p))
          (legacySampler pSpec src) := by
  rw [runWith_toPlainFrom, toPlainFrom_simulate, toPlainFrom_oracleLegacySampler]

/-- The prover-sampler run of the oracle tree, with its queries reindexed, is the focal-first
run against the legacy sampler. -/
theorem simulateQ_oracleChallengeReindex_run
    {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy oSpec (oracleProtocol pSpec) ProverOut) :
    simulateQ (oracleChallengeReindex oSpec pSpec) (TwoParty.Lens.run (oracleProtocol pSpec)
      (p.simulate ⟨fun q => liftM
        ((oSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inl q))⟩)
      (sampler oracleRoles (oracleProtocol pSpec) (fun c =>
        liftM ((oSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inr c))))) =
      runWith .focalFirst (oracleProtocol pSpec) (p.simulate (liftShared oSpec pSpec))
        (oracleLegacySampler pSpec (challengeOracle oSpec pSpec)) := by
  have hl : (⟨fun q => simulateQ (oracleChallengeReindex oSpec pSpec)
      (liftM ((oSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inl q)))⟩ :
        QueryImpl oSpec _) = liftShared oSpec pSpec :=
    QueryImpl.ext fun q => QueryImpl.simulateQ_add_liftM_query_left _ _ q
  have hr : (fun c => simulateQ (oracleChallengeReindex oSpec pSpec)
      (nodeMove 0 n _ c <$> liftM ((oSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query
        (.inr (toOracleNode 0 n _ c))))) =
      legacyDraw (challengeOracle oSpec pSpec) 0 n (Nat.zero_add n) := by
    refine funext fun c => ?_
    rw [simulateQ_map]
    erw [QueryImpl.simulateQ_add_liftM_query_right]
    exact map_oracleLegacyDraw _ 0 n _ c
  rw [Interaction.TwoParty.Lens.run, runWith_toPlainFrom, simulateQ_map, toPlainFrom_simulate,
    toPlainFrom_sampler, simulateQ_runWith_sampler,
      Generic.ProverStrategy.simulate_simulate, hl, hr,
    runWith_oracleLegacySampler]
  rfl

omit Oₘ in
/-- Lifting a shared-oracle program into the legacy ambient spec is simulating it with
`liftShared`. -/
theorem liftComp_eq_simulateQ_liftShared {α : Type} (x : OracleComp oSpec α) :
    liftComp x (oSpec + [pSpec.Challenge]ₒ) = simulateQ (liftShared oSpec pSpec) x := rfl

variable {StmtIn : Type} {StmtOut : Type}
  {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Run an oracle verifier on the oracle tree of a legacy protocol under `order`, in the legacy
query monad. The prover runs against the legacy sampler, with its queries to `oSpec` passed to
the left summand. The decision and the output map read the input data and the oracle messages of
the actual run, as in `Interactive.OracleVerifier.run`. -/
def oracleObserveWith (order : Schedule)
    (V : Interactive.OracleVerifier (oracleProtocol pSpec) StmtIn StmtOut inputOracles
      outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy oSpec (oracleProtocol pSpec) ProverOut) :
    OracleComp (oSpec + [pSpec.Challenge]ₒ)
      (Outcome oracleRoles (oracleProtocol pSpec) ProverOut
        (Interactive.OracleVerifier.Output StmtOut outputOracles)) := do
  let r ← runWith order (oracleProtocol pSpec) (p.simulate (liftShared oSpec pSpec))
    (oracleLegacySampler pSpec (challengeOracle oSpec pSpec))
  let view := toView (oracleProtocol pSpec) r.1
  let pathData : (pathBundle inputOracles (oracleProtocol pSpec) view.path).Data :=
    (data, viewMessages (oracleProtocol pSpec) r.1)
  pure ⟨r.1, r.2.1, (V.verifyWith stmt view pathData).map fun t =>
    (t, (V.outputMap stmt view).f pathData)⟩

/-- **Challenge reindexing of an oracle run.** The run of an oracle verifier on a legacy
protocol's oracle tree, with its challenges answered by the legacy challenge oracle, is the
focal-first oracle outcome. -/
theorem simulateQ_oracleVerifier_run
    (V : Interactive.OracleVerifier (oracleProtocol pSpec) StmtIn StmtOut inputOracles
      outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy oSpec (oracleProtocol pSpec) ProverOut) :
    simulateQ (oracleChallengeReindex oSpec pSpec) (V.run stmt data p) =
      oracleObserveWith .focalFirst V stmt data p := by
  rw [Interactive.OracleVerifier.run_eq, oracleObserveWith, simulateQ_bind,
    simulateQ_oracleChallengeReindex_run]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr, out, u⟩
  rw [simulateQ_pure]

omit Oₘ in
/-- Answering the prover's queries through `F` inside the run of an oracle verifier is the run
against the prover simulated by `F`. -/
theorem simulateQ_oracleVerifier_run_simulate {κ : Type} {spec : OracleSpec κ}
    {protocol : OracleProtocolSpec} (F : QueryImpl oSpec (OracleComp spec))
    (V : Interactive.OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) {ProverOut : OracleTranscript protocol → Type}
    (p : Interactive.OracleProverStrategy oSpec protocol ProverOut) :
    simulateQ (QueryImpl.add
        (⟨fun q => simulateQ ⟨fun t => liftM
          ((spec + challengeSpec oracleRoles protocol).query (.inl t))⟩ (F q)⟩ :
          QueryImpl oSpec (OracleComp (spec + challengeSpec oracleRoles protocol)))
        (⟨fun c => liftM ((spec + challengeSpec oracleRoles protocol).query (.inr c))⟩ :
          QueryImpl (challengeSpec oracleRoles protocol)
            (OracleComp (spec + challengeSpec oracleRoles protocol))))
        (V.run stmt data p) =
      V.run stmt data (p.simulate F) := by
  rw [Interactive.OracleVerifier.run_eq, Interactive.OracleVerifier.run_eq, simulateQ_bind,
    simulateQ_run_simulate_sampler, Generic.ProverStrategy.simulate_simulate]
  simp only [simulateQ_spec_query]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr, out, u⟩
  rw [simulateQ_pure]

end Run

/-! ### Experiments with no shared oracle -/

section Experiments

variable {κ : Type} {chal : OracleSpec κ}

/-- A world whose handler keeps its state fixed contributes only its initial draw to an
experiment, so the experiment has the distribution of the program with every query answered
directly. -/
theorem evalDist_experiment_prod_of_impl_eq {κ' : Type} {spec : OracleSpec κ'}
    (world : StatefulOracle unifSpec spec) (g : QueryImpl spec ProbComp)
    (hg : world.impl = g.liftTarget (StateT world.State ProbComp))
    (chImpl : QueryImpl chal ProbComp) {α : Type} [MeasurableSpace α]
    (program : OracleComp (spec + chal) α) :
    𝒟[(world.prod (.ofStateless chImpl)).experiment
        (liftComp program (unifSpec + (spec + chal)))] =
      𝒟[simulateQ (g + chImpl) program] := by
  have handler : world.impl.addLift chImpl =
      (g + chImpl).liftTarget (StateT world.State ProbComp) := by
    rw [hg]
    ext (q | q) : 1 <;> rfl
  rw [StatefulOracle.experiment_prod_ofStateless, handler, simulateQ_liftTarget]
  have run : world.runGame (liftM (simulateQ (g + chImpl) program) :
      StateT world.State ProbComp α) =
      world.init >>= fun _ => simulateQ (g + chImpl) program := by
    simp [StatefulOracle.runGame]
  rw [run]
  exact OracleComp.evalDist_bind_const _ _

/-- A world over the empty spec `[]ₒ` answers no query, so an experiment that pairs it with a
stateless challenge handler has the distribution of the program with its challenges answered by
the handler. -/
theorem evalDist_experiment_prod_emptySpec0 (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl chal ProbComp) {α : Type} [MeasurableSpace α]
    (program : OracleComp (emptySpec0 + chal) α) :
    𝒟[(world.prod (.ofStateless chImpl)).experiment
        (liftComp program (unifSpec + (emptySpec0 + chal)))] =
      𝒟[simulateQ (QueryImpl.empty (m := ProbComp) + chImpl) program] :=
  evalDist_experiment_prod_of_impl_eq world QueryImpl.empty
    (QueryImpl.ext fun q => PEmpty.elim q) chImpl program

/-- `evalDist_experiment_prod_emptySpec0` for the world with the coins passed through. -/
theorem evalDist_experiment_withImports_emptySpec0 (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl chal ProbComp) {α : Type} [MeasurableSpace α]
    (program : OracleComp ((unifSpec + emptySpec0) + chal) α) :
    𝒟[(world.withImports.prod (.ofStateless chImpl)).experiment
        (liftComp program (unifSpec + ((unifSpec + emptySpec0) + chal)))] =
      𝒟[simulateQ ((QueryImpl.id' unifSpec + QueryImpl.empty (m := ProbComp)) + chImpl)
        program] :=
  evalDist_experiment_prod_of_impl_eq world.withImports _
    (QueryImpl.ext fun q => by
      rcases q with q | q
      · rfl
      · exact PEmpty.elim q) chImpl program

end Experiments

/-! ### Execution of an embedded legacy oracle reduction -/

section Embedded

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]

/-- The common result of an oracle run: forget a rejected run, and decode the transcript of an
accepted one. The result keeps the prover's output statement, output oracle data and witness, and
the verifier's output statement and output oracle data. -/
def oracleFinalize
    (r : Outcome oracleRoles (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (StmtOut × (∀ i, OStmtOut i))) :
    LegacyResult pSpec (StmtOut × (∀ i, OStmtOut i)) WitOut :=
  r.2.2.map fun t => ((oracleDecode pSpec r.1, r.2.1), t)

omit Oₛₒ in
/-- Finalizing a plain outcome read on the oracle tree is finalizing the plain outcome. -/
theorem oracleFinalize_toOracleOutcome
    (r : Outcome plainRoles (protocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (StmtOut × (∀ i, OStmtOut i))) :
    oracleFinalize (toOracleOutcome (ProverOut := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut)
      r) = finalize r := by
  simp only [oracleFinalize, toOracleOutcome, finalize, oracleDecode_toOraclePath]

/-- The decision of the embedded oracle verifier on the actual oracle messages of a run is the
value of legacy `verify` on the decoded challenges, with message and input-oracle queries answered
from the decoded messages and the input data. -/
theorem embedOracleVerifier_verifyWith
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) (tr : OracleTranscript (oracleProtocol pSpec)) :
    (embedOracleVerifier V).verifyWith stmt (toView _ tr) (oStmt, viewMessages _ tr) =
      emptyValue (simulateQ (OracleInterface.simOracle2 emptySpec0 oStmt
        (oracleDecode pSpec tr).messages)
          (V.verify stmt (oracleDecode pSpec tr).challenges).run) := by
  refine (simulateQ_decisionImpl _ (oStmt, viewMessages _ tr) _).trans ?_
  rw [viewChallenges_toView]
  exact congrArg (fun m => emptyValue (simulateQ (OracleInterface.simOracle2 emptySpec0 oStmt m)
      (V.verify stmt (oracleDecode pSpec tr).challenges).run)) (pathMessages_viewMessages tr)

/-- The output data of the embedded oracle verifier on the actual oracle messages of a run are the
legacy materialized output on the decoded transcript. -/
theorem embedOracleVerifier_outputMap_f
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) (tr : OracleTranscript (oracleProtocol pSpec)) :
    ((embedOracleVerifier V).outputMap stmt (toView _ tr)).f
        (oStmt, viewMessages _ tr) =
      V.materializeOutput (oracleDecode pSpec tr).challenges oStmt
        (oracleDecode pSpec tr).messages := by
  change V.materializeOutput (viewChallenges (toView _ tr)) oStmt
    (pathMessages _ (viewMessages _ tr)) = _
  rw [viewChallenges_toView, pathMessages_viewMessages]

/-- The oracle outcome of the embedded oracle verifier is the plain outcome of any plain verifier
whose decision returns the value of the legacy decision, against the transported prover. -/
private theorem oracleObserveWith_embed_of_verify {κ : Type} {spec : OracleSpec κ}
    (order : Schedule) (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (V' : Interactive.Verifier spec (protocol pSpec) (StmtIn × (∀ i, OStmtIn i))
      (StmtOut × (∀ i, OStmtOut i)))
    (hV : ∀ stmt tr, (V'.verify stmt tr).run =
      pure (emptyValue ((embedVerifier V.toVerifier).verify stmt tr).run))
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i)
    {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy spec (oracleProtocol pSpec) ProverOut) :
    oracleObserveWith order (embedOracleVerifier V) stmt oStmt p =
      toOracleOutcome <$> observeWith order V' (stmt, oStmt)
        (toPlainFrom .focal 0 n (Nat.zero_add n) p) := by
  rw [oracleObserveWith, runWith_oracleLegacySampler, observeWith, bind_map_left]
  refine Eq.trans ?_ (map_bind (m := OracleComp (spec + [pSpec.Challenge]ₒ)) _ _ _).symm
  refine bind_congr fun r => ?_
  dsimp only
  rw [embedOracleVerifier_verifyWith, embedOracleVerifier_outputMap_f, hV]
  simp only [liftComp_pure, oracleDecode_toOraclePath, embedVerifier_verify]
  change _ = pure (toOracleOutcome ⟨r.1, r.2.1, emptyValue (Option.map _ <$> _)⟩)
  rw [emptyValue_map]
  rfl

/-- **Oracle execution as plain execution.** Under every schedule, the oracle outcome of
the embedded oracle verifier is the plain outcome of the legacy verifier read as a plain
verifier (`OracleVerifier.toVerifier`), against the transported prover, with the runtime path
read back on the oracle tree. -/
theorem oracleObserveWith_embed (order : Schedule)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy emptySpec0 (oracleProtocol pSpec) ProverOut) :
    oracleObserveWith order (embedOracleVerifier V) stmt oStmt p =
      toOracleOutcome <$> observeWith order (embedVerifier V.toVerifier) (stmt, oStmt)
        (toPlainFrom .focal 0 n (Nat.zero_add n) p) :=
  oracleObserveWith_embed_of_verify order V _ (fun _ _ => eq_pure_emptyValue _) stmt oStmt p

/-- The oracle outcome of the embedded oracle verifier against a prover with private coins is the
plain outcome of the legacy verifier lifted to the coins, against the transported prover. The
equality holds for either schedule. -/
theorem oracleObserveWith_embed_coins (order : Schedule)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy (unifSpec + emptySpec0) (oracleProtocol pSpec)
      ProverOut) :
    oracleObserveWith order (embedOracleVerifier V) stmt oStmt p =
      toOracleOutcome <$> observeWith order
        (embedVerifier (V.toVerifier.liftOracles (targetSpec := unifSpec + emptySpec0)))
        (stmt, oStmt) (toPlainFrom .focal 0 n (Nat.zero_add n) p) :=
  oracleObserveWith_embed_of_verify order V
    (embedVerifier (V.toVerifier.liftOracles (targetSpec := unifSpec + emptySpec0)))
    (fun _ _ => liftComp_emptySpec0 (unifSpec + emptySpec0) _) stmt oStmt p

omit Oₛᵢ Oₛₒ in
/-- The transported embedded oracle prover is the embedded plain prover of the same legacy
prover, started on the input statement paired with its oracle data. -/
theorem toPlainFrom_embedOracleProver {WitIn WitOut : Type}
    (P : _root_.OracleProver oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    toPlainFrom .focal 0 n (Nat.zero_add n) (embedOracleProver P stmt oStmt wit) =
      embedProver P (stmt, oStmt) wit :=
  toPlainFrom_embedOracleFrom P 0 n (Nat.zero_add n) _

/-- **Execution correspondence for oracle reductions.** Under the counterpart-first schedule,
the finalized oracle outcome of the embedded oracle reduction is the legacy oracle
reduction's execution. The legacy layer's transcript is decoded from the runtime path of the
oracle tree; the output statement and output oracle data are the oracle verifier's
`verify` result and output map. -/
theorem oracleFinalize_observeWith_counterpartFirst
    {WitIn WitOut : Type}
    (R : _root_.OracleReduction emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    oracleFinalize <$> oracleObserveWith .counterpartFirst (embedOracleVerifier R.verifier) stmt
        oStmt (embedOracleProver R.prover stmt oStmt wit) = (R.run stmt oStmt wit).run := by
  rw [oracleObserveWith_embed, toPlainFrom_embedOracleProver,
    _root_.OracleReduction.run_eq_run_reduction,
    ← finalize_observeWith_counterpartFirst R.toReduction (stmt, oStmt) wit]
  refine (comp_map (f := OracleComp (emptySpec0 + [pSpec.Challenge]ₒ))
    (toOracleOutcome (ProverOut := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut))
    oracleFinalize _).symm.trans ?_
  exact congrArg (· <$> _) (funext fun r => oracleFinalize_toOracleOutcome r)

/-- For the embedded legacy oracle prover `P` with pure challenge slots, the focal-first and
counterpart-first schedules give the same oracle outcome. -/
theorem oracleObserveWith_focalFirst_eq {WitIn WitOut : Type}
    (P : _root_.OracleProver emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (hP : PureChallengeSlots P)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    oracleObserveWith .focalFirst (embedOracleVerifier V) stmt oStmt
        (embedOracleProver P stmt oStmt wit) =
      oracleObserveWith .counterpartFirst (embedOracleVerifier V) stmt oStmt
        (embedOracleProver P stmt oStmt wit) := by
  rw [oracleObserveWith_embed, oracleObserveWith_embed, toPlainFrom_embedOracleProver]
  exact congrArg _ (observeWith_focalFirst_eq P hP _ (stmt, oStmt) wit)

/-- **Execution correspondence for oracle reductions as program equality.** When the honest
prover's challenge slots are pure, reindexing the challenges of the finalized run of the
embedded oracle verifier against the embedded oracle prover gives the legacy oracle reduction's
execution. -/
theorem simulateQ_oracleFinalize_run {WitIn WitOut : Type}
    (R : _root_.OracleReduction emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (hP : PureChallengeSlots R.prover) (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i)
    (wit : WitIn) :
    simulateQ (oracleChallengeReindex emptySpec0 pSpec)
        (oracleFinalize <$> (embedOracleVerifier R.verifier).run stmt oStmt
          (embedOracleProver R.prover stmt oStmt wit)) =
      (R.run stmt oStmt wit).run := by
  rw [simulateQ_map, simulateQ_oracleVerifier_run, oracleObserveWith_focalFirst_eq _ hP]
  exact oracleFinalize_observeWith_counterpartFirst R stmt oStmt wit

/-- **Oracle execution as plain execution, reindexed.** Reindexing the challenges of a run of
the embedded oracle verifier gives the reindexed plain run of the legacy verifier read as a
plain verifier, against the transported prover, with the path read back on the oracle tree. -/
theorem simulateQ_embedOracleVerifier_run
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy emptySpec0 (oracleProtocol pSpec) ProverOut) :
    simulateQ (oracleChallengeReindex emptySpec0 pSpec)
        ((embedOracleVerifier V).run stmt oStmt p) =
      toOracleOutcome <$> simulateQ (challengeReindex emptySpec0 pSpec)
        ((embedVerifier V.toVerifier).run (stmt, oStmt)
          (toPlainFrom .focal 0 n (Nat.zero_add n) p)) := by
  rw [simulateQ_oracleVerifier_run, oracleObserveWith_embed, simulateQ_verifier_run]

variable {σ : Type}

/-- **Oracle experiments as plain experiments.** Every statistic of the run of the embedded
oracle verifier, in the experiment with the reindexed legacy challenge implementation, is the
same statistic of the plain run of the legacy verifier read as a plain verifier, against the
transported prover. -/
theorem experiment_embedOracleVerifier_run (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy emptySpec0 (oracleProtocol pSpec) ProverOut) {β : Type}
    (f : Outcome oracleRoles (oracleProtocol pSpec) ProverOut
      (StmtOut × (∀ i, OStmtOut i)) → β) :
    (world.prod (.ofStateless (oracleChallengeImpl chImpl))).experiment
        (liftComp (f <$> (embedOracleVerifier V).run stmt oStmt p) _) =
      (world.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (liftComp ((f ∘ toOracleOutcome) <$>
          (embedVerifier V.toVerifier).run (stmt, oStmt)
            (toPlainFrom .focal 0 n (Nat.zero_add n) p)) _) := by
  rw [Layout.experiment_challengeReindex, experiment_challengeReindex, simulateQ_map,
    simulateQ_map]
  erw [simulateQ_embedOracleVerifier_run]
  exact congrArg (fun p => (world.prod (.ofStateless chImpl)).experiment (liftComp p _))
    (comp_map (f := OracleComp (emptySpec0 + [pSpec.Challenge]ₒ)) toOracleOutcome f _).symm

/-- The two schedules of the oracle outcome of the embedded oracle verifier have the same
distribution from every shared state. -/
theorem distEqFrom_oracleObserveWith (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy emptySpec0 (oracleProtocol pSpec) ProverOut) :
    DistEqFrom impl chImpl (oracleObserveWith .focalFirst (embedOracleVerifier V) stmt oStmt p)
      (oracleObserveWith .counterpartFirst (embedOracleVerifier V) stmt oStmt p) := by
  rw [oracleObserveWith_embed, oracleObserveWith_embed]
  exact (distEqFrom_observeWith impl chImpl _ _ _).map _

/-- **Oracle outcome transfer.** For every prover, the oracle outcome under the
reindexed challenge implementation has the distribution of the counterpart-first oracle
outcome. -/
theorem experiment_oracleVerifier_run_evalDistEq (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy emptySpec0 (oracleProtocol pSpec) ProverOut) {β : Type}
    (f : Outcome oracleRoles (oracleProtocol pSpec) ProverOut
      (StmtOut × (∀ i, OStmtOut i)) → β) :
    (world.prod (.ofStateless (oracleChallengeImpl chImpl))).experiment
        (liftComp (f <$> (embedOracleVerifier V).run stmt oStmt p) _) =ᵈ
      (world.prod (.ofStateless chImpl)).experiment
        (liftComp
          (f <$> oracleObserveWith .counterpartFirst (embedOracleVerifier V) stmt oStmt p) _) := by
  rw [oracleChallengeImpl, Layout.experiment_challengeReindex, simulateQ_map,
    simulateQ_oracleVerifier_run]
  exact experiment_prod_ofStateless_evalDistEq world chImpl chImpl
    ((distEqFrom_oracleObserveWith world.impl chImpl V stmt oStmt p).map f)

/-- **Execution correspondence for oracle reductions in distribution.** The finalized run of
the embedded oracle verifier against the embedded oracle prover, with challenges drawn by the
reindexed legacy challenge implementation, has the distribution of the legacy oracle reduction's
execution. -/
theorem experiment_oracleFinalize_run_evalDistEq {WitIn WitOut : Type}
    (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (R : _root_.OracleReduction emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    (world.prod (.ofStateless (oracleChallengeImpl chImpl))).experiment
        (liftComp (oracleFinalize <$> (embedOracleVerifier R.verifier).run stmt oStmt
          (embedOracleProver R.prover stmt oStmt wit)) _) =ᵈ
      (world.prod (.ofStateless chImpl)).experiment (liftComp (R.run stmt oStmt wit).run _) := by
  rw [← oracleFinalize_observeWith_counterpartFirst]
  exact experiment_oracleVerifier_run_evalDistEq world chImpl _ stmt oStmt _ oracleFinalize

/-- **Execution correspondence for oracle reductions as measures.** For every measurable
structure on the legacy result, the output measure of the finalized embedded run equals the
output measure of the legacy oracle reduction's execution. -/
theorem evalDist_experiment_oracleFinalize_run {WitIn WitOut : Type}
    [MeasurableSpace (LegacyResult pSpec (StmtOut × (∀ i, OStmtOut i)) WitOut)]
    (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (R : _root_.OracleReduction emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (wit : WitIn) :
    𝒟[(world.prod (.ofStateless (oracleChallengeImpl chImpl))).experiment
        (liftComp (oracleFinalize <$> (embedOracleVerifier R.verifier).run stmt oStmt
          (embedOracleProver R.prover stmt oStmt wit)) _)] =
      𝒟[(world.prod (.ofStateless chImpl)).experiment (liftComp (R.run stmt oStmt wit).run _)] :=
  (experiment_oracleFinalize_run_evalDistEq world chImpl R stmt oStmt wit).evalDist_eq

end Embedded

end Interactive.Legacy
