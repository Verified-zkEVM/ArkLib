/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Legacy.OracleReduction
public import ArkLib.Interactive.Execution
public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Interactive.Security.Extractor
public import ArkLib.OracleReduction.Execution
public import ArkLib.OracleReduction.Security.Basic

/-!
# Execution of embedded legacy reductions

This file runs interaction-layer parties on the tree of a legacy protocol in the legacy ambient
monad `OracleComp (oSpec + [pSpec.Challenge]ₒ)`: the prover's shared-oracle queries go to the
left summand, and the sampler draws each challenge from the legacy challenge oracle. The
interaction-layer experiments add a leading coin slot before the world and challenge slots.
Verifier embeddings place verifier queries in the world slot.
-/

@[expose] public section

namespace Interactive.Legacy

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec ProtocolSpec

variable {ι : Type} {oSpec : OracleSpec ι} {n : ℕ} {pSpec : ProtocolSpec n}

/-- Send shared-oracle queries to the left summand of the legacy ambient spec. -/
def liftShared (oSpec : OracleSpec ι) (pSpec : ProtocolSpec n) :
    QueryImpl oSpec (OracleComp (oSpec + [pSpec.Challenge]ₒ)) :=
  (QueryImpl.id' (oSpec + [pSpec.Challenge]ₒ)).restrictLeft

/-- Simulating a shared-oracle program with `liftShared` lifts it into the legacy ambient spec. -/
theorem simulateQ_liftShared {α : Type} (x : OracleComp oSpec α) :
    simulateQ (liftShared oSpec pSpec) x = (liftM x : OracleComp (oSpec + [pSpec.Challenge]ₒ) α) :=
  rfl

/-- The fold of legacy rounds `k, …, n - 1` from a transcript and state before round `k`. -/
def foldFrom {StmtIn WitIn StmtOut WitOut : Type}
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    (k m : ℕ) → (h : k + m = n) →
    pSpec.Transcript ⟨k, by omega⟩ × P.PrvState ⟨k, by omega⟩ →
    OracleComp (oSpec + [pSpec.Challenge]ₒ)
      (pSpec.Transcript (Fin.last n) × P.PrvState (Fin.last n))
  | k, 0, h, x => pure (cast (by
      have : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
      rw [this]) x)
  | k, m + 1, h, x => P.processRound ⟨k, by omega⟩ (pure x) >>= foldFrom P (k + 1) m (by omega)

/-- The legacy run to the last round is the run to round `k` followed by `foldFrom` from round
`k`. -/
theorem runToRound_last_eq_bind {StmtIn WitIn StmtOut WitOut : Type}
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    (m k : ℕ) → (h : k + m = n) →
    P.runToRound (Fin.last n) stmt wit =
      P.runToRound ⟨k, by omega⟩ stmt wit >>= foldFrom P k m h
  | 0, k, h => by
    subst h
    simp only [foldFrom, cast_eq]
    exact (bind_pure _).symm
  | m + 1, k, h => by
    rw [runToRound_last_eq_bind P stmt wit m (k + 1) (by omega)]
    have := Prover.runToRound_succ (⟨k, by omega⟩ : Fin n) stmt wit P
    simp only [Fin.succ_mk, Fin.castSucc_mk] at this
    rw [this, Prover.processRound_bind, bind_assoc]
    rfl


section Node

variable {StmtIn WitIn StmtOut WitOut : Type}

/-- At a plain message node, the sampler's end returns, without effect, the sampler's end on the
subtree chosen by the message. -/
theorem samplerEnd_message {M : Type → Type} [Monad M] (T : Type)
    (rest : PlainPoly.B (plainPos .P_to_V T) → Protocol)
    (draw : (c : ChallengeNode plainRoles (.liftBind (plainPos .P_to_V T) rest)) →
      M (challengeSpec plainRoles (.liftBind (plainPos .P_to_V T) rest) c)) :
    samplerEnd plainRoles (.liftBind (plainPos .P_to_V T) rest) draw =
      pure (fun x => samplerEnd plainRoles (rest (plainRoles.toFunB _ x))
        (fun c => draw ⟨.inr ⟨plainRoles.toFunB _ x, c.val⟩, c.property⟩)) := rfl

/-- At a plain challenge node, the sampler's end draws the challenge with `draw` and pairs it
with the sampler's end on the subtree it chooses. -/
theorem samplerEnd_challenge {M : Type → Type} [Monad M] (T : Type)
    (rest : PlainPoly.B (plainPos .V_to_P T) → Protocol)
    (draw : (c : ChallengeNode plainRoles (.liftBind (plainPos .V_to_P T) rest)) →
      M (challengeSpec plainRoles (.liftBind (plainPos .V_to_P T) rest) c)) :
    samplerEnd plainRoles (.liftBind (plainPos .V_to_P T) rest) draw =
      (fun x => ⟨x, samplerEnd plainRoles (rest (plainRoles.toFunB _ x))
        (fun c => draw ⟨.inr ⟨plainRoles.toFunB _ x, c.val⟩, c.property⟩)⟩) <$>
        draw ⟨.inl ⟨⟩, rfl⟩ := rfl

/-- One counterpart-first exchange at round `j` is one legacy `processRound`. The lemma holds for
every direction `D` and therefore applies at the node `plainPos (pSpec.dir j) _` of the tree. -/
theorem step_counterpartFirst_roundSlot {β : Type}
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n)
    (D : Direction) (hD : pSpec.dir j = D)
    (rest : PlainPoly.B (plainPos D (pSpec.«Type» j)) → Protocol)
    (draw : (c : ChallengeNode plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest)) →
      OracleComp (oSpec + [pSpec.Challenge]ₒ)
        (challengeSpec plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest) c))
    (hdraw : ∀ hc, draw ⟨.inl ⟨⟩, hc⟩ = (plainMoveEquiv D _).symm <$>
      challengeOracle oSpec pSpec ⟨j, hD.trans (dir_eq_of_owner hc)⟩)
    (st : P.PrvState j.castSucc) (pre : pSpec.Transcript j.castSucc)
    (F : pSpec.Transcript j.succ × P.PrvState j.succ →
      OracleComp (oSpec + [pSpec.Challenge]ₒ) β)
    (K : (x : Move plainRoles (plainPos D (pSpec.«Type» j))) → P.PrvState j.succ →
      Counterpart plainRoles (OracleComp (oSpec + [pSpec.Challenge]ₒ))
        (rest (plainRoles.toFunB _ x)) (fun _ => PUnit) →
      OracleComp (oSpec + [pSpec.Challenge]ₒ) β)
    (hK : ∀ x st', K x st' (sampler plainRoles (rest (plainRoles.toFunB _ x))
      (fun c => draw ⟨.inr ⟨plainRoles.toFunB _ x, c.val⟩, c.property⟩)) =
        F (pre.concat (plainMoveEquiv D _ x), st')) :
    step (owner plainRoles (plainPos D (pSpec.«Type» j))) .counterpartFirst
        (simulateQ (liftShared oSpec pSpec) (roundSlot P j D hD st))
        (sampler plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest) draw) K =
      P.processRound j (pure (pre, st)) >>= F := by
  dsimp only [sampler, PureEnd.toStrategy] at hK
  cases D with
  | P_to_V =>
    rw [Prover.processRound_of_dir_eq_P_to_V j hD]
    dsimp only [roundSlot, step, Schedule.seq, sampler, PureEnd.toStrategy,
      PureEnd.mapOutput, owner_plainPos_P_to_V]
    simp only [samplerEnd_message, simulateQ_map, simulateQ_liftShared, bind_map_left,
      LawfulMonad.pure_bind, bind_assoc]
    refine bind_congr fun a => ?_
    exact hK a.1 a.2
  | V_to_P =>
    rw [Prover.processRound_of_dir_eq_V_to_P j hD]
    dsimp only [roundSlot, step, Schedule.seq, sampler, PureEnd.toStrategy,
      PureEnd.mapOutput, owner_plainPos_V_to_P]
    rw [samplerEnd_challenge]
    erw [hdraw]
    simp only [LawfulMonad.pure_bind, bind_assoc]
    erw [bind_map_left, bind_map_left, bind_map_left]
    refine bind_congr fun c => bind_congr fun a => ?_
    exact hK _ _


/-- With no rounds left, the sampler from round `k` returns `⟨⟩` without effect. -/
theorem samplerFrom_zero {M : Type → Type} [Monad M]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) (k : ℕ) (h : k + 0 = n) :
    samplerFrom src k 0 h = (pure ⟨⟩ : M PUnit) := rfl

/-- A counterpart-first run whose first node is round `j`, with the embedded slot and a sampler
whose draw at this node is the legacy challenge, is `processRound j` followed by the rest. -/
theorem runWith_roundSlot {β Out : Type}
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n)
    (D : Direction) (hD : pSpec.dir j = D)
    (rest : PlainPoly.B (plainPos D (pSpec.«Type» j)) → Protocol)
    (q : (x : Move plainRoles (plainPos D (pSpec.«Type» j))) → P.PrvState j.succ →
      Interactive.Generic.Prover plainRoles oSpec (rest (plainRoles.toFunB _ x)) (fun _ => Out))
    (draw : (c : ChallengeNode plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest)) →
      OracleComp (oSpec + [pSpec.Challenge]ₒ)
        (challengeSpec plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest) c))
    (hdraw : ∀ hc, draw ⟨.inl ⟨⟩, hc⟩ = (plainMoveEquiv D _).symm <$>
      challengeOracle oSpec pSpec ⟨j, hD.trans (dir_eq_of_owner hc)⟩)
    (st : P.PrvState j.castSucc) (pre : pSpec.Transcript j.castSucc)
    (G : ((_ : Generic.Transcript plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest)) × Out ×
      PUnit) → OracleComp (oSpec + [pSpec.Challenge]ₒ) β)
    (F : pSpec.Transcript j.succ × P.PrvState j.succ →
      OracleComp (oSpec + [pSpec.Challenge]ₒ) β)
    (hK : ∀ x st', (runWith .counterpartFirst (rest (plainRoles.toFunB _ x))
        (Generic.Prover.simulate (liftShared oSpec pSpec) (q x st'))
        (sampler plainRoles (rest (plainRoles.toFunB _ x))
          (fun c => draw ⟨.inr ⟨plainRoles.toFunB _ x, c.val⟩, c.property⟩)) >>=
        fun r => G ⟨⟨x, r.1⟩, r.2⟩) = F (pre.concat (plainMoveEquiv D _ x), st')) :
    (runWith .counterpartFirst (.liftBind (plainPos D (pSpec.«Type» j)) rest)
        (Generic.Prover.simulate (liftShared oSpec pSpec)
          (Choice.map .focal _ q <$> roundSlot P j D hD st))
        (sampler plainRoles _ draw) >>= G) =
      P.processRound j (pure (pre, st)) >>= F := by
  rw [Interaction.TwoParty.Lens.runWith_node]
  simp only [interaction]
  rw [step_bind, Generic.Prover.simulate_node, step_map_left, simulateQ_map,
    step_map_left]
  refine step_counterpartFirst_roundSlot P j D hD rest draw hdraw st pre F _ fun x st' => ?_
  simp only [bind_assoc, LawfulMonad.pure_bind]
  exact hK x st'

/-- Counterpart-first execution of an embedded legacy prover from round `k` is the legacy fold
of the remaining rounds followed by `output`, for any continuation of the decoded result. -/
theorem runWith_embedFrom {β : Type}
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (g : FullTranscript pSpec → StmtOut × WitOut → OracleComp (oSpec + [pSpec.Challenge]ₒ) β) :
    (m k : ℕ) → (h : k + m = n) → (pre : pSpec.Transcript ⟨k, by omega⟩) →
    (st : P.PrvState ⟨k, by omega⟩) →
    (runWith .counterpartFirst (suffix pSpec k m h)
        (Generic.Prover.simulate (liftShared oSpec pSpec) (embedFrom P k m h st))
        (samplerFrom (challengeOracle oSpec pSpec) k m h) >>=
      fun r => g (decodePlainFrom pSpec k m h pre r.1) r.2.1) =
    foldFrom P k m h (pre, st) >>= fun x => liftM (P.output x.2) >>= g x.1
  | 0, k, h, pre, st => by
    subst h
    change (runWith .counterpartFirst (Pure.pure PUnit.unit) _ _ >>= _) = _
    erw [runWith_done]
    simp only [foldFrom, embedFrom, cast_eq, Schedule.seq]
    erw [samplerFrom_zero, LawfulMonad.pure_bind, bind_assoc]
    simp only [LawfulMonad.pure_bind]
    rfl
  | m + 1, k, h, pre, st => by
    change _ = (P.processRound ⟨k, by omega⟩ (pure (pre, st)) >>=
      foldFrom P (k + 1) m (by omega)) >>= _
    rw [bind_assoc]
    exact runWith_roundSlot P ⟨k, by omega⟩ _ rfl (fun _ => suffix pSpec (k + 1) m (by omega))
      (fun _ st' => embedFrom P (k + 1) m (by omega) st') _ (fun _ => rfl) st pre _ _
      (fun x st' => runWith_embedFrom P g m (k + 1) (by omega) _ st')

end Node

/-! ### The common outcome -/

section Outcome

variable {StmtIn WitIn StmtOut WitOut : Type}
  {StmtOutAt : Path (protocol pSpec) → Type}

/-- Run an embedded interaction under `order`, in the legacy query monad, against a prover on the
plain tree, then decide. The challenge oracle is the legacy `[pSpec.Challenge]ₒ`. -/
def observeWith (order : Schedule)
    (V : Interactive.Verifier oSpec (protocol pSpec) StmtIn StmtOutAt)
    (stmt : StmtIn) {ProverOut : Generic.Transcript plainRoles (protocol pSpec) → Type}
    (p : Interactive.Generic.Prover plainRoles oSpec (protocol pSpec) ProverOut) :
    OracleComp (oSpec + [pSpec.Challenge]ₒ)
      (Outcome plainRoles (protocol pSpec) ProverOut StmtOutAt) := do
  let r ← runWith order (protocol pSpec) (p.simulate (liftShared oSpec pSpec))
    (legacySampler pSpec (challengeOracle oSpec pSpec))
  let verdict ← liftComp (V.decide stmt (Generic.Transcript.path r.1)
    (toPlainView _ r.1)).run (oSpec + [pSpec.Challenge]ₒ)
  pure ⟨r.1, r.2.1, verdict⟩

/-- The legacy result of a plain reduction: the prover's transcript and outputs with the
verifier's output statement, or `none` when the verifier rejects. -/
abbrev LegacyResult (pSpec : ProtocolSpec n) (StmtOut WitOut : Type) :=
  Option ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut)

/-- Forget the rejected run and decode the transcript of an accepted one. -/
def finalize
    (r : Outcome plainRoles (protocol pSpec) (fun _ => StmtOut × WitOut) (fun _ => StmtOut)) :
    LegacyResult pSpec StmtOut WitOut :=
  r.2.2.map fun t => ((decode pSpec r.1, r.2.1), t)

/-- The legacy run to round `0` returns the empty transcript and the prover's input state. -/
theorem runToRound_zero (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    P.runToRound 0 stmt wit = pure (default, P.input (stmt, wit)) := rfl

/-- The legacy prover run is the fold of every round followed by `output`. -/
theorem prover_run_eq_foldFrom (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    P.run stmt wit = foldFrom P 0 n (Nat.zero_add n) (default, P.input (stmt, wit)) >>=
      fun x => liftM (P.output x.2) >>= fun o => pure (x.1, o) := by
  rw [_root_.Prover.run, runToRound_last_eq_bind P stmt wit n 0 (Nat.zero_add n)]
  erw [runToRound_zero, LawfulMonad.pure_bind]
  rfl

/-- **Execution correspondence.** For every protocol shape, counterpart-first execution of an
embedded legacy reduction is the legacy run, after finalization, as programs in the legacy query
monad. -/
theorem finalize_observeWith_counterpartFirst
    (R : _root_.Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn)
    (wit : WitIn) :
    finalize <$> observeWith .counterpartFirst (embedVerifier R.verifier) stmt
        (embedProver R.prover stmt wit) = (R.run stmt wit).run := by
  rw [_root_.Reduction.run_run_eq_bind, prover_run_eq_foldFrom]
  refine (Eq.trans ?_ (runWith_embedFrom R.prover (fun tr o =>
      liftComp (R.verifier.verify stmt tr).run (oSpec + [pSpec.Challenge]ₒ) >>=
        fun v => pure (v.map fun t => ((tr, o), t)))
    n 0 (Nat.zero_add n) default (R.prover.input (stmt, wit)))).trans ?_
  · rw [observeWith, map_eq_bind_pure_comp]
    simp only [bind_assoc, LawfulMonad.pure_bind]
    refine bind_congr fun r => bind_congr fun v => ?_
    rfl
  · erw [bind_assoc]
    refine bind_congr fun x => ?_
    erw [bind_assoc]
    refine bind_congr fun o => ?_
    erw [LawfulMonad.pure_bind]
    rfl

end Outcome

/-! ### Exchanging slots in distribution -/

section Exchange

variable {κ σ : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}

/-- Interpret legacy queries in the ambient state and answer challenges with a stateless
handler. -/
abbrev expHandler (impl : QueryImpl ambient (StateT σ ProbComp))
    (chImpl : QueryImpl chal ProbComp) : QueryImpl (ambient + chal) (StateT σ ProbComp) :=
  QueryImpl.addLift impl chImpl

/-- Two programs have the same distribution of output and final state from every initial state. -/
def DistEqFrom (impl : QueryImpl ambient (StateT σ ProbComp)) (chImpl : QueryImpl chal ProbComp)
    {α : Type} (x y : OracleComp (ambient + chal) α) : Prop :=
  ∀ st, (simulateQ (expHandler impl chImpl) x).run st =ᵈ
    (simulateQ (expHandler impl chImpl) y).run st

/-- A program that never reads or writes the shared state. -/
def Stateless (impl : QueryImpl ambient (StateT σ ProbComp)) (chImpl : QueryImpl chal ProbComp)
    {β : Type} (d : OracleComp (ambient + chal) β) : Prop :=
  ∃ q : ProbComp β, ∀ st, (simulateQ (expHandler impl chImpl) d).run st = (fun b => (b, st)) <$> q

namespace DistEqFrom

variable {impl : QueryImpl ambient (StateT σ ProbComp)} {chImpl : QueryImpl chal ProbComp}
  {α β γ : Type}

/-- Every program agrees in distribution with itself. -/
theorem refl (x : OracleComp (ambient + chal) α) : DistEqFrom impl chImpl x x :=
  fun _ => EvalDistEq.refl _

/-- Equal programs agree in distribution. -/
theorem of_eq {x y : OracleComp (ambient + chal) α} (h : x = y) : DistEqFrom impl chImpl x y :=
  h ▸ refl x

/-- Agreement in distribution is transitive. -/
theorem trans {x y z : OracleComp (ambient + chal) α} (h₁ : DistEqFrom impl chImpl x y)
    (h₂ : DistEqFrom impl chImpl y z) : DistEqFrom impl chImpl x z :=
  fun st => (h₁ st).trans (h₂ st)

/-- Binding programs that agree in distribution to continuations that agree pointwise gives
programs that agree in distribution. -/
theorem bind {x y : OracleComp (ambient + chal) α} {f g : α → OracleComp (ambient + chal) β}
    (h : DistEqFrom impl chImpl x y) (hfg : ∀ a, DistEqFrom impl chImpl (f a) (g a)) :
    DistEqFrom impl chImpl (x >>= f) (y >>= g) := fun st => by
  simp only [simulateQ_bind, StateT.run_bind]
  exact (h st).bind fun p => hfg p.1 p.2

/-- A stateless program commutes in distribution with any program. -/
theorem swap {A : OracleComp (ambient + chal) α} {d : OracleComp (ambient + chal) β}
    (hd : Stateless impl chImpl d) (k : α → β → OracleComp (ambient + chal) γ) :
    DistEqFrom impl chImpl (A >>= fun a => d >>= fun b => k a b)
      (d >>= fun b => A >>= fun a => k a b) := fun st => by
  obtain ⟨q, hq⟩ := hd
  simp only [simulateQ_bind, StateT.run_bind, hq, bind_map_left]
  exact EvalDistEq.bind_bind_swap _ _ _

end DistEqFrom

/-- Mapping a function over a stateless program keeps it stateless. -/
theorem Stateless.map {impl : QueryImpl ambient (StateT σ ProbComp)}
    {chImpl : QueryImpl chal ProbComp} {β γ : Type} {d : OracleComp (ambient + chal) β}
    (h : Stateless impl chImpl d) (f : β → γ) : Stateless impl chImpl (f <$> d) := by
  obtain ⟨q, hq⟩ := h
  exact ⟨f <$> q, fun st => by simp only [simulateQ_map, StateT.run_map, hq, Functor.map_map]⟩

/-- A query to the challenge summand is stateless: `chImpl` answers it. -/
theorem stateless_query_inr (impl : QueryImpl ambient (StateT σ ProbComp))
    (chImpl : QueryImpl chal ProbComp) (t : chal.Domain) :
    Stateless impl chImpl (liftM (chal.query t) : OracleComp (ambient + chal) _) :=
  ⟨chImpl t, fun st => by
    rw [expHandler, QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftM_query_right]
    simp [map_eq_bind_pure_comp]⟩

/-- **Exchange in distribution.** On any plain tree, when every challenge draw is stateless,
the two schedules give the same distribution of output and final state, for every prover. -/
theorem distEqFrom_runWith (impl : QueryImpl ambient (StateT σ ProbComp))
    (chImpl : QueryImpl chal ProbComp) :
    (protocol : Protocol) → {ProverOut : Generic.Transcript plainRoles protocol → Type} →
    (p : Focal plainRoles (OracleComp (ambient + chal)) protocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      OracleComp (ambient + chal) (challengeSpec plainRoles protocol c)) →
    (∀ c, Stateless impl chImpl (draw c)) →
    DistEqFrom impl chImpl
      (runWith .focalFirst protocol p (sampler plainRoles protocol draw))
      (runWith .counterpartFirst protocol p (sampler plainRoles protocol draw))
  | .pure ⟨⟩, _, p, _, _ => by
    refine DistEqFrom.of_eq ?_
    rw [runWith_pure, runWith_pure]
    simp only [Schedule.seq]
    erw [LawfulMonad.pure_bind]
    refine bind_congr fun a => ?_
    erw [LawfulMonad.pure_bind]
  | .liftBind (.message X) rest, _, p, draw, hdraw => by
    rw [TwoParty.Lens.runWith_node, TwoParty.Lens.runWith_node, sampler_message]
    simp only [interaction, step, Schedule.seq, owner_plain_message, LawfulMonad.pure_bind]
    refine DistEqFrom.bind (DistEqFrom.refl _) fun v => DistEqFrom.bind ?_ fun _ =>
      DistEqFrom.refl _
    exact distEqFrom_runWith impl chImpl (rest v.1) v.2 _ fun c => hdraw _
  | .liftBind (.challenge C) rest, _, p, draw, hdraw => by
    rw [TwoParty.Lens.runWith_node, TwoParty.Lens.runWith_node, sampler_challenge]
    simp only [interaction, step, Schedule.seq, owner_plain_challenge, bind_map_left]
    refine DistEqFrom.trans (DistEqFrom.bind (DistEqFrom.refl _) fun f =>
      DistEqFrom.bind (DistEqFrom.refl _) fun x => DistEqFrom.bind
        (distEqFrom_runWith impl chImpl (rest ⟨⟩) (f x) _ fun c => hdraw _)
        fun _ => DistEqFrom.refl _) ?_
    exact DistEqFrom.swap (hdraw _) _

end Exchange

/-! ### The default schedule -/

section Bridge

variable {StmtIn WitIn StmtOut WitOut : Type}
  {StmtOutAt : Path (protocol pSpec) → Type}

/-- Answer the challenge queries of a layout's tree with the legacy challenge oracle. -/
def Layout.challengeReindex (L : Layout pSpec) (oSpec : OracleSpec ι) :
    QueryImpl (oSpec + challengeSpec L.l L.protocol) (OracleComp (oSpec + [pSpec.Challenge]ₒ)) :=
  QueryImpl.add (liftShared oSpec pSpec)
    ⟨L.draw (challengeOracle oSpec pSpec) 0 n (Nat.zero_add n)⟩

/-- Answer the challenge queries of the plain tree with the legacy challenge oracle. -/
abbrev challengeReindex (oSpec : OracleSpec ι) (pSpec : ProtocolSpec n) :
    QueryImpl (oSpec + challengeSpec plainRoles (protocol pSpec))
      (OracleComp (oSpec + [pSpec.Challenge]ₒ)) :=
  (plainLayout pSpec).challengeReindex oSpec

/-- The prover-sampler run of the interaction layer, with its queries reindexed, is the
focal-first run against the legacy sampler. -/
theorem simulateQ_challengeReindex_run {ProverOut : Generic.Transcript plainRoles (protocol pSpec) →
    Type}
    (p : Interactive.Generic.Prover plainRoles oSpec (protocol pSpec) ProverOut) :
    simulateQ (challengeReindex oSpec pSpec) (Interaction.TwoParty.Lens.run (protocol pSpec)
      (p.simulate ⟨fun q => liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query
        (.inl q))⟩)
      (sampler plainRoles (protocol pSpec) (fun c =>
        liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query (.inr c))))) =
      runWith .focalFirst (protocol pSpec) (p.simulate (liftShared oSpec pSpec))
        (legacySampler pSpec (challengeOracle oSpec pSpec)) := by
  have hl : (fun q => simulateQ (challengeReindex oSpec pSpec)
      (liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query (.inl q)))) =
      liftShared oSpec pSpec :=
    funext fun q => QueryImpl.simulateQ_add_liftM_query_left _ _ q
  have hr : (fun c => simulateQ (challengeReindex oSpec pSpec)
      (liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query (.inr c)))) =
      legacyDraw (challengeOracle oSpec pSpec) 0 n (Nat.zero_add n) :=
    funext fun c => QueryImpl.simulateQ_add_liftM_query_right (liftShared oSpec pSpec)
      ⟨(plainLayout pSpec).draw (challengeOracle oSpec pSpec) 0 n (Nat.zero_add n)⟩ c
  rw [Interaction.TwoParty.Lens.run, simulateQ_runWith_sampler, Generic.Prover.simulate_simulate,
      hl, hr]
  rfl

/-- The run of the interaction layer, with its challenges answered by the legacy challenge
oracle, is the focal-first outcome. -/
theorem simulateQ_verifier_run (V : Interactive.Verifier oSpec (protocol pSpec) StmtIn StmtOutAt)
    (stmt : StmtIn) {ProverOut : Generic.Transcript plainRoles (protocol pSpec) → Type}
    (p : Interactive.Generic.Prover plainRoles oSpec (protocol pSpec) ProverOut) :
    simulateQ (challengeReindex oSpec pSpec) (V.run stmt p) = observeWith .focalFirst V stmt p := by
  rw [Interactive.Verifier.run, observeWith, simulateQ_bind]
  erw [simulateQ_challengeReindex_run]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr, out, u⟩
  rw [simulateQ_bind]
  simp only [simulateQ_pure]
  congr 1
  rw [liftComp_def, liftComp_def]
  refine QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun t => ?_) _
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query]
  refine (QueryImpl.simulateQ_add_liftM_query_left _ _ t).trans ?_
  simp only [liftShared, QueryImpl.restrictLeft, QueryImpl.id'_apply]

/-- The challenge implementation of a layout's tree induced by a legacy challenge
implementation: each challenge node draws its round's legacy challenge. -/
@[simps]
def Layout.challengeImpl (L : Layout pSpec) (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) :
    QueryImpl (challengeSpec L.l L.protocol) ProbComp where
  toFun c := (L.challengeMove 0 n (Nat.zero_add n) c).symm <$>
    chImpl ⟨L.challengeRound 0 n (Nat.zero_add n) c, ()⟩

/-- The challenge implementation of the plain tree induced by a legacy challenge
implementation. -/
abbrev plainChallengeImpl (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) :
    QueryImpl (challengeSpec plainRoles (protocol pSpec)) ProbComp :=
  (plainLayout pSpec).challengeImpl chImpl

/-- A draw from the legacy challenge oracle is stateless. -/
theorem stateless_challengeOracle {σ : Type} (impl : QueryImpl oSpec (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) (i : pSpec.ChallengeIdx) :
    Stateless impl chImpl (challengeOracle oSpec pSpec i) :=
  stateless_query_inr impl chImpl ⟨i, ()⟩

/-- Reindexing the challenges moves the handler from a layout's challenge oracle to the legacy
challenge oracle, for any shared-state implementation. -/
theorem Layout.simulateQ_expHandler_challengeReindex (L : Layout pSpec) {σ : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) {α : Type}
    (x : OracleComp (oSpec + challengeSpec L.l L.protocol) α) :
    simulateQ (expHandler impl (L.challengeImpl chImpl)) x =
      simulateQ (expHandler impl chImpl) (simulateQ (L.challengeReindex oSpec) x) := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) x]
  rcases t with q | c
  · exact QueryImpl.simulateQ_add_liftM_query_left _ _ q
  · change simulateQ _ ((L.challengeMove 0 n (Nat.zero_add n) c).symm <$>
      challengeOracle oSpec pSpec (L.challengeRound 0 n (Nat.zero_add n) c)) = _
    simp only [expHandler]
    rw [simulateQ_map, QueryImpl.addLift_def]
    erw [QueryImpl.simulateQ_add_liftM_query_right]
    refine StateT.ext fun s => ?_
    simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply,
      Layout.challengeImpl, StateT.run_liftM]
    erw [StateT.run_map, StateT.run_liftM]
    simp only [map_eq_bind_pure_comp]
    erw [bind_assoc, bind_map_left]
    refine bind_congr fun _ => ?_
    erw [LawfulMonad.pure_bind]
    rfl

/-- Reindexing the challenges moves the experiment from a layout's challenge oracle to the legacy
challenge oracle. -/
theorem Layout.experiment_challengeReindex (L : Layout pSpec) {α : Type}
    (world : StatefulOracle unifSpec oSpec)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (x : OracleComp (oSpec + challengeSpec L.l L.protocol) α) :
    (world.prod (.ofStateless (L.challengeImpl chImpl))).experiment (liftComp x _) =
      (world.prod (.ofStateless chImpl)).experiment
        (liftComp (simulateQ (L.challengeReindex oSpec) x) _) := by
  simp only [StatefulOracle.experiment_prod_ofStateless]
  exact bind_congr fun st =>
    congrArg (fun y => StateT.run' y st)
      (L.simulateQ_expHandler_challengeReindex world.impl chImpl x)

/-- Reindexing the challenges moves the handler from the plain tree's challenge oracle to the
legacy challenge oracle, for any shared-state implementation. -/
theorem simulateQ_expHandler_challengeReindex {σ : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) {α : Type}
    (x : OracleComp (oSpec + challengeSpec plainRoles (protocol pSpec)) α) :
    simulateQ (expHandler impl (plainChallengeImpl chImpl)) x =
      simulateQ (expHandler impl chImpl) (simulateQ (challengeReindex oSpec pSpec) x) :=
  (plainLayout pSpec).simulateQ_expHandler_challengeReindex impl chImpl x

/-- Reindexing the challenges moves the experiment from the plain tree's challenge oracle to
the legacy challenge oracle. -/
theorem experiment_challengeReindex {α : Type} (world : StatefulOracle unifSpec oSpec)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (x : OracleComp (oSpec + challengeSpec plainRoles (protocol pSpec)) α) :
    (world.prod (.ofStateless (plainChallengeImpl chImpl))).experiment (liftComp x _) =
      (world.prod (.ofStateless chImpl)).experiment
        (liftComp (simulateQ (challengeReindex oSpec pSpec) x) _) :=
  (plainLayout pSpec).experiment_challengeReindex world chImpl x

end Bridge

/-! ### Equality in distribution -/

section Distribution

variable {StmtIn WitIn StmtOut WitOut σ : Type}
  {StmtOutAt : Path (protocol pSpec) → Type}

/-- Mapping a function over programs that agree in distribution keeps them in agreement. -/
theorem DistEqFrom.map {κ : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}
    {impl : QueryImpl ambient (StateT σ ProbComp)} {chImpl : QueryImpl chal ProbComp}
    {α β : Type} {x y : OracleComp (ambient + chal) α} (h : DistEqFrom impl chImpl x y)
    (f : α → β) : DistEqFrom impl chImpl (f <$> x) (f <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun _ => DistEqFrom.refl _

/-- Experiments agree in distribution if the stage runs agree from every initial state. -/
theorem experiment_evalDistEq {α : Type} {spec : OracleSpec ι}
    (oracle : StatefulOracle unifSpec spec)
    {x y : OracleComp (unifSpec + spec) α}
    (h : ∀ state, (simulateQ oracle.withImports.impl x).run state =ᵈ
      (simulateQ oracle.withImports.impl y).run state) :
    oracle.experiment x =ᵈ oracle.experiment y := by
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, StateT.run'_eq]
  exact EvalDistEq.bind (EvalDistEq.refl _) fun state => (h state).map Prod.fst

/-- For stateless challenges, agreement in distribution of the output and ambient state
suffices for the two product experiments to agree. -/
theorem experiment_prod_ofStateless_evalDistEq {κ₁ κ₂ α : Type}
    {ambient : OracleSpec ι} {chal₁ : OracleSpec κ₁} {chal₂ : OracleSpec κ₂}
    (world : StatefulOracle unifSpec ambient)
    (ch₁ : QueryImpl chal₁ ProbComp) (ch₂ : QueryImpl chal₂ ProbComp)
    {x : OracleComp (ambient + chal₁) α} {y : OracleComp (ambient + chal₂) α}
    (h : ∀ state, (simulateQ (expHandler world.impl ch₁) x).run state =ᵈ
      (simulateQ (expHandler world.impl ch₂) y).run state) :
    (world.prod (.ofStateless ch₁)).experiment (liftComp x _) =ᵈ
      (world.prod (.ofStateless ch₂)).experiment (liftComp y _) := by
  simp only [StatefulOracle.experiment_prod_ofStateless]
  simp only [StatefulOracle.runGame, StateT.run'_eq]
  exact EvalDistEq.bind (EvalDistEq.refl _) fun state => (h state).map Prod.fst

/-- The two schedules of the legacy outcome agree in distribution, for every prover. -/
theorem distEqFrom_observeWith (impl : QueryImpl oSpec (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : Interactive.Verifier oSpec (protocol pSpec) StmtIn StmtOutAt) (stmt : StmtIn)
    {ProverOut : Generic.Transcript plainRoles (protocol pSpec) → Type}
    (p : Interactive.Generic.Prover plainRoles oSpec (protocol pSpec) ProverOut) :
    DistEqFrom impl chImpl (observeWith .focalFirst V stmt p)
      (observeWith .counterpartFirst V stmt p) :=
  DistEqFrom.bind (distEqFrom_runWith impl chImpl _ _ _ fun _ =>
    (stateless_challengeOracle impl chImpl _).map _) fun _ => DistEqFrom.refl _

/-- **Outcome transfer.** For every prover, the interaction-layer outcome under the
reindexed challenge implementation has the distribution of the legacy-indexed outcome under
the counterpart-first schedule. -/
theorem experiment_verifier_run_evalDistEq (world : StatefulOracle unifSpec oSpec)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : Interactive.Verifier oSpec (protocol pSpec) StmtIn StmtOutAt) (stmt : StmtIn)
    {ProverOut : Generic.Transcript plainRoles (protocol pSpec) → Type}
    (p : Interactive.Generic.Prover plainRoles oSpec (protocol pSpec) ProverOut) {β : Type}
    (f : Outcome plainRoles (protocol pSpec) ProverOut StmtOutAt → β) :
    (world.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
      (liftComp (f <$> V.run stmt p) _) =ᵈ
      (world.prod (.ofStateless chImpl)).experiment
        (liftComp (f <$> observeWith .counterpartFirst V stmt p) _) := by
  rw [experiment_challengeReindex, simulateQ_map, simulateQ_verifier_run]
  exact experiment_prod_ofStateless_evalDistEq world chImpl chImpl
    ((distEqFrom_observeWith world.impl chImpl V stmt p).map f)

/-- The outcome program of the embedded reduction is the run of the embedded verifier against
the embedded prover, lifted past the private coin slot. -/
theorem embedReduction_runOutcome (R : _root_.Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    (embedReduction R).runOutcome stmt wit =
      liftComp ((embedVerifier R.verifier).run stmt (embedProver R.prover stmt wit)) _ :=
  Verifier.runWithCoins_liftProver _ _ _

/-- **Execution correspondence in distribution.** The finalized interaction-layer execution of
the embedded reduction, with challenges drawn by the reindexed legacy challenge implementation,
has the distribution of the legacy execution. -/
theorem experiment_finalize_runOutcome_evalDistEq (world : StatefulOracle unifSpec oSpec)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (R : _root_.Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn)
    (wit : WitIn) :
    (world.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (finalize <$> (embedReduction R).runOutcome stmt wit) =ᵈ
      (world.prod (.ofStateless chImpl)).experiment (liftComp (R.run stmt wit).run _) := by
  rw [embedReduction_runOutcome, ← liftComp_map, ← finalize_observeWith_counterpartFirst]
  exact experiment_verifier_run_evalDistEq world chImpl _ stmt _ finalize

/-- **Execution correspondence as measures.** For every measurable structure on the legacy
result, the two output measures agree. Both experiments are `ProbComp`s, whose answer measure
is the global uniform one; `none` is an outcome of the result type, not missing mass. -/
theorem evalDist_experiment_finalize_runOutcome
    [MeasurableSpace (LegacyResult pSpec StmtOut WitOut)]
    (world : StatefulOracle unifSpec oSpec)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (R : _root_.Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn)
    (wit : WitIn) :
    𝒟[(world.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (finalize <$> (embedReduction R).runOutcome stmt wit)] =
      𝒟[(world.prod (.ofStateless chImpl)).experiment (liftComp (R.run stmt wit).run _)] :=
  (experiment_finalize_runOutcome_evalDistEq world chImpl R stmt wit).evalDist_eq

end Distribution

/-! ### Pure challenge slots -/

section PureSlots

variable {StmtIn WitIn StmtOut WitOut : Type}
  {StmtOutAt : Path (protocol pSpec) → Type}

/-- A legacy prover whose `receiveChallenge` has no effect before the challenge arrives. -/
def PureChallengeSlots (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) : Prop :=
  ∀ i st, ∃ f, P.receiveChallenge i st = pure f

/-- At round `j`, an embedded slot whose challenge-node effect is pure reacts purely as an
observer of the sampler. -/
theorem pureObservers_roundSlot {Out : Type}
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (hP : PureChallengeSlots P)
    (j : Fin n) (D : Direction) (hD : pSpec.dir j = D)
    (rest : PlainPoly.B (plainPos D (pSpec.«Type» j)) → Protocol)
    (q : (x : Move plainRoles (plainPos D (pSpec.«Type» j))) → P.PrvState j.succ →
      Interactive.Generic.Prover plainRoles oSpec (rest (plainRoles.toFunB _ x)) (fun _ => Out))
    (draw : (c : ChallengeNode plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest)) →
      OracleComp (oSpec + [pSpec.Challenge]ₒ)
        (challengeSpec plainRoles (.liftBind (plainPos D (pSpec.«Type» j)) rest) c))
    (st : P.PrvState j.castSucc)
    (hq : ∀ x st', PureObservers (l := plainRoles) (rest (plainRoles.toFunB _ x))
      (Generic.Prover.simulate (liftShared oSpec pSpec) (q x st'))
      (sampler plainRoles (rest (plainRoles.toFunB _ x))
        (fun c => draw ⟨.inr ⟨plainRoles.toFunB _ x, c.val⟩, c.property⟩))) :
    PureObservers (l := plainRoles) (m := OracleComp (oSpec + [pSpec.Challenge]ₒ))
      (.liftBind (plainPos D (pSpec.«Type» j)) rest) (OutP := fun _ => Out)
      (Generic.Prover.simulate (roles := plainRoles) (protocol := .liftBind (plainPos D
        (pSpec.«Type» j))
        rest)
        (ProverOut := fun _ => Out) (liftShared oSpec pSpec)
        (Choice.map .focal (owner plainRoles (plainPos D (pSpec.«Type» j))) q <$>
          roundSlot P j D hD st))
      (sampler plainRoles _ draw) := by
  have hp : Generic.Prover.simulate (roles := plainRoles) (protocol := .liftBind (plainPos D
      (pSpec.«Type»
    j)) rest)
      (ProverOut := fun _ => Out) (liftShared oSpec pSpec)
      (Choice.map .focal (owner plainRoles (plainPos D (pSpec.«Type» j))) q <$>
        roundSlot P j D hD st) =
      Choice.map .focal _ (fun x st' => Generic.Prover.simulate (liftShared oSpec pSpec) (q x st'))
        <$>
        simulateQ (liftShared oSpec pSpec) (roundSlot P j D hD st) := by
    rw [Generic.Prover.simulate_node, simulateQ_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => congrFun (Choice.map_comp _ _ _ _) a)
  cases D with
  | P_to_V =>
    refine ⟨_, PUnit, _, pure ⟨⟩, _, fun _ x => sampler plainRoles (rest x)
      (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩), hp, ?_, ⟨_, rfl⟩, ?_⟩
    · refine (sampler_message _ rest draw).trans ?_
      erw [LawfulApplicative.map_pure]
      rfl
    · intro i _
      exact hq i.1 i.2
  | V_to_P =>
    obtain ⟨f, hf⟩ := hP ⟨j, hD⟩ st
    refine ⟨_, _, _, draw ⟨.inl ⟨⟩, rfl⟩, _, fun x => ⟨x, sampler plainRoles (rest ⟨⟩)
      (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)⟩, hp, sampler_challenge _ rest draw,
      ⟨f, ?_⟩, ?_⟩
    · change simulateQ _ (P.receiveChallenge ⟨j, hD⟩ st) = _
      rw [hf, simulateQ_pure]
      rfl
    · intro i x
      exact hq x (i x)

/-- An embedded prover with pure challenge slots reacts purely as an observer of the legacy
sampler on the remaining rounds. -/
theorem pureObservers_embedFrom (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hP : PureChallengeSlots P)
    (src : (i : pSpec.ChallengeIdx) → OracleComp (oSpec + [pSpec.Challenge]ₒ) (pSpec.Challenge i)) :
    (m k : ℕ) → (h : k + m = n) → (st : P.PrvState ⟨k, by omega⟩) →
    PureObservers (l := plainRoles) (suffix pSpec k m h)
      (Generic.Prover.simulate (liftShared oSpec pSpec) (embedFrom P k m h st)) (samplerFrom src k m
        h)
  | 0, _, _, _ => ⟨⟨⟩, rfl⟩
  | m + 1, k, h, st =>
    pureObservers_roundSlot P hP ⟨k, by omega⟩ _ rfl (fun _ => suffix pSpec (k + 1) m (by omega))
      (fun _ st' => embedFrom P (k + 1) m (by omega) st') _ st
      (fun _ st' => pureObservers_embedFrom P hP src m (k + 1) (by omega) st')

/-- **Schedule exchange as program equality.** When the legacy prover `P` has pure challenge
slots, the default focal-first schedule and the counterpart-first schedule of the embedded
execution are the same program. -/
theorem observeWith_focalFirst_eq (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hP : PureChallengeSlots P) (V : Interactive.Verifier oSpec (protocol pSpec) StmtIn StmtOutAt)
    (stmt : StmtIn) (wit : WitIn) :
    observeWith .focalFirst V stmt (embedProver P stmt wit) =
      observeWith .counterpartFirst V stmt (embedProver P stmt wit) := by
  have h := runWith_eq_of_pureObservers (l := plainRoles) _ _ _
    (pureObservers_embedFrom P hP (challengeOracle oSpec pSpec) n 0 (Nat.zero_add n)
      (P.input (stmt, wit)))
  unfold observeWith
  erw [h]
  rfl

/-- **Execution correspondence as program equality.** When the honest prover's challenge slots
are pure, reindexing the challenges of the finalized interaction-layer execution gives the
legacy execution. -/
theorem simulateQ_finalize_runOutcome (R : _root_.Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hP : PureChallengeSlots R.prover) (stmt : StmtIn) (wit : WitIn)
    (coins : QueryImpl unifSpec (OracleComp (oSpec + [pSpec.Challenge]ₒ)) := ⟨fun _ => pure 0⟩) :
    simulateQ (coins + challengeReindex oSpec pSpec)
        (finalize <$> (embedReduction R).runOutcome stmt wit) =
      (R.run stmt wit).run := by
  rw [embedReduction_runOutcome, ← liftComp_map, QueryImpl.simulateQ_add_liftComp_right,
    simulateQ_map, simulateQ_verifier_run, ←
    finalize_observeWith_counterpartFirst]
  exact congrArg _ (observeWith_focalFirst_eq R.prover hP _ stmt wit)

end PureSlots

/-! ### Logged execution

The logged runs of both layers keep only the shared-oracle entries of the prover's log. The log is
moved into the experiment's state (`run_ambientLogged`), where the exchange of slots in
distribution applies unchanged, with the logging implementation `logImpl impl` as the shared-state
implementation.
-/

section Logging

variable {κ σ : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}

/-- Record each shared-oracle query and its answer in the state, beside the shared state. -/
@[simps -isSimp]
def logImpl (impl : QueryImpl ambient (StateT σ ProbComp)) :
    QueryImpl ambient (StateT (σ × QueryLog ambient) ProbComp) where
  toFun q := StateT.mk fun p => (fun r => (r.1, (r.2, p.2 ++ [⟨q, r.1⟩]))) <$> (impl q).run p.1

/-- Log every query of a program, then keep the shared-oracle entries. Challenge entries are
dropped, so their position relative to shared-oracle queries does not matter. -/
def ambientLogged {α : Type} (x : OracleComp (ambient + chal) α) :
    OracleComp (ambient + chal) (α × QueryLog ambient) :=
  (fun z => (z.1, z.2.fst)) <$> (simulateQ (QueryImpl.id' (ambient + chal)).withLogging x).run

/-- The world log of a reassociated program equals the legacy shared-oracle log with its
private coin entries removed. -/
theorem withWorldQueryLog_reassocRight {α : Type}
    (x : OracleComp ((unifSpec + ambient) + chal) α) :
    (simulateQ QueryImpl.reassocRight x).withWorldQueryLog =
      simulateQ QueryImpl.reassocRight
        ((fun z => (z.1, z.2.publicQueries)) <$> ambientLogged x) := by
  simp only [OracleComp.withWorldQueryLog, ambientLogged, Functor.map_map]
  apply withQueryLog_simulateQ_project QueryImpl.reassocRight
    (fun z => z.fst.publicQueries) (fun z => z.publicQueries.fst) rfl rfl
    (by intros; simp only [QueryLog.publicQueries, QueryLog.fst_append, QueryLog.snd_append])
    (by intros; simp only [QueryLog.publicQueries, QueryLog.fst_append, QueryLog.snd_append])
  rintro ((q | q) | q) <;>
    simp [withQueryLog_query, QueryLog.publicQueries,
      QueryLog.fst, QueryLog.snd]

/-- Reassociating the slots agrees with lifting a program that uses coins and world queries. -/
theorem simulateQ_reassocRight_liftComp {α : Type} (x : OracleComp (unifSpec + ambient) α) :
    simulateQ (QueryImpl.reassocRight (a := unifSpec) (b := ambient) (c := chal))
        (letI := @OracleQuery.subSpec_add_left _ _ (unifSpec + ambient) chal
         liftComp x ((unifSpec + ambient) + chal)) =
      liftComp x (unifSpec + (ambient + chal)) := by
  rw [liftComp_def, liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with q | q
  · exact simulateQ_spec_query (QueryImpl.reassocRight (a := unifSpec) (b := ambient) (c := chal))
      (.inl (.inl q))
  · exact simulateQ_spec_query (QueryImpl.reassocRight (a := unifSpec) (b := ambient) (c := chal))
      (.inl (.inr q))

/-- Logging the source of a lifted decision keeps its world query labels. -/
theorem run_withLogging_verifierWithCoins {α : Type} (x : OracleComp ambient α) :
    (simulateQ (QueryImpl.verifierWithCoins (ambient := ambient) (chal := chal)).withLogging
      x).run =
      liftComp (liftComp x.withQueryLog (unifSpec + ambient)) (unifSpec + (ambient + chal)) := by
  rw [← OracleComp.subst_map_pathLogResult_withPath, OracleComp.subst_eq_simulateQ,
    OracleComp.map_pathLogResult_withPath, liftComp_def, liftComp_def]
  symm
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  exact simulateQ_spec_query
    (⟨fun t => liftM ((unifSpec + ambient).query t)⟩ :
      QueryImpl (unifSpec + ambient) (OracleComp (unifSpec + (ambient + chal)))) (.inr q)

/-- Give a coin-using extractor the public parts of the combined legacy logs. -/
def combinedExtractor {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WIn WOut : Type}
    (E : _root_.Extractor.StraightlineWithCoins ambient StmtIn WIn WOut pSpec) :
    _root_.Extractor.Straightline (unifSpec + ambient) StmtIn WIn WOut pSpec :=
  fun stmt out tr pl vl => E stmt out tr pl.publicQueries vl.publicQueries

section KnowledgeTail

variable {StmtIn StmtOut WitIn WitOut : Type}
  {n : ℕ} {pSpec : ProtocolSpec n} {oSpec : OracleSpec ι}

/-- Finish a logged legacy knowledge game. Run the verifier on the supplied legacy transcript.
On acceptance, run the extractor on the input statement, transcript, output witness and both
shared-oracle logs. The result contains the input statement, optional extracted witness,
accepted output statement and prover's output witness. Rejection returns `none`. -/
def knowledgeTail {κ : Type} (chal : OracleSpec κ)
    (V : _root_.Verifier oSpec StmtIn StmtOut pSpec)
    (E : _root_.Extractor.Straightline oSpec StmtIn WitIn WitOut pSpec) (stmt : StmtIn)
    (z : (FullTranscript pSpec × StmtOut × WitOut) × QueryLog oSpec) :
    OracleComp (oSpec + chal) (Option (StmtIn × Option WitIn × StmtOut × WitOut)) := do
  let r ← liftComp (simulateQ loggingOracle (V.verify stmt z.1.1)).run (oSpec + chal)
  match r.1 with
  | none => pure none
  | some so => do
    let ex ← liftComp (E stmt z.1.2.2 z.1.1 z.2 r.2).run (oSpec + chal)
    pure (some (stmt, ex, so, z.1.2.2))

/-- The legacy logging oracle is the logging identity implementation. -/
theorem loggingOracle_eq_id' {κ : Type} (spec : OracleSpec κ) :
    (loggingOracle : QueryImpl spec _) = (QueryImpl.id' spec).withLogging := rfl

variable {Aux : Type}

/-- Lifting a shared-oracle program into `OptionT` over a larger specification succeeds with
its lifted result. -/
theorem run_liftM_optionT {κ : Type} {chal : OracleSpec κ} {α : Type} (y : OracleComp oSpec α) :
    (liftM y : OptionT (OracleComp (oSpec + chal)) α).run =
      some <$> (liftM y : OracleComp (oSpec + chal) α) := by
  simp only [liftM, monadLift, MonadLift.monadLift, OptionT.run_lift, OptionT.run_mk]
  rw [simulateQ_bind]
  simp only [simulateQ_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- **Legacy knowledge program.** The legacy knowledge game is the logged prover run followed by
`knowledgeTail`. -/
theorem legacy_exec_run (V : _root_.Verifier oSpec StmtIn StmtOut pSpec)
    (E : _root_.Extractor.Straightline oSpec StmtIn WitIn WitOut pSpec) (stmtIn : StmtIn)
    (aux : Aux) (prover : _root_.Prover oSpec StmtIn Aux StmtOut WitOut pSpec) :
    (do
      let ⟨⟨⟨transcript, ⟨_, witOut⟩⟩, stmtOut⟩, proveQueryLog, verifyQueryLog⟩
        ← (_root_.Reduction.mk prover V).runWithLog stmtIn aux
      let extractedWitIn? ←
        liftM (E stmtIn witOut transcript proveQueryLog.fst verifyQueryLog).run
      return (stmtIn, extractedWitIn?, stmtOut, witOut) :
        OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ)) _).run =
      ambientLogged (prover.run stmtIn aux) >>= knowledgeTail [pSpec.Challenge]ₒ V E stmtIn := by
  simp only [ChallengeIdx, Challenge, _root_.Reduction.runWithLog, _root_.Prover.runWithLog,
    loggingOracle_eq_id', _root_.Verifier.run, LawfulMonad.bind_pure_comp, bind_assoc,
    bind_map_left, OptionT.run_bind, OptionT.run_monadLift, monadLift_self, OptionT.run_map,
    Option.elimM_map, Option.elim_some, ambientLogged, knowledgeTail, liftComp_eq_liftM]
  refine bind_congr fun a => ?_
  simp only [Option.elimM, run_liftM_optionT, Functor.map_map, Option.map_some, bind_map_left,
    Option.elim_some]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | so, vl⟩ <;> simp [Option.getM]

/-- Reassociating `knowledgeTail` with `combinedExtractor E` gives the logged verifier decision
followed, on acceptance, by `E` on the public prover log and the verifier's world log. -/
theorem simulateQ_reassocRight_knowledgeTail {κ : Type} {chal : OracleSpec κ}
    (V : _root_.Verifier oSpec StmtIn StmtOut pSpec)
    (E : _root_.Extractor.StraightlineWithCoins oSpec StmtIn WitIn WitOut pSpec)
    (stmt : StmtIn) (z : (FullTranscript pSpec × StmtOut × WitOut) × QueryLog (unifSpec + oSpec)) :
    simulateQ (QueryImpl.reassocRight (c := chal))
      (knowledgeTail chal (V.liftOracles (targetSpec := unifSpec + oSpec))
        (combinedExtractor E) stmt z) = (do
      let (verdict, vl) ← (simulateQ QueryImpl.verifierWithCoins.withLogging
        (V.verify stmt z.1.1).run).run
      match verdict with
      | none => pure none
      | some out =>
        let ex ← liftComp (E stmt z.1.2.2 z.1.1 z.2.publicQueries vl).run _
        pure (some (stmt, ex, out, z.1.2.2))) := by
  simp only [knowledgeTail, simulateQ_bind, _root_.Verifier.liftOracles, loggingOracle_eq_id',
    combinedExtractor]
  let logged : OracleComp (unifSpec + oSpec) (Option StmtOut × QueryLog (unifSpec + oSpec)) :=
    (liftComp (V.verify stmt z.1.1).run (unifSpec + oSpec)).withQueryLog
  refine (congrArg (fun x => x >>= _) (simulateQ_reassocRight_liftComp
    (ambient := oSpec) (chal := chal) logged)).trans ?_
  unfold logged
  rw [withQueryLog_liftComp_right, liftComp_map, bind_map_left,
    ← run_withLogging_verifierWithCoins]
  refine bind_congr fun v => ?_
  rcases v with ⟨_ | out, vl⟩
  · exact simulateQ_pure _ _
  · simp only [QueryLog.publicQueries, QueryLog.snd_inr, simulateQ_bind, simulateQ_pure]
    exact congrArg (fun x => x >>= _) (simulateQ_reassocRight_liftComp
      (ambient := oSpec) (chal := chal) (E stmt z.1.2.2 z.1.1 z.2.publicQueries vl).run)

/-- The stateful interpretation of the coin-enabled `knowledgeTail` with a lifted coin-free
extractor equals the interpretation of the original tail on the public part of the prover's
log. Both tails use the same world and challenge handlers. -/
private theorem simulateQ_knowledgeTail_withCoins {σ κ : Type} {chal : OracleSpec κ}
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (chImpl : QueryImpl chal ProbComp)
    (V : _root_.Verifier oSpec StmtIn StmtOut pSpec)
    (E : _root_.Extractor.Straightline oSpec StmtIn WitIn WitOut pSpec)
    (stmt : StmtIn) (z : (FullTranscript pSpec × StmtOut × WitOut) × QueryLog (unifSpec + oSpec)) :
    simulateQ (expHandler ((QueryImpl.id' unifSpec).addLift impl) chImpl)
      (knowledgeTail chal (V.liftOracles (targetSpec := unifSpec + oSpec))
        (combinedExtractor E.withCoins) stmt z) =
    simulateQ (expHandler impl chImpl)
      (knowledgeTail chal V E stmt (z.1, z.2.publicQueries)) := by
  simp only [knowledgeTail, simulateQ_bind, expHandler, QueryImpl.addLift_def,
    QueryImpl.liftTarget_self, QueryImpl.simulateQ_add_liftComp_left, _root_.Verifier.liftOracles,
    loggingOracle_eq_id']
  change (simulateQ (_ + impl) ((V.verify stmt z.1.1).run.liftComp
    (unifSpec + oSpec)).withQueryLog >>= _) = _
  rw [withQueryLog_liftComp_right, simulateQ_map, QueryImpl.simulateQ_add_liftComp_right,
    bind_map_left]
  apply bind_congr
  rintro ⟨_ | out, vl⟩
  · rfl
  · simp only [combinedExtractor, QueryLog.publicQueries, QueryLog.snd_inr,
      _root_.Extractor.Straightline.withCoins, OptionT.run_mk, simulateQ_bind, simulateQ_pure,
      QueryImpl.simulateQ_add_liftComp_left, QueryImpl.simulateQ_add_liftComp_right]

end KnowledgeTail

/-- A pure program has the empty shared-oracle log. -/
theorem ambientLogged_pure {α : Type} (a : α) :
    ambientLogged (ambient := ambient) (chal := chal) (pure a) = pure (a, []) := by
  simp [ambientLogged]
  rfl

/-- The shared-oracle log of a query followed by `k` starts with the query's entry when the query
is to the shared oracle, and is the log of `k` otherwise. -/
theorem ambientLogged_query_bind {α : Type} (t : (ambient + chal).Domain)
    (k : (ambient + chal).Range t → OracleComp (ambient + chal) α) :
    ambientLogged (liftM ((ambient + chal).query t) >>= k) =
      liftM ((ambient + chal).query t) >>= fun u =>
        (fun z => (z.1, QueryLog.fst [⟨t, u⟩] ++ z.2)) <$> ambientLogged (k u) := by
  rcases t with q | c <;> simp [ambientLogged, QueryLog.fst]

/-- Under the experiment's handler, the shared-oracle log of a program is the log kept in the
state by `logImpl`, appended to any starting log. -/
theorem run_ambientLogged (impl : QueryImpl ambient (StateT σ ProbComp))
    (chImpl : QueryImpl chal ProbComp) {α : Type} (x : OracleComp (ambient + chal) α) (st : σ)
    (w : QueryLog ambient) :
    (fun z => (z.1.1, (z.2, w ++ z.1.2))) <$>
        (simulateQ (expHandler impl chImpl) (ambientLogged x)).run st =
      (simulateQ (expHandler (logImpl impl) chImpl) x).run (st, w) := by
  induction x using OracleComp.inductionOn generalizing st w with
  | pure a => simp [ambientLogged_pure]
  | query_bind t k ih =>
    rw [ambientLogged_query_bind]
    rcases t with q | c
    · simp only [expHandler, QueryImpl.addLift_def, QueryImpl.liftTarget_self] at ih
      simp [expHandler, logImpl_apply, ← ih, QueryLog.fst]
    · simp only [expHandler, QueryImpl.addLift_def, QueryImpl.liftTarget_self] at ih
      simp [expHandler, ← ih, QueryLog.fst]

/-- A function of a full log is invariant under moving challenge entries relative to
shared-oracle entries: it depends on the shared-oracle entries in order and on the challenge
entries in order, but not on how the two are interleaved. Different schedules of the same run
interleave the two kinds of entries differently. -/
def ChallengeMoveInvariant {β : Type} (f : QueryLog (ambient + chal) → β) : Prop :=
  ∀ l l' : QueryLog (ambient + chal), l.fst = l'.fst → l.snd = l'.snd → f l = f l'

/-- A function of the shared-oracle log alone is invariant under moving challenge entries. Both
layers hand extractors only this projection of the prover's log. -/
theorem challengeMoveInvariant_comp_fst {β : Type} (g : QueryLog ambient → β) :
    ChallengeMoveInvariant (chal := chal) (g ∘ QueryLog.fst) :=
  fun _ _ h _ => congrArg g h

/-- Two programs, possibly over different oracle specifications, with the same distribution of
output and final state from every initial state under their handlers. -/
def RunEq {κ₁ κ₂ : Type} {spec₁ : OracleSpec κ₁} {spec₂ : OracleSpec κ₂}
    (H₁ : QueryImpl spec₁ (StateT σ ProbComp)) (H₂ : QueryImpl spec₂ (StateT σ ProbComp))
    {α : Type} (x : OracleComp spec₁ α) (y : OracleComp spec₂ α) : Prop :=
  ∀ st, (simulateQ H₁ x).run st =ᵈ (simulateQ H₂ y).run st

namespace RunEq
variable {κ₁ κ₂ : Type} {spec₁ : OracleSpec κ₁} {spec₂ : OracleSpec κ₂}
  {H₁ : QueryImpl spec₁ (StateT σ ProbComp)} {H₂ : QueryImpl spec₂ (StateT σ ProbComp)}
  {α β : Type}

/-- Programs whose runs are equal from every state satisfy `RunEq`. -/
theorem of_eq {x : OracleComp spec₁ α} {y : OracleComp spec₂ α}
    (h : ∀ st, (simulateQ H₁ x).run st = (simulateQ H₂ y).run st) : RunEq H₁ H₂ x y :=
  fun st => h st ▸ EvalDistEq.refl _

/-- `RunEq` is preserved by binding to continuations that satisfy `RunEq` pointwise. -/
theorem bind {x : OracleComp spec₁ α} {y : OracleComp spec₂ α}
    {f : α → OracleComp spec₁ β} {g : α → OracleComp spec₂ β}
    (h : RunEq H₁ H₂ x y) (hfg : ∀ a, RunEq H₁ H₂ (f a) (g a)) :
    RunEq H₁ H₂ (x >>= f) (y >>= g) := fun st => by
  simp only [simulateQ_bind, StateT.run_bind]
  exact (h st).bind fun p => hfg p.1 p.2

/-- The same pure value satisfies `RunEq` under any two handlers. -/
theorem pure (a : α) : RunEq H₁ H₂ (pure a : OracleComp spec₁ α) (pure a) :=
  of_eq fun _ => by simp

end RunEq

/-- Experiments with a common initial state distribution agree if the handlers induce the
same distribution of output and final state from every state. -/
theorem experiment_evalDistEq_of_runEq {κ₁ κ₂ α : Type}
    {spec₁ : OracleSpec κ₁} {spec₂ : OracleSpec κ₂} (oracle : StatefulOracle unifSpec spec₁)
    (impl : QueryImpl spec₂ (StateT oracle.State ProbComp))
    {x : OracleComp spec₁ α} {y : OracleComp spec₂ α}
    (h : RunEq oracle.impl impl x y) :
    oracle.experiment (liftComp x _) =ᵈ
      (StatefulOracle.mk oracle.State oracle.init impl).experiment (liftComp y _) := by
  simp only [StatefulOracle.experiment_liftComp, StatefulOracle.runGame, StateT.run'_eq]
  exact EvalDistEq.bind (EvalDistEq.refl _) fun state => (h state).map Prod.fst

/-- A lifted shared-oracle program sees only the shared-state implementation. -/
theorem simulateQ_expHandler_liftComp (impl : QueryImpl ambient (StateT σ ProbComp))
    (chImpl : QueryImpl chal ProbComp) {β : Type} (y : OracleComp ambient β) :
    simulateQ (expHandler impl chImpl) (liftComp y (ambient + chal)) = simulateQ impl y :=
  QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _
    (fun t => by simp [expHandler, QueryImpl.addLift_def]) y

/-- A shared-oracle program lifted into two specs with different challenge oracles satisfies
`RunEq` under handlers that share `impl`. -/
theorem runEq_liftComp {κ₁ κ₂ : Type} {chal₁ : OracleSpec κ₁} {chal₂ : OracleSpec κ₂}
    (impl : QueryImpl ambient (StateT σ ProbComp)) (ch₁ : QueryImpl chal₁ ProbComp)
    (ch₂ : QueryImpl chal₂ ProbComp) {β : Type} (y : OracleComp ambient β) :
    RunEq (expHandler impl ch₁) (expHandler impl ch₂) (liftComp y (ambient + chal₁))
      (liftComp y (ambient + chal₂)) :=
  RunEq.of_eq fun _ => by rw [simulateQ_expHandler_liftComp, simulateQ_expHandler_liftComp]

/-- Logging the shared-oracle queries of a lifted program is lifting its logged run. -/
theorem run_withLogging_inl {β : Type} (y : OracleComp ambient β) :
    (simulateQ (QueryImpl.withLogging (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
        QueryImpl ambient (OracleComp (ambient + chal)))) y).run =
      liftComp ((simulateQ ambient.loggingOracle y).run) (ambient + chal) := by
  induction y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp [loggingOracle] at ih ⊢
    simp only [← ih]
    rfl

/-- `run_ambientLogged` from the empty log, solved for the logged program. -/
theorem run_ambientLogged_nil (impl : QueryImpl ambient (StateT σ ProbComp))
    (chImpl : QueryImpl chal ProbComp) {α : Type} (x : OracleComp (ambient + chal) α) (st : σ) :
    (simulateQ (expHandler impl chImpl) (ambientLogged x)).run st =
      (fun z => ((z.1, z.2.2), z.2.1)) <$>
        (simulateQ (expHandler (logImpl impl) chImpl) x).run (st, []) := by
  rw [← run_ambientLogged impl chImpl x st [], Functor.map_map]
  refine (LawfulFunctor.id_map _).symm.trans (congrArg (· <$> _) (funext fun z => ?_))
  simp

private theorem ambientLogged_map {α β : Type} (f : α → β) (x : OracleComp (ambient + chal) α) :
    ambientLogged (f <$> x) = (fun z => (f z.1, z.2)) <$> ambientLogged x := by
  simp [ambientLogged, Functor.map_map]

private theorem ambientLogged_fixProverTape_run {α : Type} (tape : OracleComp.CoinTape)
    (x : OracleComp ((unifSpec + ambient) + chal) α) (k : ℕ) :
    ambientLogged ((simulateQ (QueryImpl.fixProverTape tape) x).run k) =
      (fun z : (α × QueryLog (unifSpec + ambient)) × ℕ =>
        ((z.1.1, z.2), z.1.2.publicQueries)) <$>
          (simulateQ (QueryImpl.fixProverTape tape) (ambientLogged x)).run k := by
  have hcoin (q : ℕ) (k : ℕ) :
      ((QueryImpl.fixProverTape (oSpec := ambient) (chal := chal) tape)
        (.inl (.inl q))).run k = pure (tape k q, k + 1) := rfl
  have hworld (q : ι) (k : ℕ) :
      ((QueryImpl.fixProverTape (oSpec := ambient) (chal := chal) tape)
        (.inl (.inr q))).run k = (fun a => (a, k)) <$>
          liftM ((ambient + chal).query (.inl q)) := rfl
  have hchal (q : κ) (k : ℕ) :
      ((QueryImpl.fixProverTape (oSpec := ambient) (chal := chal) tape)
        (.inr q)).run k = (fun a => (a, k)) <$> liftM ((ambient + chal).query (.inr q)) := rfl
  induction x using OracleComp.inductionOn generalizing k with
  | pure a => simp [ambientLogged_pure, QueryLog.publicQueries, QueryLog.snd]
  | query_bind t next ih =>
    rw [ambientLogged_query_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map]
    rcases t with (q | q) | q
    · simp only [hcoin, LawfulMonad.pure_bind, Functor.map_map]
      exact ih (tape k q) (k + 1)
    · simp only [hworld, _root_.map_bind, bind_map_left]
      rw [ambientLogged_query_bind (.inl q)]
      refine bind_congr fun a => ?_
      rw [ih, Functor.map_map, Functor.map_map]
      rfl
    · simp only [hchal, _root_.map_bind, bind_map_left]
      rw [ambientLogged_query_bind (.inr q)]
      refine bind_congr fun a => ?_
      rw [ih, Functor.map_map, Functor.map_map]
      rfl

/-- Fixing the prover's tape and logging its world queries gives the public projection of the
logged run with the same tape. Both logs retain the world answers in order. -/
theorem ambientLogged_fixProverTape {α : Type} (tape : OracleComp.CoinTape)
    (x : OracleComp ((unifSpec + ambient) + chal) α) (k : ℕ) :
    ambientLogged ((simulateQ (QueryImpl.fixProverTape tape) x).run' k) =
      (simulateQ (QueryImpl.fixProverTape tape)
        ((fun z => (z.1, z.2.publicQueries)) <$> ambientLogged x)).run' k := by
  rw [StateT.run'_eq, ambientLogged_map, ambientLogged_fixProverTape_run]
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]

end Logging

section LoggedProver

variable {σ StmtIn WitIn StmtOut WitOut : Type}

/-- Counterpart-first execution of an embedded legacy prover, decoded, is the legacy prover
run. -/
theorem decode_runWith_counterpartFirst (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    (fun r => (decode pSpec r.1, r.2.1)) <$> runWith .counterpartFirst (protocol pSpec)
        ((embedProver P stmt wit).simulate (liftShared oSpec pSpec))
        (legacySampler pSpec (challengeOracle oSpec pSpec)) = P.run stmt wit := by
  rw [prover_run_eq_foldFrom, map_eq_bind_pure_comp]
  exact runWith_embedFrom P (fun tr o => pure (tr, o)) n 0 (Nat.zero_add n) default
    (P.input (stmt, wit))

/-- **Logged prover phase.** The interaction-layer prover-sampler run of an embedded legacy
prover, with its shared-oracle log, has the legacy logged prover run's distribution of
decoded result, shared-oracle log and final state, from every state. -/
theorem runEq_ambientLogged_prover (impl : QueryImpl oSpec (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    RunEq (expHandler impl (plainChallengeImpl chImpl)) (expHandler impl chImpl)
      ((fun z => ((decode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged
        (Interaction.TwoParty.Lens.run (protocol pSpec)
          ((embedProver P stmt wit).simulate ⟨fun q =>
            liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query (.inl q))⟩)
          (sampler plainRoles (protocol pSpec) (fun c =>
            liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query (.inr c))))))
      (ambientLogged (P.run stmt wit)) := fun st => by
  rw [simulateQ_map, StateT.run_map, run_ambientLogged_nil, run_ambientLogged_nil,
    Functor.map_map, simulateQ_expHandler_challengeReindex, simulateQ_challengeReindex_run,
    ← decode_runWith_counterpartFirst P stmt wit, simulateQ_map, StateT.run_map,
    Functor.map_map]
  exact ((distEqFrom_runWith (logImpl impl) chImpl _ _ _ fun _ =>
    (stateless_challengeOracle (logImpl impl) chImpl _).map _) (st, [])).map _

end LoggedProver

section CoinFixing

variable {κ α β σ : Type} {spec : OracleSpec ι} {chal : OracleSpec κ}

local notation "Double" => unifSpec + unifSpec

/-- Lift a probabilistic computation so that all its draws use the public randomness slot. -/
private def worldDraw {γ : Type} (d : ProbComp γ) : OracleComp Double γ :=
  letI := @OracleQuery.subSpec_add_right _ _ unifSpec unifSpec
  liftComp d Double

private def both : QueryImpl Double ProbComp := QueryImpl.id' unifSpec + QueryImpl.id' unifSpec

private abbrev fixed (tape : CoinTape) : QueryImpl Double (StateT ℕ ProbComp) :=
  fixTape (m := ProbComp) tape + (QueryImpl.id' unifSpec).liftTarget (StateT ℕ ProbComp)

private theorem uniform_worldDraw {γ : Type} (d : ProbComp γ) :
    simulateQ both (worldDraw d) = d := by
  rw [worldDraw, both, QueryImpl.simulateQ_add_liftComp_right, simulateQ_id']

private theorem fixed_worldDraw {γ : Type} (t : CoinTape) (d : ProbComp γ) :
    simulateQ (fixed t) (worldDraw d) = liftM d := by
  rw [worldDraw, fixed, QueryImpl.simulateQ_add_liftComp_right, simulateQ_liftTarget, simulateQ_id']

/-- Interpret a legacy program from a given state, routing the prover's private draws to the
left slot and draws made by the world, challenge handler and continuation to the right slot. -/
private def coinTree (handler : QueryImpl (spec + chal) (StateT σ ProbComp))
    (finish : α → σ → ProbComp β) (x : OracleComp ((unifSpec + spec) + chal) α) :
    σ → OracleComp Double β :=
  OracleComp.construct (C := fun _ => σ → OracleComp Double β)
    (fun a s => worldDraw (finish a s))
    (fun q _ next s => match q with
      | .inl (.inl n) => (unifSpec + unifSpec).query (.inl n) >>= fun v => next v s
      | .inl (.inr i) => worldDraw ((handler (.inl i)).run s) >>= fun z => next z.1 z.2
      | .inr c => worldDraw ((handler (.inr c)).run s) >>= fun z => next z.1 z.2) x

private theorem uniform_coinTree (impl : QueryImpl spec (StateT σ ProbComp))
    (ch : QueryImpl chal ProbComp) (finish : α → σ → ProbComp β)
    (x : OracleComp ((unifSpec + spec) + chal) α) (s : σ) :
    simulateQ both (coinTree (expHandler impl ch) finish x s) =
      ((simulateQ (expHandler ((QueryImpl.id' unifSpec).liftTarget (StateT σ ProbComp) + impl) ch)
        x).run s >>= fun z => finish z.1 z.2) := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure a => simp [coinTree, uniform_worldDraw]
  | query_bind q k ih =>
    rcases q with (q | i) | c
    · change simulateQ both ((unifSpec + unifSpec).query (.inl q) >>= fun v =>
        coinTree (expHandler impl ch) finish (k v) s) = _
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      simpa [both, expHandler, QueryImpl.addLift_def, bind_map_left] using
        (bind_congr (x := (QueryImpl.id' unifSpec) q) fun u => ih u s)
    · change simulateQ both (worldDraw ((impl i).run s) >>= _) = _
      simp only [simulateQ_bind, uniform_worldDraw, simulateQ_spec_query, StateT.run_bind,
        bind_assoc]
      exact bind_congr fun z => ih z.1 z.2
    · change simulateQ both (worldDraw (((expHandler impl ch) (.inr c)).run s) >>= _) = _
      simp only [simulateQ_bind, uniform_worldDraw, simulateQ_spec_query, StateT.run_bind,
        bind_assoc]
      exact bind_congr fun z => ih z.1 z.2

private theorem fixed_coinTree (impl : QueryImpl spec (StateT σ ProbComp))
    (ch : QueryImpl chal ProbComp) (finish : α → σ → ProbComp β) (t : CoinTape)
    (x : OracleComp ((unifSpec + spec) + chal) α) (s : σ) (pos : ℕ) :
    (simulateQ (fixed t) (coinTree (expHandler impl ch) finish x s)).run' pos =
      ((simulateQ (expHandler impl ch) ((simulateQ (QueryImpl.fixProverTape t) x).run' pos)).run s
        >>= fun z => finish z.1 z.2) := by
  induction x using OracleComp.inductionOn generalizing s pos with
  | pure a => simp [coinTree, fixed_worldDraw, StateT.run'_eq]
  | query_bind q k ih =>
    rcases q with (q | i) | c
    · change (simulateQ (fixed t) ((unifSpec + unifSpec).query (.inl q) >>= fun u =>
        coinTree (expHandler impl ch) finish (k u) s)).run' pos = _
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind]
      rw [show ((fixed t) (.inl q)).run pos = pure (t pos q, pos + 1) from rfl,
        show ((QueryImpl.fixProverTape (oSpec := spec) (chal := chal) t)
          (.inl (.inl q))).run pos = pure (t pos q, pos + 1) from rfl]
      simp only [LawfulMonad.pure_bind]
      exact ih (t pos q) s (pos + 1)
    · change (simulateQ (fixed t) (worldDraw ((impl i).run s) >>= fun z =>
        coinTree (expHandler impl ch) finish (k z.1) z.2)).run' pos = _
      simp only [simulateQ_bind, fixed_worldDraw, StateT.run'_eq, StateT.run_bind,
        StateT.run_monadLift, _root_.map_bind, simulateQ_spec_query]
      simpa [QueryImpl.fixProverTape, QueryImpl.addLift_def, QueryImpl.restrictLeft,
        QueryImpl.id', QueryImpl.id, StateT.run'_eq, bind_assoc, bind_map_left, expHandler] using
        (bind_congr (x := (impl i).run s) fun z => ih z.1 z.2 pos)
    · change (simulateQ (fixed t) (worldDraw (((expHandler impl ch) (.inr c)).run s) >>= fun z =>
        coinTree (expHandler impl ch) finish (k z.1) z.2)).run' pos = _
      simp only [simulateQ_bind, fixed_worldDraw, StateT.run'_eq, StateT.run_bind,
        StateT.run_monadLift, _root_.map_bind, simulateQ_spec_query]
      simpa [QueryImpl.fixProverTape, QueryImpl.addLift_def, QueryImpl.restrictRight,
        QueryImpl.id', QueryImpl.id, StateT.run'_eq, bind_assoc, bind_map_left, expHandler] using
        (bind_congr (x := ch c) fun u => ih u s pos)

/-- For each terminal event, some coin-free prover attains at least the given prover's event
probability under the same world and challenge handlers. The event is tested on the result of
a possibly randomized continuation that receives the transcript, prover output and public log,
and starts from the final world state. -/
theorem _root_.Prover.exists_coinFree_runWithLog_le
    {StmtIn W T U : Type} [∀ i, SampleableType (pSpec.Challenge i)]
    (P : _root_.Prover (unifSpec + oSpec) StmtIn W T U pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp)) (stmt : StmtIn) (wit : W)
    (finish : ((FullTranscript pSpec × T × U) × QueryLog oSpec) → StateT σ ProbComp β)
    (bad : β → Prop) :
    ∃ P₀ : _root_.Prover oSpec StmtIn W T U pSpec,
      Pr{
        let st ← init
        let z ← (simulateQ (expHandler
        ((QueryImpl.id' unifSpec).liftTarget (StateT σ ProbComp) + impl)
        ProtocolSpec.challengeQueryImpl) (ambientLogged (P.run stmt wit))).run st
        let b ← (finish (z.1.1, z.1.2.publicQueries)).run' z.2}[bad b] ≤
      Pr{
        let st ← init
        let z ← (simulateQ (expHandler impl ProtocolSpec.challengeQueryImpl)
        (ambientLogged (P₀.run stmt wit))).run st
        let b ← (finish z.1).run' z.2}[bad b] := by
  let x := (fun z => (z.1, z.2.publicQueries)) <$> ambientLogged (P.run stmt wit)
  let tail := fun z s => (finish z).run' s
  let tree := worldDraw init >>= coinTree (expHandler impl ProtocolSpec.challengeQueryImpl) tail x
  obtain ⟨t, ht⟩ := exists_tape_prEvent_le tree bad
  refine ⟨P.fixTape t, ?_⟩
  have hr : simulateQ both tree = (do
      let st ← init
      let z ← (simulateQ (expHandler
        ((QueryImpl.id' unifSpec).liftTarget (StateT σ ProbComp) + impl)
        ProtocolSpec.challengeQueryImpl) (ambientLogged (P.run stmt wit))).run st
      (finish (z.1.1, z.1.2.publicQueries)).run' z.2) := by
    simp only [tree, simulateQ_bind, uniform_worldDraw, uniform_coinTree, x, simulateQ_map,
      StateT.run_map, bind_map_left, tail]
  have hf : (simulateQ (fixed t) tree).run' 0 = (do
      let st ← init
      let z ← (simulateQ (expHandler impl ProtocolSpec.challengeQueryImpl)
        (ambientLogged ((P.fixTape t).run stmt wit))).run st
      (finish z.1).run' z.2) := by
    rw [P.run_fixTape, ambientLogged_fixProverTape]
    simp only [tree, simulateQ_bind, fixed_worldDraw, StateT.run'_bind', StateT.run_monadLift,
      bind_assoc, LawfulMonad.pure_bind, monadLift_self, fixed_coinTree, x, tail]
  change Pr{let b ← simulateQ both tree}[bad b] ≤
    Pr{let b ← (simulateQ (fixed t) tree).run' 0}[bad b] at ht
  rw [hr, hf] at ht
  simpa only [prEvent_norm] using ht

end CoinFixing

section CoinClosure

open scoped NNReal

variable {σ StmtIn WitIn StmtOut WitOut : Type}

private theorem soundness_run_eq_logged
    (V : _root_.Verifier oSpec StmtIn StmtOut pSpec)
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    ((_root_.Reduction.mk P V).run stmt wit).run =
      (ambientLogged (P.run stmt wit) >>= fun z => do
        let out ← liftComp (V.verify stmt z.1.1).run (oSpec + [pSpec.Challenge]ₒ)
        pure (out.map (z.1, ·))) := by
  have h : Prod.fst <$> ambientLogged (P.run stmt wit) = P.run stmt wit := by
    simp only [ambientLogged, Functor.map_map]
    change Prod.fst <$> (simulateQ (QueryImpl.id' _).withLogging (P.run stmt wit)).run = _
    rw [QueryImpl.fst_map_run_withLogging, simulateQ_id']
  rw [_root_.Reduction.run_run_eq_bind]
  change (P.run stmt wit >>= _) = _
  conv_lhs => rw [← h, bind_map_left]

variable [∀ i, SampleableType (pSpec.Challenge i)]

private theorem run'_bind_proj {α β : Type} (action : StateT σ ProbComp α)
    (finish : α → StateT σ ProbComp β) (st : σ) :
    (action >>= finish).run' st = (action.run st >>= fun z => (finish z.1).run' z.2) := by
  rw [StateT.run'_bind']

private theorem prEvent_soundness_logged
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (V : _root_.Verifier oSpec StmtIn StmtOut pSpec) (langOut : Set StmtOut)
    (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    Pr{let ⟨_, out⟩ ← OptionT.mk do
      (simulateQ (expHandler impl ProtocolSpec.challengeQueryImpl)
        ((_root_.Reduction.mk P V).run stmt wit).run).run' (← init)}[out ∈ langOut] =
    Pr{
      let st ← init
      let z ← (simulateQ (expHandler impl ProtocolSpec.challengeQueryImpl)
        (ambientLogged (P.run stmt wit))).run st
      let result ← ((Option.map (z.1.1, ·)) <$>
        simulateQ impl (V.verify stmt z.1.1.1).run).run' z.2
    }[result.elim False (fun r => r.2 ∈ langOut)] := by
  rw [OptionT.prEvent_mk, soundness_run_eq_logged]
  simp only [simulateQ_bind, run'_bind_proj, expHandler, QueryImpl.addLift_def,
    QueryImpl.liftTarget_self, LawfulMonad.bind_pure_comp, simulateQ_map,
    QueryImpl.simulateQ_add_liftComp_left, prEvent_norm]

/-- Legacy soundness against provers without private coins bounds the soundness error against
provers with adaptive private coin queries. -/
theorem _root_.Verifier.soundness_withCoins
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    {V : _root_.Verifier oSpec StmtIn StmtOut pSpec} {langIn : Set StmtIn}
    {langOut : Set StmtOut} {ε : ℝ≥0} (h : V.soundness init impl langIn langOut ε) :
    (V.liftOracles (targetSpec := unifSpec + oSpec)).soundness init
      ((QueryImpl.id' unifSpec).addLift impl) langIn langOut ε := by
  intro Aux W aux P stmt hStmt
  dsimp only
  rw [prEvent_soundness_logged]
  have hVerify (tr : FullTranscript pSpec) :
      simulateQ ((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp))
        ((V.liftOracles (targetSpec := unifSpec + oSpec)).verify stmt tr).run =
      simulateQ impl (V.verify stmt tr).run :=
    QueryImpl.simulateQ_add_liftComp_right _ _ _
  simp only [hVerify]
  obtain ⟨P₀, hP₀⟩ := P.exists_coinFree_runWithLog_le init impl stmt aux
    (fun z => (Option.map (z.1, ·)) <$> simulateQ impl (V.verify stmt z.1.1).run)
    (fun result => result.elim False (fun r => r.2 ∈ langOut))
  have hBound := h Aux W aux P₀ stmt hStmt
  dsimp only at hBound
  rw [prEvent_soundness_logged] at hBound
  exact hP₀.trans hBound

/-- Legacy knowledge soundness for a fixed extractor gives the same error bound against
provers with adaptive private coins. The lifted extractor reads the public logs. The event
requires an accepting run satisfying the output relation and no extracted witness that
satisfies the input relation. -/
theorem _root_.Verifier.knowledgeSoundnessWith_withCoins
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    {V : _root_.Verifier oSpec StmtIn StmtOut pSpec}
    {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}
    {E : _root_.Extractor.Straightline oSpec StmtIn WitIn WitOut pSpec}
    {ε : ℝ≥0} (h : V.knowledgeSoundnessWith init impl relIn relOut E ε) :
    (V.liftOracles (targetSpec := unifSpec + oSpec)).knowledgeSoundnessWith init
      ((QueryImpl.id' unifSpec).addLift impl) relIn relOut (combinedExtractor E.withCoins) ε := by
  intro Aux stmt aux P
  dsimp only
  rw [OptionT.prEvent_mk, legacy_exec_run]
  simp only [simulateQ_bind, run'_bind_proj, simulateQ_knowledgeTail_withCoins, prEvent_norm]
  obtain ⟨P₀, hP₀⟩ := P.exists_coinFree_runWithLog_le init impl stmt aux
    (fun z => simulateQ (expHandler impl ProtocolSpec.challengeQueryImpl)
      (knowledgeTail [pSpec.Challenge]ₒ V E stmt z))
    (fun result => result.elim False (fun r =>
      (∀ wit ∈ r.2.1, (r.1, wit) ∉ relIn) ∧ (r.2.2.1, r.2.2.2) ∈ relOut))
  have hBound := h Aux stmt aux P₀
  dsimp only at hBound
  rw [OptionT.prEvent_mk, legacy_exec_run] at hBound
  simp only [simulateQ_bind, run'_bind_proj, prEvent_norm] at hBound
  exact hP₀.trans hBound

end CoinClosure

end Interactive.Legacy
