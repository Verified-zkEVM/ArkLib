/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ErrorBound
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ReferenceExecution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds
public import ArkLib.Security.PrivateCoins
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Tagged honest duplex-sponge execution

The honest program tags absorption and squeezing separately. The rate-block budget bounds
both kinds of permutation queries, and reindexing gives the input to the permutation game.

## Main definitions

* `DuplexSpongeFS.CompletenessError.TaggedExecution.spec` separates private coins, the public sponge
  oracle, and tagged squeezing.
* `DuplexSpongeFS.CompletenessError.TaggedExecution.saltedRun` draws a salt and retains the message
  prefix, sponge, and private state of the tagged honest prover.
* `DuplexSpongeFS.CompletenessError.TaggedGame.reindex` maps the tagged execution into auxiliary,
  normal permutation, and programming queries.

## Main results

* `DuplexSpongeFS.CompletenessError.TaggedExecution.saltedRun_real_finalState` gives the same final
  private-state law as the salted reference runner when the public sponge realization is fixed.
* `DuplexSpongeFS.CompletenessError.TaggedBounds.saltedRun_blocks_bound` bounds both permutation
  tags by the rounded block costs of the salt and protocol messages.
* `DuplexSpongeFS.CompletenessError.TaggedGame.reindex_bound` transports that budget through the
  permutation game's oracle reindexing.
The salted comparison run uses a classically supplied uniform salt sampler. The tagged
query-routing and block-counting operations remain computable.

-/

@[expose] public section

/-! ## Tagged prover execution -/

section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.CompletenessError.TaggedExecution

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-- Private coins, the original public oracle, and separately tagged squeezing calls. -/
abbrev spec (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] :=
  unifSpec + (duplexSpongeOracle StmtIn U +
    forwardPermutationOracle (CanonicalSpongeState U))

/-- Explicit injection of private coins. -/
def coins {A : Type} (oa : ProbComp A) : OracleComp (spec StmtIn U) A :=
  simulateQ (⟨fun q => query (spec := spec StmtIn U) (.inl q)⟩) oa

/-- Explicit injection of the initial hash query. -/
def hash {A : Type} (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    OracleComp (spec StmtIn U) A :=
  simulateQ (⟨fun q => query (spec := spec StmtIn U) (.inr (.inl (.inl q)))⟩) oa

/-- Original forward queries, used only by absorption inside the honest argument prover. -/
def normal {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    OracleComp (spec StmtIn U) A :=
  simulateQ (⟨fun q => query (spec := spec StmtIn U) (.inr (.inl (.inr (.inl q))))⟩) oa

/-- Separately tagged forward queries, used by squeezing. -/
def special {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    OracleComp (spec StmtIn U) A :=
  simulateQ (⟨fun q => query (spec := spec StmtIn U) (.inr (.inr q))⟩) oa

/-- In the real execution both permutation tags use the original forward oracle. -/
def realImpl (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) :
    QueryImpl (spec StmtIn U) ProbComp :=
  QueryImpl.id' unifSpec + (publicImpl +
    (⟨fun x => publicImpl (.inr (.inl x))⟩ :
      QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp))

/-- Canonical coins are unchanged by the real interpretation. -/
theorem simulateQ_real_coins {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : ProbComp A) : simulateQ (realImpl publicImpl) (coins oa) = oa := by
  simp only [coins, ← QueryImpl.simulateQ_compose]
  have h : (realImpl publicImpl).compose
      (⟨fun q => query (spec := spec StmtIn U) (.inl q)⟩) =
      QueryImpl.id' unifSpec := by
    apply QueryImpl.ext; intro q
    simp [QueryImpl.compose, realImpl]
  rw [h]
  simp

/-- Hash calls retain their original handler. -/
theorem simulateQ_real_hash {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    simulateQ (realImpl publicImpl) (hash oa) =
      simulateQ (⟨fun x => publicImpl (.inl x)⟩) oa := by
  simp only [hash, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, realImpl]

/-- Absorption calls retain their original forward handler. -/
theorem simulateQ_real_normal {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (realImpl publicImpl) (normal oa) =
      simulateQ (⟨fun x => publicImpl (.inr (.inl x))⟩) oa := by
  simp only [normal, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, realImpl]

/-- In the real execution the tagged squeezing calls use that same forward handler. -/
theorem simulateQ_real_special {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (realImpl publicImpl) (special oa) =
      simulateQ (⟨fun x => publicImpl (.inr (.inl x))⟩) oa := by
  simp only [special, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, realImpl]

/-- Honest prover state, with exactly the messages accumulated by the existing DSFS runner. -/
abbrev RunState (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin (n + 1)) :=
  pSpec.MessagesUpTo i × CanonicalDuplexSponge U × prover.PrvState i

/-- In a `P → V` round, absorb the encoded message `encodeᵢ(mᵢ)` using the normal tag.
In a `V → P` round, squeeze `ℓ_V(i)` units using the special tag and give their decoding
`decodeᵢ(xᵢ)` to the prover. -/
def round (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin n) (state : RunState (U := U) prover i.castSucc) :
    OracleComp (spec StmtIn U) (RunState (U := U) prover i.succ) :=
  match h : pSpec.dir i with
  | .P_to_V => do
    let msg ← coins (prover.sendMessage ⟨i, h⟩ state.2.2)
    let sponge ← normal (state.2.1.absorb (Codec.encode ⟨i, h⟩ msg.1).toList)
    pure (state.1.concat h msg.1, sponge, msg.2)
  | .V_to_P => do
    let receive ← coins (prover.receiveChallenge ⟨i, h⟩ state.2.2)
    let output ← special (state.2.1.squeeze (verifierMessageSize (pSpec := pSpec) ⟨i, h⟩))
    pure (state.1.extend h, output.2, receive (Codec.decode ⟨i, h⟩ output.1))

/-- Run a prefix from a supplied initial sponge. -/
def run (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (initial : OracleComp (spec StmtIn U) (CanonicalDuplexSponge U))
    (state : prover.PrvState 0) (i : Fin (n + 1)) :
    OracleComp (spec StmtIn U) (RunState (U := U) prover i) :=
  Fin.induction
    (do let sponge ← initial; pure (default, sponge, state))
    (fun j previous => previous >>= round prover j) i

/-- The actual salted initialization, with all its original permutation queries retained. -/
def initializeSalt {δ : ℕ} (stmt : StmtIn) (salt : Vector U δ) :
    OracleComp (spec StmtIn U) (CanonicalDuplexSponge U) := do
  let sponge ← hash (DuplexSponge.start stmt)
  normal (sponge.absorb salt.toList)

/-- Run the honest salted prover while retaining the complete final state. -/
def saltedRun (δ : ℕ) [VCVCompatible U] [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    OracleComp (spec StmtIn U) (Vector U δ × RunState (U := U) P (Fin.last n)) := do
  let salt ← coins ($ᵗ (Vector U δ))
  let result ← run P (initializeSalt stmt salt) (P.input (stmt, wit)) (Fin.last n)
  pure (salt, result)

/-- Pin the original DSFS forward lift to the forward, not inverse, public slot. -/
@[reducible]
def forwardLift : MonadLiftT
    (OracleQuery (forwardPermutationOracle (CanonicalSpongeState U)))
    (OracleQuery (unifSpec + duplexSpongeOracle StmtIn U)) where
  monadLift q := ⟨.inr (.inr (.inl q.input)), q.cont⟩

omit [SpongeUnit U] in
/-- Interpretation of the explicitly pinned original forward lift. -/
theorem simulateQ_base_forward {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (liftComp oa (unifSpec + duplexSpongeOracle StmtIn U) (h := forwardLift)) =
      simulateQ (⟨fun x => publicImpl (.inr (.inl x))⟩) oa := by
  simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  change (publicImpl (.inr (.inl q)) >>= pure) = _
  simp

omit [SpongeUnit U] in
/-- The original prover's private coin inclusion is the identity under canonical coins. -/
theorem simulateQ_base_coins {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : ProbComp A) :
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (liftM oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) = oa := by
  simpa only [simulateQ_id'] using
    QueryImpl.simulateQ_add_liftM_left (QueryImpl.id' unifSpec) publicImpl oa

/-- Each tagged real round is exactly the existing executable DSFS prover round. -/
theorem simulateQ_real_round [∀ i, VCVCompatible (pSpec.Challenge i)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (i : Fin n) (state : RunState (U := U) P i.castSucc) :
    simulateQ (realImpl publicImpl) (round P i state) =
      simulateQ (QueryImpl.id' unifSpec + publicImpl)
        (do
      let ⟨messages, sponge, state⟩ ← pure state
      match hDir : pSpec.dir i with
      | .V_to_P => do
        let idx : pSpec.ChallengeIdx := ⟨i, hDir⟩
        let inst : Deserialize (pSpec.Challenge idx) (Vector U (verifierMessageSize idx)) :=
          Codec.instDeserializeChallenge idx
        let f ← P.receiveChallenge idx state
        let (verifierMessage, newSponge) ←
          OracleComp.liftComp (DuplexSponge.squeeze sponge (verifierMessageSize idx))
            (unifSpec + duplexSpongeOracle StmtIn U) (h := dsfsForwardPermutationLift)
        -- Deserialize the verifier message
        let decodedVerifierMessage : pSpec.Challenge idx := inst.deserialize verifierMessage
        return ⟨messages.extend hDir, newSponge, f decodedVerifierMessage⟩
      | .P_to_V => do
        let idx : pSpec.MessageIdx := ⟨i, hDir⟩
        let inst : Serialize (pSpec.Message idx) (Vector U (proverMessageSize idx)) :=
          Codec.instSerializeMessage idx
        let ⟨msg, newState⟩ ← P.sendMessage idx state
        let serializedMessage : Vector U (proverMessageSize idx) := inst.serialize msg
        let newSponge ← OracleComp.liftComp (DuplexSponge.absorb sponge serializedMessage.toList)
          (unifSpec + duplexSpongeOracle StmtIn U) (h := dsfsForwardPermutationLift)
        return ⟨messages.concat hDir msg, newSponge, newState⟩) := by
  simp only [round, pure_bind]
  split <;> rename_i hDir <;> split <;> rename_i hDir'
  · cases hDir.symm.trans hDir'
  · simp only [simulateQ_bind, simulateQ_real_coins, simulateQ_real_normal,
      simulateQ_base_forward, simulateQ_pure]
    congr 1
    symm
    exact simulateQ_base_coins publicImpl (P.sendMessage ⟨i, hDir⟩ state.2.2)
  · simp only [simulateQ_bind, simulateQ_real_coins, simulateQ_real_special,
      simulateQ_base_forward, simulateQ_pure]
    congr 1
    symm
    exact simulateQ_base_coins publicImpl (P.receiveChallenge ⟨i, hDir⟩ state.2.2)
  · cases hDir.symm.trans hDir'

/-- The real interpretation recovers each reconstructed prefix of the full reference runner. -/
theorem simulateQ_real_run [∀ i, VCVCompatible (pSpec.Challenge i)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicAnswer : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (state : P.PrvState 0)
    (i : Fin (n + 1)) :
    simulateQ (realImpl (⟨fun q => pure (publicAnswer q)⟩ : QueryImpl _ ProbComp))
      (run P (initializeSalt stmt salt) state i) =
      simulateQ (QueryImpl.id' unifSpec +
        (⟨fun q => pure (publicAnswer q)⟩ : QueryImpl _ ProbComp))
        (ScheduledExecution.reconstructedRun P salt i stmt state) := by
  induction i using Fin.induction with
  | zero =>
    simp only [run, Fin.induction_zero, ScheduledExecution.reconstructedRun_zero, initializeSalt,
      simulateQ_bind, simulateQ_real_hash, simulateQ_real_normal,
      simulateQ_base_forward, simulateQ_pure, bind_assoc]
    congr 1
  | succ i ih =>
    have hi : ScheduledExecution.interp (QueryImpl.id' unifSpec) publicAnswer =
        QueryImpl.id' unifSpec +
          (⟨fun q => pure (publicAnswer q)⟩ : QueryImpl _ ProbComp) := by
      apply QueryImpl.ext; intro q
      cases q <;> rfl
    rw [← hi, ScheduledExecution.reconstructedRun_succ, hi]
    simp only [run, Fin.induction_succ]
    simp only [simulateQ_bind]
    simp only [run] at ih
    rw [ih]
    apply bind_congr
    intro previous
    exact simulateQ_real_round P
      (⟨fun q => pure (publicAnswer q)⟩ : QueryImpl _ ProbComp) i previous

/-- Discarding the reconstructed sponge gives the actual reference runner's final private state. -/
theorem saltedRun_real_finalState [VCVCompatible U]
    [∀ i, VCVCompatible (pSpec.Challenge i)] (δ : ℕ)
    [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (stmt : StmtIn) (wit : WitIn) :
    ((fun z => z.2.2.2) <$>
      simulateQ (realImpl (⟨fun q => pure (f q)⟩ : QueryImpl _ ProbComp))
        (saltedRun δ P stmt wit))
      =ᵈ (do
        let salt ← $ᵗ (Vector U δ)
        let z ← simulateQ (ScheduledExecution.interp (QueryImpl.id' unifSpec) f)
          (ProofExecution.referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit)))
        pure z.2.2) := by
  let : MeasurableSpace (P.PrvState (Fin.last n)) := ⊤
  apply EvalDistEq.of_evalDist_eq
  simp only [saltedRun, simulateQ_bind, simulateQ_pure, simulateQ_real_coins, map_bind, map_pure]
  apply evalDist_bind_congr
  intro salt
  have hi : ScheduledExecution.interp (QueryImpl.id' unifSpec) f =
      QueryImpl.id' unifSpec + (⟨fun q => pure (f q)⟩ : QueryImpl _ ProbComp) := by
    apply QueryImpl.ext; intro q
    cases q <;> rfl
  rw [simulateQ_real_run, ← hi]
  simp only [ScheduledExecution.reconstructedRun, simulateQ_bind, simulateQ_pure, bind_assoc,
    pure_bind]
  apply evalDist_bind_congr
  intro z
  exact OracleComp.evalDist_bind_const _ _

end DuplexSpongeFS.CompletenessError.TaggedExecution

end

/-! ## The honest permutation-query budget -/

section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.CompletenessError.TaggedBounds

open TaggedExecution

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- Count normal and tagged permutation queries, but neither private coins nor hash queries. -/
def permutationQuery : (spec StmtIn U).Domain → Bool
  | .inl _ => false
  | .inr (.inl (.inl _)) => false
  | .inr (.inl (.inr _)) => true
  | .inr (.inr _) => true

omit [SpongeSize U] in
theorem simulateQ_zero {ι κ A : Type} {src : OracleSpec ι} {dst : OracleSpec κ}
    (impl : QueryImpl src (OracleComp dst)) (count : dst.Domain → Prop) [DecidablePred count]
    (hstep : ∀ q, IsQueryBoundP (impl q) count 0) (oa : OracleComp src A) :
    IsQueryBoundP (simulateQ impl oa) count 0 := by
  exact (isQueryBoundP_false oa 0).simulateQ_of_step (fun _ h => h.elim)
    (fun q _ => hstep q)

omit [SpongeSize U] in
private theorem simulateQ_bound {ι κ A : Type} {src : OracleSpec ι} {dst : OracleSpec κ}
    (impl : QueryImpl src (OracleComp dst)) (count : dst.Domain → Prop) [DecidablePred count]
    (hstep : ∀ q, IsQueryBoundP (impl q) count 1) (oa : OracleComp src A)
    (bound : ℕ) (h : IsTotalQueryBound oa bound) :
    IsQueryBoundP (simulateQ impl oa) count bound := by
  simpa using IsQueryBoundP.simulateQ_of_step_le_total h hstep

omit [SpongeSize U] in
/-- Transfer a predicate query budget through handlers costing at most one for each counted
source query and zero for every other query. No uniform interpretation of the target is needed. -/
theorem simulateQ_count_bound {ι κ A : Type} {src : OracleSpec ι} {dst : OracleSpec κ}
    (impl : QueryImpl src (OracleComp dst))
    (sourceCount : src.Domain → Prop) [DecidablePred sourceCount]
    (targetCount : dst.Domain → Prop) [DecidablePred targetCount]
    (hstep : ∀ q, IsQueryBoundP (impl q) targetCount (if sourceCount q then 1 else 0))
    (oa : OracleComp src A) {bound : ℕ} (h : IsQueryBoundP oa sourceCount bound) :
    IsQueryBoundP (simulateQ impl oa) targetCount bound := by
  exact h.simulateQ_of_step (fun q hq => by simpa [hq] using hstep q)
    (fun q hq => by simpa [hq] using hstep q)

omit [VCVCompatible U] in
/-- Arbitrarily many private-coin queries use no permutation budget. -/
theorem coins_bound {A : Type} (oa : ProbComp A) :
    IsQueryBoundP (coins (StmtIn := StmtIn) (U := U) oa)
      (fun q => permutationQuery q = true) 0 := by
  apply simulateQ_zero
  intro q
  exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩

omit [VCVCompatible U] in
/-- Arbitrarily many hash queries use no permutation budget. -/
theorem hash_bound {A : Type} (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    IsQueryBoundP (hash (U := U) oa) (fun q => permutationQuery q = true) 0 := by
  apply simulateQ_zero
  intro q
  exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩

omit [VCVCompatible U] in
/-- The normal tag preserves an ordinary forward-oracle query bound. -/
theorem normal_bound {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A)
    {bound : ℕ} (h : IsTotalQueryBound oa bound) :
    IsQueryBoundP (normal (StmtIn := StmtIn) oa)
      (fun q => permutationQuery q = true) bound := by
  unfold normal
  apply simulateQ_bound _ _ ?_ oa bound h
  intro q
  exact ⟨Or.inr (by decide), fun _ => trivial⟩

omit [VCVCompatible U] in
/-- The squeezing tag preserves an ordinary forward-oracle query bound. -/
theorem special_bound {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A)
    {bound : ℕ} (h : IsTotalQueryBound oa bound) :
    IsQueryBoundP (special (StmtIn := StmtIn) oa)
      (fun q => permutationQuery q = true) bound := by
  unfold special
  apply simulateQ_bound _ _ ?_ oa bound h
  intro q
  exact ⟨Or.inr (by decide), fun _ => trivial⟩

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] in
/-- A prover round costs the encoded prover message length. -/
private theorem roundCost_of_prover {i : Fin n} (h : pSpec.dir i = .P_to_V) :
    roundCost (pSpec := pSpec) (U := U) i = proverMessageSize ⟨i, h⟩ := by
  unfold roundCost
  split <;> rename_i hDir
  · rfl
  · cases h.symm.trans hDir

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] in
/-- A verifier round costs the encoded verifier message length. -/
private theorem roundCost_of_verifier {i : Fin n} (h : pSpec.dir i = .V_to_P) :
    roundCost (pSpec := pSpec) (U := U) i = verifierMessageSize ⟨i, h⟩ := by
  unfold roundCost
  split <;> rename_i hDir
  · cases h.symm.trans hDir
  · rfl

omit [VCVCompatible U] in
/-- Honest rounds obey their rate-block budget even from arbitrary valid sponge cursors. -/
theorem round_blocks_bound (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin n) (state : RunState (U := U) P i.castSucc) :
    IsQueryBoundP (TaggedExecution.round P i state) (fun q => permutationQuery q = true)
      (blockRoundCost (pSpec := pSpec) (U := U) i) := by
  simp only [TaggedExecution.round, blockRoundCost]
  split <;> rename_i hDir
  · have h := isQueryBoundP_bind
      (m := blockCost (U := U) (proverMessageSize (pSpec := pSpec) ⟨i, hDir⟩))
      (coins_bound (StmtIn := StmtIn) (P.sendMessage ⟨i, hDir⟩ state.2.2)) (fun msg _ =>
      isQueryBoundP_bind (n := blockCost (U := U) (proverMessageSize (pSpec := pSpec) ⟨i, hDir⟩))
        (m := 0) (normal_bound (StmtIn := StmtIn) _
          (by simpa only [Vector.length_toList, blockCost] using
            (DuplexSponge.absorb_isTotalQueryBound_blocks state.2.1
              (Codec.encode ⟨i, hDir⟩ msg.1).toList)))
        (fun sponge _ => isQueryBoundP_pure _ (state.1.concat hDir msg.1, sponge, msg.2) 0))
    simpa only [roundCost_of_prover (U := U) hDir, Nat.zero_add, Nat.add_zero,
      Vector.length_toList, blockCost] using h
  · have h := isQueryBoundP_bind (coins_bound (StmtIn := StmtIn)
      (P.receiveChallenge ⟨i, hDir⟩ state.2.2)) (fun receive _ =>
      isQueryBoundP_bind
        (special_bound (StmtIn := StmtIn) _
          (DuplexSponge.squeeze_isTotalQueryBound_blocks state.2.1 (verifierMessageSize ⟨i, hDir⟩)))
        (fun output _ => isQueryBoundP_pure _
          (state.1.extend hDir, output.2, receive (Codec.decode ⟨i, hDir⟩ output.1)) 0))
    simpa only [roundCost_of_verifier (U := U) hDir, Nat.zero_add, Nat.add_zero, blockCost] using h

omit [VCVCompatible U] in
/-- Salt initialization uses at most `⌈δ/R⌉` permutation queries. -/
theorem initializeSalt_blocks_bound {δ : ℕ} (stmt : StmtIn) (salt : Vector U δ) :
    IsQueryBoundP (initializeSalt stmt salt) (fun q => permutationQuery q = true)
      (blockCost (U := U) δ) := by
  unfold initializeSalt
  have h := isQueryBoundP_bind (m := blockCost (U := U) δ) (hash_bound (DuplexSponge.start stmt))
    (fun sponge _ => normal_bound (StmtIn := StmtIn) (sponge.absorb salt.toList)
      (by simpa only [Vector.length_toList, blockCost] using
        DuplexSponge.absorb_isTotalQueryBound_blocks sponge salt.toList))
  simpa only [Nat.zero_add] using h

omit [VCVCompatible U] in
/-- Every prefix of the tagged runner obeys the sum of its rounded rate-block costs. -/
theorem run_blocks_bound (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (initial : OracleComp (spec StmtIn U) (CanonicalDuplexSponge U))
    (state : P.PrvState 0) (i : Fin (n + 1)) {initialCost : ℕ}
    (hInitial : IsQueryBoundP initial (fun q => permutationQuery q = true) initialCost) :
    IsQueryBoundP (run P initial state i) (fun q => permutationQuery q = true)
      (initialCost + blockPrefixCost (pSpec := pSpec) (U := U) i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [run, blockPrefixCost, Fin.induction_zero, Nat.add_zero]
    have h := isQueryBoundP_bind (m := 0) hInitial
      (fun sponge _ => isQueryBoundP_pure _ ((default : pSpec.MessagesUpTo 0), sponge, state) 0)
    simpa only [Nat.add_zero] using h
  | succ i ih =>
    simp only [run, blockPrefixCost, Fin.induction_succ]
    have h := isQueryBoundP_bind ih (fun previous _ => round_blocks_bound P i previous)
    simpa only [run, blockPrefixCost, Nat.add_assoc] using h

/-- The absorption and squeezing query counts satisfy
`q_absorb + q_squeeze ≤ ⌈δ / R⌉ + ∑ᵢ ⌈ℓᵢ / R⌉`. Here `δ` is the salt length,
`R` is the sponge rate, and `ℓᵢ` is the encoded message length at round `i`. -/
theorem saltedRun_blocks_bound (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    IsQueryBoundP (TaggedExecution.saltedRun (U := U) δ P stmt wit)
      (fun q => permutationQuery q = true)
      (blockCost (U := U) δ + blockPrefixCost (pSpec := pSpec) (U := U) (Fin.last n)) := by
  unfold TaggedExecution.saltedRun
  have h := isQueryBoundP_bind (coins_bound (StmtIn := StmtIn)
      ($ᵗ (Vector U δ)))
    (fun salt _ => isQueryBoundP_bind
      (run_blocks_bound P (initializeSalt stmt salt) (P.input (stmt, wit)) (Fin.last n)
        (initializeSalt_blocks_bound stmt salt))
      (fun result _ => isQueryBoundP_pure _ (salt, result) 0))
  simpa only [Nat.zero_add, Nat.add_zero] using h

end DuplexSpongeFS.CompletenessError.TaggedBounds

end

/-! ## The permutation comparison source -/

section

open OracleComp OracleSpec

namespace DuplexSpongeFS.CompletenessError.TaggedGame

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]

/-- The part of the public execution independent of the hidden permutation. -/
abbrev auxiliary (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] :=
  unifSpec + (StmtIn →ₒ Vector U (SpongeSize.C U))

/-- Oracle layout consumed by the permutation comparison. -/
abbrev source (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] :=
  auxiliary StmtIn U +
    (permutationOracle (CanonicalSpongeState U) + forwardPermutationOracle (CanonicalSpongeState U))

/-- Explicitly reindex the tagged oracle without changing any answers. -/
def reindex : QueryImpl (TaggedExecution.spec StmtIn U) (OracleComp (source StmtIn U)) where
  toFun
  | .inl q => query (spec := source StmtIn U) (.inl (.inl q))
  | .inr (.inl (.inl q)) => query (spec := source StmtIn U) (.inl (.inr q))
  | .inr (.inl (.inr q)) => query (spec := source StmtIn U) (.inr (.inl q))
  | .inr (.inr q) => query (spec := source StmtIn U) (.inr (.inr q))

/-- Canonical private coins and deterministic evaluation of one fixed hash table. -/
def auxiliaryImpl (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    QueryImpl (auxiliary StmtIn U) ProbComp :=
  let hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp :=
    ⟨fun query => pure (hashTable query)⟩
  QueryImpl.id' unifSpec + hashImpl

/-- Real interpretation of the common source: both tags use one fixed permutation. -/
def realImpl (realization : DuplexSpongeOracleFamily StmtIn U) :
    QueryImpl (source StmtIn U) ProbComp :=
  auxiliaryImpl realization.1 +
    (permutationOracleQueryImpl realization.2 +
      (⟨fun x => pure (realization.2 x)⟩ :
        QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp))

/-- Count both permutation tags in the source, but ignore private coins and hash queries. -/
def permutationQuery : (source StmtIn U).Domain → Bool
  | .inl _ => false
  | .inr _ => true

/-- Reindexing preserves the honest permutation budget. -/
theorem reindex_bound {A : Type} (oa : OracleComp (TaggedExecution.spec StmtIn U) A)
    {bound : ℕ} (h : IsQueryBoundP oa (fun q => TaggedBounds.permutationQuery q = true) bound) :
    IsQueryBoundP (simulateQ reindex oa) (fun q => permutationQuery q = true) bound := by
  apply TaggedBounds.simulateQ_count_bound _ _ _ ?_ oa h
  intro q
  rcases q with q | ((q | q) | q)
  all_goals
    refine ⟨?_, fun _ => trivial⟩
    simp [permutationQuery, TaggedBounds.permutationQuery, OracleSpec.query]

/-- Reindexing preserves the real interpretation exactly. -/
theorem simulateQ_reindex_real {A : Type} (realization : DuplexSpongeOracleFamily StmtIn U)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    simulateQ (realImpl realization) (simulateQ reindex oa) =
      simulateQ (TaggedExecution.realImpl (duplexSpongeOracleQueryImpl realization)) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  rcases q with q | ((q | q) | q)
  · simp [QueryImpl.compose, reindex, realImpl, auxiliaryImpl, TaggedExecution.realImpl]
  · rfl
  · cases q <;> rfl
  · rfl

end DuplexSpongeFS.CompletenessError.TaggedGame

end
