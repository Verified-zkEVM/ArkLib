/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Codec
public import ArkLib.OracleReduction.NARG.FiatShamir.DecoderBias
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.TaggedExecution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Sponge
public import ArkLib.OracleReduction.Prelude
public import ArkLib.OracleReduction.Security.ChallengePresampling
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import VCVio.OracleComp.EvalDist.DiscreteTVDistPi
import ArkLib.Data.Equiv.VectorAppend

/-!
# Independent verifier messages in honest duplex-sponge execution

Under `NondegenerateRounds`, independent full-state squeeze replies give
`Xᵢ ∼ Unif(U^(ℓ_V(i)))` at verifier round `i` of encoded length `ℓ_V(i)`.
Decoding gives `Vᵢ = decodeᵢ(Xᵢ)`. Presampling `(Vᵢ)ᵢ` gives the same honest final-state law
as decoding on demand.

## Main definitions

* `DuplexSpongeFS.CompletenessError.IIDSqueeze.iidForward` draws a uniform full state independently
  for each squeeze query.
* `DuplexSpongeFS.CompletenessError.iidImpl` applies this independent handler only to tagged
  squeezing calls.
* `DuplexSpongeFS.CompletenessError.decodeVerifierMessages` decodes an encoded verifier message
  tuple coordinatewise.
* `DuplexSpongeFS.CompletenessError.plannedFinalState` runs the prover on a supplied verifier
  message tuple and retains its final state.

## Main results

* `DuplexSpongeFS.CompletenessError.IIDSqueeze.squeeze_iid` gives the uniform output law of a
  squeeze starting at an exhausted rate cursor, after erasing its final sponge.
* `DuplexSpongeFS.CompletenessError.iid_finalState` identifies the honest prover's final-state law
  at a fixed salt under the independent squeeze interpretation with the law from a presampled
  uniform encoded tuple.
* `DuplexSpongeFS.CompletenessError.decoded_finalState_distance_le` bounds the final-state distance
  for decoded uniform verifier messages versus uniform interactive verifier messages by the sum of
  decoder biases.
The IID proof uses ideal uniform samplers for finite alphabets and encoded verifier messages.
The compiled prover derives verifier messages from the sponge.

-/

@[expose] public section

/-! ## Uniform outputs from independent squeeze replies -/

section

open OracleComp OracleSpec MeasureTheory ProbabilityTheory

namespace DuplexSpongeFS.CompletenessError.IIDSqueeze

section Vectors

variable {α : Type}

/-- The canonical product sampler draws its two components independently. -/
private theorem uniform_prod [SampleableType α] {β : Type} [SampleableType β] :
    ($ᵗ (α × β)) = (do
      let a ← $ᵗ α
      let b ← $ᵗ β
      pure (a, b)) := by
  change (Prod.mk <$> ($ᵗ α) <*> ($ᵗ β)) = _
  simp [seq_eq_bind_map]

variable [Finite α] [Inhabited α] [SampleableType α]

omit [Inhabited α] in
/-- Sampling a zero-length vector is deterministic. -/
private theorem evalDist_uniform_vector_zero :
    (letI : MeasurableSpace (Vector α 0) := ⊤
    𝒟[$ᵗ (Vector α 0)] = 𝒟[(pure #v[] : ProbComp (Vector α 0))]) := by
  let : MeasurableSpace (Vector α 0) := ⊤
  let : Subsingleton (Vector α 0) := ⟨fun _ _ => by simp [Vector.eq_empty]⟩
  rw [SampleableType.evalDist_uniformSample, evalDist_pure, uniformOn,
    Subsingleton.count_eq_dirac (#v[] : Vector α 0), cond_univ]

omit [Finite α] [Inhabited α] in
/-- Independently sampled vector pieces concatenate to a uniform vector of the total length. -/
private theorem evalDist_uniform_vector_append (a b : ℕ) :
    (letI : MeasurableSpace (Vector α (a + b)) := ⊤
    𝒟[do
      let xs ← $ᵗ (Vector α a)
      let ys ← $ᵗ (Vector α b)
      pure (xs ++ ys)] = 𝒟[$ᵗ (Vector α (a + b))]) := by
  let : MeasurableSpace (Vector α (a + b)) := ⊤
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := Vector α a × Vector α b) (Vector.appendEquiv (α := α) a b).bijective).evalDist_eq
  simpa only [uniform_prod, map_bind, map_pure, Vector.appendEquiv,
    Equiv.coe_fn_mk] using h

omit [Finite α] [Inhabited α] in
/-- Completing a fresh prefix with fresh padding is uniform jointly with that prefix. -/
private theorem evalDist_uniform_vector_complete {A : Type} (len size : ℕ) (h : len ≤ size)
    (next : List α → Vector α size → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let head ← $ᵗ (Vector α len)
      let pad ← $ᵗ (Vector α (size - len))
      next head.toList ((head ++ pad).cast (Nat.add_sub_of_le h))] =
    𝒟[do
      let block ← $ᵗ (Vector α size)
      next (block.toList.take len) block]) := by
  let : MeasurableSpace A := ⊤
  have hbij := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Equiv.mk (Vector.cast (α := α) (Nat.add_sub_of_le h)) (Vector.cast (by omega))
      (fun v => by simp) (fun v => by simp)).bijective).bind_left
    (fun block => next (block.toList.take len) block)).evalDist_eq
  rw [bind_map_left] at hbij
  have happ := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_uniform_vector_append (α := α) len (size - len))).bind_left
    (fun v => next (v.toList.take len) (v.cast (Nat.add_sub_of_le h)))).evalDist_eq
  have ht (v : Vector α len) : v.toList.take len = v.toList :=
    List.take_of_length_le (by simp)
  refine Eq.trans ?_ (happ.trans hbij)
  simp only [bind_assoc, pure_bind, Vector.toList_append, List.take_append,
    Vector.length_toList, Nat.sub_self, List.take_zero, List.append_nil, ht]

end Vectors

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- One operational squeeze step, with the absorbing cursor reset before reading. -/
private def readStep (sponge : CanonicalDuplexSponge U) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
      (U × CanonicalDuplexSponge U) := do
  let next ← if sponge.squeezePos.val = (SpongeSize.R U) then do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      pure ({ state := state, absorbPos := 0, squeezePos := 0 } : CanonicalDuplexSponge U)
    else pure { sponge with absorbPos := 0 }
  pure (next.state[next.squeezePos.val], { next with squeezePos := next.squeezePos + 1 })

/-- List-valued view of the actual squeeze, avoiding irrelevant output-vector casts. -/
private def squeezeList (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
      (List U × CanonicalDuplexSponge U) :=
  (fun result => (result.1.toList, result.2)) <$> sponge.squeeze len

/-- Empty squeezing has no operational effect. -/
@[simp] private theorem squeezeList_zero (sponge : CanonicalDuplexSponge U) :
    squeezeList sponge 0 = pure ([], sponge) := by
  simp [squeezeList, DuplexSponge.squeeze]

/-- A positive squeeze is its first operational step followed by the remaining output. -/
private theorem squeezeList_succ (sponge : CanonicalDuplexSponge U) (len : ℕ) :
    squeezeList sponge (len + 1) = (do
      let head ← readStep sponge
      let rest ← squeezeList head.2 len
      pure (head.1 :: rest.1, rest.2)) := by
  simp only [squeezeList, DuplexSponge.squeeze, readStep, pure_bind]
  split <;> simp [SpongeState.get, Vector.toList_cast, Vector.toList_append]

/-- Splitting a squeeze into consecutive lengths preserves all oracle operations. -/
private theorem squeezeList_add (sponge : CanonicalDuplexSponge U) (a b : ℕ) :
    squeezeList sponge (a + b) = (do
      let first ← squeezeList sponge a
      let second ← squeezeList first.2 b
      pure (first.1 ++ second.1, second.2)) := by
  induction a generalizing sponge with
  | zero => simp
  | succ a ih =>
    simp only [Nat.succ_add, squeezeList_succ, bind_assoc, pure_bind, ih, List.cons_append]

/-- Reading within a single rate segment makes no forward query. -/
private theorem squeezeList_within_rate (state : CanonicalSpongeState U) (pos len : ℕ)
    (h : pos + len ≤ (SpongeSize.R U)) :
    squeezeList ({ state := state, absorbPos := 0, squeezePos := ⟨pos, by omega⟩ } :
        CanonicalDuplexSponge U) len =
      pure ((state.toList.drop pos).take len,
        ({ state := state, absorbPos := 0, squeezePos := ⟨pos + len, by omega⟩ } :
          CanonicalDuplexSponge U)) := by
  induction len generalizing pos with
  | zero => simp
  | succ len ih =>
    have hpos : pos < (SpongeSize.R U) := by omega
    have hnext : (⟨pos, by omega⟩ : Fin ((SpongeSize.R U) + 1)) + 1 =
        ⟨pos + 1, by omega⟩ := by
      apply Fin.ext
      exact Fin.val_add_one_of_lt hpos
    rw [squeezeList_succ]
    simp only [readStep, ite_eq_right (Nat.ne_of_lt hpos), pure_bind, hnext]
    rw [ih (pos + 1) (by omega)]
    have hstate : pos < state.toList.length := by
      simpa using hpos.trans (SpongeSize.R_lt_N (U := U))
    rw [List.drop_eq_getElem_cons hstate, List.take_succ_cons]
    simp only [pure_bind, Vector.getElem_toList, Nat.add_assoc, Nat.add_comm 1 len]

/-- A positive squeeze at the exhausted cursor first requests the next full state. -/
private theorem squeezeList_full (sponge : CanonicalDuplexSponge U) (len : ℕ) (hlen : 0 < len)
    (hpos : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    squeezeList sponge len = (do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      squeezeList ({ state := state, absorbPos := 0, squeezePos := 0 } :
        CanonicalDuplexSponge U) len) := by
  cases len with
  | zero => omega
  | succ len =>
    simp only [squeezeList_succ, readStep, hpos, Fin.val_last, ↓reduceIte,
      Fin.val_zero, ite_eq_right (Nat.ne_of_lt (SpongeSize.R_pos U)), pure_bind, bind_assoc]

/-- A short positive squeeze from an exhausted cursor reads a prefix of one fresh state. -/
private theorem squeezeList_full_short (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (hlen : 0 < len) (hshort : len ≤ (SpongeSize.R U))
    (hpos : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    squeezeList sponge len = (do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      pure (state.toList.take len,
        ({ state := state, absorbPos := 0, squeezePos := ⟨len, by omega⟩ } :
          CanonicalDuplexSponge U))) := by
  rw [squeezeList_full sponge len hlen hpos]
  congr 1
  funext state
  simpa only [Nat.zero_add, List.drop_zero, Fin.zero_eta] using
    squeezeList_within_rate (U := U) state 0 len (by simpa using hshort)

/-- A complete rate block followed by a suffix exposes exactly one new full state first. -/
private theorem squeezeList_full_block (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (hpos : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    squeezeList sponge ((SpongeSize.R U) + len) = (do
      let state ← query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state
      let rest ← squeezeList
        ({ state := state, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) } :
          CanonicalDuplexSponge U) len
      pure (state.toList.take (SpongeSize.R U) ++ rest.1, rest.2)) := by
  rw [squeezeList_add, squeezeList_full_short sponge (SpongeSize.R U) (SpongeSize.R_pos U)
    (Nat.le_refl _) hpos]
  simp only [bind_assoc, pure_bind]
  rfl

variable [VCVCompatible U]

/-- `VCVCompatible` provides no `SampleableType` instance, so the uniform sampler on `U` is
derived from its `Fintype` instance. -/
noncomputable local instance : SampleableType U := SampleableType.ofFintype _


omit [SpongeUnit U] [SpongeSize U] in
/-- The uniform prefix of a complete state, followed by a computation which ignores the tail. -/
private theorem evalDist_uniform_take {A : Type} {len size : ℕ} (hle : len ≤ size)
    (next : List U → ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[(do let v ← $ᵗ (Vector U size)
          next (v.toList.take len))] =
    𝒟[(do let v ← $ᵗ (Vector U len)
          next v.toList)]) := by
  let : MeasurableSpace A := ⊤
  rw [← evalDist_uniform_vector_complete len size hle
    (fun initial _ => next initial)]
  apply evalDist_bind_congr
  intro initial
  exact OracleComp.evalDist_bind_const _ _

/-- Ignore the input of a squeezing permutation query and draw a fresh independent full state. -/
noncomputable def iidForward :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp where
  toFun _ := $ᵗ (CanonicalSpongeState U)

omit [SpongeUnit U] in
@[simp] private theorem simulateQ_iidForward_query (state : CanonicalSpongeState U) :
    simulateQ (iidForward (U := U))
      (query (spec := forwardPermutationOracle (CanonicalSpongeState U)) state) =
      ($ᵗ (CanonicalSpongeState U)) :=
  (simulateQ_spec_query (iidForward (U := U)) state).trans rfl

/-- An aligned IID squeeze emits a uniformly distributed vector once its final sponge is erased. -/
private theorem evalDist_squeezeList_iid (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (halign : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    (letI : MeasurableSpace (List U) := ⊤
    𝒟[Prod.fst <$> simulateQ iidForward (squeezeList sponge len)] =
    𝒟[Vector.toList <$> ($ᵗ (Vector U len))]) := by
  let : MeasurableSpace (List U) := ⊤
  induction len using Nat.strong_induction_on generalizing sponge with
  | ind len ih =>
    by_cases hz : len = 0
    · subst len
      simpa only [squeezeList_zero, simulateQ_pure, map_pure, Vector.toList_empty] using
        ((EvalDistEq.of_evalDist_eq (evalDist_uniform_vector_zero (α := U))).map
          Vector.toList).evalDist_eq.symm
    by_cases hshort : len ≤ SpongeSize.R U
    · rw [squeezeList_full_short sponge len (Nat.pos_of_ne_zero hz) hshort halign]
      let finish (state : CanonicalSpongeState U) : List U × CanonicalDuplexSponge U :=
        (state.toList.take len, { state := state, absorbPos := 0, squeezePos := ⟨len, by omega⟩ })
      change 𝒟[Prod.fst <$> simulateQ (iidForward (U := U))
        (finish <$> query (spec := forwardPermutationOracle (CanonicalSpongeState U))
          sponge.state)] = _
      rw [simulateQ_map, simulateQ_iidForward_query, Functor.map_map]
      simpa only [bind_pure_comp, finish, Function.comp_def] using
        evalDist_uniform_take (U := U) (hshort.trans (SpongeSize.R_le_N U)) (fun xs => pure xs)
    · obtain ⟨len', rfl⟩ := Nat.exists_eq_add_of_le
        (Nat.le_of_lt (Nat.lt_of_not_ge hshort))
      rw [squeezeList_full_block sponge len' halign]
      simp only [simulateQ_bind, simulateQ_iidForward_query, simulateQ_pure, map_bind, map_pure]
      have inner (s : CanonicalSpongeState U) :=
        ih len' (by have := SpongeSize.R_pos U; omega)
          ({ state := s, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) } :
            CanonicalDuplexSponge U) rfl
      let next := fun (xs : List U) => (fun tail => xs ++ tail.toList) <$> ($ᵗ (Vector U len'))
      refine (evalDist_bind_congr _ _ (fun s => next (s.toList.take (SpongeSize.R U))) ?_).trans ?_
      · intro s
        simpa only [Functor.map_map, Function.comp_def, bind_pure_comp, next] using
          ((EvalDistEq.of_evalDist_eq (inner s)).map
            (fun xs => s.toList.take (SpongeSize.R U) ++ xs)).evalDist_eq
      · refine (evalDist_uniform_take (SpongeSize.R_le_N U) next).trans ?_
        simpa only [next, map_bind, map_pure, Functor.map_map, Function.comp_def,
          Vector.toList_append, bind_pure_comp] using
          ((EvalDistEq.of_evalDist_eq
             (evalDist_uniform_vector_append (α := U) (SpongeSize.R U) len')).map
             Vector.toList).evalDist_eq

/-- The vector-valued output law of an aligned IID squeeze. -/
theorem squeeze_iid (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (halign : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    (Prod.fst <$> simulateQ iidForward (sponge.squeeze len)) =ᵈ ($ᵗ (Vector U len)) := by
  have h := EvalDistEq.of_evalDist_eq (evalDist_squeezeList_iid sponge len halign)
  simp only [squeezeList, simulateQ_map, Functor.map_map] at h
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  let eventList (xs : List U) := ∃ v : Vector U len, v.toList = xs ∧ event v
  have hevent (v : Vector U len) : eventList v.toList = event v := by
    apply propext
    constructor
    · rintro ⟨w, hw, h⟩
      simpa only [Vector.toList_inj.mp hw] using h
    · intro h
      exact ⟨v, rfl, h⟩
  have hPr := h.prEvent_eq eventList
  simpa only [prEvent_map, hevent, Functor.map_map, Function.comp_def, ← prEvent_map] using hPr

end DuplexSpongeFS.CompletenessError.IIDSqueeze

end

/-! ## Decoder bias for presampled verifier messages -/

section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.CompletenessError

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [codec : Codec pSpec U]

/-- The encoded verifier message at round `i`. -/
abbrev EncodedVerifierMessage (i : pSpec.ChallengeIdx) :=
  Vector U (verifierMessageSize i)

/-- The dependent tuple of encoded verifier messages. -/
abbrev EncodedVerifierMessages :=
  (i : pSpec.ChallengeIdx) → EncodedVerifierMessage (pSpec := pSpec) (U := U) i

/-- The canonical uniform sampler for a complete encoded verifier-message plan. -/
@[reducible] noncomputable def sampleableEncodedVerifierMessages [VCVCompatible U] :
    SampleableType (EncodedVerifierMessages (pSpec := pSpec) (U := U)) := by
  letI : Nonempty (EncodedVerifierMessages (pSpec := pSpec) (U := U)) := ⟨fun _ => default⟩
  exact SampleableType.ofFintype _

/-- The canonical uniform sampler for a complete verifier-message plan. -/
@[reducible] noncomputable def sampleableVerifierMessages
    [∀ i, VCVCompatible (pSpec.Challenge i)] : SampleableType pSpec.Challenges := by
  letI : Nonempty pSpec.Challenges := ⟨fun _ => default⟩
  exact SampleableType.ofFintype _

/-- Decode each coordinate of the encoded plan with its round's decoder. -/
def decodeVerifierMessages
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U)) : pSpec.Challenges :=
  fun i => codec.decode i (encoded i)

/-- The decoded and uniform verifier message tuples satisfy `TV((Vᵢ)ᵢ, (Yᵢ)ᵢ) ≤ ∑ᵢ εᵢ`.
The `Yᵢ ∼ Unif(Challenge(i))` are independent uniform verifier messages, and
`εᵢ = bias.bound i`. -/
theorem discreteTVDist_decodeVerifierMessages_uniform_le_sum
    (bias : Codec.DecoderBias codec)
    [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)] :
    discreteTVDist
      (decodeVerifierMessages (pSpec := pSpec) (U := U) <$>
        uniformSample _ (h := sampleableEncodedVerifierMessages))
      (uniformSample _ (h := sampleableVerifierMessages)) ≤
      ∑ i, (bias.bound i : ℝ) := by
  let : ∀ i, SampleableType (pSpec.Challenge i) := fun _ => SampleableType.ofFintype _
  let : ∀ i, SampleableType (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :=
    fun _ => SampleableType.ofFintype _
  let : SampleableType pSpec.Challenges := sampleableVerifierMessages
  let : SampleableType (EncodedVerifierMessages (pSpec := pSpec) (U := U)) :=
    sampleableEncodedVerifierMessages
  exact discreteTVDist_map_uniform_pi_le_sum
    (fun i : pSpec.ChallengeIdx => pSpec.Challenge i)
    (EncodedVerifierMessage (pSpec := pSpec) (U := U))
    codec.decode (fun i => (bias.bound i : ℝ)) (fun i => by
      rw [discreteTVDist.comm]
      exact bias.decode_isBiased i)

section ProverExecution

variable {StmtIn WitIn StmtOut WitOut : Type}

/-- Run the prover on a fixed verifier-message plan and observe its final private state. -/
def plannedFinalState (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) (challenges : pSpec.Challenges) :
    ProbComp (P.PrvState (Fin.last n)) :=
  Prod.snd <$> simulateQ (QueryImpl.id' unifSpec +
    (⟨fun q => pure (challenges q.1)⟩ : QueryImpl [pSpec.Challenge]ₒ ProbComp))
    (P.runToRound (Fin.last n) stmt wit)

variable [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, SampleableType (pSpec.Challenge i)]

/-- Sample a complete plan of decoded verifier messages uniformly. -/
noncomputable local instance decodedPlanSampler :
    SampleableType pSpec.Challenges := sampleableVerifierMessages
/-- Presampling a uniform plan gives the same honest state as drawing each verifier message on
demand. -/
theorem plannedFinalState_uniform
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    (($ᵗ pSpec.Challenges) >>= plannedFinalState P stmt wit) =ᵈ
      (Prod.snd <$> simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl)
        (P.runToRound (Fin.last n) stmt wit)) := by
  have h := (P.orderedChallenges_runToRound (Fin.last n) stmt wit).presample
    ((QueryImpl.id' unifSpec).liftTarget (StateT Unit ProbComp)) ()
  have hi : QueryImpl.addLift ((QueryImpl.id' unifSpec).liftTarget (StateT Unit ProbComp))
      (challengeQueryImpl (pSpec := pSpec)) =
      (QueryImpl.id' unifSpec + challengeQueryImpl).liftTarget (StateT Unit ProbComp) := by
    apply QueryImpl.ext; intro q
    cases q <;> rfl
  rw [hi] at h
  have hf (cs : pSpec.Challenges) : fixedChallengeImpl (oSpec := unifSpec) cs =
      QueryImpl.id' unifSpec +
        (⟨fun q => pure (cs q.1)⟩ : QueryImpl [pSpec.Challenge]ₒ ProbComp) := by
    apply QueryImpl.ext; intro q
    cases q <;> rfl
  have hm := h.map (fun z => z.1.2)
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  simpa only [simulateQ_liftTarget, simulateQ_id', StateT.run_monadLift, monadLift_self,
    map_bind, map_pure, bind_pure_comp, Functor.map_map, Function.comp_def, hf,
    plannedFinalState] using hm.prEvent_eq event

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- The honest prover's final state inherits the decoder bias of the complete plan. -/
theorem decoded_finalState_distance_le [VCVCompatible U]
    (bias : Codec.DecoderBias codec)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn) :
    discreteTVDist
      (do
        let encoded ← uniformSample (EncodedVerifierMessages (pSpec := pSpec) (U := U))
          (h := sampleableEncodedVerifierMessages)
        plannedFinalState P stmt wit (decodeVerifierMessages encoded))
      (($ᵗ pSpec.Challenges) >>= plannedFinalState P stmt wit) ≤
      ∑ i, (bias.bound i : ℝ) := by
  have h := (discreteTVDist.bind_le _ _ (plannedFinalState P stmt wit)).trans
    (discreteTVDist_decodeVerifierMessages_uniform_le_sum bias (pSpec := pSpec) (U := U))
  simpa only [bind_map_left] using h

end ProverExecution

end DuplexSpongeFS.CompletenessError

end

/-! ## Presampling and the honest prover's final-state law -/

section

open OracleComp OracleSpec ProtocolSpec

namespace ProtocolSpec

variable {ι : Type} {oSpec : OracleSpec ι} {n : ℕ} {pSpec : ProtocolSpec n}
variable {Code : pSpec.ChallengeIdx → Type}
variable [∀ i, SampleableType (Code i)] [SampleableType (∀ i, Code i)]

/-- Draw the encoded value independently and decode when the corresponding round is reached. -/
private def decodedChallengeImpl (decode : ∀ i, Code i → pSpec.Challenge i) :
    QueryImpl [pSpec.Challenge]ₒ ProbComp where
  toFun q := decode q.1 <$> ($ᵗ (Code q.1))

/-- Presampling `c ∼ Unif(∏ᵢ Code(i))` and returning `decodeᵢ(cᵢ)` gives the same joint law
`(result, σ_final)` as drawing `cᵢ ∼ Unif(Code(i))` at each ordered verifier message call.
Here `σ_final` is the final ambient state. -/
private theorem OrderedChallenges.presample_decoded {α σ : Type} {lo hi : ℕ}
    {oa : OracleComp (oSpec + [pSpec.Challenge]ₒ) α}
    (h : OrderedChallenges lo hi oa) (decode : ∀ i, Code i → pSpec.Challenge i)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (s : σ) :
    (do let c ← $ᵗ (∀ i, Code i)
        (simulateQ impl (simulateQ (fixedChallengeImpl (fun i => decode i (c i))) oa)).run s) =ᵈ
      (simulateQ (impl.addLift (decodedChallengeImpl decode) :
        QueryImpl _ (StateT σ ProbComp)) oa).run s := by
  classical
  induction h generalizing s with
  | pure a _ =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | ambient t k h ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, fixedChallengeImpl, StateT.run_bind]
    change (do let c ← $ᵗ (∀ i, Code i)
               let z ← (impl t).run s
               (simulateQ impl (simulateQ (fixedChallengeImpl (fun i => decode i (c i)))
                 (k z.1))).run z.2) =ᵈ _
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_right ((impl t).run s) (fun z => ih z.1 z.2)
  | challenge i k hlo hhi h ih =>
    simp only [simulateQ_bind, simulateQ_fixed_challenge, pure_bind]
    let : ∀ j, MeasurableSpace (Code j) := fun _ => ⊤
    let : MeasurableSpace (α × σ) := ⊤
    have hcell := evalDist_bind_bind_update_dependent i ($ᵗ (Code i))
      ($ᵗ (∀ j, Code j)) SampleableType.evalDist_uniformSample
      SampleableType.evalDist_uniformSample
      (fun c => (simulateQ impl
        (simulateQ (fixedChallengeImpl (fun i => decode i (c i))) (k (decode i (c i))))).run s)
    refine (EvalDistEq.of_evalDist_eq hcell).symm.trans ?_
    simp only [Function.update_self]
    have hignore (u : Code i) (c : ∀ j, Code j) :
        simulateQ (fixedChallengeImpl (fun j => decode j (Function.update c i u j)))
            (k (decode i u)) =
          simulateQ (fixedChallengeImpl (fun j => decode j (c j))) (k (decode i u)) := by
      apply (h (decode i u)).fixed_congr
      intro j hj _
      rw [Function.update_of_ne]
      intro he
      subst j
      omega
    simp_rw [hignore]
    have hz := EvalDistEq.bind_right ($ᵗ (Code i)) (fun u => ih (decode i u) s)
    have hget : simulateQ (impl.addLift (decodedChallengeImpl decode) :
        QueryImpl _ (StateT σ ProbComp))
        (liftM (pSpec.getChallenge i) : OracleComp (oSpec + [pSpec.Challenge]ₒ) _) =
        (liftM (decode i <$> ($ᵗ (Code i))) : StateT σ ProbComp _) := by
      exact (simulateQ_spec_query (impl.addLift (decodedChallengeImpl decode) :
        QueryImpl _ (StateT σ ProbComp)) (.inr ⟨i, ()⟩)).trans rfl
    rw [hget]
    simpa only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind, bind_map_left] using hz

end ProtocolSpec

namespace DuplexSpongeFS.CompletenessError

section

open TaggedExecution IIDSqueeze

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- Sample the sponge alphabet uniformly through its `Fintype` instance. -/
noncomputable local instance iidExecutionUnitSampler :
    SampleableType U := SampleableType.ofFintype _

/-- Interpret the honest tagged execution with independent replies for its squeezing calls. -/
noncomputable def iidImpl (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) :
    QueryImpl (TaggedExecution.spec StmtIn U) ProbComp :=
  QueryImpl.id' unifSpec + (publicImpl + iidForward)

omit [SpongeUnit U] in
/-- Private coins retain their original law in the IID interpretation. -/
theorem simulateQ_iid_coins {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : ProbComp A) : simulateQ (iidImpl publicImpl) (coins oa) = oa := by
  simp only [coins, ← QueryImpl.simulateQ_compose]
  have h : (iidImpl publicImpl).compose
      (⟨fun q => query (spec := TaggedExecution.spec StmtIn U) (.inl q)⟩) =
      QueryImpl.id' unifSpec := by
    apply QueryImpl.ext; intro q
    simp [QueryImpl.compose, iidImpl]
  rw [h]
  simp

omit [SpongeUnit U] in
private theorem simulateQ_iid_hash {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    simulateQ (iidImpl publicImpl) (TaggedExecution.hash oa) =
      simulateQ (⟨fun q => publicImpl (.inl q)⟩) oa := by
  simp only [TaggedExecution.hash, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, iidImpl]

omit [SpongeUnit U] in
private theorem simulateQ_iid_normal {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (iidImpl publicImpl) (normal oa) =
      simulateQ (⟨fun q => publicImpl (.inr (.inl q))⟩) oa := by
  simp only [normal, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, iidImpl]

omit [SpongeUnit U] in
private theorem simulateQ_iid_special {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (iidImpl publicImpl) (special oa) = simulateQ iidForward oa := by
  simp only [special, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext; intro q
  simp [QueryImpl.compose, iidImpl]

private theorem initializeSalt_iid_armed
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    {δ : ℕ} (stmt : StmtIn) (salt : Vector U δ) {sponge : CanonicalDuplexSponge U}
    (h : sponge ∈ support (simulateQ (iidImpl publicImpl) (initializeSalt stmt salt))) :
    sponge.squeezePos = Fin.last (SpongeSize.R U) := by
  simp only [initializeSalt, simulateQ_bind, simulateQ_iid_hash, simulateQ_iid_normal,
    mem_support_bind_iff] at h
  obtain ⟨start, hStart, hAbsorb⟩ := h
  exact DuplexSponge.absorb_squeezePos_eq_of_mem_support_of_armed start _
    (DuplexSponge.start_squeezePos stmt (support_simulateQ_subset _ _ hStart))
    (support_simulateQ_subset _ _ hAbsorb)

private theorem run_iid_armed
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (initial : OracleComp (TaggedExecution.spec StmtIn U) (CanonicalDuplexSponge U))
    (prv : P.PrvState 0) (hnd : NondegenerateRounds pSpec)
    (hInitial : ∀ sponge ∈ support (simulateQ (iidImpl publicImpl) initial),
      sponge.squeezePos = Fin.last (SpongeSize.R U))
    (i : Fin (n + 1)) {result : TaggedExecution.RunState (U := U) P i}
    (h : result ∈ support (simulateQ (iidImpl publicImpl) (TaggedExecution.run P initial prv i)))
    (j : pSpec.ChallengeIdx) (hj : j.val.val = i.val) :
    result.2.1.squeezePos = Fin.last (SpongeSize.R U) := by
  induction i using Fin.induction with
  | zero =>
    simp only [TaggedExecution.run, Fin.induction_zero, simulateQ_bind, simulateQ_pure,
      mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨sponge, hSponge, rfl⟩ := h
    exact hInitial sponge hSponge
  | succ i _ =>
    have hDir : pSpec.dir i = .P_to_V :=
      hnd.dir_pred_eq_P_to_V j.2 (by simpa using hj) i.isLt
    simp only [TaggedExecution.run, Fin.induction_succ, simulateQ_bind, mem_support_bind_iff] at h
    obtain ⟨previous, _, hRound⟩ := h
    unfold TaggedExecution.round at hRound
    split at hRound <;> rename_i hDir'
    · simp only [simulateQ_bind, simulateQ_pure, simulateQ_iid_coins, simulateQ_iid_normal,
        mem_support_bind_iff, mem_support_pure_iff] at hRound
      obtain ⟨msg, _, sp, hSp, rfl⟩ := hRound
      exact DuplexSponge.absorb_squeezePos_eq_of_mem_support previous.2.1 _
        (by simpa using hnd.proverMessageSize_ne_zero ⟨i, hDir'⟩)
        (support_simulateQ_subset _ _ hSp)
    · cases hDir.symm.trans hDir'

private noncomputable def decodedImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp :=
  decodedChallengeImpl (Code := fun i => Vector U (verifierMessageSize i)) Codec.decode

private noncomputable def proverRound
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (i : Fin n)
    (previous : P.PrvState i.castSucc) : ProbComp (P.PrvState i.succ) :=
  match h : pSpec.dir i with
  | .P_to_V => Prod.snd <$> P.sendMessage ⟨i, h⟩ previous
  | .V_to_P => do
    let receive ← P.receiveChallenge ⟨i, h⟩ previous
    let c ← (decodedImpl (U := U) (pSpec := pSpec)) ⟨⟨i, h⟩, ()⟩
    pure (receive c)

private theorem iid_round_private
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (i : Fin n) (previous : TaggedExecution.RunState (U := U) P i.castSucc)
    (hArmed : pSpec.dir i = .V_to_P → previous.2.1.squeezePos = Fin.last (SpongeSize.R U)) :
    (fun z => z.2.2) <$> simulateQ (iidImpl publicImpl) (TaggedExecution.round P i previous) =ᵈ
      proverRound (U := U) P i previous.2.2 := by
  unfold TaggedExecution.round proverRound
  split <;> rename_i hDir <;> split <;> rename_i hDir'
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_iid_coins, simulateQ_iid_normal,
      map_bind, map_pure]
    rw [← bind_pure_comp]
    exact EvalDistEq.bind_right _ (fun msg => EvalDistEq.bind_const _ (pure msg.2))
  · cases hDir.symm.trans hDir'
  · cases hDir.symm.trans hDir'
  · obtain rfl : hDir = hDir' := rfl
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_iid_coins, simulateQ_iid_special,
      map_bind, map_pure]
    apply EvalDistEq.bind_right
    intro receive
    have h := (squeeze_iid previous.2.1 (verifierMessageSize ⟨i, hDir⟩) (hArmed hDir)).map
      (fun x => receive (Codec.decode ⟨i, hDir⟩ x))
    have hs :
        ((decodedImpl (U := U) (pSpec := pSpec)) ⟨⟨i, hDir⟩, ()⟩ >>=
          fun c => pure (receive c)) =
        (fun v => receive (Codec.decode ⟨i, hDir⟩ v)) <$>
          ($ᵗ (Vector U (verifierMessageSize ⟨i, hDir⟩))) := by
      change ((Codec.decode ⟨i, hDir⟩ <$> ($ᵗ (Vector U (verifierMessageSize ⟨i, hDir⟩)))) >>=
          fun c => pure (receive c)) = _
      rw [bind_map_left]
      simp only [bind_pure_comp]
    rw [hs]
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using h

omit [SpongeUnit U] [SpongeSize U] in
private theorem simulateQ_decoded_coins {A : Type} (oa : ProbComp A) :
    simulateQ (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec))
      (liftM oa : OracleComp (unifSpec + [pSpec.Challenge]ₒ) A) = oa := by
  simpa only [simulateQ_id'] using
    QueryImpl.simulateQ_add_liftM_left (QueryImpl.id' unifSpec)
      (decodedImpl (U := U) (pSpec := pSpec)) oa

omit [SpongeUnit U] [SpongeSize U] in
private theorem simulateQ_decoded_challenge (i : pSpec.ChallengeIdx) :
    simulateQ (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec))
      (liftM (pSpec.getChallenge i) : OracleComp (unifSpec + [pSpec.Challenge]ₒ) _) =
      (decodedImpl (U := U) (pSpec := pSpec)) ⟨i, ()⟩ := by
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_right]
  exact simulateQ_spec_query (decodedImpl (U := U) (pSpec := pSpec)) ⟨i, ()⟩

omit [SpongeUnit U] [SpongeSize U] in
private theorem interactive_round_private
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (i : Fin n)
    (previous : pSpec.Transcript i.castSucc × P.PrvState i.castSucc) :
    Prod.snd <$> simulateQ (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec))
        (P.processRound i (pure previous)) =ᵈ proverRound (U := U) P i previous.2 := by
  cases hd : pSpec.dir i with
  | P_to_V =>
    rw [P.processRound_of_dir_eq_P_to_V i hd]
    unfold proverRound
    split <;> rename_i hDir
    · obtain rfl : hDir = hd := rfl
      simp only [pure_bind, bind_pure_comp, simulateQ_map, simulateQ_decoded_coins,
        Functor.map_map]
      exact EvalDistEq.rfl
    · cases hd.symm.trans hDir
  | V_to_P =>
    rw [P.processRound_of_dir_eq_V_to_P i hd]
    unfold proverRound
    split <;> rename_i hDir
    · cases hd.symm.trans hDir
    · obtain rfl : hDir = hd := rfl
      simp only [pure_bind, simulateQ_bind, simulateQ_pure, simulateQ_decoded_coins,
        simulateQ_decoded_challenge]
      simp only [map_eq_bind_pure_comp, Function.comp_def]
      let decode := (decodedImpl (U := U) (pSpec := pSpec)) ⟨⟨i, hDir⟩, ()⟩
      let receive := P.receiveChallenge ⟨i, hDir⟩ previous.2
      change ((do
        let r ← (do
          let c ← decode
          let f ← receive
          pure (previous.1.concat c, f c))
        pure r.2) : ProbComp (P.PrvState i.succ)) =ᵈ _
      simp only [bind_assoc, pure_bind]
      exact EvalDistEq.bind_bind_swap decode receive (fun c f => pure (f c))

/-- The IID sponge has exactly the same projected prover-state law as the interactive prover
answering each verifier-message query by a newly decoded independent vector. -/
private theorem iid_run_private
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) (stmt : StmtIn) (wit : WitIn)
    (initial : OracleComp (TaggedExecution.spec StmtIn U) (CanonicalDuplexSponge U))
    (hnd : NondegenerateRounds pSpec)
    (hInitial : ∀ sponge ∈ support (simulateQ (iidImpl publicImpl) initial),
      sponge.squeezePos = Fin.last (SpongeSize.R U))
    (i : Fin (n + 1)) :
    (fun z => z.2.2) <$>
        simulateQ (iidImpl publicImpl) (TaggedExecution.run P initial (P.input (stmt, wit)) i) =ᵈ
      Prod.snd <$> simulateQ (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec))
        (P.runToRound i stmt wit) := by
  induction i using Fin.induction with
  | zero =>
    simp only [TaggedExecution.run, Fin.induction_zero, Prover.runToRound, simulateQ_bind,
      simulateQ_pure, map_bind, map_pure]
    exact EvalDistEq.bind_const _ _
  | succ i ih =>
    let tagged := simulateQ (iidImpl publicImpl)
      (TaggedExecution.run P initial (P.input (stmt, wit)) i.castSucc)
    let interactive : ProbComp (pSpec.Transcript i.castSucc × P.PrvState i.castSucc) :=
      simulateQ (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec))
      (P.runToRound i.castSucc stmt wit)
    simp only [TaggedExecution.run, Fin.induction_succ, simulateQ_bind, map_bind] at *
    rw [Prover.runToRound_succ, Prover.processRound_bind, simulateQ_bind, map_bind]
    change (tagged >>= fun z => (fun z => z.2.2) <$>
        simulateQ (iidImpl publicImpl) (TaggedExecution.round P i z)) =ᵈ
      interactive >>= fun z => Prod.snd <$> simulateQ
        (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec)) (P.processRound i (pure z))
    have hTag : (tagged >>= fun z => (fun z => z.2.2) <$>
        simulateQ (iidImpl publicImpl) (TaggedExecution.round P i z)) =ᵈ
        tagged >>= fun z => proverRound (U := U) P i z.2.2 := by
      let : MeasurableSpace (P.PrvState i.succ) := ⊤
      apply EvalDistEq.of_evalDist_eq
      apply OracleComp.evalDist_bind_congr_of_support
      intro z hz
      exact (iid_round_private P publicImpl i z (fun hd =>
        run_iid_armed P publicImpl initial _ hnd hInitial _ hz ⟨i, hd⟩ rfl)).evalDist_eq
    have hInteractive : (interactive >>= fun z => Prod.snd <$> simulateQ
        (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec))
        (P.processRound i (pure z))) =ᵈ
        interactive >>= fun z => proverRound (U := U) P i z.2 := by
      exact EvalDistEq.bind_right _ (interactive_round_private P i)
    refine hTag.trans (EvalDistEq.trans ?_ hInteractive.symm)
    simpa only [bind_map_left, tagged, interactive, TaggedExecution.run] using
      (ih.bind_left (proverRound (U := U) P i))

/-- The final state of honest fixed-salt IID execution is obtained from a full uniform encoded
plan by decoding and running the interactive prover. -/
theorem iid_finalState {δ : ℕ}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) (stmt : StmtIn) (wit : WitIn)
    (salt : Vector U δ) (hnd : NondegenerateRounds pSpec)
    [SampleableType ((i : pSpec.ChallengeIdx) → Vector U (verifierMessageSize i))] :
    (fun z => z.2.2) <$> simulateQ (iidImpl publicImpl)
      (TaggedExecution.run P (initializeSalt stmt salt) (P.input (stmt, wit)) (Fin.last n)) =ᵈ
    (do
      let enc ← $ᵗ ((i : pSpec.ChallengeIdx) → Vector U (verifierMessageSize i))
      plannedFinalState P stmt wit (decodeVerifierMessages enc)) := by
  refine (iid_run_private P publicImpl stmt wit (initializeSalt stmt salt) hnd
    (fun _ hz => initializeSalt_iid_armed publicImpl stmt salt hz) (Fin.last n)).trans ?_
  have h := (P.orderedChallenges_runToRound (Fin.last n) stmt wit).presample_decoded
    (Code := fun i => Vector U (verifierMessageSize i))
    Codec.decode ((QueryImpl.id' unifSpec).liftTarget (StateT Unit ProbComp)) ()
  have hi : QueryImpl.addLift ((QueryImpl.id' unifSpec).liftTarget (StateT Unit ProbComp))
      (decodedChallengeImpl (Code := fun i => Vector U (verifierMessageSize i)) Codec.decode) =
      (QueryImpl.id' unifSpec + decodedImpl (U := U) (pSpec := pSpec)).liftTarget
        (StateT Unit ProbComp) := by
    apply QueryImpl.ext; intro q
    cases q <;> rfl
  rw [hi] at h
  have hf (enc : (i : pSpec.ChallengeIdx) → Vector U (verifierMessageSize i)) :
      fixedChallengeImpl (oSpec := unifSpec) (fun i => Codec.decode i (enc i)) =
      QueryImpl.id' unifSpec +
        (⟨fun q => pure (Codec.decode q.1 (enc q.1))⟩ : QueryImpl [pSpec.Challenge]ₒ ProbComp) := by
    apply QueryImpl.ext; intro q
    cases q <;> rfl
  have hm := h.map (fun z => z.1.2)
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  simpa only [simulateQ_liftTarget, simulateQ_id', StateT.run_monadLift, monadLift_self,
    map_bind, map_pure, bind_pure_comp, Functor.map_map, Function.comp_def, hf, plannedFinalState,
    decodeVerifierMessages] using
    (hm.prEvent_eq event).symm

end

end DuplexSpongeFS.CompletenessError

end
