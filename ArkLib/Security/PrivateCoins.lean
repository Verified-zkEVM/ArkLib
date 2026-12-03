/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxi Zheng, Chung Thai Nguyen, Michele Orrù
-/
module

public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.Constructions.SampleableType
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.OracleComp.QueryTracking.QueryLog
public import VCVio.OracleComp.SimSemantics.OptionT.Basic

/-!
# Private coins and public-query interfaces

These operations and preservation lemmas use only oracle computations. Public queries and private
samples have separate slots; private samples are excluded from public budgets and extractor logs.
-/

@[expose] public section

open OracleComp OracleSpec

/-! ## Private sampling and public query interfaces

The security games put `unifSpec` first, as `unifSpec + publicSpec`, for the malicious prover's
private coins and answer it uniformly. This matches VCVio's convention of placing the ambient
sampler before the oracles a computation is relative to. The helpers below select that slot and
exclude it from public budgets and logs. `normalizePrivateCoins` compiles an adversary that uses
any other sampler into a uniform-coin adversary. The preservation lemmas below show that the
compiled adversary has the same execution, public logs, and query budgets, so security against
uniform-coin adversaries covers it.
-/

/-- Sample uniformly using the ambient monad's sampling capability. -/
def sampleUniform (α : Type) [SampleableType α] {m : Type → Type} [Monad m]
    [HasQuery unifSpec m] : m α :=
  simulateQ HasQuery.toQueryImpl ($ᵗ α)

namespace QueryImpl

universe u v w

/-- With `open scoped QueryImpl`, append handlers by lifting the right handler to the left
handler's monad. The existing same-monad instance takes precedence. -/
scoped instance (priority := low) instHAddLiftRight
    {ι κ : Type*} {a : OracleSpec.{_, u} ι} {b : OracleSpec.{_, u} κ}
    {m : Type u → Type v} {n : Type u → Type w} [MonadLiftT n m] :
    HAdd (QueryImpl a m) (QueryImpl b n) (QueryImpl (a + b) m) where
  hAdd left right := left + right.liftTarget m

/-- Otherwise, append handlers by lifting the left handler to the right handler's monad.
If lifts exist in both directions, `instHAddLiftRight` takes precedence. -/
scoped instance (priority := low - 1) instHAddLiftLeft
    {ι κ : Type*} {a : OracleSpec.{_, u} ι} {b : OracleSpec.{_, u} κ}
    {m : Type u → Type v} {n : Type u → Type w} [MonadLiftT m n] :
    HAdd (QueryImpl a m) (QueryImpl b n) (QueryImpl (a + b) n) where
  hAdd left right := left.liftTarget n + right

/-- Normalize automatic lifting on the right to the existing same-monad sum. -/
@[simp] theorem add_lift_right
    {ι κ : Type*} {a : OracleSpec.{_, u} ι} {b : OracleSpec.{_, u} κ}
    {m : Type u → Type v} {n : Type u → Type w} [MonadLiftT n m]
    (left : QueryImpl a m) (right : QueryImpl b n) :
    left + right = left + right.liftTarget m := rfl

/-- Normalize automatic lifting on the left to the existing same-monad sum. -/
@[simp] theorem add_lift_left
    {ι κ : Type*} {a : OracleSpec.{_, u} ι} {b : OracleSpec.{_, u} κ}
    {m : Type u → Type v} {n : Type u → Type w} [MonadLiftT m n]
    (left : QueryImpl a m) (right : QueryImpl b n) :
    left + right = left.liftTarget n + right := rfl

/-- Add uniform private coins before a stateful public handler. -/
abbrev withUniformCoins {ι σ : Type} {publicSpec : OracleSpec ι}
    (impl : QueryImpl publicSpec (StateT σ ProbComp)) :
    QueryImpl (unifSpec + publicSpec) (StateT σ ProbComp) :=
  (QueryImpl.id' unifSpec).addLift impl

/-- Reassociate three oracle slots while retaining their order. -/
@[simps]
def assocRight {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν} :
    QueryImpl ((a + b) + c) (OracleComp (a + (b + c))) where
  toFun
  | .inl (.inl q) => (a + (b + c)).query (.inl q)
  | .inl (.inr q) => (a + (b + c)).query (.inr (.inl q))
  | .inr q => (a + (b + c)).query (.inr (.inr q))

end QueryImpl

namespace OracleComp

/-- Reassociate a computation's oracle spec while retaining the order of the slots. -/
def assocRight {ι κ ν α : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}
    (p : OracleComp ((a + b) + c) α) : OracleComp (a + (b + c)) α :=
  simulateQ QueryImpl.assocRight p

/-- Reassociation agrees with the same handlers grouped to match the original spec. -/
theorem simulateQ_assocRight {ι κ ν α : Type} {a : OracleSpec ι} {b : OracleSpec κ}
    {c : OracleSpec ν} {m : Type → Type} [Monad m] [LawfulMonad m]
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (p : OracleComp ((a + b) + c) α) :
    simulateQ (ha + (hb + hc)) p.assocRight = simulateQ ((ha + hb) + hc) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with (q | q) | q <;> simp [QueryImpl.assocRight_apply]

variable {ι κ α σ : Type} {publicSpec : OracleSpec ι} {privateSpec : OracleSpec κ}

/-- Embed public queries into the left summand. This fixes the injection even when the
public oracle specification is itself a sum. -/
def liftCompLeft {κ' : Type} {extraSpec : OracleSpec κ'}
    (p : OracleComp publicSpec α) : OracleComp (publicSpec + extraSpec) α :=
  liftComp p (publicSpec + extraSpec)

/-- Embed public queries into the right summand, beside private coins or other added oracles.
This fixes the injection even when the public oracle specification is itself a sum or contains
`unifSpec`. -/
def liftCompRight {κ' : Type} {extraSpec : OracleSpec κ'}
    (p : OracleComp publicSpec α) : OracleComp (extraSpec + publicSpec) α :=
  liftComp p (extraSpec + publicSpec)

/-- Widen the public interface of a computation with private coins: public queries go to the
left summand of `publicSpec + extraSpec`, and private coins stay private. -/
def liftPublicLeft {κ' : Type} {extraSpec : OracleSpec κ'}
    (p : OracleComp (unifSpec + publicSpec) α) :
    OracleComp (unifSpec + (publicSpec + extraSpec)) α :=
  simulateQ (⟨fun
    | .inl q => liftM ((unifSpec + (publicSpec + extraSpec)).query (.inl q))
    | .inr q => liftM ((unifSpec + (publicSpec + extraSpec)).query (.inr (.inl q)))⟩ :
      QueryImpl (unifSpec + publicSpec) (OracleComp (unifSpec + (publicSpec + extraSpec)))) p

/-- Running a widened computation ignores the handler of the added public oracles. -/
@[simp] theorem simulateQ_liftPublicLeft {κ' : Type} {extraSpec : OracleSpec κ'}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (coins : QueryImpl unifSpec m) (publicImpl : QueryImpl publicSpec m)
    (extraImpl : QueryImpl extraSpec m) (p : OracleComp (unifSpec + publicSpec) α) :
    simulateQ (coins + (publicImpl + extraImpl)) (liftPublicLeft (extraSpec := extraSpec) p) =
      simulateQ (coins + publicImpl) p := by
  rw [liftPublicLeft, ← QueryImpl.simulateQ_compose]
  congr 1
  ext q : 1
  rcases q with q | q <;>
    simp only [QueryImpl.apply_compose, simulateQ_spec_query, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr]

/-- Sample privately even when the public oracle specification also contains `unifSpec`.
The explicit routing here prevents a structural `HasQuery` instance from choosing a public
slot. -/
def samplePrivateUniform (α : Type) [SampleableType α] :
    OracleComp (unifSpec + publicSpec) α :=
  simulateQ ⟨fun q => liftM ((unifSpec + publicSpec).query (.inl q))⟩ ($ᵗ α)

/-- Compile private requests to their samplers; forward every public query unchanged. -/
@[simps -isSimp]
def privateCoinsImpl (sampler : QueryImpl privateSpec ProbComp) :
    QueryImpl (privateSpec + publicSpec) (OracleComp (unifSpec + publicSpec)) where
  toFun
  | .inl q => liftComp (sampler q) _
  | .inr q => liftM ((unifSpec + publicSpec).query (.inr q))

/-- Express a computation using standard private coins instead of a custom sampling interface. -/
def normalizePrivateCoins (sampler : QueryImpl privateSpec ProbComp)
    (p : OracleComp (privateSpec + publicSpec) α) :
    OracleComp (unifSpec + publicSpec) α :=
  simulateQ (privateCoinsImpl sampler) p

/-- Select public queries for a budget; private samples never count. -/
def publicQuerySelector (counts : ι → Prop) : κ ⊕ ι → Prop
  | .inl _ => False
  | .inr q => counts q

instance (counts : ι → Prop) [DecidablePred counts] :
    DecidablePred (publicQuerySelector (κ := κ) counts) := fun q =>
  match q with
  | .inl _ => isFalse id
  | .inr q => inferInstanceAs (Decidable (counts q))

end OracleComp

namespace OracleSpec.QueryLog

/-- The public-query transcript of a computation with private coins. -/
abbrev publicQueries {ι κ : Type} {publicSpec : OracleSpec ι} {privateSpec : OracleSpec κ}
    (log : QueryLog (privateSpec + publicSpec)) : QueryLog publicSpec := log.snd

end OracleSpec.QueryLog

namespace OracleComp

/-- Logging a lift to the right-hand oracle records the same answers with right-tagged queries.
This is the mirror image of VCVio's `withQueryLog_liftComp_left`. -/
theorem withQueryLog_liftComp_right {ι κ α : Type} {a : OracleSpec ι} {b : OracleSpec κ}
    (p : OracleComp b α) :
    (liftComp p (a + b)).withQueryLog =
      (fun z => (z.1, QueryLog.inr z.2)) <$> liftComp p.withQueryLog (a + b) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [QueryLog.inr]
  | query_bind q next ih =>
    rw [liftComp_bind]
    change ((liftM ((a + b).query (.inr q)) >>=
        fun u => liftComp (next u) (a + b))).withQueryLog = _
    rw [withQueryLog_bind, withQueryLog_bind]
    simp only [withQueryLog_query, bind_assoc, pure_bind, liftComp_bind, liftComp_query,
      map_bind]
    refine bind_congr fun u => ?_
    rw [ih u]
    simp [QueryLog.inr, Functor.map_map]

/-- A computation using only the left-hand oracle leaves the right-hand log empty. This is the
mirror image of VCVio's `fst_withQueryLog_liftComp_right`. -/
theorem snd_withQueryLog_liftComp_left {ι κ α : Type}
    {privateSpec : OracleSpec ι} {publicSpec : OracleSpec κ}
    (p : OracleComp privateSpec α) :
    (fun r => (r.1, r.2.snd)) <$> (liftComp p (privateSpec + publicSpec)).withQueryLog =
      (fun x => (x, ([] : QueryLog publicSpec))) <$> liftComp p (privateSpec + publicSpec) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [QueryLog.snd]
  | query_bind q next ih =>
    rw [liftComp_bind]
    change (fun r => (r.1, r.2.snd)) <$>
      ((liftM ((privateSpec + publicSpec).query (.inl q)) >>=
        fun u => liftComp (next u) (privateSpec + publicSpec))).withQueryLog = _
    rw [withQueryLog_bind]
    simp only [withQueryLog_query, bind_assoc, map_bind, pure_bind]
    refine bind_congr fun u => ?_
    simpa [QueryLog.snd] using ih u

variable {ι κ α σ : Type} {publicSpec : OracleSpec ι} {privateSpec : OracleSpec κ}

/-- Sampling uniform private coins leaves the public handler's state unchanged. -/
theorem simulateQ_samplePrivateUniform
    (publicImpl : QueryImpl publicSpec (StateT σ ProbComp))
    (α : Type) [SampleableType α] :
    simulateQ publicImpl.withUniformCoins (samplePrivateUniform (publicSpec := publicSpec) α) =
      (liftM ($ᵗ α) : StateT σ ProbComp α) := by
  unfold samplePrivateUniform
  calc
    _ = simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT σ ProbComp)) ($ᵗ α) := by
      apply QueryImpl.simulateQ_simulateQ_eq_of_apply
      intro q
      simp [QueryImpl.withUniformCoins, QueryImpl.addLift_def]
    _ = _ := by rw [simulateQ_liftTarget, simulateQ_id']

/-- Normalization preserves the entire computation, including its public-oracle state. -/
theorem simulateQ_normalizePrivateCoins
    (publicImpl : QueryImpl publicSpec (StateT σ ProbComp))
    (sampler : QueryImpl privateSpec ProbComp) (p : OracleComp (privateSpec + publicSpec) α) :
    simulateQ ((QueryImpl.id' unifSpec).addLift publicImpl : QueryImpl _ (StateT σ ProbComp))
      (normalizePrivateCoins sampler p) =
      simulateQ (sampler.addLift publicImpl : QueryImpl _ (StateT σ ProbComp)) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  cases q with
  | inl q =>
    change simulateQ _ (liftComp (sampler q) _) = _
    rw [QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget]
    simp
  | inr q =>
    change simulateQ _ (liftComp (liftM (publicSpec.query q) : OracleComp publicSpec _) _) = _
    rw [QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftComp_right]
    simp

/-- A private sampler consumes none of the public-query budget. -/
theorem isQueryBoundP_lift_private (counts : ι → Prop) [DecidablePred counts]
    (p : ProbComp α) :
    (liftComp p (unifSpec + publicSpec)).IsQueryBoundP (publicQuerySelector counts) 0 := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q next ih =>
    rw [liftComp_bind, liftComp_query]
    exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨by simp [publicQuerySelector],
      fun u => by simpa [publicQuerySelector] using ih u⟩

/-- The named private sampler never charges a public query, even when the public spec
also contains `unifSpec`. -/
theorem isQueryBoundP_samplePrivateUniform (α : Type) [SampleableType α]
    (counts : ι → Prop) [DecidablePred counts] :
    (samplePrivateUniform (publicSpec := publicSpec) α).IsQueryBoundP
      (publicQuerySelector counts) 0 :=
  isQueryBoundP_lift_private counts ($ᵗ α)

/-- Compiling private samplers preserves any budget on selected public queries. -/
theorem IsQueryBoundP.normalizePrivateCoins
    (sampler : QueryImpl privateSpec ProbComp) (counts : ι → Prop) [DecidablePred counts]
    {p : OracleComp (privateSpec + publicSpec) α} {n : ℕ}
    (h : p.IsQueryBoundP (publicQuerySelector counts) n) :
    (normalizePrivateCoins sampler p).IsQueryBoundP (publicQuerySelector counts) n := by
  apply h.simulateQ_of_step
  · intro q hq
    cases q with
    | inl q => exact False.elim hq
    | inr q => simp [privateCoinsImpl, publicQuerySelector]
  · intro q hq
    cases q with
    | inl q => exact isQueryBoundP_lift_private counts (sampler q)
    | inr q => simpa [privateCoinsImpl, publicQuerySelector] using hq

/-- The named private sampler contributes no entries to the public transcript. -/
theorem publicQueries_withQueryLog_samplePrivateUniform (α : Type) [SampleableType α] :
    (fun r => (r.1, r.2.snd)) <$>
      (samplePrivateUniform (publicSpec := publicSpec) α).withQueryLog =
    (fun x => (x, ([] : QueryLog publicSpec))) <$> samplePrivateUniform α :=
  snd_withQueryLog_liftComp_left ($ᵗ α)

/-- Normalization preserves the public log even when one private request draws many samples. -/
theorem publicQueries_withQueryLog_normalizePrivateCoins
    (sampler : QueryImpl privateSpec ProbComp) (p : OracleComp (privateSpec + publicSpec) α) :
    (fun r => (r.1, r.2.snd)) <$> (normalizePrivateCoins sampler p).withQueryLog =
      normalizePrivateCoins sampler ((fun r => (r.1, r.2.snd)) <$> p.withQueryLog) := by
  apply withQueryLog_simulateQ_project (privateCoinsImpl sampler) QueryLog.snd QueryLog.snd
    rfl rfl QueryLog.snd_append QueryLog.snd_append
  intro q
  cases q with
  | inl q =>
    dsimp only [privateCoinsImpl]
    rw [snd_withQueryLog_liftComp_left]
    rfl
  | inr q => simp [privateCoinsImpl, withQueryLog_query, QueryLog.snd]

end OracleComp

/-! ## Routing with a leading coin slot

With private coins in the leading slot, a game interface has the shape `c + ...` with
`c = unifSpec`. The handlers below insert, merge, and erase such a slot. They mirror VCVio's
`insertMiddle`, `mergeRight`, and `eraseMiddle`, which serve the opposite slot order, and can move
to VCVio's `Coercions/SubSpec/Routing.lean` beside them.
-/

namespace QueryImpl

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Embed two oracle slots after an additional leading slot. -/
@[simps -isSimp]
def insertLeft : QueryImpl (a + b) (OracleComp ((c + a) + b)) where
  toFun
  | .inl q => query (spec := (c + a) + b) (.inl (.inr q))
  | .inr q => query (spec := (c + a) + b) (.inr q)

/-- Merge two copies of the leading oracle interface. -/
@[simps -isSimp]
def mergeLeft : QueryImpl (c + ((c + a) + b)) (OracleComp (c + (a + b))) where
  toFun
  | .inl q => query (spec := c + (a + b)) (.inl q)
  | .inr (.inl (.inl q)) => query (spec := c + (a + b)) (.inl q)
  | .inr (.inl (.inr q)) => query (spec := c + (a + b)) (.inr (.inl q))
  | .inr (.inr q) => query (spec := c + (a + b)) (.inr (.inr q))

end QueryImpl

namespace OracleComp

variable {ι κ ν α : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Embed a computation without querying the additional leading oracle. -/
def insertLeft (p : OracleComp (a + b) α) : OracleComp ((c + a) + b) α :=
  simulateQ QueryImpl.insertLeft p

/-- The unused leading slot does not affect the computation. -/
theorem simulateQ_insertLeft {m : Type → Type} [Monad m] [LawfulMonad m]
    (hc : QueryImpl c m) (ha : QueryImpl a m) (hb : QueryImpl b m)
    (p : OracleComp (a + b) α) :
    simulateQ ((hc + ha) + hb) p.insertLeft = simulateQ (ha + hb) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  cases q <;> simp [QueryImpl.insertLeft]

/-- Route both copies of the leading interface to a single slot. -/
def mergeLeft (p : OracleComp (c + ((c + a) + b)) α) : OracleComp (c + (a + b)) α :=
  simulateQ QueryImpl.mergeLeft p

/-- Merging identical oracle handlers preserves the interpreted computation, including state. -/
theorem simulateQ_mergeLeft {m : Type → Type} [Monad m] [LawfulMonad m]
    (hc : QueryImpl c m) (ha : QueryImpl a m) (hb : QueryImpl b m)
    (p : OracleComp (c + ((c + a) + b)) α) :
    simulateQ (hc + (ha + hb)) p.mergeLeft = simulateQ (hc + ((hc + ha) + hb)) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with q | (q | q) | q <;> simp [QueryImpl.mergeLeft]

/-- Simulating a computation on `a + b`, lifted into `c + (a + b)`, with the handler `hc + hab`
equals simulating it with `hab`: the handler `hc` for `c` is never called. The lift is the
componentwise lift that ArkLib chooses for a sum source. -/
theorem simulateQ_add_liftComp_sum_right {m : Type → Type} [Monad m] [LawfulMonad m]
    (hc : QueryImpl c m) (hab : QueryImpl (a + b) m) (p : OracleComp (a + b) α) :
    simulateQ (hc + hab) (liftComp p (c + (a + b))) = simulateQ hab p := by
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  cases q <;> change simulateQ _ (liftM ((c + (a + b)).query _)) = _
  all_goals rw [simulateQ_spec_query]; rfl

/-- A handler for `c + (a + b)` runs a lift of a computation on `a` with the handler for `a`. -/
theorem simulateQ_add_add_liftComp_right {m : Type → Type} [Monad m] [LawfulMonad m]
    (hc : QueryImpl c m) (ha : QueryImpl a m) (hb : QueryImpl b m) (p : OracleComp a α) :
    simulateQ (hc + (ha + hb)) (liftComp p (c + (a + b))) = simulateQ ha p := by
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  change simulateQ _ (liftM ((c + (a + b)).query (.inr (.inl q)))) = _
  rw [simulateQ_spec_query]
  rfl

end OracleComp

namespace OracleSpec.QueryLog

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Relabel one entry of a two-slot log after inserting a leading slot. -/
def insertLeftEntry : Sigma (a + b) → Sigma ((c + a) + b)
  | ⟨.inl q, r⟩ => ⟨.inl (.inr q), r⟩
  | ⟨.inr q, r⟩ => ⟨.inr q, r⟩

/-- Relabel a two-slot log after inserting a leading slot. -/
def insertLeft (log : QueryLog (a + b)) : QueryLog ((c + a) + b) :=
  log.map insertLeftEntry

/-- The first summand of a relabeled log is the original first-slot log, now in the right
position. -/
@[simp] theorem fst_insertLeft (log : QueryLog (a + b)) :
    (log.insertLeft (c := c)).fst = log.fst.inr := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rcases e with ⟨q | q, r⟩ <;>
      simp only [insertLeft, List.map_cons, insertLeftEntry, QueryLog.fst, QueryLog.inr,
        List.filterMap_cons] at *
    · exact congrArg (List.cons _) ih
    · exact ih

/-- Remove the leading slot inside the first summand, preserving all other entries and their
order. -/
def eraseLeft (log : QueryLog ((c + a) + b)) : QueryLog (a + b) :=
  log.filterMap fun
    | ⟨.inl (.inl _), _⟩ => none
    | ⟨.inl (.inr q), r⟩ => some ⟨.inl q, r⟩
    | ⟨.inr q, r⟩ => some ⟨.inr q, r⟩

@[simp] theorem eraseLeft_append (l₁ l₂ : QueryLog ((c + a) + b)) :
    (l₁ ++ l₂).eraseLeft = l₁.eraseLeft ++ l₂.eraseLeft :=
  List.filterMap_append

end OracleSpec.QueryLog

namespace OracleComp

variable {ι κ ν α : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Embedding a logged computation preserves its log, with the corresponding query labels. -/
theorem withQueryLog_insertLeft (p : OracleComp (a + b) α) :
    (p.insertLeft (c := c)).withQueryLog =
      (fun z => (z.1, z.2.insertLeft)) <$> p.withQueryLog.insertLeft := by
  apply withQueryLog_simulateQ_of_query QueryImpl.insertLeft QueryLog.insertLeftEntry
  intro q
  cases q <;> simp [QueryImpl.insertLeft, QueryLog.insertLeftEntry, withQueryLog_query]

/-- Projecting away both merged leading slots preserves the retained query log. -/
theorem snd_withQueryLog_mergeLeft (p : OracleComp (c + ((c + a) + b)) α) :
    (fun z => (z.1, z.2.snd)) <$> p.mergeLeft.withQueryLog =
      ((fun z => (z.1, z.2.snd.eraseLeft)) <$> p.withQueryLog).mergeLeft := by
  apply withQueryLog_simulateQ_project QueryImpl.mergeLeft
    (fun tr => tr.snd.eraseLeft) QueryLog.snd rfl rfl
    (by intros; simp only [QueryLog.snd_append, QueryLog.eraseLeft_append])
    QueryLog.snd_append
  intro q
  rcases q with q | (q | q) | q <;>
    simp [QueryImpl.mergeLeft, withQueryLog_query, QueryLog.eraseLeft, QueryLog.snd]

end OracleComp
