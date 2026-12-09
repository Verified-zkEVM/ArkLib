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
import VCVio.OracleComp.Constructions.SampleableType.Measure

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

/-! ## Fixing an adaptive sequence of private draws -/

namespace OracleComp

/-- An answer for each draw position and each requested uniform sample space. -/
abbrev CoinTape := ℕ → (n : ℕ) → Fin (n + 1)

/-- Read the tape at the current position and advance it by one private draw. -/
def fixTape {m : Type → Type} [Monad m] (tape : CoinTape) :
    QueryImpl unifSpec (StateT ℕ m) :=
  ⟨fun n k => pure (tape k n, k + 1)⟩

section Tape

variable {α : Type}

private def bothUniform : QueryImpl (unifSpec + unifSpec) ProbComp :=
  QueryImpl.id' unifSpec + QueryImpl.id' unifSpec

private def tapeRun (tape : CoinTape) (program : OracleComp (unifSpec + unifSpec) α) (k : ℕ) :
    ProbComp α :=
  (simulateQ (r := StateT ℕ ProbComp)
    (fixTape (m := ProbComp) tape + (QueryImpl.id' unifSpec).liftTarget (StateT ℕ ProbComp))
    program).run' k

private theorem tapeRun_coin (tape : CoinTape) (n : ℕ)
    (next : Fin (n + 1) → OracleComp (unifSpec + unifSpec) α) (k : ℕ) :
    tapeRun tape ((unifSpec + unifSpec).query (.inl n) >>= next) k =
      tapeRun tape (next (tape k n)) (k + 1) := by
  have hquery : ((fixTape (m := ProbComp) tape) n).run k = pure (tape k n, k + 1) := rfl
  simp only [tapeRun, simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
    StateT.run'_eq, StateT.run_bind, hquery, pure_bind]

private theorem tapeRun_public (tape : CoinTape) (n : ℕ)
    (next : Fin (n + 1) → OracleComp (unifSpec + unifSpec) α) (k : ℕ) :
    tapeRun tape ((unifSpec + unifSpec).query (.inr n) >>= next) k =
      (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun a => tapeRun tape (next a) k := by
  simp [tapeRun, StateT.run'_eq, StateT.run_bind, QueryImpl.id',
    _root_.map_bind, bind_map_left]

private def addTapeRow (row : (n : ℕ) → Fin (n + 1)) (tail : CoinTape) : CoinTape
  | 0 => row
  | k + 1 => tail k

private theorem tapeRun_addTapeRow_succ (row : (n : ℕ) → Fin (n + 1)) (tail : CoinTape)
    (program : OracleComp (unifSpec + unifSpec) α) (k : ℕ) :
    tapeRun (addTapeRow row tail) program (k + 1) = tapeRun tail program k := by
  induction program using OracleComp.inductionOn generalizing k with
  | pure a => simp [tapeRun, StateT.run'_eq]
  | query_bind q next ih =>
    rcases q with n | n
    · rw [tapeRun_coin, tapeRun_coin]
      exact ih (tail k n) (k + 1)
    · simp only [tapeRun_public, ih]

/-- Every branch makes at most `depth` private draws, each with a `unifSpec` query index below
`width`. Public draws leave both bounds available to every continuation. -/
private inductive FitsTape : ℕ → ℕ → OracleComp (unifSpec + unifSpec) α → Prop
  | pure (width depth : ℕ) (a : α) : FitsTape width depth (pure a)
  | coin {width depth n : ℕ} (next : Fin (n + 1) → OracleComp (unifSpec + unifSpec) α) :
      n < width → (∀ a, FitsTape width depth (next a)) →
        FitsTape width (depth + 1) ((unifSpec + unifSpec).query (.inl n) >>= next)
  | query {width depth n : ℕ} (next : Fin (n + 1) → OracleComp (unifSpec + unifSpec) α) :
      (∀ a, FitsTape width depth (next a)) →
        FitsTape width depth ((unifSpec + unifSpec).query (.inr n) >>= next)

private theorem FitsTape.mono {width depth w d : ℕ}
    {p : OracleComp (unifSpec + unifSpec) α} (h : FitsTape width depth p)
    (hw : width ≤ w) (hd : depth ≤ d) : FitsTape w d p := by
  induction h generalizing w d with
  | pure _ a => exact .pure w d a
  | coin next hn _ ih =>
    obtain _ | d := d
    · omega
    · exact .coin next (hn.trans_le hw) fun a => ih a hw (Nat.le_of_succ_le_succ hd)
  | query next _ ih => exact .query next fun a => ih a hw hd

private theorem exists_fitsTape (p : OracleComp (unifSpec + unifSpec) α) :
    ∃ width depth, FitsTape width depth p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact ⟨0, 0, .pure 0 0 a⟩
  | query_bind q next ih =>
    rcases q with n | n
    · change ∀ a : Fin (n + 1), ∃ width depth, FitsTape width depth (next a) at ih
      choose widths depths hf using ih
      let w := Finset.univ.sup widths
      let d := Finset.univ.sup depths
      exact ⟨max w (n + 1), d + 1, .coin next (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_max_right _ _)) fun a => (hf a).mono
          ((Finset.le_sup (f := widths) (Finset.mem_univ a)).trans (le_max_left _ _))
          (Finset.le_sup (f := depths) (Finset.mem_univ a))⟩
    · change ∀ a : Fin (n + 1), ∃ width depth, FitsTape width depth (next a) at ih
      choose widths depths hf using ih
      exact ⟨Finset.univ.sup widths, Finset.univ.sup depths, .query next fun a =>
        (hf a).mono (Finset.le_sup (Finset.mem_univ a)) (Finset.le_sup (Finset.mem_univ a))⟩

private abbrev CoinRow (width : ℕ) := (n : Fin width) → Fin (n.val + 1)

private def extendCoinRow {width : ℕ} (row : CoinRow width) (n : ℕ) : Fin (n + 1) :=
  if hn : n < width then row ⟨n, hn⟩ else 0

private noncomputable def drawTape (width : ℕ) : ℕ → ProbComp CoinTape
  | 0 => pure fun _ _ => 0
  | depth + 1 => do
    let row ← $ᵗ (CoinRow width)
    let tail ← drawTape width depth
    pure (addTapeRow (extendCoinRow row) tail)

private theorem evalDistEq_extendCoinRow {width n : ℕ} (hn : n < width) :
    ((fun row : CoinRow width => extendCoinRow row n) <$> ($ᵗ (CoinRow width))) =ᵈ
      (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  classical
  let i : Fin width := ⟨n, hn⟩
  let Rest := (j : {j : Fin width // j ≠ i}) → Fin (j.val.val + 1)
  let split : CoinRow width ≃ Fin (n + 1) × Rest :=
    Equiv.piSplitAt i (fun j : Fin width => Fin (j.val + 1))
  have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective split.bijective).map Prod.fst
  let σ : ProbComp (Fin (n + 1) × Rest) := $ᵗ (Fin (n + 1) × Rest)
  calc
    _ =ᵈ Prod.fst <$> σ := by
      have hproj : (fun row : CoinRow width => (split row).1) = fun row => extendCoinRow row n := by
        funext row
        simp only [extendCoinRow, dite_eq_left hn]
        rfl
      simpa only [σ, Functor.map_map, hproj] using he
    _ =ᵈ _ := by
      apply EvalDistEq.of_forall_prEvent_eq
      intro p
      rw [prEvent_map]
      exact SampleableType.prEvent_uniformSample_fst (β := Rest) p

private theorem FitsTape.evalDistEq_draw {width depth : ℕ}
    {program : OracleComp (unifSpec + unifSpec) α} (h : FitsTape width depth program) :
    (drawTape width depth >>= fun tape => tapeRun tape program 0) =ᵈ
      simulateQ bothUniform program := by
  induction h with
  | pure depth a =>
    apply EvalDistEq.of_forall_prEvent_eq
    intro event
    simp only [map_bind, tapeRun, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    rw [prEvent_bind_const]
  | @coin depth n next hn _ ih =>
    simp only [drawTape, bind_assoc, pure_bind, tapeRun_coin, addTapeRow,
      tapeRun_addTapeRow_succ, simulateQ_bind, simulateQ_spec_query, bothUniform,
      QueryImpl.add_apply_inl]
    change ($ᵗ (CoinRow width) >>= fun row => drawTape width depth >>= fun tail =>
      tapeRun tail (next (extendCoinRow row n)) 0) =ᵈ _
    have ha := (evalDistEq_extendCoinRow hn).bind_left fun a =>
      drawTape width depth >>= fun tail => tapeRun tail (next a) 0
    simp only [bind_map_left] at ha
    exact ha.trans (EvalDistEq.bind_right _ ih)
  | @query depth n next _ ih =>
    simp only [tapeRun_public, simulateQ_bind, simulateQ_spec_query, bothUniform,
      QueryImpl.add_apply_inr]
    exact (EvalDistEq.bind_bind_swap (drawTape width depth) (liftM (unifSpec.query n))
      fun tape a => tapeRun tape (next a) 0).trans (EvalDistEq.bind_right _ ih)

/-- Some fixed tape attains at least the original probability of a terminal event.
The first slot draws private coins and the second slot carries all other randomness. Only the
private slot consumes tape positions, so programs can draw coins between public samples and
choose the size of the sample space adaptively. -/
theorem exists_tape_prEvent_le (program : OracleComp (unifSpec + unifSpec) α) (event : α → Prop) :
    ∃ tape : CoinTape,
      Pr{let x ← simulateQ (QueryImpl.id' unifSpec + QueryImpl.id' unifSpec) program}[event x] ≤
        Pr{let x ← (simulateQ (r := StateT ℕ ProbComp)
          (fixTape (m := ProbComp) tape + (QueryImpl.id' unifSpec).liftTarget (StateT ℕ ProbComp))
          program).run' 0}[event x] := by
  classical
  obtain ⟨width, depth, hfit⟩ := exists_fitsTape program
  let draw := drawTape width depth
  let tapes := (support_finite draw).toFinset
  have hnonempty : tapes.Nonempty := by
    obtain ⟨tape, htape⟩ := support_nonempty draw
    exact ⟨tape, (Set.Finite.mem_toFinset _).mpr htape⟩
  obtain ⟨tape, _, hmax⟩ := Finset.exists_max_image tapes
    (fun tape => Pr{let x ← tapeRun tape program 0}[event x]) hnonempty
  refine ⟨tape, ?_⟩
  change Pr{let x ← simulateQ bothUniform program}[event x] ≤
    Pr{let x ← tapeRun tape program 0}[event x]
  rw [← hfit.evalDistEq_draw.prEvent_eq event]
  exact prEvent_bind_le_of_forall_le_of_support draw _ event fun t ht =>
    hmax t ((Set.Finite.mem_toFinset _).mpr ht)

end Tape

end OracleComp
