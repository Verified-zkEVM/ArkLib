/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.ProofSystem.VanishingCheck.DigitRangeFrontier

/-!
# From a digit table to one evaluation claim

`reduction` runs the digit range tree of Akita §6.1 for bases 4, 8, 16, 32 and 64.
The input is one fixed table of field elements. The verifier draws the range point,
runs the root Sum-check and descends the tree. At each internal boundary the script places
the check of the reported child values before the draw of the batching seed. The check reads the
report, the current weights and the current target, all fixed before that seed. It does not stop
the run: the verifier runs the whole interaction, including the seed, and evaluates every check
on the completed transcript. The soundness proof uses only that the report, the current weights
and the target are fixed before the seed is drawn. All stages use the equality-factored rounds
of §3.5 without norm fusion.

The algebra in `Frontier` relates successive stages on child oracles. Here the
original digit table stays available throughout. A stage restricts the summand by
the challenges in its public statement. This lets the next stage reuse the point
and derive its own child polynomials from the same table. The verifier only checks
messages. It never needs the entries of the table.

The prover sends one scalar at the leaves. The verifier checks the weighted products
and passes the point and scalar to the next protocol. The remaining claim says that
the scalar is the value at that point of the multilinear extension of the table
`x ↦ w x * (w x + 1)`. Pairing takes place before interpolation.

For a fixed table with a bad digit, `pr_valid_le` bounds the probability that all
checks pass **and** the remaining claim is true. The numerator counts the initial
draw, the degrees of the rounds and the degrees of the batching polynomials.
This is ordinary soundness. The interactive knowledge error in (187) charges one
more per coordinate of each stage. Extracting a witness and verifying the remaining
claim against a commitment are separate tasks.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§3.5, 6.1 and Lemma 10.37.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace VanishingCheck.DigitRange.Reduction

open CPoly Interactive Sumcheck Interaction OracleComp PFunctor FreeM CoreDefinitions
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] [DecidableEq F] {m k d : ℕ}

/-- The prover sees the digit table. A query reads one Boolean entry. -/
def table (F : Type) (k : ℕ) : OracleBundle :=
  OracleBundle.of ((Fin k → Fin 2) → F)
    { Query := Fin k → Fin 2
      spec := (Fin k → Fin 2) →ₒ F
      answer := fun w x ↦ w x }

/-- A prefix of the challenges of a stage with `n` variables still free. -/
inductive Prefix (F : Type) (k : ℕ) : ℕ → Type
  | empty : Prefix F k k
  | snoc {n : ℕ} : Prefix F k (n + 1) → F → Prefix F k n

/-- Complete a prefix with the remaining challenges, in draw order. -/
def Prefix.point : {n : ℕ} → Prefix F k n → (Fin n → F) → (Fin k → F)
  | _, .empty, r => r
  | _, .snoc p x, r => p.point (Fin.cons x r)

/-- Restrict the original polynomial in exactly the same order. -/
def Prefix.restrict (v : Input F d k) : {n : ℕ} → Prefix F k n → Input F d n
  | _, .empty => v
  | _, .snoc p x => (fixFirstVar x).f (p.restrict v)

/-- The public prefix and polynomial restriction refer to the same coordinates. -/
theorem Prefix.eval_restrict {n : ℕ} (p : Prefix F k n) (v : Input F d k) (r : Fin n → F) :
    (p.restrict v).val.eval r = v.val.eval (p.point r) := by
  induction p with
  | empty => rfl
  | snoc p x ih =>
    change (CMvPolynomial.partialEvalFirst x _).eval r = _
    rw [CMvPolynomial.partialEvalFirst_eval]
    exact ih _

/-- Fixing a coordinate extends the public prefix. The oracle stays the original table. -/
def level (F : Type) [Field F] [DecidableEq F] (k d : ℕ) (t : Tree) (start : Fin m → ℕ) :
    Summand F d where
  Stmt n := (Fin m → F) × Prefix F k n
  Oracle _ := table F k
  poly x w := x.2.restrict ((batchSummand d x.1).poly (fun _ ↦ ())
    (childOracles d t w start))
  fixStmt r x := (x.1, .snoc x.2 r)
  fixOracle _ := OracleMap.id _
  poly_fix _ _ _ := rfl

/-- A target, the weights and prefix, and the remaining coordinates of the equality point. -/
abbrev Claim (F : Type) (k m n : ℕ) :=
  F × ((Fin m → F) × Prefix F k n) × (Fin n → F)

/-- A stage claim after all variables have been fixed. -/
abbrev End (F : Type) (k m : ℕ) := Claim F k m 0

/-- The point from the completed stage, in challenge order. -/
def point (s : End F k m) : Fin k → F := s.2.1.2.point Fin.elim0

/-- The coefficients that batch the current products. -/
def weights (s : End F k m) : Fin m → F := s.2.1.1

variable (d : ℕ) (t : Tree) (start : Fin m → ℕ)

/-- The target is the weighted Boolean sum of the partially evaluated products. -/
private def lang (F : Type) [Field F] [DecidableEq F] (k n : ℕ) (d : ℕ) (t : Tree)
    (start : Fin m → ℕ) : Set (Claim F k m n × (table F k).Data) :=
  (level F k d t start).eqFactored.language n

private theorem mem_start (a : Fin m → F) (τ : Fin k → F) (z : F) (w : (Fin k → Fin 2) → F) :
    ((z, ((a, .empty), τ)), w) ∈ lang F k k d t start ↔
      ((z, (fun _ : Fin m ↦ (), τ)), childOracles d t w start) ∈ (stage d a).language k := by
  rfl

private theorem mem_end (s : End F k m) (w : (Fin k → Fin 2) → F) :
    (s, w) ∈ lang F k 0 d t start ↔
      ∑ i, weights s i * ∏ j : Fin d,
        (childOracles d t w start i j).val.eval (point s) = s.1 := by
  refine ((level F k d t start).mem_eqFactored_language_zero s.1 s.2.1 s.2.2 w).trans ?_
  change (s.2.1.2.restrict ((batchSummand d (weights s)).poly (fun _ ↦ ())
    (childOracles d t w start))).val.eval Fin.elim0 = s.1 ↔ _
  rw [Prefix.eval_restrict, eval_batchSummand]
  rfl

local instance appendChallenges (p q : OracleProtocolSpec) [Choreo.HasUniformChallenges p]
    [Choreo.HasUniformChallenges q] :
    Choreo.HasUniformChallenges (FreeM.append p fun _ ↦ q) :=
  @Choreo.HasUniformChallenges.append p _ inferInstance fun _ ↦ inferInstance

section Bounds

variable {F : Type} {p q : OracleProtocolSpec} {B : OracleBundle} {X Y Z : Type}
  {s : Choreo.OracleScript X B Y B p} {u : Choreo.OracleScript Y B Z B q}
  {L : Set (X × B.Data)} {M : Set (Y × B.Data)} {N : Set (Z × B.Data)}
  [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]

/-- Ordinary round-by-round soundness with a common denominator. The numerators
`n` and `peak` bound the sum along a path and each individual challenge, respectively. -/
def Bound (F : Type) [Fintype F] {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] (s : Choreo.OracleScript X B Y B p)
    (L : Set (X × B.Data)) (M : Set (Y × B.Data)) (n peak : ℕ) : Prop :=
  ∃ e, (Choreo.oracleVerifier s).rbrSoundness L M e ∧
    (∀ c, e c ≤ (peak : ℝ≥0∞) / Fintype.card F) ∧
    ∀ path, ∑ c ∈ challengeNodesOn oracleRoles p path, e c ≤
      (n : ℝ≥0∞) / Fintype.card F

variable [Fintype F]

/-- Sequential composition adds the path bounds and takes the larger challenge bound. -/
theorem Bound.bind {a b i j : ℕ} (hs : Bound F s L M a i) (hu : Bound F u M N b j) :
    Bound F (fun x ↦ (s x).bind u) L N (a + b) (max i j) := by
  obtain ⟨e, he, ce, le⟩ := hs
  obtain ⟨f, hf, cf, lf⟩ := hu
  refine ⟨combineDraw (m := fun _ ↦ ℝ≥0∞) oracleRoles p (fun _ ↦ q) e (fun _ ↦ f), ?_, ?_, ?_⟩
  · rw [Choreo.rbrSoundness_iff_uniformDraw, Choreo.uniformDraw_append]
    exact Choreo.rbrSoundnessUsing_bind s u he hf
  · apply combineDraw_le
    · exact fun c ↦ (ce c).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (le_max_left i j)) _)
    · exact fun _ c ↦ (cf c).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (le_max_right i j)) _)
  · intro path
    rw [sum_challengeNodesOn_combineDraw, Nat.cast_add, ENNReal.add_div]
    exact add_le_add (le _) (lf _)

/-- Forget the unit witness while keeping the same challenge and path bounds. -/
theorem Bound.of_unit {e : ChallengeNode oracleRoles p → ℝ≥0∞} {a i : ℕ}
    (h : (Choreo.oracleVerifier s).rbrKnowledgeSoundness L.unitRelation M.unitRelation e)
    (hc : ∀ c, e c ≤ (i : ℝ≥0∞) / Fintype.card F)
    (he : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles p path, e c ≤
      (a : ℝ≥0∞) / Fintype.card F) : Bound F s L M a i := by
  refine ⟨e, ?_, hc, he⟩
  apply (OracleVerifier.rbrSoundnessUsing_iff ..).mpr
  exact Interactive.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit
    ((OracleVerifier.rbrKnowledgeSoundnessUsing_iff ..).mp h)

/-- A checked report costs no error when success and a true output imply the input. -/
theorem Bound.send {V : Type} {honest : X → B.Data → Unit → V}
    {check : X → V → Bool} {out : X → V → Y}
    (h : ∀ x w v, check x v = true → (out x v, w) ∈ M → (x, w) ∈ L) :
    Bound F (Choreo.sendChecked V honest check out) L M 0 0 := by
  refine Bound.of_unit (e := fun _ ↦ 0) ?_ (fun _ ↦ bot_le) (fun _ ↦ by simp)
  apply Choreo.sendChecked_rbrKnowledgeSoundnessUsing
  exact fun x w _ v ↦ h x w v

end Bounds

variable (F : Type) [Field F] [DecidableEq F] (k : ℕ)

/-- Run the equality-factored Sum-check with the constant coefficient omitted. -/
def rounds (d : ℕ) (t : Tree) (start : Fin m → ℕ) :
    Choreo.OracleScript (Claim F k m k) (table F k) (End F k m) (table F k)
      ((Codec.omitCoeff 0 : Codec F d).sumcheckProtocolSpec k) :=
  (level F k d t start).eqFactored.sumcheckWith (.omitCoeff 0) k

private theorem rounds_complete :
    Choreo.PerfectlyComplete (rounds F k d t start)
      (lang F k k d t start).unitRelation (lang F k 0 d t start).unitRelation := by
  let G := level F k d t start
  have h := G.eqFactored.sumcheckWith_perfectlyComplete (.omitCoeff 0) k
    (fun _ ↦ G.eqFactored_omitCoeff_zero_lawful) (W := Unit) ⊤ Summand.IsFixInvariant.top
  rw [WeightedSummand.relation_top, WeightedSummand.relation_top] at h
  exact h

private theorem rounds_bound [Fintype F] [SampleableType F] :
    Bound F (rounds F k d t start) (lang F k k d t start) (lang F k 0 d t start) (k * d) d := by
  let C := (Codec.omitCoeff 0 : Codec F d)
  refine ⟨C.sumcheckRbrError k, (level F k d t start).eqFactored.sumcheckWith_rbrSoundness C k,
    fun c ↦ (C.sumcheckRbrError_le k c).trans_eq ?_,
    fun path ↦ (C.sum_challengeNodesOn_sumcheckRbrError_le k path).trans_eq ?_⟩
  · rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast,
    Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- Each Boolean entry belongs to the field image of the balanced digit alphabet. -/
def input (b : Base) : Set (Unit × (table F k).Data) :=
  {c | ∀ x, Balanced b (c.2 x)}

/-- The reported value evaluates the multilinear extension of the paired digit table. -/
def output : Set (((Fin k → F) × F) × (table F k).Data) :=
  {c | (CMvPolynomial.MLE (paired ∘ c.2)).eval c.1.1 = c.1.2}

/-- Draw the root equality point and start the single product at target zero. -/
def draw : Choreo.OracleScript Unit (table F k) (Claim F k 1 k) (table F k)
    (OracleProtocolSpec.challenge (Fin k → F) OracleProtocolSpec.done) :=
  Choreo.sampleChallenge _ (fun _ ↦ true) fun _ τ ↦ (0, ((fun _ ↦ 1, .empty), τ))

private theorem root_iff (b : Base) (w : (Fin k → Fin 2) → F) (τ : Fin k → F) :
    (((0 : F), ((fun _ : Fin 1 ↦ (1 : F), .empty), τ)), w) ∈
      lang F k k b.rootArity b.rootChild (fun _ ↦ 0) ↔ rangeSum b w τ = 0 :=
  (mem_start ..).trans (mem_root_stage_language ..)

private theorem draw_complete (b : Base) :
    Choreo.PerfectlyComplete (draw F k) (input F k b).unitRelation
      (lang F k k b.rootArity b.rootChild (fun _ ↦ 0)).unitRelation := by
  apply Choreo.sampleChallenge_perfectlyComplete
  exact fun _ w _ hw ↦ ⟨rfl, fun τ ↦ (root_iff F k b w τ).mpr (rangeSum_eq_zero b w hw τ)⟩

private theorem draw_bound [Fintype F] [SampleableType F] (b : Base) :
    Bound F (draw F k) (input F k b) (lang F k k b.rootArity b.rootChild (fun _ ↦ 0)) k k := by
  refine ⟨fun _ ↦ (k : ℝ≥0∞) / Fintype.card F, ?_, fun _ ↦ le_rfl, ?_⟩
  · refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨x, w⟩ hx ↦ ?_
    refine .oracleChallenge (fun τ ↦ rangeSum b w τ = 0) (fun _ ↦ ?_) fun τ ↦
      .done fun h ha ↦ h ?_
    · change Pr{let τ ← $ᵗ (Fin k → F)}[rangeSum b w τ = 0] ≤ _
      change ¬ ∀ i, Balanced b (w i) at hx
      refine (pr_rangeSum_eq_zero_le b w (not_forall.mp hx)).trans_eq ?_
      rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
    · exact (root_iff F k b w τ).mp
        ((Choreo.oracleVerifier_validAcceptance_iff _ x w _ _).mp ha).2
  · rintro ⟨_, ⟨⟩⟩
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]

/-- Recover all leaf evaluations from the single reported value and combine their products. -/
def leafSum (d : ℕ) (start : Fin m → ℕ) (a : Fin m → F) (z : F) : F :=
  ∑ i, a i * ∏ j : Fin d, (z - paired ((start i + j.val : ℕ) : F))

/-- Check the leaf products and pass the outstanding evaluation claim to the next protocol. -/
def finish (d : ℕ) (start : Fin m → ℕ) :
    Choreo.OracleScript (End F k m) (table F k) ((Fin k → F) × F) (table F k)
      (OracleProtocolSpec.message F fun _ ↦ OracleProtocolSpec.done) :=
  Choreo.sendChecked F
    (fun s w _ ↦ (CMvPolynomial.MLE (paired ∘ w)).eval (point s))
    (fun s z ↦ decide (leafSum F d start (weights s) z = s.1))
    (fun s z ↦ (point s, z))

private theorem leaf_iff (s : End F k m) (w : (Fin k → Fin 2) → F) :
    (s, w) ∈ lang F k 0 d .leaf start ↔
      leafSum F d start (weights s) ((CMvPolynomial.MLE (paired ∘ w)).eval (point s)) = s.1 := by
  rw [mem_end]
  simp only [childOracles, eval_MLE_leaf, Tree.width, Nat.mul_one, leafSum]

private theorem finish_complete :
    Choreo.PerfectlyComplete (finish F k d start)
      (lang F k 0 d .leaf start).unitRelation (output F k).unitRelation := by
  apply Choreo.sendChecked_perfectlyComplete
  exact fun s w _ h ↦ ⟨decide_eq_true ((leaf_iff d start F k s w).mp h), rfl⟩

private theorem finish_bound [Fintype F] :
    Bound F (finish F k d start) (lang F k 0 d .leaf start) (output F k) 0 0 := by
  apply Bound.send
  intro s w z hc hz
  change (CMvPolynomial.MLE (paired ∘ w)).eval (point s) = z at hz
  subst z
  exact (leaf_iff d start F k s w).mpr (of_decide_eq_true hc)

open Frontier (combine values values_children mem_products_iff)

/-- Check that the reported children, combined with the current weights, give the current target.
The script places the check before the draw of the next seed, so the report, the weights and the
target it reads are fixed before that seed; the verifier evaluates it on the completed
transcript. -/
def report (d : ℕ) (t : Tree) (start : Fin m → ℕ) :
    Choreo.OracleScript (End F k m) (table F k) ((Fin (m * d) → F) × (Fin k → F)) (table F k)
      (OracleProtocolSpec.message (Fin (m * d) → F) fun _ ↦ OracleProtocolSpec.done) :=
  Choreo.sendChecked _
    (fun s w _ ↦ values (point s) (childOracles 4 t w (childStarts d (.quaternary t) start)))
    (fun s v ↦ decide (combine d (weights s) v = s.1))
    (fun s v ↦ (v, point s))

variable {n : ℕ}

/-- Each reported child is the interpolation of its Boolean table at the previous point. -/
private def reported (t : Tree) (start : Fin n → ℕ) :
    Set (((Fin n → F) × (Fin k → F)) × (table F k).Data) :=
  {c | c.1.1 = values c.1.2 (childOracles 4 t c.2 start)}

private theorem report_iff (s : End F k m) (w : (Fin k → Fin 2) → F) :
    (s, w) ∈ lang F k 0 d (.quaternary t) start ↔
      combine d (weights s)
        (values (point s) (childOracles 4 t w (childStarts d (.quaternary t) start))) = s.1 := by
  rw [mem_end]
  simp only [combine, values_children]

private theorem report_complete :
    Choreo.PerfectlyComplete (report F k d t start)
      (lang F k 0 d (.quaternary t) start).unitRelation
      (reported F k t (childStarts d (.quaternary t) start)).unitRelation := by
  apply Choreo.sendChecked_perfectlyComplete
  exact fun s w _ h ↦ ⟨decide_eq_true ((report_iff d t start F k s w).mp h), rfl⟩

private theorem report_bound [Fintype F] :
    Bound F (report F k d t start) (lang F k 0 d (.quaternary t) start)
      (reported F k t (childStarts d (.quaternary t) start)) 0 0 := by
  apply Bound.send
  intro s w v hc hv
  change v = values (point s) (childOracles 4 t w (childStarts d (.quaternary t) start)) at hv
  subst v
  exact (report_iff d t start F k s w).mpr (of_decide_eq_true hc)

/-- Draw one seed and weight the reports by its successive powers, beginning with one. -/
def batch (n : ℕ) :
    Choreo.OracleScript ((Fin n → F) × (Fin k → F)) (table F k) (Claim F k n k) (table F k)
      (Batching.combineClaimsProtocolSpec F) :=
  Batching.batch _ F n Prod.fst fun c ρ z ↦ (z, ((powerBatchGenerator F n ρ, .empty), c.2))

private theorem batch_iff (u : Fin n → ℕ) (w : (Fin k → Fin 2) → F) (r : Fin k → F)
    (a : Fin n → F) (z : F) :
    ((z, ((a, .empty), r)), w) ∈ lang F k k 4 t u ↔
      z = a ⬝ᵥ values r (childOracles 4 t w u) :=
  (mem_start 4 t u a r z w).trans (mem_products_iff a r z (childOracles 4 t w u))

private theorem batch_complete (u : Fin n → ℕ) :
    Choreo.PerfectlyComplete (batch F k n)
      (reported F k t u).unitRelation (lang F k k 4 t u).unitRelation := by
  apply Batching.batch_perfectlyComplete
  intro c w _ h ρ
  exact (batch_iff t F k u w c.2 _ _).mpr (congrArg (powerBatchGenerator F n ρ ⬝ᵥ ·) h)

private theorem batch_bound [Fintype F] [SampleableType F] (u : Fin n → ℕ) :
    Bound F (batch F k n) (reported F k t u) (lang F k k 4 t u) (n - 1) (n - 1) := by
  refine Bound.of_unit (e := fun _ ↦ ((n - 1 : ℕ) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞)) ?_ ?_ ?_
  · apply Batching.batch_rbrKnowledgeSoundness
    intro c w
    refine ⟨values c.2 (childOracles 4 t w u), fun _ ρ hfalse htrue ↦
      ⟨fun he ↦ hfalse he.symm, ?_⟩⟩
    exact (batch_iff t F k u w c.2 _ _).mp htrue
  · intro c
    rw [Nat.card_eq_fintype_card]
  · rintro ⟨_, ⟨⟩⟩
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero, Nat.card_eq_fintype_card]

/-- Number of quaternary product levels below the root. The degree list ends with zero. -/
def height (b : Base) : ℕ := b.rootChild.degrees.length - 1

/-- A full quaternary subtree with the given number of product levels. -/
def below : ℕ → Tree
  | 0 => .leaf
  | h + 1 => .quaternary (below h)

private theorem below_height (b : Base) : below (height b) = b.rootChild := by
  cases b <;> rfl

/-- Remaining messages and challenges after a stage of arity `d` with `m` products.
At height zero only the final scalar remains. -/
def suffixProtocolSpec : ℕ → ℕ → ℕ → OracleProtocolSpec
  | 0, _, _ => OracleProtocolSpec.message F fun _ ↦ OracleProtocolSpec.done
  | h + 1, m, d =>
    FreeM.append (OracleProtocolSpec.message (Fin (m * d) → F) fun _ ↦
      OracleProtocolSpec.done) fun _ ↦
      FreeM.append (Batching.combineClaimsProtocolSpec F) fun _ ↦
        FreeM.append ((Codec.omitCoeff 0 : Codec F 4).sumcheckProtocolSpec k) fun _ ↦
          suffixProtocolSpec h (m * d) 4

/-- Every challenge below the root is uniform. -/
instance uniformSuffix [Fintype F] [SampleableType F] :
    (h m d : ℕ) → Choreo.HasUniformChallenges (suffixProtocolSpec F k h m d)
  | 0, _, _ => Choreo.HasUniformChallenges.message F (fun _ ↦ OracleProtocolSpec.done)
  | h + 1, m, d =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦
      @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦
        @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦ uniformSuffix h (m * d) 4

/-- Descend through the remaining quaternary levels and check the leaf products. -/
def suffix : (h : ℕ) → {m : ℕ} → (d : ℕ) → (Fin m → ℕ) →
    Choreo.OracleScript (End F k m) (table F k) ((Fin k → F) × F) (table F k)
      (suffixProtocolSpec F k h m d)
  | 0, _, d, start => finish F k d start
  | h + 1, m, d, start =>
    let u := childStarts d (.quaternary (below h)) start
    protocol
      input c
      run report F k d (below h) start
      run batch F k (m * d)
      run rounds F k 4 (below h) u
      run suffix h 4 u

/-- Each boundary charges the degree of the power batch and four per new variable. -/
def suffixCost (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | h + 1, m, d => (m * d - 1) + (k * 4 + suffixCost k h (m * d) 4)

private theorem suffix_complete (h : ℕ) :
    Choreo.PerfectlyComplete (suffix F k h d start)
      (lang F k 0 d (below h) start).unitRelation (output F k).unitRelation := by
  induction h generalizing m d with
  | zero => exact finish_complete d start F k
  | succ h ih =>
    let u := childStarts d (.quaternary (below h)) start
    exact (report_complete d (below h) start F k).bind ((batch_complete (below h) F k u).bind
      ((rounds_complete 4 (below h) u F k).bind (ih 4 u)))

private def suffixPeak : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | h + 1, m, d => max (m * d - 1) (max 4 (suffixPeak h (m * d) 4))

private theorem suffix_bound [Fintype F] [SampleableType F] (h : ℕ) :
    Bound F (suffix F k h d start) (lang F k 0 d (below h) start) (output F k)
      (suffixCost k h m d) (suffixPeak h m d) := by
  induction h generalizing m d with
  | zero => exact finish_bound d start F k
  | succ h ih =>
    let u := childStarts d (.quaternary (below h)) start
    have hs := (report_bound d (below h) start F k).bind ((batch_bound (below h) F k u).bind
      ((rounds_bound 4 (below h) u F k).bind (ih 4 u)))
    rw [Nat.zero_add, max_eq_right (Nat.zero_le _)] at hs
    exact hs

/-- The range point, root rounds, remaining levels and final scalar, in transcript order. -/
def reductionProtocolSpec (b : Base) : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.challenge (Fin k → F) OracleProtocolSpec.done) fun _ ↦
    FreeM.append ((Codec.omitCoeff 0 : Codec F b.rootArity).sumcheckProtocolSpec k) fun _ ↦
      suffixProtocolSpec F k (height b) 1 b.rootArity

/-- The reduction uses fresh uniform challenges throughout. -/
instance uniform [Fintype F] [SampleableType F] (b : Base) :
    Choreo.HasUniformChallenges (reductionProtocolSpec F k b) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ ↦ inferInstance

/-- Reduce the digit constraint on the original table to one evaluation of its paired table. -/
def reduction (b : Base) :
    Choreo.OracleScript Unit (table F k) ((Fin k → F) × F) (table F k)
      (reductionProtocolSpec F k b) :=
  protocol
    input c
    run draw F k
    run rounds F k b.rootArity (below (height b)) (fun _ : Fin 1 ↦ 0)
    run suffix F k (height b) b.rootArity (fun _ : Fin 1 ↦ 0)

/-- Error numerator for the initial draw, root Sum-check and remaining levels. -/
def numerator (k : ℕ) (b : Base) : ℕ :=
  k + (k * b.rootArity + suffixCost k (height b) 1 b.rootArity)

/-- Ordinary soundness numerators for the five tree shapes of Akita §6.1. -/
theorem numerator_eq (b : Base) :
    numerator k b = match b with
      | .b4 => 3 * k
      | .b8 => 5 * k
      | .b16 => 7 * k + 1
      | .b32 => 9 * k + 3
      | .b64 => 11 * k + 8 := by
  cases b <;> simp [numerator, height, Base.rootChild, Base.tree, Tree.degrees,
    Base.rootArity, suffixCost] <;> omega

/-- On balanced inputs the honest prover passes all checks and leaves a true claim. -/
theorem perfectlyComplete (b : Base) :
    Choreo.PerfectlyComplete (reduction F k b) (input F k b).unitRelation
      (output F k).unitRelation := by
  have hd := draw_complete F k b
  rw [← below_height b] at hd
  exact hd.bind ((rounds_complete b.rootArity (below (height b)) (fun _ : Fin 1 ↦ 0) F k).bind
    (suffix_complete b.rootArity (fun _ : Fin 1 ↦ 0) F k (height b)))

/-- The largest degree after the initial draw. Each round costs its degree and each
seed costs the number of reports minus one. The initial draw costs `k` separately. -/
def maxDegree : Base → ℕ
  | .b4 => 2
  | .b8 | .b16 | .b32 => 4
  | .b64 => 7

/-- Round-by-round soundness with both a per-challenge bound and a bound on each path. -/
theorem exists_rbrSoundness [Fintype F] [SampleableType F] (b : Base) :
    ∃ e, (Choreo.oracleVerifier (reduction F k b)).rbrSoundness (input F k b) (output F k) e ∧
      (∀ c, e c ≤ (max k (maxDegree b) : ℕ) / (Fintype.card F : ℝ≥0∞)) ∧
      ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (reductionProtocolSpec F k b) path, e c ≤
        (numerator k b : ℝ≥0∞) / Fintype.card F := by
  have hd := draw_bound F k b
  rw [← below_height b] at hd
  have hs := hd.bind
    ((rounds_bound b.rootArity (below (height b)) (fun _ : Fin 1 ↦ 0) F k).bind
      (suffix_bound b.rootArity (fun _ : Fin 1 ↦ 0) F k (height b)))
  have hdeg : max b.rootArity (suffixPeak (height b) 1 b.rootArity) = maxDegree b := by
    cases b <;> rfl
  rw [hdeg] at hs
  exact hs

/-- Ordinary soundness for a table fixed before the verifier draws the range point. -/
theorem nonAdaptiveSoundness [Fintype F] [SampleableType F] (b : Base) :
    (Choreo.oracleVerifier (reduction F k b)).nonAdaptiveSoundness (input F k b) (output F k)
      ((numerator k b : ℝ≥0∞) / Fintype.card F) := by
  obtain ⟨e, he, _, le⟩ := exists_rbrSoundness F k b
  exact Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le he le

/-- For any prover and a fixed table containing a bad digit, bound the probability
of passing all checks and leaving a true evaluation claim. -/
theorem pr_valid_le [Fintype F] [SampleableType F] (b : Base)
    (w : (Fin k → Fin 2) → F) (hw : ∃ x, ¬ Balanced b (w x))
    {P : OracleTranscript (reductionProtocolSpec F k b) → Type}
    (prover : OracleProverStrategy unifSpec _ P) :
    let V := Choreo.oracleVerifier (reduction F k b)
    let oracle := StatefulOracle.fresh (challengeSpec oracleRoles (reductionProtocolSpec F k b))
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (V.run () w prover)}[
      ∃ out, decision = some out ∧ out ∈ output F k] ≤
        (numerator k b : ℝ≥0∞) / Fintype.card F := by
  intro V oracle
  obtain ⟨x, hx⟩ := hw
  let : MeasurableSpace (Outcome oracleRoles (reductionProtocolSpec F k b) P
      (OracleVerifier.Output ((Fin k → F) × F) (table F k))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  exact (V.nonAdaptiveSoundness_iff oracle _ _ _).mp
    (nonAdaptiveSoundness F k b) P ((), w) (fun h ↦ hx (h x)) prover

section Retention
variable {B : OracleBundle} {X Y Z : Type} {p q : OracleProtocolSpec}

/-- Every transcript, including a rejected one, leaves the input oracle data unchanged. -/
def Keeps (s : Choreo.OracleScript X B Y B p) : Prop :=
  ∀ x w tr, ((s x).eval w tr).2.2 = w

/-- Two scripts that preserve the oracle data also preserve it in sequence. -/
theorem Keeps.bind {s : Choreo.OracleScript X B Y B p}
    {u : Choreo.OracleScript Y B Z B q} (hs : Keeps s) (hu : Keeps u) :
    Keeps (fun x ↦ (s x).bind u) := by
  intro x w tr
  rw [← Generic.Transcript.append_split p (fun _ ↦ q) tr, Choreo.eval_bind]
  exact (hu _ _ _).trans (hs _ _ _)

end Retention

/-- A range stage preserves the table, regardless of the reported coefficients. -/
theorem rounds_keeps : Keeps (rounds F k d t start) := by
  intro x w tr
  let G := level F k d t start
  have h : ∀ {n : ℕ} (r : Fin n → F), (G.fixOracles r).f w = w := by
    intro n r
    induction n with
    | zero => rfl
    | succ n ih => exact ih (Fin.tail r)
  refine (congrArg (fun out ↦ out.2.2)
    (G.eqFactored.eval_sumcheckWith (.omitCoeff 0) k Unit x w tr)).trans ?_
  refine (G.eqFactored.eval_sumcheckWith_data k Unit x w _).trans ?_
  rw [Summand.fixOracles_eqFactored]
  exact h _

private theorem suffix_keeps (h : ℕ) : Keeps (suffix F k h d start) := by
  induction h generalizing m d with
  | zero => exact fun _ _ _ ↦ rfl
  | succ h ih =>
    let u := childStarts d (.quaternary (below h)) start
    have hr : Keeps (report F k d (below h) start) := fun _ _ _ ↦ rfl
    have hb : Keeps (batch F k (m * d)) := fun _ _ _ ↦ rfl
    exact hr.bind (hb.bind ((rounds_keeps 4 (below h) u F k).bind (ih 4 u)))

/-- The oracle data stays unchanged on every transcript, including rejected transcripts. -/
theorem eval_table (b : Base) (w : (Fin k → Fin 2) → F)
    (tr : OracleTranscript (reductionProtocolSpec F k b)) :
    ((reduction F k b ()).eval w tr).2.2 = w := by
  have hd : Keeps (draw F k) := fun _ _ _ ↦ rfl
  exact hd.bind ((rounds_keeps b.rootArity (below (height b)) (fun _ : Fin 1 ↦ 0) F k).bind
    (suffix_keeps b.rootArity (fun _ : Fin 1 ↦ 0) F k (height b))) () w tr

/-- Valid acceptance requires every check to pass and the final evaluation claim to hold
on the original digit table. -/
theorem validAcceptance_iff (b : Base) (w : (Fin k → Fin 2) → F)
    (tr : OracleTranscript (reductionProtocolSpec F k b)) :
    (Choreo.oracleVerifier (reduction F k b)).validAcceptance ((), w) tr (output F k) ↔
      let res := (reduction F k b ()).eval w tr
      (∀ chk ∈ res.1, chk.holds = true) ∧
        (CMvPolynomial.MLE (paired ∘ w)).eval res.2.1.1 = res.2.1.2 := by
  refine (Choreo.oracleVerifier_validAcceptance_iff (reduction F k b) () w tr _).trans ?_
  rw [eval_table]
  rfl

omit [DecidableEq F] in
/-- The input consists exactly of field images of integers in the half-open digit interval.
This statement does not require the images to be distinct. -/
theorem mem_input_iff (b : Base) (w : (Fin k → Fin 2) → F) :
    ((), w) ∈ input F k b ↔
      ∀ x, ∃ z : ℤ, -((b.size / 2 : ℕ) : ℤ) ≤ z ∧ z < (b.size / 2 : ℕ) ∧ w x = (z : F) := by
  apply forall_congr'
  intro x
  constructor
  · rintro ⟨j, hj, hjx | hjx⟩
    · exact ⟨j, by omega, by omega, by simpa using hjx⟩
    · exact ⟨-((j : ℤ) + 1), by omega, by omega, by simpa using hjx⟩
  · rintro ⟨z, hlo, hhi, hz⟩
    cases z with
    | ofNat j => exact ⟨j, Int.ofNat_lt.mp hhi, Or.inl (by simpa using hz)⟩
    | negSucc j => exact ⟨j, by omega, Or.inr (by simpa using hz)⟩

/-- The outgoing claim in the weighted Boolean sum form used by a subsequent Sum-check. -/
theorem mem_output_iff (w : (Fin k → Fin 2) → F) (r : Fin k → F) (s : F) :
    ((r, s), w) ∈ output F k ↔
      ∑ x : Fin k → Fin 2, MvPolynomial.eqTilde (x : Fin k → F) r * paired (w x) = s := by
  change (CMvPolynomial.MLE (paired ∘ w)).eval r = s ↔ _
  rw [eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE, MvPolynomial.MLE_eval]
  rfl

/-- The public state at the end of each stage holds its original weights and the challenges
in draw order. This holds for every transcript, regardless of the messages sent. -/
theorem rounds_state (d : ℕ) (t : Tree) (start : Fin m → ℕ) (a : Fin m → F)
    (τ : Fin k → F) (z : F) (w : (Fin k → Fin 2) → F)
    (tr : OracleTranscript ((Codec.omitCoeff 0 : Codec F d).sumcheckProtocolSpec k)) :
    let S := (level F k d t start).eqFactored
    let c : Claim F k m k := (z, ((a, .empty), τ))
    let s := ((rounds F k d t start c).eval w tr).2.1
    (weights s, point s) =
      (a, sumcheckChallenges F d k (S.decodeTranscript (.omitCoeff 0) k c tr)) := by
  intro S c s
  let G := level F k d t start
  have h : ∀ {n : ℕ} (p : Prefix F k n) (r : Fin n → F),
      let v : (Fin m → F) × Prefix F k 0 := G.fixStmts r (a, p)
      (v.1, v.2.point Fin.elim0) = (a, p.point r) := by
    intro n p r
    induction n with
    | zero => exact congrArg (fun u ↦ (a, p.point u)) (Subsingleton.elim _ _)
    | succ n ih =>
      refine (ih (.snoc p (r 0)) (Fin.tail r)).trans ?_
      rw [Prefix.point, Fin.cons_self_tail]
  let read := fun x : (Fin m → F) × Prefix F k 0 ↦ (x.1, x.2.point Fin.elim0)
  refine (congrArg (fun out ↦ read out.2.1.2.1)
    (S.eval_sumcheckWith (.omitCoeff 0) k Unit c w tr)).trans ?_
  refine (congrArg (fun st ↦ read st.1) (S.eval_sumcheckWith_stmt k Unit c w _)).trans ?_
  exact (congrArg (fun st ↦ read st.1) (G.eqFactored_fixStmts _ (a, .empty) τ)).trans
    (h .empty _)

end VanishingCheck.DigitRange.Reduction
