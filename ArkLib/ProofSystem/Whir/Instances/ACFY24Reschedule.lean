/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Julian Sutherland, František Silváši, Dom Henderson
-/
module

public import ArkLib.ProofSystem.Whir.Instances.ACFY24

/-!
# Decision-phase reads for WHIR

Construction 5.1 of [ACFY24] pairs the positions and batching seed and delays the reads
until after the final randomness. The prover needs only the weights to form its round
messages. The verifier can therefore accumulate the claim updates as functions of earlier
read results and run the queries once all public moves are over.

The correspondence holds for arbitrary committed words and prover messages. It keeps each
`PUnit` pre-challenge, each quadratic encoded by two field elements, and the single answer
indexed by `Fin 1` at each out-of-domain point. The public view retains only a marker for
each commitment. Pairing changes neither the order of public messages nor their contents.

## Scope

The file covers the weights of [ACFY24] that are linear in the claimed value,
`ŵ(Z, X) = Z · Ŵ(X)` (D22, design decision 3). It does not cover weights of higher degree in
`Z`. The soundness theorem of the eager script, `Whir.ACFY24.acfy24_rbrKnowledgeSoundness`, is
round-by-round knowledge soundness for the linear-weight specialization of Construction 5.1.
Its fold error `2 L / |F|` relies on this linearity.

The eager script `Whir.ACFY24.acfy24Whir` draws the positions and the seed as two challenges.
It therefore splits the paper's single node of error `ε_shift` into two nodes whose errors sum
to `ε_shift`. The script `Whir.ACFY24.deferredWhir` draws them as one challenge, as the paper
does. This file proves perfect completeness of `deferredWhir` and relates its checks and public
views to those of `acfy24Whir`. It does not prove soundness of `deferredWhir`.

## Main definitions

* `Whir.ACFY24.deferredWhir` runs the interaction and then checks the committed words.
* `Whir.ACFY24.transcriptEquiv` pairs each position vector with its seed.
* `Whir.ACFY24.pairViews` pairs the draws of a public view, and `Whir.ACFY24.pairViewsEquiv`
  adds the inverse map.

## Main statements

* `Whir.ACFY24.Plan.preview_weight` shows that the prover needs no read values for the weight.
* `Whir.ACFY24.deferredWhir_toView` preserves public moves up to pairing the two draws.
* `Whir.ACFY24.pairViews_bijective` shows that pairing the draws of public views is a bijection.
* `Whir.ACFY24.deferredWhir_eval` preserves checks, the terminal claim and the output word.
* `Whir.ACFY24.deferredWhir_decision` preserves rejection and every accepting output.
* `Whir.ACFY24.deferredWhir_perfectlyComplete`: perfect completeness of `deferredWhir`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir.ACFY24

open Domain FiberChart Interactive Interactive.Choreo PFunctor
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {k n c k' c' n' : ℕ} {B : OracleBundle}

/-! ## Folding without reading the previous claim value -/

/-- A message with one field element per Boolean input of length `b`. -/
abbrev Msg (F : Type) (b : ℕ) := Fin (2 ^ b) → F

/-- A committed word with `2 ^ n` columns of height `2 ^ k`. -/
abbrev Word (F : Type) (n k : ℕ) := (wordSlot F (Fin (2 ^ n)) k).bundle

/-- A fold that forms the prover message at `x` and delays the claim update. -/
def pendingRound {Input ι : Type} (R : FoldingRound F ι c) (x : Input) (i : ℕ) :
    OracleScript (Input → FoldStmt R (i + 1 + c)) B (Input → FoldStmt R (i + c)) B
      (foldRoundSpec R) (Msg F (i + 1 + c)) (Msg F (i + c)) :=
  protocol
    input f, oracles o, witness m
    verifier sends challenge pre : R.PreChal
    prover sends msg : R.Msg := R.honestMsg pre
      ((f x).claim.cast (Nat.add_right_comm i 1 c)).weight (castMsg (Nat.add_right_comm i 1 c) m)
    verifier sends challenge ch : R.Chal
    output (fun a => ⟨R.updateClaim pre ch msg ((f a).claim.cast (Nat.add_right_comm i 1 c)),
      (f a).history ++ [(pre, ch)]⟩), oracles o,
      witness R.foldMessage pre ch (castMsg (Nat.add_right_comm i 1 c) m)

/-- All folds of a stage as a function of the eventual input. -/
def pendingFolds {Input ι : Type} (R : FoldingRound F ι c) (x : Input) :
    (i : ℕ) → OracleScript (Input → FoldStmt R (i + c)) B (Input → FoldStmt R c) B
      (foldLoopSpec R i) (Msg F (i + c)) (Msg F c)
  | 0 =>
    protocol
      input f, oracles o, witness m
      output (fun a => (f a).cast (Nat.zero_add c)), oracles o, witness castMsg (Nat.zero_add c) m
  | i + 1 =>
    protocol
      input f
      run g ← pendingRound R x i
      run pendingFolds R x i

omit [Fintype F] [DecidableEq F] in
private theorem eval_pendingFolds {Input ι : Type} (R : FoldingRound F ι c) (x : Input)
    (i : ℕ) (f : Input → FoldStmt R (i + c)) (d : B.Data)
    (tr : OracleTranscript (foldLoopSpec R i)) :
    (pendingFolds (B := B) R x i f).eval d tr = ([], fun a => foldLoopEval R i (f a) tr, d) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨pre, msg, ch, rest⟩ := tr
    change R.PreChal at pre
    change R.Chal at ch
    refine (Choreo.eval_bind (pendingRound (B := B) R x i f)
      (pendingFolds R x i) d ⟨pre, msg, ch, ⟨⟩⟩ rest).trans ?_
    exact ih (fun a => ⟨R.updateClaim pre ch msg ((f a).claim.cast (Nat.add_right_comm i 1 c)),
      (f a).history ++ [(pre, ch)]⟩) rest

/-! ## The paired draw and the delayed query program -/

/-- The scalar round on the folded domain of size `2 ^ n`. -/
abbrev Round (F : Type) [Field F] [Fintype F] [DecidableEq F] (n c : ℕ) :=
  FoldingRound.scalar F (Fin (2 ^ n)) c

/-- The public data needed to check a level after the interaction. -/
structure Plan (F : Type) [Field F] [Fintype F] [DecidableEq F] (k n c s t : ℕ) where
  /-- The effect of the fold messages and challenges on the incoming claim. -/
  folds : LinearClaim F (k + c) → FoldStmt (Round F n c) c
  /-- The claims from the out-of-domain answers. -/
  samples : List (LinearClaim F c)
  /-- The sampled positions in the previous word. -/
  pos : Fin t → Fin (2 ^ n)
  /-- The seed for batching the level claims. -/
  seed : F

/-- The level with a single challenge for positions and seed. -/
abbrev pairedSpec (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k n k' c' n' s t : ℕ) :=
  FreeM.append (foldLoopSpec (Round F n (k' + c')) k) fun _ =>
  FreeM.append (commitSpec F (Fin (2 ^ n')) k') fun _ =>
  FreeM.append (oodBlockSpec F F s 1) fun _ =>
  OracleProtocolSpec.challenge ((Fin t → Fin (2 ^ n)) × F) OracleProtocolSpec.done

/-- A level that records the public moves and retains both words. -/
def pairedLevel (D' : SmoothCosetFftDomain (k' + n') F) (s t : ℕ) :
    OracleScript (LinearClaim F (k + (k' + c'))) B (Plan F k n (k' + c') s t)
      (B.sum (Word F n' k')) (pairedSpec F k n k' c' n' s t)
      (Msg F (k + (k' + c'))) (Msg F (k' + c')) :=
  protocol
    input cl
    run fs ← fun cl => pendingFolds (Round F n (k' + c')) cl k fun a => ⟨a, []⟩
    run fs ← commit (foldedCode D' c') k'
    run samples, oracles o ← fun _ => oodBlock
      (OutOfDomainSample.powMultilinear (D' : Fin (2 ^ (k' + n')) ↪ F) (k' + c')) s [()] []
    verifier sends challenge draw : (Fin t → Fin (2 ^ n)) × F
    output ⟨fs, samples, draw.1, draw.2⟩, oracles o

variable {s t : ℕ}

/-- The read request determined by the public moves and the incoming claim. -/
def Plan.state (p : Plan F k n c s t) (cl : LinearClaim F (k + c)) :
    ReadStmt (Round F n c) :=
  let fs := p.folds cl
  ⟨fs.history, List.ofFn p.pos, none, [fs.claim] ++ p.samples⟩

/-- The folded claim, sample claims and claims for the supplied read values. -/
def Plan.claims (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (cl : LinearClaim F (k + c)) (vals : List F) :=
  let st := p.state cl
  st.claims ++ readClaims (foldedCode D c) st vals

/-- The linear combination with successive powers of the batching seed. -/
def batch (s t : ℕ) (seed : F) (cls : List (LinearClaim F c)) :=
  LinearClaim.combine ((BatchSchedule.power F (1 + s + t)).coeffs seed)
    (fun i => LinearClaim.nth cls i)

/-- The prover needs only the weight, so it can use zero for every unread value. -/
def Plan.preview (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (cl : LinearClaim F (k + c)) :=
  batch s t p.seed (p.claims D cl (List.replicate (p.state cl).positions.length 0))

omit [Fintype F] [DecidableEq F] in
private theorem batch_weight (seed : F) (s t : ℕ) (l r : List (LinearClaim F c))
    (h : l.map LinearClaim.weight = r.map LinearClaim.weight) :
    (batch s t seed l).weight = (batch s t seed r).weight := by
  have hn (i : ℕ) : (LinearClaim.nth l i).weight = (LinearClaim.nth r i).weight := by
    have hi := congrArg (fun xs => xs.getD i (LinearClaim.zero : LinearClaim F c).weight) h
    simpa only [LinearClaim.nth, List.getD_eq_getElem?_getD, List.getElem?_map,
      Option.getD_map] using hi
  simp only [batch, LinearClaim.combine, hn]

/-- For any read values, the prover's provisional weight equals the verifier's batched weight.
Only the positions determine the weights of the read claims. -/
theorem Plan.preview_weight (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (cl : LinearClaim F (k + c)) (vals : List F)
    (h : vals.length = (p.state cl).positions.length) :
    (p.preview D cl).weight = (batch s t p.seed (p.claims D cl vals)).weight := by
  have weights (xs : List F) (hx : xs.length = (p.state cl).positions.length) :
      (readClaims (foldedCode D c) (p.state cl) xs).map LinearClaim.weight =
        (p.state cl).positions.map (foldedCode D c).colWeight := by
    simpa only [readClaims, List.map_map, Function.comp_def] using
      congrArg (List.map (foldedCode D c).colWeight) (List.map_fst_zip hx.ge)
  apply batch_weight
  simp only [Plan.claims, List.map_append, weights _ h, weights _ (List.length_replicate ..)]

/-- Check the length of the history, read the previous word and batch the actual claims in the
decision phase. -/
def Plan.resolve (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c))) :
    VerifierComp (.base B) (LinearClaim F c) := do
  let cl ← pending
  let st := p.state cl
  VerifierComp.check "history length" (decide (st.history.length = k))
  let col ← VerifierComp.ofFn st.positions.length fun i =>
    VerifierComp.query (c₀ := .base B) (o := wordSlot F (Fin (2 ^ n)) k) M (st.positions.get i)
  let vals := readValues (fun y => foldedDomain D y) st col
  let cls := p.claims D cl vals
  checkAnnounced st.expected vals
  VerifierComp.check "batch arity" (decide (cls.length = 1 + s + t))
  return batch s t p.seed cls

/-- Read the last word and check the final message and claim. -/
def finishClose (D : SmoothCosetFftDomain (k + n) F) (t : ℕ)
    (msg : Msg F c) (pos : Fin t → Fin (2 ^ n)) :
    OracleScript (FoldStmt (Round F n c) c) (Word F n k) (LinearClaim F c × Msg F c)
      (Word F n k) OracleProtocolSpec.done (Msg F c) (Msg F c) :=
  let S := acfy24CloseSpec (c := c) D t
  protocol
    input fs
    run rs ← fun fs => readColumnsWord S.R S.dom S.work k ⟨fs.history, List.ofFn pos, none, []⟩
    run m ← fun rs => closeCheck S.checkBatch S.checkMode (rs.claims, S.rejoin msg)
    run low ← fun m => closeLow S (fs.claim, m)
    run closeEnd S.terminalMode S.tailMode

/-- Send the last message and draw the last positions before any reads. -/
def deferredClose (D : SmoothCosetFftDomain (k + n) F) (t : ℕ)
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c))) :
    OracleScript (LinearClaim F (k + c)) B (LinearClaim F c × Msg F c)
      (Word F n k) (FreeM.append (foldLoopSpec (Round F n c) k) fun _ =>
        OracleProtocolSpec.message (Msg F c) fun _ => positionsSpec (Fin t → Fin (2 ^ n)))
      (Msg F (k + c)) (Msg F c) :=
  let S := acfy24CloseSpec (c := c) D t
  protocol
    input cl
    run fs, witness m ← fun cl => pendingFolds (B := B) (Input := LinearClaim F (k + c))
      S.R cl k fun a => ⟨S.initial a, []⟩
    prover sends msg : Msg F c := m
    verifier sends challenge pos : Fin t → Fin (2 ^ n)
    verifier runs actual := pending
    run fun _ => (finishClose D t msg pos (fs actual)).mapBundle (c' := .base B) M

/-- The interaction groups the position vector and seed into one challenge at every level. -/
def deferredSpec : {k c n : ℕ} → ACFY24Params F k c n → OracleProtocolSpec
  | _, c, _, .close D t _ _ => closeSpec (acfy24CloseSpec (c := c) D t)
  | k, _, n, @ACFY24Params.level _ _ _ k' c' _ n' _ p rest =>
    FreeM.append (pairedSpec F k n k' c' n' p.ood p.queries) fun _ => deferredSpec rest

/-- The paired challenge samples the position vector and the field element independently. -/
instance deferredSpec.hasUniformChallenges [SampleableType F] :
    {k c n : ℕ} → (P : ACFY24Params F k c n) → HasUniformChallenges (deferredSpec P)
  | _, c, _, .close D t _ _ => closeSpec.hasUniformChallenges (acfy24CloseSpec (c := c) D t)
  | k, _, n, @ACFY24Params.level _ _ _ k' c' _ n' _ p rest =>
    @HasUniformChallenges.append (pairedSpec F k n k' c' n' p.ood p.queries)
      (fun _ => deferredSpec rest) inferInstance fun _ => deferredSpec.hasUniformChallenges rest

/-- The remaining stages with access to all earlier words and delayed checks. -/
def deferredFrom : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    {B : OracleBundle} → OracleMap B (Word F n k) →
    VerifierComp (.base B) (LinearClaim F (k + c)) →
    OracleScript (LinearClaim F (k + c)) B
      (LinearClaim F (acfy24WhirSpec P).nf × Msg F (acfy24WhirSpec P).nf)
      (wordSlot F (acfy24WhirSpec P).Df.carrier (acfy24WhirSpec P).kf).bundle
      (deferredSpec P) (Msg F (k + c)) (Msg F (acfy24WhirSpec P).nf)
  | _, _, _, .close D t _ _, _, M, pending => deferredClose D t M pending
  | k, _, n, @ACFY24Params.level _ _ _ k' c' _ n' D p rest, B, M, pending =>
    protocol
      input cl
      run plan ← pairedLevel (k := k) (n := n) (c' := c') rest.domain p.ood p.queries
      run fun plan => deferredFrom rest (OracleMap.snd B (Word F n' k'))
        ((plan.resolve D M pending).mapBundle (OracleMap.fst B (Word F n' k')))
        (plan.preview D cl)

/-- WHIR with paired draws. The last position draw triggers all outstanding reads and checks. -/
def deferredWhir (P : ACFY24Params F k c n) (cl : LinearClaim F (k + c)) :=
  deferredFrom P (OracleMap.id _) (pure cl) cl

/-! ## Public transcript correspondence -/

/-- Splitting at a fixed protocol boundary loses no moves. -/
def splitAt (a b : OracleProtocolSpec) :
    OracleTranscript (FreeM.append a fun _ => b) ≃ OracleTranscript a × OracleTranscript b where
  toFun tr := let sp := Generic.Transcript.split a (fun _ => b) tr; (sp.1, sp.2)
  invFun z := Generic.Transcript.append a (fun _ => b) z.1 z.2
  left_inv := Generic.Transcript.append_split a (fun _ => b)
  right_inv := by rintro ⟨u, v⟩; simp

/-- The eager tail sends the seed after the positions. The empty read and reply specs have
no public moves. -/
abbrev eagerTail (F : Type) (k' n' n s t : ℕ) :=
  FreeM.append (commitSpec F (Fin (2 ^ n')) k') fun _ =>
  FreeM.append (oodBlockSpec F F s 1) fun _ =>
  OracleProtocolSpec.challenge (Fin t → Fin (2 ^ n)) (batchStageSpec F)

/-- The deferred tail sends the same two challenges as a pair. -/
abbrev pairedTail (F : Type) (k' n' n s t : ℕ) :=
  FreeM.append (commitSpec F (Fin (2 ^ n')) k') fun _ =>
  FreeM.append (oodBlockSpec F F s 1) fun _ =>
  OracleProtocolSpec.challenge ((Fin t → Fin (2 ^ n)) × F) OracleProtocolSpec.done

/-- Keep the commitment, OOD challenge vector and answers, and group the last two draws. -/
def pairDraw (F : Type) (k' n' n s t : ℕ) :
    OracleTranscript (eagerTail F k' n' n s t) ≃ OracleTranscript (pairedTail F k' n' n s t) where
  toFun tr := ⟨tr.1, tr.2.1, tr.2.2.1, (tr.2.2.2.1, tr.2.2.2.2.1), ⟨⟩⟩
  invFun tr := ⟨tr.1, tr.2.1, tr.2.2.1, tr.2.2.2.1.1, tr.2.2.2.1.2, ⟨⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype F] [DecidableEq F] in
/-- The quadratic encoded by the pair `(a, b)` for incoming claim value `σ`. -/
theorem scalarFoldValue_coeffs (σ r a b : F) :
    scalarFoldValue σ r a b = a + (b - 2 * a) * r + (σ - b) * r ^ 2 := by
  unfold scalarFoldValue
  ring

/-- Each scalar fold keeps its singleton pre-challenge, quadratic message `(a,b)` and field
challenge. For incoming value `σ`, the quadratic has coefficients `a, b - 2a, σ - b` in
ascending order. The pair encodes it even when the verifier has yet to compute `σ`. -/
def levelEquiv (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (c' s t : ℕ) :
    OracleTranscript (levelSpec (acfy24LevelSpec (c' := c') D D' s t)) ≃
      OracleTranscript (pairedSpec F k n k' c' n' s t) :=
  let folds := foldLoopSpec (Round F n (k' + c')) k
  (splitAt folds (eagerTail F k' n' n s t)).trans <|
    (Equiv.prodCongr (Equiv.refl _) (pairDraw F k' n' n s t)).trans
      (splitAt folds (pairedTail F k' n' n s t)).symm

/-- The full transcript split between the levels and closing stage, including the committed words.
`ViewParts` gives the corresponding public views. -/
abbrev Parts (P : ACFY24Params F k c n) :=
  OracleTranscript (whirLevelsSpec (acfy24WhirSpec P).levels) ×
    OracleTranscript (closeSpec (acfy24WhirSpec P).close)

/-- Pair the two draws at each level and keep the entire closing transcript. -/
def partsEquiv : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    Parts P ≃ OracleTranscript (deferredSpec P)
  | _, _, _, .close _ _ _ _ =>
    { toFun := fun z => z.2
      invFun := fun z => (⟨⟩, z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | _, _, _, @ACFY24Params.level _ _ _ _ c' _ _ D p rest =>
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let head := splitAt (levelSpec L) (whirLevelsSpec (acfy24WhirSpec rest).levels)
    let pair := levelEquiv D rest.domain c' p.ood p.queries
    (Equiv.prodCongr head (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr pair (partsEquiv rest)).trans (splitAt _ (deferredSpec rest)).symm

/-- A bijection on complete transcripts, including arbitrary oracle and ordinary messages.
It keeps all singleton moves and the order of all scalar messages and answers. -/
def transcriptEquiv (P : ACFY24Params F k c n) :
    OracleTranscript (whirSpec (acfy24WhirSpec P)) ≃ OracleTranscript (deferredSpec P) :=
  (splitAt _ _).trans (partsEquiv P)

/-! ## Equality of checks on arbitrary transcripts -/

private def logBefore {α : Type} (cs : List VerifierCheck) (z : List VerifierCheck × α) :=
  (cs ++ z.1, z.2)

private theorem evalSplit {A B C : OracleBundle} {U V W T Result : Type}
    {a b : OracleProtocolSpec} (u : Choreo .oracle (.base A) B U V T a)
    (v : OracleScript T B Result C b V W) (o : A.Data)
    (tr : OracleTranscript (FreeM.append a fun _ => b)) :
    (u.bind v).eval o tr =
      let sp := splitAt a b tr
      let mid := u.eval o sp.1
      logBefore mid.1 ((v mid.2.1).eval mid.2.2 sp.2) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAt a b).symm.surjective tr
  rw [Equiv.apply_symm_apply]
  exact Choreo.eval_bind u v o x y

private theorem evalJoin {A B C : OracleBundle} {U V W T Result : Type}
    {a b : OracleProtocolSpec} (u : Choreo .oracle (.base A) B U V T a)
    (v : OracleScript T B Result C b V W) (o : A.Data)
    (x : OracleTranscript a) (y : OracleTranscript b) :
    (u.bind v).eval o (Generic.Transcript.append a (fun _ => b) x y) =
      let mid := u.eval o x
      logBefore mid.1 ((v mid.2.1).eval mid.2.2 y) :=
  Choreo.eval_bind u v o x y

private theorem eval_close (D : SmoothCosetFftDomain (k + n) F) (t : ℕ)
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c)))
    (preview : LinearClaim F (k + c)) (o : B.Data)
    (tr : OracleTranscript (closeSpec (acfy24CloseSpec (c := c) D t))) :
    (deferredClose D t M pending preview).eval o tr =
      logBefore (VerifierComp.eval (c := .base B) o pending).1
        ((closeStage (acfy24CloseSpec (c := c) D t)
          (VerifierComp.eval (c := .base B) o pending).2).eval (M.f o) tr) := by
  let a := foldLoopSpec (Round F n c) k
  let b := OracleProtocolSpec.message (Msg F c) fun _ => positionsSpec (Fin t → Fin (2 ^ n))
  obtain ⟨⟨u, msg, pos, e⟩, rfl⟩ := (splitAt a b).symm.surjective tr
  unfold deferredClose closeStage
  dsimp only [withInputOracles]
  erw [evalJoin (A := Word F n k) (a := OracleProtocolSpec.done) _ _ (M.f o) ⟨⟩
    ((splitAt a b).symm (u, ⟨msg, pos, e⟩))]
  dsimp only [closePad, withInputOracles, Choreo.eval, VerifierComp.eval_monadPure, logBefore,
    List.nil_append]
  erw [evalJoin (A := B) (a := a) (b := b) _ _ o u ⟨msg, pos, e⟩, eval_pendingFolds]
  erw [evalJoin (A := Word F n k) (a := a) (b := b) _ _ _ u ⟨msg, pos, e⟩, eval_foldLoop]
  let S := acfy24CloseSpec (c := c) D t
  let fs := foldLoopEval S.R k ⟨S.initial (VerifierComp.eval (c := .base B) o pending).2, []⟩ u
  change logBefore (VerifierComp.eval (c := .base B) o pending).1
    (((finishClose D t msg pos fs).mapBundle (c' := .base B) M).eval o ⟨⟩) = _
  rw [Choreo.eval_mapBundle]
  dsimp only
  erw [evalJoin (a := closeMessageSpec S) (b := positionsSpec S.PosChal)
    _ _ _ ⟨msg, ⟨⟩⟩ ⟨pos, ⟨⟩⟩]
  dsimp only
  erw [evalJoin (a := positionsSpec S.PosChal) (b := OracleProtocolSpec.done)
    _ _ _ ⟨pos, ⟨⟩⟩ ⟨⟩]
  rfl

private def result (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (cl : LinearClaim F (k + c)) (o : (Word F n k).Data) :=
  let st := p.state cl
  let vals := readValues (fun y => foldedDomain D y) st fun i => o (st.positions.get i)
  let cls := p.claims D cl vals
  (([⟨"history length", decide (st.history.length = k)⟩,
      ⟨"batch arity", decide (cls.length = 1 + s + t)⟩] : List VerifierCheck),
    batch s t p.seed cls)

private theorem eval_resolve (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c)))
    (o : B.Data) :
    let old := VerifierComp.eval (c := .base B) o pending
    VerifierComp.eval (c := .base B) o (p.resolve D M pending) =
      logBefore old.1 (result p D old.2 (M.f o)) := by
  simp only [Plan.resolve, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl]
  rfl

private def record (D' : SmoothCosetFftDomain (k' + n') F)
    (u : OracleTranscript (foldLoopSpec (Round F n (k' + c')) k))
    (z : Fin s → F) (ans : Fin s → Fin 1 → F) (pos : Fin t → Fin (2 ^ n)) (seed : F) :
    Plan F k n (k' + c') s t where
  folds cl := foldLoopEval (Round F n (k' + c')) k ⟨cl, []⟩ u
  samples := oodBlockClaims
    (OutOfDomainSample.powMultilinear (D' : Fin (2 ^ (k' + n')) ↪ F) (k' + c')) s [()] z ans
  pos := pos
  seed := seed

private theorem eval_eager (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (cl : LinearClaim F (k + (k' + c')))
    (o : (Word F n k).Data) (u : OracleTranscript (foldLoopSpec (Round F n (k' + c')) k))
    (w : (Word F n' k').Data) (z : Fin s → F) (ans : Fin s → Fin 1 → F)
    (pos : Fin t → Fin (2 ^ n)) (seed : F) :
    let out := result (record D' u z ans pos seed) D cl o
    (levelStep (acfy24LevelSpec (c' := c') D D' s t) cl).eval o
      ((splitAt (foldLoopSpec (Round F n (k' + c')) k) (eagerTail F k' n' n s t)).symm
        (u, ⟨w, z, ans, pos, seed, ⟨⟩⟩)) = (out.1, out.2, w) := by
  unfold levelStep
  dsimp only [withInputOracles]
  erw [evalJoin (a := foldLoopSpec (Round F n (k' + c')) k) (b := eagerTail F k' n' n s t)
    _ _ o u ⟨w, z, ans, pos, seed, ⟨⟩⟩, eval_foldLoop]
  dsimp only
  let O := oodStageSpec F F 1 (.block s)
  let Q := positionsSpec (Fin t → Fin (2 ^ n))
  let tail := FreeM.append Q fun _ => batchStageSpec F
  erw [evalJoin (a := commitSpec F (Fin (2 ^ n')) k') (b := FreeM.append O fun _ => tail)
    _ _ _ ⟨w, ⟨⟩⟩ ⟨z, ans, pos, seed, ⟨⟩⟩]
  dsimp only [eval_commit, logBefore, List.nil_append]
  erw [evalJoin (a := O) (b := tail) _ _ _ ⟨z, ans, ⟨⟩⟩ ⟨pos, seed, ⟨⟩⟩]
  dsimp only
  erw [evalJoin (a := Q) (b := batchStageSpec F) _ _ _ ⟨pos, ⟨⟩⟩ ⟨seed, ⟨⟩⟩]
  dsimp only
  erw [evalJoin (a := OracleProtocolSpec.done) (b := batchStageSpec F) _ _ _ ⟨⟩ ⟨seed, ⟨⟩⟩]
  dsimp only
  let L := acfy24LevelSpec (c' := c') D D' s t
  let plan := record D' u z ans pos seed
  let read := readColumns (W := Msg F (k' + c')) L.R L.dom (foldedCode D (k' + c')) k
    (OracleMap.fst (Word F n k) (Word F n' k')) (plan.state cl)
  change (read.bind (batchStage (Bo := Word F n k) (Bn := Word F n' k') L.batch .exact)).eval
    (o, w) ⟨seed, ⟨⟩⟩ = _
  erw [evalJoin (a := readSpec) (b := batchStageSpec F) _ _ _ ⟨⟩ ⟨seed, ⟨⟩⟩]
  unfold read
  rw [eval_readColumns]
  rfl

private theorem eval_paired (D' : SmoothCosetFftDomain (k' + n') F)
    (cl : LinearClaim F (k + (k' + c'))) (o : B.Data)
    (u : OracleTranscript (foldLoopSpec (Round F n (k' + c')) k))
    (w : (Word F n' k').Data) (z : Fin s → F) (ans : Fin s → Fin 1 → F)
    (pos : Fin t → Fin (2 ^ n)) (seed : F) :
    (pairedLevel (B := B) (k := k) (n := n) (c' := c') D' s t cl).eval o
      ((splitAt (foldLoopSpec (Round F n (k' + c')) k) (pairedTail F k' n' n s t)).symm
        (u, ⟨w, z, ans, (pos, seed), ⟨⟩⟩)) = ([], record D' u z ans pos seed, (o, w)) := by
  unfold pairedLevel
  dsimp only [withInputOracles]
  erw [evalJoin (a := foldLoopSpec (Round F n (k' + c')) k) (b := pairedTail F k' n' n s t)
    _ _ o u ⟨w, z, ans, (pos, seed), ⟨⟩⟩, eval_pendingFolds]
  rfl

private theorem eval_level (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t : ℕ)
    (M : OracleMap B (Word F n k))
    (pending : VerifierComp (.base B) (LinearClaim F (k + (k' + c'))))
    (preview : LinearClaim F (k + (k' + c'))) (o : B.Data)
    (tr : OracleTranscript (levelSpec (acfy24LevelSpec (c' := c') D D' s t))) :
    let old := VerifierComp.eval (c := .base B) o pending
    let eager := (levelStep (acfy24LevelSpec (c' := c') D D' s t) old.2).eval (M.f o) tr
    let step := (pairedLevel (B := B) (k := k) (n := n) (c' := c') D' s t preview).eval o
      (levelEquiv D D' c' s t tr)
    let actual := VerifierComp.eval (c := .base B) step.2.2.1 (step.2.1.resolve D M pending)
    step.1 = [] ∧ actual.1 = old.1 ++ eager.1 ∧ actual.2 = eager.2.1 ∧
      step.2.2.2 = eager.2.2 := by
  let a := foldLoopSpec (Round F n (k' + c')) k
  let b := eagerTail F k' n' n s t
  let b' := pairedTail F k' n' n s t
  obtain ⟨⟨u, w, z, ans, pos, seed, e⟩, rfl⟩ := (splitAt a b).symm.surjective tr
  have pair : levelEquiv D D' c' s t ((splitAt a b).symm (u, ⟨w, z, ans, pos, seed, e⟩)) =
      (splitAt a b').symm (u, ⟨w, z, ans, (pos, seed), ⟨⟩⟩) :=
    congrArg (fun x : OracleTranscript a × OracleTranscript b =>
      (splitAt a b').symm (x.1, pairDraw F k' n' n s t x.2))
      ((splitAt a b).apply_symm_apply (u, ⟨w, z, ans, pos, seed, e⟩))
  dsimp only
  rw [pair]
  erw [eval_paired D' preview o u w z ans pos seed,
    eval_eager D D' _ (M.f o) u w z ans pos seed]
  dsimp only
  rw [eval_resolve]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem parts_cons (D : SmoothCosetFftDomain (k + n) F)
    (p : ACFY24LevelParams) (rest : ACFY24Params F k' c' n')
    (tr : OracleTranscript (levelSpec (acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries)))
    (tail : Parts rest) :
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let u := (splitAt (levelSpec L) (whirLevelsSpec (acfy24WhirSpec rest).levels)).symm
      (tr, tail.1)
    partsEquiv (.level D p rest) (u, tail.2) =
      (splitAt (pairedSpec F k n k' c' n' p.ood p.queries) (deferredSpec rest)).symm
        (levelEquiv D rest.domain c' p.ood p.queries tr, partsEquiv rest tail) := by
  let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
  let head := splitAt (levelSpec L) (whirLevelsSpec (acfy24WhirSpec rest).levels)
  let join := (splitAt (pairedSpec F k n k' c' n' p.ood p.queries) (deferredSpec rest)).symm
  exact congrArg (fun x : OracleTranscript (levelSpec L) ×
      OracleTranscript (whirLevelsSpec (acfy24WhirSpec rest).levels) =>
    join (levelEquiv D rest.domain c' p.ood p.queries x.1, partsEquiv rest (x.2, tail.2)))
      (head.apply_symm_apply (tr, tail.1))

private theorem eval_from (P : ACFY24Params F k c n)
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c)))
    (preview : LinearClaim F (k + c)) (o : B.Data) (tr : Parts P) :
    let old := VerifierComp.eval (c := .base B) o pending
    let W := acfy24WhirSpec P
    let mid := (whirLevels W.levels old.2).eval (M.f o) tr.1
    (deferredFrom P M pending preview).eval o (partsEquiv P tr) =
      logBefore old.1 (logBefore mid.1 ((closeStage W.close mid.2.1).eval mid.2.2 tr.2)) := by
  induction P generalizing B with
  | close D t _ _ => exact eval_close D t M pending preview o tr.2
  | @level k k' c' n n' D p rest ih =>
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let R := whirLevelsSpec (acfy24WhirSpec rest).levels
    let A := pairedSpec F k n k' c' n' p.ood p.queries
    obtain ⟨trs, last⟩ := tr
    obtain ⟨⟨u, v⟩, rfl⟩ := (splitAt (levelSpec L) R).symm.surjective trs
    have h := parts_cons D p rest u (v, last)
    dsimp only at h ⊢
    rw [h, deferredFrom]
    dsimp only [withInputOracles]
    erw [evalJoin (a := A) (b := deferredSpec rest) _ _ o
      (levelEquiv D rest.domain c' p.ood p.queries u) (partsEquiv rest (v, last))]
    dsimp only
    erw [ih (OracleMap.snd B (Word F n' k')) _ _ _ (v, last)]
    obtain ⟨hn, hcs, hcl, hw⟩ :=
      eval_level (c' := c') D rest.domain p.ood p.queries M pending preview o u
    simp only [VerifierComp.eval_mapBundle, OracleMap.fst, OracleMap.snd, hn, hcs, hcl, hw,
      logBefore, List.nil_append]
    simp only [acfy24WhirSpec, whirLevels]
    erw [evalJoin (a := levelSpec L) (b := R) _ _ _ u v]
    simp only [logBefore, List.append_assoc]
    rfl

/-- A transcript survives pairing and subsequent separation of the draws, including all
oracle messages and the final message. -/
theorem transcript_roundTrip (P : ACFY24Params F k c n)
    (tr : OracleTranscript (whirSpec (acfy24WhirSpec P))) :
    (transcriptEquiv P).symm (transcriptEquiv P tr) = tr :=
  (transcriptEquiv P).symm_apply_apply tr

/-- Given the same public moves, arbitrary oracle commitments and arbitrary prover messages,
the two schedules produce identical checks, terminal claims, messages and output words. -/
theorem deferredWhir_eval (P : ACFY24Params F k c n)
    (cl : LinearClaim F (k + c)) (o : (Word F n k).Data)
    (tr : OracleTranscript (whirSpec (acfy24WhirSpec P))) :
    (deferredWhir P cl).eval o (transcriptEquiv P tr) = (acfy24Whir P cl).eval o tr := by
  have h := eval_from P (OracleMap.id _) (pure cl) cl o
    (splitAt (whirLevelsSpec (acfy24WhirSpec P).levels) (closeSpec (acfy24WhirSpec P).close) tr)
  unfold acfy24Whir whir
  dsimp only [withInputOracles]
  rw [evalSplit]
  exact h

/-- The decision-phase verifier rejects exactly the eager verifier's rejecting transcripts
and returns the same output on all accepting transcripts. -/
theorem deferredWhir_decision (P : ACFY24Params F k c n)
    (cl : LinearClaim F (k + c)) (o : (Word F n k).Data)
    (tr : OracleTranscript (whirSpec (acfy24WhirSpec P))) :
    (oracleVerifier (deferredWhir P)).decisionOn (cl, o) (transcriptEquiv P tr) =
      (oracleVerifier (acfy24Whir P)).decisionOn (cl, o) tr := by
  rw [oracleVerifier_decisionOn_eq, oracleVerifier_decisionOn_eq, deferredWhir_eval]

/-! ## The verifier's public view -/

/-- Splitting a public view at a stage boundary leaves the commitments opaque. -/
def splitView (a b : OracleProtocolSpec) :
    ViewTranscript (FreeM.append a fun _ => b) ≃ ViewTranscript a × ViewTranscript b where
  toFun tr := let sp := Generic.Transcript.split a (fun _ => b) tr; (sp.1, sp.2)
  invFun z := Generic.Transcript.append a (fun _ => b) z.1 z.2
  left_inv := Generic.Transcript.append_split a (fun _ => b)
  right_inv := by rintro ⟨u, v⟩; simp

private theorem view_join (b : OracleProtocolSpec) : (a : OracleProtocolSpec) →
    (x : OracleTranscript a) → (y : OracleTranscript b) →
    toView _ ((splitAt a b).symm (x, y)) =
      (splitView a b).symm (toView a x, toView b y)
  | .pure _, ⟨⟩, _ => rfl
  | .liftBind (.message _) next, ⟨v, tr⟩, y =>
    congrArg (Sigma.mk v) (view_join b (next v) tr y)
  | .liftBind (.challenge _) next, ⟨v, tr⟩, y =>
    congrArg (Sigma.mk v) (view_join b (next ⟨⟩) tr y)
  | .liftBind (.oracle _ _) next, ⟨_, tr⟩, y =>
    congrArg (Sigma.mk ()) (view_join b (next ⟨⟩) tr y)

private theorem view_split (a b : OracleProtocolSpec)
    (tr : OracleTranscript (FreeM.append a fun _ => b)) :
    splitView a b (toView _ tr) =
      (toView a (splitAt a b tr).1, toView b (splitAt a b tr).2) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAt a b).symm.surjective tr
  rw [view_join, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Pair adjacent position and seed draws on a public view, retaining the oracle marker. -/
def viewLevel (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (c' s t : ℕ)
    (v : ViewTranscript (levelSpec (acfy24LevelSpec (c' := c') D D' s t))) :
    ViewTranscript (pairedSpec F k n k' c' n' s t) :=
  let a := foldLoopSpec (Round F n (k' + c')) k
  let sp := splitView a (eagerTail F k' n' n s t) v
  let r := sp.2
  (splitView a (pairedTail F k' n' n s t)).symm
    (sp.1, ⟨r.1, r.2.1, r.2.2.1, (r.2.2.2.1, r.2.2.2.2.1), ⟨⟩⟩)

private theorem view_level (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (c' s t : ℕ)
    (tr : OracleTranscript (levelSpec (acfy24LevelSpec (c' := c') D D' s t))) :
    toView _ (levelEquiv D D' c' s t tr) = viewLevel D D' c' s t (toView _ tr) := by
  let a := foldLoopSpec (Round F n (k' + c')) k
  let b := eagerTail F k' n' n s t
  let sp := splitAt a b tr
  refine (view_join (pairedTail F k' n' n s t) a sp.1 (pairDraw F k' n' n s t sp.2)).trans ?_
  dsimp only [viewLevel]
  erw [view_split a b tr]
  rfl

/-- The public moves of all levels and the closing stage, before grouping draws. -/
abbrev ViewParts (P : ACFY24Params F k c n) :=
  ViewTranscript (whirLevelsSpec (acfy24WhirSpec P).levels) ×
    ViewTranscript (closeSpec (acfy24WhirSpec P).close)

/-- Regroup public draws in order, keeping the closing moves unchanged. The map is a bijection
(`pairViews_bijective`). -/
def pairViews : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    ViewParts P → ViewTranscript (deferredSpec P)
  | _, _, _, .close _ _ _ _, v => v.2
  | k, _, n, @ACFY24Params.level _ _ _ k' c' _ n' D p rest, v =>
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let sp := splitView (levelSpec L) (whirLevelsSpec (acfy24WhirSpec rest).levels) v.1
    (splitView (pairedSpec F k n k' c' n' p.ood p.queries) (deferredSpec rest)).symm
      (viewLevel D rest.domain c' p.ood p.queries sp.1, pairViews rest (sp.2, v.2))

private theorem view_parts (P : ACFY24Params F k c n) (tr : Parts P) :
    toView _ (partsEquiv P tr) = pairViews P (toView _ tr.1, toView _ tr.2) := by
  induction P with
  | close => rfl
  | @level k k' c' n n' D p rest ih =>
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let R := whirLevelsSpec (acfy24WhirSpec rest).levels
    let sp := splitAt (levelSpec L) R tr.1
    refine (view_join (deferredSpec rest) (pairedSpec F k n k' c' n' p.ood p.queries)
      (levelEquiv D rest.domain c' p.ood p.queries sp.1)
      (partsEquiv rest (sp.2, tr.2))).trans ?_
    rw [view_level, ih, pairViews]
    dsimp only
    erw [view_split (levelSpec L) R tr.1]
    rfl

/-- The deferred public transcript depends only on the eager public transcript. Even for
arbitrary prover messages, regrouping the draws reveals no oracle contents. -/
theorem deferredWhir_toView (P : ACFY24Params F k c n)
    (tr : OracleTranscript (whirSpec (acfy24WhirSpec P))) :
    toView _ (transcriptEquiv P tr) = pairViews P
      (splitView (whirLevelsSpec (acfy24WhirSpec P).levels) (closeSpec (acfy24WhirSpec P).close)
        (toView _ tr)) := by
  erw [view_split]
  exact view_parts P _

/-! ## The view correspondence is a bijection -/

/-- Group the position and seed draws of a public view. The commitment marker and the
out-of-domain moves stay. -/
def pairDrawView (F : Type) (k' n' n s t : ℕ) :
    ViewTranscript (eagerTail F k' n' n s t) ≃ ViewTranscript (pairedTail F k' n' n s t) where
  toFun r := ⟨r.1, r.2.1, r.2.2.1, (r.2.2.2.1, r.2.2.2.2.1), ⟨⟩⟩
  invFun r := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1.1, r.2.2.2.1.2, ⟨⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `viewLevel` with its inverse, which splits the paired draw again. -/
def viewLevelEquiv (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (c' s t : ℕ) :
    ViewTranscript (levelSpec (acfy24LevelSpec (c' := c') D D' s t)) ≃
      ViewTranscript (pairedSpec F k n k' c' n' s t) :=
  let a := foldLoopSpec (Round F n (k' + c')) k
  (splitView a (eagerTail F k' n' n s t)).trans <|
    (Equiv.prodCongr (Equiv.refl _) (pairDrawView F k' n' n s t)).trans
      (splitView a (pairedTail F k' n' n s t)).symm

/-- `pairViews` with its inverse, which splits every paired draw again. -/
def pairViewsEquiv : {k c n : ℕ} → (P : ACFY24Params F k c n) →
    ViewParts P ≃ ViewTranscript (deferredSpec P)
  | _, _, _, .close _ _ _ _ =>
    { toFun := fun v => v.2
      invFun := fun v => (⟨⟩, v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | _, _, _, @ACFY24Params.level _ _ _ _ c' _ _ D p rest =>
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let head := splitView (levelSpec L) (whirLevelsSpec (acfy24WhirSpec rest).levels)
    (Equiv.prodCongr head (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
      (Equiv.prodCongr (viewLevelEquiv D rest.domain c' p.ood p.queries)
        (pairViewsEquiv rest)).trans (splitView _ (deferredSpec rest)).symm

/-- The equivalence `pairViewsEquiv` acts as `pairViews`. -/
theorem pairViewsEquiv_apply (P : ACFY24Params F k c n) :
    ∀ v, pairViewsEquiv P v = pairViews P v := by
  induction P with
  | close => intro _; rfl
  | @level k k' c' n n' D p rest ih =>
    intro v
    let L := acfy24LevelSpec (c' := c') D rest.domain p.ood p.queries
    let sp := splitView (levelSpec L) (whirLevelsSpec (acfy24WhirSpec rest).levels) v.1
    exact congrArg (fun z => (splitView (pairedSpec F k n k' c' n' p.ood p.queries)
      (deferredSpec rest)).symm (viewLevel D rest.domain c' p.ood p.queries sp.1, z))
      (ih (sp.2, v.2))

/-- **Pairing the draws of public views is a bijection.** Every public view of the paired
schedule comes from exactly one public view of the eager schedule. -/
theorem pairViews_bijective (P : ACFY24Params F k c n) : Function.Bijective (pairViews P) := by
  have h : ⇑(pairViewsEquiv P) = pairViews P := funext (pairViewsEquiv_apply P)
  rw [← h]
  exact (pairViewsEquiv P).bijective

/-! ## Perfect completeness of the paired schedule -/

section Completeness

open OracleComp

omit [Fintype F] [DecidableEq F] in
private theorem cast_weight {p q : ℕ} (h : p = q) (u v : LinearClaim F p)
    (hw : u.weight = v.weight) : (u.cast h).weight = (v.cast h).weight := by
  subst h
  exact hw

private theorem round_weight (j : ℕ) (pre : (Round F n c).PreChal) (ch : (Round F n c).Chal)
    (msg : (Round F n c).Msg) (u v : LinearClaim F (j + c + 1)) (h : u.weight = v.weight) :
    ((Round F n c).updateClaim pre ch msg u).weight =
      ((Round F n c).updateClaim pre ch msg v).weight := by
  simp only [Round, FoldingRound.scalar, h]

omit [Fintype F] [DecidableEq F] in
private theorem initial_weight {ι : Type} {C : EvaluableCode F c ι} (S : CloseSpec F k C)
    {u v : LinearClaim F (k + c)} (h : u.weight = v.weight) :
    (S.initial u).weight = (S.initial v).weight := by
  unfold CloseSpec.initial
  split
  · exact cast_weight _ u v h
  · simp only [h]

omit [Fintype F] [DecidableEq F] in
/-- An honest round of the pending folds accepts. It updates every claim with the message of the
claim at `x`. -/
private theorem pendingRound_outcome {Input ι : Type} (R : FoldingRound F ι c) (x : Input)
    (i : ℕ) (f : Input → FoldStmt R (i + 1 + c)) (o : B.Data) (m : Msg F (i + 1 + c)) :
    ∀ obs ∈ support (jointRun (pendingRound (B := B) R x i) f o m),
      obs.2.2 = some obs.2.1.1 ∧ ∃ pre ch, obs.2.1 =
        ((fun a => ⟨R.updateClaim pre ch (R.honestMsg pre
            ((f x).claim.cast (Nat.add_right_comm i 1 c)).weight
            (castMsg (Nat.add_right_comm i 1 c) m))
            ((f a).claim.cast (Nat.add_right_comm i 1 c)), (f a).history ++ [(pre, ch)]⟩, o),
          R.foldMessage pre ch (castMsg (Nat.add_right_comm i 1 c) m)) := by
  intro obs hobs
  simp only [jointRun, pendingRound, withInputOracles, jointRunAux_challenge, jointRunAux_send,
    jointRunAux_proverUpdate, liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure,
    mem_support_bind_iff, support_simulateQ_liftChalChallenge,
    support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
  obtain ⟨pre, -, _, ⟨_, ⟨ch, -, rfl⟩, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, pre, ch, rfl⟩

/-- The invariant of the pending folds with `i` rounds left. The claim at `a` holds and has the
weight of the claim at `x`, and the remaining rounds fold the message as the full history folds an
original message `m₀`. -/
private def PendingInv {Input ι : Type} (R : FoldingRound F ι c) (x a : Input) (K : ℕ)
    (inv : B.Data → Msg F (K + c) → Prop) (i : ℕ) :
    Set (((Input → FoldStmt R (i + c)) × B.Data) × Msg F (i + c)) :=
  {y | (y.1.1 a).claim.Holds y.2 ∧ (y.1.1 x).claim.weight = (y.1.1 a).claim.weight ∧
    (y.1.1 a).history.length + i = K ∧ ∃ m₀, inv y.1.2 m₀ ∧
      ∀ rest, R.foldMsgs ((y.1.1 a).history ++ rest) m₀ = R.foldMsgs rest y.2}

omit [Fintype F] [DecidableEq F] in
/-- The pending folds keep a true claim at `a` when the prover forms its messages from the claim
at `x` of the same weight. The round updates must preserve equal weights. -/
private theorem pendingFolds_complete {Input ι : Type} (R : FoldingRound F ι c)
    (hC : ∀ (j : ℕ) (pre : R.PreChal) (ch : R.Chal) (cl : LinearClaim F (j + c + 1))
      (m : Msg F (j + c + 1)), cl.Holds m →
        (R.updateClaim pre ch (R.honestMsg pre cl.weight m) cl).Holds (R.foldMessage pre ch m))
    (hW : ∀ (j : ℕ) (pre : R.PreChal) (ch : R.Chal) (msg : R.Msg)
      (u v : LinearClaim F (j + c + 1)), u.weight = v.weight →
        (R.updateClaim pre ch msg u).weight = (R.updateClaim pre ch msg v).weight)
    (x a : Input) (K : ℕ) (inv : B.Data → Msg F (K + c) → Prop) (i : ℕ) :
    PerfectlyComplete (pendingFolds (B := B) R x i) (PendingInv R x a K inv i)
      {y | (y.1.1 a).claim.Holds y.2 ∧ (y.1.1 x).claim.weight = (y.1.1 a).claim.weight ∧
        (y.1.1 a).history.length = K ∧
        ∃ m₀, inv y.1.2 m₀ ∧ y.2 = R.foldMsgs (y.1.1 a).history m₀} := by
  induction i with
  | zero =>
    rintro ⟨f, o⟩ m ⟨hcl, hw, hlen, m₀, hi, hfold⟩ obs hobs
    -- The spec `foldLoopSpec R 0` unfolds to `.done` only at default transparency.
    simp only [jointRun, pendingFolds, withInputOracles] at hobs
    erw [jointRunAux_proverUpdate] at hobs
    simp only [liftUnif_pure, pure_bind] at hobs
    erw [jointRunAux_finish, mem_support_pure_iff] at hobs
    subst obs
    refine ⟨rfl, (LinearClaim.holds_cast (Nat.zero_add c) _ m).mpr hcl,
      cast_weight _ _ _ hw, hlen, m₀, hi, ?_⟩
    have heq := hfold []
    rw [List.append_nil, FoldingRound.foldMsgs] at heq
    exact heq.symm
  | succ i ih =>
    refine PerfectlyComplete.bind (s₁ := pendingRound R x i) (s₂ := pendingFolds R x i) ?_ ih
    rintro ⟨f, o⟩ m ⟨hcl, hw, hlen, m₀, hi, hfold⟩ obs hobs
    obtain ⟨hok, pre, ch, hout⟩ := pendingRound_outcome (B := B) R x i f o m obs hobs
    have hwc := cast_weight (Nat.add_right_comm i 1 c) _ _ hw
    refine ⟨hok, ?_⟩
    rw [hout]
    refine ⟨?_, hW i pre ch _ _ _ hwc, ?_, m₀, hi, ?_⟩
    · have h := hC i pre ch _ _
        ((LinearClaim.holds_cast (Nat.add_right_comm i 1 c) _ m).mpr hcl)
      rw [← hwc] at h
      exact h
    · change ((f a).history ++ [(pre, ch)]).length + i = K
      change (f a).history.length + (i + 1) = K at hlen
      rw [List.length_append, List.length_singleton]
      omega
    · intro rest
      change R.foldMsgs (((f a).history ++ [(pre, ch)]) ++ rest) m₀ = _
      rw [List.append_assoc, hfold]
      rfl

omit [Fintype F] [DecidableEq F] in
/-- An out-of-domain block on no pending claims adds `s` true claims per answer index. -/
private theorem oodBlock_counted {b : ℕ} {Chal Idx : Type} (P : OutOfDomainSample F b Chal Idx)
    (s : ℕ) (idx : List Idx) (inv : B.Data → Msg F b → Prop) :
    PerfectlyComplete (oodBlock (B := B) P s idx) {x | x.1.1 = [] ∧ inv x.1.2 x.2}
      {x | AllHold x.1.1 x.2 ∧ x.1.1.length = s * idx.length ∧ inv x.1.2 x.2} := by
  rintro ⟨cls, o⟩ w ⟨hcls, hi⟩ obs hobs
  dsimp only at hcls hi
  subst hcls
  obtain ⟨hok, hhold, -⟩ := oodBlock_perfectlyComplete (B := B) P s idx (fun _ _ => True)
    ([], o) w ⟨by simp [AllHold], trivial⟩ obs hobs
  simp only [jointRun, oodBlock, withInputOracles, jointRunAux_challenge, jointRunAux_send,
    liftUnif_pure, pure_bind, jointRunAux_finish, simulateQ_pure, mem_support_bind_iff,
    mem_support_pure_iff] at hobs
  obtain ⟨z, -, rfl⟩ := hobs
  refine ⟨hok, hhold, ?_, hi⟩
  simp [oodBlockClaims, oodClaims, List.sum_replicate]

/-- An honest level of the paired schedule records the folds, the samples and the draw. The
actual claim `a` holds on the folded message, and the folds give the preview claim `cl` the
weight of the folded actual claim. -/
private theorem pairedLevel_complete (D : SmoothCosetFftDomain (k + n) F)
    (D' : SmoothCosetFftDomain (k' + n') F) (s t : ℕ) (cl a : LinearClaim F (k + (k' + c')))
    (o : B.Data) (m : Msg F (k + (k' + c'))) (hw : cl.weight = a.weight) (ha : a.Holds m) :
    PerfectlyComplete (pairedLevel (B := B) (k := k) (n := n) (c' := c') D' s t)
      {x | x = ((cl, o), m)}
      {y | y.1.2.1 = o ∧ (y.1.1.folds a).claim.Holds y.2 ∧
        (y.1.1.folds cl).claim.weight = (y.1.1.folds a).claim.weight ∧
        (y.1.1.folds a).history.length = k ∧
        y.2 = (Round F n (k' + c')).foldMsgs (y.1.1.folds a).history m ∧
        AllHold y.1.1.samples y.2 ∧ y.1.1.samples.length = s ∧
        y.1.2.2 = (foldedCode D' c').interleavedWord k' y.2} := by
  rintro ⟨cl', o'⟩ m' h
  cases h
  refine PerfectlyComplete.bind_at (pendingFolds_complete (B := B) (Round F n (k' + c'))
    (fun j => (FoldingRound.scalar_complete (foldedEncoding D (k' + c')) j).claim) round_weight
    cl a k (fun d m₀ => d = o ∧ m₀ = m) k) (x := fun b => ⟨b, []⟩)
    ⟨ha, hw, Nat.zero_add k, m, ⟨rfl, rfl⟩, fun _ => rfl⟩ ?_
  rintro fs d v ⟨hfa, hfw, hlen, m₀, ⟨hd, hm₀⟩, hv⟩
  dsimp only at hd hm₀
  subst d m₀
  refine PerfectlyComplete.bind_at (commit_perfectlyComplete (B := B) (foldedCode D' c') k'
    (fun y d w => y = fs ∧ d = o ∧ w = v)) ⟨rfl, rfl, rfl⟩ ?_
  rintro y ⟨d, wd⟩ w ⟨⟨hy, hd, hw'⟩, hwd⟩
  dsimp only at hy hd hw' hwd
  subst y d w
  refine PerfectlyComplete.bind_at (oodBlock_counted (B := B.sum (Word F n' k'))
    (OutOfDomainSample.powMultilinear (D' : Fin (2 ^ (k' + n')) ↪ F) (k' + c')) s [()]
    (fun d w => d = (o, wd) ∧ w = v)) (x := []) ⟨rfl, rfl, rfl⟩ ?_
  rintro samples d w ⟨hsh, hsl, hd, hw'⟩
  dsimp only at hd hw'
  subst d w
  intro obs hobs
  simp only [jointRun, withInputOracles, jointRunAux_challenge, jointRunAux_finish,
    simulateQ_pure, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨draw, -, rfl⟩ := hobs
  exact ⟨rfl, rfl, hfa, hfw, hlen, hv, hsh, hsl.trans (Nat.mul_one s), hwd⟩

/-- The checks, weight and truth of the batched claim of a level, given the read word. -/
private theorem result_honest (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (cl a : LinearClaim F (k + c)) (w : (Word F n k).Data) (m' : Msg F c)
    (hcons : (Round F n c).Consistent (fun y => foldedDomain D y) (foldedCode D c)
      (p.folds a).history w m')
    (hfa : (p.folds a).claim.Holds m')
    (hfw : (p.folds cl).claim.weight = (p.folds a).claim.weight)
    (hlen : (p.folds a).history.length = k) (hsh : AllHold p.samples m')
    (hsl : p.samples.length = s) :
    (result p D a w).1.all VerifierCheck.holds = true ∧
      (result p D a w).2.weight = (p.preview D cl).weight ∧ (result p D a w).2.Holds m' := by
  obtain ⟨vals, hv⟩ : ∃ vals, vals = (p.state a).positions.map ((foldedCode D c).enc m') :=
    ⟨_, rfl⟩
  have hvals : readValues (fun y => foldedDomain D y) (p.state a)
      (fun i => w ((p.state a).positions.get i)) = vals := by
    rw [hv, ← List.ofFn_getElem_eq_map]
    unfold readValues
    congr 1
    funext i
    exact hcons _
  have hvl : vals.length = t := by
    rw [hv, List.length_map]
    exact List.length_ofFn
  have hclaims : AllHold (p.claims D a vals) m' := by
    change AllHold (([(p.folds a).claim] ++ p.samples) ++
      readClaims (foldedCode D c) (p.state a) vals) m'
    refine (allHold_append _ _ _).mpr ⟨(allHold_append _ _ _).mpr ⟨?_, hsh⟩, ?_⟩
    · simpa [AllHold] using hfa
    · rw [hv]
      unfold readClaims
      rw [← List.map_prod_left_eq_zip, List.map_map]
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      rfl
  have harity : (p.claims D a vals).length = 1 + s + t := by
    simp only [Plan.claims, Plan.state, readClaims, List.length_append, List.length_map,
      List.length_zip, List.length_ofFn, List.length_singleton, hsl, hvl, min_self]
  have hweight : (batch s t p.seed (p.claims D a vals)).weight = (p.preview D cl).weight := by
    rw [p.preview_weight D cl vals (by rw [hvl]; exact List.length_ofFn.symm)]
    apply batch_weight
    change (((p.folds a).claim :: p.samples) ++
        readClaims (foldedCode D c) (p.state cl) vals).map LinearClaim.weight =
      (((p.folds cl).claim :: p.samples) ++
        readClaims (foldedCode D c) (p.state cl) vals).map LinearClaim.weight
    rw [List.map_append, List.map_append, List.map_cons, List.map_cons, hfw]
  dsimp only [result]
  rw [hvals]
  refine ⟨?_, hweight, hclaims.combine_nth _⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlen, harity⟩

/-- The delayed checks of an honest level pass. The batched claim holds on the folded message and
has the weight of the prover's preview. -/
private theorem resolve_honest (p : Plan F k n c s t) (D : SmoothCosetFftDomain (k + n) F)
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c)))
    (cl : LinearClaim F (k + c)) (o : B.Data) (m : Msg F (k + c)) (m' : Msg F c)
    (hchk : (VerifierComp.eval (c := .base B) o pending).1.all VerifierCheck.holds = true)
    (hword : M.f o = (foldedCode D c).interleavedWord k m)
    (hfa : (p.folds (VerifierComp.eval (c := .base B) o pending).2).claim.Holds m')
    (hfw : (p.folds cl).claim.weight =
      (p.folds (VerifierComp.eval (c := .base B) o pending).2).claim.weight)
    (hlen : (p.folds (VerifierComp.eval (c := .base B) o pending).2).history.length = k)
    (hm' : m' = (Round F n c).foldMsgs
      (p.folds (VerifierComp.eval (c := .base B) o pending).2).history m)
    (hsh : AllHold p.samples m') (hsl : p.samples.length = s) :
    (VerifierComp.eval (c := .base B) o (p.resolve D M pending)).1.all
        VerifierCheck.holds = true ∧
      (VerifierComp.eval (c := .base B) o (p.resolve D M pending)).2.weight =
        (p.preview D cl).weight ∧
      (VerifierComp.eval (c := .base B) o (p.resolve D M pending)).2.Holds m' := by
  have hcons : (Round F n c).Consistent (fun y => foldedDomain D y) (foldedCode D c)
      (p.folds (VerifierComp.eval (c := .base B) o pending).2).history (M.f o) m' := by
    rw [hword, hm']
    exact FoldingRound.consistent_interleavedWord (Round F n c) (foldedEncoding D c)
      (FoldingRound.scalar_complete _) _ k (2 ^ c) hlen le_rfl m (rowsSupportLT_two_pow k m)
  obtain ⟨h1, h2, h3⟩ := result_honest p D cl _ (M.f o) m' hcons hfa hfw hlen hsh hsl
  rw [eval_resolve]
  exact ⟨by simp only [logBefore, List.all_append, hchk, h1, Bool.and_self], h2, h3⟩

private theorem closeLow_complete (D : SmoothCosetFftDomain (k + n) F) (t : ℕ)
    (cl : LinearClaim F c) (f : (Word F n k).Data) (m : Msg F c) (hm : cl.Holds m) :
    PerfectlyComplete (closeLow (acfy24CloseSpec (c := c) D t)) {x | x = (((cl, m), f), m)}
      {x | x.1.1.1.Holds x.1.1.2 ∧ x.1.1.2 = x.2} := by
  rintro ⟨s, o⟩ w h obs hobs
  cases h
  simp only [jointRun, closeLow, withInputOracles, jointRunAux_proverUpdate,
    liftUnif_pure, pure_bind, jointRunAux_finish, mem_support_pure_iff] at hobs
  subst obs
  exact ⟨rfl, ((acfy24CloseSpec (c := c) D t).correct_iff _ _).mpr hm, rfl⟩

/-- The reads and checks of the closing stage accept a consistent word and a true folded claim. -/
private theorem finishClose_complete (D : SmoothCosetFftDomain (k + n) F) (t : ℕ)
    (pos : Fin t → Fin (2 ^ n)) (fs : FoldStmt (Round F n c) c) (w : (Word F n k).Data)
    (m : Msg F c) (hcl : fs.claim.Holds m) (hlen : fs.history.length = k)
    (hcons : (Round F n c).Consistent (fun y => foldedDomain D y) (foldedCode D c)
      fs.history w m) :
    ∀ obs ∈ support ((finishClose D t m pos fs).jointRunAux m w true),
      obs.2.2 = some obs.2.1.1 ∧
        obs.2.1 ∈ (closeHonestOut (ι := Fin (2 ^ n)) (k := k) (n := c)) := by
  have hre : (acfy24CloseSpec (c := c) D t).rejoin m = m := by
    funext i
    exact dite_eq_left i.isLt
  refine PerfectlyComplete.bind_at (readColumns_counted (Round F n c) (fun y => foldedDomain D y)
    (foldedCode D c) k (OracleMap.id _) ⟨fs.history, List.ofFn pos, none, []⟩ w m)
    ⟨rfl, hlen, hcons, by simp [AllHold], by simp⟩ ?_
  rintro rs d v ⟨hcls, -, hd, hv⟩
  dsimp only at hd hv
  subst d v
  refine PerfectlyComplete.bind_at (finalCheck_perfectlyComplete (B := Word F n k) (W := Msg F c)
    (fun y _ v => y = m ∧ v = m)) (x := (rs.claims, (acfy24CloseSpec (c := c) D t).rejoin m))
    ⟨by rw [hre]; exact hcls, hre, rfl⟩ ?_
  rintro msg d v ⟨hm, hv⟩
  dsimp only at hm hv
  subst msg v
  refine PerfectlyComplete.bind_at (closeLow_complete D t fs.claim d m hcl) rfl ?_
  exact fun y d' v hy => closeEnd_perfectlyComplete (O := Word F n k)
    (acfy24CloseSpec (c := c) D t).terminalMode (acfy24CloseSpec (c := c) D t).tailMode
    (y, d') v hy

/-- The input of the remaining stages: the delayed checks pass, the actual claim has the weight
of the preview and holds on the message, and the selected word is the honest word. -/
private def PendingRel (D : SmoothCosetFftDomain (k + n) F) (M : OracleMap B (Word F n k))
    (pending : VerifierComp (.base B) (LinearClaim F (k + c))) :
    Set ((LinearClaim F (k + c) × B.Data) × Msg F (k + c)) :=
  {x | (VerifierComp.eval (c := .base B) x.1.2 pending).1.all VerifierCheck.holds = true ∧
    (VerifierComp.eval (c := .base B) x.1.2 pending).2.weight = x.1.1.weight ∧
    (VerifierComp.eval (c := .base B) x.1.2 pending).2.Holds x.2 ∧
    M.f x.1.2 = (foldedCode D c).interleavedWord k x.2}

private theorem deferredClose_complete (D : SmoothCosetFftDomain (k + n) F) (t : ℕ)
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c))) :
    PerfectlyComplete (deferredClose D t M pending) (PendingRel D M pending) closeHonestOut := by
  rintro ⟨cl, o⟩ m ⟨hchk, hwt, hhold, hword⟩
  dsimp only at hchk hwt hhold hword
  refine PerfectlyComplete.bind_at (pendingFolds_complete (B := B) (Round F n c)
    (fun j => (FoldingRound.scalar_complete (foldedEncoding D c) j).claim) round_weight cl
    (VerifierComp.eval (c := .base B) o pending).2 k (fun d m₀ => d = o ∧ m₀ = m) k)
    (x := fun b => ⟨(acfy24CloseSpec (c := c) D t).initial b, []⟩)
    ⟨((acfy24CloseSpec (c := c) D t).initial_iff _ m).mpr hhold,
      initial_weight (acfy24CloseSpec (c := c) D t) hwt.symm, Nat.zero_add k, m, ⟨rfl, rfl⟩,
      fun _ => rfl⟩ ?_
  rintro fs d v ⟨hfa, hfw, hlen, m₀, ⟨hd, hm₀⟩, hv⟩
  dsimp only at hfa hfw hlen hd hm₀ hv
  subst d m₀ v
  have hcons : (Round F n c).Consistent (fun y => foldedDomain D y) (foldedCode D c)
      (fs (VerifierComp.eval (c := .base B) o pending).2).history (M.f o)
      ((Round F n c).foldMsgs (fs (VerifierComp.eval (c := .base B) o pending).2).history m) := by
    rw [hword]
    exact FoldingRound.consistent_interleavedWord (Round F n c) (foldedEncoding D c)
      (FoldingRound.scalar_complete _) _ k (2 ^ c) hlen le_rfl m (rowsSupportLT_two_pow k m)
  intro obs hobs
  simp only [jointRun, jointRunAux_send, jointRunAux_challenge, jointRunAux_verifierRun,
    jointRunAux_mapBundle, hchk, Bool.and_self, liftUnif_pure, pure_bind, mem_support_bind_iff,
    support_simulateQ_liftChalMessage, support_simulateQ_liftChalChallenge,
    mem_support_pure_iff] at hobs
  obtain ⟨res, ⟨pos, -, res', hres', rfl⟩, rfl⟩ := hobs
  exact finishClose_complete D t pos _ (M.f o) _ hfa hlen hcons res' hres'

private theorem deferredFrom_complete (P : ACFY24Params F k c n) {B : OracleBundle}
    (M : OracleMap B (Word F n k)) (pending : VerifierComp (.base B) (LinearClaim F (k + c))) :
    PerfectlyComplete (deferredFrom P M pending) (PendingRel P.domain M pending)
      closeHonestOut := by
  induction P generalizing B with
  | close D t _ _ => exact deferredClose_complete D t M pending
  | @level k k' c' n n' D p rest ih =>
    rw [deferredFrom]
    rintro ⟨cl, o⟩ m ⟨hchk, hwt, hhold, hword⟩
    dsimp only at hchk hwt hhold hword
    refine PerfectlyComplete.bind_at
      (pairedLevel_complete (B := B) (c' := c') D rest.domain p.ood p.queries
        cl _ o m hwt.symm hhold) rfl ?_
    rintro plan ⟨o', w⟩ m' ⟨ho', hfa, hfw, hlen, hm', hsh, hsl, hw'⟩
    dsimp only at ho' hw'
    subst o' w
    have hr := resolve_honest plan D M pending cl o m m' hchk hword hfa hfw hlen hm' hsh hsl
    exact ih (OracleMap.snd B (Word F n' k'))
      ((plan.resolve D M pending).mapBundle (OracleMap.fst B (Word F n' k')))
      (plan.preview D cl, (o, _)) m'
      ⟨by rw [VerifierComp.eval_mapBundle]; exact hr.1,
        by rw [VerifierComp.eval_mapBundle]; exact hr.2.1,
        by rw [VerifierComp.eval_mapBundle]; exact hr.2.2, rfl⟩

/-- **Perfect completeness of the paired schedule.** An honest prover whose message satisfies the
claim and whose oracle is the interleaved word of the message passes every check of
`deferredWhir`, including the reads after the last draw. The terminal claim holds on the final
message. The prover forms each batched claim from the weights alone (`Plan.preview_weight`). -/
theorem deferredWhir_perfectlyComplete (P : ACFY24Params F k c n) :
    Choreo.PerfectlyComplete (deferredWhir P) (honestRel (foldedCode P.domain c) k (2 ^ c))
      closeHonestOut := by
  rintro ⟨cl, o⟩ m ⟨hcl, -, hword⟩
  exact deferredFrom_complete P (B := Word F n k) (OracleMap.id _) (pure cl) (cl, o) m
    ⟨rfl, rfl, hcl, hword⟩

end Completeness

end Whir.ACFY24
