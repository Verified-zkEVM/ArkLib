/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Legacy.Protocol
public import ArkLib.Interactive.Reduction
public import ArkLib.Interactive.Security.RoundByRound.Prefix
public import ArkLib.OracleReduction.Basic

/-!
# Legacy provers as focal strategies

A legacy prover keeps a private state between rounds. This file turns it into a focal strategy on
the plain tree of its protocol, slot for slot:

* at a message round, the node slot runs `sendMessage` and returns the message and next state;
* at a challenge round, the node slot runs `receiveChallenge`, whose effect does not see the
  challenge and returns a continuation from the challenge to the next state;
* the leaf action runs `output`.

The file also indexes the challenge nodes of the tree by the legacy challenge indices, and builds
the public-coin sampler whose draws come from a source of legacy challenges, such as the legacy
challenge oracle `[pSpec.Challenge]ₒ`. Each prefix of the tree decodes to a round and a legacy
transcript prefix. The non-adaptive experiment orders its slots as coins, world and challenges.
The verifier's oracle embedding routes its requests to the world slot.
-/

@[expose] public section

namespace Interactive.Legacy
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n}

/-- A receiver node of the plain tree is a challenge round. -/
theorem dir_eq_of_owner : {d : Direction} → {T : Type} →
    owner plainRoles (plainPos d T) = .receiver → d = .V_to_P
  | .P_to_V, _, h => nomatch h
  | .V_to_P, _, _ => rfl

/-- A sender node of the plain tree is a message round. -/
theorem dir_eq_of_owner_sender : {d : Direction} → {T : Type} →
    owner plainRoles (plainPos d T) = .sender → d = .P_to_V
  | .P_to_V, _, _ => rfl
  | .V_to_P, _, h => nomatch h

/-! ### Layouts and legacy challenge indices -/

/-- A legacy protocol laid out as a chain of interaction-layer nodes, one per round: round `j`
is the node `pos j`, its runtime moves are the legacy payloads of the round, and it belongs to
the receiver exactly when the round is a challenge round. `plainLayout` and `oracleLayout` are the
two instances. -/
structure Layout (pSpec : _root_.ProtocolSpec n) where
  /-- The node polynomial. -/
  P : PFunctor.{1, 0}
  /-- The ownership lens. -/
  l : PFunctor.Lens P rolePoly0
  /-- The node of each round. -/
  pos : Fin n → P.A
  /-- A round's runtime moves are its legacy payloads. -/
  move : (j : Fin n) → Move l (pos j) ≃ pSpec.«Type» j
  /-- A round's node belongs to the receiver exactly at challenge rounds. -/
  owner_iff : ∀ j, owner l (pos j) = .receiver ↔ pSpec.dir j = .V_to_P

namespace Layout

variable (L : Layout pSpec)

/-- The tree of rounds `k, …, n - 1`. -/
abbrev tree (k m : ℕ) (h : k + m = n) : FreeM L.P Unit := chain L.pos k m h

/-- The tree of the whole protocol. -/
abbrev protocol : FreeM L.P Unit := L.tree 0 n (Nat.zero_add n)

/-- Read the legacy full transcript off a completed run. -/
abbrev decode (tr : Generic.Transcript L.l L.protocol) : FullTranscript pSpec :=
  chainEquiv L.l L.pos L.move tr

/-- A sender node is a message round. -/
theorem dir_eq_of_sender {j : Fin n} (h : owner L.l (L.pos j) = .sender) :
    pSpec.dir j = .P_to_V := by
  cases hd : pSpec.dir j
  · rfl
  · exact absurd ((L.owner_iff j).mpr hd) (by rw [h]; exact nofun)

/-- A message round's node belongs to the sender. -/
theorem owner_eq_sender {j : Fin n} (h : pSpec.dir j = .P_to_V) :
    owner L.l (L.pos j) = .sender := by
  cases ho : owner L.l (L.pos j)
  · rfl
  · rw [(L.owner_iff j).mp ho] at h
    cases h

/-- The legacy challenge index of a challenge node in the tree from round `k`. -/
def challengeRound : (k m : ℕ) → (h : k + m = n) →
    ChallengeNode L.l (L.tree k m h) → pSpec.ChallengeIdx
  | _, 0, _, c => c.val.elim
  | k, _ + 1, _, ⟨.inl _, hc⟩ => ⟨⟨k, by omega⟩, (L.owner_iff _).mp hc⟩
  | k, m + 1, _, ⟨.inr ⟨_, c⟩, hc⟩ => challengeRound (k + 1) m _ ⟨c, hc⟩

/-- The move at a challenge node is the legacy challenge of its round. -/
def challengeMove : (k m : ℕ) → (h : k + m = n) → (c : ChallengeNode L.l (L.tree k m h)) →
    challengeSpec L.l (L.tree k m h) c ≃ pSpec.Challenge (L.challengeRound k m h c)
  | _, 0, _, c => c.val.elim
  | _, _ + 1, _, ⟨.inl _, _⟩ => L.move _
  | k, m + 1, _, ⟨.inr ⟨_, c⟩, hc⟩ => challengeMove (k + 1) m _ ⟨c, hc⟩

/-- Draw at a challenge node from a source of legacy challenges, indexed by legacy round. -/
def draw {M : Type → Type} [Functor M]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) (k m : ℕ) (h : k + m = n)
    (c : ChallengeNode L.l (L.tree k m h)) : M (challengeSpec L.l (L.tree k m h) c) :=
  (L.challengeMove k m h c).symm <$> src (L.challengeRound k m h c)

end Layout

/-- The plain tree as a layout. -/
abbrev plainLayout (pSpec : _root_.ProtocolSpec n) : Layout pSpec where
  P := PlainPoly
  l := plainRoles
  pos := plainRound pSpec
  move _ := plainMoveEquiv _ _
  owner_iff j := ⟨dir_eq_of_owner, fun h => by simp [plainRound, h]⟩

/-- The legacy challenge index of a challenge node in the tree from round `k`. -/
abbrev challengeRound : (k m : ℕ) → (h : k + m = n) →
    ChallengeNode plainRoles (suffix pSpec k m h) → pSpec.ChallengeIdx :=
  (plainLayout pSpec).challengeRound

/-- The move at a challenge node is the legacy challenge of its round. -/
abbrev challengeMove : (k m : ℕ) → (h : k + m = n) →
    (c : ChallengeNode plainRoles (suffix pSpec k m h)) →
    challengeSpec plainRoles (suffix pSpec k m h) c ≃
      pSpec.Challenge (challengeRound k m h c) :=
  (plainLayout pSpec).challengeMove

/-- Draw at a challenge node from a source of legacy challenges, indexed by legacy round. -/
abbrev legacyDraw {M : Type → Type} [Functor M]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) (k m : ℕ) (h : k + m = n)
    (c : ChallengeNode plainRoles (suffix pSpec k m h)) :
    M (challengeSpec plainRoles (suffix pSpec k m h) c) :=
  (plainLayout pSpec).draw src k m h c

/-- The public-coin sampler of the plain tree from round `k`. -/
def samplerFrom {M : Type → Type} [Monad M]
    (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) (k m : ℕ) (h : k + m = n) :
    Counterpart plainRoles M (suffix pSpec k m h) (fun _ => PUnit) :=
  sampler plainRoles (suffix pSpec k m h) (legacyDraw src k m h)

/-- The public-coin sampler of the plain tree, drawing each challenge from `src`. -/
abbrev legacySampler {M : Type → Type} [Monad M]
    (pSpec : _root_.ProtocolSpec n) (src : (i : pSpec.ChallengeIdx) → M (pSpec.Challenge i)) :
    Counterpart plainRoles M (protocol pSpec) (fun _ => PUnit) :=
  samplerFrom src 0 n (Nat.zero_add n)

/-- The legacy challenge oracle as a source of challenges. -/
abbrev challengeOracle {ι : Type} (oSpec : OracleSpec ι) (pSpec : _root_.ProtocolSpec n)
    (i : pSpec.ChallengeIdx) : OracleComp (oSpec + [pSpec.Challenge]ₒ) (pSpec.Challenge i) :=
  liftM (pSpec.getChallenge i)

/-! ### The prover embedding -/

section Prover

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn WitIn StmtOut WitOut : Type}

/-- The prover's node slot at round `j`, for direction `d`. A message round runs `sendMessage`;
a challenge round runs `receiveChallenge`, which returns a continuation. -/
def roundSlot (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n) :
    (d : Direction) → (hd : pSpec.dir j = d) → P.PrvState j.castSucc →
    OracleComp oSpec (Choice .focal (owner plainRoles (plainPos d (pSpec.«Type» j)))
      (Move plainRoles (plainPos d (pSpec.«Type» j))) (fun _ => P.PrvState j.succ))
  | .P_to_V, hd, st => (fun r => ⟨r.1, r.2⟩) <$> P.sendMessage ⟨j, hd⟩ st
  | .V_to_P, hd, st => P.receiveChallenge ⟨j, hd⟩ st

/-- The embedded prover from round `k`, started in the legacy state before round `k`. -/
def embedFrom (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    (k m : ℕ) → (h : k + m = n) → P.PrvState ⟨k, by omega⟩ →
    Interactive.ProverStrategy oSpec (suffix pSpec k m h) (fun _ => StmtOut × WitOut)
  | k, 0, h, st => P.output (cast (congrArg P.PrvState (Fin.ext h)) st)
  | k, m + 1, h, st =>
    Choice.map .focal _ (fun _ st' => embedFrom P (k + 1) m (by omega) st') <$>
      roundSlot P ⟨k, by omega⟩ (pSpec.dir ⟨k, by omega⟩) rfl st

/-- The legacy prover `P` on input `(stmt, wit)`, embedded as a prover on the plain tree. -/
def embedProver (P : _root_.Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn)
    (wit : WitIn) :
    Interactive.ProverStrategy oSpec (protocol pSpec) (fun _ => StmtOut × WitOut) :=
  embedFrom P 0 n (Nat.zero_add n) (P.input (stmt, wit))

end Prover

/-! ### Full prefixes as legacy transcript prefixes -/

namespace Layout

variable (L : Layout pSpec)

/-- The legacy transcript prefix of a full prefix of a layout's tree from round `k`, after the
transcript `pre` of the rounds before `k`. Each recorded move is the legacy payload of its
round. -/
def prefixFrom : (k m : ℕ) → (h : k + m = n) → _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ pSpec →
    {t : FreeM L.P Unit} → (pathPrefix : Cursor.Spine (L.tree k m h) t) →
    PartialTranscriptAt L.l pathPrefix → (j : Fin (n + 1)) × _root_.ProtocolSpec.Transcript j pSpec
  | k, 0, _, pre, _, .root _, _ => ⟨⟨k, by omega⟩, pre⟩
  | k, _ + 1, _, pre, _, .root _, _ => ⟨⟨k, by omega⟩, pre⟩
  | k, m + 1, _, pre, _, .down _ tail, hist =>
    prefixFrom (k + 1) m (by omega)
      (_root_.ProtocolSpec.Transcript.concat (m := ⟨k, by omega⟩)
        (L.move _ hist.1.val) pre) tail hist.2

/-- A terminal full prefix is the decoded completed transcript. -/
theorem prefixFrom_complete : (k m : ℕ) → (h : k + m = n) →
    (pre : _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ pSpec) →
    (pathPrefix : Cursor.Spine (L.tree k m h) (.pure ⟨⟩)) → (hist : PartialTranscriptAt L.l
      pathPrefix) →
    L.prefixFrom k m h pre pathPrefix hist =
      ⟨Fin.last n, decodeFrom L.l L.pos L.move k m h pre (PartialTranscriptAt.complete L.l
        pathPrefix hist)⟩
  | k, 0, h, pre, .root _, _ => by
    change (⟨⟨k, by omega⟩, pre⟩ : (j : Fin (n + 1)) × _root_.ProtocolSpec.Transcript j pSpec) = _
    refine Sigma.ext (Fin.ext (by simp; omega))
      (_root_.ProtocolSpec.Transcript.heq_ext (by simp; omega) ?_)
    intro i _ _
    rfl
  | k, m + 1, h, pre, .down _ tail, hist => by
    obtain ⟨⟨x, hx⟩, rest⟩ := hist
    subst hx
    exact prefixFrom_complete (k + 1) m (by omega) _ tail rest

/-- At the first node of the chain from round `k`, the challenge draw is the legacy draw of
round `k`. -/
theorem draw_root (src : (i : pSpec.ChallengeIdx) → ProbComp (pSpec.Challenge i))
    (k m : ℕ) (h : k + (m + 1) = n) (hc : owner L.l (L.pos ⟨k, by omega⟩) = .receiver) :
    (fun x => L.move _ x) <$> L.draw src k (m + 1) h ⟨.inl ⟨⟩, hc⟩ =
      src ⟨⟨k, by omega⟩, (L.owner_iff _).mp hc⟩ := by
  change (fun x => L.move _ x) <$> ((L.move ⟨k, by omega⟩).symm <$>
    src ⟨⟨k, by omega⟩, (L.owner_iff _).mp hc⟩) = _
  rw [Functor.map_map]
  simp

/-- One step of a full prefix ending at a node: the node is round `j`, the prefix is a legacy
prefix `tr` before round `j`, and a move `x` extends it by the payload of `x`. At a challenge
node, the node's legacy challenge index is `j`, and the node's draw is the legacy draw of round
`j` up to the payload equivalence. -/
theorem prefixFrom_step : (k m : ℕ) → (h : k + m = n) →
    (pre : _root_.ProtocolSpec.Transcript ⟨k, by omega⟩ pSpec) →
    {a : L.P.A} → {next : L.P.B a → FreeM L.P Unit} →
    (pathPrefix : Cursor.Spine (L.tree k m h) (.liftBind a next)) →
    (hist : PartialTranscriptAt L.l pathPrefix) →
    ∃ (j : Fin n) (ha : a = L.pos j) (tr : _root_.ProtocolSpec.Transcript j.castSucc pSpec),
      L.prefixFrom k m h pre pathPrefix hist = ⟨j.castSucc, tr⟩ ∧
      (∀ x, L.prefixFrom k m h pre (pathPrefix.comp (.down (L.l.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc L.l pathPrefix hist x) =
        ⟨j.succ, tr.concat (L.move j (cast (congrArg (Move L.l) ha) x))⟩) ∧
      ∀ hc : owner L.l a = .receiver, ∃ hd : pSpec.dir j = .V_to_P,
        L.challengeRound k m h (spineChallenge L.l pathPrefix hc) = ⟨j, hd⟩ ∧
        ∀ src : (i : pSpec.ChallengeIdx) → ProbComp (pSpec.Challenge i),
          (fun x => L.move j (cast (congrArg (Move L.l) ha)
            (Eq.mp (congrArg (Move L.l) (spineNode_position pathPrefix)) x))) <$>
              L.draw src k m h (spineChallenge L.l pathPrefix hc) = src ⟨j, hd⟩
  | k, 1, h, pre, _, _, .root _, _ => ⟨⟨k, by omega⟩, rfl, pre, rfl, fun _ => rfl,
      fun hc => ⟨(L.owner_iff _).mp hc, rfl, fun src => by exact L.draw_root src k 0 h hc⟩⟩
  | k, _ + 2, h, pre, _, _, .root _, _ => ⟨⟨k, by omega⟩, rfl, pre, rfl, fun _ => rfl,
      fun hc => ⟨(L.owner_iff _).mp hc, rfl, fun src => by exact L.draw_root src k _ h hc⟩⟩
  | k, m + 1, h, pre, _, _, .down _ tail, hist =>
    prefixFrom_step (k + 1) m (by omega) _ tail hist.2

/-- The legacy transcript prefix of a full prefix of a layout's tree, with its round. -/
def legacyPrefix {t : FreeM L.P Unit} (pathPrefix : Cursor.Spine L.protocol t)
    (hist : PartialTranscriptAt L.l pathPrefix) :
    (j : Fin (n + 1)) × _root_.ProtocolSpec.Transcript j
      pSpec :=
  L.prefixFrom 0 n (Nat.zero_add n) default pathPrefix hist

/-- The empty full prefix is the empty legacy transcript. -/
theorem legacyPrefix_root : L.legacyPrefix (.root _) ⟨⟩ = ⟨0, default⟩ := by
  cases n <;> rfl

/-- The empty full prefix is at round `0`. -/
theorem legacyPrefix_root_fst : (L.legacyPrefix (.root _) ⟨⟩).1 = 0 := by
  rw [legacyPrefix_root]

/-- A terminal full prefix is the decoded full transcript. -/
theorem legacyPrefix_complete (pathPrefix : Cursor.Spine L.protocol (.pure ⟨⟩))
    (hist : PartialTranscriptAt L.l pathPrefix) :
    L.legacyPrefix pathPrefix hist = ⟨Fin.last n, L.decode (PartialTranscriptAt.complete L.l
      pathPrefix hist)⟩ :=
  L.prefixFrom_complete 0 n _ default pathPrefix hist

/-- A full prefix ending at a node is a legacy prefix before the last round. -/
theorem legacyPrefix_val_lt {a : L.P.A} {next : L.P.B a → FreeM L.P Unit}
    (pathPrefix : Cursor.Spine L.protocol (.liftBind a next)) (hist : PartialTranscriptAt L.l
      pathPrefix) :
    (L.legacyPrefix pathPrefix hist).1.val < n := by
  obtain ⟨j, -, tr, h1, -⟩ := L.prefixFrom_step 0 n _ default pathPrefix hist
  unfold legacyPrefix
  rw [h1]
  exact j.isLt

/-- One move advances the legacy round by one. -/
theorem legacyPrefix_snoc_fst {a : L.P.A} {next : L.P.B a → FreeM L.P Unit}
    (pathPrefix : Cursor.Spine L.protocol (.liftBind a next)) (hist : PartialTranscriptAt L.l
      pathPrefix)
    (x : Move L.l a) :
    (L.legacyPrefix (pathPrefix.comp (.down (L.l.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc L.l pathPrefix hist x)).1 =
        (⟨(L.legacyPrefix pathPrefix hist).1.val, L.legacyPrefix_val_lt pathPrefix hist⟩ : Fin
          n).succ := by
  obtain ⟨j, rfl, tr, h1, h2, -⟩ := L.prefixFrom_step 0 n _ default pathPrefix hist
  apply Fin.ext
  simp only [Fin.val_succ]
  unfold legacyPrefix
  rw [h1, h2]
  rfl

/-- A terminal full prefix is not a legacy prefix before the last round. -/
theorem legacyPrefix_complete_ne (pathPrefix : Cursor.Spine L.protocol (.pure ⟨⟩))
    (hist : PartialTranscriptAt L.l pathPrefix) {j : Fin n}
      {tr : _root_.ProtocolSpec.Transcript j.castSucc pSpec} :
    L.legacyPrefix pathPrefix hist ≠ ⟨j.castSucc, tr⟩ := fun hpre => by
  have := congrArg (fun p => p.1.val) hpre
  rw [legacyPrefix_complete] at this
  simp at this
  omega

end Layout

/-- The legacy transcript prefix of a full prefix of the plain tree. -/
abbrev legacyPrefix {t : ProtocolSpec} (pathPrefix : Cursor.Spine (protocol pSpec) t)
    (hist : PartialTranscriptAt plainRoles pathPrefix) : (j : Fin (n + 1))
      × _root_.ProtocolSpec.Transcript j
      pSpec :=
  (plainLayout pSpec).legacyPrefix pathPrefix hist

/-- The empty full prefix of the plain tree is the empty legacy transcript. -/
theorem legacyPrefix_root (pSpec : _root_.ProtocolSpec n) :
    legacyPrefix (pSpec := pSpec) (.root _) ⟨⟩ = ⟨0, default⟩ :=
  (plainLayout pSpec).legacyPrefix_root

end Interactive.Legacy
