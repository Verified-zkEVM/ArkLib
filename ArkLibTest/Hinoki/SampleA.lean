/-
Sample A of the Hinoki × ArkLib proposal: Step 6b, the Frigo–shelat zero-knowledge trace
packing (ePrint 2026/2770, Fig. 2), as an ArkLib `protocol` script.

Builds against ArkLib main at a44281738c00b57f09b890a73ff4585a51c2846a. The first section
stubs the Hinoki-specific types; the second is the script exactly as the proposal shows it;
the third takes the three projections; the last states what the script computes, by `rfl`.
-/
import ArkLib.Interactive.Choreo.Notation
import ArkLib.Interactive.Choreo.Projection
import ArkLib.Interactive.Choreo.Completeness

open scoped Interactive.Choreo.ProtocolNotation
open Interactive

namespace HinokiSampleA

variable {F128 : Type} [Field F128] [DecidableEq F128]

/-! ### Stubs for the Hinoki-specific types -/

/-- The trace-packing basis; `trace` is the absolute trace `Tr : F_{2^128} → F_2 ⊆ F_{2^128}`. -/
structure TraceBasis (F128 : Type) where
  trace : F128 → F128

/-- The committed packed words: the witness words and the masks `t_k`, `r` and `b = r²`. -/
structure PackedData (F128 : Type) where
  words : Fin 128 → F128
  mask : Fin 128 → F128
  blind : F128
  blindSq : F128

/-- The packed-word oracle, queried one word at a time. -/
def PackedWords (F128 : Type) : OracleBundle :=
  OracleBundle.of (PackedData F128)
    { Query := Fin 128
      spec := Fin 128 →ₒ F128
      answer d i := d.words i }

/-- The mask `t_k`. -/
def mask (M : PackedData F128) (k : Fin 128) : F128 := M.mask k

/-- The blind `r`. -/
def blind (M : PackedData F128) : F128 := M.blind

/-- The bit claim that Step 6a outputs. -/
structure BitClaim (F128 : Type) where
  value : F128

/-- The packed claim that Step 7 opens. -/
structure PackedClaim (F128 : Type) where
  value : F128

/-- `Z_k`, the trace-slice evaluation, including `ρ·t_k` and the inherited sum-check mask term
`d_k·⟨masks, weights⟩`. -/
def evalTraceSlice (_B : TraceBasis F128) (_cl : BitClaim F128) (_M : PackedData F128)
    (_k : Fin 128) : F128 := 0

/-- The batched output claim, with weight `δ_k²` on each trace equation, weight 1 on `b = r²`
and the batching challenge `η`. -/
def packClaim (_B : TraceBasis F128) (cl : BitClaim F128) (_U _δ : Fin 128 → F128)
    (_A _η : F128) : PackedClaim F128 := ⟨cl.value⟩

variable (F128) in
/-- The four messages of the stage: `U`, then `δ`, then `A`, then `η`. -/
abbrev tracePackingSpec : OracleProtocolSpec :=
  .liftBind (.message (Fin 128 → F128)) fun _ =>
  .liftBind (.challenge (Fin 128 → F128)) fun _ =>
  .liftBind (.message F128) fun _ =>
  .liftBind (.challenge F128) fun _ => .pure ()

/-! ### The script, as in the proposal -/

/-- Step 6b: Frigo–shelat ZK trace packing (ePrint 2026/2770, Fig. 2), written once.
`M` is the committed packed-word oracle. In prover lines `M` stands for its contents
(the masks `t_k` and the blind `r`); in verifier lines it gives query access only. -/
def tracePacking (B : TraceBasis F128) :
    Choreo.OracleScript (BitClaim F128) (PackedWords F128) (PackedClaim F128)
      (PackedWords F128) (tracePackingSpec F128) Unit Unit :=
  protocol
    input cl, oracles M
    prover sends U : Fin 128 → F128 :=
      fun k => evalTraceSlice B cl M k + mask M k ^ 2 + mask M k
    verifier checks "traceZero" : ∀ k, B.trace (U k) = 0
    verifier sends challenge δ : Fin 128 → F128
    prover sends A : F128 := blind M + ∑ k, δ k * mask M k
    verifier sends challenge η : F128
    output packClaim B cl U δ A η, oracles M

/-! ### The three projections -/

example (B : TraceBasis F128) := Choreo.oracleProver (tracePacking B)
example (B : TraceBasis F128) := Choreo.oracleVerifier (tracePacking B)
example (B : TraceBasis F128) := Choreo.oracleReduction (tracePacking B)

/-! ### What the script means -/

/-- On the transcript `(U, δ, A, η)`, the stage makes the one check `Tr(U_k) = 0` for all `k`
and outputs the batched claim, with the oracle `M` unchanged. -/
theorem eval_tracePacking (B : TraceBasis F128) (cl : BitClaim F128)
    (o : (PackedWords F128).Data) (U δ : Fin 128 → F128) (A η : F128) :
    (tracePacking B cl).eval o ⟨U, δ, A, η, ⟨⟩⟩ =
      ([⟨"traceZero", decide (∀ k, B.trace (U k) = 0)⟩], packClaim B cl U δ A η, o) :=
  rfl

end HinokiSampleA
