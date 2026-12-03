/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Legacy.Prover

/-!
# Legacy verifiers and reductions on protocol trees

A legacy verifier is public-coin: it samples each challenge uniformly and decides once from the
full transcript. Its embedding into the interaction layer keeps both parts. The sampler is the
counterpart `legacySampler` built in `Legacy.Prover`, and the decision reads the legacy transcript
off the completed run and calls `verify` unchanged.

An embedded reduction pairs the embedded honest prover with the embedded verifier. The prover's
output keeps the legacy output statement and witness.
-/

@[expose] public section

namespace Interactive.Legacy
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec ProtocolSpec

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}

/-- The embedded verifier decides by calling legacy `verify` on the decoded transcript. -/
def embedVerifier (V : _root_.Verifier oSpec StmtIn StmtOut pSpec) :
    Interactive.Verifier oSpec (protocol pSpec) StmtIn (fun _ => StmtOut) where
  decide stmt _ view := V.verify stmt (decode pSpec view.val)

/-- Discard the initial salt and run the embedded verifier on the remaining view. -/
def embedSaltedVerifier (Salt : Type) (V : _root_.Verifier oSpec StmtIn StmtOut pSpec) :
    Interactive.Verifier oSpec (saltedProtocol Salt pSpec) StmtIn (fun _ => StmtOut) where
  decide stmt path view :=
    (embedVerifier V).decide stmt path.2
      ⟨view.val.2, congrArg (fun path' : Path (saltedProtocol Salt pSpec) => path'.2) view.property⟩

/-- The embedded verifier's decision is legacy `verify` on the decoded transcript. -/
@[simp] theorem embedVerifier_decide (V : _root_.Verifier oSpec StmtIn StmtOut pSpec)
    (stmt : StmtIn) (path : Path (protocol pSpec)) (view : PlainView (protocol pSpec) path) :
    (embedVerifier V).decide stmt path view = V.verify stmt (decode pSpec view.val) := rfl

/-- The legacy reduction `R` on the plain tree: the embedded `R.prover` paired with the embedded
`R.verifier`. -/
def embedReduction (R : _root_.Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    Interactive.Reduction oSpec (protocol pSpec) StmtIn (fun _ => WitIn) (fun _ => StmtOut)
      (fun _ => StmtOut × WitOut) where
  prover stmt wit := (embedProver R.prover stmt wit).withCoins
  verifier := embedVerifier R.verifier

end Interactive.Legacy
