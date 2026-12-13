/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.Soundness

/-!
# Public salt in the canonical Fiat–Shamir target

The initial prover message places the salt in every subsequent challenge key. The source
verifier decides using the remaining protocol transcript.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- Add a public salt as the first prover message. -/
def saltedProtocol (U : Type) (δ : Nat) (protocol : ProtocolSpec) : ProtocolSpec :=
  ProtocolSpec.message (Vector U δ) fun _ => protocol

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {StmtOut : Type}

/-- Run the source verifier on the suffix following the public salt. -/
def prependSaltVerifier (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (δ : Nat) :
    Interactive.Verifier ambient (saltedProtocol U δ protocol) StmtIn StmtOut where
  verify stmt tr := V.verify stmt tr.2

end Interactive.DuplexSponge
