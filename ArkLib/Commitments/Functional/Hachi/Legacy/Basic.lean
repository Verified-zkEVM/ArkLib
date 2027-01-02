/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.Legacy.Composition
public import ArkLib.Commitments.Functional.Hachi.Legacy.Concrete
public import ArkLib.Commitments.Functional.Hachi.Legacy.Correctness
public import ArkLib.Commitments.Functional.Hachi.Legacy.EndPiece.Reduction
public import ArkLib.Commitments.Functional.Hachi.Legacy.HonestChain
public import ArkLib.Commitments.Functional.Hachi.Legacy.Params
public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Bridge
public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Completeness
public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Reduction
public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Soundness
public import ArkLib.Commitments.Functional.Hachi.Legacy.RingSwitch.Completeness
public import ArkLib.Commitments.Functional.Hachi.Legacy.RingSwitch.Reduction
public import ArkLib.Commitments.Functional.Hachi.Legacy.RingSwitch.Rlin
public import ArkLib.Commitments.Functional.Hachi.Legacy.Sumcheck.Bridge
public import ArkLib.Commitments.Functional.Hachi.Legacy.Sumcheck.Completeness
public import ArkLib.Commitments.Functional.Hachi.Legacy.Sumcheck.FinalEval
public import ArkLib.Commitments.Functional.Hachi.Legacy.Sumcheck.Rounds
public import ArkLib.Commitments.Functional.Hachi.Legacy.TraceHead.Completeness
public import ArkLib.Commitments.Functional.Hachi.Legacy.TraceHead.Protocol
public import ArkLib.Commitments.Functional.Hachi.Legacy.ZeroCheck.Batch
public import ArkLib.Commitments.Functional.Hachi.Legacy.ZeroCheck.Completeness
public import ArkLib.Commitments.Functional.Hachi.Legacy.ZeroCheck.Reduction

/-!
# Legacy Hachi Protocol

Umbrella module for `Hachi/Legacy/`. These files hold the Hachi [NOZ26] opening chain on the
legacy oracle-reduction layer (`ArkLib/OracleReduction/`): its protocol objects, its composed
perfect completeness and perfect correctness, and its coordinate-wise special soundness
certificates (Lemma 8 for `QuadEval`, Lemma 11 for the sum-check rounds, the ring-switching lift,
the nested zero-check and their composition).

The files stay until native transcript trees and native coordinate-wise special soundness
replace the certificates (ArkLib issue #1410). The folder mirrors the structure of the parent
folder: `Legacy/QuadEval/Soundness.lean` holds what `QuadEval/Soundness.lean` held before.
Declaration names are unchanged.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section
