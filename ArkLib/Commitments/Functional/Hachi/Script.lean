/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation

/-!
# Relations of Hachi's native plain scripts

Each link of Hachi's opening chain [NOZ26] is a plain script of the interaction layer. A plain
script's relations pair the statement with the input oracle data, which is `Unit` for a plain
script. The layer-free Hachi relations pair the statement with the witness only. This file gives
the adapter between the two.

## Main definitions

* `plainRel`: a relation on statements and witnesses, read as a relation of a plain script.

## Main statements

* `mem_plainRel`: membership in `plainRel r` is membership of the statement and the witness in
  `r`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

/-- **A statement–witness relation as a relation of a plain script.** A plain script has no input
oracles, so its relations carry the oracle data `()`. The pair `((s, ()), w)` lies in
`plainRel r` exactly when `(s, w) ∈ r`. -/
def plainRel {S W : Type} (r : Set (S × W)) : Set ((S × Unit) × W) :=
  {x | (x.1.1, x.2) ∈ r}

/-- Membership in `plainRel r` forgets the oracle data. -/
@[simp]
theorem mem_plainRel {S W : Type} (r : Set (S × W)) (s : S) (u : Unit) (w : W) :
    ((s, u), w) ∈ plainRel r ↔ (s, w) ∈ r :=
  Iff.rfl

end ArkLib.Lattices.Ajtai.InnerOuter
