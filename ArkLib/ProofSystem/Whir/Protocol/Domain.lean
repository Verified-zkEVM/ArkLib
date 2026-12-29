/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Defs.LinearOrder

/-!
# Finite ordered domains of the WHIR levels

The levels of the generic WHIR protocol (`ArkLib.ProofSystem.Whir.Protocol.Chain`) commit and
read words over a finite domain. The positions of a domain form a finite type with a linear
order. The decoder of the security layer takes the first agreeing positions in this order, and
the order also gives the decidable equality of positions (`LinearOrder.toDecidableEq`).

## Main definitions

* `Whir.FinDomain`: a finite ordered domain shared by the levels that commit and read a word.

## Implementation notes

The structure carries no separate `DecidableEq` field. A second equality test next to the one
in `LinearOrder` would give two instances of `DecidableEq D.carrier` that agree only up to
`Subsingleton.elim`.
-/

@[expose] public section

namespace Whir

/-- **A finite ordered domain.** The levels that commit and read a word share the same
enumeration and ordering of positions. Equality of positions is decidable through the order. -/
structure FinDomain : Type 1 where
  /-- The positions of the domain. -/
  carrier : Type
  /-- The positions form a finite type. -/
  [fintype : Fintype carrier]
  /-- The decoder takes the first agreeing positions in this order. -/
  [linOrd : LinearOrder carrier]

attribute [instance] FinDomain.fintype FinDomain.linOrd

end Whir
