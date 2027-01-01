/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Notation

/-!
# Shared helpers for the tests of general BCS

## Main definitions

* `specOf`: the protocol spec of a script written in the `protocol` notation.
* `runWithLog`: run a computation whose oracle only records its queries.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.Tests

open OracleComp OracleSpec
open Interactive.Choreo (OracleScript)

/-- The protocol spec of a script. -/
abbrev specOf {StmtIn StmtOut WitIn WitOut : Type} {In Out : OracleBundle}
    {spec : OracleProtocolSpec} (_ : OracleScript StmtIn In StmtOut Out spec WitIn WitOut) :
    OracleProtocolSpec := spec

/-- Run a computation whose oracle returns no information, and record its queries in order. -/
def runWithLog {Query α : Type} (oa : OracleComp (Query →ₒ Unit) α) : α × List Query :=
  let handler : QueryImpl (Query →ₒ Unit) (StateM (List Query)) :=
    ⟨fun q calls => ((), calls ++ [q])⟩
  (simulateQ handler oa).run []

end Interactive.BCS.General.Tests
