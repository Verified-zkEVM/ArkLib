/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.Model
public import VCVio.OracleComp.StatefulOracle.FreshKeys

/-!
# Routing queries outside the challenge slot

Prover queries use the private coin and world slots. Verifier queries use the world slot or,
for an oracle verifier, read answers from the protocol's oracle data.
-/

@[expose] public section

namespace Interactive

open OracleComp OracleSpec
open StatefulOracle (keySlot)

variable {ι κ α : Type} {spec : OracleSpec ι} {chal : OracleSpec κ}

/-- If each handler invocation queries only the coin and world slots, the simulated program
also queries only those slots. -/
theorem allQueriesSatisfy_simulateQ_nonChallenge {τ : Type} {source : OracleSpec τ}
    (impl : QueryImpl source (OracleComp (unifSpec + (spec + chal))))
    (program : OracleComp source α) (h : ∀ q, AllQueriesSatisfy (impl q) (keySlot · = none)) :
    AllQueriesSatisfy (simulateQ impl program) (keySlot · = none) :=
  (allQueriesSatisfy_of_forall (fun _ => True.intro) program).simulateQ fun q _ => h q

/-- A routed prover query addresses the private coin or world slot. -/
theorem proverQuery_nonChallenge (q : (unifSpec + spec).Domain) :
    AllQueriesSatisfy (QueryImpl.proverWithCoins (chal := chal) q) (keySlot · = none) := by
  rcases q with q | q
  · change AllQueriesSatisfy (liftM ((unifSpec + (spec + chal)).query (.inl q))) _
    exact (allQueriesSatisfy_query_iff _ _).2 rfl
  · change AllQueriesSatisfy (liftM ((unifSpec + (spec + chal)).query (.inr (.inl q)))) _
    exact (allQueriesSatisfy_query_iff _ _).2 rfl

/-- A routed verifier query addresses the world slot. -/
theorem verifierQuery_nonChallenge (q : spec.Domain) :
    AllQueriesSatisfy (QueryImpl.verifierWithCoins (chal := chal) q) (keySlot · = none) :=
  proverQuery_nonChallenge (.inr q)

/-- The oracle verifier's combined handler forwards world queries and answers protocol oracle
queries directly. Every query it issues goes to the world slot. -/
theorem oracleVerifierQuery_nonChallenge {τ : Type} {source : OracleSpec τ}
    (answer : QueryImpl source Id) (q : (spec + source).Domain) :
    AllQueriesSatisfy
      ((QueryImpl.addLift (QueryImpl.verifierWithCoins (chal := chal)) answer :
        QueryImpl (spec + source) (OracleComp (unifSpec + (spec + chal)))) q)
      (keySlot · = none) := by
  rcases q with q | q
  · exact verifierQuery_nonChallenge q
  · exact allQueriesSatisfy_pure _ _

end Interactive
