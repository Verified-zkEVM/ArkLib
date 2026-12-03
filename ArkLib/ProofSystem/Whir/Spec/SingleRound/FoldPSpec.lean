/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain
public import ArkLib.OracleReduction.ProtocolSpec.SeqCompose

/-! # WHIR: protocol specification of the fold phase -/

@[expose]
public section

namespace Whir

namespace Spec

section ProtocolSpec

-- The non-sumcheck parts of the pSpec
namespace pSpec

def sendFoldedFunction
    {F : Type} [Field F] [DecidableEq F]
    {n : ℕ}
    (domain : Domain.SmoothCosetFftDomain n F)
    (k : ℕ) :
  ProtocolSpec 1 :=
    ⟨
        !v[.P_to_V],
        !v[domain.subdomain k → F]
    ⟩

def outOfDomainSample (F : Type) :
    ProtocolSpec 1 :=
    ⟨
        !v[.V_to_P],
        !v[F]
    ⟩

def outOfDomainAnswer (F : Type) :
    ProtocolSpec 1 :=
    ⟨
        !v[.P_to_V],
        !v[F]
    ⟩

def shiftQueriesAndCombinationRandomness
    {F : Type} [Field F] [DecidableEq F]
    (num_sumcheck_rounds : ℕ)
    (num_queries : ℕ) --t
    {n}
    (_domain : Domain.SmoothCosetFftDomain n F) : -- L
  ProtocolSpec 1 :=
    let Zs := (Fin num_queries → Fin (2 ^ (n - num_sumcheck_rounds)))
⟨
    !v[.V_to_P],
    !v[Zs × F]
⟩

end pSpec

end ProtocolSpec

def foldPSpec
    {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :
  ProtocolSpec 4 :=
  (pSpec.sendFoldedFunction domain num_sumcheck_rounds) ++ₚ
  (pSpec.outOfDomainSample F) ++ₚ
  (pSpec.outOfDomainAnswer F) ++ₚ
  (pSpec.shiftQueriesAndCombinationRandomness num_sumcheck_rounds num_queries domain)

def foldPSpec.foldedFunction
    {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ} :
  (foldPSpec domain num_sumcheck_rounds num_queries).MessageIdx := ⟨0, rfl⟩

def foldPSpec.outOfDomainSample
    {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ} :
  (foldPSpec domain num_sumcheck_rounds num_queries).ChallengeIdx := ⟨1, rfl⟩

def foldPSpec.outOfDomainAnswer
    {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ} :
  (foldPSpec domain num_sumcheck_rounds num_queries).MessageIdx := ⟨2, rfl⟩

def foldPSpec.shiftQueriesAndCombinationRandomness
    {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars : ℕ}
  {num_sumcheck_rounds : Fin (num_vars + 1)}
  {num_queries : ℕ} :
  (foldPSpec domain num_sumcheck_rounds num_queries).ChallengeIdx := ⟨3, rfl⟩

instance foldPSpecInstance
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
  (idx : (foldPSpec domain num_sumcheck_rounds num_queries).MessageIdx) :
  OracleInterface ((foldPSpec domain num_sumcheck_rounds num_queries).Message idx)
where
  Query := match idx with
    | ⟨0, _⟩ =>  domain.subdomain num_sumcheck_rounds.1
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => Unit
    | ⟨3, h⟩ => nomatch h
  toOC.spec := match idx with
    | ⟨0, _⟩ =>  fun _ => F
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun _ => F
    | ⟨3, h⟩ => nomatch h
  toOC.impl := match idx with
    | ⟨0, _⟩ => fun point => do
      let folded_function ← read
      return (folded_function point)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => fun _ => do
      let answer ← read
      return answer
    | ⟨3, h⟩ => nomatch h

/-- The challenges of `foldPSpec` are sampled uniformly: the out-of-domain point from `F`, and the
shift queries and combination randomness from `Fin (2 ^ (log_order - k))` and `F`. -/
instance
    {F : Type} [Field F] [DecidableEq F] [SampleableType F]
    {log_order : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {num_vars : ℕ}
    (num_sumcheck_rounds : Fin (num_vars + 1))
    (num_queries : ℕ) :
    ∀ idx, SampleableType ((foldPSpec domain num_sumcheck_rounds num_queries).Challenge idx)
  | ⟨0, h⟩ => nomatch h
  | ⟨1, _⟩ => (inferInstance : SampleableType F)
  | ⟨2, h⟩ => nomatch h
  | ⟨3, _⟩ =>
    (inferInstance :
      SampleableType ((Fin num_queries → Fin (2 ^ (log_order - num_sumcheck_rounds))) × F))

end Spec

end Whir

end
