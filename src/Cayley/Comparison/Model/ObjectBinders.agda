{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Extension of a context by an object, and Π-types over objects, in the
-- simplicial model.
--
-- The objects are given by an object tower O : DTw K ε over the empty
-- context, one for the whole model.
--
--   𝕆         the context ε ▷ O: an object over Γ is a map Γ → 𝕆;
--   Γ ▷o, Πo  Γ ▷ O[!], and Π over it (Model.Pi.ΠT).
------------------------------------------------------------------------

module Cayley.Comparison.Model.ObjectBinders where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms
open import Cayley.Comparison.Model.Pi
open import Cayley.Comparison.Model.Reindexing

------------------------------------------------------------------------
-- The generic clauses.

module Graph {K d : ℕᵉ} (O : DTw K (ε K {d})) where

  𝕆 : CTw K d
  𝕆 = ext K (ε K) O

  _▷o : CTw K d → CTw K d
  Γ ▷o = ext K Γ (rx K (!m K Γ) O)

  Πo : (Γ : CTw K d) → DTw K (Γ ▷o) → DTw K Γ
  Πo Γ B = ΠT K Γ (rx K (!m K Γ) O) B

------------------------------------------------------------------------
-- d = 1: NatI's clauses by reflᶠ.

ₑ0 ₑ1 ₑ2 : ℕᵉ
ₑ0 = zero
ₑ1 = suc ₑ0
ₑ2 = suc ₑ1
