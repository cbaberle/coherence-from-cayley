{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The identity face of a simplex, and the two unit laws of composition with
-- it.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step11 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)

------------------------------------------------------------------------
-- Outer path algebra on thinnings.

idᵉ : (n : ℕᵉ) → Thᵉ n n
idᵉ zero    = done
idᵉ (suc n) = keep (idᵉ n)

⊙ᵉ-idl : {m n : ℕᵉ} (t : Thᵉ m n) → idᵉ n ⊙ᵉ t ≡ᵉ t
⊙ᵉ-idl done     = reflᵉ
⊙ᵉ-idl (keep t) = apᵉ keep (⊙ᵉ-idl t)
⊙ᵉ-idl (skip t) = apᵉ skip (⊙ᵉ-idl t)

⊙ᵉ-idr : {m n : ℕᵉ} (t : Thᵉ m n) → t ⊙ᵉ idᵉ m ≡ᵉ t
⊙ᵉ-idr done     = reflᵉ
⊙ᵉ-idr (keep t) = apᵉ keep (⊙ᵉ-idr t)
⊙ᵉ-idr (skip t) = apᵉ skip (⊙ᵉ-idr t)
