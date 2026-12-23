{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Outer equality between elements of a type in the second outer universe,
-- and transport along it.
--
-- It is used to compare whole contexts and types of the model, which live
-- there.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step10 where

open import Cayley.Foundations.Prelude

-- Outer equality in SSet₁.
data _≡ˢ_ {A : SSet₁} (x : A) : A → SSet₁ where
  reflˢ : x ≡ˢ x

infix 4 _≡ˢ_

trS : {A : SSet₁} (P : A → SSet) {a b : A} → a ≡ˢ b → P a → P b
trS P reflˢ x = x

trI : {A : SSet₁} (P : A → Set) {a b : A} → a ≡ˢ b → P a → P b
trI P reflˢ x = x
