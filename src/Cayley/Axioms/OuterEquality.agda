{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Outer equality: strict equality of inner terms, as a type of the outer
-- level of two-level type theory.
------------------------------------------------------------------------

module Cayley.Axioms.OuterEquality where

open import Agda.Primitive

data _≡ᶠ_ {ℓ : Level} {A : Set ℓ} (x : A) : A → SSet ℓ where
  reflᶠ : x ≡ᶠ x
