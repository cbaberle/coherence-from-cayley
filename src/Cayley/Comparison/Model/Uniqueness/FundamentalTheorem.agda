{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The fundamental theorem of identity types: a family with a given point and
-- a contractible total space is equivalent to the paths from its base point.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.FundamentalTheorem where

open import Cayley.Foundations.Prelude

------------------------------------------------------------------------
-- Generic lemmas.

-- The fundamental theorem of identity types.
trfst : {A : Set ℓ} {P : A → Set ℓ'} {a₀ : A} {p₀ : P a₀} {z : Σ A P} (e : (a₀ , p₀) ≡ z)
      → tr P (ap fst e) p₀ ≡ snd z
trfst refl = refl

fundE : {A : Set ℓ} {P : A → Set ℓ'} {a₀ : A} (p₀ : P a₀) → isContr (Σ A P) → (a : A) → P a ≃ (a₀ ≡ a)
fundE {A = A} {P} {a₀} p₀ (c , k) a =
  (λ p → ap fst (w (a , p))) , qinv→isEquiv (λ q → tr P q p₀) (λ p → trfst (w (a , p))) (tf a)
  where
    w : (z : Σ A P) → (a₀ , p₀) ≡ z
    w z = sym (k (a₀ , p₀)) ∙ k z
    tf : (a' : A) (q : a₀ ≡ a') → ap fst (w (a' , tr P q p₀)) ≡ q
    tf .a₀ refl = ap (ap fst) (∙-invˡ (k (a₀ , p₀)))
