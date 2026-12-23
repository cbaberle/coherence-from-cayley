{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, every map from hProp to a small type is
-- constant, so that hProp behaves as a connected interval as far as small
-- types can see.
--
-- This is the only form in which the rest of the development uses the axiom,
-- which is stated in Axioms.Parametricity.
------------------------------------------------------------------------

module Cayley.Foundations.Parametricity where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Axioms.Parametricity public

-- Every function from the universe to a small type is constant.
PA-const : {A : Set} (G : Set → A) (X Y : Set) → G X ≡ G Y
PA-const {A} G X Y = sym (happly G≡ X) ∙ happly G≡ Y
  where
    e : A ≃ (Set → A)
    e = const , PA A

    G≡ : const (inv e G) ≡ G
    G≡ = inv-ε e G

-- Every function from hProp to a small type is constant.
hProp-const : {A : Set} (g : hProp → A) (p q : hProp) → g p ≡ g q
hProp-const g p q =
  sym (ap g (contrₚ-on-prop p))
  ∙ PA-const (g ∘ contrₚ) ⟨ p ⟩ ⟨ q ⟩
  ∙ ap g (contrₚ-on-prop q)

-- Equivalently: every small type is hProp-null.
hProp-null : (A : Set) → isEquiv (const {A = A} {B = hProp})
hProp-null A = qinv→isEquiv (λ g → g ⊤ₚ) (λ a → refl)
                 (λ g → funext (λ p → hProp-const g ⊤ₚ p))
