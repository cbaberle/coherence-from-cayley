{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Two computations with paths that evaluate the comparison of
-- CanonicalPoints, for the two forms that a given triangle relation takes in
-- the cube.
--
--   ψflatA,    the comparison map of CanonicalPoints at the canonical
--   ψflatI     closure's flat core (Graphs.Step02's flat): for the composite
--              relation ap F s₁₂ ∙ s₂₃ ≡ s₁₃ it is sym of flat's input
--              equation; for s₁₂ ∙ s₂₃ ≡ s₁₃ (F the identity, as at the
--              images of L) the same after ap-id.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.CanonicalPointsReductions where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Model.Letters.Graphs.Step02 using (flat)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPoints using (ψ)

------------------------------------------------------------------------
-- The J-map at flat.

ap-id : {A : Set ℓ} {x y : A} (p : x ≡ y) → ap (λ u → u) p ≡ p
ap-id refl = refl

module _ {B₁ B₃ : Set} (F : B₁ → B₃) {x₁ : B₁} where

  TotF : Set
  TotF = Σ (Σ B₁ (λ u₁ → x₁ ≡ u₁)) (λ w₁ → Σ (Σ B₃ (λ u₂ → F x₁ ≡ u₂)) (λ w₃ → F (fst w₁) ≡ fst w₃))

  cptF : TotF
  cptF = (x₁ , refl) , ((F x₁ , refl) , refl)

  -- The composite relation.
  RelA : TotF → Set
  RelA z = ap F (snd (fst z)) ∙ snd (snd z) ≡ snd (fst (snd z))

  ψflatA : {y₁ : B₁} {y₃ : B₃} (μ₁ : x₁ ≡ y₁) (μ₂ : F y₁ ≡ y₃) (μ₃ : F x₁ ≡ y₃) (eq : μ₃ ≡ ap F μ₁ ∙ μ₂)
         → ψ RelA cptF refl ((y₁ , μ₁) , ((y₃ , μ₃) , μ₂)) (flat F μ₁ μ₂ μ₃ eq) ≡ sym eq
  ψflatA refl refl .refl refl = refl

module _ {B : Set} {x₁ : B} where

  -- The plain relation, over the identity.
  RelI : TotF (λ u → u) {x₁} → Set
  RelI z = snd (fst z) ∙ snd (snd z) ≡ snd (fst (snd z))

  ψflatI : {y₁ y₃ : B} (μ₁ : x₁ ≡ y₁) (μ₂ : y₁ ≡ y₃) (μ₃ : x₁ ≡ y₃) (eq : μ₃ ≡ ap (λ u → u) μ₁ ∙ μ₂)
         → ψ RelI (cptF (λ u → u)) refl ((y₁ , μ₁) , ((y₃ , μ₃) , μ₂)) (flat (λ u → u) μ₁ μ₂ μ₃ eq)
           ≡ ap (λ q → q ∙ μ₂) (sym (ap-id μ₁)) ∙ sym eq
  ψflatI refl refl .refl refl = refl
