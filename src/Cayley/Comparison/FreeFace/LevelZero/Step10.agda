{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Any two outer paths between the same types give the same coercion, so a
-- transport along J is any outer coercion with the same ends.
--
-- The outer equality _≡ᶠ_ lives in SSet, and --without-K does not
-- restrict matching on SSet data: K holds for _≡ᶠ_ (as in 2LTT, whose
-- outer equality satisfies UIP).  So two outer coercions between the same
-- types agree.  In the level-0 case, the chain's free-face point is coerced
-- along outer paths that depend on the cell, and the fixed equivalence along
-- outer paths that do not, and the two may still be compared.
--
--   K-coe, coe-uip      an outer loop coerces as the identity; two outer
--                       paths with the same ends coerce alike;
--   L1τ                 a J-transport along LevelZero.Step09.L1 (∙ refl) is
--                       any outer coercion with the same ends.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step10 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_ ; reflᶠ ; coeᶠ ; symᶠ)
open import Cayley.Correctness.Syntax.RelationalModel using (SubR ; coeS)
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (mvR ; pth ; L1)

------------------------------------------------------------------------
-- Outer K.

K-coe : {A : Set} (P : A ≡ᶠ A) (x : A) → coeᶠ P x ≡ᶠ x
K-coe reflᶠ x = reflᶠ

coe-uip : {A B : Set} (P P' : A ≡ᶠ B) (x : A) → coeᶠ P x ≡ᶠ coeᶠ P' x
coe-uip reflᶠ P' x = symᶠ (K-coe P' x)

≡ᶠ→≡ : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
≡ᶠ→≡ reflᶠ = refl

------------------------------------------------------------------------
-- A J-transport along L1 is any outer coercion with the same ends.

L1τ : {X₁ X₂ Y₁ Y₂ W₁ W₂ : Set} (Xᵣ : X₁ → X₂ → Set) (Yᵣ : Y₁ → Y₂ → Set) (Wᵣ : W₁ → W₂ → Set)
      {s₁ : X₁ → W₁} {s₂ : X₂ → W₂} (sᵣ : SubR Xᵣ Wᵣ s₁ s₂)
      (t₁ : Y₁ → W₁) (t₂ : Y₂ → W₂) (tᵣ : SubR Yᵣ Wᵣ t₁ t₂)
      (r₁ : X₁ → Y₁) (r₂ : X₂ → Y₂) (rᵣ : SubR Xᵣ Yᵣ r₁ r₂)
      (E₁ : s₁ ≡ᶠ (λ x → t₁ (r₁ x))) (E₂ : s₂ ≡ᶠ (λ x → t₂ (r₂ x)))
      (Eᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Wᵣ} E₁ E₂ sᵣ ≡ᶠ (λ x₁ x₂ xᵣ → tᵣ (r₁ x₁) (r₂ x₂) (rᵣ x₁ x₂ xᵣ)))
      {x₁ : X₁} {x₂ : X₂} (xᵣ : Xᵣ x₁ x₂) {y₁ : Y₁} {y₂ : Y₂} (R₁ : r₁ x₁ ≡ᶠ y₁) (R₂ : r₂ x₂ ≡ᶠ y₂)
      {yᵣ : Yᵣ y₁ y₂} (Rᵣ : mvR Yᵣ R₁ R₂ (rᵣ x₁ x₂ xᵣ) ≡ᶠ yᵣ)
      (𝔽 : Wᵣ (s₁ x₁) (s₂ x₂) → Set)
      (τ : {v v' : Wᵣ (s₁ x₁) (s₂ x₂)} → v ≡ v' → 𝔽 v → 𝔽 v') (τβ : {v : Wᵣ (s₁ x₁) (s₂ x₂)} (z : 𝔽 v) → τ refl z ≡ z)
      {T : Set} (Φc : T ≡ᶠ 𝔽 (sᵣ x₁ x₂ xᵣ))
      (Φt : T ≡ᶠ 𝔽 (mvR Wᵣ (pth t₁ r₁ E₁ x₁ R₁) (pth t₂ r₂ E₂ x₂ R₂) (tᵣ y₁ y₂ yᵣ))) (x : T)
    → τ (L1 Xᵣ Yᵣ Wᵣ sᵣ t₁ t₂ tᵣ r₁ r₂ rᵣ E₁ E₂ Eᵣ xᵣ R₁ R₂ Rᵣ ∙ refl) (coeᶠ Φc x) ≡ coeᶠ Φt x
L1τ Xᵣ Yᵣ Wᵣ sᵣ t₁ t₂ tᵣ r₁ r₂ rᵣ reflᶠ reflᶠ reflᶠ xᵣ reflᶠ reflᶠ reflᶠ 𝔽 τ τβ Φc Φt x =
  τβ (coeᶠ Φc x) ∙ ≡ᶠ→≡ (coe-uip Φc Φt x)
