{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary relation's J respects outer equality in all its arguments:
-- types, relations, motives, points, paths, and bases.
--
-- The vertex types are related by ≡ᶠ, the edge and triangle relations and
-- all five kinds of motive pointwise over related indices, and every point,
-- path, base, and endpoint by ≅ᶠ.  The proof packages the families with
-- funextᶠ in dependency order (edge relations and vertex motives, the
-- triangle relation and edge motives, the triangle motive), and matches each
-- on reflᶠ before the points that live over it.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step20 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3 ; JT)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Step12 using (Rel≅ ; Tri≅)

private
  rel≡ : {A₁ A₂ : Set} {R R' : A₁ → A₂ → Set} → Rel≅ R R' → R ≡ᶠ R'
  rel≡ Q = funextᶠ (λ a₁ → funextᶠ (λ a₂ → Q a₁ a₁ a₂ a₂ ≅refl ≅refl))

  tri≡ : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
         {T T' : Tri A₁₂ A₂₃ A₁₃} → Tri≅ T T' → T ≡ᶠ T'
  tri≡ Q = funextᶠ λ a₁ → funextᶠ λ a₂ → funextᶠ λ a₃ → funextᶠ λ a₁₂ → funextᶠ λ a₂₃ → funextᶠ λ a₁₃ →
           Q a₁ a₁ a₂ a₂ a₃ a₃ a₁₂ a₁₂ a₂₃ a₂₃ a₁₃ a₁₃ ≅refl ≅refl ≅refl ≅refl ≅refl ≅refl

  fJ : {A : Set} {a : A} {C C' : (y : A) → a ≡ y → Set}
     → ((y y' : A) → y ≅ᶠ y' → (q : a ≡ y) (q' : a ≡ y') → q ≅ᶠ q' → C y q ≡ᶠ C' y' q') → C ≡ᶠ C'
  fJ Q = funextᶠ (λ y → funextᶠ (λ q → Q y y ≅refl q q ≅refl))

  fJR : {A₁ A₂ : Set} {R : A₁ → A₂ → Set} {a₁ : A₁} {a₂ : A₂} {aᵣ : R a₁ a₂}
        {C₁ : (y : A₁) → a₁ ≡ y → Set} {C₂ : (y : A₂) → a₂ ≡ y → Set}
        {Cᵣ Cᵣ' : (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂)
                → PathOver2 R q₁ q₂ aᵣ yᵣ → C₁ y₁ q₁ → C₂ y₂ q₂ → Set}
      → ((y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
         (c₁ : C₁ y₁ q₁) (c₂ : C₂ y₂ q₂) → Cᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ ≡ᶠ Cᵣ' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂)
      → Cᵣ ≡ᶠ Cᵣ'
  fJR h = funextᶠ λ y₁ → funextᶠ λ y₂ → funextᶠ λ yᵣ → funextᶠ λ q₁ → funextᶠ λ q₂ → funextᶠ λ qᵣ →
          funextᶠ λ c₁ → funextᶠ λ c₂ → h y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂

  fJT : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} {Aᵀ : Tri A₁₂ A₂₃ A₁₃}
        {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃} {aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃}
        {C₁ : (z : A₁) → a₁ ≡ z → Set} {C₂ : (z : A₂) → a₂ ≡ z → Set} {C₃ : (z : A₃) → a₃ ≡ z → Set}
        {C₁₂ : (z₁ : A₁) (z₂ : A₂) (z₁₂ : A₁₂ z₁ z₂) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) → PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂ → C₁ z₁ r₁ → C₂ z₂ r₂ → Set}
        {C₂₃ : (z₂ : A₂) (z₃ : A₃) (z₂₃ : A₂₃ z₂ z₃) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) → PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃ → C₂ z₂ r₂ → C₃ z₃ r₃ → Set}
        {C₁₃ : (z₁ : A₁) (z₃ : A₃) (z₁₃ : A₁₃ z₁ z₃) (r₁ : a₁ ≡ z₁) (r₃ : a₃ ≡ z₃) → PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃ → C₁ z₁ r₁ → C₃ z₃ r₃ → Set}
        {Cᵀ Cᵀ' : (z₁ : A₁) (z₂ : A₂) (z₃ : A₃) (z₁₂ : A₁₂ z₁ z₂) (z₂₃ : A₂₃ z₂ z₃) (z₁₃ : A₁₃ z₁ z₃) (zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃) (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) → PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ → (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) (c₃ : C₃ z₃ r₃) → C₁₂ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → C₂₃ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃ → C₁₃ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → Set}
      → ((z₁ : A₁) (z₂ : A₂) (z₃ : A₃) (z₁₂ : A₁₂ z₁ z₂) (z₂₃ : A₂₃ z₂ z₃) (z₁₃ : A₁₃ z₁ z₃) (zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
         (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ)
         (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) (c₃ : C₃ z₃ r₃) (c₁₂ : C₁₂ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂) (c₂₃ : C₂₃ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃)
         (c₁₃ : C₁₃ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃)
       → Cᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃ ≡ᶠ Cᵀ' z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃)
      → Cᵀ ≡ᶠ Cᵀ'
  fJT h = funextᶠ λ z₁ → funextᶠ λ z₂ → funextᶠ λ z₃ → funextᶠ λ z₁₂ → funextᶠ λ z₂₃ → funextᶠ λ z₁₃ → funextᶠ λ zᵀ → funextᶠ λ r₁ → funextᶠ λ r₂ → funextᶠ λ r₃ → funextᶠ λ r₁₂ → funextᶠ λ r₂₃ → funextᶠ λ r₁₃ → funextᶠ λ rᵀ → funextᶠ λ c₁ → funextᶠ λ c₂ → funextᶠ λ c₃ → funextᶠ λ c₁₂ → funextᶠ λ c₂₃ → funextᶠ λ c₁₃ → h z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃

-- JT at related data (all arguments related).
JTC : {A₁ A₁' A₂ A₂' A₃ A₃' : Set} → A₁ ≡ᶠ A₁' → A₂ ≡ᶠ A₂' → A₃ ≡ᶠ A₃'
    → {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
      {A₁₂' : A₁' → A₂' → Set} {A₂₃' : A₂' → A₃' → Set} {A₁₃' : A₁' → A₃' → Set}
    → Rel≅ A₁₂ A₁₂' → Rel≅ A₂₃ A₂₃' → Rel≅ A₁₃ A₁₃'
    → {Aᵀ : Tri A₁₂ A₂₃ A₁₃} {Aᵀ' : Tri A₁₂' A₂₃' A₁₃'} → Tri≅ Aᵀ Aᵀ'
    → {a₁ : A₁} {a₁' : A₁'} {a₂ : A₂} {a₂' : A₂'} {a₃ : A₃} {a₃' : A₃'} → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → a₃ ≅ᶠ a₃'
    → {a₁₂ : A₁₂ a₁ a₂} {a₁₂' : A₁₂' a₁' a₂'} {a₂₃ : A₂₃ a₂ a₃} {a₂₃' : A₂₃' a₂' a₃'} {a₁₃ : A₁₃ a₁ a₃} {a₁₃' : A₁₃' a₁' a₃'}
    → a₁₂ ≅ᶠ a₁₂' → a₂₃ ≅ᶠ a₂₃' → a₁₃ ≅ᶠ a₁₃'
    → {aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} {aᵀ' : Aᵀ' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃'} → aᵀ ≅ᶠ aᵀ'
    → {C₁ : (z : A₁) → a₁ ≡ z → Set} {C₁' : (z : A₁') → a₁' ≡ z → Set}
      (QC₁ : (y : A₁) (y' : A₁') → y ≅ᶠ y' → (q : a₁ ≡ y) (q' : a₁' ≡ y') → q ≅ᶠ q' → C₁ y q ≡ᶠ C₁' y' q')
    → {C₂ : (z : A₂) → a₂ ≡ z → Set} {C₂' : (z : A₂') → a₂' ≡ z → Set}
      (QC₂ : (y : A₂) (y' : A₂') → y ≅ᶠ y' → (q : a₂ ≡ y) (q' : a₂' ≡ y') → q ≅ᶠ q' → C₂ y q ≡ᶠ C₂' y' q')
    → {C₃ : (z : A₃) → a₃ ≡ z → Set} {C₃' : (z : A₃') → a₃' ≡ z → Set}
      (QC₃ : (y : A₃) (y' : A₃') → y ≅ᶠ y' → (q : a₃ ≡ y) (q' : a₃' ≡ y') → q ≅ᶠ q' → C₃ y q ≡ᶠ C₃' y' q')
    → {C₁₂ : (z₁ : A₁) (z₂ : A₂) (z₁₂ : A₁₂ z₁ z₂) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) → PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂ → C₁ z₁ r₁ → C₂ z₂ r₂ → Set}
      {C₁₂' : (z₁ : A₁') (z₂ : A₂') (z₁₂ : A₁₂' z₁ z₂) (r₁ : a₁' ≡ z₁) (r₂ : a₂' ≡ z₂) → PathOver2 A₁₂' r₁ r₂ a₁₂' z₁₂ → C₁' z₁ r₁ → C₂' z₂ r₂ → Set}
      (QC₁₂ : (y₁ : A₁) (y₁' : A₁') → y₁ ≅ᶠ y₁' → (y₂ : A₂) (y₂' : A₂') → y₂ ≅ᶠ y₂'
             → (y₁₂ : A₁₂ y₁ y₂) (y₁₂' : A₁₂' y₁' y₂') → y₁₂ ≅ᶠ y₁₂'
             → (q₁ : a₁ ≡ y₁) (q₁' : a₁' ≡ y₁') → q₁ ≅ᶠ q₁' → (q₂ : a₂ ≡ y₂) (q₂' : a₂' ≡ y₂') → q₂ ≅ᶠ q₂'
             → (q₁₂ : PathOver2 A₁₂ q₁ q₂ a₁₂ y₁₂) (q₁₂' : PathOver2 A₁₂' q₁' q₂' a₁₂' y₁₂') → q₁₂ ≅ᶠ q₁₂'
             → (c₁ : C₁ y₁ q₁) (c₁' : C₁' y₁' q₁') → c₁ ≅ᶠ c₁' → (c₂ : C₂ y₂ q₂) (c₂' : C₂' y₂' q₂') → c₂ ≅ᶠ c₂'
             → C₁₂ y₁ y₂ y₁₂ q₁ q₂ q₁₂ c₁ c₂ ≡ᶠ C₁₂' y₁' y₂' y₁₂' q₁' q₂' q₁₂' c₁' c₂')
    → {C₂₃ : (z₂ : A₂) (z₃ : A₃) (z₂₃ : A₂₃ z₂ z₃) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) → PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃ → C₂ z₂ r₂ → C₃ z₃ r₃ → Set}
      {C₂₃' : (z₂ : A₂') (z₃ : A₃') (z₂₃ : A₂₃' z₂ z₃) (r₂ : a₂' ≡ z₂) (r₃ : a₃' ≡ z₃) → PathOver2 A₂₃' r₂ r₃ a₂₃' z₂₃ → C₂' z₂ r₂ → C₃' z₃ r₃ → Set}
      (QC₂₃ : (y₂ : A₂) (y₂' : A₂') → y₂ ≅ᶠ y₂' → (y₃ : A₃) (y₃' : A₃') → y₃ ≅ᶠ y₃'
             → (y₂₃ : A₂₃ y₂ y₃) (y₂₃' : A₂₃' y₂' y₃') → y₂₃ ≅ᶠ y₂₃'
             → (q₂ : a₂ ≡ y₂) (q₂' : a₂' ≡ y₂') → q₂ ≅ᶠ q₂' → (q₃ : a₃ ≡ y₃) (q₃' : a₃' ≡ y₃') → q₃ ≅ᶠ q₃'
             → (q₂₃ : PathOver2 A₂₃ q₂ q₃ a₂₃ y₂₃) (q₂₃' : PathOver2 A₂₃' q₂' q₃' a₂₃' y₂₃') → q₂₃ ≅ᶠ q₂₃'
             → (c₂ : C₂ y₂ q₂) (c₂' : C₂' y₂' q₂') → c₂ ≅ᶠ c₂' → (c₃ : C₃ y₃ q₃) (c₃' : C₃' y₃' q₃') → c₃ ≅ᶠ c₃'
             → C₂₃ y₂ y₃ y₂₃ q₂ q₃ q₂₃ c₂ c₃ ≡ᶠ C₂₃' y₂' y₃' y₂₃' q₂' q₃' q₂₃' c₂' c₃')
    → {C₁₃ : (z₁ : A₁) (z₃ : A₃) (z₁₃ : A₁₃ z₁ z₃) (r₁ : a₁ ≡ z₁) (r₃ : a₃ ≡ z₃) → PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃ → C₁ z₁ r₁ → C₃ z₃ r₃ → Set}
      {C₁₃' : (z₁ : A₁') (z₃ : A₃') (z₁₃ : A₁₃' z₁ z₃) (r₁ : a₁' ≡ z₁) (r₃ : a₃' ≡ z₃) → PathOver2 A₁₃' r₁ r₃ a₁₃' z₁₃ → C₁' z₁ r₁ → C₃' z₃ r₃ → Set}
      (QC₁₃ : (y₁ : A₁) (y₁' : A₁') → y₁ ≅ᶠ y₁' → (y₃ : A₃) (y₃' : A₃') → y₃ ≅ᶠ y₃'
             → (y₁₃ : A₁₃ y₁ y₃) (y₁₃' : A₁₃' y₁' y₃') → y₁₃ ≅ᶠ y₁₃'
             → (q₁ : a₁ ≡ y₁) (q₁' : a₁' ≡ y₁') → q₁ ≅ᶠ q₁' → (q₃ : a₃ ≡ y₃) (q₃' : a₃' ≡ y₃') → q₃ ≅ᶠ q₃'
             → (q₁₃ : PathOver2 A₁₃ q₁ q₃ a₁₃ y₁₃) (q₁₃' : PathOver2 A₁₃' q₁' q₃' a₁₃' y₁₃') → q₁₃ ≅ᶠ q₁₃'
             → (c₁ : C₁ y₁ q₁) (c₁' : C₁' y₁' q₁') → c₁ ≅ᶠ c₁' → (c₃ : C₃ y₃ q₃) (c₃' : C₃' y₃' q₃') → c₃ ≅ᶠ c₃'
             → C₁₃ y₁ y₃ y₁₃ q₁ q₃ q₁₃ c₁ c₃ ≡ᶠ C₁₃' y₁' y₃' y₁₃' q₁' q₃' q₁₃' c₁' c₃')
    → {Cᵀ : (z₁ : A₁) (z₂ : A₂) (z₃ : A₃) (z₁₂ : A₁₂ z₁ z₂) (z₂₃ : A₂₃ z₂ z₃) (z₁₃ : A₁₃ z₁ z₃) (zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃) (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) → PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ → (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) (c₃ : C₃ z₃ r₃) → C₁₂ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → C₂₃ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃ → C₁₃ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → Set}
      {Cᵀ' : (z₁ : A₁') (z₂ : A₂') (z₃ : A₃') (z₁₂ : A₁₂' z₁ z₂) (z₂₃ : A₂₃' z₂ z₃) (z₁₃ : A₁₃' z₁ z₃) (zᵀ : Aᵀ' z₁ z₂ z₃ z₁₂ z₂₃ z₁₃) (r₁ : a₁' ≡ z₁) (r₂ : a₂' ≡ z₂) (r₃ : a₃' ≡ z₃) (r₁₂ : PathOver2 A₁₂' r₁ r₂ a₁₂' z₁₂) (r₂₃ : PathOver2 A₂₃' r₂ r₃ a₂₃' z₂₃) (r₁₃ : PathOver2 A₁₃' r₁ r₃ a₁₃' z₁₃) → PO3 Aᵀ' r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ' zᵀ → (c₁ : C₁' z₁ r₁) (c₂ : C₂' z₂ r₂) (c₃ : C₃' z₃ r₃) → C₁₂' z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → C₂₃' z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃ → C₁₃' z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → Set}
      (QCᵀ : (y₁ : A₁) (y₁' : A₁') → y₁ ≅ᶠ y₁'
           → (y₂ : A₂) (y₂' : A₂') → y₂ ≅ᶠ y₂'
           → (y₃ : A₃) (y₃' : A₃') → y₃ ≅ᶠ y₃'
           → (y₁₂ : A₁₂ y₁ y₂) (y₁₂' : A₁₂' y₁' y₂') → y₁₂ ≅ᶠ y₁₂'
           → (y₂₃ : A₂₃ y₂ y₃) (y₂₃' : A₂₃' y₂' y₃') → y₂₃ ≅ᶠ y₂₃'
           → (y₁₃ : A₁₃ y₁ y₃) (y₁₃' : A₁₃' y₁' y₃') → y₁₃ ≅ᶠ y₁₃'
           → (yᵀ : Aᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) (yᵀ' : Aᵀ' y₁' y₂' y₃' y₁₂' y₂₃' y₁₃') → yᵀ ≅ᶠ yᵀ'
           → (q₁ : a₁ ≡ y₁) (q₁' : a₁' ≡ y₁') → q₁ ≅ᶠ q₁'
           → (q₂ : a₂ ≡ y₂) (q₂' : a₂' ≡ y₂') → q₂ ≅ᶠ q₂'
           → (q₃ : a₃ ≡ y₃) (q₃' : a₃' ≡ y₃') → q₃ ≅ᶠ q₃'
           → (q₁₂ : PathOver2 A₁₂ q₁ q₂ a₁₂ y₁₂) (q₁₂' : PathOver2 A₁₂' q₁' q₂' a₁₂' y₁₂') → q₁₂ ≅ᶠ q₁₂'
           → (q₂₃ : PathOver2 A₂₃ q₂ q₃ a₂₃ y₂₃) (q₂₃' : PathOver2 A₂₃' q₂' q₃' a₂₃' y₂₃') → q₂₃ ≅ᶠ q₂₃'
           → (q₁₃ : PathOver2 A₁₃ q₁ q₃ a₁₃ y₁₃) (q₁₃' : PathOver2 A₁₃' q₁' q₃' a₁₃' y₁₃') → q₁₃ ≅ᶠ q₁₃'
           → (qᵀ : PO3 Aᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ aᵀ yᵀ) (qᵀ' : PO3 Aᵀ' q₁' q₂' q₃' q₁₂' q₂₃' q₁₃' aᵀ' yᵀ') → qᵀ ≅ᶠ qᵀ'
           → (c₁ : C₁ y₁ q₁) (c₁' : C₁' y₁' q₁') → c₁ ≅ᶠ c₁'
           → (c₂ : C₂ y₂ q₂) (c₂' : C₂' y₂' q₂') → c₂ ≅ᶠ c₂'
           → (c₃ : C₃ y₃ q₃) (c₃' : C₃' y₃' q₃') → c₃ ≅ᶠ c₃'
           → (c₁₂ : C₁₂ y₁ y₂ y₁₂ q₁ q₂ q₁₂ c₁ c₂) (c₁₂' : C₁₂' y₁' y₂' y₁₂' q₁' q₂' q₁₂' c₁' c₂') → c₁₂ ≅ᶠ c₁₂'
           → (c₂₃ : C₂₃ y₂ y₃ y₂₃ q₂ q₃ q₂₃ c₂ c₃) (c₂₃' : C₂₃' y₂' y₃' y₂₃' q₂' q₃' q₂₃' c₂' c₃') → c₂₃ ≅ᶠ c₂₃'
           → (c₁₃ : C₁₃ y₁ y₃ y₁₃ q₁ q₃ q₁₃ c₁ c₃) (c₁₃' : C₁₃' y₁' y₃' y₁₃' q₁' q₃' q₁₃' c₁' c₃') → c₁₃ ≅ᶠ c₁₃'
           → Cᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ qᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃ ≡ᶠ Cᵀ' y₁' y₂' y₃' y₁₂' y₂₃' y₁₃' yᵀ' q₁' q₂' q₃' q₁₂' q₂₃' q₁₃' qᵀ' c₁' c₂' c₃' c₁₂' c₂₃' c₁₃')
    → {d₁ : C₁ a₁ refl} {d₁' : C₁' a₁' refl} {d₂ : C₂ a₂ refl} {d₂' : C₂' a₂' refl} {d₃ : C₃ a₃ refl} {d₃' : C₃' a₃' refl}
    → d₁ ≅ᶠ d₁' → d₂ ≅ᶠ d₂' → d₃ ≅ᶠ d₃'
    → {d₁₂ : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁ d₂} {d₁₂' : C₁₂' a₁' a₂' a₁₂' refl refl refl d₁' d₂'}
      {d₂₃ : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂ d₃} {d₂₃' : C₂₃' a₂' a₃' a₂₃' refl refl refl d₂' d₃'}
      {d₁₃ : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁ d₃} {d₁₃' : C₁₃' a₁' a₃' a₁₃' refl refl refl d₁' d₃'}
    → d₁₂ ≅ᶠ d₁₂' → d₂₃ ≅ᶠ d₂₃' → d₁₃ ≅ᶠ d₁₃'
    → {dᵀ : Cᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁ d₂ d₃ d₁₂ d₂₃ d₁₃}
      {dᵀ' : Cᵀ' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃' aᵀ' refl refl refl refl refl refl refl d₁' d₂' d₃' d₁₂' d₂₃' d₁₃'} → dᵀ ≅ᶠ dᵀ'
    → {z₁ : A₁} {z₁' : A₁'} {z₂ : A₂} {z₂' : A₂'} {z₃ : A₃} {z₃' : A₃'} → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → z₃ ≅ᶠ z₃'
    → {z₁₂ : A₁₂ z₁ z₂} {z₁₂' : A₁₂' z₁' z₂'} {z₂₃ : A₂₃ z₂ z₃} {z₂₃' : A₂₃' z₂' z₃'} {z₁₃ : A₁₃ z₁ z₃} {z₁₃' : A₁₃' z₁' z₃'}
    → z₁₂ ≅ᶠ z₁₂' → z₂₃ ≅ᶠ z₂₃' → z₁₃ ≅ᶠ z₁₃'
    → {zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃} {zᵀ' : Aᵀ' z₁' z₂' z₃' z₁₂' z₂₃' z₁₃'} → zᵀ ≅ᶠ zᵀ'
    → {r₁ : a₁ ≡ z₁} {r₁' : a₁' ≡ z₁'} {r₂ : a₂ ≡ z₂} {r₂' : a₂' ≡ z₂'} {r₃ : a₃ ≡ z₃} {r₃' : a₃' ≡ z₃'}
    → r₁ ≅ᶠ r₁' → r₂ ≅ᶠ r₂' → r₃ ≅ᶠ r₃'
    → {r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂} {r₁₂' : PathOver2 A₁₂' r₁' r₂' a₁₂' z₁₂'}
      {r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃} {r₂₃' : PathOver2 A₂₃' r₂' r₃' a₂₃' z₂₃'}
      {r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃} {r₁₃' : PathOver2 A₁₃' r₁' r₃' a₁₃' z₁₃'}
    → r₁₂ ≅ᶠ r₁₂' → r₂₃ ≅ᶠ r₂₃' → r₁₃ ≅ᶠ r₁₃'
    → {rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ} {rᵀ' : PO3 Aᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' aᵀ' zᵀ'} → rᵀ ≅ᶠ rᵀ'
    → JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ
      ≅ᶠ JT Aᵀ' aᵀ' C₁' C₂' C₃' C₁₂' C₂₃' C₁₃' Cᵀ' dᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' rᵀ'
JTC reflᶠ reflᶠ reflᶠ Q₁₂ Q₂₃ Q₁₃ Qᵀ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) ea₁₂ ea₂₃ ea₁₃ eaᵀ QC₁ QC₂ QC₃ QC₁₂ QC₂₃ QC₁₃ QCᵀ ed₁ ed₂ ed₃ ed₁₂ ed₂₃ ed₁₃ edᵀ ez₁ ez₂ ez₃ ez₁₂ ez₂₃ ez₁₃ ezᵀ er₁ er₂ er₃ er₁₂ er₂₃ er₁₃ erᵀ with rel≡ Q₁₂ | rel≡ Q₂₃ | rel≡ Q₁₃ | fJ QC₁ | fJ QC₂ | fJ QC₃
JTC reflᶠ reflᶠ reflᶠ Q₁₂ Q₂₃ Q₁₃ Qᵀ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) eaᵀ QC₁ QC₂ QC₃ QC₁₂ QC₂₃ QC₁₃ QCᵀ ed₁ ed₂ ed₃ ed₁₂ ed₂₃ ed₁₃ edᵀ ez₁ ez₂ ez₃ ez₁₂ ez₂₃ ez₁₃ ezᵀ er₁ er₂ er₃ er₁₂ er₂₃ er₁₃ erᵀ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ
  with tri≡ Qᵀ | fJR (λ y₁ y₂ y₁₂ q₁ q₂ q₁₂ c₁ c₂ → QC₁₂ y₁ y₁ ≅refl y₂ y₂ ≅refl y₁₂ y₁₂ ≅refl q₁ q₁ ≅refl q₂ q₂ ≅refl q₁₂ q₁₂ ≅refl c₁ c₁ ≅refl c₂ c₂ ≅refl) | fJR (λ y₂ y₃ y₂₃ q₂ q₃ q₂₃ c₂ c₃ → QC₂₃ y₂ y₂ ≅refl y₃ y₃ ≅refl y₂₃ y₂₃ ≅refl q₂ q₂ ≅refl q₃ q₃ ≅refl q₂₃ q₂₃ ≅refl c₂ c₂ ≅refl c₃ c₃ ≅refl) | fJR (λ y₁ y₃ y₁₃ q₁ q₃ q₁₃ c₁ c₃ → QC₁₃ y₁ y₁ ≅refl y₃ y₃ ≅refl y₁₃ y₁₃ ≅refl q₁ q₁ ≅refl q₃ q₃ ≅refl q₁₃ q₁₃ ≅refl c₁ c₁ ≅refl c₃ c₃ ≅refl)
JTC reflᶠ reflᶠ reflᶠ Q₁₂ Q₂₃ Q₁₃ Qᵀ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) QC₁ QC₂ QC₃ QC₁₂ QC₂₃ QC₁₃ QCᵀ ed₁ ed₂ ed₃ ed₁₂ ed₂₃ ed₁₃ edᵀ ez₁ ez₂ ez₃ ez₁₂ ez₂₃ ez₁₃ ezᵀ er₁ er₂ er₃ er₁₂ er₂₃ er₁₃ erᵀ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ
  with fJT (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ qᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃ → QCᵀ y₁ y₁ ≅refl y₂ y₂ ≅refl y₃ y₃ ≅refl y₁₂ y₁₂ ≅refl y₂₃ y₂₃ ≅refl y₁₃ y₁₃ ≅refl yᵀ yᵀ ≅refl q₁ q₁ ≅refl q₂ q₂ ≅refl q₃ q₃ ≅refl q₁₂ q₁₂ ≅refl q₂₃ q₂₃ ≅refl q₁₃ q₁₃ ≅refl qᵀ qᵀ ≅refl c₁ c₁ ≅refl c₂ c₂ ≅refl c₃ c₃ ≅refl c₁₂ c₁₂ ≅refl c₂₃ c₂₃ ≅refl c₁₃ c₁₃ ≅refl)
JTC reflᶠ reflᶠ reflᶠ Q₁₂ Q₂₃ Q₁₃ Qᵀ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) QC₁ QC₂ QC₃ QC₁₂ QC₂₃ QC₁₃ QCᵀ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ | reflᶠ = hᶠ reflᶠ reflᶠ
