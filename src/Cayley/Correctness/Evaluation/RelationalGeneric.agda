{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The relational interpretation of inverses, transports, composites, and
-- images of paths, computed at generic terms.
--
-- This is the relational counterpart of the computations in
-- Evaluation.Generic and Evaluation.K4Template.
--
-- The operations on paths that the language defines by J interpret
-- relationally as J on the two paths and the path over (JR in
-- Syntax.RelationalModel), with the motives that the model computes: symJR
-- and trJR, over symJ and trJ of Evaluation.K4Template, and TmplR for
-- composition and ap.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.RelationalGeneric where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; coe≅ᶠ)

------------------------------------------------------------------------
-- The relational J-operations.

-- Inverse.
symJR : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {x₁ y₁ : A₁} {x₂ y₂ : A₂} {xᵣ : R x₁ x₂} {yᵣ : R y₁ y₂}
        (q₁ : x₁ ≡ y₁) (q₂ : x₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ xᵣ yᵣ)
      → PathOver2 R (symJ q₁) (symJ q₂) yᵣ xᵣ
symJR R {x₁} {_} {x₂} {_} {xᵣ} q₁ q₂ qᵣ =
  JR R xᵣ (λ w r → w ≡ x₁) (λ w r → w ≡ x₂) (λ w₁ w₂ wᵣ r₁ r₂ rᵣ c₁ c₂ → PathOver2 R c₁ c₂ wᵣ xᵣ) refl q₁ q₂ qᵣ

-- Transport in a relational family.
trJR : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (P₁ : A₁ → Set) (P₂ : A₂ → Set)
       (Pᵣ : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → P₁ a₁ → P₂ a₂ → Set)
       {x₁ y₁ : A₁} {x₂ y₂ : A₂} {xᵣ : R x₁ x₂} {yᵣ : R y₁ y₂} (q₁ : x₁ ≡ y₁) (q₂ : x₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ xᵣ yᵣ)
       {d₁ : P₁ x₁} {d₂ : P₂ x₂} (dᵣ : Pᵣ x₁ x₂ xᵣ d₁ d₂)
     → Pᵣ y₁ y₂ yᵣ (trJ P₁ q₁ d₁) (trJ P₂ q₂ d₂)
trJR R P₁ P₂ Pᵣ {xᵣ = xᵣ} q₁ q₂ qᵣ dᵣ =
  JR R xᵣ (λ w r → P₁ w) (λ w r → P₂ w) (λ w₁ w₂ wᵣ r₁ r₂ rᵣ → Pᵣ w₁ w₂ wᵣ) dᵣ q₁ q₂ qᵣ

------------------------------------------------------------------------
-- The template, at a generic relational point of its universal context.

module TmplR {Ob : Set} (H K : Ob → Ob → Set)
             (m : (a b c : Ob) → H b c → H a b → H a c) (n : (a b c : Ob) → K b c → K a b → K a c)
             (F : (a b : Ob) → H a b → K a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ n a b c (F b c g) (F a b f)) where

  open RelModel {Ob} H K m n F φ

  -- Composition, at generic arguments.
  -- ap along a term with a free variable, at generic arguments.
  -- A coercion, discarded by K.
  coeᴿ≅ : {Γ : Con} {A B : Ty Γ} (e : A ≈ B) (t : Tm Γ A) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂)
        → ⟦ coe e t ⟧tᴿ γᵣ ≅ᶠ ⟦ t ⟧tᴿ γᵣ
  coeᴿ≅ e t γᵣ = coe≅ᶠ _ _
