{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Normal-form evidence respects the conversions of substitutions and terms.
--
-- The exceptions are in modules of their own because of their size: J along
-- a morphism of based path spaces (NormalForms.J), and application along a
-- conversion of Π-types (NormalForms.Lambda).
--
-- As in Syntax.IdentityExtensionGeneric, one level up, over six underlying
-- models (three interpretations and three relational models): each lemma
-- takes the equalities that the underlying models assign to a conversion and
-- to its subderivations, and is proved by matching all of them on reflᶠ
-- (outer K), the evidence's own last.  Function extensionality for outer
-- equality is not used.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Terms where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.NormalForms.Types

------------------------------------------------------------------------
-- Substitution conversions.

-- (X: the domain Δ of a substitution, Y: its codomain Γ.)
module _ {Xₚ X₁ X₂ Yₚ Y₁ Y₂ : Set}
         {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set}
         {Y⊤ : Yₚ → Y₁ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Y⊥ : Yₚ → Y₂ → Set}
         {Xₙ : TB X⊤ Xᵣ X⊥} {Yₙ : TB Y⊤ Yᵣ Y⊥} where

  symSN : {fₚ gₚ : Xₚ → Yₚ} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
          (Pₚ : fₚ ≡ᶠ gₚ) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
          {σ⊤ : SubR X⊤ Y⊤ fₚ f₁} {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {σ⊥ : SubR X⊥ Y⊥ fₚ f₂}
          {τ⊤ : SubR X⊤ Y⊤ gₚ g₁} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {τ⊥ : SubR X⊥ Y⊥ gₚ g₂}
          (P⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ σ⊤ ≡ᶠ τ⊤) (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
          (P⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ σ⊥ ≡ᶠ τ⊥)
          {σₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ σ⊤ σᵣ σ⊥} {τₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ g₁ g₂ τ⊤ τᵣ τ⊥}
        → coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ σₙ ≡ᶠ τₙ
        → coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} (symᶠ Pₚ) (symᶠ P₁) (symᶠ P₂)
                (symS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ P⊤) (symS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ Pᵣ) (symS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ P⊥) τₙ
          ≡ᶠ σₙ
  symSN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E = symᶠ E

  trSN : {fₚ gₚ hₚ : Xₚ → Yₚ} {f₁ g₁ h₁ : X₁ → Y₁} {f₂ g₂ h₂ : X₂ → Y₂}
         (Pₚ : fₚ ≡ᶠ gₚ) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (Qₚ : gₚ ≡ᶠ hₚ) (Q₁ : g₁ ≡ᶠ h₁) (Q₂ : g₂ ≡ᶠ h₂)
         {σ⊤ : SubR X⊤ Y⊤ fₚ f₁} {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {σ⊥ : SubR X⊥ Y⊥ fₚ f₂}
         {τ⊤ : SubR X⊤ Y⊤ gₚ g₁} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {τ⊥ : SubR X⊥ Y⊥ gₚ g₂}
         {ρ⊤ : SubR X⊤ Y⊤ hₚ h₁} {ρᵣ : SubR Xᵣ Yᵣ h₁ h₂} {ρ⊥ : SubR X⊥ Y⊥ hₚ h₂}
         (P⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ σ⊤ ≡ᶠ τ⊤) (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
         (P⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ σ⊥ ≡ᶠ τ⊥)
         (Q⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Qₚ Q₁ τ⊤ ≡ᶠ ρ⊤) (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q₁ Q₂ τᵣ ≡ᶠ ρᵣ)
         (Q⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Qₚ Q₂ τ⊥ ≡ᶠ ρ⊥)
         {σₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ σ⊤ σᵣ σ⊥} {τₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ g₁ g₂ τ⊤ τᵣ τ⊥}
         {ρₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ hₚ h₁ h₂ ρ⊤ ρᵣ ρ⊥}
       → coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ σₙ ≡ᶠ τₙ → coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} Qₚ Q₁ Q₂ Q⊤ Qᵣ Q⊥ τₙ ≡ᶠ ρₙ
       → coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} (trᶠ Pₚ Qₚ) (trᶠ P₁ Q₁) (trᶠ P₂ Q₂)
               (trS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ Qₚ Q₁ P⊤ Q⊤) (trS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ Q₁ Q₂ Pᵣ Qᵣ)
               (trS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ Qₚ Q₂ P⊥ Q⊥) σₙ
         ≡ᶠ ρₙ
  trSN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  ,oCN : {fₚ gₚ : Xₚ → Yₚ} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
         (Pₚ : fₚ ≡ᶠ gₚ) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
         {σ⊤ : SubR X⊤ Y⊤ fₚ f₁} {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {σ⊥ : SubR X⊥ Y⊥ fₚ f₂}
         {τ⊤ : SubR X⊤ Y⊤ gₚ g₁} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {τ⊥ : SubR X⊥ Y⊥ gₚ g₂}
         (P⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ σ⊤ ≡ᶠ τ⊤) (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
         (P⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ σ⊥ ≡ᶠ τ⊥)
         {σₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ σ⊤ σᵣ σ⊥} {τₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ g₁ g₂ τ⊤ τᵣ τ⊥}
         (Pₙ : coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ σₙ ≡ᶠ τₙ)
         {O : Set} {aₚ : Xₚ → O} {a₁ : X₁ → O} {a₂ : X₂ → O}
         (a⊤ : ObR {Xᵣ = X⊤} aₚ a₁) (aᵣ : ObR {Xᵣ = Xᵣ} a₁ a₂) (a⊥ : ObR {Xᵣ = X⊥} aₚ a₂) (aₙ : ObN {Xₙ = Xₙ} a⊤ aᵣ a⊥)
         (W⊤ : coeS {Xᵣ = X⊤} {Yᵣ = ΣR Y⊤ (OR Y⊤ {O})} (apᶠ (λ f γ → f γ , aₚ γ) Pₚ) (apᶠ (λ f γ → f γ , a₁ γ) P₁)
                    (λ xₚ x₁ x⊤ → σ⊤ xₚ x₁ x⊤ , a⊤ xₚ x₁ x⊤) ≡ᶠ (λ xₚ x₁ x⊤ → τ⊤ xₚ x₁ x⊤ , a⊤ xₚ x₁ x⊤))
         (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (OR Yᵣ {O})} (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₂ γ) P₂)
                    (λ x₁ x₂ xᵣ → σᵣ x₁ x₂ xᵣ , aᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → τᵣ x₁ x₂ xᵣ , aᵣ x₁ x₂ xᵣ))
         (W⊥ : coeS {Xᵣ = X⊥} {Yᵣ = ΣR Y⊥ (OR Y⊥ {O})} (apᶠ (λ f γ → f γ , aₚ γ) Pₚ) (apᶠ (λ f γ → f γ , a₂ γ) P₂)
                    (λ xₚ x₂ x⊥ → σ⊥ xₚ x₂ x⊥ , a⊥ xₚ x₂ x⊥) ≡ᶠ (λ xₚ x₂ x⊥ → τ⊥ xₚ x₂ x⊥ , a⊥ xₚ x₂ x⊥))
       → coeSN {Xₙ = Xₙ} {Yₙ = ΣNo Yₙ {O}} (apᶠ (λ f γ → f γ , aₚ γ) Pₚ) (apᶠ (λ f γ → f γ , a₁ γ) P₁)
               (apᶠ (λ f γ → f γ , a₂ γ) P₂) W⊤ Wᵣ W⊥
               (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → σₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ , aₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
         ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → τₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ , aₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
  ,oCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ a⊤ aᵣ a⊥ aₙ reflᶠ reflᶠ reflᶠ = reflᶠ

  ,o∘N : {O : Set} {uₚ vₚ : Xₚ → O} {u₁ v₁ : X₁ → O} {u₂ v₂ : X₂ → O}
         (hₚ : Xₚ → Yₚ) (h₁ : X₁ → Y₁) (h₂ : X₂ → Y₂)
         (h⊤ : SubR X⊤ Y⊤ hₚ h₁) (hᵣ : SubR Xᵣ Yᵣ h₁ h₂) (h⊥ : SubR X⊥ Y⊥ hₚ h₂)
         (hₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ hₚ h₁ h₂ h⊤ hᵣ h⊥)
         (pₚ : uₚ ≡ᶠ vₚ) (p₁ : u₁ ≡ᶠ v₁) (p₂ : u₂ ≡ᶠ v₂)
         {u⊤ : ObR {Xᵣ = X⊤} uₚ u₁} {uᵣ : ObR {Xᵣ = Xᵣ} u₁ u₂} {u⊥ : ObR {Xᵣ = X⊥} uₚ u₂}
         {v⊤ : ObR {Xᵣ = X⊤} vₚ v₁} {vᵣ : ObR {Xᵣ = Xᵣ} v₁ v₂} {v⊥ : ObR {Xᵣ = X⊥} vₚ v₂}
         (U⊤ : coeO pₚ p₁ u⊤ ≡ᶠ v⊤) (Uᵣ : coeO p₁ p₂ uᵣ ≡ᶠ vᵣ) (U⊥ : coeO pₚ p₂ u⊥ ≡ᶠ v⊥)
         {uₙ : ObN {Xₙ = Xₙ} u⊤ uᵣ u⊥} {vₙ : ObN {Xₙ = Xₙ} v⊤ vᵣ v⊥}
         (Uₙ : coeON {Xₙ = Xₙ} pₚ p₁ p₂ U⊤ Uᵣ U⊥ uₙ ≡ᶠ vₙ)
         (W⊤ : coeS {Xᵣ = X⊤} {Yᵣ = ΣR Y⊤ (OR Y⊤ {O})} (apᶠ (λ f γ → hₚ γ , f γ) pₚ) (apᶠ (λ f γ → h₁ γ , f γ) p₁)
                    (λ xₚ x₁ x⊤ → h⊤ xₚ x₁ x⊤ , u⊤ xₚ x₁ x⊤) ≡ᶠ (λ xₚ x₁ x⊤ → h⊤ xₚ x₁ x⊤ , v⊤ xₚ x₁ x⊤))
         (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (OR Yᵣ {O})} (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₂ γ , f γ) p₂)
                    (λ x₁ x₂ xᵣ → hᵣ x₁ x₂ xᵣ , uᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → hᵣ x₁ x₂ xᵣ , vᵣ x₁ x₂ xᵣ))
         (W⊥ : coeS {Xᵣ = X⊥} {Yᵣ = ΣR Y⊥ (OR Y⊥ {O})} (apᶠ (λ f γ → hₚ γ , f γ) pₚ) (apᶠ (λ f γ → h₂ γ , f γ) p₂)
                    (λ xₚ x₂ x⊥ → h⊥ xₚ x₂ x⊥ , u⊥ xₚ x₂ x⊥) ≡ᶠ (λ xₚ x₂ x⊥ → h⊥ xₚ x₂ x⊥ , v⊥ xₚ x₂ x⊥))
       → coeSN {Xₙ = Xₙ} {Yₙ = ΣNo Yₙ {O}} (apᶠ (λ f γ → hₚ γ , f γ) pₚ) (apᶠ (λ f γ → h₁ γ , f γ) p₁)
               (apᶠ (λ f γ → h₂ γ , f γ) p₂) W⊤ Wᵣ W⊥
               (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → hₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ , uₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
         ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → hₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ , vₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
  ,o∘N hₚ h₁ h₂ h⊤ hᵣ h⊥ hₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ,CN : (FAₚ : Yₚ → Set) (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set)
        (RA⊤ : RelF Y⊤ FAₚ FA₁) (RAᵣ : RelF Yᵣ FA₁ FA₂) (RA⊥ : RelF Y⊥ FAₚ FA₂) (NA : NFF Y⊤ Yᵣ Y⊥ Yₙ RA⊤ RAᵣ RA⊥)
        {fₚ gₚ : Xₚ → Yₚ} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
        (Pₚ : fₚ ≡ᶠ gₚ) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
        {σ⊤ : SubR X⊤ Y⊤ fₚ f₁} {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {σ⊥ : SubR X⊥ Y⊥ fₚ f₂}
        {τ⊤ : SubR X⊤ Y⊤ gₚ g₁} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {τ⊥ : SubR X⊥ Y⊥ gₚ g₂}
        (P⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ σ⊤ ≡ᶠ τ⊤) (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
        (P⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ σ⊥ ≡ᶠ τ⊥)
        {σₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ σ⊤ σᵣ σ⊥} {τₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ g₁ g₂ τ⊤ τᵣ τ⊥}
        (Pₙ : coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ σₙ ≡ᶠ τₙ)
        {tₚ : (x : Xₚ) → FAₚ (fₚ x)} {t₁ : (x : X₁) → FA₁ (f₁ x)} {t₂ : (x : X₂) → FA₂ (f₂ x)}
        {tₚ' : (x : Xₚ) → FAₚ (gₚ x)} {t₁' : (x : X₁) → FA₁ (g₁ x)} {t₂' : (x : X₂) → FA₂ (g₂ x)}
        (Tₚ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FAₚ (f γ)) Pₚ) x) (tₚ x)) ≡ᶠ tₚ')
        (T₁ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₁ (f γ)) P₁) x) (t₁ x)) ≡ᶠ t₁')
        (T₂ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₂ (f γ)) P₂) x) (t₂ x)) ≡ᶠ t₂')
        {t⊤ : TmR X⊤ (λ xₚ x₁ x⊤ → RA⊤ (fₚ xₚ) (f₁ x₁) (σ⊤ xₚ x₁ x⊤)) tₚ t₁}
        {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → RAᵣ (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ)) t₁ t₂}
        {t⊥ : TmR X⊥ (λ xₚ x₂ x⊥ → RA⊥ (fₚ xₚ) (f₂ x₂) (σ⊥ xₚ x₂ x⊥)) tₚ t₂}
        {t⊤' : TmR X⊤ (λ xₚ x₁ x⊤ → RA⊤ (gₚ xₚ) (g₁ x₁) (τ⊤ xₚ x₁ x⊤)) tₚ' t₁'}
        {tᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ → RAᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ)) t₁' t₂'}
        {t⊥' : TmR X⊥ (λ xₚ x₂ x⊥ → RA⊥ (gₚ xₚ) (g₂ x₂) (τ⊥ xₚ x₂ x⊥)) tₚ' t₂'}
        (T⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → RA⊤ (gₚ xₚ) (g₁ x₁) (τ⊤ xₚ x₁ x⊤)} Tₚ T₁
                   (λ xₚ x₁ x⊤ → coeᶠ (hap5 (sR {Yᵣ = X⊤} {Xᵣ = Y⊤} FAₚ FA₁ RA⊤ Pₚ P₁ P⊤) xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤))
              ≡ᶠ t⊤')
        (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RAᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ)} T₁ T₂
                   (λ x₁ x₂ xᵣ → coeᶠ (hap5 (sR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} FA₁ FA₂ RAᵣ P₁ P₂ Pᵣ) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ))
              ≡ᶠ tᵣ')
        (T⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → RA⊥ (gₚ xₚ) (g₂ x₂) (τ⊥ xₚ x₂ x⊥)} Tₚ T₂
                   (λ xₚ x₂ x⊥ → coeᶠ (hap5 (sR {Yᵣ = X⊥} {Xᵣ = Y⊥} FAₚ FA₂ RA⊥ Pₚ P₂ P⊥) xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥))
              ≡ᶠ t⊥')
        {tₙ : TmN (subN NA fₚ f₁ f₂ σ⊤ σᵣ σ⊥ σₙ) tₚ t₁ t₂ t⊤ tᵣ t⊥}
        {tₙ' : TmN (subN NA gₚ g₁ g₂ τ⊤ τᵣ τ⊥ τₙ) tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
        (Tₙ : coeTN {N = subN NA gₚ g₁ g₂ τ⊤ τᵣ τ⊥ τₙ} Tₚ T₁ T₂ T⊤ Tᵣ T⊥
                    (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                       coeᶠ (hapN (sN {Y⊤ = X⊤} {Yᵣ = Xᵣ} {Y⊥ = X⊥} {X⊤ = Y⊤} {Xᵣ = Yᵣ} {X⊥ = Y⊥} {Yₙ = Xₙ} {Xₙ = Yₙ}
                                      FAₚ FA₁ FA₂ RA⊤ RAᵣ RA⊥ NA Pₚ P₁ P₂ P⊤ Pᵣ P⊥ Pₙ)
                                  xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ xₚ) (t₁ x₁) (t₂ x₂) (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                            (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
              ≡ᶠ tₙ')
        (Lₚ : (λ x → fₚ x , tₚ x) ≡ᶠ (λ x → gₚ x , tₚ' x)) (L₁ : (λ x → f₁ x , t₁ x) ≡ᶠ (λ x → g₁ x , t₁' x))
        (L₂ : (λ x → f₂ x , t₂ x) ≡ᶠ (λ x → g₂ x , t₂' x))
        (L⊤ : coeS {Xᵣ = X⊤} {Yᵣ = ΣR Y⊤ RA⊤} Lₚ L₁ (λ xₚ x₁ x⊤ → σ⊤ xₚ x₁ x⊤ , t⊤ xₚ x₁ x⊤)
              ≡ᶠ (λ xₚ x₁ x⊤ → τ⊤ xₚ x₁ x⊤ , t⊤' xₚ x₁ x⊤))
        (Lᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ RAᵣ} L₁ L₂ (λ x₁ x₂ xᵣ → σᵣ x₁ x₂ xᵣ , tᵣ x₁ x₂ xᵣ)
              ≡ᶠ (λ x₁ x₂ xᵣ → τᵣ x₁ x₂ xᵣ , tᵣ' x₁ x₂ xᵣ))
        (L⊥ : coeS {Xᵣ = X⊥} {Yᵣ = ΣR Y⊥ RA⊥} Lₚ L₂ (λ xₚ x₂ x⊥ → σ⊥ xₚ x₂ x⊥ , t⊥ xₚ x₂ x⊥)
              ≡ᶠ (λ xₚ x₂ x⊥ → τ⊥ xₚ x₂ x⊥ , t⊥' xₚ x₂ x⊥))
      → coeSN {Xₙ = Xₙ} {Yₙ = ΣN Yₙ NA} Lₚ L₁ L₂ L⊤ Lᵣ L⊥
              (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → σₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ , tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
        ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → τₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ , tₙ' xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
  ,CN FAₚ FA₁ FA₂ RA⊤ RAᵣ RA⊥ NA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- Composition of substitutions (X: Θ, Y: Δ, Z: Γ).
module _ {Xₚ X₁ X₂ Yₚ Y₁ Y₂ Zₚ Z₁ Z₂ : Set}
         {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set}
         {Y⊤ : Yₚ → Y₁ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Y⊥ : Yₚ → Y₂ → Set}
         {Z⊤ : Zₚ → Z₁ → Set} {Zᵣ : Z₁ → Z₂ → Set} {Z⊥ : Zₚ → Z₂ → Set}
         {Xₙ : TB X⊤ Xᵣ X⊥} {Yₙ : TB Y⊤ Yᵣ Y⊥} {Zₙ : TB Z⊤ Zᵣ Z⊥} where

  ∘CN : {fₚ fₚ' : Yₚ → Zₚ} {f₁ f₁' : Y₁ → Z₁} {f₂ f₂' : Y₂ → Z₂}
        (Pₚ : fₚ ≡ᶠ fₚ') (P₁ : f₁ ≡ᶠ f₁') (P₂ : f₂ ≡ᶠ f₂')
        {σ⊤ : SubR Y⊤ Z⊤ fₚ f₁} {σᵣ : SubR Yᵣ Zᵣ f₁ f₂} {σ⊥ : SubR Y⊥ Z⊥ fₚ f₂}
        {σ⊤' : SubR Y⊤ Z⊤ fₚ' f₁'} {σᵣ' : SubR Yᵣ Zᵣ f₁' f₂'} {σ⊥' : SubR Y⊥ Z⊥ fₚ' f₂'}
        (P⊤ : coeS {Xᵣ = Y⊤} {Yᵣ = Z⊤} Pₚ P₁ σ⊤ ≡ᶠ σ⊤') (Pᵣ : coeS {Xᵣ = Yᵣ} {Yᵣ = Zᵣ} P₁ P₂ σᵣ ≡ᶠ σᵣ')
        (P⊥ : coeS {Xᵣ = Y⊥} {Yᵣ = Z⊥} Pₚ P₂ σ⊥ ≡ᶠ σ⊥')
        {σₙ : SubN Y⊤ Yᵣ Y⊥ Z⊤ Zᵣ Z⊥ Yₙ Zₙ fₚ f₁ f₂ σ⊤ σᵣ σ⊥} {σₙ' : SubN Y⊤ Yᵣ Y⊥ Z⊤ Zᵣ Z⊥ Yₙ Zₙ fₚ' f₁' f₂' σ⊤' σᵣ' σ⊥'}
        (Pₙ : coeSN {Xₙ = Yₙ} {Yₙ = Zₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ σₙ ≡ᶠ σₙ')
        {gₚ gₚ' : Xₚ → Yₚ} {g₁ g₁' : X₁ → Y₁} {g₂ g₂' : X₂ → Y₂}
        (Qₚ : gₚ ≡ᶠ gₚ') (Q₁ : g₁ ≡ᶠ g₁') (Q₂ : g₂ ≡ᶠ g₂')
        {τ⊤ : SubR X⊤ Y⊤ gₚ g₁} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {τ⊥ : SubR X⊥ Y⊥ gₚ g₂}
        {τ⊤' : SubR X⊤ Y⊤ gₚ' g₁'} {τᵣ' : SubR Xᵣ Yᵣ g₁' g₂'} {τ⊥' : SubR X⊥ Y⊥ gₚ' g₂'}
        (Q⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Qₚ Q₁ τ⊤ ≡ᶠ τ⊤') (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q₁ Q₂ τᵣ ≡ᶠ τᵣ')
        (Q⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Qₚ Q₂ τ⊥ ≡ᶠ τ⊥')
        {τₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ g₁ g₂ τ⊤ τᵣ τ⊥} {τₙ' : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ' g₁' g₂' τ⊤' τᵣ' τ⊥'}
        (Qₙ : coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} Qₚ Q₁ Q₂ Q⊤ Qᵣ Q⊥ τₙ ≡ᶠ τₙ')
        (Wₚ : (λ x → fₚ (gₚ x)) ≡ᶠ (λ x → fₚ' (gₚ' x))) (W₁ : (λ x → f₁ (g₁ x)) ≡ᶠ (λ x → f₁' (g₁' x)))
        (W₂ : (λ x → f₂ (g₂ x)) ≡ᶠ (λ x → f₂' (g₂' x)))
        (W⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Z⊤} Wₚ W₁ (λ xₚ x₁ x⊤ → σ⊤ (gₚ xₚ) (g₁ x₁) (τ⊤ xₚ x₁ x⊤))
              ≡ᶠ (λ xₚ x₁ x⊤ → σ⊤' (gₚ' xₚ) (g₁' x₁) (τ⊤' xₚ x₁ x⊤)))
        (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Zᵣ} W₁ W₂ (λ x₁ x₂ xᵣ → σᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ))
              ≡ᶠ (λ x₁ x₂ xᵣ → σᵣ' (g₁' x₁) (g₂' x₂) (τᵣ' x₁ x₂ xᵣ)))
        (W⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Z⊥} Wₚ W₂ (λ xₚ x₂ x⊥ → σ⊥ (gₚ xₚ) (g₂ x₂) (τ⊥ xₚ x₂ x⊥))
              ≡ᶠ (λ xₚ x₂ x⊥ → σ⊥' (gₚ' xₚ) (g₂' x₂) (τ⊥' xₚ x₂ x⊥)))
      → coeSN {Xₙ = Xₙ} {Yₙ = Zₙ} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
              (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → σₙ (gₚ xₚ) (g₁ x₁) (g₂ x₂) (τ⊤ xₚ x₁ x⊤) (τᵣ x₁ x₂ xᵣ) (τ⊥ xₚ x₂ x⊥)
                                           (τₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
        ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → σₙ' (gₚ' xₚ) (g₁' x₁) (g₂' x₂) (τ⊤' xₚ x₁ x⊤) (τᵣ' x₁ x₂ xᵣ) (τ⊥' xₚ x₂ x⊥)
                                            (τₙ' xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
  ∘CN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  reflVN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
           {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂} {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥}
           (aₚ : (x : Xₚ) → Fₚ x) (a₁ : (x : X₁) → F₁ x) (a₂ : (x : X₂) → F₂ x)
           (a⊤ : TmR X⊤ RA⊤ aₚ a₁) (aᵣ : TmR Xᵣ RAᵣ a₁ a₂) (a⊥ : TmR X⊥ RA⊥ aₚ a₂) (aₙ : TmN NA aₚ a₁ a₂ a⊤ aᵣ a⊥)
           (Eₚ : (λ x → aₚ x ≡ aₚ x) ≡ᶠ (λ x → aₚ x ≡ aₚ x)) (E₁ : (λ x → a₁ x ≡ a₁ x) ≡ᶠ (λ x → a₁ x ≡ a₁ x))
           (E₂ : (λ x → a₂ x ≡ a₂ x) ≡ᶠ (λ x → a₂ x ≡ a₂ x))
           (E⊤ : _≡ᶠ_ {A = RelF X⊤ (λ x → aₚ x ≡ aₚ x) (λ x → a₁ x ≡ a₁ x)}
                      (λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (RA⊤ xₚ x₁ x⊤) qₚ q₁ (a⊤ xₚ x₁ x⊤) (a⊤ xₚ x₁ x⊤))
                      (rx Eₚ E₁ (λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (RA⊤ xₚ x₁ x⊤) qₚ q₁ (a⊤ xₚ x₁ x⊤) (a⊤ xₚ x₁ x⊤))))
           (Eᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → a₁ x ≡ a₁ x) (λ x → a₂ x ≡ a₂ x)}
                      (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RAᵣ x₁ x₂ xᵣ) q₁ q₂ (aᵣ x₁ x₂ xᵣ) (aᵣ x₁ x₂ xᵣ))
                      (rx E₁ E₂ (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RAᵣ x₁ x₂ xᵣ) q₁ q₂ (aᵣ x₁ x₂ xᵣ) (aᵣ x₁ x₂ xᵣ))))
           (E⊥ : _≡ᶠ_ {A = RelF X⊥ (λ x → aₚ x ≡ aₚ x) (λ x → a₂ x ≡ a₂ x)}
                      (λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (RA⊥ xₚ x₂ x⊥) qₚ q₂ (a⊥ xₚ x₂ x⊥) (a⊥ xₚ x₂ x⊥))
                      (rx Eₚ E₂ (λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (RA⊥ xₚ x₂ x⊥) qₚ q₂ (a⊥ xₚ x₂ x⊥) (a⊥ xₚ x₂ x⊥))))
           (Eₙ : IdN NA aₙ aₙ ≡ᶠ exN Eₚ E₁ E₂ E⊤ Eᵣ E⊥ (IdN NA aₙ aₙ))
           (Wₚ : _≡ᶠ_ {A = Xₚ → Σ (Σ Xₚ Fₚ) (λ p → aₚ (fst p) ≡ snd p)}
                      (λ x → (x , aₚ x) , refl) (λ x → (x , aₚ x) , coeᶠ (hap Eₚ x) refl))
           (W₁ : _≡ᶠ_ {A = X₁ → Σ (Σ X₁ F₁) (λ p → a₁ (fst p) ≡ snd p)}
                      (λ x → (x , a₁ x) , refl) (λ x → (x , a₁ x) , coeᶠ (hap E₁ x) refl))
           (W₂ : _≡ᶠ_ {A = X₂ → Σ (Σ X₂ F₂) (λ p → a₂ (fst p) ≡ snd p)}
                      (λ x → (x , a₂ x) , refl) (λ x → (x , a₂ x) , coeᶠ (hap E₂ x) refl))
           (W⊤ : coeS {Xᵣ = X⊤} {Yᵣ = ΣVR X⊤ RA⊤ a⊤} Wₚ W₁ (λ xₚ x₁ x⊤ → (x⊤ , a⊤ xₚ x₁ x⊤) , refl)
                 ≡ᶠ (λ xₚ x₁ x⊤ → (x⊤ , a⊤ xₚ x₁ x⊤) , coeᶠ (hap5 E⊤ xₚ x₁ x⊤ refl refl) refl))
           (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣVR Xᵣ RAᵣ aᵣ} W₁ W₂ (λ x₁ x₂ xᵣ → (xᵣ , aᵣ x₁ x₂ xᵣ) , refl)
                 ≡ᶠ (λ x₁ x₂ xᵣ → (xᵣ , aᵣ x₁ x₂ xᵣ) , coeᶠ (hap5 Eᵣ x₁ x₂ xᵣ refl refl) refl))
           (W⊥ : coeS {Xᵣ = X⊥} {Yᵣ = ΣVR X⊥ RA⊥ a⊥} Wₚ W₂ (λ xₚ x₂ x⊥ → (x⊥ , a⊥ xₚ x₂ x⊥) , refl)
                 ≡ᶠ (λ xₚ x₂ x⊥ → (x⊥ , a⊥ xₚ x₂ x⊥) , coeᶠ (hap5 E⊥ xₚ x₂ x⊥ refl refl) refl))
         → coeSN {Xₙ = Xₙ} {Yₙ = ΣVN Xₙ NA aₙ} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                 (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → (xₙ , aₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) , refl)
           ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → (xₙ , aₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
                                        , coeᶠ (hapN Eₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ refl refl refl refl refl refl) refl)
  reflVN aₚ a₁ a₂ a⊤ aᵣ a⊥ aₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Term conversions.

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  symTN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
          {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂} {N : NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥}
          {sₚ tₚ : (x : Xₚ) → Fₚ x} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
          (Pₚ : sₚ ≡ᶠ tₚ) (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂)
          {s⊤ : TmR X⊤ R⊤ sₚ s₁} {sᵣ : TmR Xᵣ Rᵣ s₁ s₂} {s⊥ : TmR X⊥ R⊥ sₚ s₂}
          {t⊤ : TmR X⊤ R⊤ tₚ t₁} {tᵣ : TmR Xᵣ Rᵣ t₁ t₂} {t⊥ : TmR X⊥ R⊥ tₚ t₂}
          (P⊤ : coeT {Xᵣ = X⊤} {R = R⊤} Pₚ P₁ s⊤ ≡ᶠ t⊤) (Pᵣ : coeT {Xᵣ = Xᵣ} {R = Rᵣ} P₁ P₂ sᵣ ≡ᶠ tᵣ)
          (P⊥ : coeT {Xᵣ = X⊥} {R = R⊥} Pₚ P₂ s⊥ ≡ᶠ t⊥)
          {sₙ : TmN N sₚ s₁ s₂ s⊤ sᵣ s⊥} {tₙ : TmN N tₚ t₁ t₂ t⊤ tᵣ t⊥}
        → coeTN {N = N} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ sₙ ≡ᶠ tₙ
        → coeTN {N = N} (symᶠ Pₚ) (symᶠ P₁) (symᶠ P₂) (symT {Xᵣ = X⊤} {R = R⊤} Pₚ P₁ P⊤) (symT {Xᵣ = Xᵣ} {R = Rᵣ} P₁ P₂ Pᵣ)
                (symT {Xᵣ = X⊥} {R = R⊥} Pₚ P₂ P⊥) tₙ ≡ᶠ sₙ
  symTN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E = symᶠ E

  trTN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
         {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂} {N : NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥}
         {sₚ tₚ uₚ : (x : Xₚ) → Fₚ x} {s₁ t₁ u₁ : (x : X₁) → F₁ x} {s₂ t₂ u₂ : (x : X₂) → F₂ x}
         (Pₚ : sₚ ≡ᶠ tₚ) (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂) (Qₚ : tₚ ≡ᶠ uₚ) (Q₁ : t₁ ≡ᶠ u₁) (Q₂ : t₂ ≡ᶠ u₂)
         {s⊤ : TmR X⊤ R⊤ sₚ s₁} {sᵣ : TmR Xᵣ Rᵣ s₁ s₂} {s⊥ : TmR X⊥ R⊥ sₚ s₂}
         {t⊤ : TmR X⊤ R⊤ tₚ t₁} {tᵣ : TmR Xᵣ Rᵣ t₁ t₂} {t⊥ : TmR X⊥ R⊥ tₚ t₂}
         {u⊤ : TmR X⊤ R⊤ uₚ u₁} {uᵣ : TmR Xᵣ Rᵣ u₁ u₂} {u⊥ : TmR X⊥ R⊥ uₚ u₂}
         (P⊤ : coeT {Xᵣ = X⊤} {R = R⊤} Pₚ P₁ s⊤ ≡ᶠ t⊤) (Pᵣ : coeT {Xᵣ = Xᵣ} {R = Rᵣ} P₁ P₂ sᵣ ≡ᶠ tᵣ)
         (P⊥ : coeT {Xᵣ = X⊥} {R = R⊥} Pₚ P₂ s⊥ ≡ᶠ t⊥)
         (Q⊤ : coeT {Xᵣ = X⊤} {R = R⊤} Qₚ Q₁ t⊤ ≡ᶠ u⊤) (Qᵣ : coeT {Xᵣ = Xᵣ} {R = Rᵣ} Q₁ Q₂ tᵣ ≡ᶠ uᵣ)
         (Q⊥ : coeT {Xᵣ = X⊥} {R = R⊥} Qₚ Q₂ t⊥ ≡ᶠ u⊥)
         {sₙ : TmN N sₚ s₁ s₂ s⊤ sᵣ s⊥} {tₙ : TmN N tₚ t₁ t₂ t⊤ tᵣ t⊥} {uₙ : TmN N uₚ u₁ u₂ u⊤ uᵣ u⊥}
       → coeTN {N = N} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ sₙ ≡ᶠ tₙ → coeTN {N = N} Qₚ Q₁ Q₂ Q⊤ Qᵣ Q⊥ tₙ ≡ᶠ uₙ
       → coeTN {N = N} (trᶠ Pₚ Qₚ) (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) (trT {Xᵣ = X⊤} {R = R⊤} Pₚ P₁ Qₚ Q₁ P⊤ Q⊤)
               (trT {Xᵣ = Xᵣ} {R = Rᵣ} P₁ P₂ Q₁ Q₂ Pᵣ Qᵣ) (trT {Xᵣ = X⊥} {R = R⊥} Pₚ P₂ Qₚ Q₂ P⊥ Q⊥) sₙ ≡ᶠ uₙ
  trTN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  coeIrrN : {Fₚ Gₚ : Xₚ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
            (pₚ qₚ : Fₚ ≡ᶠ Gₚ) (p₁ q₁ : F₁ ≡ᶠ G₁) (p₂ q₂ : F₂ ≡ᶠ G₂)
            {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
            {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
            (P⊤ : RA⊤ ≡ᶠ rx pₚ p₁ RB⊤) (Q⊤ : RA⊤ ≡ᶠ rx qₚ q₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx p₁ p₂ RBᵣ) (Qᵣ : RAᵣ ≡ᶠ rx q₁ q₂ RBᵣ)
            (P⊥ : RA⊥ ≡ᶠ rx pₚ p₂ RB⊥) (Q⊥ : RA⊥ ≡ᶠ rx qₚ q₂ RB⊥)
            {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥} {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥}
            (Pₙ : NA ≡ᶠ exN pₚ p₁ p₂ P⊤ Pᵣ P⊥ NB) (Qₙ : NA ≡ᶠ exN qₚ q₁ q₂ Q⊤ Qᵣ Q⊥ NB)
            {tₚ : (x : Xₚ) → Fₚ x} {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x}
            {t⊤ : TmR X⊤ RA⊤ tₚ t₁} {tᵣ : TmR Xᵣ RAᵣ t₁ t₂} {t⊥ : TmR X⊥ RA⊥ tₚ t₂}
            (tₙ : TmN NA tₚ t₁ t₂ t⊤ tᵣ t⊥)
            (Wₚ : (λ x → coeᶠ (hap pₚ x) (tₚ x)) ≡ᶠ (λ x → coeᶠ (hap qₚ x) (tₚ x)))
            (W₁ : (λ x → coeᶠ (hap p₁ x) (t₁ x)) ≡ᶠ (λ x → coeᶠ (hap q₁ x) (t₁ x)))
            (W₂ : (λ x → coeᶠ (hap p₂ x) (t₂ x)) ≡ᶠ (λ x → coeᶠ (hap q₂ x) (t₂ x)))
            (W⊤ : coeT {Xᵣ = X⊤} {R = RB⊤} Wₚ W₁ (λ xₚ x₁ x⊤ → coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤))
                  ≡ᶠ (λ xₚ x₁ x⊤ → coeᶠ (hap5 Q⊤ xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤)))
            (Wᵣ : coeT {Xᵣ = Xᵣ} {R = RBᵣ} W₁ W₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ))
                  ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))
            (W⊥ : coeT {Xᵣ = X⊥} {R = RB⊥} Wₚ W₂ (λ xₚ x₂ x⊥ → coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥))
                  ≡ᶠ (λ xₚ x₂ x⊥ → coeᶠ (hap5 Q⊥ xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥)))
          → coeTN {N = NB} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                  (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → coeᶠ (hapN Pₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ xₚ) (t₁ x₁) (t₂ x₂)
                                                       (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                                                 (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
            ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → coeᶠ (hapN Qₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ xₚ) (t₁ x₁) (t₂ x₂)
                                                       (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                                                 (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
  coeIrrN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tₙ
          reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coeCoeN : {Fₚ Gₚ Lₚ : Xₚ → Set} {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set}
            (pₚ : Fₚ ≡ᶠ Gₚ) (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (qₚ : Gₚ ≡ᶠ Lₚ) (q₁ : G₁ ≡ᶠ L₁) (q₂ : G₂ ≡ᶠ L₂)
            {RC⊤ : RelF X⊤ Lₚ L₁} {RCᵣ : RelF Xᵣ L₁ L₂} {RC⊥ : RelF X⊥ Lₚ L₂}
            {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
            {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
            (P⊤ : RA⊤ ≡ᶠ rx pₚ p₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx p₁ p₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx pₚ p₂ RB⊥)
            (Q⊤ : RB⊤ ≡ᶠ rx qₚ q₁ RC⊤) (Qᵣ : RBᵣ ≡ᶠ rx q₁ q₂ RCᵣ) (Q⊥ : RB⊥ ≡ᶠ rx qₚ q₂ RC⊥)
            {NC : NFF X⊤ Xᵣ X⊥ Xₙ RC⊤ RCᵣ RC⊥} {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥} {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥}
            (Pₙ : NA ≡ᶠ exN pₚ p₁ p₂ P⊤ Pᵣ P⊥ NB) (Qₙ : NB ≡ᶠ exN qₚ q₁ q₂ Q⊤ Qᵣ Q⊥ NC)
            {tₚ : (x : Xₚ) → Fₚ x} {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x}
            {t⊤ : TmR X⊤ RA⊤ tₚ t₁} {tᵣ : TmR Xᵣ RAᵣ t₁ t₂} {t⊥ : TmR X⊥ RA⊥ tₚ t₂}
            (tₙ : TmN NA tₚ t₁ t₂ t⊤ tᵣ t⊥)
            (Wₚ : (λ x → coeᶠ (hap qₚ x) (coeᶠ (hap pₚ x) (tₚ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ pₚ qₚ) x) (tₚ x)))
            (W₁ : (λ x → coeᶠ (hap q₁ x) (coeᶠ (hap p₁ x) (t₁ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₁ q₁) x) (t₁ x)))
            (W₂ : (λ x → coeᶠ (hap q₂ x) (coeᶠ (hap p₂ x) (t₂ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₂ q₂) x) (t₂ x)))
            (W⊤ : coeT {Xᵣ = X⊤} {R = RC⊤} Wₚ W₁
                       (λ xₚ x₁ x⊤ → coeᶠ (hap5 Q⊤ xₚ x₁ x⊤ (coeᶠ (hap pₚ xₚ) (tₚ xₚ)) (coeᶠ (hap p₁ x₁) (t₁ x₁)))
                                          (coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤)))
                  ≡ᶠ (λ xₚ x₁ x⊤ → coeᶠ (hap5 (trR {Xᵣ = X⊤} pₚ p₁ qₚ q₁ {RA = RA⊤} {RB = RB⊤} {RC = RC⊤} P⊤ Q⊤) xₚ x₁ x⊤
                                               (tₚ xₚ) (t₁ x₁))
                                         (t⊤ xₚ x₁ x⊤)))
            (Wᵣ : coeT {Xᵣ = Xᵣ} {R = RCᵣ} W₁ W₂
                       (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (coeᶠ (hap p₁ x₁) (t₁ x₁)) (coeᶠ (hap p₂ x₂) (t₂ x₂)))
                                          (coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))
                  ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (trR {Xᵣ = Xᵣ} p₁ p₂ q₁ q₂ {RA = RAᵣ} {RB = RBᵣ} {RC = RCᵣ} Pᵣ Qᵣ) x₁ x₂ xᵣ
                                               (t₁ x₁) (t₂ x₂))
                                         (tᵣ x₁ x₂ xᵣ)))
            (W⊥ : coeT {Xᵣ = X⊥} {R = RC⊥} Wₚ W₂
                       (λ xₚ x₂ x⊥ → coeᶠ (hap5 Q⊥ xₚ x₂ x⊥ (coeᶠ (hap pₚ xₚ) (tₚ xₚ)) (coeᶠ (hap p₂ x₂) (t₂ x₂)))
                                          (coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥)))
                  ≡ᶠ (λ xₚ x₂ x⊥ → coeᶠ (hap5 (trR {Xᵣ = X⊥} pₚ p₂ qₚ q₂ {RA = RA⊥} {RB = RB⊥} {RC = RC⊥} P⊥ Q⊥) xₚ x₂ x⊥
                                               (tₚ xₚ) (t₂ x₂))
                                         (t⊥ xₚ x₂ x⊥)))
          → coeTN {N = NC} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                  (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                     coeᶠ (hapN Qₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (coeᶠ (hap pₚ xₚ) (tₚ xₚ)) (coeᶠ (hap p₁ x₁) (t₁ x₁))
                                (coeᶠ (hap p₂ x₂) (t₂ x₂)) (coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤))
                                (coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ))
                                (coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥)))
                          (coeᶠ (hapN Pₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ xₚ) (t₁ x₁) (t₂ x₂) (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                                (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)))
            ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                  coeᶠ (hapN (trN {RA⊤ = RA⊤} {RAᵣ = RAᵣ} {RA⊥ = RA⊥} {RB⊤ = RB⊤} {RBᵣ = RBᵣ} {RB⊥ = RB⊥}
                                  {RC⊤ = RC⊤} {RCᵣ = RCᵣ} {RC⊥ = RC⊥}
                                  pₚ p₁ p₂ P⊤ Pᵣ P⊥ qₚ q₁ q₂ Q⊤ Qᵣ Q⊥ {NA = NA} {NB = NB} {NC = NC} Pₙ Qₙ)
                             xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ xₚ) (t₁ x₁) (t₂ x₂) (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                       (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
  coeCoeN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tₙ
          reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coeCN : {Fₚ Gₚ : Xₚ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
          (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
          {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
          {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
          (P⊤ : RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥)
          {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥}
          (Pₙ : NA ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ NB)
          {tₚ tₚ' : (x : Xₚ) → Fₚ x} {t₁ t₁' : (x : X₁) → F₁ x} {t₂ t₂' : (x : X₂) → F₂ x}
          (Tₚ : tₚ ≡ᶠ tₚ') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {t⊤ : TmR X⊤ RA⊤ tₚ t₁} {tᵣ : TmR Xᵣ RAᵣ t₁ t₂} {t⊥ : TmR X⊥ RA⊥ tₚ t₂}
          {t⊤' : TmR X⊤ RA⊤ tₚ' t₁'} {tᵣ' : TmR Xᵣ RAᵣ t₁' t₂'} {t⊥' : TmR X⊥ RA⊥ tₚ' t₂'}
          (T⊤ : coeT {Xᵣ = X⊤} {R = RA⊤} Tₚ T₁ t⊤ ≡ᶠ t⊤') (Tᵣ : coeT {Xᵣ = Xᵣ} {R = RAᵣ} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          (T⊥ : coeT {Xᵣ = X⊥} {R = RA⊥} Tₚ T₂ t⊥ ≡ᶠ t⊥')
          {tₙ : TmN NA tₚ t₁ t₂ t⊤ tᵣ t⊥} {tₙ' : TmN NA tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
          (Tₙ : coeTN {N = NA} Tₚ T₁ T₂ T⊤ Tᵣ T⊥ tₙ ≡ᶠ tₙ')
          (W⊤ : coeT {Xᵣ = X⊤} {R = RB⊤} (apᶠ (λ f γ → coeᶠ (hap Pₚ γ) (f γ)) Tₚ) (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁)
                     (λ xₚ x₁ x⊤ → coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤))
                ≡ᶠ (λ xₚ x₁ x⊤ → coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (tₚ' xₚ) (t₁' x₁)) (t⊤' xₚ x₁ x⊤)))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = RBᵣ} (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁) (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂)
                     (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁' x₁) (t₂' x₂)) (tᵣ' x₁ x₂ xᵣ)))
          (W⊥ : coeT {Xᵣ = X⊥} {R = RB⊥} (apᶠ (λ f γ → coeᶠ (hap Pₚ γ) (f γ)) Tₚ) (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂)
                     (λ xₚ x₂ x⊥ → coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥))
                ≡ᶠ (λ xₚ x₂ x⊥ → coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (tₚ' xₚ) (t₂' x₂)) (t⊥' xₚ x₂ x⊥)))
        → coeTN {N = NB} (apᶠ (λ f γ → coeᶠ (hap Pₚ γ) (f γ)) Tₚ) (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁)
                (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂) W⊤ Wᵣ W⊥
                (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → coeᶠ (hapN Pₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ xₚ) (t₁ x₁) (t₂ x₂)
                                                     (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                                               (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
          ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → coeᶠ (hapN Pₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ' xₚ) (t₁' x₁) (t₂' x₂)
                                                     (t⊤' xₚ x₁ x⊤) (tᵣ' x₁ x₂ xᵣ) (t⊥' xₚ x₂ x⊥))
                                               (tₙ' xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
  coeCN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ Pₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Congruences under binders.
  lamCN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
          {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂} {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥}
          {Gₚ : Σ Xₚ Fₚ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
          {RB⊤ : RelF (ΣR X⊤ RA⊤) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ RAᵣ) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ RA⊥) Gₚ G₂}
          {NB : NFF (ΣR X⊤ RA⊤) (ΣR Xᵣ RAᵣ) (ΣR X⊥ RA⊥) (ΣN Xₙ NA) RB⊤ RBᵣ RB⊥}
          {tₚ tₚ' : (xa : Σ Xₚ Fₚ) → Gₚ xa} {t₁ t₁' : (xa : Σ X₁ F₁) → G₁ xa} {t₂ t₂' : (xa : Σ X₂ F₂) → G₂ xa}
          (Tₚ : tₚ ≡ᶠ tₚ') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {t⊤ : TmR (ΣR X⊤ RA⊤) RB⊤ tₚ t₁} {tᵣ : TmR (ΣR Xᵣ RAᵣ) RBᵣ t₁ t₂} {t⊥ : TmR (ΣR X⊥ RA⊥) RB⊥ tₚ t₂}
          {t⊤' : TmR (ΣR X⊤ RA⊤) RB⊤ tₚ' t₁'} {tᵣ' : TmR (ΣR Xᵣ RAᵣ) RBᵣ t₁' t₂'} {t⊥' : TmR (ΣR X⊥ RA⊥) RB⊥ tₚ' t₂'}
          (T⊤ : coeT {Xᵣ = ΣR X⊤ RA⊤} {R = RB⊤} Tₚ T₁ t⊤ ≡ᶠ t⊤') (Tᵣ : coeT {Xᵣ = ΣR Xᵣ RAᵣ} {R = RBᵣ} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          (T⊥ : coeT {Xᵣ = ΣR X⊥ RA⊥} {R = RB⊥} Tₚ T₂ t⊥ ≡ᶠ t⊥')
          {tₙ : TmN NB tₚ t₁ t₂ t⊤ tᵣ t⊥} {tₙ' : TmN NB tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
          (Tₙ : coeTN {N = NB} Tₚ T₁ T₂ T⊤ Tᵣ T⊥ tₙ ≡ᶠ tₙ')
          (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁)
                                                   → RB⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁)}
                     (apᶠ (λ f γ a → f (γ , a)) Tₚ) (apᶠ (λ f γ a → f (γ , a)) T₁)
                     (λ xₚ x₁ x⊤ aₚ a₁ a⊤ → t⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤))
                ≡ᶠ (λ xₚ x₁ x⊤ aₚ a₁ a⊤ → t⊤' (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤)))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂)
                                                   → RBᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)}
                     (apᶠ (λ f γ a → f (γ , a)) T₁) (apᶠ (λ f γ a → f (γ , a)) T₂)
                     (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → tᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → tᵣ' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ)))
          (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ xₚ) (a₂ : F₂ x₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
                                                   → RB⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂)}
                     (apᶠ (λ f γ a → f (γ , a)) Tₚ) (apᶠ (λ f γ a → f (γ , a)) T₂)
                     (λ xₚ x₂ x⊥ aₚ a₂ a⊥ → t⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥))
                ≡ᶠ (λ xₚ x₂ x⊥ aₚ a₂ a⊥ → t⊥' (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥)))
        → coeTN {N = ΠN NA NB} (apᶠ (λ f γ a → f (γ , a)) Tₚ) (apᶠ (λ f γ a → f (γ , a)) T₁) (apᶠ (λ f γ a → f (γ , a)) T₂)
                W⊤ Wᵣ W⊥
                (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥ aₙ →
                   tₙ (xₚ , aₚ) (x₁ , a₁) (x₂ , a₂) (x⊤ , a⊤) (xᵣ , aᵣ) (x⊥ , a⊥) (xₙ , aₙ))
          ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥ aₙ →
                tₙ' (xₚ , aₚ) (x₁ , a₁) (x₂ , a₂) (x⊤ , a⊤) (xᵣ , aᵣ) (x⊥ , a⊥) (xₙ , aₙ))
  lamCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamCN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
            {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂} {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥}
            {Gₚ : Σ Xₚ Fₚ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
            {RB⊤ : RelF (ΣR X⊤ RA⊤) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ RAᵣ) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ RA⊥) Gₚ G₂}
            {NB : NFF (ΣR X⊤ RA⊤) (ΣR Xᵣ RAᵣ) (ΣR X⊥ RA⊥) (ΣN Xₙ NA) RB⊤ RBᵣ RB⊥}
            {tₚ tₚ' : (x : Xₚ) (a : Fₚ x) → Gₚ (x , a)} {t₁ t₁' : (x : X₁) (a : F₁ x) → G₁ (x , a)}
            {t₂ t₂' : (x : X₂) (a : F₂ x) → G₂ (x , a)}
            (Tₚ : tₚ ≡ᶠ tₚ') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
            {t⊤ : TmR X⊤ (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁)
                                         → RB⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁)) tₚ t₁}
            {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂)
                                         → RBᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) t₁ t₂}
            {t⊥ : TmR X⊥ (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ xₚ) (a₂ : F₂ x₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
                                         → RB⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂)) tₚ t₂}
            {t⊤' : TmR X⊤ (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁)
                                          → RB⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁)) tₚ' t₁'}
            {tᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂)
                                          → RBᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) t₁' t₂'}
            {t⊥' : TmR X⊥ (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ xₚ) (a₂ : F₂ x₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
                                          → RB⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂)) tₚ' t₂'}
            (T⊤ : coeT {Xᵣ = X⊤} Tₚ T₁ t⊤ ≡ᶠ t⊤') (Tᵣ : coeT {Xᵣ = Xᵣ} T₁ T₂ tᵣ ≡ᶠ tᵣ') (T⊥ : coeT {Xᵣ = X⊥} Tₚ T₂ t⊥ ≡ᶠ t⊥')
            {tₙ : TmN (ΠN NA NB) tₚ t₁ t₂ t⊤ tᵣ t⊥} {tₙ' : TmN (ΠN NA NB) tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
            (Tₙ : coeTN {N = ΠN NA NB} Tₚ T₁ T₂ T⊤ Tᵣ T⊥ tₙ ≡ᶠ tₙ')
            (W⊤ : coeT {Xᵣ = ΣR X⊤ RA⊤} {R = RB⊤} (apᶠ (λ f γ → f (fst γ) (snd γ)) Tₚ) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁)
                       (λ xa₁ xa₂ xaᵣ → t⊤ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ))
                  ≡ᶠ (λ xa₁ xa₂ xaᵣ → t⊤' (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ)))
            (Wᵣ : coeT {Xᵣ = ΣR Xᵣ RAᵣ} {R = RBᵣ} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                       (λ xa₁ xa₂ xaᵣ → tᵣ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ))
                  ≡ᶠ (λ xa₁ xa₂ xaᵣ → tᵣ' (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ)))
            (W⊥ : coeT {Xᵣ = ΣR X⊥ RA⊥} {R = RB⊥} (apᶠ (λ f γ → f (fst γ) (snd γ)) Tₚ) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                       (λ xa₁ xa₂ xaᵣ → t⊥ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ))
                  ≡ᶠ (λ xa₁ xa₂ xaᵣ → t⊥' (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ)))
          → coeTN {N = NB} (apᶠ (λ f γ → f (fst γ) (snd γ)) Tₚ) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁)
                  (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂) W⊤ Wᵣ W⊥
                  (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → tₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                                                (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥) (snd yₙ))
            ≡ᶠ (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → tₙ' (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                                               (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥) (snd yₙ))
  unlamCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  lamoCN : {O : Set} {Gₚ : Σ Xₚ (λ _ → O) → Set} {G₁ : Σ X₁ (λ _ → O) → Set} {G₂ : Σ X₂ (λ _ → O) → Set}
           {RB⊤ : RelF (ΣR X⊤ (OR X⊤)) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ (OR Xᵣ)) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ (OR X⊥)) Gₚ G₂}
           {NB : NFF (ΣR X⊤ (OR X⊤)) (ΣR Xᵣ (OR Xᵣ)) (ΣR X⊥ (OR X⊥)) (ΣNo Xₙ) RB⊤ RBᵣ RB⊥}
           {tₚ tₚ' : (xo : Σ Xₚ (λ _ → O)) → Gₚ xo} {t₁ t₁' : (xo : Σ X₁ (λ _ → O)) → G₁ xo}
           {t₂ t₂' : (xo : Σ X₂ (λ _ → O)) → G₂ xo}
           (Tₚ : tₚ ≡ᶠ tₚ') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
           {t⊤ : TmR (ΣR X⊤ (OR X⊤)) RB⊤ tₚ t₁} {tᵣ : TmR (ΣR Xᵣ (OR Xᵣ)) RBᵣ t₁ t₂} {t⊥ : TmR (ΣR X⊥ (OR X⊥)) RB⊥ tₚ t₂}
           {t⊤' : TmR (ΣR X⊤ (OR X⊤)) RB⊤ tₚ' t₁'} {tᵣ' : TmR (ΣR Xᵣ (OR Xᵣ)) RBᵣ t₁' t₂'} {t⊥' : TmR (ΣR X⊥ (OR X⊥)) RB⊥ tₚ' t₂'}
           (T⊤ : coeT {Xᵣ = ΣR X⊤ (OR X⊤)} {R = RB⊤} Tₚ T₁ t⊤ ≡ᶠ t⊤') (Tᵣ : coeT {Xᵣ = ΣR Xᵣ (OR Xᵣ)} {R = RBᵣ} T₁ T₂ tᵣ ≡ᶠ tᵣ')
           (T⊥ : coeT {Xᵣ = ΣR X⊥ (OR X⊥)} {R = RB⊥} Tₚ T₂ t⊥ ≡ᶠ t⊥')
           {tₙ : TmN NB tₚ t₁ t₂ t⊤ tᵣ t⊥} {tₙ' : TmN NB tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
           (Tₙ : coeTN {N = NB} Tₚ T₁ T₂ T⊤ Tᵣ T⊥ tₙ ≡ᶠ tₙ')
           (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ fₚ f₁ → (oₚ o₁ : O) (q : oₚ ≡ o₁) → RB⊤ (xₚ , oₚ) (x₁ , o₁) (x⊤ , q) (fₚ oₚ) (f₁ o₁)}
                      (apᶠ (λ f γ o → f (γ , o)) Tₚ) (apᶠ (λ f γ o → f (γ , o)) T₁)
                      (λ xₚ x₁ x⊤ oₚ o₁ q → t⊤ (xₚ , oₚ) (x₁ , o₁) (x⊤ , q))
                 ≡ᶠ (λ xₚ x₁ x⊤ oₚ o₁ q → t⊤' (xₚ , oₚ) (x₁ , o₁) (x⊤ , q)))
           (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (q : o₁ ≡ o₂) → RBᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , q) (f₁ o₁) (f₂ o₂)}
                      (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₂)
                      (λ x₁ x₂ xᵣ o₁ o₂ q → tᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , q))
                 ≡ᶠ (λ x₁ x₂ xᵣ o₁ o₂ q → tᵣ' (x₁ , o₁) (x₂ , o₂) (xᵣ , q)))
           (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ fₚ f₂ → (oₚ o₂ : O) (q : oₚ ≡ o₂) → RB⊥ (xₚ , oₚ) (x₂ , o₂) (x⊥ , q) (fₚ oₚ) (f₂ o₂)}
                      (apᶠ (λ f γ o → f (γ , o)) Tₚ) (apᶠ (λ f γ o → f (γ , o)) T₂)
                      (λ xₚ x₂ x⊥ oₚ o₂ q → t⊥ (xₚ , oₚ) (x₂ , o₂) (x⊥ , q))
                 ≡ᶠ (λ xₚ x₂ x⊥ oₚ o₂ q → t⊥' (xₚ , oₚ) (x₂ , o₂) (x⊥ , q)))
         → coeTN {N = ΠoN NB} (apᶠ (λ f γ o → f (γ , o)) Tₚ) (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₂)
                 W⊤ Wᵣ W⊥
                 (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ oₚ o₁ o₂ q⊤ qᵣ q⊥ qₙ → tₙ (xₚ , oₚ) (x₁ , o₁) (x₂ , o₂) (x⊤ , q⊤) (xᵣ , qᵣ) (x⊥ , q⊥) (xₙ , qₙ))
           ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ oₚ o₁ o₂ q⊤ qᵣ q⊥ qₙ → tₙ' (xₚ , oₚ) (x₁ , o₁) (x₂ , o₂) (x⊤ , q⊤) (xᵣ , qᵣ) (x⊥ , q⊥) (xₙ , qₙ))
  lamoCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamoCN : {O : Set} {Gₚ : Σ Xₚ (λ _ → O) → Set} {G₁ : Σ X₁ (λ _ → O) → Set} {G₂ : Σ X₂ (λ _ → O) → Set}
             {RB⊤ : RelF (ΣR X⊤ (OR X⊤)) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ (OR Xᵣ)) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ (OR X⊥)) Gₚ G₂}
             {NB : NFF (ΣR X⊤ (OR X⊤)) (ΣR Xᵣ (OR Xᵣ)) (ΣR X⊥ (OR X⊥)) (ΣNo Xₙ) RB⊤ RBᵣ RB⊥}
             {tₚ tₚ' : (x : Xₚ) (o : O) → Gₚ (x , o)} {t₁ t₁' : (x : X₁) (o : O) → G₁ (x , o)}
             {t₂ t₂' : (x : X₂) (o : O) → G₂ (x , o)}
             (Tₚ : tₚ ≡ᶠ tₚ') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
             {t⊤ : TmR X⊤ (λ xₚ x₁ x⊤ fₚ f₁ → (oₚ o₁ : O) (q : oₚ ≡ o₁) → RB⊤ (xₚ , oₚ) (x₁ , o₁) (x⊤ , q) (fₚ oₚ) (f₁ o₁)) tₚ t₁}
             {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (q : o₁ ≡ o₂) → RBᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , q) (f₁ o₁) (f₂ o₂)) t₁ t₂}
             {t⊥ : TmR X⊥ (λ xₚ x₂ x⊥ fₚ f₂ → (oₚ o₂ : O) (q : oₚ ≡ o₂) → RB⊥ (xₚ , oₚ) (x₂ , o₂) (x⊥ , q) (fₚ oₚ) (f₂ o₂)) tₚ t₂}
             {t⊤' : TmR X⊤ (λ xₚ x₁ x⊤ fₚ f₁ → (oₚ o₁ : O) (q : oₚ ≡ o₁) → RB⊤ (xₚ , oₚ) (x₁ , o₁) (x⊤ , q) (fₚ oₚ) (f₁ o₁)) tₚ' t₁'}
             {tᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (q : o₁ ≡ o₂) → RBᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , q) (f₁ o₁) (f₂ o₂)) t₁' t₂'}
             {t⊥' : TmR X⊥ (λ xₚ x₂ x⊥ fₚ f₂ → (oₚ o₂ : O) (q : oₚ ≡ o₂) → RB⊥ (xₚ , oₚ) (x₂ , o₂) (x⊥ , q) (fₚ oₚ) (f₂ o₂)) tₚ' t₂'}
             (T⊤ : coeT {Xᵣ = X⊤} Tₚ T₁ t⊤ ≡ᶠ t⊤') (Tᵣ : coeT {Xᵣ = Xᵣ} T₁ T₂ tᵣ ≡ᶠ tᵣ') (T⊥ : coeT {Xᵣ = X⊥} Tₚ T₂ t⊥ ≡ᶠ t⊥')
             {tₙ : TmN (ΠoN NB) tₚ t₁ t₂ t⊤ tᵣ t⊥} {tₙ' : TmN (ΠoN NB) tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
             (Tₙ : coeTN {N = ΠoN NB} Tₚ T₁ T₂ T⊤ Tᵣ T⊥ tₙ ≡ᶠ tₙ')
             (W⊤ : coeT {Xᵣ = ΣR X⊤ (OR X⊤)} {R = RB⊤} (apᶠ (λ f γ → f (fst γ) (snd γ)) Tₚ) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁)
                        (λ xo₁ xo₂ xoᵣ → t⊤ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
                   ≡ᶠ (λ xo₁ xo₂ xoᵣ → t⊤' (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)))
             (Wᵣ : coeT {Xᵣ = ΣR Xᵣ (OR Xᵣ)} {R = RBᵣ} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                        (λ xo₁ xo₂ xoᵣ → tᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
                   ≡ᶠ (λ xo₁ xo₂ xoᵣ → tᵣ' (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)))
             (W⊥ : coeT {Xᵣ = ΣR X⊥ (OR X⊥)} {R = RB⊥} (apᶠ (λ f γ → f (fst γ) (snd γ)) Tₚ) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                        (λ xo₁ xo₂ xoᵣ → t⊥ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
                   ≡ᶠ (λ xo₁ xo₂ xoᵣ → t⊥' (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)))
           → coeTN {N = NB} (apᶠ (λ f γ → f (fst γ) (snd γ)) Tₚ) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁)
                   (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂) W⊤ Wᵣ W⊥
                   (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → tₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                                                 (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥) (snd yₙ))
             ≡ᶠ (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → tₙ' (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                                                (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥) (snd yₙ))
  unlamoCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (The interpretations of IdC are lazy: unfolded only here.)
  opaque
    unfolding lazyᶠ
    rflCN : {Fₚ Gₚ : Xₚ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
            (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
            {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
            {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
            (P⊤ : RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥)
            {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥}
            (Pₙ : NA ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ NB)
            {uₚ : (x : Xₚ) → Fₚ x} {u₁ : (x : X₁) → F₁ x} {u₂ : (x : X₂) → F₂ x}
            {uₚ' : (x : Xₚ) → Gₚ x} {u₁' : (x : X₁) → G₁ x} {u₂' : (x : X₂) → G₂ x}
            {u⊤ : TmR X⊤ RA⊤ uₚ u₁} {uᵣ : TmR Xᵣ RAᵣ u₁ u₂} {u⊥ : TmR X⊥ RA⊥ uₚ u₂}
            {u⊤' : TmR X⊤ RB⊤ uₚ' u₁'} {uᵣ' : TmR Xᵣ RBᵣ u₁' u₂'} {u⊥' : TmR X⊥ RB⊥ uₚ' u₂'}
            {uₙ : TmN NA uₚ u₁ u₂ u⊤ uᵣ u⊥} {uₙ' : TmN NB uₚ' u₁' u₂' u⊤' uᵣ' u⊥'}
            (Sₚ : (λ x → coeᶠ (hap Pₚ x) (uₚ x)) ≡ᶠ uₚ') (S₁ : (λ x → coeᶠ (hap P₁ x) (u₁ x)) ≡ᶠ u₁')
            (S₂ : (λ x → coeᶠ (hap P₂ x) (u₂ x)) ≡ᶠ u₂')
            (S⊤ : coeT {Xᵣ = X⊤} {R = RB⊤} Sₚ S₁ (λ xₚ x₁ x⊤ → coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (uₚ xₚ) (u₁ x₁)) (u⊤ xₚ x₁ x⊤)) ≡ᶠ u⊤')
            (Sᵣ : coeT {Xᵣ = Xᵣ} {R = RBᵣ} S₁ S₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (u₁ x₁) (u₂ x₂)) (uᵣ x₁ x₂ xᵣ)) ≡ᶠ uᵣ')
            (S⊥ : coeT {Xᵣ = X⊥} {R = RB⊥} Sₚ S₂ (λ xₚ x₂ x⊥ → coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (uₚ xₚ) (u₂ x₂)) (u⊥ xₚ x₂ x⊥)) ≡ᶠ u⊥')
            (Sₙ : coeTN {N = NB} Sₚ S₁ S₂ S⊤ Sᵣ S⊥
                        (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → coeᶠ (hapN Pₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (uₚ xₚ) (u₁ x₁) (u₂ x₂)
                                                              (u⊤ xₚ x₁ x⊤) (uᵣ x₁ x₂ xᵣ) (u⊥ xₚ x₂ x⊥))
                                                        (uₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
                  ≡ᶠ uₙ')
            (Lₚ : (λ x → uₚ x ≡ uₚ x) ≡ᶠ (λ x → uₚ' x ≡ uₚ' x)) (L₁ : (λ x → u₁ x ≡ u₁ x) ≡ᶠ (λ x → u₁' x ≡ u₁' x))
            (L₂ : (λ x → u₂ x ≡ u₂ x) ≡ᶠ (λ x → u₂' x ≡ u₂' x))
            (L⊤ : _≡ᶠ_ {A = RelF X⊤ (λ x → uₚ x ≡ uₚ x) (λ x → u₁ x ≡ u₁ x)}
                       (λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (RA⊤ xₚ x₁ x⊤) qₚ q₁ (u⊤ xₚ x₁ x⊤) (u⊤ xₚ x₁ x⊤))
                       (rx Lₚ L₁ (λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (RB⊤ xₚ x₁ x⊤) qₚ q₁ (u⊤' xₚ x₁ x⊤) (u⊤' xₚ x₁ x⊤))))
            (Lᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → u₁ x ≡ u₁ x) (λ x → u₂ x ≡ u₂ x)}
                       (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RAᵣ x₁ x₂ xᵣ) q₁ q₂ (uᵣ x₁ x₂ xᵣ) (uᵣ x₁ x₂ xᵣ))
                       (rx L₁ L₂ (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RBᵣ x₁ x₂ xᵣ) q₁ q₂ (uᵣ' x₁ x₂ xᵣ) (uᵣ' x₁ x₂ xᵣ))))
            (L⊥ : _≡ᶠ_ {A = RelF X⊥ (λ x → uₚ x ≡ uₚ x) (λ x → u₂ x ≡ u₂ x)}
                       (λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (RA⊥ xₚ x₂ x⊥) qₚ q₂ (u⊥ xₚ x₂ x⊥) (u⊥ xₚ x₂ x⊥))
                       (rx Lₚ L₂ (λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (RB⊥ xₚ x₂ x⊥) qₚ q₂ (u⊥' xₚ x₂ x⊥) (u⊥' xₚ x₂ x⊥))))
            (Wₚ : (λ x → coeᶠ (hap Lₚ x) refl) ≡ᶠ (λ x → refl {x = uₚ' x}))
            (W₁ : (λ x → coeᶠ (hap L₁ x) refl) ≡ᶠ (λ x → refl {x = u₁' x}))
            (W₂ : (λ x → coeᶠ (hap L₂ x) refl) ≡ᶠ (λ x → refl {x = u₂' x}))
            (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (RB⊤ xₚ x₁ x⊤) qₚ q₁ (u⊤' xₚ x₁ x⊤) (u⊤' xₚ x₁ x⊤)} Wₚ W₁
                       (λ xₚ x₁ x⊤ → coeᶠ (hap5 L⊤ xₚ x₁ x⊤ refl refl) refl) ≡ᶠ (λ xₚ x₁ x⊤ → refl))
            (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RBᵣ x₁ x₂ xᵣ) q₁ q₂ (uᵣ' x₁ x₂ xᵣ) (uᵣ' x₁ x₂ xᵣ)} W₁ W₂
                       (λ x₁ x₂ xᵣ → coeᶠ (hap5 Lᵣ x₁ x₂ xᵣ refl refl) refl) ≡ᶠ (λ x₁ x₂ xᵣ → refl))
            (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (RB⊥ xₚ x₂ x⊥) qₚ q₂ (u⊥' xₚ x₂ x⊥) (u⊥' xₚ x₂ x⊥)} Wₚ W₂
                       (λ xₚ x₂ x⊥ → coeᶠ (hap5 L⊥ xₚ x₂ x⊥ refl refl) refl) ≡ᶠ (λ xₚ x₂ x⊥ → refl))
          → coeTN {N = IdN NB uₙ' uₙ'} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                  (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                     coeᶠ (hapN (lazyᶠ (IdCN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ Pₙ Sₚ S₁ S₂ S⊤ Sᵣ S⊥ Sₙ Sₚ S₁ S₂ S⊤ Sᵣ S⊥ Sₙ Lₚ L₁ L₂ L⊤ Lᵣ L⊥))
                                xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ refl refl refl refl refl refl) refl)
            ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → refl)
    rflCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
          reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- (X: the domain Δ of a substitution, Y: its codomain Γ.)
module _ {Xₚ X₁ X₂ Yₚ Y₁ Y₂ : Set}
         {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set}
         {Y⊤ : Yₚ → Y₁ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Y⊥ : Yₚ → Y₂ → Set}
         {Xₙ : TB X⊤ Xᵣ X⊥} {Yₙ : TB Y⊤ Yᵣ Y⊥} where

  []tCN : (sₚ : Xₚ → Yₚ) (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂)
          (s⊤ : SubR X⊤ Y⊤ sₚ s₁) (sᵣ : SubR Xᵣ Yᵣ s₁ s₂) (s⊥ : SubR X⊥ Y⊥ sₚ s₂)
          (sₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ sₚ s₁ s₂ s⊤ sᵣ s⊥)
          {Fₚ : Yₚ → Set} {F₁ : Y₁ → Set} {F₂ : Y₂ → Set}
          {R⊤ : RelF Y⊤ Fₚ F₁} {Rᵣ : RelF Yᵣ F₁ F₂} {R⊥ : RelF Y⊥ Fₚ F₂} {N : NFF Y⊤ Yᵣ Y⊥ Yₙ R⊤ Rᵣ R⊥}
          {tₚ tₚ' : (y : Yₚ) → Fₚ y} {t₁ t₁' : (y : Y₁) → F₁ y} {t₂ t₂' : (y : Y₂) → F₂ y}
          (Tₚ : tₚ ≡ᶠ tₚ') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {t⊤ : TmR Y⊤ R⊤ tₚ t₁} {tᵣ : TmR Yᵣ Rᵣ t₁ t₂} {t⊥ : TmR Y⊥ R⊥ tₚ t₂}
          {t⊤' : TmR Y⊤ R⊤ tₚ' t₁'} {tᵣ' : TmR Yᵣ Rᵣ t₁' t₂'} {t⊥' : TmR Y⊥ R⊥ tₚ' t₂'}
          (T⊤ : coeT {Xᵣ = Y⊤} {R = R⊤} Tₚ T₁ t⊤ ≡ᶠ t⊤') (Tᵣ : coeT {Xᵣ = Yᵣ} {R = Rᵣ} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          (T⊥ : coeT {Xᵣ = Y⊥} {R = R⊥} Tₚ T₂ t⊥ ≡ᶠ t⊥')
          {tₙ : TmN N tₚ t₁ t₂ t⊤ tᵣ t⊥} {tₙ' : TmN N tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
          (Tₙ : coeTN {N = N} Tₚ T₁ T₂ T⊤ Tᵣ T⊥ tₙ ≡ᶠ tₙ')
          (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → R⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤)}
                     (apᶠ (λ f γ → f (sₚ γ)) Tₚ) (apᶠ (λ f γ → f (s₁ γ)) T₁)
                     (λ xₚ x₁ x⊤ → t⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤)) ≡ᶠ (λ xₚ x₁ x⊤ → t⊤' (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤)))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → Rᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)}
                     (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₂ γ)) T₂)
                     (λ x₁ x₂ xᵣ → tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) ≡ᶠ (λ x₁ x₂ xᵣ → tᵣ' (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)))
          (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → R⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥)}
                     (apᶠ (λ f γ → f (sₚ γ)) Tₚ) (apᶠ (λ f γ → f (s₂ γ)) T₂)
                     (λ xₚ x₂ x⊥ → t⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥)) ≡ᶠ (λ xₚ x₂ x⊥ → t⊥' (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥)))
        → coeTN {N = subN N sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ}
                (apᶠ (λ f γ → f (sₚ γ)) Tₚ) (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₂ γ)) T₂) W⊤ Wᵣ W⊥
                (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → tₙ (sₚ xₚ) (s₁ x₁) (s₂ x₂) (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥)
                                             (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
          ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → tₙ' (sₚ xₚ) (s₁ x₁) (s₂ x₂) (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥)
                                            (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
  []tCN sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  subtN : (FAₚ : Yₚ → Set) (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set)
          (RA⊤ : RelF Y⊤ FAₚ FA₁) (RAᵣ : RelF Yᵣ FA₁ FA₂) (RA⊥ : RelF Y⊥ FAₚ FA₂) (NA : NFF Y⊤ Yᵣ Y⊥ Yₙ RA⊤ RAᵣ RA⊥)
          (tₚ : (y : Yₚ) → FAₚ y) (t₁ : (y : Y₁) → FA₁ y) (t₂ : (y : Y₂) → FA₂ y)
          (t⊤ : TmR Y⊤ RA⊤ tₚ t₁) (tᵣ : TmR Yᵣ RAᵣ t₁ t₂) (t⊥ : TmR Y⊥ RA⊥ tₚ t₂) (tₙ : TmN NA tₚ t₁ t₂ t⊤ tᵣ t⊥)
          {fₚ gₚ : Xₚ → Yₚ} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
          (Pₚ : fₚ ≡ᶠ gₚ) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
          {σ⊤ : SubR X⊤ Y⊤ fₚ f₁} {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {σ⊥ : SubR X⊥ Y⊥ fₚ f₂}
          {τ⊤ : SubR X⊤ Y⊤ gₚ g₁} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {τ⊥ : SubR X⊥ Y⊥ gₚ g₂}
          (P⊤ : coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ σ⊤ ≡ᶠ τ⊤) (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
          (P⊥ : coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ σ⊥ ≡ᶠ τ⊥)
          {σₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ σ⊤ σᵣ σ⊥} {τₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ g₁ g₂ τ⊤ τᵣ τ⊥}
          (Pₙ : coeSN {Xₙ = Xₙ} {Yₙ = Yₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ σₙ ≡ᶠ τₙ)
          (Wₚ : (λ x → tₚ (fₚ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FAₚ (h y')) (symᶠ Pₚ)) x) (tₚ (gₚ x))))
          (W₁ : (λ x → t₁ (f₁ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₁ (h y')) (symᶠ P₁)) x) (t₁ (g₁ x))))
          (W₂ : (λ x → t₂ (f₂ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₂ (h y')) (symᶠ P₂)) x) (t₂ (g₂ x))))
          (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → RA⊤ (fₚ xₚ) (f₁ x₁) (σ⊤ xₚ x₁ x⊤)} Wₚ W₁
                     (λ xₚ x₁ x⊤ → t⊤ (fₚ xₚ) (f₁ x₁) (σ⊤ xₚ x₁ x⊤))
                ≡ᶠ (λ xₚ x₁ x⊤ → coeᶠ (hap5 (sR {Yᵣ = X⊤} {Xᵣ = Y⊤} FAₚ FA₁ RA⊤ (symᶠ Pₚ) (symᶠ P₁)
                                                   (symS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ P⊤))
                                             xₚ x₁ x⊤ (tₚ (gₚ xₚ)) (t₁ (g₁ x₁)))
                                       (t⊤ (gₚ xₚ) (g₁ x₁) (τ⊤ xₚ x₁ x⊤))))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RAᵣ (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ)} W₁ W₂
                     (λ x₁ x₂ xᵣ → tᵣ (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (sR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} FA₁ FA₂ RAᵣ (symᶠ P₁) (symᶠ P₂)
                                                   (symS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ Pᵣ))
                                             x₁ x₂ xᵣ (t₁ (g₁ x₁)) (t₂ (g₂ x₂)))
                                       (tᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ))))
          (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → RA⊥ (fₚ xₚ) (f₂ x₂) (σ⊥ xₚ x₂ x⊥)} Wₚ W₂
                     (λ xₚ x₂ x⊥ → t⊥ (fₚ xₚ) (f₂ x₂) (σ⊥ xₚ x₂ x⊥))
                ≡ᶠ (λ xₚ x₂ x⊥ → coeᶠ (hap5 (sR {Yᵣ = X⊥} {Xᵣ = Y⊥} FAₚ FA₂ RA⊥ (symᶠ Pₚ) (symᶠ P₂)
                                                   (symS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ P⊥))
                                             xₚ x₂ x⊥ (tₚ (gₚ xₚ)) (t₂ (g₂ x₂)))
                                       (t⊥ (gₚ xₚ) (g₂ x₂) (τ⊥ xₚ x₂ x⊥))))
        → coeTN {N = subN NA fₚ f₁ f₂ σ⊤ σᵣ σ⊥ σₙ} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → tₙ (fₚ xₚ) (f₁ x₁) (f₂ x₂) (σ⊤ xₚ x₁ x⊤) (σᵣ x₁ x₂ xᵣ) (σ⊥ xₚ x₂ x⊥)
                                             (σₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
          ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                coeᶠ (hapN (sN {Y⊤ = X⊤} {Yᵣ = Xᵣ} {Y⊥ = X⊥} {X⊤ = Y⊤} {Xᵣ = Yᵣ} {X⊥ = Y⊥} {Yₙ = Xₙ} {Xₙ = Yₙ}
                                FAₚ FA₁ FA₂ RA⊤ RAᵣ RA⊥ NA (symᶠ Pₚ) (symᶠ P₁) (symᶠ P₂)
                                (symS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ P⊤) (symS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ Pᵣ)
                                (symS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ P⊥)
                                (symSN {Xₙ = Xₙ} {Yₙ = Yₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ Pₙ))
                           xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ (gₚ xₚ)) (t₁ (g₁ x₁)) (t₂ (g₂ x₂))
                           (t⊤ (gₚ xₚ) (g₁ x₁) (τ⊤ xₚ x₁ x⊤)) (tᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ)) (t⊥ (gₚ xₚ) (g₂ x₂) (τ⊥ xₚ x₂ x⊥)))
                     (tₙ (gₚ xₚ) (g₁ x₁) (g₂ x₂) (τ⊤ xₚ x₁ x⊤) (τᵣ x₁ x₂ xᵣ) (τ⊥ xₚ x₂ x⊥) (τₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)))
  subtN FAₚ FA₁ FA₂ RA⊤ RAᵣ RA⊥ NA tₚ t₁ t₂ t⊤ tᵣ t⊥ tₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coe[]N : (sₚ : Xₚ → Yₚ) (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂)
           (s⊤ : SubR X⊤ Y⊤ sₚ s₁) (sᵣ : SubR Xᵣ Yᵣ s₁ s₂) (s⊥ : SubR X⊥ Y⊥ sₚ s₂)
           (sₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ sₚ s₁ s₂ s⊤ sᵣ s⊥)
           {Fₚ Gₚ : Yₚ → Set} {F₁ G₁ : Y₁ → Set} {F₂ G₂ : Y₂ → Set}
           (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
           {RB⊤ : RelF Y⊤ Gₚ G₁} {RBᵣ : RelF Yᵣ G₁ G₂} {RB⊥ : RelF Y⊥ Gₚ G₂}
           {RA⊤ : RelF Y⊤ Fₚ F₁} {RAᵣ : RelF Yᵣ F₁ F₂} {RA⊥ : RelF Y⊥ Fₚ F₂}
           (P⊤ : RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥)
           {NB : NFF Y⊤ Yᵣ Y⊥ Yₙ RB⊤ RBᵣ RB⊥} {NA : NFF Y⊤ Yᵣ Y⊥ Yₙ RA⊤ RAᵣ RA⊥}
           (Pₙ : NA ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ NB)
           {tₚ : (y : Yₚ) → Fₚ y} {t₁ : (y : Y₁) → F₁ y} {t₂ : (y : Y₂) → F₂ y}
           {t⊤ : TmR Y⊤ RA⊤ tₚ t₁} {tᵣ : TmR Yᵣ RAᵣ t₁ t₂} {t⊥ : TmR Y⊥ RA⊥ tₚ t₂}
           (tₙ : TmN NA tₚ t₁ t₂ t⊤ tᵣ t⊥)
           (Wₚ : (λ x → coeᶠ (hap Pₚ (sₚ x)) (tₚ (sₚ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (sₚ y')) Pₚ) x) (tₚ (sₚ x))))
           (W₁ : (λ x → coeᶠ (hap P₁ (s₁ x)) (t₁ (s₁ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₁ y')) P₁) x) (t₁ (s₁ x))))
           (W₂ : (λ x → coeᶠ (hap P₂ (s₂ x)) (t₂ (s₂ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₂ y')) P₂) x) (t₂ (s₂ x))))
           (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → RB⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤)} Wₚ W₁
                      (λ xₚ x₁ x⊤ → coeᶠ (hap5 P⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤) (tₚ (sₚ xₚ)) (t₁ (s₁ x₁)))
                                         (t⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤)))
                 ≡ᶠ (λ xₚ x₁ x⊤ → coeᶠ (hap5 (subR {Yᵣ = X⊤} {Xᵣ = Y⊤} sₚ s₁ s⊤ Pₚ P₁ {RA = RA⊤} {RB = RB⊤} P⊤)
                                              xₚ x₁ x⊤ (tₚ (sₚ xₚ)) (t₁ (s₁ x₁)))
                                        (t⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤))))
           (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RBᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)} W₁ W₂
                      (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (t₁ (s₁ x₁)) (t₂ (s₂ x₂)))
                                         (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)))
                 ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (subR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} s₁ s₂ sᵣ P₁ P₂ {RA = RAᵣ} {RB = RBᵣ} Pᵣ)
                                              x₁ x₂ xᵣ (t₁ (s₁ x₁)) (t₂ (s₂ x₂)))
                                        (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ))))
           (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → RB⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥)} Wₚ W₂
                      (λ xₚ x₂ x⊥ → coeᶠ (hap5 P⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥) (tₚ (sₚ xₚ)) (t₂ (s₂ x₂)))
                                         (t⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥)))
                 ≡ᶠ (λ xₚ x₂ x⊥ → coeᶠ (hap5 (subR {Yᵣ = X⊥} {Xᵣ = Y⊥} sₚ s₂ s⊥ Pₚ P₂ {RA = RA⊥} {RB = RB⊥} P⊥)
                                              xₚ x₂ x⊥ (tₚ (sₚ xₚ)) (t₂ (s₂ x₂)))
                                        (t⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥))))
         → coeTN {N = subN NB sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                 (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                    coeᶠ (hapN Pₙ (sₚ xₚ) (s₁ x₁) (s₂ x₂) (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥) (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
                               (tₚ (sₚ xₚ)) (t₁ (s₁ x₁)) (t₂ (s₂ x₂))
                               (t⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤)) (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) (t⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥)))
                         (tₙ (sₚ xₚ) (s₁ x₁) (s₂ x₂) (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥) (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)))
           ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                 coeᶠ (hapN (subNE {Y⊤ = X⊤} {Yᵣ = Xᵣ} {Y⊥ = X⊥} {X⊤ = Y⊤} {Xᵣ = Yᵣ} {X⊥ = Y⊥} {Yₙ = Xₙ} {Xₙ = Yₙ}
                                   sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ {RA⊤ = RA⊤} {RAᵣ = RAᵣ} {RA⊥ = RA⊥}
                                   {RB⊤ = RB⊤} {RBᵣ = RBᵣ} {RB⊥ = RB⊥} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ {NA = NA} {NB = NB} Pₙ)
                            xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ (sₚ xₚ)) (t₁ (s₁ x₁)) (t₂ (s₂ x₂))
                            (t⊤ (sₚ xₚ) (s₁ x₁) (s⊤ xₚ x₁ x⊤)) (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) (t⊥ (sₚ xₚ) (s₂ x₂) (s⊥ xₚ x₂ x⊥)))
                      (tₙ (sₚ xₚ) (s₁ x₁) (s₂ x₂) (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥) (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)))
  coe[]N sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
