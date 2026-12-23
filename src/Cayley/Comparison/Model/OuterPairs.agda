{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Outer equalities of pairs and of tabulated tuples.
--
--   pairᶠ      two pairs are equal if their components are, up to a
--              coercion;
--   coe-tab    a coerced tuple is the tuple of coerced entries;
--   tab-ix     a tuple is the tuple of its entries;
--   coe-sym′   coercion forth and back is the identity.
------------------------------------------------------------------------

module Cayley.Comparison.Model.OuterPairs where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; skip ; ΠTh ; ix ; tab)

------------------------------------------------------------------------
-- Generic outer lemmas.

pairᶠ : {A : Set} {B : A → Set} {a a' : A} (p : a ≡ᶠ a') {b : B a} {b' : B a'}
      → coeᶠ (apᶠ B p) b ≡ᶠ b' → _≡ᶠ_ {A = Σ A B} (a , b) (a' , b')
pairᶠ reflᶠ reflᶠ = reflᶠ

coe-tab : {A : Set} {a b : ℕᵉ} (G : A → Thᵉ a b → Set) {s s' : A} (p : s ≡ᶠ s') (f : (w : Thᵉ a b) → G s w)
        → coeᶠ (apᶠ (λ s → ΠTh a b (G s)) p) (tab f) ≡ᶠ tab (λ w → coeᶠ (apᶠ (λ s → G s w) p) (f w))
coe-tab G reflᶠ f = reflᶠ

ap₂ᶠ' : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ᶠ a' → b ≡ᶠ b' → f a b ≡ᶠ f a' b'
ap₂ᶠ' f reflᶠ reflᶠ = reflᶠ

tab-ix : {a b : ℕᵉ} {F : Thᵉ a b → Set} (Y : ΠTh a b F) → tab {a} {b} {F} (λ τ → ix {a} {b} {F} Y τ) ≡ᶠ Y
tab-ix {zero}  {zero}  Y = reflᶠ
tab-ix {suc a} {zero}  Y = reflᶠ
tab-ix {zero}  {suc b} {F} Y = tab-ix {zero} {b} {λ θ → F (skip θ)} Y
tab-ix {suc a} {suc b} {F} (Y₁ , Y₂) = ap₂ᶠ' _,_ (tab-ix {a} {b} {λ θ → F (keep θ)} Y₁) (tab-ix {suc a} {b} {λ θ → F (skip θ)} Y₂)

coe-sym′ : {A B : Set} (e : A ≡ᶠ B) (x : A) → coeᶠ (symᶠ e) (coeᶠ e x) ≡ᶠ x
coe-sym′ reflᶠ x = reflᶠ
