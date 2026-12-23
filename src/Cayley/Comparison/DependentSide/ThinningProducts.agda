{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- At outer degrees, a product over the inner thinnings is equivalent to the
-- iterated product over the outer thinnings.
--
-- The data of the Cayley side are indexed by inner thinnings
-- (DependentSide.Thinnings), and the dependent tower by outer ones
-- (DependentSide.Tower).  Every comparison of the two sides passes from one
-- to the other through ΠE.
--
--   ⌜_⌝   : Thᵉ a b → Th ⌈ a ⌉ ⌈ b ⌉      clause by clause
--   ⌜⊙⌝   : ⌜ s ⊙ᵉ t ⌝ ≡ ⌜ s ⌝ ⊙ ⌜ t ⌝     refl at closed thinnings
--   ΠE    : ((θ : Th ⌈ a ⌉ ⌈ b ⌉) → P θ) ≃ ΠTh a b (λ θ → P ⌜ θ ⌝)
--   ΠE-ix : the forward map is lookup at ⌜ θ ⌝, by refl
--
-- In degree 4, Degree4.Enumerations does the same for the closed faces of
-- ∂Δ⁴.
------------------------------------------------------------------------

module Cayley.Comparison.DependentSide.ThinningProducts where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (×-equiv)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; done ; keep ; skip ; _⊙_)
open import Cayley.Comparison.DependentSide.Tower

⌜_⌝ : {a b : ℕᵉ} → Thᵉ a b → Th ⌈ a ⌉ ⌈ b ⌉
⌜ done ⌝   = done
⌜ keep θ ⌝ = keep ⌜ θ ⌝
⌜ skip θ ⌝ = skip ⌜ θ ⌝

⌜⊙⌝ : {a b c : ℕᵉ} (s : Thᵉ b c) (t : Thᵉ a b) → ⌜ s ⊙ᵉ t ⌝ ≡ ⌜ s ⌝ ⊙ ⌜ t ⌝
⌜⊙⌝ done     t        = refl
⌜⊙⌝ (keep s) (keep t) = ap keep (⌜⊙⌝ s t)
⌜⊙⌝ (keep s) (skip t) = ap skip (⌜⊙⌝ s t)
⌜⊙⌝ (skip s) t        = ap skip (⌜⊙⌝ s t)

------------------------------------------------------------------------
-- Π over inner thinnings, one position at a time.

private
  ΠZZ : (P : Th zero zero → Set) → ((θ : Th zero zero) → P θ) ≃ P done
  ΠZZ P = (λ φ → φ done) , qinv→isEquiv (λ { p done → p }) (λ φ → funext λ { done → refl }) (λ _ → refl)

  ΠSZ : {m : ℕ} (P : Th (suc m) zero → Set) → ((θ : Th (suc m) zero) → P θ) ≃ ⊤
  ΠSZ P = (λ _ → tt) , qinv→isEquiv (λ _ ()) (λ φ → funext λ ()) (λ _ → refl)

  ΠZS : {n : ℕ} (P : Th zero (suc n) → Set) → ((θ : Th zero (suc n)) → P θ) ≃ ((θ : Th zero n) → P (skip θ))
  ΠZS P = (λ φ θ → φ (skip θ)) , qinv→isEquiv (λ { f (skip θ) → f θ }) (λ φ → funext λ { (skip θ) → refl }) (λ _ → refl)

  ΠSS : {m n : ℕ} (P : Th (suc m) (suc n) → Set)
      → ((θ : Th (suc m) (suc n)) → P θ) ≃ (((θ : Th m n) → P (keep θ)) × ((θ : Th (suc m) n) → P (skip θ)))
  ΠSS P = (λ φ → (λ θ → φ (keep θ)) , (λ θ → φ (skip θ)))
        , qinv→isEquiv (λ { (f , g) (keep θ) → f θ ; (f , g) (skip θ) → g θ })
                       (λ φ → funext λ { (keep θ) → refl ; (skip θ) → refl }) (λ _ → refl)

ΠE : (a b : ℕᵉ) (P : Th ⌈ a ⌉ ⌈ b ⌉ → Set) → ((θ : Th ⌈ a ⌉ ⌈ b ⌉) → P θ) ≃ ΠTh a b (λ θ → P ⌜ θ ⌝)
ΠE zero    zero    P = ΠZZ P
ΠE (suc a) zero    P = ΠSZ P
ΠE zero    (suc b) P = ΠZS P ● ΠE zero b (λ θ → P (skip θ))
ΠE (suc a) (suc b) P = ΠSS P ● ×-equiv (ΠE a b (λ θ → P (keep θ))) (ΠE (suc a) b (λ θ → P (skip θ)))

ΠE-ix : (a b : ℕᵉ) (P : Th ⌈ a ⌉ ⌈ b ⌉ → Set) (φ : (θ : Th ⌈ a ⌉ ⌈ b ⌉) → P θ) (θ : Thᵉ a b)
      → ix (fst (ΠE a b P) φ) θ ≡ φ ⌜ θ ⌝
ΠE-ix zero    zero    P φ done     = refl
ΠE-ix zero    (suc b) P φ (skip θ) = ΠE-ix zero b (λ θ → P (skip θ)) (λ θ → φ (skip θ)) θ
ΠE-ix (suc a) (suc b) P φ (keep θ) = ΠE-ix a b (λ θ → P (keep θ)) (λ θ → φ (keep θ)) θ
ΠE-ix (suc a) (suc b) P φ (skip θ) = ΠE-ix (suc a) b (λ θ → P (skip θ)) (λ θ → φ (skip θ)) θ
