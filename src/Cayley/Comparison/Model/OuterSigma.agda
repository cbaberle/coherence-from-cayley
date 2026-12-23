{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Σ-types in the outer theory, from which towers are built, and transport of
-- pairs and tuples along outer equalities of their indices.
--
--   Σᵉ, ⊤ᵉ₁    outer Σ-types and the outer unit type;
--   trF⊤       transport of a point of the unit type;
--   pairD      a transported pair is the pair of the transported
--              components, for families over (index, point);
--   trG-tab    a transported tuple is the tuple of transported entries;
--   trF-fst    transport in a family that reads only the first component.
------------------------------------------------------------------------

module Cayley.Comparison.Model.OuterSigma where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; ΠTh ; tab)
open import Cayley.Comparison.Model.OuterTransport

------------------------------------------------------------------------
-- Outer records.

record ⊤ᵉ₁ : SSet₁ where
  constructor ttᵉ

record Σᵉ {a b : Level} (A : SSet a) (B : A → SSet b) : SSet (a ⊔ b) where
  constructor _,ᵉ_
  field
    fstᵉ : A
    sndᵉ : B fstᵉ
open Σᵉ public

------------------------------------------------------------------------
-- Generic coercion lemmas.

module _ {I : SSet} {S : I → Set} where

  trF⊤ : {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t) → trF {S = S} (λ _ _ → ⊤) e p tt ≡ᶠ tt
  trF⊤ reflᵉ reflᶠ = reflᶠ

  pairD : {A : (i : I) → S i → Set} {B : (i : I) (s : S i) → A i s → Set} {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
          (p : trᵉ S e s ≡ᶠ t) {a : A i s} {b : B i s a} {a' : A j t} {b' : B j t a'} (pa : trF A e p a ≡ᶠ a')
        → trG {S = S} {T = A} {U = λ _ _ → ⊤} (λ i s x _ → B i s x) e p pa (trF⊤ e p) b ≡ᶠ b'
        → trF {S = S} (λ i s → Σ (A i s) (B i s)) e p (a , b) ≡ᶠ (a' , b')
  pairD reflᵉ reflᶠ reflᶠ reflᶠ = reflᶠ

  trG-tab : {T : (i : I) → S i → Set} {a b : ℕᵉ} (G : (i : I) (s : S i) → T i s → Thᵉ a b → Set)
            {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t) {x : T i s} {x' : T j t} (px : trF T e p x ≡ᶠ x')
            (f : (w : Thᵉ a b) → G i s x w)
          → trG {S = S} {T = T} {U = λ _ _ → ⊤} (λ i s x _ → ΠTh a b (G i s x)) e p px (trF⊤ e p) (tab f)
            ≡ᶠ tab (λ w → trG {S = S} {T = T} {U = λ _ _ → ⊤} (λ i s x _ → G i s x w) e p px (trF⊤ e p) (f w))
  trG-tab G reflᵉ reflᶠ reflᶠ f = reflᶠ

-- A family that reads only the first component of a pair point.
trF-fst : {I : SSet} {S₁ : I → Set} {S₂ : (i : I) → S₁ i → Set} (A₀ : (i : I) → S₁ i → Set)
          {i j : I} (e : i ≡ᵉ j) {s : Σ (S₁ i) (S₂ i)} {t : Σ (S₁ j) (S₂ j)}
          (p : trᵉ (λ i → Σ (S₁ i) (S₂ i)) e s ≡ᶠ t) (p₁ : trᵉ S₁ e (fst s) ≡ᶠ fst t) (x : A₀ i (fst s))
        → trF {S = λ i → Σ (S₁ i) (S₂ i)} (λ i s → A₀ i (fst s)) e p x ≡ᶠ trF {S = S₁} A₀ e p₁ x
trF-fst A₀ reflᵉ reflᶠ reflᶠ x = reflᶠ
