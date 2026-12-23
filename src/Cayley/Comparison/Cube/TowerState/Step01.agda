{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Parallel paths in a contractible type are equal, and a Σ-type of
-- contractible types over a contractible type is contractible.
--
--   contr-paths   p ≡ q for p, q : x ≡ y in a contractible type;
--   Σ-contr       isContr (Σ A B), from isContr A and isContr (B a) for all
--                 a.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step01 where

open import Cayley.Foundations.Prelude

------------------------------------------------------------------------
-- Generic lemmas.

-- paths in a contractible type are unique
contr-paths : {A : Set ℓ} → isContr A → {x y : A} (p q : x ≡ y) → p ≡ q
contr-paths {A = A} (c , h) {x} p q = lem p ∙ sym (lem q)
  where
    lem : {y : A} (p : x ≡ y) → p ≡ sym (h x) ∙ h y
    lem refl = sym (∙-invˡ (h x))

Σ-contr : {A : Set ℓ} {B : A → Set ℓ'} → isContr A → ((a : A) → isContr (B a)) → isContr (Σ A B)
Σ-contr {A = A} {B} (a₀ , ha) hb = (a₀ , fst (hb a₀)) , λ u → lemma (ha (fst u)) (snd u)
  where
    lemma : {a : A} (p : a₀ ≡ a) (b : B a) → _≡_ {A = Σ A B} (a₀ , fst (hb a₀)) (a , b)
    lemma refl b = ap (λ v → a₀ , v) (snd (hb a₀) b)
