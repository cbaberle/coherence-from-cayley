{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Transport along outer equalities of indices, which the simplicial model
-- uses to compare data at faces that are equal but not judgmentally so.
--
--   symᵉ, trᵉ     symmetry, and transport of a family over the indices;
--   trF, trG      transport of a family over (index, point), and over
--                 (index, point, two values over the point);
--   trF≡, trG≡    the outer equalities of types that they are coercions
--                 along (trF-coe, trG-coe);
--   coeAgree, agreeC
--                 two coercions of a section's values at outer-equal
--                 indices into one type agree, by outer K;
--   pairE, trF-tab
--                 transport of pairs and of tuples.
------------------------------------------------------------------------

module Cayley.Comparison.Model.OuterTransport where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; ΠTh ; tab)

------------------------------------------------------------------------
-- Outer lemmas.

symᵉ : {A : SSet} {x y : A} → x ≡ᵉ y → y ≡ᵉ x
symᵉ reflᵉ = reflᵉ

-- Transport of an inner family along an outer equality of outer indices.
trᵉ : {I : SSet} (S : I → Set) {i j : I} → i ≡ᵉ j → S i → S j
trᵉ S reflᵉ s = s

-- A family over (index, point), along an index equality and a path of
-- points over it.
trF : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
    → trᵉ S e s ≡ᶠ t → F i s → F j t
trF F reflᵉ reflᶠ x = x

-- ... and its value as a coercion.
trF≡ : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
     → trᵉ S e s ≡ᶠ t → F i s ≡ᶠ F j t
trF≡ F reflᵉ reflᶠ = reflᶠ

trF-coe : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
          (p : trᵉ S e s ≡ᶠ t) (x : F i s) → trF F e p x ≡ᶠ coeᶠ (trF≡ F e p) x
trF-coe F reflᵉ reflᶠ x = reflᶠ

-- A family over (index, point, two values over the point).
trG : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
      {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t)
      {x : T i s} {x' : T j t} → trF T e p x ≡ᶠ x' → {u : U i s} {u' : U j t} → trF U e p u ≡ᶠ u'
    → G i s x u → G j t x' u'
trG G reflᵉ reflᶠ reflᶠ reflᶠ g = g

trG≡ : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
       {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t)
       {x : T i s} {x' : T j t} → trF T e p x ≡ᶠ x' → {u : U i s} {u' : U j t} → trF U e p u ≡ᶠ u'
     → G i s x u ≡ᶠ G j t x' u'
trG≡ G reflᵉ reflᶠ reflᶠ reflᶠ = reflᶠ

trG-coe : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
          {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t)
          {x : T i s} {x' : T j t} (px : trF T e p x ≡ᶠ x') {u : U i s} {u' : U j t} (pu : trF U e p u ≡ᶠ u')
          (g : G i s x u) → trG G e p px pu g ≡ᶠ coeᶠ (trG≡ G e p px pu) g
trG-coe G reflᵉ reflᶠ reflᶠ reflᶠ g = reflᶠ

infixr 5 _∙ᶠ_
_∙ᶠ_ : {ℓ : Level} {A : Set ℓ} {x y z : A} → x ≡ᶠ y → y ≡ᶠ z → x ≡ᶠ z
_∙ᶠ_ = trᶠ

coe-trᶠ : {A B C : Set} (p : A ≡ᶠ B) (q : B ≡ᶠ C) (x : A) → coeᶠ q (coeᶠ p x) ≡ᶠ coeᶠ (trᶠ p q) x
coe-trᶠ reflᶠ q x = reflᶠ

-- Two coercions of a section's values at outer-equal indices into the
-- same type agree (outer K).
coeAgree : {I : SSet} (F₀ : I → Set) (x : (u : I) → F₀ u) {u₁ u₂ : I} → u₁ ≡ᵉ u₂
         → {T : Set} (c₁ : F₀ u₁ ≡ᶠ T) (c₂ : F₀ u₂ ≡ᶠ T) → coeᶠ c₁ (x u₁) ≡ᶠ coeᶠ c₂ (x u₂)
coeAgree F₀ x reflᵉ c₁ c₂ = coe-irrᶠ c₁ c₂ _

-- The same, for any two maps that are coercions.
agreeC : {I : SSet} (F₀ : I → Set) (x : (u : I) → F₀ u) {u₁ u₂ : I} → u₁ ≡ᵉ u₂ → {T : Set}
         (f : F₀ u₁ → T) (g : F₀ u₂ → T) (cf : F₀ u₁ ≡ᶠ T) (cg : F₀ u₂ ≡ᶠ T)
       → ((z : F₀ u₁) → f z ≡ᶠ coeᶠ cf z) → ((z : F₀ u₂) → g z ≡ᶠ coeᶠ cg z) → f (x u₁) ≡ᶠ g (x u₂)
agreeC F₀ x e f g cf cg hf hg = trᶠ (hf _) (trᶠ (coeAgree F₀ x e cf cg) (symᶠ (hg _)))

-- Pairs along an index equality.
pairE : {I : SSet} {A : I → Set} {B : (i : I) → A i → Set} {i j : I} (e : i ≡ᵉ j)
        {a : A i} {b : B i a} {a' : A j} {b' : B j a'} (p : trᵉ A e a ≡ᶠ a')
      → trF B e p b ≡ᶠ b' → trᵉ (λ i → Σ (A i) (B i)) e (a , b) ≡ᶠ (a' , b')
pairE reflᵉ reflᶠ reflᶠ = reflᶠ

-- Transport of a tabulated product, pointwise.
trF-tab : {I : SSet} {S : I → Set} {a b : ℕᵉ} (G : (i : I) → S i → Thᵉ a b → Set)
          {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t) (f : (w : Thᵉ a b) → G i s w)
        → trF (λ i s → ΠTh a b (G i s)) e p (tab f) ≡ᶠ tab (λ w → trF (λ i s → G i s w) e p (f w))
trF-tab G reflᵉ reflᶠ f = reflᶠ
