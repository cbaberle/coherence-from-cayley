{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- J over a tuple of independent based paths, and lemmas for paths and
-- reflexivity along outer equalities.
--
--   Jb0            J at one based path, stated so that a stuck instance
--                  mentions neither the family of the tuple nor its points;
--   JΠℓ, JΠℓ-β     J over a tuple of based paths, into any universe, by
--                  recursion on the shape of the tuple, and its β-law (an
--                  outer equality);
--   JDat, pathCoe, happ
--                  a function of a point and a diagram at outer-equal
--                  arguments; path types and outer equalities of functions;
--   reflΠ-ix, RC, reflCoe
--                  the entries of the reflexive tuple, and refl at a
--                  coerced point, are coercions of refl;
--   topᵉ           the top face of Δ^d.
------------------------------------------------------------------------

module Cayley.Comparison.Model.JOnTuples where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; ΠTh ; ix ; tab ; ix-tab)
open import Cayley.Comparison.Model.JUpToEquality using (reflΠ)

------------------------------------------------------------------------
-- Level-polymorphic coercions.

coeℓ : {lv : Level} {A B : Set lv} → A ≡ᶠ B → A → B
coeℓ reflᶠ a = a

coeℓ-tr : {lv : Level} {A B C : Set lv} (p : A ≡ᶠ B) (q : B ≡ᶠ C) (x : A) → coeℓ q (coeℓ p x) ≡ᶠ coeℓ (trᶠ p q) x
coeℓ-tr reflᶠ q x = reflᶠ

coeℓ-loop : {lv : Level} {A : Set lv} (p : A ≡ᶠ A) (x : A) → coeℓ p x ≡ᶠ x
coeℓ-loop reflᶠ x = reflᶠ

------------------------------------------------------------------------
-- J over a tuple of based paths, level-polymorphic (Model.JUpToEquality.JΠ).

-- J at a single based path, over the point's type only: JΠℓ's base
-- clause goes through it, so that a stuck leaf mentions F done and
-- x done, not the families F and x over the outer Thᵉ.
Jb0 : {A : Set} (u : A) {lv : Level} (C : (y : A) → u ≡ y → Set lv) → C u refl → (y : A) (p : u ≡ y) → C y p
Jb0 u C c _ refl = c

JΠℓ : {a b : ℕᵉ} {F : Thᵉ a b → Set} (x : (τ : Thᵉ a b) → F τ) {lv : Level}
      (C : (Y : ΠTh a b F) → ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} Y τ) → Set lv)
    → C (tab x) (reflΠ x) → (Y : ΠTh a b F) (Q : ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} Y τ)) → C Y Q
JΠℓ {zero}  {zero}  x C c Y Q = Jb0 (x done) C c Y Q
JΠℓ {suc a} {zero}  x C c tt tt = c
JΠℓ {zero}  {suc b} x C c Y Q = JΠℓ (λ θ → x (skip θ)) C c Y Q
JΠℓ {suc a} {suc b} x C c (Y₁ , Y₂) (Q₁ , Q₂) =
  JΠℓ (λ θ → x (keep θ)) (λ Y₁' Q₁' → C (Y₁' , Y₂) (Q₁' , Q₂))
      (JΠℓ (λ θ → x (skip θ)) (λ Y₂' Q₂' → C (tab (λ θ → x (keep θ)) , Y₂') (reflΠ (λ θ → x (keep θ)) , Q₂')) c Y₂ Q₂)
      Y₁ Q₁

JΠℓ-β : {a b : ℕᵉ} {F : Thᵉ a b → Set} (x : (τ : Thᵉ a b) → F τ) {lv : Level}
        (C : (Y : ΠTh a b F) → ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} Y τ) → Set lv) (c : C (tab x) (reflΠ x))
      → JΠℓ x C c (tab x) (reflΠ x) ≡ᶠ c
JΠℓ-β {zero}  {zero}  x C c = reflᶠ
JΠℓ-β {suc a} {zero}  x C c = reflᶠ
JΠℓ-β {zero}  {suc b} x C c = JΠℓ-β (λ θ → x (skip θ)) C c
JΠℓ-β {suc a} {suc b} x C c =
  trᶠ (JΠℓ-β (λ θ → x (keep θ)) (λ Y₁' Q₁' → C (Y₁' , tab (λ θ → x (skip θ))) (Q₁' , reflΠ (λ θ → x (skip θ))))
             (JΠℓ (λ θ → x (skip θ)) (λ Y₂' Q₂' → C (tab (λ θ → x (keep θ)) , Y₂') (reflΠ (λ θ → x (keep θ)) , Q₂')) c
                  (tab (λ θ → x (skip θ))) (reflΠ (λ θ → x (skip θ)))))
      (JΠℓ-β (λ θ → x (skip θ)) (λ Y₂' Q₂' → C (tab (λ θ → x (keep θ)) , Y₂') (reflΠ (λ θ → x (keep θ)) , Q₂')) c)

------------------------------------------------------------------------
-- Generic outer lemmas for E and dres-refl.

-- A function of a point and a diagram, at outer-equal arguments.
JDat : {S : Set} {D : S → Set} {V : S → Set} (f : (s : S) → D s → V s → Set) {s₀ s₁ : S} (e₁ : s₀ ≡ᶠ s₁)
       {q₀ : D s₀} {q₁ : D s₁} → coeᶠ (apᶠ D e₁) q₀ ≡ᶠ q₁ → (y : V s₀) → f s₀ q₀ y ≡ᶠ f s₁ q₁ (coeᶠ (apᶠ V e₁) y)
JDat f reflᶠ reflᶠ y = reflᶠ

pathCoe : {S : Set} (V : S → Set) {s₀ s₁ : S} (e : s₀ ≡ᶠ s₁) (u : V s₁) (y : V s₀)
        → (u ≡ coeᶠ (apᶠ V e) y) ≡ᶠ (coeᶠ (apᶠ V (symᶠ e)) u ≡ y)
pathCoe V reflᶠ u y = reflᶠ

happ : {lv : Level} {A : Set} {B : A → Set lv} {f g : (z : A) → B z} → f ≡ᶠ g → (z : A) → f z ≡ᶠ g z
happ reflᶠ z = reflᶠ

------------------------------------------------------------------------
-- Lemmas for dres-refl.

reflΠ-ix : {a b : ℕᵉ} {F : Thᵉ a b → Set} (x : (τ : Thᵉ a b) → F τ) (w : Thᵉ a b)
         → ix {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} (tab x) τ} (reflΠ x) w
           ≡ᶠ coeᶠ (apᶠ (λ v → x w ≡ v) (symᶠ (ix-tab {a} {b} {F} x w))) refl
reflΠ-ix {zero}  {zero}  x done     = reflᶠ
reflΠ-ix {zero}  {suc b} x (skip w) = reflΠ-ix (λ θ → x (skip θ)) w
reflΠ-ix {suc a} {suc b} x (keep w) = reflΠ-ix (λ θ → x (keep θ)) w
reflΠ-ix {suc a} {suc b} x (skip w) = reflΠ-ix (λ θ → x (skip θ)) w

RC : {A B : Set} (c : A ≡ᶠ B) (z : A) → (z ≡ z) ≡ᶠ (coeᶠ c z ≡ coeᶠ c z)
RC reflᶠ z = reflᶠ

reflCoe : {A B : Set} (c : A ≡ᶠ B) (z : A) → refl {x = coeᶠ c z} ≡ᶠ coeᶠ (RC c z) refl
reflCoe reflᶠ z = reflᶠ

------------------------------------------------------------------------
-- The tower of IdV, its reflexive diagram, and J.

  -- The labels of sk at a face, as the base points of the top layer.

  -- The top layer's label types at the reflexive lower diagram are
  -- identity types, up to outer equality.

------------------------------------------------------------------------
-- The relational J-extension at arity d: J over the full based-path
-- simplex at the top face, and its β-law (outer at a variable d).

topᵉ : (d : ℕᵉ) → Thᵉ d d
topᵉ zero    = done
topᵉ (suc d) = keep (topᵉ d)
