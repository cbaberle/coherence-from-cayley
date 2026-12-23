{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- J along a type that is an identity type only up to an outer equality, and
-- the reflexive tuple of based paths.
--
-- J in the simplicial model is J over a simplex of based paths, taken one
-- dimension at a time.  Each layer is a tuple of independent based paths
-- over the layers below, and its types are identity types only up to
-- coercions.
--
--   reflΠ   the reflexive tuple at tab x.  It needs no coercion, because
--           ix (tab x) reduces along the same recursion;
--   Jb      J at one based path;
--   Jᶠ      J along an identity type that is one only up to an outer
--           equality of types, by outer K.
------------------------------------------------------------------------

module Cayley.Comparison.Model.JUpToEquality where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; symᶠ ; apᶠ ; Thᵉ ; keep ; skip ; ΠTh ; ix ; tab)

------------------------------------------------------------------------
-- Tuples of based paths.

-- The reflexive tuple at tab x.
reflΠ : {a b : ℕᵉ} {F : Thᵉ a b → Set} (x : (τ : Thᵉ a b) → F τ)
      → ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} (tab x) τ)
reflΠ {zero}  {zero}  x = refl
reflΠ {suc a} {zero}  x = tt
reflΠ {zero}  {suc b} x = reflΠ (λ θ → x (skip θ))
reflΠ {suc a} {suc b} x = reflΠ (λ θ → x (keep θ)) , reflΠ (λ θ → x (skip θ))

------------------------------------------------------------------------
-- J along an outer-coerced identity type.

coe-sym : {A B : Set} (e : A ≡ᶠ B) (b : B) → coeᶠ e (coeᶠ (symᶠ e) b) ≡ᶠ b
coe-sym reflᶠ b = reflᶠ

Jb : {A : Set} {u : A} (P : (y : A) → u ≡ y → Set) → P u refl → (y : A) (p : u ≡ y) → P y p
Jb P d _ refl = d

-- The label type T y is (u ≡ y) only up to an outer equality E y.
Jᶠ : {A : Set} {u : A} (T : A → Set) (E : (y : A) → (u ≡ y) ≡ᶠ T y) (C : (y : A) → T y → Set)
   → C u (coeᶠ (E u) refl) → (y : A) (q : T y) → C y q
Jᶠ T E C c y q = coeᶠ (apᶠ (C y) (coe-sym (E y) q)) (Jb (λ y p → C y (coeᶠ (E y) p)) c y (coeᶠ (symᶠ (E y)) q))
