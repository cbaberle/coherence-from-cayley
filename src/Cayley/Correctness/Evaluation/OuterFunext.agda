{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Consequences of function extensionality for outer equality, used to remove
-- coercions under binders.
--
-- Outer K alone does not reach under binders, for example in the motives of
-- the translated J (Evaluation.GenericJ).  Derived here:
--
--   * funext≅ᶠ, funext≅ᶠ₂: pointwise heterogeneous equality of functions
--     over a common domain gives their heterogeneous equality;
--   * Jstd≅: Jstd respects equality of motives and bases;
--   * JΠ≅: for a motive that is a two-argument Π-type, applied to its
--     two arguments (the shape of the translated J), the bases determine
--     the result;
--   * DJ: the semantic double J, the expected interpretation of the
--     translated J.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.OuterFunext where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_ ; reflᶠ ; Jstd)
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; ≡→≅ᶠ ; ≅→≡ᶠ)

open import Cayley.Axioms.OuterFunext public

------------------------------------------------------------------------
-- Heterogeneous function extensionality over a common domain.

private
  fe≅ : {A : Set} {B B' : A → Set} (eB : B ≡ᶠ B') {f : (a : A) → B a} {g : (a : A) → B' a}
      → ((a : A) → f a ≅ᶠ g a) → f ≅ᶠ g
  fe≅ reflᶠ h = ≡→≅ᶠ (funextᶠ λ a → ≅→≡ᶠ (h a))

funext≅ᶠ : {A : Set} {B B' : A → Set} {f : (a : A) → B a} {g : (a : A) → B' a}
         → ((a : A) → f a ≅ᶠ g a) → f ≅ᶠ g
funext≅ᶠ h = fe≅ (funextᶠ λ a → _≅ᶠ_.tyᶠ (h a)) h

funext≅ᶠ₂ : {A : Set} {B : A → Set} {C C' : (a : A) → B a → Set}
            {f : (a : A) (b : B a) → C a b} {g : (a : A) (b : B a) → C' a b}
          → ((a : A) (b : B a) → f a b ≅ᶠ g a b) → f ≅ᶠ g
funext≅ᶠ₂ h = funext≅ᶠ λ a → funext≅ᶠ (h a)

------------------------------------------------------------------------
-- Jstd, congruently.

Jstd≅ : {Z : Set} {z₀ : Z} {P P' : (z : Z) → z₀ ≡ z → Set} → P ≡ᶠ P'
      → {d : P z₀ refl} {d' : P' z₀ refl} → d ≅ᶠ d'
      → {z : Z} (q : z₀ ≡ z) → Jstd P d q ≅ᶠ Jstd P' d' q
Jstd≅ reflᶠ (hᶠ reflᶠ reflᶠ) q = hᶠ reflᶠ reflᶠ

-- For a motive that is a two-argument Π-type, applied to both arguments:
-- the bases determine the result.
JΠ≅ : {Z : Set} {z₀ : Z} {F : (z : Z) → z₀ ≡ z → Set} {G : (z : Z) (q : z₀ ≡ z) → F z q → Set}
      {R : (z : Z) (q : z₀ ≡ z) (t : F z q) → G z q t → Set}
      {B B' : (t : F z₀ refl) (q̂ : G z₀ refl t) → R z₀ refl t q̂} → B ≅ᶠ B'
    → {z : Z} (q : z₀ ≡ z) (t : F z q) (q̂ : G z q t)
    → Jstd (λ z q → (t : F z q) (q̂ : G z q t) → R z q t q̂) B q t q̂
      ≅ᶠ Jstd (λ z q → (t : F z q) (q̂ : G z q t) → R z q t q̂) B' q t q̂
JΠ≅ (hᶠ reflᶠ reflᶠ) q t q̂ = hᶠ reflᶠ reflᶠ

------------------------------------------------------------------------
-- The semantic double J: induction on a path q from a, then on a path
-- q̂ from â to t transported back along q.

DJ : {A : Set} {a : A} (T : A → Set) (â : T a)
     (M : (z : A) (q : a ≡ z) (t : T z) → â ≡ trJ T (symJ q) t → Set)
   → M a refl â refl
   → (z : A) (q : a ≡ z) (t : T z) (q̂ : â ≡ trJ T (symJ q) t) → M z q t q̂
DJ {a = a} T â M d z q =
  Jstd (λ z q → (t : T z) (q̂ : â ≡ trJ T (symJ q) t) → M z q t q̂) (λ t q̂ → Jstd (λ t q̂ → M a refl t q̂) d q̂) q
