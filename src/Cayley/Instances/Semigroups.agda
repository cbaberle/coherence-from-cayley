{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The type of ∞-semigroup structures on a type, as ∞-semicategory structures
-- with one object.
--
-- It also has the canonical ∞-semigroup of endomorphisms of a type,
-- homomorphisms of ∞-semigroups, and correctness at level 1: a structure of
-- level 1 is an associative binary operation (ASemigroup₁≃).
------------------------------------------------------------------------

module Cayley.Instances.Semigroups where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
import Cayley.Recursion.Structures ⊤ as R
import Cayley.LowLevels.Level1 ⊤ as L1

-- A type, regarded as a graph with one object.
B : Set → R.Graph
B Y _ _ = Y

-- Semigroup structures of level n (an A_{n+2}-structure, non-unital).
ASemigroup : ℕ → Set → Set₁
ASemigroup n Y = R.S n (B Y)

-- ∞-semigroup structures.
∞Semigroup : Set → Set₁
∞Semigroup Y = R.SC (B Y)

-- The multiplication of a structure of any level.
mult : {n : ℕ} {Y : Set} → ASemigroup n Y → Y → Y → Y
mult {n} s x y = R.mul (R.Stage∞ n) s tt tt tt x y

-- The Cayley target of Y: with one object, Yon (B Y) tt tt = ⊤ → Y → Y,
-- i.e. End Y up to the trivial Π over ⊤.
End-is-Yon : (Y : Set) → R.Yon (B Y) tt tt ≡ (⊤ → Y → Y)
End-is-Yon Y = refl

-- The canonical ∞-semigroup structure on endomorphisms.
endo∞ : (Y : Set) → R.SC (R.Fam {⊤} (λ _ _ → Y))
endo∞ Y = R.canSC (λ _ _ → Y)

-- Homomorphisms of ∞-semigroups.
∞Hom : {Y Z : Set} → (Y → Z) → ∞Semigroup Y → ∞Semigroup Z → Set₁
∞Hom f s t = R.Fun∞ (λ _ _ → f) s t

------------------------------------------------------------------------
-- Correctness at level 1 (uses PA, not Ax∞): a level-1 semigroup
-- structure is exactly an associative binary operation.

isAssoc : {Y : Set} → (Y → Y → Y) → Set
isAssoc {Y} μ = (x y z : Y) → μ (μ x y) z ≡ μ x (μ y z)

ASemigroup₁≃ : (Y : Set) → ASemigroup 1 Y ≃ Σ (Y → Y → Y) isAssoc
ASemigroup₁≃ Y =
    L1.S₁≃Assoc
  ● ≃-sym (Σ-base one-object L1.Assoc)
  ● Σ-fib (λ μ → (λ k x y z → k tt tt tt x y tt z)
               , qinv→isEquiv (λ k _ _ _ x y _ z → k x y z) (λ _ → refl) (λ _ → refl))
  where
    one-object : (Y → Y → Y) ≃ R.Comp (B Y)
    one-object = (λ μ _ _ _ → μ)
               , qinv→isEquiv (λ c → c tt tt tt) (λ _ → refl) (λ _ → refl)
