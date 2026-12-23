{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Semicategory structures of level n, ∞-semicategory structures, and
-- ∞-functor data, for graphs with a fixed type of objects.
--
-- Later modules import the recursion from here.
--
-- Re-exports the recursion step (Recursion.Step) and the canonical tower
-- (Recursion.CanonicalTower), and evaluates the latter at Ob:
--
--   Stage∞ n  =  the n-th canonical stage, at Ob
--   S n H     =  semicategory structures of level n on H
--
-- with S (suc n) H judgmentally Σ (S n H) (Top (Stage∞ n)).  An
-- ∞-semicategory structure (SC) is a compatible sequence of structures of
-- every level, and ∞-functor data (Fun∞) are a compatible sequence of homs.
------------------------------------------------------------------------

module Cayley.Recursion.Structures (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Recursion.Step Ob public
open import Cayley.Recursion.CanonicalTower public

------------------------------------------------------------------------
-- The canonical tower at Ob.

canon : (n : ℕ) → Partial' n
canon = canon'

ext : (n : ℕ) (p : Partial' n) → Oracle (stageAt' n p Ob)
ext n p = ext' n p Ob

Stage∞ : ℕ → Stage
Stage∞ n = stageAt' n (canon n) Ob

-- Semicategory structures of level n (on graphs with objects Ob).
S : ℕ → Graph → Set₁
S n = Str (Stage∞ n)

-- By construction, S (suc n) H is judgmentally Σ (S n H) (Top …).
S-suc : (n : ℕ) (H : Graph) → S (suc n) H ≡ Σ (S n H) (Top (Stage∞ n))
S-suc n H = refl

------------------------------------------------------------------------
-- ∞-semicategory structures, and ∞-functor data between them.

-- A coherent sequence of structures of every level.
SC : Graph → Set₁
SC H = Σ ((n : ℕ) → S n H) (λ s → (n : ℕ) → fst (s (suc n)) ≡ s n)

-- The canonical ∞-semicategory structure on a family category.
canSC : {Ob' : Set} (P : Ob → Ob' → Set) → SC (Fam P)
canSC {Ob'} P = (λ n → can (Stage∞ n) Ob' P) , (λ n → refl)

-- Identity-on-objects ∞-functor data on a graph map F, between two
-- ∞-semicategory structures.
Fun∞ : {H K : Graph} (F : GMap H K) → SC H → SC K → Set₁
Fun∞ F (s , cs) (t , ct) =
  Σ ((n : ℕ) → Hom (S n) F (s n) (t n))
    (λ h → (n : ℕ) → tr₂ (Hom (S n) F) (cs n) (ct n) (restrict fst (h (suc n)))
                     ≡ h n)
