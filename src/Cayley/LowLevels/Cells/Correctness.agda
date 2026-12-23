{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Correctness at levels 2 and 3 holds with the cells K₄ and K₅ computed from
-- the Cayley translation.
--
-- A level-2 structure is a composition law, an associator, and a filler of
-- K₄, and a level-3 structure adds a filler of K₅.  This follows from the
-- theorems at levels 2 and 3 (S₂≃Pent in Level2.Correctness, and S₃K in
-- Level3.Correctness) and the comparisons of Cells.K5Comparison: K₄ ≃ Pent,
-- and over it the two forms of K₅.
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.Correctness (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Level2.Correctness Ob using (S₂≃Pent)
open import Cayley.LowLevels.Level3.Correctness Ob using (S₃K)
import Cayley.LowLevels.Cells.K5Comparison Ob as C
import Cayley.LowLevels.Cells.K4K5K6 Ob as M6

module _ {G : Graph} where

  S₂≃K₄ : S 2 G ≃ Σ (Comp G) (λ m → Σ (Assoc m) (λ α → M6.Cells.K₄ m α))
  S₂≃K₄ = S₂≃Pent ● Σ-fib (λ m → Σ-fib (λ α → ≃-sym (C.Cmp.unconvE m α)))

  S₃≃K₅ : S 3 G ≃ Σ (Comp G) (λ m → Σ (Assoc m) (λ α → Σ (M6.Cells.K₄ m α) (M6.Cells.K₅ m α)))
  S₃≃K₅ = S₃K ● Σ-fib (λ m → Σ-fib (λ α → ≃-sym (C.Cmp.ΣK₅≃ΣK5 m α)))
