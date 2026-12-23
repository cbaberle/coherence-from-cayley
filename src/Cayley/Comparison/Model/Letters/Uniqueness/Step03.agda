{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two facts about the outer order on natural numbers: j + 1 is at least 1,
-- and K ≥ m + 1 implies K ≥ m.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Uniqueness.Step03 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Uniqueness.Step02 using (Ge ; ge-refl ; ge-suc)

-- Orders used below.
ge1 : (j : ℕᵉ) → Ge ₑ1 (suc j)
ge1 zero    = ge-refl
ge1 (suc j) = ge-suc (ge1 j)

ge-pred : {m K : ℕᵉ} → Ge (suc m) K → Ge m K
ge-pred ge-refl    = ge-suc ge-refl
ge-pred (ge-suc g) = ge-suc (ge-pred g)
