{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The first peel, packaged as the step in the data that Assembly.Interface
-- expects.
--
-- This is the record StepP at Assembly.Interface's dimension K
-- (DependentSide.Tower's ℕᵉ; K = M + 1 = ⌈ j ⌉ + 3 in the instance), with C'
-- = CayleySide.Main (suc j).Dataᴾ γδ and C = CayleySide.Main j .Dataᴾ γδ.
--
-- The cones CS are given (they are StepS.CS' one dimension down).  The cone
-- of the first peel is Assembly.Cones's at n = M + 1, with index proof
-- Assembly.PeelingInstance.Models.<-suc M M and the cone (R1) ρ; cv
-- identifies it with CS L K ≤r.  It is λ L → ≃-refl when the two agree on
-- the nose.  The index K belongs to DependentSide.Tower's ℕᵉ and the Cayley
-- side's j to that of Translation.Words, so ⌈ K ⌉ and suc (CayleySide.Main.N
-- j) need not agree judgmentally: cv is where that coercion goes.
--
-- Kept apart from Assembly.PeelingStep so that only this module reads
-- Assembly.Interface.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ)
import Cayley.Comparison.Assembly.PeelingHypotheses as PeelingHypotheses

module Cayley.Comparison.Assembly.PeelingStepInstance (j : ℕᵉ) (ρ : PeelingHypotheses.R1cone j) (ρB : PeelingHypotheses.R1big j) (r2 : PeelingHypotheses.R2big j ρ ρB) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib)
import Cayley.Comparison.DependentSide.Tower as DepN
open import Cayley.Comparison.Assembly.Interface using (StepP ; _≤ᵉ_ ; ≤r)
open import Cayley.Comparison.Assembly.PeelingStep j ρ ρB r2

-- At the core's dimension K, over its cones CS.
stepP : (K : DepN.ℕᵉ) (CS : C → (n : DepN.ℕᵉ) → K ≤ᵉ n → Set) → ((L : C) → ConeA L ≃ CS L K ≤r) → StepP K C CS
stepP K CS cv = record
  { C'   = C'
  ; peel = peelA ● Σ-fib (λ L → Σ-fib (λ X → Π-fib (λ _ → cv L))) }
