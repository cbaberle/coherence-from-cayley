{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Transport of thinnings along equalities of degrees commutes with
-- composition, and the inclusion of a face does not depend on the proof that
-- its degree is smaller.
--
-- Keep.Step03 uses both to compare the labels of a cone and of its face.
--
--   ThD-⊙    transport along equalities of degrees commutes with ⊙;
--   ΔE-irr   ΔE (s , q) does not depend on the inequality q.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_)
open import Cayley.Instances.SimplexStructure using (<-isProp)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_ ; ΔE)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.Assembly.ConeStepBase using () renaming (ThE to ThD)

------------------------------------------------------------------------
-- Degree transport commutes with composition.

ThD-⊙ : {a a' b b' c c' : ℕ} (ea : a ≡ a') (eb : b ≡ b') (ec : c ≡ c') (s : Th b c) (t : Th a b)
      → fst (ThD eb ec) s ⊙ fst (ThD ea eb) t ≡ fst (ThD ea ec) (s ⊙ t)
ThD-⊙ refl refl refl s t = refl

-- The face inclusion does not see the inequality.
ΔE-irr : {m n : ℕ} (s : Th (suc m) (suc n)) (q q' : m < n) → fst ΔE (s , q) ≡ fst ΔE (s , q')
ΔE-irr s q q' = ap (λ r → fst ΔE (s , r)) (<-isProp q q')
