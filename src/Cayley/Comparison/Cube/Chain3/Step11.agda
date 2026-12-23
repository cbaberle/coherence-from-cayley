{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The compatibility of η with the maps between two levels, computed after
-- applying the equivalence of the lower level.
--
-- Two equivalences e₁ and e₀, one for each level, are joined by a square.
-- Tower.Step23.EtaCoh proves that their units η are compatible (ηᵒ-coh), by
-- the injectivity of e₀; what can be computed about that path is its image
-- under e₀:
--
--   τc   the base of ηᵒ-coh (its image under ap of the equivalence e₀)
--        is the explicit composite L it is defined from, in which τ at
--        both levels and coh appear once each (Chain3.Step10.ap-inj-ret).
--
-- So no further datum enters β's level step on the ε/η side: its base 3-cell
-- (Chain3.Step12) is algebra among coh, τ at the two levels, and the base
-- 2-paths of the relocations.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step11 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∙)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ)
open import Cayley.Comparison.Cube.Tower.Step23 using (ηᵒ ; module EtaCoh ; ∙-assoc' ; cancel')
import Cayley.Comparison.Cube.Chain3.Step10 as W1

module TauCompat {P₁ P₀ M₁ M₀ : Set} (e₁ : P₁ ≃ M₁) (e₀ : P₀ ≃ M₀) (pA : P₁ → P₀) (pB : M₁ → M₀)
                 (nat : (π : P₁) → pB (fst e₁ π) ≡ fst e₀ (pA π))
                 (m : (μ : M₁) → pA (inv e₁ μ) ≡ inv e₀ (pB μ))
                 (coh : (μ : M₁) → ap pB (ε'ᵒ e₁ μ) ≡ nat (inv e₁ μ) ∙ ap (fst e₀) (m μ) ∙ ε'ᵒ e₀ (pB μ)) where

  open EtaCoh e₁ e₀ pA pB nat m coh

  -- EtaCoh.ηᵒ-coh's defining composite (its where-clause, verbatim).
  L : (π : P₁) → ap (fst e₀) (ap pA (ηᵒ e₁ π)) ≡ ap (fst e₀) (m (fst e₁ π) ∙ ap (inv e₀) (nat π) ∙ ηᵒ e₀ (pA π))
  L π =
      natL (ηᵒ e₁ π)
    ∙ ap (λ r → sym (nat a) ∙ ap pB r ∙ nat π) (τᵒ e₁ π)
    ∙ ap (λ r → sym (nat a) ∙ r ∙ nat π) (coh (fst e₁ π))
    ∙ ap (λ r → sym (nat a) ∙ r) (∙-assoc' (nat a) (ap (fst e₀) (m (fst e₁ π)) ∙ ε'ᵒ e₀ (pB (fst e₁ π))) (nat π))
    ∙ cancel' (nat a) ((ap (fst e₀) (m (fst e₁ π)) ∙ ε'ᵒ e₀ (pB (fst e₁ π))) ∙ nat π)
    ∙ ∙-assoc' (ap (fst e₀) (m (fst e₁ π))) (ε'ᵒ e₀ (pB (fst e₁ π))) (nat π)
    ∙ ap (λ r → ap (fst e₀) (m (fst e₁ π)) ∙ r) (natε (nat π))
    ∙ ap (λ r → ap (fst e₀) (m (fst e₁ π)) ∙ ap (fst e₀) (ap (inv e₀) (nat π)) ∙ r) (sym (τᵒ e₀ (pA π)))
    ∙ ap (λ r → ap (fst e₀) (m (fst e₁ π)) ∙ r) (sym (ap-∙ (fst e₀) (ap (inv e₀) (nat π)) (ηᵒ e₀ (pA π))))
    ∙ sym (ap-∙ (fst e₀) (m (fst e₁ π)) (ap (inv e₀) (nat π) ∙ ηᵒ e₀ (pA π)))
    where
      a = inv e₁ (fst e₁ π)

  -- The base of the η-coherence is that composite.
  τc : (π : P₁) → ap (ap (fst e₀)) (ηᵒ-coh π) ≡ L π
  τc π = W1.ap-inj-ret e₀ (ap pA (ηᵒ e₁ π)) (m (fst e₁ π) ∙ ap (inv e₀) (nat π) ∙ ηᵒ e₀ (pA π)) (L π)
