{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- If the counits of two equivalences are compatible with projections between
-- them, then so are their units.
--
-- Over two equivalences e₁ : P₁ ≃ M₁ and e₀ : P₀ ≃ M₀ with projections pA :
-- P₁ → P₀ and pB : M₁ → M₀, homotopies nat : pB ∘ e₁ ~ e₀ ∘ pA and m :
-- pA ∘ e₁⁻¹ ~ e₀⁻¹ ∘ pB, and the ε-coherence of TopParts.PeelingCoherence's
-- Coh
--
--   ap pB (ε' e₁ μ) ≡ nat (e₁⁻¹ μ) ∙ ap e₀ (m μ) ∙ ε' e₀ (pB μ),
--
-- the η-coherence
--
--   ap pA (η e₁ π) ≡ m (e₁ π) ∙ ap e₀⁻¹ (nat π) ∙ η e₀ (pA π)
--
-- (ηᵒ-coh): apply ap e₀ (injective, ap-inj), move η e₁ across by the
-- naturality of nat (natL), turn ap e₁ η into ε' by the half-adjoint τ,
-- use the hypothesis, cancel, and move ε' e₀ back across nat (natε).
-- At RestParts.Tower's towers stb and sts are ≃-refl, so nat and m reduce to
-- refl and the right-hand side is η e₀ (pA π) on the nose.
--
--   ηᵒ, ηᵒ-β   an opaque copy of inv-η (as TopParts.CounitCoherence's ε'ᵒ: a
--              comparison of two spellings of inv-η at Peel.E (suc i)
--              compares by the arguments).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step23 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∙ ; τ ; apE)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ ; ε'ᵒ-β)

abstract
  ηᵒ : {A B : Set} (e : A ≃ B) (a : A) → inv e (fst e a) ≡ a
  ηᵒ e a = inv-η e a

  ηᵒ-β : {A B : Set} (e : A ≃ B) (a : A) → ηᵒ e a ≡ inv-η e a
  ηᵒ-β e a = refl

-- ap along an equivalence is injective.
ap-inj : {A B : Set} (e : A ≃ B) {x y : A} (p q : x ≡ y) → ap (fst e) p ≡ ap (fst e) q → p ≡ q
ap-inj e p q H = sym (inv-η (apE e) p) ∙ ap (inv (apE e)) H ∙ inv-η (apE e) q

∙-assoc' : {A : Set} {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) → (p ∙ q) ∙ r ≡ p ∙ q ∙ r
∙-assoc' refl q r = refl

cancel' : {A : Set} {x y z : A} (n : x ≡ y) (r : y ≡ z) → sym n ∙ n ∙ r ≡ r
cancel' refl r = refl

module EtaCoh {P₁ P₀ M₁ M₀ : Set} (e₁ : P₁ ≃ M₁) (e₀ : P₀ ≃ M₀) (pA : P₁ → P₀) (pB : M₁ → M₀)
              (nat : (π : P₁) → pB (fst e₁ π) ≡ fst e₀ (pA π))
              (m : (μ : M₁) → pA (inv e₁ μ) ≡ inv e₀ (pB μ))
              (coh : (μ : M₁) → ap pB (ε'ᵒ e₁ μ) ≡ nat (inv e₁ μ) ∙ ap (fst e₀) (m μ) ∙ ε'ᵒ e₀ (pB μ)) where

  -- The naturality of nat along a path of P₁.
  natL : {a π : P₁} (p : a ≡ π) → ap (fst e₀) (ap pA p) ≡ sym (nat a) ∙ ap pB (ap (fst e₁) p) ∙ nat π
  natL {a} refl = sym (∙-invˡ (nat a))

  -- The naturality of ε' e₀ along a path of M₀.
  natε : {y z : M₀} (q : y ≡ z) → ε'ᵒ e₀ y ∙ q ≡ ap (fst e₀) (ap (inv e₀) q) ∙ ε'ᵒ e₀ z
  natε {y} refl = ∙-unitʳ (ε'ᵒ e₀ y)

  -- ap e₁ η is ε' (half-adjoint), with the opaque copies.
  τᵒ : {A B : Set} (e : A ≃ B) (a : A) → ap (fst e) (ηᵒ e a) ≡ ε'ᵒ e (fst e a)
  τᵒ e a = ap (ap (fst e)) (ηᵒ-β e a) ∙ τ e a ∙ sym (ε'ᵒ-β e (fst e a))

  ηᵒ-coh : (π : P₁) → ap pA (ηᵒ e₁ π) ≡ m (fst e₁ π) ∙ ap (inv e₀) (nat π) ∙ ηᵒ e₀ (pA π)
  ηᵒ-coh π = ap-inj e₀ (ap pA (ηᵒ e₁ π)) (m (fst e₁ π) ∙ ap (inv e₀) (nat π) ∙ ηᵒ e₀ (pA π)) lhs≡rhs
    where
      a = inv e₁ (fst e₁ π)
      lhs≡rhs : ap (fst e₀) (ap pA (ηᵒ e₁ π)) ≡ ap (fst e₀) (m (fst e₁ π) ∙ ap (inv e₀) (nat π) ∙ ηᵒ e₀ (pA π))
      lhs≡rhs =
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
