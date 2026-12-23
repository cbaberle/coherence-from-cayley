{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Path lemmas for reading the cells of a point that is built by the inverse
-- of a peel.
--
--   inv-trE    the inverse of transport is transport along the inverse
--              path;
--   fst-tr×    transport in a product, first component;
--   tri2       the second triangle identity of the half-adjoint data
--              (inv e, inv-η e, ε' e): ap (inv e) (ε' e b) ≡ inv-η e (inv e
--              b), from τ through apE;
--   topTr      the transport that Peel.E (suc i)'s inverse applies to a
--              top part (Σ-base's ε', then the inverse of Σ-fib's
--              trE along inv-η) is trivial.
--
-- With these, the top part of the new cell of inv (E (suc i)) (λ'', (τ, x))
-- is x (SecondPeel.Relocation.topInv, SecondPeel.BigTower.topInv): the
-- hypothesis of Squares.RestLevel.nrelTopK at the points the towers produce.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.PathLemmas where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; τ ; ap-∘ ; ap-sym ; htpy-id-comm ; apE ; tr-ap ; trE)

inv-trE : {A : Set} (P : A → Set) {x y : A} (q : x ≡ y) (u : P y) → inv (trE P q) u ≡ tr P (sym q) u
inv-trE P refl u = refl

fst-tr× : {A : Set} (P R : A → Set) {x y : A} (p : x ≡ y) (u : P x) (s : R x)
        → fst (tr (λ a → P a × R a) p (u , s)) ≡ tr P p u
fst-tr× P R refl u s = refl

trss : {A : Set} (P : A → Set) {a b : A} (p : a ≡ b) (u : P b) → tr P (sym (sym p)) (tr P (sym p) u) ≡ u
trss P refl u = refl

module _ {A B : Set} (e : A ≃ B) where

  tri2 : (b : B) → ap (inv e) (ε' e b) ≡ inv-η e (inv e b)
  tri2 b = sym (inv-η (apE e) _) ∙ ap (inv (apE e)) H ∙ inv-η (apE e) _
    where
      H : ap (fst e) (ap (inv e) (ε' e b)) ≡ ap (fst e) (inv-η e (inv e b))
      H = sym (ap-∘ (inv e) (fst e) (ε' e b)) ∙ sym (htpy-id-comm (ε' e) b) ∙ sym (τ e (inv e b))

  topTr : (P : A → Set) (μ : B) (x : P (inv e μ))
        → tr P (sym (sym (inv-η e (inv e μ)))) (tr (λ b → P (inv e b)) (sym (ε' e μ)) x) ≡ x
  topTr P μ x =
      ap (tr P (sym (sym (inv-η e (inv e μ)))))
         ( tr-ap P (inv e) (sym (ε' e μ)) x
         ∙ ap (λ q → tr P q x) (ap-sym (inv e) (ε' e μ) ∙ ap sym (tri2 μ)))
    ∙ trss P (inv-η e (inv e μ)) x
