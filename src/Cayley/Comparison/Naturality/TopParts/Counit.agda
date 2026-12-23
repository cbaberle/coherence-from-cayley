{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The second triangle identity of an equivalence with half-adjoint data: the
-- inverse sends the counit to the unit.
--
--   ν        ap g (ε' b) ≡ η (g b), for the inverse g and b any point.  It
--            removes the loops ap g (sym (ε' μ)) ∙ η (g μ) that the cells
--            of inv (Peel.E (suc i)) carry at their top parts.
--
-- By transport from the image of the forward map, where it is the first
-- triangle identity τ.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.Counit where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; τ ; ap-∘ ; htpy-id-comm)

------------------------------------------------------------------------
-- The second triangle identity.

ν : {A B : Set} (e : A ≃ B) (b : B) → ap (inv e) (ε' e b) ≡ inv-η e (inv e b)
ν {A} {B} e b = tr S (ε' e b) (νf (inv e b))
  where
    S : B → Set
    S b' = ap (inv e) (ε' e b') ≡ inv-η e (inv e b')

    νf : (a : A) → S (fst e a)
    νf a = ap (ap (inv e)) (sym (τ e a))
         ∙ sym (ap-∘ (fst e) (inv e) (inv-η e a))
         ∙ sym (htpy-id-comm (inv-η e) a)
