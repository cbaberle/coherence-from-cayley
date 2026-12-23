{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- An equivalence is injective.
--
-- This is applied to the restriction of a third face {0,2,3} to its edge
-- {2,3}, which is an equivalence by uniqueness of completion at every level:
-- two closures of the face that agree at that edge are equal.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Links.Step08 where

open import Cayley.Foundations.Prelude

-- an equivalence is injective
injE : {A B : Set} (f : A → B) → isEquiv f → {x y : A} → f x ≡ f y → x ≡ y
injE f e {x} {y} q = sym (inv-η (f , e) x) ∙ ap (inv (f , e)) q ∙ inv-η (f , e) y
