{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The two postulates of homotopy type theory, function extensionality and
-- univalence, each as the statement that a canonical map is an equivalence.
--
-- Foundations.Prelude derives their usual forms.
------------------------------------------------------------------------

module Cayley.Axioms.Univalence where

open import Cayley.Axioms.Basics

postulate
  funext-isEquiv : {A : Set ℓ} {B : A → Set ℓ'} {f g : (x : A) → B x}
                 → isEquiv (happly {f = f} {g = g})

  univalence : {A B : Set ℓ} → isEquiv (idtoeqv {A = A} {B = B})
