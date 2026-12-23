{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Lord's parametricity axiom: for every small type A, the map A → (Set → A)
-- that sends a point to the constant function at it is an equivalence.
--
-- The axiom is written PA throughout the development.
-- Foundations.Parametricity derives the form in which it is used.
------------------------------------------------------------------------

module Cayley.Axioms.Parametricity where

open import Cayley.Axioms.Basics

const : {A : Set ℓ} {B : Set ℓ'} → A → B → A
const a _ = a

postulate
  PA : (A : Set) → isEquiv (const {A = A} {B = Set})
