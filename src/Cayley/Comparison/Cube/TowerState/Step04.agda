{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A map of Σ-types over an equivalence, given by an equivalence on each
-- fibre, is an equivalence.
--
-- So uniqueness of completion at every extension by a type gives it at every
-- context.
--
--   ΣMap.F, E   the map of Σ-types, and the equivalence (isEquivF).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)

------------------------------------------------------------------------
-- A map of Σ-types over an equivalence, fibrewise an equivalence.

module ΣMap {A A' : Set} {B : A → Set} {B' : A' → Set} (f : A → A') (g : (x : A) → B x → B' (f x))
            (ef : isEquiv f) (eg : (x : A) → isEquiv (g x)) where

  F : Σ A B → Σ A' B'
  F w = f (fst w) , g (fst w) (snd w)

  E : Σ A B ≃ Σ A' B'
  E = Σ-fib (λ x → g x , eg x) ● Σ-base (f , ef) B'

  isEquivF : isEquiv F
  isEquivF = snd E
