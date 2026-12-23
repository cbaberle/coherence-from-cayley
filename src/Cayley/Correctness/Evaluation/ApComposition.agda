{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- The strict associator has a canonical lift at the worlds, because ap
-- commutes with composition of functions.
--
-- The base case of the induction uses it (Induction.BaseCase).
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.ApComposition where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Foundations.Prelude using (_∙_ ; ap)

------------------------------------------------------------------------
-- The coherence of ap with composition: the strict associator's lift.

apAssoc : {A B C : Set} (G : B → C) (F : A → B) {x a : A} {b : B} {c : C}
          (ȟ : x ≡ a) (f̌ : F a ≡ b) (ǧ : G b ≡ c)
        → ap (λ z → G (F z)) ȟ ∙ (ap G f̌ ∙ ǧ) ≡ ap G (ap F ȟ ∙ f̌) ∙ ǧ
apAssoc G F refl refl refl = refl

------------------------------------------------------------------------

  -- The strict cell with its Ω lifts, at a level's data.  Opaque: its
  -- centre is used only through its type, and unfolding it in a
  -- comparison computes the whole contraction.
