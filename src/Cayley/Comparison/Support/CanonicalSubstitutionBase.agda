{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, the base part of the canonical substitution κ is θ, the
-- base point of the level, at the new root of the word.
--
-- At level 0, θ is the identity, so the base part of κ₀ is the associator
-- itself.  This is why level 0 needs a separate treatment
-- (Support.LevelZero): there κ₀ contains the whole associator, and with it
-- the free face.
--
-- At a level L (Translation.Tower.Next), the next body is 𝒞T B [ κ , u ]T
-- over Ξ ▷W suc m, with Ξ = Γ ▷ ΠW m B.  Then
--
--   κ-base   baseE m κ ≈s θ ∘ (wkW (suc m) ,o fstW (suc m)): the base of κ
--            (its component in 𝒞C Γ) is θ at the new root, the first object
--            of the longer word (Translation.CanonicalPoint.BaseK.baseκ, ν =
--            id).
------------------------------------------------------------------------

module Cayley.Comparison.Support.CanonicalSubstitutionBase where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Correctness.Translation.CanonicalPoint using (baseE ; baseEC ; module BaseK)

------------------------------------------------------------------------
-- At a level.

module AtL (L : Lvl) where

  open Lvl L
  open Next L

  -- The base of κ (its component in 𝒞C Γ) is θ at the new root.
  κ-base : baseE m κ ≈s θ ∘ (wkW (suc m) ,o fstW (suc m))
  κ-base = baseEC m (sym≈s ∘id) ∙s BaseK.baseκ θ yl m id ∙s ∘C refl≈s ∘id
