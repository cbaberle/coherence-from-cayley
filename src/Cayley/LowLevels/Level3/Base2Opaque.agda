{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- An opaque copy of the explicit base at level 2, so that comparing two
-- instances of it does not unfold it.
--
-- The inverse of the base is never unfolded: the description of the top
-- cells at level 3 (Level3.Clause2) and the splitting of the explicit base
-- over the one at level 1 (Level3.BaseFibration) both use this copy, so that
-- their instances of it are compared by their arguments only.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Base2Opaque (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Level3.Base1 Ob using (RHom₁ ; E₁)
open import Cayley.LowLevels.Level3.Base2 Ob using (Θ₁ˣ)

abstract
  Θ₁ˣᵒ : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) (α : Assoc m) (α' : Assoc n)
       → RHom₁ F m n α α' ≃ Hom E₁ F (lift m , lift α) (lift n , lift α')
  Θ₁ˣᵒ = Θ₁ˣ

  Θ₁ˣᵒ-β : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) (α : Assoc m) (α' : Assoc n)
         → Θ₁ˣᵒ F m n α α' ≡ Θ₁ˣ F m n α α'
  Θ₁ˣᵒ-β F m n α α' = refl
