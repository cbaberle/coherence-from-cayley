{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- An opaque copy of the associators at the collage, so that later
-- comparisons never unfold them.
--
-- At level 3, nothing needs to unfold an associator section of the collage:
-- what is used of it is its type and the identification of its path
-- components with the normal data (PEαᵒ).  Unfolding it during conversion,
-- on the other hand, goes through the inverse of a composite equivalence and
-- is very expensive.  So it is made opaque here.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.CollageAssociators (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.Base Ob using (sec ; nφ)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Φ₃ ; module Sides)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (N' ; Ξ)

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
         (φ : isFunctor F m n) (α : Assoc m) (α' : Assoc n) where

  open Sides F (nφ F m n φ)

  abstract
    Ξᵒ : N' F m n φ α α' ≃ ((p : hProp) → AssocFam (GIG F p) (sec F (nφ F m n φ) p))
    Ξᵒ = Ξ F m n φ α α'

    -- The path components of the associator section are the normal data.
    PEαᵒ : (ν : N' F m n φ α α') (p : hProp)
           (a b d : Ob) (g : GI (F b d) p) (f : GI (F a b) p) (x : Ob) (h : GI (F x a) p)
         → fst (pathE p (a , b , d , x , fst g , fst f , fst h) (λ π → snd g π , snd f π , snd h π))
               (lower (fst Ξᵒ ν p) a b d g f x h)
         ≡ GlueSHP.rec (Φ₃ F) C' D' ν p (a , b , d , x , fst g , fst f , fst h)
                       (λ π → snd g π , snd f π , snd h π)
    PEαᵒ ν p a b d g f x h =
      inv-ε (pathE p (a , b , d , x , fst g , fst f , fst h) (λ π → snd g π , snd f π , snd h π))
            (GlueSHP.rec (Φ₃ F) C' D' ν p (a , b , d , x , fst g , fst f , fst h)
                         (λ π → snd g π , snd f π , snd h π))

  βᵒ : N' F m n φ α α' → (p : hProp) → Assoc (lower (sec F (nφ F m n φ) p))
  βᵒ ν p = lower (fst Ξᵒ ν p)
