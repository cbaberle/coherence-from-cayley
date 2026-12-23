{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The core lemma at level 3: homomorphisms between pentagonators, into a
-- strict target, are fillers of the multiplihedron J₄.
--
-- The proof is in Level3.CoreLemma1, Level3.CoreLemma2, and
-- Level3.CoreLemma3; what is added here is an opaque name for the answer.
--
-- J₄ᴬ is the multiplihedron J₄ that CoreL3 lands in, as an opaque name (read
-- off CoreL3's own type, so that no instance of J₄ is compared here).
-- Downstream (Level3.Clause2, Level3.ClauseCompatibility), instances of J₄ᴬ
-- are compared by their arguments: comparing two instances of J₄ whose
-- implicit arguments are written differently unfolds J₄.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.CoreLemma (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA)
open import Cayley.LowLevels.Level3.CoreLemma3 Ob using (CoreL3)

-- The codomain of an equivalence.
Cod : {A : Set₁} {B : Set} → A ≃ B → Set
Cod {B = B} _ = B

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m)
         (hh : Hex' F m (famcomp P) φ α (reflA P)) (π : Pent m α) where

  abstract
    J₄ᴬ : Set
    J₄ᴬ = Cod (CoreL3 P F m φ α hh π)

    J₄ᴬ-β : J₄ᴬ ≡ Cod (CoreL3 P F m φ α hh π)
    J₄ᴬ-β = refl

  CoreL3ᴬ : _ ≃ J₄ᴬ
  CoreL3ᴬ = CoreL3 P F m φ α hh π ● trE (λ X → X) (sym J₄ᴬ-β)
