{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Moving a triangle of naturality relations along paths of its first and
-- third edges, and then back, is the identity.
--
-- Step05 uses this (untrTri) to bring the given triangle of the face
-- (L, c, T′) into the form that the squares of naturality relations supply.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step04 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.Cube.GivenWedges.Step01 as KK4
open KK4 using (tr3)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)

-- undoing trTri
untrTri : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set} (T : Tri R₁₂ R₂₃ R₁₃)
          {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {r r' : R₁₂ a₁ a₂} {s : R₂₃ a₂ a₃} {u u' : R₁₃ a₁ a₃}
          (e₁ : r ≡ r') (e₃ : u ≡ u') (x : T a₁ a₂ a₃ r' s u')
        → tr3 (T a₁ a₂ a₃) e₁ refl e₃ (trTri T (sym e₁) (sym e₃) x) ≡ x
untrTri T refl refl x = refl
