{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The third face {0,2,3} of a tetrahedron, and closures moved along the
-- identification of a 3-face with the identity.
--
--   s023   the face {0,2,3};
--   σ-id   every σ : Th 3 3 is the identity, up to an outer path;
--   trZ    a context closure at keep σ, moved along such a path.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step19 where

open import Cayley.Comparison.DependentSide.Tower using (zero ; suc ; _≡ᵉ_ ; reflᵉ ; Thᵉ ; done ; keep ; skip)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)

pattern N1 = suc zero
pattern N2 = suc (suc zero)
pattern N3 = suc (suc (suc zero))
pattern N4 = suc (suc (suc (suc zero)))

-- the identity of the triangle, and of the tetrahedron's 3-face
I3 : Thᵉ ₑ3 ₑ3
I3 = keep (keep (keep done))

-- the third face {0,2,3}, in KE1's spelling
s023 : Thᵉ N3 (suc ₑ3)
s023 = keep {N2} {suc ₑ2} (skip {N2} {ₑ2} (keep {N1} {ₑ1} (keep {zero} {zero} done)))

-- σ : Th 3 3 is the identity, up to an outer path
σ-id : (σ : Thᵉ ₑ3 ₑ3) → σ ≡ᵉ I3
σ-id (keep (keep (keep done))) = reflᵉ
σ-id (keep (keep (skip ())))
σ-id (keep (skip (keep ())))
σ-id (keep (skip (skip ())))
σ-id (skip (keep (keep ())))
σ-id (skip (keep (skip ())))
σ-id (skip (skip (keep ())))
σ-id (skip (skip (skip ())))

module ZG (Γ : CTw N4 ₑ3) (A : DTw N4 Γ) where

  -- along an outer path of 3-faces
  trZ : {σ σ' : Thᵉ ₑ3 ₑ3} → σ ≡ᵉ σ' → CS N4 Γ (keep σ) → CS N4 Γ (keep σ')
  trZ reflᵉ z = z
