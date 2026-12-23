{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Names for the three edges {0,1}, {0,2}, and {1,2} of a triangle, as outer
-- thinnings.
--
--   Th23, Th24      the edges of a triangle, and of a tetrahedron;
--   e01, e02, e12   the three edges of a triangle.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.TriangleEdges where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (zero ; suc ; Thᵉ ; done ; keep ; skip)

------------------------------------------------------------------------
-- The tetrahedron at e = 2, σ variable.

Th23 Th24 : SSet
Th23 = Thᵉ (suc (suc zero)) (suc (suc (suc zero)))
Th24 = Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))

-- The edges of a triangle.
e01 e02 e12 : Th23
e01 = keep (keep (skip done))
e02 = keep (skip (keep done))
e12 = skip (keep (keep done))
