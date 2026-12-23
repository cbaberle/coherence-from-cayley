{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- SST≤ 4 is equivalent to level-1 data in degrees ≤ 3 with a type of
-- 4-simplices, each with a cone over ∂Δ⁴ and its 120 cubes.
--
--   SST≤4-Data2 : SST≤ 4 ≃ Data2₄
--
-- Degree4.TopDegree takes SST≤ 4 to level-1 data in degrees ≤ 3 with, at
-- each point of the top degree, a cone over ∂Δ⁴ whose cube at a flag is that
-- of the pointwise data transported along the associativity paths of
-- thinnings (Degree4.TransportedCones.ConeT; one proof for all flags,
-- Degree4.PlainCube.cubeT).  At the 120 closed flags the transports compute
-- away, and the cones are those of Degree4.TruncatedData2, with
-- Degree4.FlagCubes's cubes (Degree4.TransportedConesAgree).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.CayleyAssembly where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Comparison.LowDegrees.Degree2 using (postE)
open import Cayley.Comparison.CayleySide.TruncatedTypes 4 using (SST≤)
open import Cayley.Comparison.LowDegrees.Degree4.TruncatedData2 using (Data2₄)
open import Cayley.Comparison.LowDegrees.Degree4.TopDegree using (SST≤4-top)
open import Cayley.Comparison.LowDegrees.Degree4.TransportedConesAgree using (coneBridge)

SST≤4-Data2 : SST≤ ≃ Data2₄
SST≤4-Data2 = SST≤4-top ● Σ-fib (λ L → Σ-fib (λ X → postE (coneBridge L)))
