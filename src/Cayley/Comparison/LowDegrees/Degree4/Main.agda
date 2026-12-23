{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- SST≤ 4 ≃ Dep≤4: the Cayley definition of semi-simplicial types agrees with
-- the dependent tower in degrees at most 4.
--
--   SST≤4≃Dep≤4 : SST≤ 4 ≃ Dep≤4
--
-- where SST≤ 4 is the Cayley definition on degrees 0..4
-- (CayleySide.TruncatedTypes) and Dep≤4 the dependent tower of
-- Degree4.DependentSide, with arbitrary types of simplices (no truncation
-- hypothesis).
--
-- The Cayley side (Degree4.CayleyAssembly) reduces the ∞-functor data to
-- level-2 hom data, whose cells along the thinning category are cubes at
-- every flag at once, of the pointwise data transported along the
-- associativity paths of thinnings (Degree4.TopDegree,
-- Degree4.PlainCube.cubeT): the data are Data2₄, the level-1 data in degrees
-- ≤ 3 with a type of 4-simplices and a cone over ∂Δ⁴ with its 120 cubes for
-- each.  The dependent side is built degree by degree with the family–map
-- equivalence, as in Degree3.Main, and the boundary of a 4-simplex is
-- compared with the cones with cubes in Degree4.Cones.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree2 using (famMapInv ; postE)
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide using (Dep≤3 ; e2')
open import Cayley.Comparison.LowDegrees.Degree4.DependentSide
open import Cayley.Comparison.LowDegrees.Degree3.ConesContracted using (cone3E)
open import Cayley.Comparison.LowDegrees.Degree4.TruncatedData2 using (Cone2 ; Data2₄)
open import Cayley.Comparison.LowDegrees.Degree4.Cones using (cone4E)
open import Cayley.Comparison.LowDegrees.Degree4.CayleyAssembly using (SST≤4-Data2)
open import Cayley.Comparison.CayleySide.TruncatedTypes 4 using (SST≤)

-- Degree 3, as Degree3.Main.e3, with the family of tetrahedra uncurried
-- by curry3'.
e3' : Dep≤3 ≃ Data1 3
e3' =
    curry3'
  ● Σ-fib (λ D → famMapInv ● Σ-fib (λ X → postE (cone3E (fst D) (fst (snd D)) (snd (snd D)))))
  ● Σ-base e2' (λ L → Σ Set (λ X → X → Cone1Of L))
  ● tower1 2

-- Degree 4.
e4 : Dep≤4 ≃ Data2₄
e4 =
    curry4
  ● Σ-fib (λ D → famMapInv ● Σ-fib (λ X → postE (c4 D)))
  ● Σ-base e3' (λ L → Σ Set (λ X → X → Cone2 L))
  where
    c4 : (D : Dep≤3) → B₄ D ≃ Cone2 (fst e3' D)
    c4 (V , E , T , Q) = cone4E V E T Q

-- The Cayley definition of 4-truncated semi-simplicial types is the
-- dependent tower.
SST≤4≃Dep≤4 : SST≤ ≃ Dep≤4
SST≤4≃Dep≤4 = SST≤4-Data2 ● ≃-sym e4
