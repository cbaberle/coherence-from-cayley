{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- SST≤ 3 ≃ Dep≤3: the Cayley definition of semi-simplicial types agrees with
-- the dependent tower in degrees at most 3.
--
--   SST≤3≃Dep≤3 : SST≤ 3 ≃ Dep≤3
--
-- where SST≤ 3 is the Cayley definition on degrees 0..3
-- (CayleySide.TruncatedTypes) and
--
--   Dep≤3 = Σ V E T. (a b c d : V) (ab : E a b) (bc : E b c) (cd : E c d)
--                    (ac : E a c) (bd : E b d) (ad : E a d)
--                    → T a b c ab bc ac → T a b d ab bd ad
--                    → T a c d ac cd ad → T b c d bc cd bd → Set
--
-- with arbitrary types of simplices.  The ∞-functor data are level-1 hom
-- data (Degree3.CayleySide); the dependent tower is built degree by degree
-- with the family–map equivalence, and the boundary of a tetrahedron is
-- compared with the cones of the lower data in Degree3.Cones,
-- Degree3.ConesContracted.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree3.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree2 using (Dep≤2 ; famMapInv ; postE)
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide
open import Cayley.Comparison.LowDegrees.Degree3.ConesContracted using (cone3E)
open import Cayley.Comparison.LowDegrees.Degree3.CayleySide using (SST≤3-Data1)
open import Cayley.Comparison.CayleySide.TruncatedTypes 3 using (SST≤)

e3 : Dep≤3 ≃ Data1 3
e3 =
    curry3
  ● Σ-fib (λ D → famMapInv ● Σ-fib (λ X → postE (cone3E (fst D) (fst (snd D)) (snd (snd D)))))
  ● Σ-base e2' (λ L → Σ Set (λ X → X → Cone1Of L))
  ● tower1 2
  where
    curry3 : Dep≤3 ≃ Σ Dep≤2 (λ D → B₃ D → Set)
    curry3 =
        (λ { (V , E , T , Q) →
               (V , E , T)
             , (λ { (a , b , c , d , ab , bc , cd , ac , bd , ad , x , y , z , w) →
                      Q a b c d ab bc cd ac bd ad x y z w }) })
      , qinv→isEquiv
          (λ { ((V , E , T) , R) →
                 V , E , T , (λ a b c d ab bc cd ac bd ad x y z w →
                                R (a , b , c , d , ab , bc , cd , ac , bd , ad , x , y , z , w)) })
          (λ _ → refl) (λ _ → refl)

-- The Cayley definition of 3-truncated semi-simplicial types is the
-- dependent tower.
SST≤3≃Dep≤3 : SST≤ ≃ Dep≤3
SST≤3≃Dep≤3 = SST≤3-Data1 ● ≃-sym e3
