{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Truncated data in degree 4, with a cube for every composable quadruple,
-- and their decomposition by top degree.
--
-- In degrees ≤ 4 the composable quadruples start in the top degree, so
-- they are the maximal flags of [4] (k a tetrahedron of [4], h a
-- triangle of it, f an edge, g a vertex), and the cubes are those of the
-- cones at the points of the top degree (Degree4.FlagCubes.ConeCubeAt):
--
--   Cubes4 d = (k h f g) (y : X₄)
--                → ConeCubeAt (lowerOf d) (coneAt d y) k h f g
--   tower2   : Σ (L : Data1 3). Σ (X : Set). (X → Cone2 L)
--                ≃ Σ (d : Data1 4). Cubes4 d
--
-- where lowerOf d is the restriction of d to degrees ≤ 3, coneAt d y the
-- cone of y over the boundary of the 4-simplex, and Cone2 L the cones
-- with their cubes.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.TruncatedData2 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc)
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree4.FlagCubes using (ConeCubeAt ; FlagK ; FlagH ; FlagF ; FlagG)

------------------------------------------------------------------------
-- Restriction to the lower degrees, and the cone at a point of the top
-- degree.

lowerOf : {N : ℕ} → Data1 (suc N) → Data1 N
lowerOf ((Xt , Xl) , F , φ , Θ) =
    Xl
  , (λ a b → F (fsuc a) (fsuc b))
  , (λ a b c → φ (fsuc a) (fsuc b) (fsuc c))
  , (λ a b d x → Θ (fsuc a) (fsuc b) (fsuc d) (fsuc x))

coneAt : {N : ℕ} (d : Data1 (suc N)) → fst (fst d) → Cone1Of (lowerOf d)
coneAt ((Xt , Xl) , F , φ , Θ) y =
    (λ b h → F fzero (fsuc b) h y)
  , (λ b b' g h → φ fzero (fsuc b) (fsuc b') g h y)
  , (λ a b d g f h → Θ (fsuc a) (fsuc b) (fsuc d) fzero g f h y)

------------------------------------------------------------------------
-- Cones with cubes, and the data of degree 4 in two forms.

ConeCubes : (L : Data1 3) → Cone1Of L → Set
ConeCubes L c = (k : FlagK) (h : FlagH) (f : FlagF) (g : FlagG) → ConeCubeAt L c k h f g

Cone2 : Data1 3 → Set
Cone2 L = Σ (Cone1Of L) (ConeCubes L)

Data2₄ : Set₁
Data2₄ = Σ (Data1 3) (λ L → Σ Set (λ X → X → Cone2 L))

Cubes4 : Data1 4 → Set
Cubes4 d = (k : FlagK) (h : FlagH) (f : FlagF) (g : FlagG) (y : fst (fst d))
         → ConeCubeAt (lowerOf d) (coneAt d y) k h f g

------------------------------------------------------------------------
-- The top-degree decomposition.

tower2 : Data2₄ ≃ Σ (Data1 4) Cubes4
tower2 =
    distr
  ● Σ-base (tower1 3) (λ d → (y : fst (fst d)) → ConeCubes (lowerOf d) (coneAt d y))
  ● Σ-fib (λ d → swap {d})
  where
    distr : Data2₄
          ≃ Σ (Σ (Data1 3) (λ L → Σ Set (λ X → X → Cone1Of L)))
              (λ t → (y : fst (snd t)) → ConeCubes (fst t) (snd (snd t) y))
    distr =
        (λ { (L , X , k) → (L , X , (λ y → fst (k y))) , (λ y → snd (k y)) })
      , qinv→isEquiv (λ { ((L , X , k) , κ) → L , X , (λ y → k y , κ y) })
                     (λ _ → refl) (λ _ → refl)

    swap : {d : Data1 4}
         → ((y : fst (fst d)) → ConeCubes (lowerOf d) (coneAt d y)) ≃ Cubes4 d
    swap = (λ κ k h f g y → κ y k h f g)
         , qinv→isEquiv (λ κ y k h f g → κ k h f g y) (λ _ → refl) (λ _ → refl)
