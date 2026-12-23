{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The cones over the boundary of a 4-simplex, with their 120 cubes, are
-- equivalent to the boundary labellings of the dependent tower.
--
--   cone4E : B₄ (V , E , T , Q) ≃ Cone2 (L₃ Qc)
--
-- A cone over ∂Δ⁴ in L₃ with its cubes splits into its restriction to the
-- faces of degree ≤ 2 and, for each tetrahedron face ρ, the data at ρ with
-- the cubes through ρ (SkSplit₂).  The lower part is the explicit lower data
-- (Degree4.LowFaces.can₂E); at each tetrahedron the data with their cubes
-- are Degree4.Tetrahedron's path data, which contract to a tetrahedron of
-- the tower over the labels (Degree4.Tetrahedron.tetLemma).  At the
-- canonical lower cone the labels compute to the boundary of the
-- tetrahedron, so the last step (reorder4) is a reordering.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.Cones (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; fzero)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide using (B₃)
open import Cayley.Comparison.LowDegrees.Degree4.DependentSide using (B₄ ; curry3' ; Tet)
open import Cayley.Comparison.LowDegrees.Degree4.SkeletonCones
open import Cayley.Comparison.LowDegrees.Degree4.Enumerations using (enumF3)
open import Cayley.Comparison.LowDegrees.Degree4.FlagCubes using (ConeCubeAt ; FlagH ; FlagF ; FlagG)
open import Cayley.Comparison.LowDegrees.Degree4.TruncatedData2 using (Cone2 ; ConeCubes)
open import Cayley.Comparison.LowDegrees.Degree4.Tetrahedron using (cone3E' ; R-contr ; tetLemma)
open import Cayley.Comparison.LowDegrees.Degree4.Regroupings
open import Cayley.Comparison.LowDegrees.Degree4.ConesByDegree V E T
open import Cayley.Comparison.LowDegrees.Degree4.LowFaces V E T
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronABCD
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronABCE
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronABDE
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronACDE
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronBCDE

module _ (Qc : B₃ (V , E , T) → Set) where

  private
    module T0 = Cayley.Comparison.LowDegrees.Degree4.TetrahedronABCD V E T Qc
    module T1 = Cayley.Comparison.LowDegrees.Degree4.TetrahedronABCE V E T Qc
    module T2 = Cayley.Comparison.LowDegrees.Degree4.TetrahedronABDE V E T Qc
    module T3 = Cayley.Comparison.LowDegrees.Degree4.TetrahedronACDE V E T Qc
    module T4 = Cayley.Comparison.LowDegrees.Degree4.TetrahedronBCDE V E T Qc

  -- The labels of the tetrahedra at the centres of their path data.
  β0 : SkCone 4 Xs₂ G₂ Ψ₂ → B₃ (V , E , T)
  β0 lo = inv (cone3E' V E T) (fst (fst (R-contr V E T (T0.lab lo))))

  β1 : SkCone 4 Xs₂ G₂ Ψ₂ → B₃ (V , E , T)
  β1 lo = inv (cone3E' V E T) (fst (fst (R-contr V E T (T1.lab lo))))

  β2 : SkCone 4 Xs₂ G₂ Ψ₂ → B₃ (V , E , T)
  β2 lo = inv (cone3E' V E T) (fst (fst (R-contr V E T (T2.lab lo))))

  β3 : SkCone 4 Xs₂ G₂ Ψ₂ → B₃ (V , E , T)
  β3 lo = inv (cone3E' V E T) (fst (fst (R-contr V E T (T3.lab lo))))

  β4 : SkCone 4 Xs₂ G₂ Ψ₂ → B₃ (V , E , T)
  β4 lo = inv (cone3E' V E T) (fst (fst (R-contr V E T (T4.lab lo))))

  -- The tetrahedron faces over a lower cone.
  tetsE : (lo : SkCone 4 Xs₂ G₂ Ψ₂) → (Qc (β0 lo) × Qc (β1 lo) × Qc (β2 lo) × Qc (β3 lo) × Qc (β4 lo))
        ≃ Σ ((ρ : Fc 3 4 fzero) → Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo ρ) (λ tops → ConeCubes (L₃ Qc) (inv (SkSplit₂ Qc) (lo , tops)))
  tetsE lo =
      ×-equiv (≃-sym (tetLemma V E T Qc (T0.lab lo)) ● T0.rToCone lo) (×-equiv (≃-sym (tetLemma V E T Qc (T1.lab lo)) ● T1.rToCone lo) (×-equiv (≃-sym (tetLemma V E T Qc (T2.lab lo)) ● T2.rToCone lo) (×-equiv (≃-sym (tetLemma V E T Qc (T3.lab lo)) ● T3.rToCone lo) (≃-sym (tetLemma V E T Qc (T4.lab lo)) ● T4.rToCone lo))))
    ● regroup5 {A0 = Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s)))} {A1 = Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s)))} {A2 = Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s)))} {A3 = Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s)))} {A4 = Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s)))}
               {K0 = T0.K lo} {K1 = T1.K lo} {K2 = T2.K lo} {K3 = T3.K lo} {K4 = T4.K lo}
    ● Σ-fib (λ ws → ×-equiv (T0.cubes lo ws) (×-equiv (T1.cubes lo ws) (×-equiv (T2.cubes lo ws) (×-equiv (T3.cubes lo ws) (T4.cubes lo ws))))
                  ● ≃-sym (enumF3 (λ k → (h : FlagH) (f : FlagF) (g : FlagG)
                      → ConeCubeAt (L₃ Qc) (inv (SkSplit₂ Qc) (lo , inv (enumF3 (Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo)) ws)) k h f g)))
    ● Σ-base (≃-sym (enumF3 (Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo))) (λ tops → ConeCubes (L₃ Qc) (inv (SkSplit₂ Qc) (lo , tops)))

module _ (Q : Tet V E T) where

  private
    Qc : B₃ (V , E , T) → Set
    Qc = snd (fst curry3' (V , E , T , Q))

  reorder4 : B₄ (V , E , T , Q) ≃ Σ LowerExp (λ x → Qc (β0 Qc (fst can₂E x)) × Qc (β1 Qc (fst can₂E x)) × Qc (β2 Qc (fst can₂E x)) × Qc (β3 Qc (fst can₂E x)) × Qc (β4 Qc (fst can₂E x)))
  reorder4 = (λ { (a , b , c , d , e , ab , bc , cd , de , ac , bd , ce , ad , be , ae , abc , abd , abe , acd , ace , ade , bcd , bce , bde , cde , q0 , q1 , q2 , q3 , q4) → ((((a , b , c , d , e) , (ab , ac , ad , ae , bc , bd , be , cd , ce , de)) , (abc , abd , abe , acd , ace , ade , bcd , bce , bde , cde)) , (q0 , q1 , q2 , q3 , q4)) })
           , qinv→isEquiv (λ { ((((a , b , c , d , e) , (ab , ac , ad , ae , bc , bd , be , cd , ce , de)) , (abc , abd , abe , acd , ace , ade , bcd , bce , bde , cde)) , (q0 , q1 , q2 , q3 , q4)) → (a , b , c , d , e , ab , bc , cd , de , ac , bd , ce , ad , be , ae , abc , abd , abe , acd , ace , ade , bcd , bce , bde , cde , q0 , q1 , q2 , q3 , q4) }) (λ _ → refl) (λ _ → refl)

  -- The boundary of a 4-simplex in a dependent tower is a cone over ∂Δ⁴
  -- with its cubes.
  cone4E : B₄ (V , E , T , Q) ≃ Cone2 (L₃ Qc)
  cone4E =
      reorder4
    ● Σ-fib (λ x → tetsE Qc (fst can₂E x))
    ● Σ-base can₂E (λ lo → Σ ((ρ : Fc 3 4 fzero) → Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo ρ) (λ tops → ConeCubes (L₃ Qc) (inv (SkSplit₂ Qc) (lo , tops))))
    ● Σ-assocE
    ● Σ-base (≃-sym (SkSplit₂ Qc)) (ConeCubes (L₃ Qc))
