{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- At the tetrahedron acde of [4], the data of a cone, with the 24 cubes
-- through that face, are the path data that Degree4.Tetrahedron contracts.
--
-- For a cone lo over the faces of [4] of degree ≤ 2, lab lo is its
-- restriction to the boundary of the tetrahedron, in the enumerated form of
-- Degree3.Cones (14 labels, 36 laws, 24 squares).  A tetrahedron face of a
-- cone over ∂Δ⁴ with its cubes (Degree4.SkeletonCones.Top, and the cubes of
-- Degree4.FlagCubes.ConeCubeAt at the 24 flags through it) is then
-- Degree4.Tetrahedron's path data R (lab lo):
--
--   rToCone : Σ (t : X₃). R (lab lo) (boundary of t)
--               ≃ Σ (w : Top₃ lo ρ). K w
--   cubes   : K w ≃ the cubes at the flags through ρ (at the cone of w)
------------------------------------------------------------------------

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; fzero ; fsuc)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide using (B₃)
open import Cayley.Comparison.LowDegrees.Degree4.SkeletonCones
open import Cayley.Comparison.LowDegrees.Degree4.Enumerations using (enumM2 ; enumS2 ; enumFl3 ; enumF3)
open import Cayley.Comparison.LowDegrees.Degree4.FlagCubes using (ConeCubeAt ; FlagH ; FlagF ; FlagG)
open import Cayley.Comparison.LowDegrees.Degree4.Tetrahedron using (Cone3Enum ; cone3E' ; Κ ; R)
open import Cayley.Comparison.LowDegrees.Degree4.Regroupings using (Σ-assocE)
open import Cayley.Comparison.LowDegrees.Degree3.Cones using (module Tet)
import Cayley.Comparison.LowDegrees.Degree4.ConesByDegree

module Cayley.Comparison.LowDegrees.Degree4.TetrahedronACDE (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set)
                      (Qc : B₃ (V , E , T) → Set) where

open Cayley.Comparison.LowDegrees.Degree4.ConesByDegree V E T
open Tet V E T using (Maps3 ; Laws3 ; Sqs3)

module _ (lo : SkCone 4 Xs₂ G₂ Ψ₂) where

  -- The labelled boundary of the tetrahedron: labels, laws, squares.
  labM : Maps3
  labM = (fst lo (fsuc (fsuc fzero)) (keep (skip (skip (skip (skip done)))) , z<s)
         , fst lo (fsuc (fsuc fzero)) (skip (skip (keep (skip (skip done)))) , z<s)
         , fst lo (fsuc (fsuc fzero)) (skip (skip (skip (keep (skip done)))) , z<s)
         , fst lo (fsuc (fsuc fzero)) (skip (skip (skip (skip (keep done)))) , z<s)
         , fst lo (fsuc fzero) (keep (skip (keep (skip (skip done)))) , s<s z<s)
         , fst lo (fsuc fzero) (keep (skip (skip (keep (skip done)))) , s<s z<s)
         , fst lo (fsuc fzero) (keep (skip (skip (skip (keep done)))) , s<s z<s)
         , fst lo (fsuc fzero) (skip (skip (keep (keep (skip done)))) , s<s z<s)
         , fst lo (fsuc fzero) (skip (skip (keep (skip (keep done)))) , s<s z<s)
         , fst lo (fsuc fzero) (skip (skip (skip (keep (keep done)))) , s<s z<s)
         , fst lo fzero (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , fst lo fzero (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , fst lo fzero (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , fst lo fzero (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)))

  labL : Laws3 labM
  labL = (fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep (skip (skip done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep (skip (skip done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (keep (skip done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (keep (skip done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (skip (keep done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (skip (keep done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (keep (skip done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (keep (skip done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (skip (keep done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (skip (keep done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (skip (keep (keep done)))) , s<s z<s)
         , fst (snd lo) (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (skip (keep (keep done)))) , s<s z<s)
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , fst (snd lo) fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)))

  labS : Sqs3 labM labL
  labS = (snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
         , snd (snd lo) fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)))

  lab : Cone3Enum V E T
  lab = labM , labL , labS

  -- The cubes at a tetrahedron face w, in the form of Degree4.Tetrahedron.
  K : Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) → Set
  K w = Κ V E T (fst lab) (fst (snd lab)) (snd (snd lab)) (fst (fst (cone3E' V E T) (fst (fst w)))) (fst (snd (fst (cone3E' V E T) (fst (fst w))))) (snd (snd (fst (cone3E' V E T) (fst (fst w)))))
          (fst (enumM2 (TopMapsAt 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (fst w))) (fst (snd w)))
          (fst (enumS2 (TopSqAt 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (fst (snd lo)) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (fst w) (fst (snd w)))) (snd (snd w)))

  rToCone : Σ (X₃ Qc) (λ t → R V E T lab (fst (cone3E' V E T) (fst t))) ≃ Σ (Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s)))) K
  rToCone = Σ-fib inner ● Σ-assocE
    where
      inner : (t : X₃ Qc) → R V E T lab (fst (cone3E' V E T) (fst t))
            ≃ Σ (Σ (TopMaps 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) t) (TopSq 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (fst (snd lo)) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) t))
                (λ ωμ → K (t , ωμ))
      inner t =
          Σ-fib (λ ω → Σ-base (≃-sym (enumS2 (TopSqAt 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (fst (snd lo)) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) t
                                               (inv (enumM2 (TopMapsAt 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) t)) ω))))
                              (λ μ → K (t , inv (enumM2 (TopMapsAt 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) t)) ω , μ)))
        ● Σ-base (≃-sym (enumM2 (TopMapsAt 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) t)))
                 (λ ω → Σ (TopSq 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ (fst lo) (fst (snd lo)) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) t ω) (λ μ → K (t , ω , μ)))
        ● Σ-assocE

  -- The cubes of a cone over ∂Δ⁴ at the flags through the tetrahedron.
  cubes : (ws : Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) × Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) × Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) × Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) × Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))))
        → K (fst (snd (snd (snd ws)))) ≃ ((h : FlagH) (f : FlagF) (g : FlagG) → ConeCubeAt (L₃ Qc) (inv (SkSplit₂ Qc) (lo , inv (enumF3 (Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo)) ws)) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) h f g)
  cubes ws = ≃-sym (enumFl3 (λ h f g → ConeCubeAt (L₃ Qc) (inv (SkSplit₂ Qc) (lo , inv (enumF3 (Top 4 (C₃ Qc) G₂ (Λ₃ Qc) Ψ₂ lo)) ws)) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) h f g))
