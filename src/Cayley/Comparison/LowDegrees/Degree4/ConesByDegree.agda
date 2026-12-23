{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A cone over the boundary of a 4-simplex splits by degree: its tetrahedra,
-- over its triangles, over its edges, over its vertices.
--
-- Over a dependent tower in degrees ≤ 2 (V, E, T) and a family Qc of
-- tetrahedra over their boundaries, L₃ is the level-1 data of degree 3 (as
-- LowDegrees.TruncatedData1.tower1 builds it from Degree3.DependentSide.e2'
-- and the cones of Degree3.ConesContracted), and a cone over ∂Δ⁴ in L₃ is a
-- point of SkCone 4 L₃ (Degree4.SkeletonCones).  It splits three times by
-- top degree:
--
--   SkSplit₂ : SkCone 4 L₃ ≃ Σ (lo₂ : SkCone 4 L₂).
--                              (ρ : tetrahedron of [4]) → Top₃ lo₂ ρ
--   SkSplit₁ : SkCone 4 L₂ ≃ Σ (lo₁ : SkCone 4 L₁).
--                              (ρ : triangle of [4]) → Top₂ lo₁ ρ
--   SkSplit₀ : SkCone 4 L₁ ≃ Σ (lo₀ : SkCone 4 L₀).
--                              (ρ : edge of [4]) → Top₁ lo₀ ρ
--
-- where L₂, L₁, L₀ are the lower data, read off by restriction.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.ConesByDegree (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide using (B₃)
open import Cayley.Comparison.LowDegrees.Degree3.Cones using (module Tet)
open import Cayley.Comparison.LowDegrees.Degree3.ConesContracted using (cone3E)
open import Cayley.Comparison.LowDegrees.Degree4.SkeletonCones

------------------------------------------------------------------------
-- Degree ≤ 2 (the names of Degree3.Cones.Tet), and its restrictions.

open Tet V E T public using (L₂ ; Xs₂ ; G₂ ; Ψ₂)

X₂ : Set
X₂ = fst Xs₂

Xs₁ : Fam 1
Xs₁ = snd Xs₂

C₂ : CMaps {1} {X₂} {Xs₁}
C₂ b h x = G₂ fzero (fsuc b) h x

G₁ : ThForm 1 Xs₁
G₁ a b h = G₂ (fsuc a) (fsuc b) h

Λ₂ : CLaw {1} {X₂} {Xs₁} C₂ G₁
Λ₂ b c g f x = Ψ₂ fzero (fsuc b) (fsuc c) g f x

Ψ₁ : Fn 1 G₁
Ψ₁ a b c g f x = Ψ₂ (fsuc a) (fsuc b) (fsuc c) g f x

X₁ : Set
X₁ = fst Xs₁

Xs₀ : Fam 0
Xs₀ = snd Xs₁

C₁ : CMaps {0} {X₁} {Xs₀}
C₁ b h x = G₁ fzero (fsuc b) h x

G₀ : ThForm 0 Xs₀
G₀ a b h = G₁ (fsuc a) (fsuc b) h

Λ₁ : CLaw {0} {X₁} {Xs₀} C₁ G₀
Λ₁ b c g f x = Ψ₁ fzero (fsuc b) (fsuc c) g f x

Ψ₀ : Fn 0 G₀
Ψ₀ a b c g f x = Ψ₁ (fsuc a) (fsuc b) (fsuc c) g f x

-- The decompositions of the cones over the faces of [4] of degree ≤ 2,
-- ≤ 1, by top degree.
SkSplit₁ : SkCone 4 Xs₂ G₂ Ψ₂ ≃ Σ (SkCone 4 Xs₁ G₁ Ψ₁) (λ lo → (ρ : Fc 2 4 fzero) → Top 4 C₂ G₁ Λ₂ Ψ₁ lo ρ)
SkSplit₁ = SkSplit 4 {X₂} {Xs₁} C₂ G₁ Λ₂ Ψ₁

SkSplit₀ : SkCone 4 Xs₁ G₁ Ψ₁ ≃ Σ (SkCone 4 Xs₀ G₀ Ψ₀) (λ lo → (ρ : Fc 1 4 fzero) → Top 4 C₁ G₀ Λ₁ Ψ₀ lo ρ)
SkSplit₀ = SkSplit 4 {X₁} {Xs₀} C₁ G₀ Λ₁ Ψ₀

------------------------------------------------------------------------
-- Degree 3.

module _ (Qc : B₃ (V , E , T) → Set) where

  X₃ : Set
  X₃ = Σ (B₃ (V , E , T)) Qc

  k₃ : X₃ → Cone1Of L₂
  k₃ x = fst (cone3E V E T) (fst x)

  L₃ : Data1 3
  L₃ = fst (tower1 2) (L₂ , X₃ , k₃)

  C₃ : CMaps {2} {X₃} {Xs₂}
  C₃ b f x = fst (k₃ x) b f

  Λ₃ : CLaw {2} {X₃} {Xs₂} C₃ G₂
  Λ₃ b b' g f x = fst (snd (k₃ x)) b b' g f

  SkSplit₂ : Cone1Of L₃ ≃ Σ (SkCone 4 Xs₂ G₂ Ψ₂) (λ lo → (ρ : Fc 3 4 fzero) → Top 4 C₃ G₂ Λ₃ Ψ₂ lo ρ)
  SkSplit₂ = SkSplit 4 {X₃} {Xs₂} C₃ G₂ Λ₃ Ψ₂
