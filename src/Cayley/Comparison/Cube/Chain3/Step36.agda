{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The horns of a third face {0,1,3} and of a wedge, extended by the edge
-- {1,3}, and the path between them.
--
-- This is Horns.Step11 for chain 3's pattern of faces.
--
-- T2's H holds the edges {0,1}, {0,3} of a third face {0,1,3} (or of a
-- wedge) and their vertex-0 path.  Here:
--
--   E13, VA, VB   the edge {1,3} (the base's local e02), and the vertices
--               1 and 3 (through {0,1}, {0,3});
--   xa … xd     their readings off the three edges; m1, m3 off the apex
--               faces' base edges {1,2}, {2,3}; y13, b13 the edge {1,3}
--               of a third face and of a base;
--   z13ᶠ … γ3ᶠ   the squares, outer (res-⊙ at the identity 3-face; σ is a
--               variable, every square by matching p : σ ≡ᵉ id3);
--   H⁺, hy⁺, hw⁺  the extended horns, of a third face and of a wedge over
--               a base (the wedge's fibre paths q₁, q₂ enter at the
--               vertices 1 and 3);
--   HY⁺ᶠ, hywz⁺   the tetrahedron's extended horn path, inn of an outer
--               path;
--   mvF, mvH, mvH-hy   third faces and extended horns moved to σ = id3;
--   Ext.third⁺  ContextWedges.Step17.Core's third face at hy⁺, hw⁺: the same
--               face as at hy′, hw′ (third⁺-fst, refl), now with a path at
--               all three edges and vertices.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step36 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; zero ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_ ; trᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res ; res-⊙)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; inn)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
import Cayley.Comparison.Cube.ContextWedges.Step19 as T2
open T2 using (id3 ; δb3 ; v0)
open import Cayley.Comparison.Cube.Chain3.Step35 using (v1)
import Cayley.Comparison.Cube.ContextWedges.Step17 as CW
open import Cayley.Comparison.Cube.Horns.Step11 using (h⁺pathᶠ)

pattern N3 = suc (suc (suc zero))

module At (k : ℕᵉ) (Γ : CTw (suc k) N3) where

  E13 VA VB : Thᵉ N3 N3 → Set
  E13 σ = CS (suc k) Γ ((keep σ ⊙ᵉ δb3) ⊙ᵉ e02)
  VA σ  = CS (suc k) Γ (((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v1)
  VB σ  = CS (suc k) Γ (((keep σ ⊙ᵉ keep e12) ⊙ᵉ e02) ⊙ᵉ v1)

  -- the edge {1,3} of a third face and of a base
  y13 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → T2.At.Fy k Γ σ → E13 σ
  y13 .id3 reflᵉ y = res (suc k) Γ (keep id3 ⊙ᵉ keep e02) e12 y

  b13 : (σ : Thᵉ N3 N3) → T2.At.Fb k Γ σ → E13 σ
  b13 σ = res (suc k) Γ (keep σ ⊙ᵉ δb3) e02

  -- the vertices 1 and 3
  xa : (σ : Thᵉ N3 N3) → T2.At.E01 k Γ σ → VA σ
  xa σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) v1

  xb : (σ : Thᵉ N3 N3) → T2.At.E03 k Γ σ → VB σ
  xb σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e12) ⊙ᵉ e02) v1

  xc : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → E13 σ → VA σ
  xc .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ δb3) ⊙ᵉ e02) v0 e

  xd : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → E13 σ → VB σ
  xd .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ δb3) ⊙ᵉ e02) v1 e

  -- through the apex faces' base edges {1,2}, {2,3}
  m1 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → U1.R1E.Edge.Ed k (keep σ) Γ e01 reflᵉ → VA σ
  m1 .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v0 e

  m3 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → U1.R1E.Edge.Ed k (keep σ) Γ e12 reflᵉ → VB σ
  m3 .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) v1 e

  ----------------------------------------------------------------------
  -- The outer squares.

  z13ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : T2.At.Z k Γ σ) → y13 σ p (T2.At.ry k Γ σ z) ≡ᶠ b13 σ (T2.At.ZEf k Γ σ z)
  z13ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e02) e12 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) δb3 e02 z

  α1ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : T2.At.Fa k Γ σ)
      → xa σ (T2.At.a01 k Γ σ f) ≡ᶠ m1 σ p (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f)
  α1ᶠ .id3 reflᵉ f =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e01 v1 f) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) (δ₀ (suc zero)) v0 f

  α3ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : T2.At.Fa' k Γ σ)
      → xb σ (T2.At.g03 k Γ σ g) ≡ᶠ m3 σ p (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ g)
  α3ᶠ .id3 reflᵉ g =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e02 v1 g) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) (δ₀ (suc zero)) v1 g

  β1ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ σ)
      → m1 σ p (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b) ≡ᶠ xc σ p (b13 σ b)
  β1ᶠ .id3 reflᵉ b = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e01 v0 b) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e02 v0 b

  β3ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ σ)
      → m3 σ p (U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ b) ≡ᶠ xd σ p (b13 σ b)
  β3ᶠ .id3 reflᵉ b = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e12 v1 b) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e02 v1 b

  γ1ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ σ) → xa σ (T2.At.y01 k Γ σ y) ≡ᶠ xc σ p (y13 σ p y)
  γ1ᶠ .id3 reflᵉ y = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e01 v1 y) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e12 v0 y

  γ3ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ σ) → xb σ (T2.At.y03 k Γ σ y) ≡ᶠ xd σ p (y13 σ p y)
  γ3ᶠ .id3 reflᵉ y = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e02 v1 y) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e12 v1 y

  ----------------------------------------------------------------------
  -- The extended horns.

  H⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Set
  H⁺ σ p = Σ (T2.At.H k Γ σ) (λ h → Σ (E13 σ) (λ e → Σ (xa σ (fst h) ≡ xc σ p e) (λ _ → xb σ (fst (snd h)) ≡ xd σ p e)))

  hy⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → T2.At.Fy k Γ σ → H⁺ σ p
  hy⁺ σ p y = T2.At.hy' k Γ σ p y , y13 σ p y , inn (γ1ᶠ σ p y) , inn (γ3ᶠ σ p y)

  hw⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ σ) → T2.At.Wd' k Γ σ p b → H⁺ σ p
  hw⁺ σ p b w = T2.At.hw' k Γ σ p b w , b13 σ b
              , (inn (α1ᶠ σ p (fst (fst w))) ∙ ap (m1 σ p) (snd (fst w)) ∙ inn (β1ᶠ σ p b))
              , (inn (α3ᶠ σ p (fst (fst (snd w)))) ∙ ap (m3 σ p) (snd (fst (snd w))) ∙ inn (β3ᶠ σ p b))

  HY⁺ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : T2.At.Z k Γ σ)
       → hy⁺ σ p (T2.At.ry k Γ σ z) ≡ᶠ hw⁺ σ p (T2.At.ZEf k Γ σ z) (T2.At.wz' k Γ σ p z)
  HY⁺ᶠ σ p z =
    h⁺pathᶠ (λ h → xa σ (fst h)) (xc σ p) (λ h → xb σ (fst (snd h))) (xd σ p) (T2.At.HYᶠ k Γ σ p z) (z13ᶠ σ p z)
            (isos-inn _) (isos-∙ (isos-inn _) (isos-∙ (isos-ap (m1 σ p) (isos-inn _)) (isos-inn _)))
            (isos-inn _) (isos-∙ (isos-inn _) (isos-∙ (isos-ap (m3 σ p) (isos-inn _)) (isos-inn _)))

  hywz⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : T2.At.Z k Γ σ)
        → hy⁺ σ p (T2.At.ry k Γ σ z) ≡ hw⁺ σ p (T2.At.ZEf k Γ σ z) (T2.At.wz' k Γ σ p z)
  hywz⁺ σ p z = inn (HY⁺ᶠ σ p z)

  -- moves to the identity 3-face
  mvF : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → T2.At.Fy k Γ σ → T2.At.Fy k Γ id3
  mvF σ p = trᵉ (λ s → CS (suc k) Γ (keep s ⊙ᵉ keep e02)) p

  mvH : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → H⁺ σ p → H⁺ id3 reflᵉ
  mvH .id3 reflᵉ h = h

  mvH-hy : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ σ) → hy⁺ id3 reflᵉ (mvF σ p y) ≡ᶠ mvH σ p (hy⁺ σ p y)
  mvH-hy .id3 reflᵉ y = reflᶠ

  ----------------------------------------------------------------------
  -- The third face over a wedge, with its extended horn path.

  module Ext (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (ucZ : isEquiv (T2.At.ZEf k Γ σ))
             (Wc : (b : T2.At.Fb k Γ σ) → isContr (T2.At.Wd' k Γ σ p b)) where

    module C⁺ = CW.Core (T2.At.ZEf k Γ σ , ucZ) (T2.At.Wd' k Γ σ p) Wc (T2.At.wz' k Γ σ p) (T2.At.ry k Γ σ)
                        (hy⁺ σ p) (hw⁺ σ p) (hywz⁺ σ p)

    third⁺ : (b : T2.At.Fb k Γ σ) (w : T2.At.Wd' k Γ σ p b) → Σ (T2.At.Fy k Γ σ) (λ y → hy⁺ σ p y ≡ hw⁺ σ p b w)
    third⁺ = C⁺.third
