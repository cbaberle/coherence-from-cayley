{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The wedges, third faces, and horns of chains 1 and 2, at any context of
-- the model: the restriction maps, their squares, and their coherences.
--
-- This is Step19 for the other face pattern: the two given faces share the
-- edge {0,1}, not {0,2}.  The wedges over a base are contractible (Wc).
--
-- The apex faces are {0,1,2} = keep e01 (Fa) and {0,1,3} = keep e02 (Fa′)
-- over the shared edge {0,1}, the third face is {0,2,3} = keep e12 (Fy), and
-- the base is {1,2,3} = δb3 (Fb).  The names are Step19's, with the vertices
-- 1 and 2 exchanged:
--
--   E01, E03   the edges {0,2} and {0,3}, as Fa's and Fa′'s local {0,2};
--   E02        the shared edge {0,1}, as Fa's local {0,1};
--   V0, V2     the vertex 0, through E01, and the vertex 1, through E02.
--
-- At a context tower Γ (letter level suc k, dimension 3) and the 3-face
-- keep σ, with p : σ ≡ᵉ id3 (σ stays a variable; every outer square is
-- defined by matching p):
--
--   Z … V2, ZEf … w23   the spaces and maps (moves along ⊙ᵉ-assoc where
--               the edge is reached through another face);
--   s12ᶠ … tbᶠ  the squares, outer (res-⊙ at the identity 3-face;
--               s12ᶠ, s23ᶠ are TowerState.Step18.R1E.Edge.shᶠ at any σ), and
--               their inn s12 … tb;
--   π2, coh2    the vertex-1 path of a wedge, and the vertex-1 coherence,
--               isos-eq of strong composites (Step18);
--   Wd′, Wc     the wedges and their contractibility, from UC at the
--               apex faces and at the edge {0,1} against its vertex 1;
--   wz′, H, hy′, hw′   a tetrahedron's wedge, the horns (edges {0,2},
--               {0,3} and their vertex-0 path) of a third face and of a
--               wedge;
--   HYᶠ         the tetrahedron's horn path, as an outer path.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step30 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (apE)
open import Cayley.Recursion.PropNullTypes using (equiv-fib-contr)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; symᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; symᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res ; res-⊙)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; inn)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
import Cayley.Comparison.Cube.TowerState.Step01 as Co
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3 ; δb3 ; v0)

pattern N3 = suc (suc (suc zero))

v1 : Thᵉ (suc zero) (suc (suc zero))
v1 = skip (keep done)

module At (k : ℕᵉ) (Γ : CTw (suc k) N3) where

  Z Fb Fa Fa' Fy E01 E02 E03 V0 V2 : Thᵉ N3 N3 → Set
  Z σ   = CS (suc k) Γ (keep σ)
  Fb σ  = CS (suc k) Γ (keep σ ⊙ᵉ δb3)
  Fa σ  = CS (suc k) Γ (keep σ ⊙ᵉ keep e01)
  Fa' σ = CS (suc k) Γ (keep σ ⊙ᵉ keep e02)
  Fy σ  = CS (suc k) Γ (keep σ ⊙ᵉ keep e12)
  E01 σ = CS (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02)
  E02 σ = CS (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01)
  E03 σ = CS (suc k) Γ ((keep σ ⊙ᵉ keep e02) ⊙ᵉ e02)
  V0 σ  = CS (suc k) Γ (((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v0)
  V2 σ  = CS (suc k) Γ (((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v1)

  ZEf : (σ : Thᵉ N3 N3) → Z σ → Fb σ
  ZEf σ = res (suc k) Γ (keep σ) δb3

  ra : (σ : Thᵉ N3 N3) → Z σ → Fa σ
  ra σ = res (suc k) Γ (keep σ) (keep e01)

  ra' : (σ : Thᵉ N3 N3) → Z σ → Fa' σ
  ra' σ = res (suc k) Γ (keep σ) (keep e02)

  ry : (σ : Thᵉ N3 N3) → Z σ → Fy σ
  ry σ = res (suc k) Γ (keep σ) (keep e12)

  -- the shared edge {0,1}, through each apex face
  a02 : (σ : Thᵉ N3 N3) → Fa σ → E02 σ
  a02 σ = res (suc k) Γ (keep σ ⊙ᵉ keep e01) e01

  g02 : (σ : Thᵉ N3 N3) → Fa' σ → E02 σ
  g02 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) e01))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e02) e01) (res (suc k) Γ (keep σ ⊙ᵉ keep e02) e01 x))

  -- the edges {0,2}, {0,3} of the apex faces and of the third face
  a01 : (σ : Thᵉ N3 N3) → Fa σ → E01 σ
  a01 σ = res (suc k) Γ (keep σ ⊙ᵉ keep e01) e02

  g03 : (σ : Thᵉ N3 N3) → Fa' σ → E03 σ
  g03 σ = res (suc k) Γ (keep σ ⊙ᵉ keep e02) e02

  y01 : (σ : Thᵉ N3 N3) → Fy σ → E01 σ
  y01 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) e02))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e12) e01) (res (suc k) Γ (keep σ ⊙ᵉ keep e12) e01 x))

  y03 : (σ : Thᵉ N3 N3) → Fy σ → E03 σ
  y03 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e02) e02))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e12) e02) (res (suc k) Γ (keep σ ⊙ᵉ keep e12) e02 x))

  -- the vertex 0
  v01 : (σ : Thᵉ N3 N3) → E01 σ → V0 σ
  v01 σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02) v0

  v02 : (σ : Thᵉ N3 N3) → E02 σ → V0 σ
  v02 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e02 v0))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e01 v0) (res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) v0 x))

  v03 : (σ : Thᵉ N3 N3) → E03 σ → V0 σ
  v03 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e02 v0))
              (trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) (e02 ⊙ᵉ v0)))
                 (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e02) (e02 ⊙ᵉ v0))
                    (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e02) e02 v0)
                       (res (suc k) Γ ((keep σ ⊙ᵉ keep e02) ⊙ᵉ e02) v0 x))))

  -- the vertex 1 (Third's V2), and the edges' restrictions to it
  ve : (σ : Thᵉ N3 N3) → E02 σ → V2 σ
  ve σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) v1

  w12 : (σ : Thᵉ N3 N3) → CS (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) → V2 σ
  w12 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e01 v1))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) (δ₀ (suc zero)) v0)
                 (res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v0 x))

  w23 : (σ : Thᵉ N3 N3) → CS (suc k) Γ ((keep σ ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) → V2 σ
  w23 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e01 v1))
              (trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) (e01 ⊙ᵉ v1)))
                 (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e02) (δ₀ (suc zero) ⊙ᵉ v0))
                    (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e02) (δ₀ (suc zero)) v0)
                       (res (suc k) Γ ((keep σ ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) v0 x))))

  ----------------------------------------------------------------------
  -- The outer squares (res-⊙ at the identity 3-face).

  s12ᶠ : (σ : Thᵉ N3 N3) (z : Z σ)
       → U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ (ra σ z) ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ (ZEf σ z)
  s12ᶠ σ z = symᶠ (U1.R1E.Edge.shᶠ k (keep σ) Γ e01 reflᵉ z)

  s23ᶠ : (σ : Thᵉ N3 N3) (z : Z σ)
       → U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ (ra' σ z) ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ (ZEf σ z)
  s23ᶠ σ z = symᶠ (U1.R1E.Edge.shᶠ k (keep σ) Γ e02 reflᵉ z)

  s02ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → a02 σ (ra σ z) ≡ᶠ g02 σ (ra' σ z)
  s02ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e01) e01 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) (keep e02) e01 z

  s01ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → y01 σ (ry σ z) ≡ᶠ a01 σ (ra σ z)
  s01ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e12) e01 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) (keep e01) e02 z

  s03ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → y03 σ (ry σ z) ≡ᶠ g03 σ (ra' σ z)
  s03ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e12) e02 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) (keep e02) e02 z

  u01ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : Fa σ) → v01 σ (a01 σ f) ≡ᶠ v02 σ (a02 σ f)
  u01ᶠ .id3 reflᵉ f = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e02 v0 f) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e01 v0 f

  u03ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : Fa' σ) → v03 σ (g03 σ g) ≡ᶠ v02 σ (g02 σ g)
  u03ᶠ .id3 reflᵉ g = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e02 v0 g) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e01 v0 g

  uyᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (x : Fy σ) → v01 σ (y01 σ x) ≡ᶠ v03 σ (y03 σ x)
  uyᶠ .id3 reflᵉ x = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e01 v0 x) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e02 v0 x

  t12ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : Fa σ) → ve σ (a02 σ f) ≡ᶠ w12 σ (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f)
  t12ᶠ .id3 reflᵉ f =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e01 v1 f) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) (δ₀ (suc zero)) v0 f

  t23ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : Fa' σ) → ve σ (g02 σ g) ≡ᶠ w23 σ (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ g)
  t23ᶠ .id3 reflᵉ g =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e01 v1 g) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) (δ₀ (suc zero)) v0 g

  tbᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : Fb σ)
      → w12 σ (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b) ≡ᶠ w23 σ (U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b)
  tbᶠ .id3 reflᵉ b =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e01 v0 b) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e02 v0 b

  -- the inner squares
  s12 : (σ : Thᵉ N3 N3) (z : Z σ) → U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ (ra σ z) ≡ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ (ZEf σ z)
  s12 σ z = inn (s12ᶠ σ z)

  s23 : (σ : Thᵉ N3 N3) (z : Z σ) → U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ (ra' σ z) ≡ U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ (ZEf σ z)
  s23 σ z = inn (s23ᶠ σ z)

  s02 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → a02 σ (ra σ z) ≡ g02 σ (ra' σ z)
  s02 σ p z = inn (s02ᶠ σ p z)

  u01 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : Fa σ) → v01 σ (a01 σ f) ≡ v02 σ (a02 σ f)
  u01 σ p f = inn (u01ᶠ σ p f)

  u03 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : Fa' σ) → v03 σ (g03 σ g) ≡ v02 σ (g02 σ g)
  u03 σ p g = inn (u03ᶠ σ p g)

  uy : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (x : Fy σ) → v01 σ (y01 σ x) ≡ v03 σ (y03 σ x)
  uy σ p x = inn (uyᶠ σ p x)

  t12 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : Fa σ) → ve σ (a02 σ f) ≡ w12 σ (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f)
  t12 σ p f = inn (t12ᶠ σ p f)

  t23 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : Fa' σ) → ve σ (g02 σ g) ≡ w23 σ (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ g)
  t23 σ p g = inn (t23ᶠ σ p g)

  tb : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : Fb σ)
     → w12 σ (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b) ≡ w23 σ (U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b)
  tb σ p b = inn (tbᶠ σ p b)

  -- the vertex-1 path a wedge's {0,1} agreement must have (Third.π2)
  π2 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : Fb σ)
       (f : Fa σ) (q₁ : U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)
       (g : Fa' σ) (q₂ : U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ g ≡ U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b)
     → ve σ (a02 σ f) ≡ ve σ (g02 σ g)
  π2 σ p b f q₁ g q₂ = t12 σ p f ∙ ap (w12 σ) q₁ ∙ tb σ p b ∙ sym (ap (w23 σ) q₂) ∙ sym (t23 σ p g)

  -- the vertex-1 coherence of a tetrahedron's wedge, strong IsO
  COH2ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ)
        → ap (ve σ) (s02 σ p z) ≡ᶠ π2 σ p (ZEf σ z) (ra σ z) (s12 σ z) (ra' σ z) (s23 σ z)
  COH2ᶠ σ p z =
    isos-uniq (isos-ap (ve σ) (isos-inn _))
              (isos-∙ (isos-inn _) (isos-∙ (isos-ap (w12 σ) (isos-inn _)) (isos-∙ (isos-inn _)
                (isos-∙ (isos-sym (isos-ap (w23 σ) (isos-inn _))) (isos-sym (isos-inn _))))))

  coh2 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ)
       → ap (ve σ) (s02 σ p z) ≡ π2 σ p (ZEf σ z) (ra σ z) (s12 σ z) (ra' σ z) (s23 σ z)
  coh2 σ p z = inn (COH2ᶠ σ p z)

  ----------------------------------------------------------------------
  -- Wedges, horns.

  Wd' : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Fb σ → Set
  Wd' σ p b =
    Σ (fib (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ) (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)) (λ fq →
    Σ (fib (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ) (U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b)) (λ gq →
      fib (ap (ve σ) {x = a02 σ (fst fq)} {y = g02 σ (fst gq)}) (π2 σ p b (fst fq) (snd fq) (fst gq) (snd gq))))

  Wc : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
       (ucA : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA' : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ))
       (ucV : isEquiv (ve σ)) (b : Fb σ) → isContr (Wd' σ p b)
  Wc σ p ucA ucA' ucV b =
    Co.Σ-contr (equiv-fib-contr (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ , ucA) (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)) (λ fq →
    Co.Σ-contr (equiv-fib-contr (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ , ucA') (U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b)) (λ gq →
      equiv-fib-contr (apE (ve σ , ucV)) (π2 σ p b (fst fq) (snd fq) (fst gq) (snd gq))))

  wz' : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → Wd' σ p (ZEf σ z)
  wz' σ p z = (ra σ z , s12 σ z) , (ra' σ z , s23 σ z) , s02 σ p z , coh2 σ p z

  H : Thᵉ N3 N3 → Set
  H σ = Σ (E01 σ) (λ e → Σ (E03 σ) (λ e' → v01 σ e ≡ v03 σ e'))

  hy' : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Fy σ → H σ
  hy' σ p x = y01 σ x , y03 σ x , uy σ p x

  hw' : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : Fb σ) → Wd' σ p b → H σ
  hw' σ p b w = a01 σ (fst (fst w)) , g03 σ (fst (fst (snd w)))
              , (u01 σ p (fst (fst w)) ∙ ap (v02 σ) (fst (snd (snd w))) ∙ sym (u03 σ p (fst (fst (snd w)))))

  -- the tetrahedron's horn path, inn of an outer path
  HYᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → hy' σ p (ry σ z) ≡ᶠ hw' σ p (ZEf σ z) (wz' σ p z)
  HYᶠ σ p z =
    hpathᶠ (v01 σ) (v03 σ) (s01ᶠ σ p z) (s03ᶠ σ p z) (isos-inn _)
           (isos-∙ (isos-inn _) (isos-∙ (isos-ap (v02 σ) (isos-inn _)) (isos-sym (isos-inn _))))
