{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- One context extension up, the extended horns of the third faces, wedges,
-- and tetrahedra of chains 1 and 2 project to those below.
--
-- This is ContextWedges.Step33 with the edge {2,3} added.
--
--   chy⁺        the extended horn of a third face projects (outer: the
--               vertex paths are IsOs); a wedge's is Horns.Step18.Gen⁺.chw⁺;
--   ρΩ⁺, hΩ⁺    the extended horn of a wedge reads its fibre paths, so a
--               path of wedges mkΩ is imaged in the skeleton that keeps
--               them; at the tetrahedron's Ω the image is IsOs;
--   chywz⁺      the tetrahedron's extended horn path projects;
--   Lv⁺         ContextWedges.Step18.Sq at these data: the tower square of
--               hornG⁺ (Horns.Step11.Ext.third⁺) along any path of
--               projected wedges;
--   mvH-pH, mvF-fst   projection commutes with Horns.Step11's moves to σ =
--               id3 (outer);
--   Vs, mvH-Vs  horns whose three vertex paths are strongly IsO; moved horns
--               are such again.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step21 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Uniqueness.Statement using (UCat ; inn)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
import Cayley.Comparison.Cube.TowerState.Step01 as Co
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3 ; δb3)
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
import Cayley.Comparison.Cube.ContextWedges.Step33 as W1
import Cayley.Comparison.Cube.Horns.Step11 as GL0
import Cayley.Comparison.Cube.Horns.Step18 as M5
open M5 using (ap3 ; ap3-isos)

pattern N3 = suc (suc (suc zero))

-- the skeleton of a wedge with its fibre paths (WdG.ρ keeps only the faces
-- and their agreement)
module Sk {Fa Fa' E12 E23 E02 V2 : Set} (∂1 : Fa → E12) (∂2 : Fa' → E23) (B1 : E12) (B2 : E23)
          (a02 : Fa → E02) (g02 : Fa' → E02) (ve : E02 → V2)
          (π2 : (f : Fa) → ∂1 f ≡ B1 → (g : Fa') → ∂2 g ≡ B2 → ve (a02 f) ≡ ve (g02 g)) where

  module G = WdG ∂1 ∂2 B1 B2 a02 g02 ve π2

  ρΩ⁺ : {T : Set} (h : (f : Fa) (q₁ : ∂1 f ≡ B1) (g : Fa') (q₂ : ∂2 g ≡ B2) → a02 f ≡ g02 g → T)
        {f : Fa} {g : Fa'} {q₁ q₁' : ∂1 f ≡ B1} {q₂ q₂' : ∂2 g ≡ B2} {s s' : a02 f ≡ g02 g}
        {c : ap ve s ≡ π2 f q₁ g q₂} {c' : ap ve s' ≡ π2 f q₁' g q₂'}
        (X₁ : q₁ ≡ q₁') (X₂ : q₂ ≡ q₂') (Y : s ≡ s') (Z : c ∙ ap2 (λ a b → π2 f a g b) X₁ X₂ ≡ ap (ap ve) Y ∙ c')
      → ap {A = G.W} (λ w → h (fst (fst w)) (snd (fst w)) (fst (fst (snd w))) (snd (fst (snd w))) (fst (snd (snd w)))) (G.mkΩ X₁ X₂ Y Z)
        ≡ ap3 (λ a b t → h f a g b t) X₁ X₂ Y
  ρΩ⁺ h {f} {g} {q₁} {.q₁} {q₂} {.q₂} {s} {.s} {c} refl refl refl Z =
      sym (ap-∘ (λ d → _,_ {B = λ fq → Σ (fib ∂2 B2) (λ gq → fib (ap ve {x = a02 (fst fq)} {y = g02 (fst gq)}) (π2 (fst fq) (snd fq) (fst gq) (snd gq)))}
                             (f , q₁) ((g , q₂) , (s , d)))
                (λ w → h (fst (fst w)) (snd (fst w)) (fst (fst (snd w))) (snd (fst (snd w))) (fst (snd (snd w))))
                (sym (∙-unitʳ c) ∙ Z))
    ∙ ap-const (h f q₁ g q₂ s) (sym (∙-unitʳ c) ∙ Z)

------------------------------------------------------------------------

module Two (k : ℕᵉ) (Γ : CTw (suc k) N3) (A : DTw (suc k) Γ) where

  Γ₁ : CTw (suc k) N3
  Γ₁ = Sig.ext (suc k) Γ A

  module T = W1.Two k Γ A
  module M = M5.Gen⁺ k Γ A
  module P0 = GL0.At k Γ
  module P1 = GL0.At k Γ₁

  -- extended horns over given edges
  mkh : (e : W0.At.E01 k Γ id3) (e' : W0.At.E03 k Γ id3) (d : P0.E23 id3)
      → W0.At.v01 k Γ id3 e ≡ W0.At.v03 k Γ id3 e' → P0.xa id3 e ≡ P0.xc id3 reflᵉ d → P0.xb id3 e' ≡ P0.xd id3 reflᵉ d → P0.H⁺ id3 reflᵉ
  mkh e e' d u t t' = (e , e' , u) , d , t , t'

  CHY⁺ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : W0.At.Fy k Γ₁ σ)
        → GL0.Two.pH⁺ k Γ A σ p (P1.hy⁺ σ p y) ≡ᶠ P0.hy⁺ σ p (fst y)
  CHY⁺ᶠ .id3 reflᵉ y =
    GL0.h⁺pathᶠ (λ h → P0.xa id3 (fst h)) (P0.xc id3 reflᵉ) (λ h → P0.xb id3 (fst (snd h))) (P0.xd id3 reflᵉ) (T.CHYᶠ id3 reflᵉ y) reflᶠ
                (isos-ap fst (isos-inn _)) (isos-inn _) (isos-ap fst (isos-inn _)) (isos-inn _)

  chy⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : W0.At.Fy k Γ₁ σ)
       → GL0.Two.pH⁺ k Γ A σ p (P1.hy⁺ σ p y) ≡ P0.hy⁺ σ p (fst y)
  chy⁺ σ p y = inn (CHY⁺ᶠ σ p y)

  ----------------------------------------------------------------------
  -- The tetrahedron's extended horn path projects.

  module Tet (z : W0.At.Z k Γ₁ id3) where

    module TT = T.Tet z
    module S = Sk (U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ) (U1.R1E.Edge.∂e k (keep id3) Γ e02 reflᵉ)
                  (U1.R1E.Edge.eE k (keep id3) Γ e01 reflᵉ TT.b₀) (U1.R1E.Edge.eE k (keep id3) Γ e02 reflᵉ TT.b₀)
                  (W0.At.a02 k Γ id3) (W0.At.g02 k Γ id3) (W0.At.ve k Γ id3) (W0.At.π2 k Γ id3 reflᵉ TT.b₀)

    -- the extended horn of a wedge, through its skeleton
    HW⁺ : (f : W0.At.Fa k Γ id3) (q₁ : U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep id3) Γ e01 reflᵉ TT.b₀)
          (g : W0.At.Fa' k Γ id3) (q₂ : U1.R1E.Edge.∂e k (keep id3) Γ e02 reflᵉ g ≡ U1.R1E.Edge.eE k (keep id3) Γ e02 reflᵉ TT.b₀)
        → W0.At.a02 k Γ id3 f ≡ W0.At.g02 k Γ id3 g → P0.H⁺ id3 reflᵉ
    HW⁺ f q₁ g q₂ s =
      mkh (W0.At.a01 k Γ id3 f) (W0.At.g03 k Γ id3 g) (P0.b23 id3 TT.b₀)
          (W0.At.u01 k Γ id3 reflᵉ f ∙ ap (W0.At.v02 k Γ id3) s ∙ sym (W0.At.u03 k Γ id3 reflᵉ g))
          (inn (P0.α2ᶠ id3 reflᵉ f) ∙ ap (P0.m2 id3 reflᵉ) q₁ ∙ inn (P0.β2ᶠ id3 reflᵉ TT.b₀))
          (inn (P0.α3ᶠ id3 reflᵉ g) ∙ ap (P0.m3 id3 reflᵉ) q₂ ∙ inn (P0.β3ᶠ id3 reflᵉ TT.b₀))

    hΩ⁺ : ap (P0.hw⁺ id3 reflᵉ TT.b₀) TT.Ω
        ≡ ap3 (λ a b t → HW⁺ (W0.At.ra k Γ id3 TT.z₀) a (W0.At.ra' k Γ id3 TT.z₀) b t) (inn TT.X1ᶠ) (inn TT.X2ᶠ) (inn TT.Yᶠ)
    hΩ⁺ = S.ρΩ⁺ HW⁺ (inn TT.X1ᶠ) (inn TT.X2ᶠ) (inn TT.Yᶠ) TT.V2C

  chywz⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
           (ucA : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA' : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ))
           (ucV : isEquiv (W0.At.ve k Γ σ)) (z : W0.At.Z k Γ₁ σ)
         → ap (GL0.Two.pH⁺ k Γ A σ p) (P1.hywz⁺ σ p z) ∙ M.chw⁺ σ p (W0.At.ZEf k Γ₁ σ z) (W0.At.wz' k Γ₁ σ p z)
           ≡ chy⁺ σ p (W0.At.ry k Γ₁ σ z) ∙ P0.hywz⁺ σ p (fst z)
             ∙ ap (P0.hw⁺ σ p (W0.At.ZEf k Γ σ (fst z)))
                  (isContr→isProp (W0.At.Wc k Γ σ p ucA ucA' ucV (W0.At.ZEf k Γ σ (fst z)))
                                  (W0.At.wz' k Γ σ p (fst z)) (T.pW σ p (W0.At.ZEf k Γ₁ σ z) (W0.At.wz' k Γ₁ σ p z)))
  chywz⁺ .id3 reflᵉ ucA ucA' ucV z =
      isos-eq (isos-∙ (isos-ap (GL0.Two.pH⁺ k Γ A id3 reflᵉ) (isos-inn _))
                      (M.Giv.chwO (W0.At.ZEf k Γ₁ id3 z) (W0.At.wz' k Γ₁ id3 reflᵉ z) (M5.wos (isos-inn _) (isos-inn _) (isos-inn _) (isos-inn _))))
              (isos-∙ (isos-inn _) (isos-∙ (isos-inn _) (ap3-isos _ (isos-inn _) (isos-inn _) (isos-inn _))))
    ∙ sym (ap (λ r → chy⁺ id3 reflᵉ (W0.At.ry k Γ₁ id3 z) ∙ P0.hywz⁺ id3 reflᵉ (fst z) ∙ r)
              ( ap (ap (P0.hw⁺ id3 reflᵉ (Tet.TT.b₀ z)))
                   (Co.contr-paths (W0.At.Wc k Γ id3 reflᵉ ucA ucA' ucV (Tet.TT.b₀ z)) _ (Tet.TT.Ω z))
              ∙ Tet.hΩ⁺ z))

  ----------------------------------------------------------------------
  -- ContextWedges.Step18.Sq at these data (ContextWedges.Step33.Two.Lv, with H⁺).

  module Lv⁺ (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
             (ucZ : isEquiv (W0.At.ZEf k Γ σ)) (uZ : (z : W0.At.Z k Γ σ) → UCat (suc k) Γ A (keep σ) z)
             (ucA₀ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA'₀ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ))
             (ucV₀ : isEquiv (W0.At.ve k Γ σ))
             (ucA₁ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ₁ e01 reflᵉ)) (ucA'₁ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ₁ e02 reflᵉ))
             (ucV₁ : isEquiv (W0.At.ve k Γ₁ σ)) =
    Sq {Z' = DSk (suc k) Γ A (keep σ)} {Fb' = DSk (suc k) Γ A (keep σ ⊙ᵉ δb3)}
       (W0.At.ZEf k Γ σ , ucZ) (W0.At.Wd' k Γ σ p) (W0.At.Wc k Γ σ p ucA₀ ucA'₀ ucV₀) (W0.At.wz' k Γ σ p)
       (W0.At.ry k Γ σ) (P0.hy⁺ σ p) (P0.hw⁺ σ p) (P0.hywz⁺ σ p)
       (dres (suc k) Γ A (keep σ) δb3) uZ
       {Fy' = DSk (suc k) Γ A (keep σ ⊙ᵉ keep e12)} {H₁ = P1.H⁺ σ p}
       (W0.At.Wd' k Γ₁ σ p) (W0.At.Wc k Γ₁ σ p ucA₁ ucA'₁ ucV₁) (W0.At.wz' k Γ₁ σ p)
       (λ z → dres (suc k) Γ A (keep σ) (keep e12) (fst z) (snd z))
       (P1.hy⁺ σ p) (P1.hw⁺ σ p) (P1.hywz⁺ σ p)
       (T.pW σ p) (GL0.Two.pH⁺ k Γ A σ p) (chy⁺ σ p) (M.chw⁺ σ p) (chywz⁺ σ p ucA₀ ucA'₀ ucV₀)

  ----------------------------------------------------------------------
  -- Horns moved to the identity 3-face (Horns.Step11.mvH), projected,
  -- and horns whose three vertex paths are strongly IsO.

  mvH-pH : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (h : P1.H⁺ σ p)
         → GL0.Two.pH⁺ k Γ A id3 reflᵉ (P1.mvH σ p h) ≡ᶠ P0.mvH σ p (GL0.Two.pH⁺ k Γ A σ p h)
  mvH-pH .id3 reflᵉ h = reflᶠ

  mvF-fst : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : W0.At.Fy k Γ₁ σ) → fst (P1.mvF σ p y) ≡ᶠ P0.mvF σ p (fst y)
  mvF-fst .id3 reflᵉ y = reflᶠ

record Vs (k : ℕᵉ) (Γ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (h : GL0.At.H⁺ k Γ σ p) : SSet where
  constructor vs
  field
    vs0 : IsOs (snd (snd (fst h)))
    vs2 : IsOs (fst (snd (snd h)))
    vs3 : IsOs (snd (snd (snd h)))
open Vs public

mvH-Vs : (k : ℕᵉ) (Γ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (h : GL0.At.H⁺ k Γ σ p)
       → Vs k Γ σ p h → Vs k Γ id3 reflᵉ (GL0.At.mvH k Γ σ p h)
mvH-Vs k Γ .id3 reflᵉ h v = v
