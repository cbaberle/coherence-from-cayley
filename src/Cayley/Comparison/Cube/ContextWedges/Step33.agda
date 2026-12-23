{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- One context extension up, the wedges, horns, and tetrahedra of chains 1
-- and 2 project to those of the level below.
--
-- These projections are what Step17 and Step18 ask of a tower of wedges.
--
-- At the identity 3-face every level-1 map of Step30.At (Γ ▷ A) is a Σ-map
-- over the level-0 one on the nose.  So, matching p : σ ≡ᵉ id3:
--
--   pW         a wedge's faces, agreements and {0,1} path by fst and
--              ap fst; its vertex-1 coherence by cz (ap (ap fst), then
--              the path algebra Bπ of ContextWedges.Step18);
--   pH, CHYᶠ   horns by fst and ap fst, and the outer path with which this
--              commutes with taking a third face's horn;
--   Kc         the vertex-0 path of a wedge's horn, projected (rearr3,
--              cong3, apfstΣ);
--   Ω          the tetrahedron's wedge one level down is the projected
--              one: WdG.mkΩ at the strong-IsO 2-paths X1, X2, Y and the
--              vertex-1 3-cell V2C (both sides strong IsO).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step33 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; inn)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3 ; v0)
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
open W0 using (v1)

pattern N3 = suc (suc (suc zero))

module Two (k : ℕᵉ) (Γ : CTw (suc k) N3) (A : DTw (suc k) Γ) where

  Γ₁ : CTw (suc k) N3
  Γ₁ = Sig.ext (suc k) Γ A

  ----------------------------------------------------------------------
  -- Projections of wedges.

  -- the vertex-1 path a wedge's {0,1} agreement must have, projected
  Bπ : (b : W0.At.Fb k Γ₁ id3) (f : W0.At.Fa k Γ₁ id3)
       (q₁ : U1.R1E.Edge.∂e k (keep id3) Γ₁ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e01 reflᵉ b)
       (g : W0.At.Fa' k Γ₁ id3)
       (q₂ : U1.R1E.Edge.∂e k (keep id3) Γ₁ e02 reflᵉ g ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e02 reflᵉ b)
     → ap fst (W0.At.π2 k Γ₁ id3 reflᵉ b f q₁ g q₂) ≡ W0.At.π2 k Γ id3 reflᵉ (fst b) (fst f) (ap fst q₁) (fst g) (ap fst q₂)
  Bπ b f q₁ g q₂ =
      rearr5 fst (W0.At.t12 k Γ₁ id3 reflᵉ f) (ap (W0.At.w12 k Γ₁ id3) q₁) (W0.At.tb k Γ₁ id3 reflᵉ b)
                 (ap (W0.At.w23 k Γ₁ id3) q₂) (W0.At.t23 k Γ₁ id3 reflᵉ g)
    ∙ cong5 (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v1)}
                    (W0.At.w12 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v0) q₁)
            (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v1)}
                    (W0.At.w23 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) v0) q₂)
            (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))

  -- the projected vertex-1 coherence
  cz : (b : W0.At.Fb k Γ₁ id3) (w : W0.At.Wd' k Γ₁ id3 reflᵉ b)
     → ap (W0.At.ve k Γ id3) (ap fst (fst (snd (snd w))))
       ≡ W0.At.π2 k Γ id3 reflᵉ (fst b) (fst (fst (fst w))) (ap fst (snd (fst w))) (fst (fst (fst (snd w)))) (ap fst (snd (fst (snd w))))
  cz b w =
      sym (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v1)}
                  (W0.At.ve k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) v1) (fst (snd (snd w))))
    ∙ ap (ap fst) (snd (snd (snd w)))
    ∙ Bπ b (fst (fst w)) (snd (fst w)) (fst (fst (snd w))) (snd (fst (snd w)))

  pW : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : W0.At.Fb k Γ₁ σ) → W0.At.Wd' k Γ₁ σ p b → W0.At.Wd' k Γ σ p (fst b)
  pW .id3 reflᵉ b w =
      (fst (fst (fst w)) , ap fst (snd (fst w)))
    , (fst (fst (fst (snd w))) , ap fst (snd (fst (snd w))))
    , ap fst (fst (snd (snd w))) , cz b w

  ----------------------------------------------------------------------
  -- Projections of horns.

  pH : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → W0.At.H k Γ₁ σ → W0.At.H k Γ σ
  pH .id3 reflᵉ h = fst (fst h) , fst (fst (snd h)) , ap fst (snd (snd h))

  CHYᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : W0.At.Fy k Γ₁ σ)
       → pH σ p (W0.At.hy' k Γ₁ σ p y) ≡ᶠ W0.At.hy' k Γ σ p (fst y)
  CHYᶠ .id3 reflᵉ y = hpathᶠ (W0.At.v01 k Γ id3) (W0.At.v03 k Γ id3) reflᶠ reflᶠ (isos-ap fst (isos-inn _)) (isos-inn _)

  -- the vertex-0 path of a wedge's horn, projected
  Kc : (f : W0.At.Fa k Γ₁ id3) (g : W0.At.Fa' k Γ₁ id3) (s : W0.At.a02 k Γ₁ id3 f ≡ W0.At.g02 k Γ₁ id3 g)
     → ap fst (W0.At.u01 k Γ₁ id3 reflᵉ f ∙ ap (W0.At.v02 k Γ₁ id3) s ∙ sym (W0.At.u03 k Γ₁ id3 reflᵉ g))
       ≡ W0.At.u01 k Γ id3 reflᵉ (fst f) ∙ ap (W0.At.v02 k Γ id3) (ap fst s) ∙ sym (W0.At.u03 k Γ id3 reflᵉ (fst g))
  Kc f g s =
      rearr3 fst (W0.At.u01 k Γ₁ id3 reflᵉ f) (ap (W0.At.v02 k Γ₁ id3) s) (W0.At.u03 k Γ₁ id3 reflᵉ g)
    ∙ cong3 (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v0)}
                    (W0.At.v02 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) v0) s)
            (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))

  ----------------------------------------------------------------------
  -- The tetrahedron's wedge, one level down.

  module Tet (z : W0.At.Z k Γ₁ id3) where

    z₀ : W0.At.Z k Γ id3
    z₀ = fst z

    b₀ : W0.At.Fb k Γ id3
    b₀ = W0.At.ZEf k Γ id3 z₀

    X1ᶠ : W0.At.s12 k Γ id3 z₀ ≡ᶠ ap fst (W0.At.s12 k Γ₁ id3 z)
    X1ᶠ = isos-uniq (isos-inn _) (isos-ap fst (isos-inn _))

    X2ᶠ : W0.At.s23 k Γ id3 z₀ ≡ᶠ ap fst (W0.At.s23 k Γ₁ id3 z)
    X2ᶠ = isos-uniq (isos-inn _) (isos-ap fst (isos-inn _))

    Yᶠ : W0.At.s02 k Γ id3 reflᵉ z₀ ≡ᶠ ap fst (W0.At.s02 k Γ₁ id3 reflᵉ z)
    Yᶠ = isos-uniq (isos-inn _) (isos-ap fst (isos-inn _))

    -- the vertex-1 3-cell
    V2C : W0.At.coh2 k Γ id3 reflᵉ z₀
          ∙ ap2 (λ a c → W0.At.π2 k Γ id3 reflᵉ b₀ (W0.At.ra k Γ id3 z₀) a (W0.At.ra' k Γ id3 z₀) c) (inn X1ᶠ) (inn X2ᶠ)
        ≡ ap (ap (W0.At.ve k Γ id3)) (inn Yᶠ) ∙ cz (W0.At.ZEf k Γ₁ id3 z) (W0.At.wz' k Γ₁ id3 reflᵉ z)
    V2C =
      isos-eq (isos-∙ (isos-inn _) (ap2-isos _ (isos-inn _) (isos-inn _)))
              (isos-∙ (isos-ap (ap (W0.At.ve k Γ id3)) (isos-inn _))
                (isos-∙ (isos-sym (apfstΣ-isos (W0.At.ve k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) v1) (isos-inn _)))
                  (isos-∙ (isos-ap (ap fst) (isos-inn _))
                    (isos-∙ (rearr5-isos fst (isos-inn _) (isos-ap (W0.At.w12 k Γ₁ id3) (isos-inn _)) (isos-inn _)
                                         (isos-ap (W0.At.w23 k Γ₁ id3) (isos-inn _)) (isos-inn _))
                            (cong5-isos (isos-inn _)
                                        (apfstΣ-isos (W0.At.w12 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v0) (isos-inn _))
                                        (isos-inn _)
                                        (apfstΣ-isos (W0.At.w23 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) v0) (isos-inn _))
                                        (isos-inn _))))))

    module WG = WdG (U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ) (U1.R1E.Edge.∂e k (keep id3) Γ e02 reflᵉ)
                    (U1.R1E.Edge.eE k (keep id3) Γ e01 reflᵉ b₀) (U1.R1E.Edge.eE k (keep id3) Γ e02 reflᵉ b₀)
                    (W0.At.a02 k Γ id3) (W0.At.g02 k Γ id3) (W0.At.ve k Γ id3) (W0.At.π2 k Γ id3 reflᵉ b₀)

    Ω : W0.At.wz' k Γ id3 reflᵉ z₀ ≡ pW id3 reflᵉ (W0.At.ZEf k Γ₁ id3 z) (W0.At.wz' k Γ₁ id3 reflᵉ z)
    Ω = WG.mkΩ (inn X1ᶠ) (inn X2ᶠ) (inn Yᶠ) V2C
