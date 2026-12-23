{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 3's wedges, third faces, and horns, at any context of the model: the
-- restriction maps between them, their squares, and their coherences.
--
-- The two given faces D and A′ share the edge {0,2}.  From uniqueness of
-- completion at the two faces and at that edge, the wedges over a base are
-- contractible (Wc).
--
-- At a context tower Γ (dimension 3) and the 3-face keep σ, with
-- p : σ ≡ᵉ id3 (σ stays a variable; every outer square is defined by
-- matching p, as Step13's t12ᶠ):
--
--   Z … V0, ZEf … v03   the spaces and maps: the faces D = keep e01,
--               A′ = keep e12, Y = keep e02 and Xn = δb3 of the 3-face,
--               their edges and the vertices 0 and 2 (ContextWedges.Step13's
--               a02, g02, ve, w12, w23; TowerState.Step18's ∂e, eE);
--   s12ᶠ … uyᶠ  its squares, outer (res-⊙ at the identity 3-face; s12ᶠ,
--               s23ᶠ are TowerState.Step18.R1E.Edge.shᶠ at any σ), and s12 …
--               uy their inn;
--   coh2        the vertex-2 coherence, inn of an outer path (Step18's
--               strong form);
--   Wd′, Wc     the wedges (over Step13.At.π2) and their contractibility,
--               from uniqueness of completion at D, A′ and the edge {0,2}
--               (Chain3.Step40's ucC₃·012, ucC₃·023, Chain3.Step39's
--               ucC₃·02);
--   wz′, H, hy′, hw′   a tetrahedron's wedge, the horns (edges {0,1},
--               {0,3} and the vertex-0 path), of a third face and of a
--               wedge;
--   HYᶠ, hywz   the tetrahedron's horn path, inn of an outer path
--               (Step18.hpathᶠ).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step19 where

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
import Cayley.Comparison.Cube.ContextWedges.Step13 as G1
open import Cayley.Comparison.Cube.ContextWedges.Step18

pattern N3 = suc (suc (suc zero))

id3 : Thᵉ N3 N3
id3 = keep (keep (keep done))

δb3 : Thᵉ N3 (suc N3)
δb3 = δ₀ (suc (suc zero))

v0 : Thᵉ (suc zero) (suc (suc zero))
v0 = keep (skip done)

module At (k : ℕᵉ) (Γ : CTw (suc k) N3) where

  Z Fb Fa Fa' Fy E01 E03 V0 : Thᵉ N3 N3 → Set
  Z σ   = CS (suc k) Γ (keep σ)
  Fb σ  = CS (suc k) Γ (keep σ ⊙ᵉ δb3)
  Fa σ  = CS (suc k) Γ (keep σ ⊙ᵉ keep e01)
  Fa' σ = CS (suc k) Γ (keep σ ⊙ᵉ keep e12)
  Fy σ  = CS (suc k) Γ (keep σ ⊙ᵉ keep e02)
  E01 σ = CS (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01)
  E03 σ = CS (suc k) Γ ((keep σ ⊙ᵉ keep e12) ⊙ᵉ e02)
  V0 σ  = CS (suc k) Γ (((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v0)

  ZEf : (σ : Thᵉ N3 N3) → Z σ → Fb σ
  ZEf σ = res (suc k) Γ (keep σ) δb3

  ra : (σ : Thᵉ N3 N3) → Z σ → Fa σ
  ra σ = res (suc k) Γ (keep σ) (keep e01)

  ra' : (σ : Thᵉ N3 N3) → Z σ → Fa' σ
  ra' σ = res (suc k) Γ (keep σ) (keep e12)

  ry : (σ : Thᵉ N3 N3) → Z σ → Fy σ
  ry σ = res (suc k) Γ (keep σ) (keep e02)

  a01 : (σ : Thᵉ N3 N3) → Fa σ → E01 σ
  a01 σ = res (suc k) Γ (keep σ ⊙ᵉ keep e01) e01

  g03 : (σ : Thᵉ N3 N3) → Fa' σ → E03 σ
  g03 σ = res (suc k) Γ (keep σ ⊙ᵉ keep e12) e02

  y01 : (σ : Thᵉ N3 N3) → Fy σ → E01 σ
  y01 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) e01))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e02) e01) (res (suc k) Γ (keep σ ⊙ᵉ keep e02) e01 x))

  y03 : (σ : Thᵉ N3 N3) → Fy σ → E03 σ
  y03 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e12) e02))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e02) e02) (res (suc k) Γ (keep σ ⊙ᵉ keep e02) e02 x))

  v01 : (σ : Thᵉ N3 N3) → E01 σ → V0 σ
  v01 σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) v0

  v02 : (σ : Thᵉ N3 N3) → G1.At.E02 k Γ σ → V0 σ
  v02 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e01 v0))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e02 v0) (res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02) v0 x))

  v03 : (σ : Thᵉ N3 N3) → E03 σ → V0 σ
  v03 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e01 v0))
              (trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) (e01 ⊙ᵉ v0)))
                 (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e12) (e02 ⊙ᵉ v0))
                    (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e12) e02 v0)
                       (res (suc k) Γ ((keep σ ⊙ᵉ keep e12) ⊙ᵉ e02) v0 x))))

  ----------------------------------------------------------------------
  -- The outer squares (res-⊙ at the identity 3-face).

  s12ᶠ : (σ : Thᵉ N3 N3) (z : Z σ)
       → U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ (ra σ z) ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ (ZEf σ z)
  s12ᶠ σ z = symᶠ (U1.R1E.Edge.shᶠ k (keep σ) Γ e01 reflᵉ z)

  s23ᶠ : (σ : Thᵉ N3 N3) (z : Z σ)
       → U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ (ra' σ z) ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ (ZEf σ z)
  s23ᶠ σ z = symᶠ (U1.R1E.Edge.shᶠ k (keep σ) Γ e12 reflᵉ z)

  s02ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → G1.At.a02 k Γ σ (ra σ z) ≡ᶠ G1.At.g02 k Γ σ (ra' σ z)
  s02ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e01) e02 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) (keep e12) e01 z

  s01ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → y01 σ (ry σ z) ≡ᶠ a01 σ (ra σ z)
  s01ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e02) e01 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) (keep e01) e01 z

  s03ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → y03 σ (ry σ z) ≡ᶠ g03 σ (ra' σ z)
  s03ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e02) e02 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) (keep e12) e02 z

  u01ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : Fa σ) → v01 σ (a01 σ f) ≡ᶠ v02 σ (G1.At.a02 k Γ σ f)
  u01ᶠ .id3 reflᵉ f = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e01 v0 f) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e02 v0 f

  u03ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : Fa' σ) → v03 σ (g03 σ g) ≡ᶠ v02 σ (G1.At.g02 k Γ σ g)
  u03ᶠ .id3 reflᵉ g = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e02 v0 g) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e01 v0 g

  uyᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (x : Fy σ) → v01 σ (y01 σ x) ≡ᶠ v03 σ (y03 σ x)
  uyᶠ .id3 reflᵉ x = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e01 v0 x) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e02 v0 x

  -- the inner squares
  s12 : (σ : Thᵉ N3 N3) (z : Z σ) → U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ (ra σ z) ≡ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ (ZEf σ z)
  s12 σ z = inn (s12ᶠ σ z)

  s23 : (σ : Thᵉ N3 N3) (z : Z σ) → U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ (ra' σ z) ≡ U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ (ZEf σ z)
  s23 σ z = inn (s23ᶠ σ z)

  s02 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → G1.At.a02 k Γ σ (ra σ z) ≡ G1.At.g02 k Γ σ (ra' σ z)
  s02 σ p z = inn (s02ᶠ σ p z)

  u01 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : Fa σ) → v01 σ (a01 σ f) ≡ v02 σ (G1.At.a02 k Γ σ f)
  u01 σ p f = inn (u01ᶠ σ p f)

  u03 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : Fa' σ) → v03 σ (g03 σ g) ≡ v02 σ (G1.At.g02 k Γ σ g)
  u03 σ p g = inn (u03ᶠ σ p g)

  uy : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (x : Fy σ) → v01 σ (y01 σ x) ≡ v03 σ (y03 σ x)
  uy σ p x = inn (uyᶠ σ p x)

  -- the vertex-2 coherence of a tetrahedron's wedge, strong IsO
  COH2ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ)
        → ap (G1.At.ve k Γ σ) (s02 σ p z) ≡ᶠ G1.At.π2 k Γ σ p (ZEf σ z) (ra σ z) (s12 σ z) (ra' σ z) (s23 σ z)
  COH2ᶠ σ p z =
    isos-uniq (isos-ap (G1.At.ve k Γ σ) (isos-inn _))
              (isos-∙ (isos-inn _) (isos-∙ (isos-ap (G1.At.w12 k Γ σ) (isos-inn _)) (isos-∙ (isos-inn _)
                (isos-∙ (isos-sym (isos-ap (G1.At.w23 k Γ σ) (isos-inn _))) (isos-sym (isos-inn _))))))

  coh2 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ)
       → ap (G1.At.ve k Γ σ) (s02 σ p z) ≡ G1.At.π2 k Γ σ p (ZEf σ z) (ra σ z) (s12 σ z) (ra' σ z) (s23 σ z)
  coh2 σ p z = inn (COH2ᶠ σ p z)

  ----------------------------------------------------------------------
  -- Wedges, horns.

  Wd' : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Fb σ → Set
  Wd' σ p b =
    Σ (fib (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ) (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)) (λ fq →
    Σ (fib (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ) (U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ b)) (λ gq →
      fib (ap (G1.At.ve k Γ σ) {x = G1.At.a02 k Γ σ (fst fq)} {y = G1.At.g02 k Γ σ (fst gq)})
          (G1.At.π2 k Γ σ p b (fst fq) (snd fq) (fst gq) (snd gq))))

  Wc : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
       (ucA : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA' : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ))
       (ucV : isEquiv (G1.At.ve k Γ σ)) (b : Fb σ) → isContr (Wd' σ p b)
  Wc σ p ucA ucA' ucV b =
    Co.Σ-contr (equiv-fib-contr (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ , ucA) (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)) (λ fq →
    Co.Σ-contr (equiv-fib-contr (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ , ucA') (U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ b)) (λ gq →
      equiv-fib-contr (apE (G1.At.ve k Γ σ , ucV)) (G1.At.π2 k Γ σ p b (fst fq) (snd fq) (fst gq) (snd gq))))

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

  hywz : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : Z σ) → hy' σ p (ry σ z) ≡ hw' σ p (ZEf σ z) (wz' σ p z)
  hywz σ p z = inn (HYᶠ σ p z)
