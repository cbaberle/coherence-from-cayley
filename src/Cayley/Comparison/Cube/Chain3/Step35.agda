{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Projecting to the level below commutes with forming a wedge, its horn, and
-- its tetrahedron, for chain 3's pattern of faces.
--
-- Chain 3's apex faces are {0,1,2} and {0,2,3}, its base is {1,2,3}, and its
-- third face is {0,1,3}.
--
-- At the identity 3-face every level-1 map of T2.At (Γ ▷ A) is a Σ-map
-- over the level-0 one on the nose (res at Sig.ext is the pair of res
-- and dres; the moves along ⊙ᵉ-assoc vanish at closed thinnings).  So,
-- matching p : σ ≡ᵉ id3:
--
--   pW         a wedge's faces, agreements and {0,2} path by fst and
--              ap fst; its vertex-2 coherence by cz (ap (ap fst), then
--              the path algebra Bπ of ContextWedges.Step18);
--   pH, chy    horns by fst and ap fst; chy is inn of an outer path;
--   chw        through Kc (rearr3, cong3, apfstΣ);
--   Ω          the tetrahedron's wedge one level down is the projected
--              one: WdG.mkΩ at the strong-IsO 2-paths X1, X2, Y and the
--              vertex-2 3-cell V2C (both sides strong IsO);
--   chywz      the tetrahedron's horn path projects: both sides strong
--              IsO once the contractibility path is replaced by Ω
--              (uniqueness of paths in a contractible type,
--              TowerState.Step01);
--   Lv         ContextWedges.Step18.Sq at these data: W0.Lev.At (face,
--              horn) and the tower square along any path of projected
--              wedges.
--
-- No hypotheses: the level-0 and level-1 UC equivalences (for the
-- wedges' contractibility) and the UCat of A at the 3-face (the
-- level-1 3-face UC, TowerState.Step18.ucExt) are the module's parameters.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step35 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ;
                               _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; UCat ; inn)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
import Cayley.Comparison.Cube.TowerState.Step01 as Co
import Cayley.Comparison.Cube.TowerState.Step18 as U1
import Cayley.Comparison.Cube.ContextWedges.Step13 as G1
open import Cayley.Comparison.Cube.ContextWedges.Step18
import Cayley.Comparison.Cube.ContextWedges.Step19 as T2
open T2 using (id3 ; δb3 ; v0)

pattern N3 = suc (suc (suc zero))

v1 : Thᵉ (suc zero) (suc (suc zero))
v1 = skip (keep done)

module Two (k : ℕᵉ) (Γ : CTw (suc k) N3) (A : DTw (suc k) Γ) where

  Γ₁ : CTw (suc k) N3
  Γ₁ = Sig.ext (suc k) Γ A

  ----------------------------------------------------------------------
  -- Projections of wedges.

  -- the vertex-2 path a wedge's {0,2} agreement must have, projected
  Bπ : (b : T2.At.Fb k Γ₁ id3) (f : T2.At.Fa k Γ₁ id3)
       (q₁ : U1.R1E.Edge.∂e k (keep id3) Γ₁ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e01 reflᵉ b)
       (g : T2.At.Fa' k Γ₁ id3)
       (q₂ : U1.R1E.Edge.∂e k (keep id3) Γ₁ e12 reflᵉ g ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e12 reflᵉ b)
     → ap fst (G1.At.π2 k Γ₁ id3 reflᵉ b f q₁ g q₂) ≡ G1.At.π2 k Γ id3 reflᵉ (fst b) (fst f) (ap fst q₁) (fst g) (ap fst q₂)
  Bπ b f q₁ g q₂ =
      rearr5 fst (G1.At.t12 k Γ₁ id3 reflᵉ f) (ap (G1.At.w12 k Γ₁ id3) q₁) (G1.At.tb k Γ₁ id3 reflᵉ b)
                 (ap (G1.At.w23 k Γ₁ id3) q₂) (G1.At.t23 k Γ₁ id3 reflᵉ g)
    ∙ cong5 (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v1)}
                    (G1.At.w12 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v1) q₁)
            (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v1)}
                    (G1.At.w23 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) v0) q₂)
            (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))

  -- the projected vertex-2 coherence
  cz : (b : T2.At.Fb k Γ₁ id3) (w : T2.At.Wd' k Γ₁ id3 reflᵉ b)
     → ap (G1.At.ve k Γ id3) (ap fst (fst (snd (snd w))))
       ≡ G1.At.π2 k Γ id3 reflᵉ (fst b) (fst (fst (fst w))) (ap fst (snd (fst w))) (fst (fst (fst (snd w)))) (ap fst (snd (fst (snd w))))
  cz b w =
      sym (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v1)}
                  (G1.At.ve k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) v1) (fst (snd (snd w))))
    ∙ ap (ap fst) (snd (snd (snd w)))
    ∙ Bπ b (fst (fst w)) (snd (fst w)) (fst (fst (snd w))) (snd (fst (snd w)))

  pW : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ₁ σ) → T2.At.Wd' k Γ₁ σ p b → T2.At.Wd' k Γ σ p (fst b)
  pW .id3 reflᵉ b w =
      (fst (fst (fst w)) , ap fst (snd (fst w)))
    , (fst (fst (fst (snd w))) , ap fst (snd (fst (snd w))))
    , ap fst (fst (snd (snd w))) , cz b w

  ----------------------------------------------------------------------
  -- Projections of horns.

  pH : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → T2.At.H k Γ₁ σ → T2.At.H k Γ σ
  pH .id3 reflᵉ h = fst (fst h) , fst (fst (snd h)) , ap fst (snd (snd h))

  CHYᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ₁ σ)
       → pH σ p (T2.At.hy' k Γ₁ σ p y) ≡ᶠ T2.At.hy' k Γ σ p (fst y)
  CHYᶠ .id3 reflᵉ y = hpathᶠ (T2.At.v01 k Γ id3) (T2.At.v03 k Γ id3) reflᶠ reflᶠ (isos-ap fst (isos-inn _)) (isos-inn _)

  chy : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ₁ σ)
      → pH σ p (T2.At.hy' k Γ₁ σ p y) ≡ T2.At.hy' k Γ σ p (fst y)
  chy σ p y = inn (CHYᶠ σ p y)

  -- the vertex-0 path of a wedge's horn, projected
  Kc : (f : T2.At.Fa k Γ₁ id3) (g : T2.At.Fa' k Γ₁ id3) (s : G1.At.a02 k Γ₁ id3 f ≡ G1.At.g02 k Γ₁ id3 g)
     → ap fst (T2.At.u01 k Γ₁ id3 reflᵉ f ∙ ap (T2.At.v02 k Γ₁ id3) s ∙ sym (T2.At.u03 k Γ₁ id3 reflᵉ g))
       ≡ T2.At.u01 k Γ id3 reflᵉ (fst f) ∙ ap (T2.At.v02 k Γ id3) (ap fst s) ∙ sym (T2.At.u03 k Γ id3 reflᵉ (fst g))
  Kc f g s =
      rearr3 fst (T2.At.u01 k Γ₁ id3 reflᵉ f) (ap (T2.At.v02 k Γ₁ id3) s) (T2.At.u03 k Γ₁ id3 reflᵉ g)
    ∙ cong3 (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v0)}
                    (T2.At.v02 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) v0) s)
            (inn (isos-uniq (isos-ap fst (isos-inn _)) (isos-inn _)))

  chw : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ₁ σ) (w : T2.At.Wd' k Γ₁ σ p b)
      → pH σ p (T2.At.hw' k Γ₁ σ p b w) ≡ T2.At.hw' k Γ σ p (fst b) (pW σ p b w)
  chw .id3 reflᵉ b w =
    ap (λ u → T2.At.a01 k Γ id3 (fst (fst (fst w))) , T2.At.g03 k Γ id3 (fst (fst (fst (snd w)))) , u)
       (Kc (fst (fst w)) (fst (fst (snd w))) (fst (snd (snd w))))

  ----------------------------------------------------------------------
  -- The tetrahedron's wedge, one level down.

  module Tet (z : T2.At.Z k Γ₁ id3) where

    z₀ : T2.At.Z k Γ id3
    z₀ = fst z

    b₀ : T2.At.Fb k Γ id3
    b₀ = T2.At.ZEf k Γ id3 z₀

    X1ᶠ : T2.At.s12 k Γ id3 z₀ ≡ᶠ ap fst (T2.At.s12 k Γ₁ id3 z)
    X1ᶠ = isos-uniq (isos-inn _) (isos-ap fst (isos-inn _))

    X2ᶠ : T2.At.s23 k Γ id3 z₀ ≡ᶠ ap fst (T2.At.s23 k Γ₁ id3 z)
    X2ᶠ = isos-uniq (isos-inn _) (isos-ap fst (isos-inn _))

    Yᶠ : T2.At.s02 k Γ id3 reflᵉ z₀ ≡ᶠ ap fst (T2.At.s02 k Γ₁ id3 reflᵉ z)
    Yᶠ = isos-uniq (isos-inn _) (isos-ap fst (isos-inn _))

    -- the vertex-2 3-cell
    V2C : T2.At.coh2 k Γ id3 reflᵉ z₀
          ∙ ap2 (λ a c → G1.At.π2 k Γ id3 reflᵉ b₀ (T2.At.ra k Γ id3 z₀) a (T2.At.ra' k Γ id3 z₀) c) (inn X1ᶠ) (inn X2ᶠ)
        ≡ ap (ap (G1.At.ve k Γ id3)) (inn Yᶠ) ∙ cz (T2.At.ZEf k Γ₁ id3 z) (T2.At.wz' k Γ₁ id3 reflᵉ z)
    V2C =
      isos-eq (isos-∙ (isos-inn _) (ap2-isos _ (isos-inn _) (isos-inn _)))
              (isos-∙ (isos-ap (ap (G1.At.ve k Γ id3)) (isos-inn _))
                (isos-∙ (isos-sym (apfstΣ-isos (G1.At.ve k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) v1) (isos-inn _)))
                  (isos-∙ (isos-ap (ap fst) (isos-inn _))
                    (isos-∙ (rearr5-isos fst (isos-inn _) (isos-ap (G1.At.w12 k Γ₁ id3) (isos-inn _)) (isos-inn _)
                                         (isos-ap (G1.At.w23 k Γ₁ id3) (isos-inn _)) (isos-inn _))
                            (cong5-isos (isos-inn _)
                                        (apfstΣ-isos (G1.At.w12 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v1) (isos-inn _))
                                        (isos-inn _)
                                        (apfstΣ-isos (G1.At.w23 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) v0) (isos-inn _))
                                        (isos-inn _))))))

    module WG = WdG (U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ) (U1.R1E.Edge.∂e k (keep id3) Γ e12 reflᵉ)
                    (U1.R1E.Edge.eE k (keep id3) Γ e01 reflᵉ b₀) (U1.R1E.Edge.eE k (keep id3) Γ e12 reflᵉ b₀)
                    (G1.At.a02 k Γ id3) (G1.At.g02 k Γ id3) (G1.At.ve k Γ id3) (G1.At.π2 k Γ id3 reflᵉ b₀)

    Ω : T2.At.wz' k Γ id3 reflᵉ z₀ ≡ pW id3 reflᵉ (T2.At.ZEf k Γ₁ id3 z) (T2.At.wz' k Γ₁ id3 reflᵉ z)
    Ω = WG.mkΩ (inn X1ᶠ) (inn X2ᶠ) (inn Yᶠ) V2C

    -- the horn of a wedge, through its skeleton
    HW : WG.ST → T2.At.H k Γ id3
    HW t = T2.At.a01 k Γ id3 (fst t) , T2.At.g03 k Γ id3 (fst (snd t))
         , (T2.At.u01 k Γ id3 reflᵉ (fst t) ∙ ap (T2.At.v02 k Γ id3) (snd (snd t)) ∙ sym (T2.At.u03 k Γ id3 reflᵉ (fst (snd t))))

    hΩ : ap (T2.At.hw' k Γ id3 reflᵉ b₀) Ω
       ≡ ap (λ t → HW (T2.At.ra k Γ id3 z₀ , T2.At.ra' k Γ id3 z₀ , t)) (inn Yᶠ)
    hΩ =
        ap-∘ WG.ρ HW Ω
      ∙ ap (ap HW) (WG.ρΩ (inn X1ᶠ) (inn X2ᶠ) (inn Yᶠ) V2C)
      ∙ sym (ap-∘ (λ t → _,_ {B = λ f → Σ (T2.At.Fa' k Γ id3) (λ g → G1.At.a02 k Γ id3 f ≡ G1.At.g02 k Γ id3 g)}
                              (T2.At.ra k Γ id3 z₀) (T2.At.ra' k Γ id3 z₀ , t)) HW (inn Yᶠ))

  ----------------------------------------------------------------------
  -- The tetrahedron's horn path projects.

  chywz : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
          (ucA : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA' : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ))
          (ucV : isEquiv (G1.At.ve k Γ σ)) (z : T2.At.Z k Γ₁ σ)
        → ap (pH σ p) (T2.At.hywz k Γ₁ σ p z) ∙ chw σ p (T2.At.ZEf k Γ₁ σ z) (T2.At.wz' k Γ₁ σ p z)
          ≡ chy σ p (T2.At.ry k Γ₁ σ z) ∙ T2.At.hywz k Γ σ p (fst z)
            ∙ ap (T2.At.hw' k Γ σ p (T2.At.ZEf k Γ σ (fst z)))
                 (isContr→isProp (T2.At.Wc k Γ σ p ucA ucA' ucV (T2.At.ZEf k Γ σ (fst z)))
                                 (T2.At.wz' k Γ σ p (fst z)) (pW σ p (T2.At.ZEf k Γ₁ σ z) (T2.At.wz' k Γ₁ σ p z)))
  chywz .id3 reflᵉ ucA ucA' ucV z =
      isos-eq (isos-∙ (isos-ap (pH id3 reflᵉ) (isos-inn _))
                      (isos-ap _ (isos-∙ (rearr3-isos fst (isos-inn _) (isos-ap (T2.At.v02 k Γ₁ id3) (isos-inn _)) (isos-inn _))
                                         (cong3-isos (isos-inn _)
                                                     (apfstΣ-isos (T2.At.v02 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) v0) (isos-inn _))
                                                     (isos-inn _)))))
              (isos-∙ (isos-inn _) (isos-∙ (isos-inn _) (isos-ap _ (isos-inn _))))
    ∙ sym (ap (λ r → chy id3 reflᵉ (T2.At.ry k Γ₁ id3 z) ∙ T2.At.hywz k Γ id3 reflᵉ (fst z) ∙ r)
              ( ap (ap (T2.At.hw' k Γ id3 reflᵉ (Tet.b₀ z)))
                   (Co.contr-paths (T2.At.Wc k Γ id3 reflᵉ ucA ucA' ucV (Tet.b₀ z)) _ (Tet.Ω z))
              ∙ Tet.hΩ z))

  ----------------------------------------------------------------------
  -- W0.Lev at these data, and the tower square (ContextWedges.Step18.Sq).

  module Lv (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
            (ucZ : isEquiv (T2.At.ZEf k Γ σ)) (uZ : (z : T2.At.Z k Γ σ) → UCat (suc k) Γ A (keep σ) z)
            (ucA₀ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA'₀ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ))
            (ucV₀ : isEquiv (G1.At.ve k Γ σ))
            (ucA₁ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ₁ e01 reflᵉ)) (ucA'₁ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ₁ e12 reflᵉ))
            (ucV₁ : isEquiv (G1.At.ve k Γ₁ σ)) =
    Sq {Z' = DSk (suc k) Γ A (keep σ)} {Fb' = DSk (suc k) Γ A (keep σ ⊙ᵉ δb3)}
       (T2.At.ZEf k Γ σ , ucZ) (T2.At.Wd' k Γ σ p) (T2.At.Wc k Γ σ p ucA₀ ucA'₀ ucV₀) (T2.At.wz' k Γ σ p)
       (T2.At.ry k Γ σ) (T2.At.hy' k Γ σ p) (T2.At.hw' k Γ σ p) (T2.At.hywz k Γ σ p)
       (dres (suc k) Γ A (keep σ) δb3) uZ
       {Fy' = DSk (suc k) Γ A (keep σ ⊙ᵉ keep e02)} {H₁ = T2.At.H k Γ₁ σ}
       (T2.At.Wd' k Γ₁ σ p) (T2.At.Wc k Γ₁ σ p ucA₁ ucA'₁ ucV₁) (T2.At.wz' k Γ₁ σ p)
       (λ z → dres (suc k) Γ A (keep σ) (keep e02) (fst z) (snd z))
       (T2.At.hy' k Γ₁ σ p) (T2.At.hw' k Γ₁ σ p) (T2.At.hywz k Γ₁ σ p)
       (pW σ p) (pH σ p) (chy σ p) (chw σ p) (chywz σ p ucA₀ ucA'₀ ucV₀)
