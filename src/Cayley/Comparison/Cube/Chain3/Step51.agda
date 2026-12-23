{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The extended horns of a third face {0,1,3} and of a wedge, and the path
-- between them, project to those at the level below.
--
-- This is Horns.Step18, Horns.Step21, and Horns.Step22 for chain 3's pattern
-- of faces (Chain3.Step35, Chain3.Step36).
--
--   Gen⁺.pH⁺    the projection of extended horns one level down;
--   Gen⁺.chw⁺   a wedge's extended horn projects; WOs, vtx2s, chwO, pWᶠ;
--   Gen⁺.ξstep  a reading of extended horns, at a given (strongly IsO)
--               wedge one level up, for ANY wedge step;
--   Two.chy⁺    a third face's extended horn projects (outer);
--   Two.Lv⁺     the tower square of the extended horn path
--               (Chain3.Step36.Ext.third⁺) along any path of wedges;
--   Ch.U.sq     the square at a variable chain model, every level, between
--               the third faces Chain3.Step36.Ext.third⁺ of two levels
--               (at the cube's own model it runs past 100 s);
--   mvH-pH, Vs, mvH-Vs, hy-Vs   the moves to σ = id3, and horns whose
--               vertex paths are strongly IsO.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step51 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk ; dres)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; UCat ; inn)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
import Cayley.Comparison.Cube.TowerState.Step01 as Co
open Co using (contr-paths)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
import Cayley.Comparison.Cube.ContextWedges.Step19 as T2
open T2 using (id3 ; δb3 ; v0)
import Cayley.Comparison.Cube.Chain3.Step35 as T3
open T3 using (v1)
import Cayley.Comparison.Cube.ContextWedges.Step13 as G1
import Cayley.Comparison.Cube.Chain3.Step36 as Q5
open import Cayley.Comparison.Cube.Horns.Step11 using (h⁺pathᶠ)
open import Cayley.Comparison.Cube.Horns.Step18 using (ap3 ; ap3-isos ; wpathᶠ ; Σ-pathO ; rearrT ; rearrT-isos ; congT ; congT-isos)
import Cayley.Comparison.Cube.Horns.Step21 as GN1
open import Cayley.Comparison.Cube.Links.Step05 using (io²-uniq ; io²-ap ; io²-∙ ; io²-sym ; io²-inn)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; suc to sucʷ)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Cube.ContextWedges.Step12 using (σ-id)

pattern N3 = suc (suc (suc zero))

-- a wedge all of whose components are strongly IsO
record WOs (k : ℕᵉ) (Γ₀ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ₀ σ) (w : T2.At.Wd' k Γ₀ σ p b) : SSet where
  constructor wos
  field
    o₁ : IsOs (snd (fst w))
    o₂ : IsOs (snd (fst (snd w)))
    oₛ : IsOs (fst (snd (snd w)))
    oc : IsOs (snd (snd (snd w)))
open WOs

-- the vertex coherence of the given wedges (Chain3.Step23's: outer
-- agreements) is
vtx2s : (k : ℕᵉ) (Γ₀ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ₀ σ) (f : T2.At.Fa k Γ₀ σ) (g : T2.At.Fa' k Γ₀ σ)
       (Q₁ : U1.R1E.Edge.∂e k (keep σ) Γ₀ e01 reflᵉ f ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ₀ e01 reflᵉ b)
       (Q₂ : U1.R1E.Edge.∂e k (keep σ) Γ₀ e12 reflᵉ g ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ₀ e12 reflᵉ b)
       (S : G1.At.a02 k Γ₀ σ f ≡ᶠ G1.At.g02 k Γ₀ σ g)
     → IsOs (G1.At.vtx2 k Γ₀ σ p b f g (G1.isO-inn Q₁) (G1.isO-inn Q₂) (G1.isO-inn S))
vtx2s k Γ₀ σ p b f g Q₁ Q₂ S =
  io²-uniq (io²-ap (G1.At.ve k Γ₀ σ) (io²-inn S))
           (io²-∙ (io²-inn _) (io²-∙ (io²-ap _ (io²-inn Q₁)) (io²-∙ (io²-inn _) (io²-∙ (io²-sym (io²-ap _ (io²-inn Q₂))) (io²-sym (io²-inn _))))))

module Gen⁺ (k : ℕᵉ) (Γ : CTw (suc k) N3) (A : DTw (suc k) Γ) where

  Γ₁ : CTw (suc k) N3
  Γ₁ = Sig.ext (suc k) Γ A

  open T3.Two k Γ A using (pW ; pH ; Kc ; cz)

  -- the projection of extended horns one level down
  pH⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Q5.At.H⁺ k (Sig.ext (suc k) Γ A) σ p → Q5.At.H⁺ k Γ σ p
  pH⁺ .id3 reflᵉ (h , e , u , t) = T3.Two.pH k Γ A id3 reflᵉ h , fst e , ap fst u , ap fst t

  -- the vertex-2 and vertex-3 paths of a wedge's horn, projected
  K1 : (b : T2.At.Fb k Γ₁ id3) (f : T2.At.Fa k Γ₁ id3) (q : U1.R1E.Edge.∂e k (keep id3) Γ₁ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e01 reflᵉ b)
     → ap fst (inn (Q5.At.α1ᶠ k Γ₁ id3 reflᵉ f) ∙ ap (Q5.At.m1 k Γ₁ id3 reflᵉ) q ∙ inn (Q5.At.β1ᶠ k Γ₁ id3 reflᵉ b))
       ≡ inn (Q5.At.α1ᶠ k Γ id3 reflᵉ (fst f)) ∙ ap (Q5.At.m1 k Γ id3 reflᵉ) (ap fst q) ∙ inn (Q5.At.β1ᶠ k Γ id3 reflᵉ (fst b))
  K1 b f q =
      rearrT fst (inn (Q5.At.α1ᶠ k Γ₁ id3 reflᵉ f)) (ap (Q5.At.m1 k Γ₁ id3 reflᵉ) q) (inn (Q5.At.β1ᶠ k Γ₁ id3 reflᵉ b))
    ∙ congT (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) ⊙ᵉ v1)}
                    (Q5.At.m1 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v0) q)
            (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))

  K3 : (b : T2.At.Fb k Γ₁ id3) (g : T2.At.Fa' k Γ₁ id3) (q : U1.R1E.Edge.∂e k (keep id3) Γ₁ e12 reflᵉ g ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e12 reflᵉ b)
     → ap fst (inn (Q5.At.α3ᶠ k Γ₁ id3 reflᵉ g) ∙ ap (Q5.At.m3 k Γ₁ id3 reflᵉ) q ∙ inn (Q5.At.β3ᶠ k Γ₁ id3 reflᵉ b))
       ≡ inn (Q5.At.α3ᶠ k Γ id3 reflᵉ (fst g)) ∙ ap (Q5.At.m3 k Γ id3 reflᵉ) (ap fst q) ∙ inn (Q5.At.β3ᶠ k Γ id3 reflᵉ (fst b))
  K3 b g q =
      rearrT fst (inn (Q5.At.α3ᶠ k Γ₁ id3 reflᵉ g)) (ap (Q5.At.m3 k Γ₁ id3 reflᵉ) q) (inn (Q5.At.β3ᶠ k Γ₁ id3 reflᵉ b))
    ∙ congT (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e12) ⊙ᵉ e02) ⊙ᵉ v1)}
                    (Q5.At.m3 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) v1) q)
            (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))

  chw⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : T2.At.Fb k Γ₁ σ) (w : T2.At.Wd' k Γ₁ σ p b)
       → pH⁺ σ p (Q5.At.hw⁺ k Γ₁ σ p b w) ≡ Q5.At.hw⁺ k Γ σ p (fst b) (pW σ p b w)
  chw⁺ .id3 reflᵉ b w =
    ap3 (λ s t₁ t₃ → (T2.At.a01 k Γ id3 (fst (fst (fst w))) , T2.At.g03 k Γ id3 (fst (fst (fst (snd w)))) , s) , Q5.At.b13 k Γ id3 (fst b) , t₁ , t₃)
        (Kc (fst (fst w)) (fst (fst (snd w))) (fst (snd (snd w)))) (K1 b (fst (fst w)) (snd (fst w))) (K3 b (fst (fst (snd w))) (snd (fst (snd w))))

  hwΣ⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Σ (T2.At.Fb k Γ σ) (T2.At.Wd' k Γ σ p) → Q5.At.H⁺ k Γ σ p
  hwΣ⁺ σ p u = Q5.At.hw⁺ k Γ σ p (fst u) (snd u)

  module Giv (b₁ : T2.At.Fb k Γ₁ id3) (w₁ : T2.At.Wd' k Γ₁ id3 reflᵉ b₁) (O : WOs k Γ₁ id3 reflᵉ b₁ w₁) where

    chwO : IsOs (chw⁺ id3 reflᵉ b₁ w₁)
    chwO =
      ap3-isos _
        (isos-∙ (rearr3-isos fst (isos-inn _) (isos-ap (T2.At.v02 k Γ₁ id3) (oₛ O)) (isos-inn _))
                (cong3-isos (isos-inn _) (apfstΣ-isos (T2.At.v02 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) v0) (oₛ O)) (isos-inn _)))
        (isos-∙ (rearrT-isos fst (isos-inn _) (isos-ap (Q5.At.m1 k Γ₁ id3 reflᵉ) (o₁ O)) (isos-inn _))
                (congT-isos (isos-inn _) (apfstΣ-isos (Q5.At.m1 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v0) (o₁ O)) (isos-inn _)))
        (isos-∙ (rearrT-isos fst (isos-inn _) (isos-ap (Q5.At.m3 k Γ₁ id3 reflᵉ) (o₂ O)) (isos-inn _))
                (congT-isos (isos-inn _) (apfstΣ-isos (Q5.At.m3 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) v1) (o₂ O)) (isos-inn _)))

    -- the projected vertex-1 coherence (Links.Step05.Gen.hstep's czs)
    czO : IsOs (cz b₁ w₁)
    czO =
      isos-∙ (isos-sym (apfstΣ-isos (G1.At.ve k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) v1) (oₛ O)))
        (isos-∙ (isos-ap (ap fst) (oc O))
          (isos-∙ (rearr5-isos fst (isos-inn _) (isos-ap (G1.At.w12 k Γ₁ id3) (o₁ O)) (isos-inn _)
                               (isos-ap (G1.At.w23 k Γ₁ id3) (o₂ O)) (isos-inn _))
                  (cong5-isos (isos-inn _)
                              (apfstΣ-isos (G1.At.w12 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v1) (o₁ O))
                              (isos-inn _)
                              (apfstΣ-isos (G1.At.w23 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) v0) (o₂ O))
                              (isos-inn _))))

    -- the projection is any such wedge over the same faces
    pWᶠ : (w₀ : T2.At.Wd' k Γ id3 reflᵉ (fst b₁)) → WOs k Γ id3 reflᵉ (fst b₁) w₀
        → fst (fst (fst w₁)) ≡ᶠ fst (fst w₀) → fst (fst (fst (snd w₁))) ≡ᶠ fst (fst (snd w₀)) → pW id3 reflᵉ b₁ w₁ ≡ᶠ w₀
    pWᶠ ((_ , q₁) , (_ , q₂) , s₀ , c₀) O₀ reflᶠ reflᶠ =
      wpathᶠ (U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ) (U1.R1E.Edge.∂e k (keep id3) Γ e12 reflᵉ)
             (G1.At.a02 k Γ id3) (G1.At.g02 k Γ id3) (G1.At.ve k Γ id3) (G1.At.π2 k Γ id3 reflᵉ (fst b₁))
             (isos-ap fst (o₁ O)) (o₁ O₀) (isos-ap fst (o₂ O)) (o₂ O₀) (isos-ap fst (oₛ O)) (oₛ O₀) czO (oc O₀)

  ξstep : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) {B⁺ B : Set} (R⁺ : Q5.At.H⁺ k Γ₁ σ p → B⁺) (R : Q5.At.H⁺ k Γ σ p → B) (pr : B⁺ → B)
          (Lπ : (h : Q5.At.H⁺ k Γ₁ σ p) → pr (R⁺ h) ≡ R (pH⁺ σ p h))
          (b₁ : T2.At.Fb k Γ₁ σ) (w₁ : T2.At.Wd' k Γ₁ σ p b₁) (b₀ : T2.At.Fb k Γ σ) (w₀ : T2.At.Wd' k Γ σ p b₀)
          (O₁ : WOs k Γ₁ σ p b₁ w₁) (O₀ : WOs k Γ σ p b₀ w₀)
          {lw⁺ : B⁺} {x₁ : R⁺ (Q5.At.hw⁺ k Γ₁ σ p b₁ w₁) ≡ lw⁺} (ox₁ : IsOs x₁) {x₀ : R (Q5.At.hw⁺ k Γ σ p b₀ w₀) ≡ pr lw⁺} (ox₀ : IsOs x₀)
          (LO : (h : Q5.At.H⁺ k Γ₁ σ p) → IsOs (snd (snd (fst h))) → IsOs (fst (snd (snd h))) → IsOs (snd (snd (snd h))) → IsOs (Lπ h))
          {sb : fst b₁ ≡ b₀} {sf : fst (fst (fst w₁)) ≡ fst (fst w₀)} {sg : fst (fst (fst (snd w₁))) ≡ fst (fst (snd w₀))}
          (ob : IsOs sb) (of : IsOs sf) (og : IsOs sg)
          (Wc₀ : isContr (T2.At.Wd' k Γ σ p b₀))
          (wS : tr (T2.At.Wd' k Γ σ p) sb (pW σ p b₁ w₁) ≡ w₀)
        → ap pr x₁
          ≡ (Lπ (Q5.At.hw⁺ k Γ₁ σ p b₁ w₁)
             ∙ ap R (chw⁺ σ p b₁ w₁ ∙ ap (hwΣ⁺ σ p) (Σ-path {B = T2.At.Wd' k Γ σ p} {u = fst b₁ , pW σ p b₁ w₁} {v = b₀ , w₀} sb wS)))
            ∙ x₀
  ξstep .id3 reflᵉ R⁺ R pr Lπ b₁ w₁ _ w₀ O₁ O₀ ox₁ {x₀} ox₀ LO (isos reflᶠ reflᶠ) of og Wc₀ wS =
      isos-eq (isos-ap pr ox₁) rhsO ∙ ap rhs (contr-paths Wc₀ (inn WS) wS)
    where
      WS : pW id3 reflᵉ b₁ w₁ ≡ᶠ w₀
      WS = Giv.pWᶠ b₁ w₁ O₁ w₀ O₀ (IsOs.oP of) (IsOs.oP og)

      stp : pW id3 reflᵉ b₁ w₁ ≡ w₀ → _≡_ {A = Σ (T2.At.Fb k Γ id3) (T2.At.Wd' k Γ id3 reflᵉ)} (fst b₁ , pW id3 reflᵉ b₁ w₁) (fst b₁ , w₀)
      stp q = Σ-path {B = T2.At.Wd' k Γ id3 reflᵉ} refl q

      stpO : IsOs (stp (inn WS))
      stpO = Σ-pathO {B = T2.At.Wd' k Γ id3 reflᵉ} WS

      rhs : pW id3 reflᵉ b₁ w₁ ≡ w₀ → pr (R⁺ (Q5.At.hw⁺ k Γ₁ id3 reflᵉ b₁ w₁)) ≡ _
      rhs q = (Lπ (Q5.At.hw⁺ k Γ₁ id3 reflᵉ b₁ w₁) ∙ ap R (chw⁺ id3 reflᵉ b₁ w₁ ∙ ap (hwΣ⁺ id3 reflᵉ) (stp q))) ∙ x₀

      rhsO : IsOs (rhs (inn WS))
      rhsO = isos-∙ (isos-∙ (LO _ (isos-∙ (isos-inn _) (isos-∙ (isos-ap (T2.At.v02 k Γ₁ id3) (oₛ O₁)) (isos-sym (isos-inn _))))
                                  (isos-∙ (isos-inn _) (isos-∙ (isos-ap (Q5.At.m1 k Γ₁ id3 reflᵉ) (o₁ O₁)) (isos-inn _)))
                                  (isos-∙ (isos-inn _) (isos-∙ (isos-ap (Q5.At.m3 k Γ₁ id3 reflᵉ) (o₂ O₁)) (isos-inn _))))
                            (isos-ap R (isos-∙ (Giv.chwO b₁ w₁ O₁) (isos-ap (hwΣ⁺ id3 reflᵉ) stpO)))) ox₀

------------------------------------------------------------------------

module Two (k : ℕᵉ) (Γ : CTw (suc k) N3) (A : DTw (suc k) Γ) where

  Γ₁ : CTw (suc k) N3
  Γ₁ = Sig.ext (suc k) Γ A

  module T = T3.Two k Γ A
  module M = Gen⁺ k Γ A
  module P0 = Q5.At k Γ
  module P1 = Q5.At k Γ₁

  -- extended horns over given edges
  mkh : (e : T2.At.E01 k Γ id3) (e' : T2.At.E03 k Γ id3) (d : P0.E13 id3)
      → T2.At.v01 k Γ id3 e ≡ T2.At.v03 k Γ id3 e' → P0.xa id3 e ≡ P0.xc id3 reflᵉ d → P0.xb id3 e' ≡ P0.xd id3 reflᵉ d → P0.H⁺ id3 reflᵉ
  mkh e e' d u t t' = (e , e' , u) , d , t , t'

  CHY⁺ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ₁ σ)
        → Gen⁺.pH⁺ k Γ A σ p (P1.hy⁺ σ p y) ≡ᶠ P0.hy⁺ σ p (fst y)
  CHY⁺ᶠ .id3 reflᵉ y =
    h⁺pathᶠ (λ h → P0.xa id3 (fst h)) (P0.xc id3 reflᵉ) (λ h → P0.xb id3 (fst (snd h))) (P0.xd id3 reflᵉ) (T.CHYᶠ id3 reflᵉ y) reflᶠ
                (isos-ap fst (isos-inn _)) (isos-inn _) (isos-ap fst (isos-inn _)) (isos-inn _)

  chy⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ₁ σ)
       → Gen⁺.pH⁺ k Γ A σ p (P1.hy⁺ σ p y) ≡ P0.hy⁺ σ p (fst y)
  chy⁺ σ p y = inn (CHY⁺ᶠ σ p y)

  ----------------------------------------------------------------------
  -- The tetrahedron's extended horn path projects.

  module Tet (z : T2.At.Z k Γ₁ id3) where

    module TT = T.Tet z
    module S = GN1.Sk (U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ) (U1.R1E.Edge.∂e k (keep id3) Γ e12 reflᵉ)
                  (U1.R1E.Edge.eE k (keep id3) Γ e01 reflᵉ TT.b₀) (U1.R1E.Edge.eE k (keep id3) Γ e12 reflᵉ TT.b₀)
                  (G1.At.a02 k Γ id3) (G1.At.g02 k Γ id3) (G1.At.ve k Γ id3) (G1.At.π2 k Γ id3 reflᵉ TT.b₀)

    -- the extended horn of a wedge, through its skeleton
    HW⁺ : (f : T2.At.Fa k Γ id3) (q₁ : U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep id3) Γ e01 reflᵉ TT.b₀)
          (g : T2.At.Fa' k Γ id3) (q₂ : U1.R1E.Edge.∂e k (keep id3) Γ e12 reflᵉ g ≡ U1.R1E.Edge.eE k (keep id3) Γ e12 reflᵉ TT.b₀)
        → G1.At.a02 k Γ id3 f ≡ G1.At.g02 k Γ id3 g → P0.H⁺ id3 reflᵉ
    HW⁺ f q₁ g q₂ s =
      mkh (T2.At.a01 k Γ id3 f) (T2.At.g03 k Γ id3 g) (P0.b13 id3 TT.b₀)
          (T2.At.u01 k Γ id3 reflᵉ f ∙ ap (T2.At.v02 k Γ id3) s ∙ sym (T2.At.u03 k Γ id3 reflᵉ g))
          (inn (P0.α1ᶠ id3 reflᵉ f) ∙ ap (P0.m1 id3 reflᵉ) q₁ ∙ inn (P0.β1ᶠ id3 reflᵉ TT.b₀))
          (inn (P0.α3ᶠ id3 reflᵉ g) ∙ ap (P0.m3 id3 reflᵉ) q₂ ∙ inn (P0.β3ᶠ id3 reflᵉ TT.b₀))

    hΩ⁺ : ap (P0.hw⁺ id3 reflᵉ TT.b₀) TT.Ω
        ≡ ap3 (λ a b t → HW⁺ (T2.At.ra k Γ id3 TT.z₀) a (T2.At.ra' k Γ id3 TT.z₀) b t) (inn TT.X1ᶠ) (inn TT.X2ᶠ) (inn TT.Yᶠ)
    hΩ⁺ = S.ρΩ⁺ HW⁺ (inn TT.X1ᶠ) (inn TT.X2ᶠ) (inn TT.Yᶠ) TT.V2C

  chywz⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
           (ucA : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA' : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ))
           (ucV : isEquiv (G1.At.ve k Γ σ)) (z : T2.At.Z k Γ₁ σ)
         → ap (Gen⁺.pH⁺ k Γ A σ p) (P1.hywz⁺ σ p z) ∙ M.chw⁺ σ p (T2.At.ZEf k Γ₁ σ z) (T2.At.wz' k Γ₁ σ p z)
           ≡ chy⁺ σ p (T2.At.ry k Γ₁ σ z) ∙ P0.hywz⁺ σ p (fst z)
             ∙ ap (P0.hw⁺ σ p (T2.At.ZEf k Γ σ (fst z)))
                  (isContr→isProp (T2.At.Wc k Γ σ p ucA ucA' ucV (T2.At.ZEf k Γ σ (fst z)))
                                  (T2.At.wz' k Γ σ p (fst z)) (T.pW σ p (T2.At.ZEf k Γ₁ σ z) (T2.At.wz' k Γ₁ σ p z)))
  chywz⁺ .id3 reflᵉ ucA ucA' ucV z =
      isos-eq (isos-∙ (isos-ap (Gen⁺.pH⁺ k Γ A id3 reflᵉ) (isos-inn _))
                      (M.Giv.chwO (T2.At.ZEf k Γ₁ id3 z) (T2.At.wz' k Γ₁ id3 reflᵉ z) (wos (isos-inn _) (isos-inn _) (isos-inn _) (isos-inn _))))
              (isos-∙ (isos-inn _) (isos-∙ (isos-inn _) (ap3-isos _ (isos-inn _) (isos-inn _) (isos-inn _))))
    ∙ sym (ap (λ r → chy⁺ id3 reflᵉ (T2.At.ry k Γ₁ id3 z) ∙ P0.hywz⁺ id3 reflᵉ (fst z) ∙ r)
              ( ap (ap (P0.hw⁺ id3 reflᵉ (Tet.TT.b₀ z)))
                   (Co.contr-paths (T2.At.Wc k Γ id3 reflᵉ ucA ucA' ucV (Tet.TT.b₀ z)) _ (Tet.TT.Ω z))
              ∙ Tet.hΩ⁺ z))

  ----------------------------------------------------------------------
  -- ContextWedges.Step18.Sq at these data (KCT3.Two.Lv, with H⁺).

  module Lv⁺ (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3)
             (ucZ : isEquiv (T2.At.ZEf k Γ σ)) (uZ : (z : T2.At.Z k Γ σ) → UCat (suc k) Γ A (keep σ) z)
             (ucA₀ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ)) (ucA'₀ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ))
             (ucV₀ : isEquiv (G1.At.ve k Γ σ))
             (ucA₁ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ₁ e01 reflᵉ)) (ucA'₁ : isEquiv (U1.R1E.Edge.∂e k (keep σ) Γ₁ e12 reflᵉ))
             (ucV₁ : isEquiv (G1.At.ve k Γ₁ σ)) =
    Sq {Z' = DSk (suc k) Γ A (keep σ)} {Fb' = DSk (suc k) Γ A (keep σ ⊙ᵉ δb3)}
       (T2.At.ZEf k Γ σ , ucZ) (T2.At.Wd' k Γ σ p) (T2.At.Wc k Γ σ p ucA₀ ucA'₀ ucV₀) (T2.At.wz' k Γ σ p)
       (T2.At.ry k Γ σ) (P0.hy⁺ σ p) (P0.hw⁺ σ p) (P0.hywz⁺ σ p)
       (dres (suc k) Γ A (keep σ) δb3) uZ
       {Fy' = DSk (suc k) Γ A (keep σ ⊙ᵉ keep e02)} {H₁ = P1.H⁺ σ p}
       (T2.At.Wd' k Γ₁ σ p) (T2.At.Wc k Γ₁ σ p ucA₁ ucA'₁ ucV₁) (T2.At.wz' k Γ₁ σ p)
       (λ z → dres (suc k) Γ A (keep σ) (keep e02) (fst z) (snd z))
       (P1.hy⁺ σ p) (P1.hw⁺ σ p) (P1.hywz⁺ σ p)
       (T.pW σ p) (Gen⁺.pH⁺ k Γ A σ p) (chy⁺ σ p) (M.chw⁺ σ p) (chywz⁺ σ p ucA₀ ucA'₀ ucV₀)

  ----------------------------------------------------------------------
  -- Horns moved to the identity 3-face (Horns.Step11.mvH), projected,
  -- and horns whose three vertex paths are strongly IsO.

  mvH-pH : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (h : P1.H⁺ σ p)
         → Gen⁺.pH⁺ k Γ A id3 reflᵉ (P1.mvH σ p h) ≡ᶠ P0.mvH σ p (Gen⁺.pH⁺ k Γ A σ p h)
  mvH-pH .id3 reflᵉ h = reflᶠ

record Vs (k : ℕᵉ) (Γ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (h : Q5.At.H⁺ k Γ σ p) : SSet where
  constructor vs
  field
    vs0 : IsOs (snd (snd (fst h)))
    vs2 : IsOs (fst (snd (snd h)))
    vs3 : IsOs (snd (snd (snd h)))
open Vs public

mvH-Vs : (k : ℕᵉ) (Γ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (h : Q5.At.H⁺ k Γ σ p)
       → Vs k Γ σ p h → Vs k Γ id3 reflᵉ (Q5.At.mvH k Γ σ p h)
mvH-Vs k Γ .id3 reflᵉ h v = v

hy-Vs : (k : ℕᵉ) (Γ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : T2.At.Fy k Γ σ) → Vs k Γ σ p (Q5.At.hy⁺ k Γ σ p y)
hy-Vs k Γ σ p y = vs (isos-inn _) (isos-inn _) (isos-inn _)

------------------------------------------------------------------------
-- The square at a variable chain model (Horns.Step22's telescope).

module Ch (k : ℕᵉ)
          (O : DTw (suc k) (Sig.ε (suc k) {ₑ3}))
          (Hm : DTw (suc k) (prod (suc k) (Sig.ext (suc k) (Sig.ε (suc k)) O) (Sig.ext (suc k) (Sig.ε (suc k)) O)))
          (comp : IntM.CompTy O Hm) (compC : IntM.CompCTy O Hm comp)
          (compN : IntM.CompNTy O Hm comp) (JNᴹ : IntM.JNTy O Hm) where

  Γ : ℕʷ → CTw (suc k) ₑ3
  Γ i = IntM.Interp.⟦_⟧C {suc k} {ₑ3} O Hm comp compC compN JNᴹ (Γₖ i)

  A : (i : ℕʷ) → DTw (suc k) (Γ i)
  A i = IntM.Interp.⟦_⟧T {suc k} {ₑ3} O Hm comp compC compN JNᴹ (Aₖ i)

  module U (σ : Thᵉ ₑ3 ₑ3)
           (uZ : (i : ℕʷ) (z : CS (suc k) (Γ i) (keep σ)) → UCat (suc k) (Γ i) (A i) (keep σ) z)
           (ucA : (i : ℕʷ) → isEquiv (U1.R1E.Edge.∂e k (keep σ) (Γ i) e01 reflᵉ))
           (ucA' : (i : ℕʷ) → isEquiv (U1.R1E.Edge.∂e k (keep σ) (Γ i) e12 reflᵉ))
           (ucV : (i : ℕʷ) → isEquiv (G1.At.ve k (Γ i) σ)) where

    uc3 : (i : ℕʷ) → isEquiv (T2.At.ZEf k (Γ i) σ)
    uc3 = U1.Ind.ucC O Hm comp compC compN JNᴹ (keep σ) uZ

    Wc : (i : ℕʷ) (b : T2.At.Fb k (Γ i) σ) → isContr (T2.At.Wd' k (Γ i) σ (σ-id σ) b)
    Wc i = T2.At.Wc k (Γ i) σ (σ-id σ) (ucA i) (ucA' i) (ucV i)

    third : (i : ℕʷ) (b : T2.At.Fb k (Γ i) σ) (w : T2.At.Wd' k (Γ i) σ (σ-id σ) b)
          → Σ (T2.At.Fy k (Γ i) σ) (λ y → Q5.At.hy⁺ k (Γ i) σ (σ-id σ) y ≡ Q5.At.hw⁺ k (Γ i) σ (σ-id σ) b w)
    third i = Q5.At.Ext.third⁺ k (Γ i) σ (σ-id σ) (uc3 i) (Wc i)

    sq : (i : ℕʷ) (b₁ : T2.At.Fb k (Γ (sucʷ i)) σ) (w₁ : T2.At.Wd' k (Γ (sucʷ i)) σ (σ-id σ) b₁)
         {v : Σ (T2.At.Fb k (Γ i) σ) (T2.At.Wd' k (Γ i) σ (σ-id σ))}
         (st : _≡_ {A = Σ (T2.At.Fb k (Γ i) σ) (T2.At.Wd' k (Γ i) σ (σ-id σ))} (fst b₁ , T3.Two.pW k (Γ i) (A i) σ (σ-id σ) b₁ w₁) v)
       → ap (Gen⁺.pH⁺ k (Γ i) (A i) σ (σ-id σ)) (snd (third (sucʷ i) b₁ w₁))
         ∙ Gen⁺.chw⁺ k (Γ i) (A i) σ (σ-id σ) b₁ w₁ ∙ ap (Gen⁺.hwΣ⁺ k (Γ i) (A i) σ (σ-id σ)) st
         ≡ Two.chy⁺ k (Γ i) (A i) σ (σ-id σ) (fst (third (sucʷ i) b₁ w₁))
           ∙ ap (Q5.At.hy⁺ k (Γ i) σ (σ-id σ))
                (T3.Two.Lv.faceStep k (Γ i) (A i) σ (σ-id σ) (uc3 i) (uZ i) (ucA i) (ucA' i) (ucV i) (ucA (sucʷ i)) (ucA' (sucʷ i)) (ucV (sucʷ i)) b₁ w₁ st)
           ∙ snd (third i (fst v) (snd v))
    sq i = Two.Lv⁺.square k (Γ i) (A i) σ (σ-id σ) (uc3 i) (uZ i) (ucA i) (ucA' i) (ucV i) (ucA (sucʷ i)) (ucA' (sucʷ i)) (ucV (sucʷ i))
