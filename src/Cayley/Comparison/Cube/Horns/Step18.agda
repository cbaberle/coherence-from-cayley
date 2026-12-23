{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The path from a given wedge's extended horn, read back, to its lower data
-- passes to the level below, along any step of the wedge.
--
-- This is the first-projection step of the given end Ξ, at any context of
-- the model.  The wedge step may be arbitrary because wedges over a base are
-- contractible.
--
--   wpathᶠ      an outer path of wedges from strongly IsO components (the
--               vertex-1 coherences included);
--   Gen⁺.chw⁺   the horn hw⁺ of a wedge one level up, projected
--               (Horns.Step11.Two.pH⁺), is the horn of the projected
--               wedge (ContextWedges.Step33.Two.chw's extension);
--   WOs, wdgO   a wedge all of whose components are strongly IsO; the
--               given wedges (outer agreements) are such;
--   Gen⁺.ξstep  at two such wedges: for readings R⁺, R of extended horns
--               with a level compatibility Lπ, strongly IsO at horns whose
--               vertex paths are, and strongly IsO paths x₁, x₀ from the
--               readings to lower data:
--       ap pr x₁ ≡ (Lπ ∙ ap R (chw⁺ ∙ ap hwΣ⁺ (Σ-path sb wS))) ∙ x₀
--               for any wedge step wS over the base's step sb.
--               Proof: the upper wedge's projection is the lower wedge
--               (outer: pWᶠ), so wS is inn of an outer path, by
--               contractibility; then both sides are strongly IsO.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step18 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; apᶠ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; inn)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
open import Cayley.Comparison.Cube.TowerState.Step01 using (contr-paths)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3 ; v0)
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
import Cayley.Comparison.Cube.ContextWedges.Step33 as W1
import Cayley.Comparison.Cube.Links.Step05 as LS3
import Cayley.Comparison.Cube.Horns.Step11 as GL0
open W0 using (v1)

pattern N3 = suc (suc (suc zero))

ap3 : {A B C D : Set} (f : A → B → C → D) {a a' : A} {b b' : B} {c c' : C} → a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
ap3 f refl refl refl = refl

ap3-isos : {A B C D : Set} (f : A → B → C → D) {a a' : A} {b b' : B} {c c' : C} {p : a ≡ a'} {q : b ≡ b'} {r : c ≡ c'}
         → IsOs p → IsOs q → IsOs r → IsOs (ap3 f p q r)
ap3-isos f (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

------------------------------------------------------------------------
-- Outer paths of wedges.

wpathᶠ : {Fa Fa' E1 E2 V M : Set} (∂1 : Fa → E1) (∂2 : Fa' → E2) {B1 : E1} {B2 : E2} (a02 : Fa → V) (g02 : Fa' → V) (ve : V → M)
         (π2 : (f : Fa) → ∂1 f ≡ B1 → (g : Fa') → ∂2 g ≡ B2 → ve (a02 f) ≡ ve (g02 g))
         {f : Fa} {g : Fa'} {q₁ q₁' : ∂1 f ≡ B1} {q₂ q₂' : ∂2 g ≡ B2} {s s' : a02 f ≡ g02 g}
         {c : ap ve s ≡ π2 f q₁ g q₂} {c' : ap ve s' ≡ π2 f q₁' g q₂'}
       → IsOs q₁ → IsOs q₁' → IsOs q₂ → IsOs q₂' → IsOs s → IsOs s' → IsOs c → IsOs c'
       → _≡ᶠ_ {A = Σ (fib ∂1 B1) (λ fq → Σ (fib ∂2 B2) (λ gq → Σ (a02 (fst fq) ≡ g02 (fst gq)) (λ s → ap ve s ≡ π2 (fst fq) (snd fq) (fst gq) (snd gq))))}
              ((f , q₁) , (g , q₂) , s , c) ((f , q₁') , (g , q₂') , s' , c')
wpathᶠ ∂1 ∂2 a02 g02 ve π2 i₁ i₁' i₂ i₂' j j' k k' = go (isos-uniq i₁ i₁') (isos-uniq i₂ i₂') (isos-uniq j j') k k'
  where
    go : ∀ {q₁ q₁' q₂ q₂' s s'} {c : ap ve s ≡ π2 _ q₁ _ q₂} {c' : ap ve s' ≡ π2 _ q₁' _ q₂'}
       → q₁ ≡ᶠ q₁' → q₂ ≡ᶠ q₂' → s ≡ᶠ s' → IsOs c → IsOs c' → ((_ , q₁) , (_ , q₂) , s , c) ≡ᶠ ((_ , q₁') , (_ , q₂') , s' , c')
    go reflᶠ reflᶠ reflᶠ k k' = apᶠ (λ c → _ , _ , _ , c) (isos-uniq k k')

Σ-pathO : {A : Set} {B : A → Set} {a : A} {b b' : B a} (P : b ≡ᶠ b') → IsOs (Σ-path {B = B} {u = a , b} {v = a , b'} refl (inn P))
Σ-pathO reflᶠ = isos-refl

------------------------------------------------------------------------
-- The step.

rearrT : {A B : Set} (h : A → B) {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) → ap h (p ∙ q ∙ r) ≡ ap h p ∙ ap h q ∙ ap h r
rearrT h refl refl refl = refl

rearrT-isos : {A B : Set} (h : A → B) {x y z w : A} {p : x ≡ y} {q : y ≡ z} {r : z ≡ w} → IsOs p → IsOs q → IsOs r → IsOs (rearrT h p q r)
rearrT-isos h (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

congT : {A : Set} {x y z w : A} {a a' : x ≡ y} {b b' : y ≡ z} {c c' : z ≡ w} → a ≡ a' → b ≡ b' → c ≡ c' → a ∙ b ∙ c ≡ a' ∙ b' ∙ c'
congT refl refl refl = refl

congT-isos : {A : Set} {x y z w : A} {a a' : x ≡ y} {b b' : y ≡ z} {c c' : z ≡ w} {α : a ≡ a'} {β : b ≡ b'} {γ : c ≡ c'}
           → IsOs α → IsOs β → IsOs γ → IsOs (congT α β γ)
congT-isos (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

-- a wedge all of whose components are strongly IsO
record WOs (k : ℕᵉ) (Γ₀ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : W0.At.Fb k Γ₀ σ) (w : W0.At.Wd' k Γ₀ σ p b) : SSet where
  constructor wos
  field
    o₁ : IsOs (snd (fst w))
    o₂ : IsOs (snd (fst (snd w)))
    oₛ : IsOs (fst (snd (snd w)))
    oc : IsOs (snd (snd (snd w)))
open WOs

-- the given wedges (Links.Step05's wdg: outer agreements) are
wdgO : (k : ℕᵉ) (Γ₀ : CTw (suc k) N3) (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : W0.At.Fb k Γ₀ σ) (f : W0.At.Fa k Γ₀ σ) (g : W0.At.Fa' k Γ₀ σ)
       (Q₁ : U1.R1E.Edge.∂e k (keep σ) Γ₀ e01 reflᵉ f ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ₀ e01 reflᵉ b)
       (Q₂ : U1.R1E.Edge.∂e k (keep σ) Γ₀ e02 reflᵉ g ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ₀ e02 reflᵉ b)
       (S : W0.At.a02 k Γ₀ σ f ≡ᶠ W0.At.g02 k Γ₀ σ g)
     → WOs k Γ₀ σ p b (LS3.V1s.wdg k Γ₀ σ p b f g Q₁ Q₂ S)
wdgO k Γ₀ σ p b f g Q₁ Q₂ S = wos (isos-inn Q₁) (isos-inn Q₂) (isos-inn S) (LS3.V1s.vtx1s k Γ₀ σ p b f g Q₁ Q₂ S)

module Gen⁺ (k : ℕᵉ) (Γ : CTw (suc k) N3) (A : DTw (suc k) Γ) where

  Γ₁ : CTw (suc k) N3
  Γ₁ = Sig.ext (suc k) Γ A

  open W1.Two k Γ A using (pW ; Kc ; cz)
  open GL0.Two k Γ A using (pH⁺)

  -- the vertex-2 and vertex-3 paths of a wedge's horn, projected
  K2 : (b : W0.At.Fb k Γ₁ id3) (f : W0.At.Fa k Γ₁ id3) (q : U1.R1E.Edge.∂e k (keep id3) Γ₁ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e01 reflᵉ b)
     → ap fst (inn (GL0.At.α2ᶠ k Γ₁ id3 reflᵉ f) ∙ ap (GL0.At.m2 k Γ₁ id3 reflᵉ) q ∙ inn (GL0.At.β2ᶠ k Γ₁ id3 reflᵉ b))
       ≡ inn (GL0.At.α2ᶠ k Γ id3 reflᵉ (fst f)) ∙ ap (GL0.At.m2 k Γ id3 reflᵉ) (ap fst q) ∙ inn (GL0.At.β2ᶠ k Γ id3 reflᵉ (fst b))
  K2 b f q =
      rearrT fst (inn (GL0.At.α2ᶠ k Γ₁ id3 reflᵉ f)) (ap (GL0.At.m2 k Γ₁ id3 reflᵉ) q) (inn (GL0.At.β2ᶠ k Γ₁ id3 reflᵉ b))
    ∙ congT (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v1)}
                    (GL0.At.m2 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v1) q)
            (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))

  K3 : (b : W0.At.Fb k Γ₁ id3) (g : W0.At.Fa' k Γ₁ id3) (q : U1.R1E.Edge.∂e k (keep id3) Γ₁ e02 reflᵉ g ≡ U1.R1E.Edge.eE k (keep id3) Γ₁ e02 reflᵉ b)
     → ap fst (inn (GL0.At.α3ᶠ k Γ₁ id3 reflᵉ g) ∙ ap (GL0.At.m3 k Γ₁ id3 reflᵉ) q ∙ inn (GL0.At.β3ᶠ k Γ₁ id3 reflᵉ b))
       ≡ inn (GL0.At.α3ᶠ k Γ id3 reflᵉ (fst g)) ∙ ap (GL0.At.m3 k Γ id3 reflᵉ) (ap fst q) ∙ inn (GL0.At.β3ᶠ k Γ id3 reflᵉ (fst b))
  K3 b g q =
      rearrT fst (inn (GL0.At.α3ᶠ k Γ₁ id3 reflᵉ g)) (ap (GL0.At.m3 k Γ₁ id3 reflᵉ) q) (inn (GL0.At.β3ᶠ k Γ₁ id3 reflᵉ b))
    ∙ congT (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))
            (apfstΣ {V' = DSk (suc k) Γ A (((keep id3 ⊙ᵉ keep e02) ⊙ᵉ e02) ⊙ᵉ v1)}
                    (GL0.At.m3 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) v1) q)
            (isos-eq (isos-ap fst (isos-inn _)) (isos-inn _))

  chw⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : W0.At.Fb k Γ₁ σ) (w : W0.At.Wd' k Γ₁ σ p b)
       → pH⁺ σ p (GL0.At.hw⁺ k Γ₁ σ p b w) ≡ GL0.At.hw⁺ k Γ σ p (fst b) (pW σ p b w)
  chw⁺ .id3 reflᵉ b w =
    ap3 (λ s t₂ t₃ → (W0.At.a01 k Γ id3 (fst (fst (fst w))) , W0.At.g03 k Γ id3 (fst (fst (fst (snd w)))) , s) , GL0.At.b23 k Γ id3 (fst b) , t₂ , t₃)
        (Kc (fst (fst w)) (fst (fst (snd w))) (fst (snd (snd w)))) (K2 b (fst (fst w)) (snd (fst w))) (K3 b (fst (fst (snd w))) (snd (fst (snd w))))

  hwΣ⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Σ (W0.At.Fb k Γ σ) (W0.At.Wd' k Γ σ p) → GL0.At.H⁺ k Γ σ p
  hwΣ⁺ σ p u = GL0.At.hw⁺ k Γ σ p (fst u) (snd u)

  module Giv (b₁ : W0.At.Fb k Γ₁ id3) (w₁ : W0.At.Wd' k Γ₁ id3 reflᵉ b₁) (O : WOs k Γ₁ id3 reflᵉ b₁ w₁) where

    chwO : IsOs (chw⁺ id3 reflᵉ b₁ w₁)
    chwO =
      ap3-isos _
        (isos-∙ (rearr3-isos fst (isos-inn _) (isos-ap (W0.At.v02 k Γ₁ id3) (oₛ O)) (isos-inn _))
                (cong3-isos (isos-inn _) (apfstΣ-isos (W0.At.v02 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) v0) (oₛ O)) (isos-inn _)))
        (isos-∙ (rearrT-isos fst (isos-inn _) (isos-ap (GL0.At.m2 k Γ₁ id3 reflᵉ) (o₁ O)) (isos-inn _))
                (congT-isos (isos-inn _) (apfstΣ-isos (GL0.At.m2 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v1) (o₁ O)) (isos-inn _)))
        (isos-∙ (rearrT-isos fst (isos-inn _) (isos-ap (GL0.At.m3 k Γ₁ id3 reflᵉ) (o₂ O)) (isos-inn _))
                (congT-isos (isos-inn _) (apfstΣ-isos (GL0.At.m3 k Γ id3 reflᵉ) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) v1) (o₂ O)) (isos-inn _)))

    -- the projected vertex-1 coherence (Links.Step05.Gen.hstep's czs)
    czO : IsOs (cz b₁ w₁)
    czO =
      isos-∙ (isos-sym (apfstΣ-isos (W0.At.ve k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ e01) v1) (oₛ O)))
        (isos-∙ (isos-ap (ap fst) (oc O))
          (isos-∙ (rearr5-isos fst (isos-inn _) (isos-ap (W0.At.w12 k Γ₁ id3) (o₁ O)) (isos-inn _)
                               (isos-ap (W0.At.w23 k Γ₁ id3) (o₂ O)) (isos-inn _))
                  (cong5-isos (isos-inn _)
                              (apfstΣ-isos (W0.At.w12 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v0) (o₁ O))
                              (isos-inn _)
                              (apfstΣ-isos (W0.At.w23 k Γ id3) (dres (suc k) Γ A ((keep id3 ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) v0) (o₂ O))
                              (isos-inn _))))

    -- the projection is any such wedge over the same faces
    pWᶠ : (w₀ : W0.At.Wd' k Γ id3 reflᵉ (fst b₁)) → WOs k Γ id3 reflᵉ (fst b₁) w₀
        → fst (fst (fst w₁)) ≡ᶠ fst (fst w₀) → fst (fst (fst (snd w₁))) ≡ᶠ fst (fst (snd w₀)) → pW id3 reflᵉ b₁ w₁ ≡ᶠ w₀
    pWᶠ ((_ , q₁) , (_ , q₂) , s₀ , c₀) O₀ reflᶠ reflᶠ =
      wpathᶠ (U1.R1E.Edge.∂e k (keep id3) Γ e01 reflᵉ) (U1.R1E.Edge.∂e k (keep id3) Γ e02 reflᵉ)
             (W0.At.a02 k Γ id3) (W0.At.g02 k Γ id3) (W0.At.ve k Γ id3) (W0.At.π2 k Γ id3 reflᵉ (fst b₁))
             (isos-ap fst (o₁ O)) (o₁ O₀) (isos-ap fst (o₂ O)) (o₂ O₀) (isos-ap fst (oₛ O)) (oₛ O₀) czO (oc O₀)

  ξstep : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) {B⁺ B : Set} (R⁺ : GL0.At.H⁺ k Γ₁ σ p → B⁺) (R : GL0.At.H⁺ k Γ σ p → B) (pr : B⁺ → B)
          (Lπ : (h : GL0.At.H⁺ k Γ₁ σ p) → pr (R⁺ h) ≡ R (pH⁺ σ p h))
          (b₁ : W0.At.Fb k Γ₁ σ) (w₁ : W0.At.Wd' k Γ₁ σ p b₁) (b₀ : W0.At.Fb k Γ σ) (w₀ : W0.At.Wd' k Γ σ p b₀)
          (O₁ : WOs k Γ₁ σ p b₁ w₁) (O₀ : WOs k Γ σ p b₀ w₀)
          {lw⁺ : B⁺} {x₁ : R⁺ (GL0.At.hw⁺ k Γ₁ σ p b₁ w₁) ≡ lw⁺} (ox₁ : IsOs x₁) {x₀ : R (GL0.At.hw⁺ k Γ σ p b₀ w₀) ≡ pr lw⁺} (ox₀ : IsOs x₀)
          (LO : (h : GL0.At.H⁺ k Γ₁ σ p) → IsOs (snd (snd (fst h))) → IsOs (fst (snd (snd h))) → IsOs (snd (snd (snd h))) → IsOs (Lπ h))
          {sb : fst b₁ ≡ b₀} {sf : fst (fst (fst w₁)) ≡ fst (fst w₀)} {sg : fst (fst (fst (snd w₁))) ≡ fst (fst (snd w₀))}
          (ob : IsOs sb) (of : IsOs sf) (og : IsOs sg)
          (Wc₀ : isContr (W0.At.Wd' k Γ σ p b₀))
          (wS : tr (W0.At.Wd' k Γ σ p) sb (pW σ p b₁ w₁) ≡ w₀)
        → ap pr x₁
          ≡ (Lπ (GL0.At.hw⁺ k Γ₁ σ p b₁ w₁)
             ∙ ap R (chw⁺ σ p b₁ w₁ ∙ ap (hwΣ⁺ σ p) (Σ-path {B = W0.At.Wd' k Γ σ p} {u = fst b₁ , pW σ p b₁ w₁} {v = b₀ , w₀} sb wS)))
            ∙ x₀
  ξstep .id3 reflᵉ R⁺ R pr Lπ b₁ w₁ _ w₀ O₁ O₀ ox₁ {x₀} ox₀ LO (isos reflᶠ reflᶠ) of og Wc₀ wS =
      isos-eq (isos-ap pr ox₁) rhsO ∙ ap rhs (contr-paths Wc₀ (inn WS) wS)
    where
      WS : pW id3 reflᵉ b₁ w₁ ≡ᶠ w₀
      WS = Giv.pWᶠ b₁ w₁ O₁ w₀ O₀ (IsOs.oP of) (IsOs.oP og)

      stp : pW id3 reflᵉ b₁ w₁ ≡ w₀ → _≡_ {A = Σ (W0.At.Fb k Γ id3) (W0.At.Wd' k Γ id3 reflᵉ)} (fst b₁ , pW id3 reflᵉ b₁ w₁) (fst b₁ , w₀)
      stp q = Σ-path {B = W0.At.Wd' k Γ id3 reflᵉ} refl q

      stpO : IsOs (stp (inn WS))
      stpO = Σ-pathO {B = W0.At.Wd' k Γ id3 reflᵉ} WS

      rhs : pW id3 reflᵉ b₁ w₁ ≡ w₀ → pr (R⁺ (GL0.At.hw⁺ k Γ₁ id3 reflᵉ b₁ w₁)) ≡ _
      rhs q = (Lπ (GL0.At.hw⁺ k Γ₁ id3 reflᵉ b₁ w₁) ∙ ap R (chw⁺ id3 reflᵉ b₁ w₁ ∙ ap (hwΣ⁺ id3 reflᵉ) (stp q))) ∙ x₀

      rhsO : IsOs (rhs (inn WS))
      rhsO = isos-∙ (isos-∙ (LO _ (isos-∙ (isos-inn _) (isos-∙ (isos-ap (W0.At.v02 k Γ₁ id3) (oₛ O₁)) (isos-sym (isos-inn _))))
                                  (isos-∙ (isos-inn _) (isos-∙ (isos-ap (GL0.At.m2 k Γ₁ id3 reflᵉ) (o₁ O₁)) (isos-inn _)))
                                  (isos-∙ (isos-inn _) (isos-∙ (isos-ap (GL0.At.m3 k Γ₁ id3 reflᵉ) (o₂ O₁)) (isos-inn _))))
                            (isos-ap R (isos-∙ (Giv.chwO b₁ w₁ O₁) (isos-ap (hwΣ⁺ id3 reflᵉ) stpO)))) ox₀
