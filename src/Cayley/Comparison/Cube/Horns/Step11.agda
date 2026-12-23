{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Horns extended by the edge {2,3}, for chains 1 and 2: third faces and
-- wedges have them, and those of a tetrahedron agree.
--
-- The horn of ContextWedges.Step30 has only the edges {0,2} and {0,3}.  With
-- the edge {2,3} it holds all the lower data of a third face, so that a path
-- between extended horns, read back, is the middle piece of κ.
--
-- At any context of the model (ContextWedges.Step30.At's frame):
--
--   E23, VA, VB   the edge {2,3} (the base's local {1,2}), and the
--               vertices 2 and 3 (through {0,2}, {0,3});
--   xa … xd     their readings off the three edges; m2, m3 off the apex
--               faces' base edges; y23, b23 the edge {2,3} of a third
--               face and of a base;
--   z23ᶠ … γ3ᶠ   the squares, outer (res-⊙ at the identity 3-face; σ is a
--               variable, every square by matching p : σ ≡ᵉ id3);
--   H⁺          H with the edge {2,3} and the vertex-2 and vertex-3
--               agreements;
--   hy⁺, hw⁺    the extended horns of a third face and of a wedge over a
--               base (the wedge's fibre paths q₁, q₂ enter at the
--               vertices 2 and 3);
--   HY⁺ᶠ, hywz⁺   the tetrahedron's extended horn path, which comes from an
--               outer path;
--   mvF, mvH    third faces and extended horns moved to σ = id3, and
--               mvH-hy: hy⁺ commutes with the moves (outer);
--   Ext.third⁺  ContextWedges.Step17.Core's third face at hy⁺, hw⁺: the same
--               face as at hy′, hw′ (third⁺-fst, refl), its horn path
--               projecting to theirs (third⁺-π);
--   Two.pH⁺     the projection of extended horns one level down.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step11 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_ ; trᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; res ; res-⊙)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; inn)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3 ; δb3 ; v0)
import Cayley.Comparison.Cube.ContextWedges.Step17 as CW
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
import Cayley.Comparison.Cube.ContextWedges.Step33 as W1
import Cayley.Comparison.Model.Terms as Sig
open W0 using (v1)

pattern N3 = suc (suc (suc zero))

-- an outer path of extended horns: the horn, the third edge, and the two
-- vertex paths, all IsOs
h⁺pathᶠ : {H E V W : Set} (xa : H → V) (xc : E → V) (xb : H → W) (xd : E → W) {h h' : H} {e e' : E}
          {u : xa h ≡ xc e} {u' : xa h' ≡ xc e'} {t : xb h ≡ xd e} {t' : xb h' ≡ xd e'}
        → h ≡ᶠ h' → e ≡ᶠ e' → IsOs u → IsOs u' → IsOs t → IsOs t'
        → _≡ᶠ_ {A = Σ H (λ h → Σ E (λ e → Σ (xa h ≡ xc e) (λ _ → xb h ≡ xd e)))} (h , e , u , t) (h' , e' , u' , t')
h⁺pathᶠ xa xc xb xd {h} {_} {e} reflᶠ reflᶠ iu iu' it it' = go (isos-uniq iu iu') (isos-uniq it it')
  where
    go : {u u' : xa h ≡ xc e} {t t' : xb h ≡ xd e} → u ≡ᶠ u' → t ≡ᶠ t'
       → _≡ᶠ_ {A = Σ _ (λ h → Σ _ (λ e → Σ (xa h ≡ xc e) (λ _ → xb h ≡ xd e)))} (h , e , u , t) (h , e , u' , t')
    go reflᶠ reflᶠ = reflᶠ

module At (k : ℕᵉ) (Γ : CTw (suc k) N3) where

  E23 VA VB : Thᵉ N3 N3 → Set
  E23 σ = CS (suc k) Γ ((keep σ ⊙ᵉ δb3) ⊙ᵉ e12)
  VA σ  = CS (suc k) Γ (((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v1)
  VB σ  = CS (suc k) Γ (((keep σ ⊙ᵉ keep e02) ⊙ᵉ e02) ⊙ᵉ v1)

  -- the edge {2,3} of a third face and of a base
  y23 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → W0.At.Fy k Γ σ → E23 σ
  y23 .id3 reflᵉ y = res (suc k) Γ (keep id3 ⊙ᵉ keep e12) e12 y

  b23 : (σ : Thᵉ N3 N3) → W0.At.Fb k Γ σ → E23 σ
  b23 σ = res (suc k) Γ (keep σ ⊙ᵉ δb3) e12

  -- the vertices 2 and 3
  xa : (σ : Thᵉ N3 N3) → W0.At.E01 k Γ σ → VA σ
  xa σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02) v1

  xb : (σ : Thᵉ N3 N3) → W0.At.E03 k Γ σ → VB σ
  xb σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e02) ⊙ᵉ e02) v1

  xc : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → E23 σ → VA σ
  xc .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ δb3) ⊙ᵉ e12) v0 e

  xd : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → E23 σ → VB σ
  xd .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ δb3) ⊙ᵉ e12) v1 e

  -- through the apex faces' base edges {1,2}, {1,3}
  m2 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → U1.R1E.Edge.Ed k (keep σ) Γ e01 reflᵉ → VA σ
  m2 .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v1 e

  m3 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → U1.R1E.Edge.Ed k (keep σ) Γ e02 reflᵉ → VB σ
  m3 .id3 reflᵉ e = res (suc k) Γ ((keep id3 ⊙ᵉ keep e02) ⊙ᵉ δ₀ (suc zero)) v1 e

  ----------------------------------------------------------------------
  -- The outer squares.

  z23ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : W0.At.Z k Γ σ) → y23 σ p (W0.At.ry k Γ σ z) ≡ᶠ b23 σ (W0.At.ZEf k Γ σ z)
  z23ᶠ .id3 reflᵉ z = symᶠ (res-⊙ (suc k) Γ (keep id3) (keep e12) e12 z) ∙ᶠ res-⊙ (suc k) Γ (keep id3) δb3 e12 z

  α2ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : W0.At.Fa k Γ σ)
      → xa σ (W0.At.a01 k Γ σ f) ≡ᶠ m2 σ p (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f)
  α2ᶠ .id3 reflᵉ f =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e02 v1 f) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) (δ₀ (suc zero)) v1 f

  α3ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : W0.At.Fa' k Γ σ)
      → xb σ (W0.At.g03 k Γ σ g) ≡ᶠ m3 σ p (U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ g)
  α3ᶠ .id3 reflᵉ g =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) e02 v1 g) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e02) (δ₀ (suc zero)) v1 g

  β2ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : W0.At.Fb k Γ σ)
      → m2 σ p (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b) ≡ᶠ xc σ p (b23 σ b)
  β2ᶠ .id3 reflᵉ b = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e01 v1 b) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e12 v0 b

  β3ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : W0.At.Fb k Γ σ)
      → m3 σ p (U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b) ≡ᶠ xd σ p (b23 σ b)
  β3ᶠ .id3 reflᵉ b = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e02 v1 b) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e12 v1 b

  γ2ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : W0.At.Fy k Γ σ) → xa σ (W0.At.y01 k Γ σ y) ≡ᶠ xc σ p (y23 σ p y)
  γ2ᶠ .id3 reflᵉ y = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e01 v1 y) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e12 v0 y

  γ3ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : W0.At.Fy k Γ σ) → xb σ (W0.At.y03 k Γ σ y) ≡ᶠ xd σ p (y23 σ p y)
  γ3ᶠ .id3 reflᵉ y = symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e02 v1 y) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e12 v1 y

  ----------------------------------------------------------------------
  -- The extended horns.

  H⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → Set
  H⁺ σ p = Σ (W0.At.H k Γ σ) (λ h → Σ (E23 σ) (λ e → Σ (xa σ (fst h) ≡ xc σ p e) (λ _ → xb σ (fst (snd h)) ≡ xd σ p e)))

  hy⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → W0.At.Fy k Γ σ → H⁺ σ p
  hy⁺ σ p y = W0.At.hy' k Γ σ p y , y23 σ p y , inn (γ2ᶠ σ p y) , inn (γ3ᶠ σ p y)

  hw⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : W0.At.Fb k Γ σ) → W0.At.Wd' k Γ σ p b → H⁺ σ p
  hw⁺ σ p b w = W0.At.hw' k Γ σ p b w , b23 σ b
              , (inn (α2ᶠ σ p (fst (fst w))) ∙ ap (m2 σ p) (snd (fst w)) ∙ inn (β2ᶠ σ p b))
              , (inn (α3ᶠ σ p (fst (fst (snd w)))) ∙ ap (m3 σ p) (snd (fst (snd w))) ∙ inn (β3ᶠ σ p b))

  HY⁺ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : W0.At.Z k Γ σ)
       → hy⁺ σ p (W0.At.ry k Γ σ z) ≡ᶠ hw⁺ σ p (W0.At.ZEf k Γ σ z) (W0.At.wz' k Γ σ p z)
  HY⁺ᶠ σ p z =
    h⁺pathᶠ (λ h → xa σ (fst h)) (xc σ p) (λ h → xb σ (fst (snd h))) (xd σ p) (W0.At.HYᶠ k Γ σ p z) (z23ᶠ σ p z)
            (isos-inn _) (isos-∙ (isos-inn _) (isos-∙ (isos-ap (m2 σ p) (isos-inn _)) (isos-inn _)))
            (isos-inn _) (isos-∙ (isos-inn _) (isos-∙ (isos-ap (m3 σ p) (isos-inn _)) (isos-inn _)))

  hywz⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (z : W0.At.Z k Γ σ)
        → hy⁺ σ p (W0.At.ry k Γ σ z) ≡ hw⁺ σ p (W0.At.ZEf k Γ σ z) (W0.At.wz' k Γ σ p z)
  hywz⁺ σ p z = inn (HY⁺ᶠ σ p z)

  -- moves to the identity 3-face
  mvF : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → W0.At.Fy k Γ σ → W0.At.Fy k Γ id3
  mvF σ p = trᵉ (λ s → CS (suc k) Γ (keep s ⊙ᵉ keep e12)) p

  mvH : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → H⁺ σ p → H⁺ id3 reflᵉ
  mvH .id3 reflᵉ h = h

  mvH-hy : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (y : W0.At.Fy k Γ σ) → hy⁺ id3 reflᵉ (mvF σ p y) ≡ᶠ mvH σ p (hy⁺ σ p y)
  mvH-hy .id3 reflᵉ y = reflᶠ

  ----------------------------------------------------------------------
  -- The third face over a wedge, with its extended horn path.

  module Ext (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (ucZ : isEquiv (W0.At.ZEf k Γ σ))
             (Wc : (b : W0.At.Fb k Γ σ) → isContr (W0.At.Wd' k Γ σ p b)) where

    module C⁺ = CW.Core (W0.At.ZEf k Γ σ , ucZ) (W0.At.Wd' k Γ σ p) Wc (W0.At.wz' k Γ σ p) (W0.At.ry k Γ σ)
                        (hy⁺ σ p) (hw⁺ σ p) (hywz⁺ σ p)

    third⁺ : (b : W0.At.Fb k Γ σ) (w : W0.At.Wd' k Γ σ p b) → Σ (W0.At.Fy k Γ σ) (λ y → hy⁺ σ p y ≡ hw⁺ σ p b w)
    third⁺ = C⁺.third

------------------------------------------------------------------------
-- One level up: extended horns over an extended context tower project
-- (ContextWedges.Step33.Two.pH, and first components at the edge {2,3} and the
-- vertices 2 and 3).

module Two (k : ℕᵉ) (Γ : CTw (suc k) N3) (A : DTw (suc k) Γ) where

  pH⁺ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) → At.H⁺ k (Sig.ext (suc k) Γ A) σ p → At.H⁺ k Γ σ p
  pH⁺ .id3 reflᵉ (h , e , u , t) = W1.Two.pH k Γ A id3 reflᵉ h , fst e , ap fst u , ap fst t
