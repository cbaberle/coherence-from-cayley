{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Agreements at the edges {1,2} and {1,3} carry over to any 3-face, and a
-- wedge whose agreements come from outer paths is coherent at the vertex 1.
--
-- These are the last general facts that the wedges of chains 1 and 2 need
-- (Chain1.Wedge, Chain2.Wedge).
--
--   Mv2.σ12, σ13   the agreements at the base, moved from one spelling of
--                  the context to another, with separate moves along
--                  σ ≡ᵉ id3 at the apex face (p) and at the base (p′): the
--                  apex and base readings use separate definitions of that
--                  path;
--   V1.vtx1        the vertex-1 coherence of a wedge whose three
--                  agreements are IsO (Step30.At's π2), as Step13.At.vtx2.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step32 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
import Cayley.Comparison.Cube.ContextWedges.Step31 as E7
open import Cayley.Comparison.Cube.ContextWedges.Step13 using (N3 ; id3 ; δb3 ; _≡¹_ ; refl¹ ; tr¹ ; module At ;
                                          IsO ; isO-uniq ; isO-ap ; isO-∙ ; isO-inn ; isO-sym)

-- the agreements at the base, moved from one spelling Γ of the tower to
-- another Γ′, the apex reading along p and the base reading along p′
module Mv2 (k : ℕᵉ) (Γ Γ' : CTw (suc k) N3) where

  open At k Γ' using (mvD ; mvX)

  σ12 : (e : Γ ≡¹ Γ') (σ : Thᵉ N3 N3) (p p' : σ ≡ᵉ id3) (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep e01)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ δb3))
      → res (suc k) Γ (keep id3 ⊙ᵉ keep e01) (δ₀ (suc zero)) c ≡ᶠ res (suc k) Γ (keep id3 ⊙ᵉ δb3) e01 c'
      → U1.R1E.Edge.∂e k (keep σ) Γ' e01 reflᵉ (mvD p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e01)) e c))
        ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ' e01 reflᵉ (mvX p' (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ δb3)) e c'))
  σ12 refl¹ .id3 reflᵉ reflᵉ c c' H = H

  σ13 : (e : Γ ≡¹ Γ') (σ : Thᵉ N3 N3) (p p' : σ ≡ᵉ id3) (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep e02)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ δb3))
      → res (suc k) Γ (keep id3 ⊙ᵉ keep e02) (δ₀ (suc zero)) c ≡ᶠ res (suc k) Γ (keep id3 ⊙ᵉ δb3) e02 c'
      → U1.R1E.Edge.∂e k (keep σ) Γ' e02 reflᵉ (E7.mvB k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e02)) e c))
        ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ' e02 reflᵉ (mvX p' (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ δb3)) e c'))
  σ13 refl¹ .id3 reflᵉ reflᵉ c c' H = H

-- the vertex-1 coherence of a wedge whose agreements are IsO
module V1 (k : ℕᵉ) (Γ : CTw (suc k) N3) where

  open W0.At k Γ using (Fb ; Fa ; Fa' ; a02 ; g02 ; ve ; w12 ; w23 ; t12ᶠ ; t23ᶠ ; tbᶠ ; π2)

  vtx1 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : Fb σ)
         (f : Fa σ) {q₁ : U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b}
         (g : Fa' σ) {q₂ : U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ g ≡ U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b}
         {s : a02 σ f ≡ g02 σ g}
       → IsO q₁ → IsO q₂ → IsO s → ap (ve σ) s ≡ π2 σ p b f q₁ g q₂
  vtx1 σ p b f g o₁ o₂ o =
    isO-uniq (isO-ap (ve σ) o)
             (isO-∙ (isO-inn (t12ᶠ σ p f)) (isO-∙ (isO-ap (w12 σ) o₁) (isO-∙ (isO-inn (tbᶠ σ p b))
               (isO-∙ (isO-sym (isO-ap (w23 σ) o₂)) (isO-sym (isO-inn (t23ᶠ σ p g)))))))
