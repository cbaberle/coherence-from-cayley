{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two faces that agree at the edge {0,1} of the standard 3-face, in one
-- spelling of the context, agree there at any 3-face, in another spelling.
--
--   mvB       a closure at the face {0,1,3}, moved along σ ≡ᵉ id;
--   Mv.σ01    the agreement, moved along both paths, by matching them
--             (as Step13.Mv does for chain 3's edges).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step31 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; symᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
open import Cayley.Comparison.Cube.ContextWedges.Step13 using (N3 ; id3 ; _≡¹_ ; refl¹ ; tr¹ ; module At)

-- the readings' move along σ ≡ᵉ id at the face {0,1,3}
mvB : (k : ℕᵉ) (Γ : CTw (suc k) N3) {σ : Thᵉ N3 N3} → σ ≡ᵉ id3
    → CS (suc k) Γ (keep id3 ⊙ᵉ keep e02) → CS (suc k) Γ (keep σ ⊙ᵉ keep e02)
mvB k Γ p = trᵉ (λ s → CS (suc k) Γ (keep s ⊙ᵉ keep e02)) (symᵉ p)

-- the agreements, moved from one spelling Γ of the tower to another Γ′
module Mv (k : ℕᵉ) (Γ Γ' : CTw (suc k) N3) where

  open At k Γ' using (mvD)

  σ01 : (e : Γ ≡¹ Γ') (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep e01)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ keep e02))
      → res (suc k) Γ (keep id3 ⊙ᵉ keep e01) e01 c ≡ᶠ res (suc k) Γ (keep id3 ⊙ᵉ keep e02) e01 c'
      → W0.At.a02 k Γ' σ (mvD p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e01)) e c))
        ≡ᶠ W0.At.g02 k Γ' σ (mvB k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e02)) e c'))
  σ01 refl¹ .id3 reflᵉ c c' H = H
