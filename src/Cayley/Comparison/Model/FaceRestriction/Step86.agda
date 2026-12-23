{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two triangles of a chain read their shared edge alike: restriction of the
-- model to a face commutes with further restriction to an edge of that face.
--
-- Cube.ContextWedges uses this to compare the readings of two faces.
--
-- The setting is that of FaceRestriction.Step85.LocG: a face model F i, the
-- model G i of the whole simplex, four levels high, with its level drop D i,
-- and the comparison map ι i from F i into the restriction of G i along the
-- face τ.  Only this map is needed, not its inverse:
--
--   fwd     the map that carries a closure for F i to one for G i along τ
--           (Drop.up ∘ cmS ι);
--   edge    for every 2-face σ of the face model, every face υ of σ and
--           every closure s at σ, the comparison of the restriction of s
--           to υ is the lower part (three levels) of the restriction to
--           τ ⊙ σ ⊙ υ of fwd s, moved along ⊙ᵉ-assoc τ σ υ:
--             cmS ι (σ ⊙ υ) (res F σ υ s)
--               ≡ᶠ trᵉ (⊙ᵉ-assoc τ σ υ) (dec (res G (τ ⊙ σ) υ (fwd s)));
--           by cmS-res, then the restriction of the restricted
--           tower (FaceRestriction.Restriction.Restr's res', a transport
--           along ⊙ᵉ-assoc by
--           definition), dec-res and the drop's dn-up.
--
-- At the faces {0,1,2} and {0,1,3} of a chain (σ the closed triangle, υ its
-- edge (0,1)), both right-hand sides are restrictions of the one closure of
-- the tetrahedron, so the two readings of the shared edge can be compared.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step86 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᶠ_ ; symᶠ ; trᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; cmS-res)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step84 using (Drop)

module Edge {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) {I : SSet}
  (F : I → CTw N3 d') (G : I → CTw N4 d) (D : (i : I) → Drop (G i))
  (ι : (i : I) → CMap N3 (F i) (Restr.Rτ₃ τ (fstᵉ (G i)))) where

  -- the chain's closure at τ ⊙ σ (FaceRestriction.Step85.LocG.Loc.fwd's body)
  fwd : (i : I) (σ : Thᵉ N3 (suc d')) → CS N3 (F i) σ → CS N4 (G i) (τ ⊙ᵉ σ)
  fwd i σ s = Drop.up (D i) (τ ⊙ᵉ σ) (cmS N3 (ι i) σ s)

  -- the K = 3 part of the chain's restriction is the restriction of the
  -- comparison (dec-res, then the drop's dn-up)
  low : (i : I) (σ : Thᵉ N3 (suc d')) {l : ℕᵉ} (υ : Thᵉ (suc l) N3) (s : CS N3 (F i) σ)
      → LvlR.dec (sndᵉ (G i)) ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N4 (G i) (τ ⊙ᵉ σ) υ (fwd i σ s))
        ≡ᶠ res N3 (fstᵉ (G i)) (τ ⊙ᵉ σ) υ (cmS N3 (ι i) σ s)
  low i σ υ s =
    trᶠ (LvlR.dec-res (sndᵉ (G i)) (τ ⊙ᵉ σ) υ (fwd i σ s))
        (apᶠ (res N3 (fstᵉ (G i)) (τ ⊙ᵉ σ) υ) (Drop.dn-up (D i) (τ ⊙ᵉ σ) (cmS N3 (ι i) σ s)))

  edge : (i : I) (σ : Thᵉ N3 (suc d')) {l : ℕᵉ} (υ : Thᵉ (suc l) N3) (s : CS N3 (F i) σ)
       → cmS N3 (ι i) (σ ⊙ᵉ υ) (res N3 (F i) σ υ s)
         ≡ᶠ trᵉ (λ j → CS N3 (fstᵉ (G i)) j) (⊙ᵉ-assoc τ σ υ)
                (LvlR.dec (sndᵉ (G i)) ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N4 (G i) (τ ⊙ᵉ σ) υ (fwd i σ s)))
  edge i σ υ s =
    trᶠ (cmS-res N3 (ι i) σ υ s)
        (apᶠ (trᵉ (λ j → CS N3 (fstᵉ (G i)) j) (⊙ᵉ-assoc τ σ υ)) (symᶠ (low i σ υ s)))
