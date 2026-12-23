{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The points and labels of the simplicial model at a tetrahedron and its
-- faces, in the form that ContextTetrahedra asks for.
--
-- At a level K = suc k (k variable; the chain model of Setup.ChainsGeneric
-- has K = 4 + j), over any context tower Γ, any 3-face σ, and any four faces
-- δ of it (base, the two apex faces, the third face):
--
--   R1ChOf Γ       the chain's data: sections CS K Γ at σ and at the
--                  faces, and the restrictions res K Γ σ δ;
--   ExtOf Γ A      the fibres over a type A: DSk K Γ A at σ and at the
--                  faces, and dres K Γ A σ δ.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.ExtensionInterface where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; res ; DSk ; dres)
import Cayley.Comparison.Cube.ChainModels.ContextTetrahedra as KX0

------------------------------------------------------------------------
-- A chain's data at a model context, and its fibres.

module Probe (k : ℕᵉ) {d m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (δb δa δa' δy : Thᵉ (suc l) (suc m)) where

  R1ChOf : CTw (suc k) d → KX0.Ch
  R1ChOf Γ = KX0.mkCh (CS (suc k) Γ σ) (CS (suc k) Γ (σ ⊙ᵉ δb)) (CS (suc k) Γ (σ ⊙ᵉ δa))
                      (CS (suc k) Γ (σ ⊙ᵉ δa')) (CS (suc k) Γ (σ ⊙ᵉ δy))
                      (res (suc k) Γ σ δb) (res (suc k) Γ σ δa) (res (suc k) Γ σ δa') (res (suc k) Γ σ δy)

  ExtOf : (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) → KX0.Ext (R1ChOf Γ)
  ExtOf Γ A = KX0.mkExt (DSk (suc k) Γ A σ) (DSk (suc k) Γ A (σ ⊙ᵉ δb)) (DSk (suc k) Γ A (σ ⊙ᵉ δa))
                        (DSk (suc k) Γ A (σ ⊙ᵉ δa')) (DSk (suc k) Γ A (σ ⊙ᵉ δy))
                        (dres (suc k) Γ A σ δb) (dres (suc k) Γ A σ δa) (dres (suc k) Γ A σ δa') (dres (suc k) Γ A σ δy)
