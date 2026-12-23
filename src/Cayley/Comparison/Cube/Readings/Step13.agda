{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the face {1,2,3} of any graph chain, naturality data over the face give
-- a closure of the chain's own model there.
--
-- The one hypothesis is that the chain's composition section, truncated to
-- level 3, is the chain's level-3 section.  Step14 and Step15 apply the
-- result to chains 1 and 2.
--
-- At Step03.GI's telescope (any graph chain, with its own letter data), any
-- composition section mc₄ and J of the chain's model at level 4, and an
-- outer path nose (the truncation of mc₄ is the chain's level-3 section
-- Composition.Main.mc₂; at the cube's chains it is
-- ChainModels.CompositionAtCube.noseᵢ θ, on the nose):
--
--   locN       (opaque) Faces.Main123's locCS: a closure of the face's
--              model is one of the chain's model at that face;
--   ptN        the section builder: Step11.GB.ptF (naturality data of the
--              face to a closure of the face's model) followed by locN.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step13 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit123 using (module C123)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
import Cayley.Comparison.Model.FaceRestriction.Faces.Main123 as CEK
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
open import Cayley.Comparison.Cube.Readings.Step11 using (module GB)

module GN (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄ ; CxF)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C123.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    opaque
      locN : (Γ : Con) (σ : Thᵉ N3 ₑ3) → CS N3 (IntM.Interp.⟦_⟧C {N3} {ₑ2} (C123.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CompM.FromSection.comp (C123.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CompM.FromSection.compC (C123.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CompM.FromSection.compN (C123.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀)) (JNok (C123.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.H' X c cmp Hv mv S Sm Tl Tlm Hi₀)) Γ) σ ≃ CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s123 ⊙ᵉ σ)
      locN = CEK.T.K4.At.locCS X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose

    ptN : (Γ : Con) (γ₁ : FL2.c₁ (CxF Γ)) (γ₂ : FL2.c₂ (CxF Γ)) (γ₃ : FL2.c₃ (CxF Γ))
          (γ₁₂ : FL2.c₁₂ (CxF Γ) γ₁ γ₂) (γ₂₃ : FL2.c₂₃ (CxF Γ) γ₂ γ₃) (γ₁₃ : FL2.c₁₃ (CxF Γ) γ₁ γ₃)
          (γᵀ : FL2.cT (CxF Γ) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
        → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s123 ⊙ᵉ σ₂)
    ptN Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ = fst (locN Γ σ₂) (GB.ptF X c Hv mv lc lm cmp lcmp Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)
