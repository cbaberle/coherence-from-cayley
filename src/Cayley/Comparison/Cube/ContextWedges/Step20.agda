{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the face {0,1,3}, the closure built over an extended context projects
-- to the closure built over the context.
--
-- This is Step14's statement at the fourth face.
--
--   F013.ptfib   for Step15.GI013.AtN.ptN:
--                  fst (ptN (Γ ▷ A) y₁ … yᵀ) ≡ ptN Γ (fst y₁) … (fst yᵀ),
--                by refl once locN is unfolded;
--   tgtᴾ, srcᴾ   the target and source of a path, used to name the
--                fibredness of the readings.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step20 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _≡ᵉ_)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit013 using (module C013)
import Cayley.Comparison.Cube.ContextWedges.Step15 as M2
open import Cayley.Comparison.DependentSide.Tower using ()

-- the target and the source of a path (a leg's GCR package, a face's
-- canonical side), as Chain3.Step23's G2tgt and G2src, restated here
-- for the readings (ContextWedges.Step21, ContextWedges.Step22)
tgtᴾ : {A : Set₁} {x y : A} → x ≡ y → A
tgtᴾ {y = y} _ = y

srcᴾ : {A : Set₁} {x y : A} → x ≡ y → A
srcᴾ {x = x} _ = x

module F013 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C013.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C013.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    opaque
      unfolding M2.GI013.AtN.locN

      ptfib : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
              (yᵀ : FL2.cT (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
            → fst (M2.GI013.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
              ≡ M2.GI013.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
      ptfib Γ A yᵀ = refl
