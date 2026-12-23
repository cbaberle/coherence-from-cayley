{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the faces {1,2,3}, {0,2,3}, and {0,1,2}, the closure built over an
-- extended context projects to the closure built over the context.
--
-- With Step12, this gives the level steps of the readings at these faces.
--
--   F123.ptfib   Readings.Step13.GN.AtN.ptN,
--   F023.ptfib   Readings.Step05.GI3.AtN.ptN,
--   F012.ptfib   ContextWedges.Step05.GI012.AtN.ptN:
--     fst (ptN (Γ ▷ A) y₁ … yᵀ) ≡ ptN Γ (fst y₁) … (fst yᵀ),
--
-- by refl once locN is unfolded: the builder's output at Γ ▷ A is a pair
-- over its output at Γ (Readings.Step01.b▷), and so is the image under the
-- restriction to the face.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step14 where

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
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit123 using (module C123)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit023 using (module C023)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
import Cayley.Comparison.Cube.Readings.Step13 as Rd3
import Cayley.Comparison.Cube.Readings.Step05 as FY1
import Cayley.Comparison.Cube.ContextWedges.Step05 as K0

module F123 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C123.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C123.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    opaque
      unfolding Rd3.GN.AtN.locN

      ptfib : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
              (yᵀ : FL2.cT (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
            → fst (Rd3.GN.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
              ≡ Rd3.GN.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
      ptfib Γ A yᵀ = refl

module F023 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C023.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    opaque
      unfolding FY1.GI3.AtN.locN

      ptfib : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
              (yᵀ : FL2.cT (FY1.GI3.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
            → fst (FY1.GI3.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
              ≡ FY1.GI3.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
      ptfib Γ A yᵀ = refl

module F012 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    opaque
      unfolding K0.GI012.AtN.locN

      ptfib : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
              (yᵀ : FL2.cT (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
            → fst (K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
              ≡ K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
      ptfib Γ A yᵀ = refl
