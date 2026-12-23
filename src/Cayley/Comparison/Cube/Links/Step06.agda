{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At each of the four faces, the closure built over an extended context
-- projects to the one below by a path that comes from an outer path.
--
-- The projections are those of ContextWedges.Step14 and
-- ContextWedges.Step20.  With Step05, this makes the readings' level steps
-- unique, as the step of a given horn needs.
--
--   F123.isosPt, F023.isosPt, F012.isosPt, F013.isosPt
--       ptfib at the face is strongly IsO (ContextWedges.Step18.IsOs), by
--       unfolding it.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Links.Step06 where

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
import Cayley.Comparison.Cube.Readings.Step05 as FY1
import Cayley.Comparison.Cube.ContextWedges.Step05 as K0

import Cayley.Comparison.Cube.ContextWedges.Step14 as K2
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs ; isos-refl)
import Cayley.Comparison.Cube.ContextWedges.Step15 as M2
import Cayley.Comparison.Cube.ContextWedges.Step20 as B0
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit013 using (module C013)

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
      unfolding K2.F123.AtN.ptfib
      isosPt : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
              (yᵀ : FL2.cT (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
            → IsOs (K2.F123.AtN.ptfib X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A {y₁} {y₂} {y₃} {y₁₂} {y₂₃} {y₁₃} yᵀ)
      isosPt Γ A yᵀ = isos-refl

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
      unfolding K2.F023.AtN.ptfib
      isosPt : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
              (yᵀ : FL2.cT (FY1.GI3.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
            → IsOs (K2.F023.AtN.ptfib X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A {y₁} {y₂} {y₃} {y₁₂} {y₂₃} {y₁₃} yᵀ)
      isosPt Γ A yᵀ = isos-refl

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
      unfolding K2.F012.AtN.ptfib
      isosPt : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
              (yᵀ : FL2.cT (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
            → IsOs (K2.F012.AtN.ptfib X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A {y₁} {y₂} {y₃} {y₁₂} {y₂₃} {y₁₃} yᵀ)
      isosPt Γ A yᵀ = isos-refl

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
      unfolding B0.F013.AtN.ptfib
      isosPt : (Γ : Con) (A : Ty Γ) {y₁ : _} {y₂ : _} {y₃ : _} {y₁₂ : _} {y₂₃ : _} {y₁₃ : _}
               (yᵀ : FL2.cT (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
             → IsOs (B0.F013.AtN.ptfib X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A {y₁} {y₂} {y₃} {y₁₂} {y₂₃} {y₁₃} yᵀ)
      isosPt Γ A yᵀ = isos-refl
