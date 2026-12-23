{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the face pattern of chains 1 and 2, two faces that agree at the edge
-- {0,1} or {1,3} over a context agree there over an extended context.
--
-- The third shared edge {1,2} is the same as chain 3's (Step10.step12).  The
-- edge {0,1} is shared by the two apex faces, and {1,3} by the second apex
-- face and the base.
--
--   step01   the edge {0,1}: the face 012's e01 against the face 013's
--            e01 (the same local edge of two faces);
--   step13   the edge {1,3}: the face 013's e12 against the face 123's
--            e02 (consecutive against composite);
--
-- each, over the level below (an outer path of the two faces' restricted
-- closures at Γ) and coercions of the two faces' naturality values at the
-- edge to common values: Step09.ext4, the base through the faces' XPfib, the
-- labels by the faces' label lemmas.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step28 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; _≡ᶠ_ ; symᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e01 ; e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (res)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Reindexing using (CoeOf)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table013 using (s013)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Chains using (module Chn)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step05 as K0
import Cayley.Comparison.Cube.ContextWedges.Step15 as M2
import Cayley.Comparison.Cube.Readings.Step13 as RD
import Cayley.Comparison.Cube.ContextWedges.Step06 as F2
import Cayley.Comparison.Cube.ContextWedges.Step08 as F4
import Cayley.Comparison.Cube.ContextWedges.Step09 as F5
import Cayley.Comparison.Cube.ContextWedges.Step25 as E2
import Cayley.Comparison.Cube.ContextWedges.Step26 as E3
import Cayley.Comparison.Cube.ContextWedges.Step27 as E4

module St (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module D = F2.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module DL = E3.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module B = E2.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module N = F4.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module NL = E4.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    -- the edge {0,1}: the face 012's e01 against the face 013's e01
    step01 : (Γ : Con) (A : Ty Γ)
             (y₁ : FL2.c₁ (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (y₂ : FL2.c₂ (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (y₃ : FL2.c₃ (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
             (z₁ : FL2.c₁ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (z₂ : FL2.c₂ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (z₃ : FL2.c₃ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)))
             (z₁₂ : FL2.c₁₂ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₁ z₂) (z₂₃ : FL2.c₂₃ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₂ z₃) (z₁₃ : FL2.c₁₃ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₁ z₃)
             (zᵀ : FL2.cT (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
           → res N4 (D.G Γ) (s012 ⊙ᵉ σ₂) e01 (K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
             ≡ᶠ res N4 (B.G Γ) (s013 ⊙ᵉ σ₂) e01 (M2.GI013.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ))
           → {W0 W1 WE : Set} {w0 : W0} {w1 : W1} {we : WE}
           → CoeOf (snd y₁) w0 → CoeOf (snd y₂) w1 → CoeOf (snd y₁₂) we
           → CoeOf (snd z₁) w0 → CoeOf (snd z₂) w1 → CoeOf (snd z₁₂) we
           → D.XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01 ≡ᶠ B.XP Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ e01
    step01 Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ IH c0 c1 ce c0' c1' ce' =
      F5.ext4 (D.G Γ) (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e01) (D.XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01) (B.XP Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ e01)
              (D.XPfib Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01 ∙ᶠ IH ∙ᶠ symᶠ (B.XPfib Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ e01))
              (F5.t3∘ (DL.labe01 Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) c0 c1 ce) (F5.t3∘ (B.labe01 Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ) c0' c1' ce')

    -- the edge {1,3}: the face 013's e12 against the face 123's e02
    step13 : (Γ : Con) (A : Ty Γ)
             (y₁ : FL2.c₁ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (y₂ : FL2.c₂ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (y₃ : FL2.c₃ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
             (z₁ : FL2.c₁ (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (z₂ : FL2.c₂ (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (z₃ : FL2.c₃ (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)))
             (z₁₂ : FL2.c₁₂ (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₁ z₂) (z₂₃ : FL2.c₂₃ (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₂ z₃) (z₁₃ : FL2.c₁₃ (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₁ z₃)
             (zᵀ : FL2.cT (GI.CxF X c Hv mv lc lm cmp lcmp (Γ ▷ A)) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
           → res N4 (B.G Γ) (s013 ⊙ᵉ σ₂) e12 (M2.GI013.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
             ≡ᶠ res N4 (N.G Γ) (s123 ⊙ᵉ σ₂) e02 (RD.GN.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ))
           → {W0 W1 WE : Set} {w0 : W0} {w1 : W1} {we : WE}
           → CoeOf (snd y₂) w0 → CoeOf (snd y₃) w1 → CoeOf (snd y₂₃) we
           → CoeOf (snd z₁) w0 → CoeOf (snd z₃) w1 → CoeOf (snd z₁₃) we
           → B.XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12 ≡ᶠ N.XP Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ e02
    step13 Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ IH c0 c1 ce c0' c1' ce' =
      F5.ext4 (B.G Γ) (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12) (B.XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12) (N.XP Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ e02)
              (B.XPfib Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12 ∙ᶠ IH ∙ᶠ symᶠ (N.XPfib Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ e02))
              (F5.t3∘ (B.labe12 Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) c0 c1 ce) (F5.t3∘ (NL.labe02 Γ A z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ) c0' c1' ce')
