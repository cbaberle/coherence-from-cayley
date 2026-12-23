{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the face {0,1,2} of any graph chain, the labels of a built closure at
-- the edge {0,1} are coercions of the naturality values.
--
-- The setup is Step06's (its closures XP and WP and the comparison rdIs), so
-- that the labels are about the same closure as there.  Chains 1 and 2 need
-- this edge, which their two apex faces share.
--
--   labe01     the three labels of XP's new component at the edge are
--              coercions of the naturality values there: Step02.prAll along
--              rdIs, Step03's gAllG, Step04's frLab across the bridge,
--              Step02.prAll along Readings.Step09's restriction, and
--              Step02.Fc.FL's face-closure labels.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step26 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; symᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e01)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Chains using (module Chn)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
import Cayley.Comparison.Model.FaceRestriction.Faces.Main012 as CEK
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step05 as K0
import Cayley.Comparison.Cube.Readings.Step09 as Ly0
import Cayley.Comparison.Cube.ContextWedges.Step02 as E1
import Cayley.Comparison.Cube.ContextWedges.Step03 as F0
import Cayley.Comparison.Cube.ContextWedges.Step04 as F1
import Cayley.Comparison.Cube.ContextWedges.Step06 as F2

module Fa (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  open K0.GI012 X c Hv mv lc lm cmp lcmp using (CxF ; tri)
  open F2.Fa X c Hv mv lc lm cmp lcmp using (B0 ; fromFLu)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    -- the face's setup: F2's
    open F2.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose using (G ; XP ; WP ; rdC ; rdIs)

    -- the edge e01: each label of the chain's restricted closure is a
    -- coercion of the NatTri value there
    labe01 : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → E1.To3 (fstᵉ (G Γ)) (fstᵉ (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e01) (LvlR.dec (sndᵉ (G Γ)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e01) (fst (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01))) (fst (snd (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01))) (snd y₁) (snd y₂) (snd y₁₂)
    labe01 Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      E1.c3 (E1.prAll (fstᵉ (G Γ)) (fstᵉ (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e01) {u = (rdC (Γ ▷ A) (σ₂ ⊙ᵉ e01) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01))}
                      {v = (LvlR.dec (sndᵉ (G Γ)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e01) (fst (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01)) , fst (snd (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01)))} (rdIs Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01))
     (E1.c3 (F0.FS.G.gAllG X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ s012 (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ JNᴹ (CEK.T.K4.At.eBC₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eAB₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eHac₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.emc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) Γ A (fst (fromFLu (Γ ▷ A) (σ₂ ⊙ᵉ e01) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01))) (snd (fromFLu (Γ ▷ A) (σ₂ ⊙ᵉ e01) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01))))
     (E1.c3 (F1.FB.frLab (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) tri Γ A (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e01))
     (E1.c3 (E1.prAll (FL2.cM (CxF Γ)) _ (σ₂ ⊙ᵉ e01) (symᶠ (Ly0.Fc.AtB.res01N (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) _ _ (B0 Γ) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))
            (E1.Fc.FL.f01R (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) _ _ _ _ (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₁₃)))))
