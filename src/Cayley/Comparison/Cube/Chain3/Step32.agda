{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the face {0,1,3} of a graph chain, the new part of each edge's reading,
-- one level up, is the model's own label of the edge.
--
-- The statement is up to a coercion between two spellings of the label's
-- type.
--
--   imβ        ιC⁻ in Horns.Step02's name and in Chain3.Step30's;
--   zM, pM     the restriction of a chain closure to an edge: its K = 3
--              image, and its agreement with the level-2 image
--              Chain3.Step30.uM, stated at a VARIABLE context: at Γ ▷ A the
--              comparison of the two names runs out of 20 GB;
--   uMfst      uM's level step (reflᶠ, at a variable context and edge);
--   lvυ        a relation at HG's values of uM is one at their first
--              components one level up;
--   ψυlab0, ψυlab1, ψυlabE   each new component of HG's values of uM one
--              level up is a coercion of the edge closure's K = 3 label
--              there (types inferred, as in Horns.Step04).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step32 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e01 ; e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (cmS ; module LvlM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table013 using (s013 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit013 using (module C013)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
import Cayley.Comparison.Model.FaceRestriction.Faces.Main013 as CEK
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
open import Cayley.Comparison.Model.Reindexing using (c-∘)
import Cayley.Comparison.Cube.ContextWedges.Step01 as E0
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step02 as G1g
import Cayley.Comparison.Cube.Chain3.Step30 as Q1
import Cayley.Comparison.Cube.Chain3.Step31 as Q2
open Syntax using (Con ; Ty ; _▷_)

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module L = Q2.Lb (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C013.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C013.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module N1 = Q1.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module Gi = G1g.FSi.Gi X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ s013 (C013.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C013.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C013.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C013.eOc X c cmp Hv mv S Sm Tl Tlm Hi₀) (C013.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ JNᴹ (CEK.T.K4.At.eBC₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eAB₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eHac₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.emc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose)

    -- ιC⁻ in Horns.Step02's name and in Chain3.Step30's, at a variable context
    opaque
      unfolding G1g.GLi.ιGi
      imβ : (θ : Thᵉ ₑ2 ₑ3) (Γ : Con) (v : CS ₑ2 (fstᵉ (fstᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ θ))
          → cmS ₑ2 (fstᵉ (N1.ιm Γ)) θ v ≡ᶠ cmS ₑ2 (fstᵉ (Gi.ιGi Γ)) θ v
      imβ θ Γ v = reflᶠ

    -- the level-2 part of the restriction to an edge, at a variable context
    zM : (θ : Thᵉ ₑ2 ₑ3) (Γ : Con) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ θ)) → CS N3 (L.MC Γ) θ
    zM θ Γ w = cmS N3 (Gi.ιGi Γ) θ (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ θ) w)
    pM : (θ : Thᵉ ₑ2 ₑ3) (Γ : Con) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ θ)) → Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose θ Γ w ≡ᶠ LvlR.dec (sndᵉ (L.MC Γ)) θ (zM θ Γ w)
    pM θ Γ w = imβ θ Γ (N1.dd Γ θ w) ∙ᶠ symᶠ (LvlM.mS-dec (sndᵉ (Gi.ιGi Γ)) θ (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ θ) w))
    -- its level step
    uMfst : (θ : Thᵉ ₑ2 ₑ3) (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ θ)) → fst (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose θ (Γ ▷ A) w) ≡ᶠ Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose θ Γ (fst w)
    uMfst θ Γ A w = reflᶠ

    -- at {0,1}
    lv01 : (Γ : Con) (A : Ty Γ) (T : (z : FL2.c₁ (L.Cxg Γ)) (z' : FL2.c₂ (L.Cxg Γ)) → FL2.c₁₂ (L.Cxg Γ) z z' → SSet₁)
           (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01)) {w₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01)} → fst w ≡ᶠ w₀
         → T (L.HG.a0 {L.Cxg Γ} (L.Cg Γ) (L.ψB01 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ w₀))) (L.HG.a1 {L.Cxg Γ} (L.Cg Γ) (L.ψB01 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ w₀))) (L.HG.eA {L.Cxg Γ} (L.Cg Γ) (L.ψB01 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ w₀)))
         → T (fst (L.HG.a0 {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB01 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w)))) (fst (L.HG.a1 {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB01 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w)))) (fst (L.HG.eA {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB01 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w))))
    lv01 Γ A T w q r =
      G0g.mvR T (L.pv010 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w)) (L.pv011 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w)) (L.pv01e Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w))
              (G0g.tr1 (λ d → T (L.HG.a0 {L.Cxg Γ} (L.Cg Γ) (L.ψB01 Γ d)) (L.HG.a1 {L.Cxg Γ} (L.Cg Γ) (L.ψB01 Γ d)) (L.HG.eA {L.Cxg Γ} (L.Cg Γ) (L.ψB01 Γ d))) (uMfst e01 Γ A w ∙ᶠ apᶠ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ) q) r)
    ψ01lab0 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01)) → _
    ψ01lab0 Γ A w =
      c-∘ (E0.lV0 (Gi.invLab Γ A {e01} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01) w)))
          (L.lb010 Γ A (zM e01 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w) (pM e01 (Γ ▷ A) w))
    ψ01lab1 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01)) → _
    ψ01lab1 Γ A w =
      c-∘ (E0.lV1 (Gi.invLab Γ A {e01} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01) w)))
          (L.lb011 Γ A (zM e01 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w) (pM e01 (Γ ▷ A) w))
    ψ01labE : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01)) → _
    ψ01labE Γ A w =
      c-∘ (E0.lE (Gi.invLab Γ A {e01} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01) w)))
          (L.lb01E Γ A (zM e01 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) w) (pM e01 (Γ ▷ A) w))

    -- at {0,3}
    lv02 : (Γ : Con) (A : Ty Γ) (T : (z : FL2.c₁ (L.Cxg Γ)) (z' : FL2.c₃ (L.Cxg Γ)) → FL2.c₁₃ (L.Cxg Γ) z z' → SSet₁)
           (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02)) {w₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02)} → fst w ≡ᶠ w₀
         → T (L.HG.b0 {L.Cxg Γ} (L.Cg Γ) (L.ψB02 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ w₀))) (L.HG.b1 {L.Cxg Γ} (L.Cg Γ) (L.ψB02 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ w₀))) (L.HG.eB {L.Cxg Γ} (L.Cg Γ) (L.ψB02 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ w₀)))
         → T (fst (L.HG.b0 {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB02 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w)))) (fst (L.HG.b1 {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB02 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w)))) (fst (L.HG.eB {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB02 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w))))
    lv02 Γ A T w q r =
      G0g.mvR T (L.pv020 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w)) (L.pv021 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w)) (L.pv02e Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w))
              (G0g.tr1 (λ d → T (L.HG.b0 {L.Cxg Γ} (L.Cg Γ) (L.ψB02 Γ d)) (L.HG.b1 {L.Cxg Γ} (L.Cg Γ) (L.ψB02 Γ d)) (L.HG.eB {L.Cxg Γ} (L.Cg Γ) (L.ψB02 Γ d))) (uMfst e02 Γ A w ∙ᶠ apᶠ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ) q) r)
    ψ02lab0 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02)) → _
    ψ02lab0 Γ A w =
      c-∘ (E0.lV0 (Gi.invLab Γ A {e02} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02) w)))
          (L.lb020 Γ A (zM e02 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w) (pM e02 (Γ ▷ A) w))
    ψ02lab1 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02)) → _
    ψ02lab1 Γ A w =
      c-∘ (E0.lV1 (Gi.invLab Γ A {e02} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02) w)))
          (L.lb021 Γ A (zM e02 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w) (pM e02 (Γ ▷ A) w))
    ψ02labE : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02)) → _
    ψ02labE Γ A w =
      c-∘ (E0.lE (Gi.invLab Γ A {e02} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02) w)))
          (L.lb02E Γ A (zM e02 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) w) (pM e02 (Γ ▷ A) w))

    -- at {1,3}
    lv12 : (Γ : Con) (A : Ty Γ) (T : (z : FL2.c₂ (L.Cxg Γ)) (z' : FL2.c₃ (L.Cxg Γ)) → FL2.c₂₃ (L.Cxg Γ) z z' → SSet₁)
           (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12)) {w₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12)} → fst w ≡ᶠ w₀
         → T (L.HG.c0 {L.Cxg Γ} (L.Cg Γ) (L.ψB12 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ w₀))) (L.HG.c1 {L.Cxg Γ} (L.Cg Γ) (L.ψB12 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ w₀))) (L.HG.eC {L.Cxg Γ} (L.Cg Γ) (L.ψB12 Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ w₀)))
         → T (fst (L.HG.c0 {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB12 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w)))) (fst (L.HG.c1 {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB12 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w)))) (fst (L.HG.eC {L.Cxg (Γ ▷ A)} (L.Cg (Γ ▷ A)) (L.ψB12 (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w))))
    lv12 Γ A T w q r =
      G0g.mvR T (L.pv120 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w)) (L.pv121 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w)) (L.pv12e Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w))
              (G0g.tr1 (λ d → T (L.HG.c0 {L.Cxg Γ} (L.Cg Γ) (L.ψB12 Γ d)) (L.HG.c1 {L.Cxg Γ} (L.Cg Γ) (L.ψB12 Γ d)) (L.HG.eC {L.Cxg Γ} (L.Cg Γ) (L.ψB12 Γ d))) (uMfst e12 Γ A w ∙ᶠ apᶠ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ) q) r)
    ψ12lab0 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12)) → _
    ψ12lab0 Γ A w =
      c-∘ (E0.lV0 (Gi.invLab Γ A {e12} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12) w)))
          (L.lb120 Γ A (zM e12 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w) (pM e12 (Γ ▷ A) w))
    ψ12lab1 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12)) → _
    ψ12lab1 Γ A w =
      c-∘ (E0.lV1 (Gi.invLab Γ A {e12} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12) w)))
          (L.lb121 Γ A (zM e12 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w) (pM e12 (Γ ▷ A) w))
    ψ12labE : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12)) → _
    ψ12labE Γ A w =
      c-∘ (E0.lE (Gi.invLab Γ A {e12} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12) w)))
          (L.lb12E Γ A (zM e12 (Γ ▷ A) w) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) w) (pM e12 (Γ ▷ A) w))
