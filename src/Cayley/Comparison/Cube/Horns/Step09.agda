{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edge {0,3} of any graph chain, the values read back one level up
-- lie over those below, with coercions of labels as new components.
--
-- This is Step03 and Step04 at this edge.
--
--   pv0, pv1, pve   the first components of HG's vertex and edge values
--                   (b0, b1, eB) of ψN02 one level up are the values at
--                   the level below (the edge value heterogeneously);
--   imβ             ιC⁻ in Horns.Step02's name and in Readings.Step18's
--                   (reflᶠ at a variable context, unfolding ιGi);
--   ψlab0, ψlab1, ψlabE   each new component of those values is a
--                   coercion of the edge closure's K = 3 label there
--                   (types inferred, as in Horns.Step04).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step09 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; _≡ᶠ_ ; reflᶠ ; symᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e02)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (c-∘ ; cmS ; LvlM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit023 using (module C023)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Model.FaceRestriction.Faces.Main023 as CEK
import Cayley.Comparison.Cube.ContextWedges.Step01 as E0
import Cayley.Comparison.Cube.Readings.Step18 as TS2
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Links.Step04 as LR1
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step02 as G1g
import Cayley.Comparison.Cube.Horns.Step06 as GF0

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  module F2 = FL2 (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)
  module R0 = LR0.L (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)
  module FR = GF0.FLR (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)

  CC : (Γ : Con) → _
  CC Γ = C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ

  TA : {Γ : Con} (A : Ty Γ) → _
  TA A = C6T.flT₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) A

  Cxf : Con → _
  Cxf Γ = TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module N1 = LR1.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module Gi = G1g.FSi.Gi X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ s023 (C023.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.eOc X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ JNᴹ (CEK.T.K4.At.eBC₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eAB₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eHac₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.emc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose)

    -- the edge reading's level compatibility: first components
    pv0 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02))
        → fst (R0.HG.b0 {Cxf (Γ ▷ A)} (CC (Γ ▷ A)) (N1.ψN02 (Γ ▷ A) w)) ≡ᶠ R0.HG.b0 {Cxf Γ} (CC Γ) (N1.ψN02 Γ (fst w))
    pv0 Γ A w = G0g.fstΣC (F2.E01.c0₁ (F2.c01 (CC Γ))) (F2.E01.t0₁ (F2.t01 (TA A))) (F2.E02.lb₁ (F2.π02 (Cxf (Γ ▷ A))) (fst (N1.ψN02 (Γ ▷ A) w)))

    pv1 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02))
        → fst (R0.HG.b1 {Cxf (Γ ▷ A)} (CC (Γ ▷ A)) (N1.ψN02 (Γ ▷ A) w)) ≡ᶠ R0.HG.b1 {Cxf Γ} (CC Γ) (N1.ψN02 Γ (fst w))
    pv1 Γ A w = G0g.fstΣC (F2.E12.c0₂ (F2.c12 (CC Γ))) (F2.E12.t0₂ (F2.t12 (TA A))) (F2.E02.lb₂ (F2.π02 (Cxf (Γ ▷ A))) (fst (N1.ψN02 (Γ ▷ A) w)))

    pve : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02))
        → fst (R0.HG.eB {Cxf (Γ ▷ A)} (CC (Γ ▷ A)) (N1.ψN02 (Γ ▷ A) w)) ≅ᶠ R0.HG.eB {Cxf Γ} (CC Γ) (N1.ψN02 Γ (fst w))
    pve Γ A w = G0g.fstΣC≅ _ _ (snd (N1.ψN02 (Γ ▷ A) w)) (R0.HG.PB {Cxf Γ} (CC Γ) (N1.ψN02 Γ (fst w)))

    -- ιC⁻ in Horns.Step02's name and in Readings.Step18's, at a variable context
    opaque
      unfolding G1g.GLi.ιGi
      imβ : (Γ : Con) (v : CS ₑ2 (fstᵉ (fstᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ))) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02))
          → cmS ₑ2 (fstᵉ (TS2.FY.AtN.ιm X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ)) e02 v ≡ᶠ cmS ₑ2 (fstᵉ (Gi.ιGi Γ)) e02 v
      imβ Γ v = reflᶠ

    -- the cell reading: each new component of the read values is a
    -- coercion of the edge closure's K = 3 label there (types inferred)

    ψlab0 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02)) → _
    ψlab0 Γ A w =
       c-∘ (E0.lV0 (Gi.invLab Γ A {e02} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) w)))
      (c-∘ (G0g.coeAp (λ V → fst (snd (fst (snd V)))) (symᶠ (LvlM.mS-dec (sndᵉ (Gi.ιGi (Γ ▷ A))) e02 (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) w))))
      (c-∘ (G0g.coeAp (λ V → fst (snd (fst (snd V)))) (imβ (Γ ▷ A) (N1.dd (Γ ▷ A) e02 w)))
           (FR.ψA02v0 Γ A (cmS ₑ2 (fstᵉ (TS2.FY.AtN.ιm X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A))) e02 (N1.dd (Γ ▷ A) e02 w)))))

    ψlab1 : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02)) → _
    ψlab1 Γ A w =
       c-∘ (E0.lV1 (Gi.invLab Γ A {e02} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) w)))
      (c-∘ (G0g.coeAp (λ V → fst (snd (snd (fst (snd V))))) (symᶠ (LvlM.mS-dec (sndᵉ (Gi.ιGi (Γ ▷ A))) e02 (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) w))))
      (c-∘ (G0g.coeAp (λ V → fst (snd (snd (fst (snd V))))) (imβ (Γ ▷ A) (N1.dd (Γ ▷ A) e02 w)))
           (FR.ψA02v1 Γ A (cmS ₑ2 (fstᵉ (TS2.FY.AtN.ιm X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A))) e02 (N1.dd (Γ ▷ A) e02 w)))))

    ψlabE : (Γ : Con) (A : Ty Γ) (w : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02)) → _
    ψlabE Γ A w =
       c-∘ (E0.lE (Gi.invLab Γ A {e02} (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) w)))
      (c-∘ (G0g.coeAp (λ V → fst (fst (snd (snd V)))) (symᶠ (LvlM.mS-dec (sndᵉ (Gi.ιGi (Γ ▷ A))) e02 (LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A))) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) w))))
      (c-∘ (G0g.coeAp (λ V → fst (fst (snd (snd V)))) (imβ (Γ ▷ A) (N1.dd (Γ ▷ A) e02 w)))
           (FR.ψA02e Γ A (cmS ₑ2 (fstᵉ (TS2.FY.AtN.ιm X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A))) e02 (N1.dd (Γ ▷ A) e02 w)))))
