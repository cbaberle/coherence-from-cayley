{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the third face of any graph chain, the canonical side over an extended
-- context is the pair of the one below and the cells read there.
--
-- This is Step10 at the data of the chain, in Step04's names.
--
-- At any context closure Z of Γ ▷ A (Zᴴ is Z moved to an outer-equal
-- context), the canonical side is the pair of the canonical side at fst Z,
-- the cells of Readings.Step18's bdyL at Z's level-2 part, and
-- Readings.Step18's rdG Γ A Z:
--
--   canExtᴴ   (canLowᶠ (Γ ▷ A) Z , canYᶠ (Γ ▷ A) Z)
--               ≡ (pack (canLowᶠ Γ (fst Z)) (cellB (bdyL Γ A (fst Z) l)) ,
--                  (canYᶠ Γ (fst Z) , rdG Γ A Z)).
--
-- It is Step10.G.canExt‴, whose data are left to unification, so that they
-- are Step04's own terms: spelling them out makes the check very slow.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step11 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.OuterTransport using ()
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit023 using (module C023)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.Readings.Step18 as TS2

open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.CoherenceState.Step10 as W0

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C023.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    -- the extended context kept abstract: Γ″ with an outer path to Γ ▷ A
    Zᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) → Γ'' ≡ᵉ (Γ ▷ A) → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ'') (s023 ⊙ᵉ σ₂) → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) (s023 ⊙ᵉ σ₂)
    Zᴴ Γ A Γ'' h Z = trᵉ (λ G → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ G) (s023 ⊙ᵉ σ₂)) h Z

    eᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) → Γ'' ≡ᵉ (Γ ▷ A) → TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ'' W0.≡¹ FL2._▷ˢ_ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A)
    eᴴ Γ A Γ'' h = W0.trans¹ (W0.ap¹ (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp) h) W0.refl¹

    eSᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) (h : Γ'' ≡ᵉ (Γ ▷ A)) (Z : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ'') (s023 ⊙ᵉ σ₂))
        → W0.tr¹ (λ G → CS ₑ3 (FL2.cM G) σ₂) (eᴴ Γ A Γ'' h) (TS2.FY.AtN.rdW X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ'' Z) ≡ᶠ TS2.FY.AtN.rdW X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) (Zᴴ Γ A Γ'' h Z)
    eSᴴ Γ A .(Γ ▷ A) reflᵉ Z = reflᶠ

    canExtᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) (h : Γ'' ≡ᵉ (Γ ▷ A)) (Z : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ'') (s023 ⊙ᵉ σ₂))
            → _≡_ {A = Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ'')) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ''))}
                  (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ'' Z , TT1.FY.AtN.canYᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ'' Z)
                  (W0.tr¹ (λ G → Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp G) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp G)) (W0.sym¹ (eᴴ Γ A Γ'' h))
                    (TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst (Zᴴ Γ A Γ'' h Z)))
                       (TT1.FY.G.cellB X c Hv mv lc lm cmp lcmp {A = TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A} (TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (fst (Zᴴ Γ A Γ'' h Z)) (fst (fst (snd (Zᴴ Γ A Γ'' h Z))))))
                    , (TT1.FY.AtN.canYᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst (Zᴴ Γ A Γ'' h Z)) , TS2.FY.AtN.rdG X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Zᴴ Γ A Γ'' h Z))))
    canExtᴴ Γ A Γ'' h Z =
      W0.≡ᶠ→≡ (W0.G.canExt‴ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) {A = TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A} (C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ) (C6T.flT₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) A) (C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ'') (eᴴ Γ A Γ'' h)
                 (TS2.FY.AtN.rdW X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ'' Z) (TS2.FY.AtN.rdW X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) (Zᴴ Γ A Γ'' h Z)) (eSᴴ Γ A Γ'' h Z) (TS2.FY.AtN.fibW X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Zᴴ Γ A Γ'' h Z))
                 (TS2.FY.AtN.toFL₂ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) (TS2.FY.AtN.m2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) (((LvlR.dec (sndᵉ (fstᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ))) (s023 ⊙ᵉ σ₂)) ((LvlR.dec (sndᵉ (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ)) (s023 ⊙ᵉ σ₂)) (fst (Zᴴ Γ A Γ'' h Z)))) , fst (fst (snd (Zᴴ Γ A Γ'' h Z))))))
                 (TS2.FY.AtN.Pc X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (fst (Zᴴ Γ A Γ'' h Z)) (fst (fst (snd (Zᴴ Γ A Γ'' h Z))))) (TS2.FY.AtN.P X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Zᴴ Γ A Γ'' h Z)))
