{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The triangle {1,2,3} in a chain of three maps, with its own model, and
-- the comparison of the points of a context, given that of the compositions.
--
-- The face's kit for FaceRestriction.Chains.Chn.K4.FaceS at τ := s123:
--
--   O′, H′   the d = 2 model Md at the chain's face data
--            (FaceRestriction.Step14.CH's names, applied by qualified name
--            only): Md's object tower in Lt's spelling (CH.O₂, the nerve of
--            Md's chain; = Md.O₃ on the nose) and Md.H₃w (CH.MH₃w);
--   mc′      Md's real composition section, Composition.Main.mc₂ at Md's
--            data (= TriangleComposition.Step05's compR's section on the
--            nose, realSec), with J := JNok;
--   eOc      FaceRestriction.Step14.CH.eO (FaceRestriction.Step13.rOc);
--   eHc      FaceRestriction.Step14.CH.rH-Md, restated once with
--            FaceRestriction.Step14's χ unfolded to CX.χ (eH₂), then at
--            FaceRestriction.OverModelData's EHTy.
--
-- The face's objects are taken in Lt's spelling because
-- FaceRestriction.Step14 states rH-Md so: with Md.O₃ instead, the hom
-- hypothesis did not check within 100 s; in Lt's spelling it checks in
-- 0.3 s.
--
-- At (over a K = 4 composition section mc₄ of the chain, any J, and the one
-- hypothesis emc with its conversions, at FaceRestriction.Step62's level-3
-- section mc₃ mc₄, which Faces.Main123 supplies) gives
--   locCS Γ σ : CS 3 ⟦Γ⟧F σ ≃ CS 4 ⟦Γ⟧₄ (s123 ⊙ σ).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Faces.Kit123 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw ; CS)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (rx)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step14 using (module CH)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)
open import Cayley.Comparison.Model.FaceRestriction.OverModelData using (EOTy ; EHTy)
open import Cayley.Comparison.Model.FaceRestriction.Chains using (TopLab ; module Chn)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)

module C123 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
           (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
           (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
           (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
           (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
           (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
           (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
           (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  open Syntax using (Con)

  O₄ : DTw N4 (εₜ N4 {ₑ3})
  O₄ = Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi

  H₃ : DTw N3 (Lt.ℍ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp N3)
  H₃ = Chn.H₃ X c cmp Hv mv S Sm Tl Tlm Hi

  -- The face model: FL₂'s Md at the chain's face data.
  O' : DTw N3 (εₜ N3 {ₑ2})
  O' = (CH.O₂ X c cmp Hv mv S Sm Tl Tlm Hi)

  H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O'))
  H' = (CH.MH₃w X c cmp Hv mv S Sm Tl Tlm Hi)

  mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H')
  mc' = C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)

  -- MODEL HYPOTHESIS eO, proved (FaceRestriction.Step13.rOc).
  eOc : EOTy s123 O₄ O'
  eOc = (CH.eO X c cmp Hv mv S Sm Tl Tlm Hi)

  module K4 (L₄ : TopLab (prod N4 (ext N4 (εₜ N4) O₄) (ext N4 (εₜ N4) O₄)) H₃) where

    H₄ : DTw N4 (prod N4 (ext N4 (εₜ N4) O₄) (ext N4 (εₜ N4) O₄))
    H₄ = Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄

    -- MODEL HYPOTHESIS eH, proved (FaceRestriction.Step14.CH.rH-Md).
    eH₂ : Cv N3 (CH.Q.ℍ₂ X c cmp Hv mv S Sm Tl Tlm Hi)
             (rx N3 (CX.χ s123 (CH.O X c cmp Hv mv S Sm Tl Tlm Hi) (CH.O₂ X c cmp Hv mv S Sm Tl Tlm Hi) (CH.eO X c cmp Hv mv S Sm Tl Tlm Hi))
                 (Restr.RτD₃ s123 (CH.L.ℍ X c cmp Hv mv S Sm Tl Tlm Hi N3) (CH.L.Lt1.Lt2.H3 X c cmp Hv mv S Sm Tl Tlm Hi Tl Tlm Hi)))
             (CH.MH₃w X c cmp Hv mv S Sm Tl Tlm Hi)
    eH₂ = CH.rH-Md X c cmp Hv mv S Sm Tl Tlm Hi

    eHc : EHTy s123 O₄ H₄ O' H' eOc
    eHc = eH₂

    module At (mc₄ : DSec N4 (CompM.G O₄ H₄) (CompM.Hac O₄ H₄)) (JNᴹ : IntM.JNTy O₄ H₄)
              -- MARKED MODEL HYPOTHESIS emc (FaceRestriction.Step54's, with
              -- its conversions), at the level-3 section
              -- FaceRestriction.Step62.mc₃ mc₄.
              (eBC₀ : CompG.HBC s123 (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc)
              (eAB₀ : CompG.HAB s123 (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc eBC₀)
              (eHac₀ : CompG.HHac s123 (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc eBC₀ eAB₀)
              (emc : CompG.HMc s123 (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc eBC₀ eAB₀ eHac₀) where

      -- The final theorem at the chain: for every context Γ of Syntax.Base and
      -- every 2-face σ of the face, the closures of FL₂'s model at the
      -- face are those of the chain's K = 4 tower at {1,2,3} ⊙ σ.
      locCS : (Γ : Con) (σ : Thᵉ N3 ₑ3)
            → CS N3 (IntM.Interp.⟦_⟧C {N3} {ₑ2} O' H' (CompM.FromSection.comp O' H' mc') (CompM.FromSection.compC O' H' mc')
                        (CompM.FromSection.compN O' H' mc') (JNok O' H') Γ) σ
              ≃ CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O₄ H₄ (CompM.FromSection.comp O₄ H₄ mc₄) (CompM.FromSection.compC O₄ H₄ mc₄)
                        (CompM.FromSection.compN O₄ H₄ mc₄) JNᴹ Γ) (s123 ⊙ᵉ σ)
      locCS = Chn.K4.FaceS.locCS X c cmp Hv mv S Sm Tl Tlm Hi L₄ s123 O' H' mc' eOc eHc mc₄ JNᴹ eBC₀ eAB₀ eHac₀ emc
