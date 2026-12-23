{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle {1,2,3} of a chain of three maps, the restricted
-- composition of arrows is that of the triangle's own model.
--
-- For any chain c of length 3 with any composite equation cmp and any
-- letter data over it (FaceRestriction.Step14.CH's parameters), at the
-- original section mc := Composition.Main.C3S.mc₂ at the chain's data and
-- the face's mc′ := C3S.mc₂ at Md's data (TriangleComposition.Step05.compR's
-- section, Hi := ⊤), for any letter conversions eBC₀, eAB₀ and any eHac₀:
--
--   emcC : CompG.HMc s123 O H mc O′ H′ mc′ eO eBC₀ eAB₀ eHac₀
--
-- (O′, H′ Md's towers in Lt's spelling, eO FaceRestriction.Step14.CH.eO):
-- FaceRestriction.Step61's emc at the chain's formers (LtC.mv3, LtC.cmp3,
-- C3.lcomp2, C3S.tr2ᵒ), the former relations being
-- FaceRestriction.Step15.CS's mv3-face, cmp3-face and lcomp2-face.
--
--   emcTr   emc moved along an outer path of the original section
--           (reflᵉ), for instances whose section is C3S.mc₂ only up to
--           such a path (the cube's mc₃:
--           ChainModels.CompositionAtCube.noseᵢ, CompositionAtChain.nose).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Faces.Maps123 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve ; ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.Letters.Composition.Section using (module LtC)
open import Cayley.Comparison.Model.Letters.Composition.Step05 using (module C3)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step14 using (module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step15 using (module CS)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)
open import Cayley.Comparison.Model.FaceRestriction.Step61 using (module EM)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (rx)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)

-- emc along an outer path of the original section.
emcTr : {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
        (O : DTw N3 (ε N3 {d})) (H : DTw N3 (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)))
        {mc₁ mc₂ : DSec N3 (CompM.G O H) (CompM.Hac O H)}
        (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
        (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H'))
        (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O)))
      → mc₁ ≡ᵉ mc₂
      → ((eBC₀ : CompG.HBC τ O H mc₂ O' H' mc' eO) (eAB₀ : CompG.HAB τ O H mc₂ O' H' mc' eO eBC₀)
         (eHac₀ : CompG.HHac τ O H mc₂ O' H' mc' eO eBC₀ eAB₀) → CompG.HMc τ O H mc₂ O' H' mc' eO eBC₀ eAB₀ eHac₀)
      → (eBC₀ : CompG.HBC τ O H mc₁ O' H' mc' eO) (eAB₀ : CompG.HAB τ O H mc₁ O' H' mc' eO eBC₀)
        (eHac₀ : CompG.HHac τ O H mc₁ O' H' mc' eO eBC₀ eAB₀) → CompG.HMc τ O H mc₁ O' H' mc' eO eBC₀ eAB₀ eHac₀
emcTr τ O H O' H' mc' eO reflᵉ h = h

module CE (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
          (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
          (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  eO = CH.eO X c cmp Hv mv S Sm Tl Tlm Hi

  emcC : (eBC₀ : CompG.HBC s123 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO)
         (eAB₀ : CompG.HAB s123 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO eBC₀)
         (eHac₀ : CompG.HHac s123 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO eBC₀ eAB₀)
       → CompG.HMc s123 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO eBC₀ eAB₀ eHac₀
  emcC = EM.emc s123 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) eO (LtC.mv3 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (LtC.cmp3 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (C3.lcomp2 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (C3S.tr2ᵒ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (LtC.mv3 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) (LtC.cmp3 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) (C3.lcomp2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) (C3S.tr2ᵒ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤))
           (λ σ → CS.lcomp2-face X c cmp Hv mv S Sm Tl Tlm Hi σ) (λ σ → CS.cmp3-face X c cmp Hv mv S Sm Tl Tlm Hi σ) (λ σ → CS.mv3-face X c cmp Hv mv S Sm Tl Tlm Hi σ)
