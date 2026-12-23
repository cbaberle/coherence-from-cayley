{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle {0,1,2} of a chain of three maps, the restricted
-- composition of arrows is that of the triangle's own model.
--
--   CS.hVm σ          the packed vertex data with the composition, by
--                     cases on σ and reflᶠ;
--   CS.mv3-face σ     Md's level-1 former at σ is a coercion of the
--                     chain's at s012 ⊙ σ, at related arguments;
--   CS.cmp3-face σ    the same at level 2, with Faces.Table012.CH.hE
--                     (reflᶠ except the face's long edge: pkN-sc along
--                     cmp s012);
--   CS.lcomp2-face σ  the same at level 3, with CH.hT;
--   CE.emcC           FaceRestriction.Step61's emc at the chain's formers,
--                     for any eBC₀, eAB₀, eHac₀:
--                       CompG.HMc s012 O H (C3S.mc₂ chain) O′ H′
--                       (C3S.mc₂ Md) eO ….
--
-- The chain is any one of length 3, with any letter data; Md is applied by
-- qualified name only.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Faces.Maps012 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (zero ; suc ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve ; ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.Letters.Composition.Section using (module LtC)
open import Cayley.Comparison.Model.Letters.Composition.Step05 using (module C3)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012 ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step09 using (module SP)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)
open import Cayley.Comparison.Model.FaceRestriction.Step61 using (module EM)

module CS (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
          (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
          (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  -- The face's data as Md takes it (Faces.Table012.CH's, by qualified name).
  MX = CH.MX X c cmp Hv mv S Sm Tl Tlm Hi
  Mch = CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi
  MHv = CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi
  Mmv = CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi
  MSe = CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi
  MSme = CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi
  Mcmp = CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi
  MTle = CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi
  MTlme = CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi

  hVm : (σ : Thᵉ ₑ1 (suc ₑ2))
      → SP.PkVm₁ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                 MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤) (s012 ⊙ᵉ σ)
        ≡ᶠ SP.PkVm₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                    MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤) σ
  hVm (keep (skip (skip done))) = reflᶠ
  hVm (skip (keep (skip done))) = reflᶠ
  hVm (skip (skip (keep done))) = reflᶠ
  hVm (skip (skip (skip ())))

  mv3-face : (σ : Thᵉ ₑ1 (suc ₑ2)) → _
  mv3-face σ = SP.mv3-rel X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                          MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)
                          (s012 ⊙ᵉ σ) σ (hVm σ)

  cmp3-face : (σ : Thᵉ ₑ2 (suc ₑ2)) → _
  cmp3-face σ = SP.cmp3-rel X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                          MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)
                            (s012 ⊙ᵉ σ) σ (CH.hE X c cmp Hv mv S Sm Tl Tlm Hi σ)

  lcomp2-face : (σ : Thᵉ ₑ3 (suc ₑ2)) → _
  lcomp2-face σ = SP.lcomp2-rel X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                          MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)
                                (s012 ⊙ᵉ σ) σ (CH.hT X c cmp Hv mv S Sm Tl Tlm Hi σ)

module CE (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
          (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
          (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  eO = CH.eO X c cmp Hv mv S Sm Tl Tlm Hi

  emcC : (eBC₀ : CompG.HBC s012 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO)
         (eAB₀ : CompG.HAB s012 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO eBC₀)
         (eHac₀ : CompG.HHac s012 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO eBC₀ eAB₀)
       → CompG.HMc s012 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) (C3S.mc₂ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) eO eBC₀ eAB₀ eHac₀
  emcC = EM.emc s012 (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (Nerve.O (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤) (suc (suc (suc zero)))) eO (LtC.mv3 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (LtC.cmp3 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (C3.lcomp2 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (C3S.tr2ᵒ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) (LtC.mv3 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) (LtC.cmp3 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) (C3.lcomp2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤)) (C3S.tr2ᵒ (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (g ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (gc ₑ2 (CH.MX X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mch X c cmp Hv mv S Sm Tl Tlm Hi)) (CH.MHv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mmv X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSe X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MSme X c cmp Hv mv S Sm Tl Tlm Hi) (CH.Mcmp X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTle X c cmp Hv mv S Sm Tl Tlm Hi) (CH.MTlme X c cmp Hv mv S Sm Tl Tlm Hi) (λ _ _ _ _ _ _ → ⊤))
           (λ σ → CS.lcomp2-face X c cmp Hv mv S Sm Tl Tlm Hi σ) (λ σ → CS.cmp3-face X c cmp Hv mv S Sm Tl Tlm Hi σ) (λ σ → CS.mv3-face X c cmp Hv mv S Sm Tl Tlm Hi σ)
