{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Over a chain of three maps, the composition of arrows at the faces of the
-- triangle {1,2,3} is that of the triangle's own model.
--
-- For any chain c of length 3 with any composite equation cmp, and any
-- letter data over it (FaceRestriction.Step14.CH's parameters), the d = 2
-- model Md at the face's own data (FaceRestriction.Step14.CH's MX, MHv, …;
-- Hi := ⊤):
--
--   hVm σ          the packed vertex data with the composition, by
--                  cases on σ and reflᶠ;
--   mv3-face σ     Md's level-1 former at σ is a coercion of the chain's
--                  at s123 ⊙ σ, at related arguments;
--   cmp3-face σ    the same at level 2 (edges), with
--                  FaceRestriction.Step14.CH.hE (reflᶠ except {1,3}: pkN-sc,
--                  J on cmp s123);
--   lcomp2-face σ  the same at level 3 (the triangle), with CH.hT.
-- FaceRestriction.Step09's relations at the face's packs; the statements are
-- inferred (FaceRestriction.Step09.SP's, with σ₁ := s123 ⊙ σ, σ₂ := σ).  Md
-- is applied by qualified name only.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step15 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (suc ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁')
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step14 using (module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step09 using (module SP)

module CS (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
          (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
          (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  -- The face's data as Md takes it (FaceRestriction.Step14.CH's, by qualified
  -- name).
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
                 MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤) (s123 ⊙ᵉ σ)
        ≡ᶠ SP.PkVm₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                    MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤) σ
  hVm (keep (skip (skip done))) = reflᶠ
  hVm (skip (keep (skip done))) = reflᶠ
  hVm (skip (skip (keep done))) = reflᶠ
  hVm (skip (skip (skip ())))

  mv3-face : (σ : Thᵉ ₑ1 (suc ₑ2)) → _
  mv3-face σ = SP.mv3-rel X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                          MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)
                          (s123 ⊙ᵉ σ) σ (hVm σ)

  cmp3-face : (σ : Thᵉ ₑ2 (suc ₑ2)) → _
  cmp3-face σ = SP.cmp3-rel X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                            MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)
                            (s123 ⊙ᵉ σ) σ (CH.hE X c cmp Hv mv S Sm Tl Tlm Hi σ)

  lcomp2-face : (σ : Thᵉ ₑ3 (suc ₑ2)) → _
  lcomp2-face σ = SP.lcomp2-rel X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                                MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)
                                (s123 ⊙ᵉ σ) σ (CH.hT X c cmp Hv mv S Sm Tl Tlm Hi σ)
