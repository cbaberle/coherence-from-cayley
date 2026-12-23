{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle {0,1,2} of a chain of three maps, the points of every
-- context are its points in the triangle's own model.
--
-- Over any length-3 chain with any letter data (FaceRestriction.Step14.CH's
-- telescope), any top label L₄, any K = 4 composition section mc₄ whose
-- level-3 truncation (FaceRestriction.Step62.mc₃) is the chain's level-3
-- composition section Composition.Main.mc₂ (nose, an outer path: reflᵉ at
-- the chains of Comparison.Cube, ChainModels.CompositionAtChain.nose and
-- CompositionAtCube.noseᵢ), and any J: FaceRestriction.Step68's conversions
-- (from the face's hom hypothesis) and Faces.Maps012.CE.emcC moved along
-- nose (Faces.Maps123.emcTr) are Faces.Kit012.C012.K4.At's eBC₀, eAB₀, eHac₀
-- and emc, and
--
--   locCS Γ σ : CS 3 ⟦Γ⟧Md σ ≃ CS 4 ⟦Γ⟧₄ (s012 ⊙ σ)
--
-- for every context Γ of Syntax.Base and every 2-face σ of the face: the
-- d = 2 model Md at the face data against the chain's K = 4 interpretation.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Faces.Main012 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (suc ; Thᵉ ; _⊙ᵉ_ ; _≡ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)
open import Cayley.Comparison.Model.FaceRestriction.Chains using (TopLab)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Step68 using (module CC)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Maps012 using (module CE)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Maps123 using (emcTr)

open Syntax using (Con)

module T (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
         (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
         (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
         (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
         (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
         (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
         (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
         (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  module K4 (L₄ : TopLab (prod N4 (ext N4 (εₜ N4) (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (ext N4 (εₜ N4) (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi))) (C012.H₃ X c cmp Hv mv S Sm Tl Tlm Hi)) where

    module At (mc₄ : DSec N4 (CompM.G (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (CompM.Hac (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)))
              (JNᴹ : IntM.JNTy (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄))
              -- the level-3 truncation of mc₄ is the chain's level-3 section
              (nose : (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi) where

      -- The conversions of FaceRestriction.Step54's emc
      -- (FaceRestriction.Step68, from the hom hypothesis C012.K4.eHc).
      eBC₀ : CompG.HBC s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi)
      eBC₀ = CC.eBC s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi L₄)

      eAB₀ : CompG.HAB s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi) eBC₀
      eAB₀ = CC.eAB s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi L₄)

      eHac₀ : CompG.HHac s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi) eBC₀ eAB₀
      eHac₀ = CC.eHac s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi L₄)

      -- The composition hypothesis, discharged.
      emc : CompG.HMc s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi) eBC₀ eAB₀ eHac₀
      emc = emcTr s012 (fstᵉ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)) (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi) nose (CE.emcC X c cmp Hv mv S Sm Tl Tlm Hi) eBC₀ eAB₀ eHac₀

      -- The final theorem at the chain: for every context Γ of Syntax.Base and
      -- every 2-face σ of the face, the closures of FL₂'s model at the
      -- face are those of the chain's K = 4 tower at {0,1,2} ⊙ σ.
      locCS : (Γ : Con) (σ : Thᵉ N3 ₑ3)
            → CS N3 (IntM.Interp.⟦_⟧C {N3} {ₑ2} (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (CompM.FromSection.comp (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi)) (CompM.FromSection.compC (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi))
                        (CompM.FromSection.compN (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi)) (JNok (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi)) Γ) σ
              ≃ CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) (CompM.FromSection.comp (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) (CompM.FromSection.compC (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                        (CompM.FromSection.compN (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) JNᴹ Γ) (s012 ⊙ᵉ σ)
      locCS = C012.K4.At.locCS X c cmp Hv mv S Sm Tl Tlm Hi L₄ mc₄ JNᴹ eBC₀ eAB₀ eHac₀ emc
