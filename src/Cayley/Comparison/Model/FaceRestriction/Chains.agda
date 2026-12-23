{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a triangle in a chain of three maps, the points of a context are its
-- points in the triangle's own model, given this for objects, arrows, and
-- composition.
--
-- The chain's model is over a tetrahedron and has four levels, the
-- triangle's has three.  FaceRestriction.Faces applies this at each of the
-- four triangles.
--
-- For any chain c of length 3 with any composite equation cmp and any
-- letter data (Hv, mv, S, Sm, Tl, Tlm, Hi: FaceRestriction.Step14.CH's
-- telescope), the original model is the simplicial model's interpretation at
-- d = 3 and K = 4:
--
--   O₄    the chain's nerve at K = 4 (Nerve.O; = Setup.ChainsGeneric.ChG.O);
--   H₄    Lt2's H3 with any top label L₄ (TopLab), so that both
--         Lt2's own H 4 (L₄ := Hi 0 H3) and Graphs.Main.GCR.HN 1 (L₄ :=
--         its LabN 0, over HN 0 = H3) are instances;
--   comp, compC, compN, JNᴹ   any interpretation parameters at O₄, H₄
--         (as ChainModels.Models takes them; the cube's are
--         ChainModels.Interpretations's).
--
-- The face's kit, at a closed 2-face τ: a d = 2, K = 3 model (O′, H′, a
-- composition section mc′, J := JNok) and the two proved model
-- hypotheses on objects and homs at it (eOc : EOTy, eHc : EHTy; at
-- {1,2,3} Faces.Kit123 supplies Triangle.Model's Md with
-- FaceRestriction.Step14's rOc, rH-Md).  The hypothesis on composition, emc
-- with its conversions eBC₀, eAB₀, eHac₀ (at FaceRestriction.Step54's
-- types), stays a parameter; Faces.Main012, Main013, Main023, and Main123
-- supply it.
--
--   ιC⁻    FaceRestriction.OverModelData's Gen.Q.RR.ιC⁻ at these data: for
--          every context Γ, the map Rτ (fstᵉ ⟦Γ⟧₄) → ⟦Γ⟧F inverse to the
--          comparison ιC of FaceRestriction.Recursion;
--   locCS Γ σ : CS 3 ⟦Γ⟧F σ ≃ CS 4 ⟦Γ⟧₄ (τ ⊙ σ)
--          for every context Γ of Syntax.Base and 2-face σ of the face
--          (FaceRestriction.Step85's G.Q.locCS: ιC's and ιC⁻'s closure maps
--          with FaceRestriction.Step84's level drop at τ ⊙ σ).
--
-- The original's composition comes from a K = 4 section mc₄, as in every
-- chain model (ChainModels.Interpretations).  FaceRestriction.Step62 reads
-- it at level 3, as the composition of a level-3 section mc₃ mc₄, and emc is
-- stated at that section.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Chains where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ ; _,ᵉ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)
open import Cayley.Comparison.Model.FaceRestriction.OverModelData using (EOTy ; EHTy ; module Gen)
import Cayley.Comparison.Model.FaceRestriction.Step85 as F0L
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ ; H↓4 to H↓ˢ)

-- The type of a top label: a K = suc k tower over Γ with lower part Y.
TopLab : {k d : ℕᵉ} (Γ : CTw (suc k) d) → DTw k (fstᵉ Γ) → SSet₁
TopLab {k} {d} Γ Y = (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) → LvlR.CL (sndᵉ Γ) σ s → DSk k (fstᵉ Γ) Y σ s → Set

module Chn (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
           (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
           (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
           (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
           (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
           (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
           (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
           (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  ----------------------------------------------------------------------
  -- The original model's towers (K = 4).

  O₄ : DTw N4 (εₜ N4 {ₑ3})
  O₄ = Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp N4

  H₃ : DTw N3 (Lt.ℍ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp N3)
  H₃ = Lt.Lt1.Lt2.H3 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi

  module K4 (L₄ : TopLab (prod N4 (ext N4 (εₜ N4) O₄) (ext N4 (εₜ N4) O₄)) H₃) where

    H₄ : DTw N4 (prod N4 (ext N4 (εₜ N4) O₄) (ext N4 (εₜ N4) O₄))
    H₄ = H₃ ,ᵉ L₄

    --------------------------------------------------------------------
    -- At a closed 2-face τ, over the face's kit.

      -- F5 with all its clauses is FaceRestriction.OverModelData's Gen.Q.RR
      -- at these arguments (ιC … retC); FaceS re-exports ιC, ιC⁻ at a K = 4
      -- section.  Each re-exported type that
      -- names a clause costs 2-6 s and several GB (four of them took this
      -- module from 1.5 to 17.8 GB).

    --------------------------------------------------------------------
    -- The same at a K = 4 composition section mc₄ (every chain model's
    -- composition is one, ChainModels.Interpretations's compᵢ), with H↓ discharged
    -- (FaceRestriction.Step62: mc₃ := CD0.mc₃ mc₄, H↓ := CD0.H↓4 mc₄); the one
    -- MARKED hypothesis left is emc (with its conversions), at CD0.mc₃ mc₄.

    module FaceS (τ : Thᵉ ₑ3 (suc ₑ3))
                 (O' : DTw N3 (εₜ N3 {ₑ2})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
                 (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H'))
                 (eOc : EOTy τ O₄ O') (eHc : EHTy τ O₄ H₄ O' H' eOc)
                 (mc₄ : DSec N4 (CompM.G O₄ H₄) (CompM.Hac O₄ H₄)) (JNᴹ : IntM.JNTy O₄ H₄)
                 -- MARKED MODEL HYPOTHESIS emc (FaceRestriction.Step54's,
                 -- with its conversions)
                 (eBC₀ : CompG.HBC τ (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc)
                 (eAB₀ : CompG.HAB τ (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc eBC₀)
                 (eHac₀ : CompG.HHac τ (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc eBC₀ eAB₀)
                 (emc : CompG.HMc τ (fstᵉ O₄) (fstᵉ H₄) (mc₃ˢ O₄ H₄ mc₄) O' H' mc' eOc eBC₀ eAB₀ eHac₀) where

      ιC⁻ : _
      ιC⁻ = Gen.Q.RR.ιC⁻ τ O₄ H₄ (CompM.FromSection.comp O₄ H₄ mc₄) (CompM.FromSection.compC O₄ H₄ mc₄) (CompM.FromSection.compN O₄ H₄ mc₄) JNᴹ O' H' mc' (JNok O' H') eOc eHc (mc₃ˢ O₄ H₄ mc₄) (H↓ˢ O₄ H₄ mc₄) eBC₀ eAB₀ eHac₀ emc

      locCS : _
      locCS = F0L.G.Q.locCS τ O₄ H₄ (CompM.FromSection.comp O₄ H₄ mc₄) (CompM.FromSection.compC O₄ H₄ mc₄) (CompM.FromSection.compN O₄ H₄ mc₄) JNᴹ O' H' mc' (JNok O' H') eOc eHc (mc₃ˢ O₄ H₄ mc₄) (H↓ˢ O₄ H₄ mc₄) eBC₀ eAB₀ eHac₀ emc
