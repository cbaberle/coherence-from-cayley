{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Read from a chain's model back to a face, the new labels of an edge move
-- by coercions.
--
-- This is ContextWedges.Step03 for the inverse of the comparison (ιC⁻).  It
-- follows from the statement for the comparison itself, since the two are
-- inverse to each other.
--
--   GLi.ιGi    FaceRestriction.OverModelData's Gen.Q.RR.ιC⁻, opaque (as
--              ContextWedges.Step03.GL.ιG is ιC);
--   GLi.secG   the section ιC ∘ ιC⁻ ≈s id (Gen.Q.RR.secC), named once
--              against ιG and ιGi (the one expensive check here);
--   GLi.invLab the labels of an edge closure's new component are
--              coercions of those of its image under ιC⁻: the forward
--              clause's labels (ContextWedges.Step03.GL.gAllG) at the image,
--              composed with the section's path (prAll): no lemma about
--              ιC⁻'s own clause (y▷) is needed;
--   FSi.Gi     GLi at FaceRestriction.Chains.Chn.K4.FaceS's telescope, in
--              FaceS's spelling (as ContextWedges.Step03.FS).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step02 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw ; CS)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; idm)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; seq-S)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.OverModelData using (EOTy ; EHTy ; HDnTy ; module Gen)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ ; H↓4 to H↓ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Chains using (TopLab ; module Chn)
import Cayley.Comparison.Cube.ContextWedges.Step01 as E0
import Cayley.Comparison.Cube.ContextWedges.Step02 as E1
import Cayley.Comparison.Cube.ContextWedges.Step03 as F0

module GLi {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
  (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp) (JNᴹ : IntM.JNTy O H)
  (O' : DTw N3 (εₜ N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
  (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H')) (JNᴹ' : IntM.JNTy O' H')
  (eO : EOTy τ O O') (eH : EHTy τ O H O' H' eO)
  (mc₃ : DSec N3 (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H)))
  (H↓ : HDnTy O H comp mc₃)
  (eBC₀ : Gen.CR.CG.HBC τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓)
  (eAB₀ : Gen.CR.CG.HAB τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀)
  (eHac₀ : Gen.CR.CG.HHac τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀)
  (emc : Gen.CR.CG.HMc τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀) where

  open Syntax using (Con ; Ty ; _▷_)
  open Restr τ using (Rτ₃)
  open F0.GL τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc using (FC ; FT ; GC ; GT ; ιG ; gAllG)

  -- F′'s reading direction, public and opaque
  opaque
    ιGi : (Γ : Con) → CMap N3 (Rτ₃ (GC Γ)) (FC Γ)
    ιGi = Gen.Q.RR.ιC⁻ τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc

  -- the section, against ιG and ιGi (named once)
  opaque
    unfolding F0.GL.ιG ιGi
    secG : (Γ : Con) → Seq N3 (cm∘ N3 (ιG Γ) (ιGi Γ)) (idm N3 (Rτ₃ (GC Γ)))
    secG = Gen.Q.RR.secC τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc

  -- the labels of an edge closure's new component are coercions of
  -- those of its image under ιC⁻
  invLab : (Γ : Con) (A : Ty Γ) {θ : Thᵉ N2 (suc d')} (u : CS N3 (Rτ₃ (GC (Γ ▷ A))) θ)
         → E0.Lab3 (GC Γ) (GT A) (τ ⊙ᵉ θ) (fst u) (snd u)
                   (FC Γ) (FT A) θ (fst (cmS N3 {Δ = Rτ₃ (GC (Γ ▷ A))} {Γ = FC (Γ ▷ A)} (ιGi (Γ ▷ A)) θ u))
                                   (snd (cmS N3 {Δ = Rτ₃ (GC (Γ ▷ A))} {Γ = FC (Γ ▷ A)} (ιGi (Γ ▷ A)) θ u))
  invLab Γ A {θ} u =
    E1.c33 (E1.prAll (GC Γ) (GT A) (τ ⊙ᵉ θ) (seq-S N3 (secG (Γ ▷ A)) θ u))
           (gAllG Γ A (fst (cmS N3 {Δ = Rτ₃ (GC (Γ ▷ A))} {Γ = FC (Γ ▷ A)} (ιGi (Γ ▷ A)) θ u))
                      (snd (cmS N3 {Δ = Rτ₃ (GC (Γ ▷ A))} {Γ = FC (Γ ▷ A)} (ιGi (Γ ▷ A)) θ u)))

------------------------------------------------------------------------
-- At FaceRestriction.Chains.Chn.K4.FaceS's telescope, in FaceS's spelling (as
-- ContextWedges.Step03.FS).

module FSi (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
          (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
          (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (L₄ : TopLab (prod N4 (ext N4 (εₜ N4) (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (ext N4 (εₜ N4) (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)))
                       (Chn.H₃ X c cmp Hv mv S Sm Tl Tlm Hi))
          (τ : Thᵉ ₑ3 (suc ₑ3))
          (O' : DTw N3 (εₜ N3 {ₑ2})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
          (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H'))
          (eOc : EOTy τ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) O')
          (eHc : EHTy τ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) O' H' eOc)
          (mc₄ : DSec N4 (CompM.G (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄))
                         (CompM.Hac (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)))
          (JNᴹ : IntM.JNTy (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄))
          (eBC₀ : CompG.HBC τ (fstᵉ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄))
                    (mc₃ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) O' H' mc' eOc)
          (eAB₀ : CompG.HAB τ (fstᵉ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄))
                    (mc₃ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) O' H' mc' eOc eBC₀)
          (eHac₀ : CompG.HHac τ (fstᵉ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄))
                     (mc₃ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) O' H' mc' eOc eBC₀ eAB₀)
          (emc : CompG.HMc τ (fstᵉ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi)) (fstᵉ (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄))
                   (mc₃ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄) O' H' mc' eOc eBC₀ eAB₀ eHac₀) where

  module Gi = GLi τ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)
                (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                JNᴹ O' H' mc' (JNok O' H') eOc eHc
                (mc₃ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                (H↓ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                eBC₀ eAB₀ eHac₀ emc
