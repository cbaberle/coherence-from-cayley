{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison between a chain's model and its face, kept opaque under one
-- name, moves the labels of an edge by coercions at every face.
--
-- Without a shared name, each face would meet a second spelling of the
-- comparison at a context extension, and comparing the two is very slow.
--
--   GL.ιG     the comparison (FaceRestriction.OverModelData's
--             Gen.Q.RR.ιC) at GL's parameters, opaque, so that two
--             occurrences meet by name, never by unfolding the clause at
--             Γ ▷ A;
--   GL.gAllG  Step01's hAll, stated with ιG (proved in an unfolding
--             block);
--   FS.G      GL at FaceRestriction.Chains.Chn.K4.FaceS's telescope, with
--             the chain's towers spelled as FaceS spells them
--             (Chn.O₄ …, Chn.K4.H₄ … L₄, inline), so that FS.G.ιG at a
--             face's arguments unfolds to FaceS.ιC's body there, the
--             comparison inside the face's locCS (the fwdβ of Step06,
--             Step07, and Step08: the one change of spelling, at a variable
--             context).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step03 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; rx)
open import Cayley.Comparison.Model.Conversions.Step25 using (χS)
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

module GL {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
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
  open Restr τ using (Rτ₃ ; RτD₃)

  FC : Con → CTw N3 d'
  FC = IntM.Interp.⟦_⟧C {N3} {d'} O' H' (CompM.FromSection.comp O' H' mc') (CompM.FromSection.compC O' H' mc')
                        (CompM.FromSection.compN O' H' mc') JNᴹ'
  FT : {Γ : Con} → Ty Γ → DTw N3 (FC Γ)
  FT = IntM.Interp.⟦_⟧T {N3} {d'} O' H' (CompM.FromSection.comp O' H' mc') (CompM.FromSection.compC O' H' mc')
                        (CompM.FromSection.compN O' H' mc') JNᴹ'
  GC : Con → CTw N3 d
  GC Γ = fstᵉ (IntM.Interp.⟦_⟧C {N4} {d} O H comp compC compN JNᴹ Γ)
  GT : {Γ : Con} → Ty Γ → DTw N3 (GC Γ)
  GT A = fstᵉ (IntM.Interp.⟦_⟧T {N4} {d} O H comp compC compN JNᴹ A)

  -- F′'s comparison, public and opaque: a face meets it by name
  opaque
    ιG : (Γ : Con) → CMap N3 (FC Γ) (Rτ₃ (GC Γ))
    ιG = Gen.Q.RR.ιC τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc

  -- E3's gAll, against ιG
  opaque
    unfolding ιG

    gAllG : (Γ : Con) (A : Ty Γ) {θ : Thᵉ N2 (suc d')} (x : CS N3 (FC Γ) θ) (a : DSk N3 (FC Γ) (FT A) θ x)
          → E0.Lab3 (GC Γ) (GT A) (τ ⊙ᵉ θ)
                    (fst (cmS N3 {Δ = FC (Γ ▷ A)} {Γ = Rτ₃ (GC (Γ ▷ A))} (ιG (Γ ▷ A)) θ (x , a)))
                    (snd (cmS N3 {Δ = FC (Γ ▷ A)} {Γ = Rτ₃ (GC (Γ ▷ A))} (ιG (Γ ▷ A)) θ (x , a)))
                    (FC Γ) (FT A) θ x a
    gAllG Γ A {θ} x a = E0.AtFace.X.hAll τ {Γ' = FC Γ} {Γ = GC Γ} (ιG Γ) {A' = FT A} {A = GT A} _ x a _
                      (χS N3 {Γ = FC Γ} {FT A} {rx N3 {Δ = FC Γ} {Γ = Rτ₃ (GC Γ)} (ιG Γ) (RτD₃ (GC Γ) (GT A))} _ θ x a)

------------------------------------------------------------------------
-- At FaceRestriction.Chains.Chn.K4.FaceS's telescope, in FaceS's spelling.

module FS (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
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

  module G = GL τ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄)
                (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                JNᴹ O' H' mc' (JNok O' H') eOc eHc
                (mc₃ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                (H↓ˢ (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi L₄) mc₄)
                eBC₀ eAB₀ eHac₀ emc
