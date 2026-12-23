{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the face {0,1,2} of any graph chain, the labels of a built closure at
-- the edges {0,2} and {1,2} are coercions of the naturality values.
--
-- Two faces read their shared edge through comparisons that do not compute.
-- Since each comparison only moves the labels by coercions, the readings of
-- one edge from two faces can be compared (Step10).
--
-- The comparison between the chain's model and the face's model is taken
-- under one opaque name (Step03.FS.G.ιG), and the chain's model in one
-- spelling, so that the reading and the edge-label lemma (gAllG) name the
-- comparison alike.  The one change of spelling is fwdβ, at a variable
-- context.  Then, at Γ ▷ A:
--
--   XP, WP     the chain's closure (the builder followed by locN, ptN)
--              and the face model's builder closure, restricted to an
--              edge υ of σ₂;
--   rdIs       rdEdge at Γ ▷ A, with fwdβ as an outer path: rdC of WP is
--              the K = 3 part of XP;
--   ptfibᶠ, XPfib
--              the builder followed by locN, and XP, are fibred over
--              context extension (reflᶠ, unfolded; then apᶠ res);
--   labe02, labe12  the three labels of XP's new component at the edge are
--              coercions of the naturality values there: Step02.prAll along
--              rdIs, Step03's gAllG, Step04's frLab across the bridge,
--              Step02.prAll along Readings.Step09's restriction, and
--              Step02.Fc.FL's face-closure labels.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step06 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; Thᵉ ; suc ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᵉ_ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res ; module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step84 using (Drop ; dropI)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Chains using (module Chn)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.Reindexing using (cmS)
import Cayley.Comparison.Model.FaceRestriction.Faces.Main012 as CEK
import Cayley.Comparison.Model.FaceRestriction.Step86 as E
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI ; module Tr)
import Cayley.Comparison.Cube.ContextWedges.Step05 as K0
import Cayley.Comparison.Cube.Readings.Step09 as Ly0
import Cayley.Comparison.Cube.Readings.Step10 as Ly1
import Cayley.Comparison.Cube.ContextWedges.Step02 as E1
import Cayley.Comparison.Cube.ContextWedges.Step03 as F0
import Cayley.Comparison.Cube.ContextWedges.Step04 as F1

module Fa (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  open K0.GI012 X c Hv mv lc lm cmp lcmp using (CxF ; tri)

  B0 : (Γ : Con) → _
  B0 Γ = K0.GI012.bG X c Hv mv lc lm cmp lcmp Γ

  -- the face model
  F : Con → CTw N3 ₑ2
  F = IntM.Interp.⟦_⟧C {N3} {ₑ2} (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CompM.FromSection.comp (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀))
        (CompM.FromSection.compC (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CompM.FromSection.compN (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀)) (JNok (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀))

  -- Readings.Step03's bridge (GI.fromFL) at every face
  fromFLu : (Γ : Con) {n : ℕᵉ} (σ : Thᵉ (suc n) (suc ₑ2)) → CS ₑ3 (FL2.cM (CxF Γ)) σ → CS N3 (F Γ) σ
  fromFLu Γ σ y = Tr.trCS⁻ tri Γ σ (Ly1.BGu.fromFLgu (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ σ y)

  -- it commutes with restriction
  resBr : (Γ : Con) {n l : ℕᵉ} (σ : Thᵉ (suc n) (suc ₑ2)) (υ : Thᵉ (suc l) (suc n)) (y : CS ₑ3 (FL2.cM (CxF Γ)) σ)
        → res N3 (F Γ) σ υ (fromFLu Γ σ y) ≡ᶠ fromFLu Γ (σ ⊙ᵉ υ) (res ₑ3 (FL2.cM (CxF Γ)) σ υ y)
  resBr Γ σ υ y = Ly1.resTri⁻ tri Γ σ υ (Ly1.BGu.fromFLgu (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ σ y) ∙ᶠ apᶠ (Tr.trCS⁻ tri Γ (σ ⊙ᵉ υ)) (Ly1.BGu.resBG (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ σ υ y)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    -- the chain's model at K = 4, in FaceS's spelling
    G : Con → CTw N4 ₑ3
    G = IntM.Interp.⟦_⟧C {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ

    -- F′'s comparison, in one spelling (ContextWedges.Step03, opaque)
    ιG : (Γ : Con) → _
    ιG = F0.FS.G.ιG X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ s012 (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ JNᴹ (CEK.T.K4.At.eBC₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eAB₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eHac₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.emc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose)

    Dr : (Γ : Con) → Drop (G Γ)
    Dr = dropI {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ

    -- the face's locN is CRRI4's fwd at ιG: the one change of spelling,
    -- at a variable context
    opaque
      unfolding K0.GI012.AtN.locN F0.GL.ιG
      fwdβ : (Γ : Con) (σ : Thᵉ N3 ₑ3) (s : CS N3 (F Γ) σ)
           → fst (K0.GI012.AtN.locN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ σ) s ≡ᶠ E.Edge.fwd s012 F G Dr ιG Γ σ s
      fwdβ Γ σ s = reflᶠ

    -- F′ commutes with restriction
    edge : (Γ : Con) (σ : Thᵉ N3 ₑ3) {l : ℕᵉ} (υ : Thᵉ (suc l) N3) (s : CS N3 (F Γ) σ) → _
    edge Γ σ υ s = E.Edge.edge s012 F G Dr ιG Γ σ υ s

    -- the chain's K = 3 closure read from a closure of FL₂'s model
    rdC : (Γ : Con) {n : ℕᵉ} (σ : Thᵉ (suc n) (suc ₑ2)) → CS ₑ3 (FL2.cM (CxF Γ)) σ → _
    rdC Γ σ x = cmS N3 (ιG Γ) σ (fromFLu Γ σ x)

    -- at the builder's closure, the reading of a face is the K = 3 part of
    -- the chain's closure restricted to that face of the base face
    rdEdge : (Γ : Con) (γ₁ : FL2.c₁ (CxF Γ)) (γ₂ : FL2.c₂ (CxF Γ)) (γ₃ : FL2.c₃ (CxF Γ))
             (γ₁₂ : FL2.c₁₂ (CxF Γ) γ₁ γ₂) (γ₂₃ : FL2.c₂₃ (CxF Γ) γ₂ γ₃) (γ₁₃ : FL2.c₁₃ (CxF Γ) γ₁ γ₃)
             (γᵀ : FL2.cT (CxF Γ) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) {l : ℕᵉ} (υ : Thᵉ (suc l) N3)
           → rdC Γ (σ₂ ⊙ᵉ υ) (res ₑ3 (FL2.cM (CxF Γ)) σ₂ υ (K0.GI012.B.pt (B0 Γ) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))
             ≡ᶠ trᵉ (λ j → CS N3 (fstᵉ (G Γ)) j) (⊙ᵉ-assoc s012 σ₂ υ)
                   (LvlR.dec (sndᵉ (G Γ)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ υ) (res N4 (G Γ) (s012 ⊙ᵉ σ₂) υ (E.Edge.fwd s012 F G Dr ιG Γ σ₂ (K0.GI012.ptF X c Hv mv lc lm cmp lcmp Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))))
    rdEdge Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ υ =
      symᶠ (apᶠ (cmS N3 (ιG Γ) (σ₂ ⊙ᵉ υ)) (resBr Γ σ₂ υ (K0.GI012.B.pt (B0 Γ) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))) ∙ᶠ edge Γ σ₂ υ (K0.GI012.ptF X c Hv mv lc lm cmp lcmp Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)

    -- the chain's closure at Γ ▷ A, restricted to an edge υ of σ₂
    XP : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) {l : ℕᵉ} (υ : Thᵉ (suc l) N3)
       → CS N4 (G (Γ ▷ A)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ υ)
    XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ = res N4 (G (Γ ▷ A)) (s012 ⊙ᵉ σ₂) υ (K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)

    -- the face model's closure at Γ ▷ A, restricted to υ
    WP : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) {l : ℕᵉ} (υ : Thᵉ (suc l) N3)
       → CS ₑ3 (FL2.cM (CxF (Γ ▷ A))) (σ₂ ⊙ᵉ υ)
    WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ = res ₑ3 (FL2.cM (CxF (Γ ▷ A))) σ₂ υ (K0.GI012.B.pt (B0 (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)

    -- the reading of the face closure is the K = 3 part of the chain's
    rdIs : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) {l : ℕᵉ} (υ : Thᵉ (suc l) N3)
         → rdC (Γ ▷ A) (σ₂ ⊙ᵉ υ) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ)
           ≡ᶠ trᵉ (λ j → CS N3 (fstᵉ (G (Γ ▷ A))) j) (⊙ᵉ-assoc s012 σ₂ υ)
                 (LvlR.dec (sndᵉ (G (Γ ▷ A))) ((s012 ⊙ᵉ σ₂) ⊙ᵉ υ) (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ))
    rdIs Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ =
      rdEdge (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ
      ∙ᶠ apᶠ (λ z → trᵉ (λ j → CS N3 (fstᵉ (G (Γ ▷ A))) j) (⊙ᵉ-assoc s012 σ₂ υ)
                       (LvlR.dec (sndᵉ (G (Γ ▷ A))) ((s012 ⊙ᵉ σ₂) ⊙ᵉ υ) (res N4 (G (Γ ▷ A)) (s012 ⊙ᵉ σ₂) υ z)))
             (symᶠ (fwdβ (Γ ▷ A) σ₂ (K0.GI012.ptF X c Hv mv lc lm cmp lcmp (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))

    -- the builder followed by F′ is fibred over context extension
    opaque
      unfolding K0.GI012.AtN.locN
      ptfibᶠ : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
             → fst (K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) ≡ᶠ K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
      ptfibᶠ Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ = reflᶠ

    -- so is its restriction to an edge: the base of XP is the level below
    XPfib : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) {l : ℕᵉ} (υ : Thᵉ (suc l) N3)
          → fst (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ) ≡ᶠ res N4 (G Γ) (s012 ⊙ᵉ σ₂) υ (K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
    XPfib Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ υ = apᶠ (res N4 (G Γ) (s012 ⊙ᵉ σ₂) υ) (ptfibᶠ Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)

    -- the edge e02: each label of the chain's restricted closure is a
    -- coercion of the NatTri value there
    labe02 : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → E1.To3 (fstᵉ (G Γ)) (fstᵉ (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e02) (LvlR.dec (sndᵉ (G Γ)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e02) (fst (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02))) (fst (snd (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02))) (snd y₁) (snd y₃) (snd y₁₃)
    labe02 Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      E1.c3 (E1.prAll (fstᵉ (G Γ)) (fstᵉ (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e02) {u = (rdC (Γ ▷ A) (σ₂ ⊙ᵉ e02) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02))}
                      {v = (LvlR.dec (sndᵉ (G Γ)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e02) (fst (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02)) , fst (snd (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02)))} (rdIs Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02))
     (E1.c3 (F0.FS.G.gAllG X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ s012 (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ JNᴹ (CEK.T.K4.At.eBC₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eAB₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eHac₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.emc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) Γ A (fst (fromFLu (Γ ▷ A) (σ₂ ⊙ᵉ e02) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02))) (snd (fromFLu (Γ ▷ A) (σ₂ ⊙ᵉ e02) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02))))
     (E1.c3 (F1.FB.frLab (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) tri Γ A (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e02))
     (E1.c3 (E1.prAll (FL2.cM (CxF Γ)) _ (σ₂ ⊙ᵉ e02) (symᶠ (Ly0.Fc.AtB.res02N (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) _ _ (B0 Γ) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))
            (E1.Fc.FL.f02R (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) _ _ _ _ (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₁₃)))))

    -- the edge e12: each label of the chain's restricted closure is a
    -- coercion of the NatTri value there
    labe12 : (Γ : Con) (A : Ty Γ) (y₁ : FL2.c₁ (CxF (Γ ▷ A))) (y₂ : FL2.c₂ (CxF (Γ ▷ A))) (y₃ : FL2.c₃ (CxF (Γ ▷ A)))
             (y₁₂ : FL2.c₁₂ (CxF (Γ ▷ A)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CxF (Γ ▷ A)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CxF (Γ ▷ A)) y₁ y₃)
             (yᵀ : FL2.cT (CxF (Γ ▷ A)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → E1.To3 (fstᵉ (G Γ)) (fstᵉ (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e12) (LvlR.dec (sndᵉ (G Γ)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e12) (fst (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12))) (fst (snd (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12))) (snd y₂) (snd y₃) (snd y₂₃)
    labe12 Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      E1.c3 (E1.prAll (fstᵉ (G Γ)) (fstᵉ (IntM.Interp.⟦_⟧T {N4} {ₑ3} (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) (CompM.FromSection.comp (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compC (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) (CompM.FromSection.compN (Chn.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (Chn.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄) JNᴹ A)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e12) {u = (rdC (Γ ▷ A) (σ₂ ⊙ᵉ e12) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12))}
                      {v = (LvlR.dec (sndᵉ (G Γ)) ((s012 ⊙ᵉ σ₂) ⊙ᵉ e12) (fst (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12)) , fst (snd (XP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12)))} (rdIs Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12))
     (E1.c3 (F0.FS.G.gAllG X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ s012 (C012.O' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.H' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.mc' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.eOc X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.eHc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ JNᴹ (CEK.T.K4.At.eBC₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eAB₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.eHac₀ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) (CEK.T.K4.At.emc X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄ mc₄ JNᴹ nose) Γ A (fst (fromFLu (Γ ▷ A) (σ₂ ⊙ᵉ e12) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12))) (snd (fromFLu (Γ ▷ A) (σ₂ ⊙ᵉ e12) (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12))))
     (E1.c3 (F1.FB.frLab (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) tri Γ A (WP Γ A y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ e12))
     (E1.c3 (E1.prAll (FL2.cM (CxF Γ)) _ (σ₂ ⊙ᵉ e12) (symᶠ (Ly0.Fc.AtB.res12N (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) _ _ (B0 Γ) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))
            (E1.Fc.FL.f12R (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) _ _ _ _ (snd y₁) (snd y₂) (snd y₃) (snd y₂₃)))))
