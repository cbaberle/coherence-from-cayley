{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At any graph chain, the vertex and edge values of an extended horn, read
-- back one level up, project to those below, and so do the glued data.
--
--   nv0, nv2, nv3   the first component of a vertex reading νN at Γ ▷ A
--               is νN at Γ of the first component: outer, at every
--               vertex closure (Step01.fstΣC);
--   Lπᵛ         the first components of the reading L₀ at Γ ▷ A are the
--               reading at Γ of the projected horn, for every horn: the edge
--               readings by Step03, Step09, and Step07's pv0, pv1, pve, the
--               (inner, arbitrary) vertex paths by naturality (Step24.FπV).
--               Its type is inferred; Step26 states it at L₀.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step25 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; zero ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e01 ; e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CS ; res)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.Links.Step04 as LR1
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step03 as GE2
import Cayley.Comparison.Cube.Horns.Step07 as GF1
import Cayley.Comparison.Cube.Horns.Step09 as GF3
import Cayley.Comparison.Cube.Horns.Step11 as GL0
import Cayley.Comparison.Cube.Horns.Step13 as GL2
import Cayley.Comparison.Cube.Horns.Step24 as GN5
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
open W0 using (v1)
open import Cayley.Comparison.Cube.CoherenceState.Step10 using (refl¹)
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3 ; v0)

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  module F2 = FL2 (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)

  CC : (Γ : Con) → _
  CC Γ = C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ

  TA : {Γ : Con} (A : Ty Γ) → _
  TA A = C6T.flT₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) A

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module S = GN5.L (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)

    -- the vertex readings, one level up

    nv0 : (Γ : Con) (A : Ty Γ) (u : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v0))) → fst (GL2.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) u) ≡ᶠ GL2.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst u)
    nv0 Γ A u = G0g.fstΣC (F2.E01.c0₁ (F2.c01 (CC Γ))) (F2.E01.t0₁ (F2.t01 (TA A))) _

    nv2 : (Γ : Con) (A : Ty Γ) (u : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v1))) → fst (GL2.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) u) ≡ᶠ GL2.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst u)
    nv2 Γ A u = G0g.fstΣC (F2.E01.c0₂ (F2.c01 (CC Γ))) (F2.E01.t0₂ (F2.t01 (TA A))) _

    nv3 : (Γ : Con) (A : Ty Γ) (u : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e12 ⊙ᵉ v1))) → fst (GL2.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) u) ≡ᶠ GL2.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst u)
    nv3 Γ A u = G0g.fstΣC (F2.E12.c0₂ (F2.c12 (CC Γ))) (F2.E12.t0₂ (F2.t12 (TA A))) _

    ------------------------------------------------------------------
    -- The glued reading.
    Lπᵛ : (Γ : Con) (A : Ty Γ) (e : W0.At.E01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (e' : W0.At.E03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (d : GL0.At.E23 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3)
        (u : W0.At.v01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ W0.At.v03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e') (t : GL0.At.xa (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ GL0.At.xc (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d) (t' : GL0.At.xb (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e' ≡ GL0.At.xd (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d) → _
    Lπᵛ Γ A e e' d u t t' =
      S.FπV {A = TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A} refl¹ (CC Γ) (CC (Γ ▷ A)) (LR1.FY.AtN.ψN01 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e) (LR1.FY.AtN.ψN02 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e') (LR1.FY.AtN.ψN12 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) d) (LR1.FY.AtN.ψN01 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e)) (LR1.FY.AtN.ψN02 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e')) (LR1.FY.AtN.ψN12 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst d))
        (GF1.FY.AtN.pv0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A d) (GF1.FY.AtN.pv1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A d) (GF1.FY.AtN.pve X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A d) (GE2.FY.AtN.pv0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A e) (GE2.FY.AtN.pv1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A e) (GE2.FY.AtN.pve X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A e) (GF3.FY.AtN.pv0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A e') (GF3.FY.AtN.pv1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A e') (GF3.FY.AtN.pve X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A e')
        {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v0))} {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v0))} fst (GL2.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A)) (GL2.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ) (nv0 Γ A) {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) v0 e')} {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e01) v0 e)} u (GL2.FY.AtN.vNb0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e') (GL2.FY.AtN.vNa0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e) (GL2.FY.AtN.vNb0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e')) (GL2.FY.AtN.vNa0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e))
        {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v1))} {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v1))} fst (GL2.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A)) (GL2.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ) (nv2 Γ A) {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e01) v1 e)} {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e12) v0 d)} t (GL2.FY.AtN.vNa1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e) (GL2.FY.AtN.vNc0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) d) (GL2.FY.AtN.vNa1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e)) (GL2.FY.AtN.vNc0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst d))
        {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e12 ⊙ᵉ v1))} {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s023 ⊙ᵉ σ₂) ⊙ᵉ (e12 ⊙ᵉ v1))} fst (GL2.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A)) (GL2.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ) (nv3 Γ A) {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e02) v1 e')} {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s023 ⊙ᵉ σ₂) ⊙ᵉ e12) v1 d)} t' (GL2.FY.AtN.vNb1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e') (GL2.FY.AtN.vNc1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) d) (GL2.FY.AtN.vNb1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e')) (GL2.FY.AtN.vNc1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst d))
