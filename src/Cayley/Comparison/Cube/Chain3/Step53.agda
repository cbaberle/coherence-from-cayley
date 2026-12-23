{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Reading an extended horn of the face {0,1,3} back as lower data commutes
-- with the projection to the level below, for any graph chain.
--
-- This is Horns.Step25 and Horns.Step26 at the face {0,1,3}.
--
--   nv0, nv2, nv3   the first component of a vertex reading νN at Γ ▷ A is
--               νN at Γ of the first component: outer, at EVERY closure;
--   pvυ0, pvυ1, pvυe   the same for the edge readings (Chain3.Step31's);
--   Lπᵛ         Horns.Step24.FπV at them, type inferred;
--   Lπ₀         the first components of L₀ at Γ ▷ A are L₀ at Γ of the
--               projected horn, for every horn; strongly IsO at a horn
--               whose three vertex paths are.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step53 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; zero ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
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
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table013 using (s013 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)

import Cayley.Comparison.Cube.Horns.Step12 as GL1
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs)
import Cayley.Comparison.Cube.ContextWedges.Step19 as T2
open T2 using (id3 ; v0)
open import Cayley.Comparison.Cube.Chain3.Step35 using (v1)
import Cayley.Comparison.Cube.Chain3.Step30 as Q1
import Cayley.Comparison.Cube.Chain3.Step32 as Q3
import Cayley.Comparison.Cube.Chain3.Step36 as Q5
import Cayley.Comparison.Cube.Chain3.Step37 as Q6
import Cayley.Comparison.Cube.Chain3.Step27 as NA
import Cayley.Comparison.Cube.Horns.Step24 as GN5
import Cayley.Comparison.Cube.Horns.Step01 as G0g
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_)
open import Cayley.Comparison.Cube.CoherenceState.Step10 using (refl¹)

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

    nv0 : (Γ : Con) (A : Ty Γ) (u : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v0))) → fst (Q6.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) u) ≡ᶠ Q6.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst u)
    nv0 Γ A u = G0g.fstΣC (F2.E01.c0₁ (F2.c01 (CC Γ))) (F2.E01.t0₁ (F2.t01 (TA A))) _

    nv2 : (Γ : Con) (A : Ty Γ) (u : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v1))) → fst (Q6.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) u) ≡ᶠ Q6.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst u)
    nv2 Γ A u = G0g.fstΣC (F2.E01.c0₂ (F2.c01 (CC Γ))) (F2.E01.t0₂ (F2.t01 (TA A))) _

    nv3 : (Γ : Con) (A : Ty Γ) (u : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e12 ⊙ᵉ v1))) → fst (Q6.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) u) ≡ᶠ Q6.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst u)
    nv3 Γ A u = G0g.fstΣC (F2.E12.c0₂ (F2.c12 (CC Γ))) (F2.E12.t0₂ (F2.t12 (TA A))) _

    -- the edge readings, one level up

    pv010 : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e01) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e01} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.a0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≡ᶠ Q3.FY.L.HG.a0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv010 Γ A u reflᶠ = Q3.FY.L.pv010 X c Hv mv lc lm cmp lcmp Γ A u

    pv011 : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e01) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e01} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.a1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≡ᶠ Q3.FY.L.HG.a1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv011 Γ A u reflᶠ = Q3.FY.L.pv011 X c Hv mv lc lm cmp lcmp Γ A u

    pv01e : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e01) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e01} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.eA X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≅ᶠ Q3.FY.L.HG.eA X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv01e Γ A u reflᶠ = Q3.FY.L.pv01e X c Hv mv lc lm cmp lcmp Γ A u

    pv020 : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e02) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e02} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.b0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≡ᶠ Q3.FY.L.HG.b0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv020 Γ A u reflᶠ = Q3.FY.L.pv020 X c Hv mv lc lm cmp lcmp Γ A u

    pv021 : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e02) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e02} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.b1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≡ᶠ Q3.FY.L.HG.b1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv021 Γ A u reflᶠ = Q3.FY.L.pv021 X c Hv mv lc lm cmp lcmp Γ A u

    pv02e : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e02) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e02} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.eB X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≅ᶠ Q3.FY.L.HG.eB X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv02e Γ A u reflᶠ = Q3.FY.L.pv02e X c Hv mv lc lm cmp lcmp Γ A u

    pv120 : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e12) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e12} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.c0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≡ᶠ Q3.FY.L.HG.c0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv120 Γ A u reflᶠ = Q3.FY.L.pv120 X c Hv mv lc lm cmp lcmp Γ A u

    pv121 : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e12) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e12} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.c1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≡ᶠ Q3.FY.L.HG.c1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv121 Γ A u reflᶠ = Q3.FY.L.pv121 X c Hv mv lc lm cmp lcmp Γ A u

    pv12e : (Γ : Con) (A : Ty Γ) (u : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp (Γ ▷ A) e12) {u₀ : Q6.FY.V.R.BsTy X c Hv mv lc lm cmp lcmp Γ e12} → fst u ≡ᶠ u₀
          → fst (Q3.FY.L.HG.eC X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γ ▷ A) u)) ≅ᶠ Q3.FY.L.HG.eC X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp Γ u₀)
    pv12e Γ A u reflᶠ = Q3.FY.L.pv12e X c Hv mv lc lm cmp lcmp Γ A u

    Lπᵛ : (Γ : Con) (A : Ty Γ) (e : T2.At.E01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (e' : T2.At.E03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (d : Q5.At.E13 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3)
        (u : T2.At.v01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ T2.At.v03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e') (t : Q5.At.xa (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ Q5.At.xc (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d) (t' : Q5.At.xb (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e' ≡ Q5.At.xd (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d) → _
    Lπᵛ Γ A e e' d u t t' =
      S.FπV {A = NA.F013.Tyf X c Hv mv lc lm cmp lcmp A} refl¹ (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp Γ) (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) e)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) e')) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γ ▷ A) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) d)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ (fst e))) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ (fst e'))) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp Γ (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ (fst d)))
        (pv120 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) d) (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ A d)) (pv121 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) d) (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ A d)) (pv12e Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γ ▷ A) d) (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 Γ A d)) (pv010 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) e) (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ A e)) (pv011 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) e) (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ A e)) (pv01e Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γ ▷ A) e) (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 Γ A e)) (pv020 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) e') (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ A e')) (pv021 Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) e') (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ A e')) (pv02e Γ A (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γ ▷ A) e') (Q3.FY.AtN.uMfst X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 Γ A e'))
        {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v0))} {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v0))} fst (Q6.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A)) (Q6.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ) (nv0 Γ A) {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02) v0 e')} {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01) v0 e)} u (Q6.FY.AtN.vNb0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e') (Q6.FY.AtN.vNa0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e) (Q6.FY.AtN.vNb0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e')) (Q6.FY.AtN.vNa0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e))
        {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v1))} {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e01 ⊙ᵉ v1))} fst (Q6.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A)) (Q6.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ) (nv2 Γ A) {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e01) v1 e)} {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12) v0 d)} t (Q6.FY.AtN.vNa1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e) (Q6.FY.AtN.vNc0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) d) (Q6.FY.AtN.vNa1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e)) (Q6.FY.AtN.vNc0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst d))
        {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e12 ⊙ᵉ v1))} {CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) ((s013 ⊙ᵉ σ₂) ⊙ᵉ (e12 ⊙ᵉ v1))} fst (Q6.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A)) (Q6.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ) (nv3 Γ A) {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e02) v1 e')} {(res N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) ((s013 ⊙ᵉ σ₂) ⊙ᵉ e12) v1 d)} t' (Q6.FY.AtN.vNb1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) e') (Q6.FY.AtN.vNc1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) d) (Q6.FY.AtN.vNb1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst e')) (Q6.FY.AtN.vNc1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst d))

    -- lower data one level down
    low₀ : (Γ : Con) (A : Ty Γ) → GL1.L.G.BC (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γ ▷ A)) → GL1.L.G.BC (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp Γ)
    low₀ Γ A (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) = fst γ₂ , fst γ₃ , fst γ₂₃ , fst γ₁ , fst γ₁₂ , fst γ₁₃

    Lπ₀ : (Γ : Con) (A : Ty Γ) (e : T2.At.E01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (e' : T2.At.E03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (d : Q5.At.E13 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3)
        (u : T2.At.v01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ T2.At.v03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e') (t : Q5.At.xa (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ Q5.At.xc (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d) (t' : Q5.At.xb (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e' ≡ Q5.At.xd (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d)
        → GN5.Rd (low₀ Γ A (Q6.FY.AtN.L₀ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) ((e , e' , u) , d , t , t'))) (Q6.FY.AtN.L₀ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ ((fst e , fst e' , ap fst u) , fst d , ap fst t , ap fst t')) (IsOs u) (IsOs t) (IsOs t')
    Lπ₀ Γ A e e' d u t t' = Lπᵛ Γ A e e' d u t t'
