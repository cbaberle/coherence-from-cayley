{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edge {2,3} of any graph chain, reading back a built closure
-- returns, up to coercions, the naturality data that it was built from, at
-- every level.
--
-- This is Step05 at the second of the three edges of Ξ.
--
-- The edge {2,3} is face 123's e12 and face 023's e12.  The reading L reads
-- it through face 023's edge reading (ψN12, then Links.Step03.L.HG's c0, c1,
-- eC).  At the restriction to e12 of face 123's builder closure (from
-- naturality data z), the read values are related to z's {2,3} data by
-- ContextWedges.Step11's R23 (level by level, each a coercion):
--
--   Ξ23c       the cell part at one level (suc i) alone: it mentions no
--              datum of the level below, and no third face;
--   Ξ23mv      the level-i relation moved to the first components one
--              level up (Horns.Step07's pv0, pv1, pve;
--              ContextWedges.Step08's ptfibᶠ);
--   Ξ23        level 0 by ⊤ η, level suc i from Ξ23mv and Ξ23c.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step08 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; apᶠ)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e12)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (res)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (c-∘ ; c-inv)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step02 as E1
import Cayley.Comparison.Cube.ContextWedges.Step08 as KF
import Cayley.Comparison.Cube.ContextWedges.Step11 as KG0
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Links.Step04 as LR1
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step07 as G3

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  module R0 = LR0.L (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)
  module G0 = KG0.St X c Hv mv lc lm cmp lcmp

  CC : (Γ : Con) → _
  CC Γ = C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ

  Cxf : Con → _
  Cxf Γ = TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module N1 = LR1.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module Fs = KF.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module G0N = KG0.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module P3 = G3.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    -- Ξ′ at {2,3}, the cell part, at one level (suc i) alone (no level-i
    -- datum, no third face)
    Ξ23c : (i : ℕʷ) (z₁ : FL2.c₁ (G0.CN (sucʷ i))) (z₂ : FL2.c₂ (G0.CN (sucʷ i))) (z₃ : FL2.c₃ (G0.CN (sucʷ i)))
          (z₁₂ : FL2.c₁₂ (G0.CN (sucʷ i)) z₁ z₂) (z₂₃ : FL2.c₂₃ (G0.CN (sucʷ i)) z₂ z₃) (z₁₃ : FL2.c₁₃ (G0.CN (sucʷ i)) z₁ z₃)
          (zᵀ : FL2.cT (G0.CN (sucʷ i)) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃) → _
    Ξ23c i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ =
      G0g.co3 (c-∘ (c-inv (P3.ψlab0 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))) (E1.tV0 (Fs.labe12 (Γₖ i) (Aₖ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))
              (c-∘ (c-inv (P3.ψlab1 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))) (E1.tV1 (Fs.labe12 (Γₖ i) (Aₖ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))
              (c-∘ (c-inv (P3.ψlabE (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))) (E1.tE (Fs.labe12 (Γₖ i) (Aₖ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))

    -- the level-i relation, moved to the first components at suc i (pv0,
    -- pv1, pve; the builder's fibredness ptfibᶠ)
    Ξ23mv : (i : ℕʷ) (z₁ : FL2.c₁ (G0.CN (sucʷ i))) (z₂ : FL2.c₂ (G0.CN (sucʷ i))) (z₃ : FL2.c₃ (G0.CN (sucʷ i)))
          (z₁₂ : FL2.c₁₂ (G0.CN (sucʷ i)) z₁ z₂) (z₂₃ : FL2.c₂₃ (G0.CN (sucʷ i)) z₂ z₃) (z₁₃ : FL2.c₁₃ (G0.CN (sucʷ i)) z₁ z₃)
          (zᵀ : FL2.cT (G0.CN (sucʷ i)) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
          → G0.R23 i (R0.HG.c0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ)))))
             (R0.HG.c1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ)))))
             (R0.HG.eC {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ)))))
             (fst z₂) (fst z₃) (fst z₂₃)
          → G0.R23 i (fst (R0.HG.c0 {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN12 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))))
             (fst (R0.HG.c1 {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN12 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))))
             (fst (R0.HG.eC {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN12 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))))
             (fst z₂) (fst z₃) (fst z₂₃)
    Ξ23mv i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r =
      G0g.mvR (λ a b x → G0.R23 i a b x (fst z₂) (fst z₃) (fst z₂₃))
              (P3.pv0 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))) (P3.pv1 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))) (P3.pve (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))
              (G0g.tr1 (λ d → G0.R23 i (R0.HG.c0 {Cxf (Γₖ i)} (CC (Γₖ i)) (d)) (R0.HG.c1 {Cxf (Γₖ i)} (CC (Γₖ i)) (d)) (R0.HG.eC {Cxf (Γₖ i)} (CC (Γₖ i)) (d)) (fst z₂) (fst z₃) (fst z₂₃))
                       (apᶠ (λ p → N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 p)) (Fs.ptfibᶠ (Γₖ i) (Aₖ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))
                       r)

    -- Ξ at {2,3}, at every level: level 0 by ⊤ η, level suc i from the
    -- level below (Ξ23mv) and the cell part (Ξ23c)
    Ξ23 : (i : ℕʷ) (z₁ : FL2.c₁ (G0.CN i)) (z₂ : FL2.c₂ (G0.CN i)) (z₃ : FL2.c₃ (G0.CN i))
          (z₁₂ : FL2.c₁₂ (G0.CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (G0.CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (G0.CN i) z₁ z₃)
          (zᵀ : FL2.cT (G0.CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
        → G0.R23 i (R0.HG.c0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))))
             (R0.HG.c1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))))
             (R0.HG.eC {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))))
             z₂ z₃ z₂₃
    Ξ23 zeroʷ    z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ = KG0.ttˢ
    Ξ23 (sucʷ i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ =
      KG0.rs (Ξ23mv i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ (Ξ23 i (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ)))
             (G0g.k0 (Ξ23c i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)) (G0g.k1 (Ξ23c i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)) (G0g.ke (Ξ23c i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))
