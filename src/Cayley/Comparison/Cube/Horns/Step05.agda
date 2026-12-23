{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edge {0,2} of any graph chain, reading back a built closure
-- returns, up to coercions, the naturality data that it was built from, at
-- every level.
--
-- This is one of the three edges of Ξ, the given end of κ: reading back the
-- horn of the given wedges returns the given lower data.  The induction on
-- the level uses Step03 and Step04.
--
-- The edge {0,2} is face 012's e02 and face 023's e01.  The reading L reads
-- it through face 023's edge reading (ψN01, then Links.Step03.L.HG's a0, a1,
-- eA).  At the restriction to e02 of face 012's builder closure (from
-- naturality data y), the read values are related to y's {0,2} data by
-- ContextWedges.Step11's R02 (level by level, each a coercion):
--
--   Ξ02c       the cell part at one level (suc i) alone: it mentions no
--              datum of the level below, and no third face;
--   Ξ02mv      the level-i relation moved to the first components one
--              level up (Horns.Step03's pv0, pv1, pve;
--              ContextWedges.Step06's ptfibᶠ);
--   Ξ02        level 0 by ⊤ η, level suc i from Ξ02mv and Ξ02c.
--
-- Only the builder's data y enter: the reading of the given wedge's {0,2}
-- edge needs no third face.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step05 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; Thᵉ ; zero ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; apᶠ)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e02)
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
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step02 as E1
import Cayley.Comparison.Cube.ContextWedges.Step06 as KF2
import Cayley.Comparison.Cube.ContextWedges.Step11 as KG0
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Links.Step04 as LR1
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step03 as G2
import Cayley.Comparison.Cube.Horns.Step04 as G3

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
    module F2a = KF2.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module G0N = KG0.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module P2 = G2.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module P3 = G3.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    -- Ξ′ at {0,2}, the cell part, at one level (suc i) alone: the new
    -- components of the read values are coercions of the builder's cells
    -- there (no level-i datum, no third face)
    Ξ02c : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CD (sucʷ i))) (y₂ : FL2.c₂ (G0.CD (sucʷ i))) (y₃ : FL2.c₃ (G0.CD (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CD (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → _
    Ξ02c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      G0g.co3 (c-∘ (c-inv (E1.tV0 (F2a.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.ψlab0 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tV1 (F2a.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.ψlab1 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tE (F2a.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.ψlabE (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))

    -- its first components at suc i, moved to the level below's reading
    -- (pv0, pv1, pve; the builder's fibredness ptfibᶠ)
    Ξ02mv : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CD (sucʷ i))) (y₂ : FL2.c₂ (G0.CD (sucʷ i))) (y₃ : FL2.c₃ (G0.CD (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CD (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → G0.R02 i (fst y₁) (fst y₃) (fst y₁₃) (R0.HG.a0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))))
                                                 (R0.HG.a1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))))
                                                 (R0.HG.eA {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))))
          → G0.R02 i (fst y₁) (fst y₃) (fst y₁₃) (fst (R0.HG.a0 {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN01 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
                                                 (fst (R0.HG.a1 {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN01 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
                                                 (fst (R0.HG.eA {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN01 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
    Ξ02mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ r =
      G0g.mvR (G0.R02 i (fst y₁) (fst y₃) (fst y₁₃))
              (P2.pv0 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P2.pv1 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P2.pve (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))
              (G0g.tr1 (λ d → G0.R02 i (fst y₁) (fst y₃) (fst y₁₃) (R0.HG.a0 {Cxf (Γₖ i)} (CC (Γₖ i)) d)
                                      (R0.HG.a1 {Cxf (Γₖ i)} (CC (Γₖ i)) d) (R0.HG.eA {Cxf (Γₖ i)} (CC (Γₖ i)) d))
                       (apᶠ (λ p → N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 p)) (F2a.ptfibᶠ (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
                       r)

    -- Ξ at {0,2}: the reading of face 012's builder closure at e02
    -- (through face 023's edge reading ψN01 and HG's vertex and edge
    -- values) is related to the builder's data at {0,2} by
    -- ContextWedges.Step11's R02, at every level: level 0 by ⊤ η, level suc i
    -- from the level below (Ξ02mv) and the cell part (Ξ02c)
    Ξ02 : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CD i)) (y₂ : FL2.c₂ (G0.CD i)) (y₃ : FL2.c₃ (G0.CD i))
          (y₁₂ : FL2.c₁₂ (G0.CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD i) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
        → G0.R02 i y₁ y₃ y₁₃ (R0.HG.a0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
                             (R0.HG.a1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
                             (R0.HG.eA {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
    Ξ02 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ = KG0.ttˢ
    Ξ02 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      KG0.rs (Ξ02mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (Ξ02 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
             (G0g.k0 (Ξ02c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.k1 (Ξ02c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.ke (Ξ02c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
