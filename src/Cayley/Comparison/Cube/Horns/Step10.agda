{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edge {0,3} of any graph chain, reading back a built closure
-- returns, up to coercions, the naturality data that it was built from, at
-- every level.
--
-- This is Step05 at the third of the three edges of Ξ.
--
-- The edge {0,3} is face 013's e02 and face 023's e02.  The reading L reads
-- it through face 023's edge reading (ψN02, then Links.Step03.L.HG's b0, b1,
-- eB).  At the restriction to e02 of face 013's builder closure (from
-- naturality data y), the read values are related to y's {0,3} data by R03
-- (level by level, each a coercion):
--
--   R03        ContextWedges.Step11's relation at this edge: face 013's (y₁,
--              y₃, y₁₃) against face 023's (z₁, z₃, z₁₃), level by level,
--              each a coercion;
--   Ξ03c       the cell part at one level (suc i) alone: it mentions no
--              datum of the level below, and no third face;
--   Ξ03mv      the level-i relation moved to the first components one
--              level up (Horns.Step09's pv0, pv1, pve;
--              ContextWedges.Step16's ptfibᶠ);
--   Ξ03        level 0 by ⊤ η, level suc i from Ξ03mv and Ξ03c.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step10 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; apᶠ)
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
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table013 using (s013)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step02 as E1
import Cayley.Comparison.Cube.ContextWedges.Step16 as KF
import Cayley.Comparison.Cube.ContextWedges.Step11 as KG0
import Cayley.Comparison.Cube.ContextWedges.Step15 as M2
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Links.Step04 as LR1
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step09 as G3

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

  -- face 013's FL₂ contexts at level i
  CB : (i : ℕʷ) → _
  CB i = M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γₖ i)

  -- {0,3}: the face 013's (y₁, y₃, y₁₃) against the face 023's
  -- (z₁, z₃, z₁₃) (ContextWedges.Step11's R02 at this edge)
  R03 : (i : ℕʷ) (y₁ : FL2.c₁ (CB i)) (y₃ : FL2.c₃ (CB i)) (y₁₃ : FL2.c₁₃ (CB i) y₁ y₃)
        (z₁ : FL2.c₁ (G0.CA i)) (z₃ : FL2.c₃ (G0.CA i)) (z₁₃ : FL2.c₁₃ (G0.CA i) z₁ z₃) → SSet₁
  R03 zeroʷ    y₁ y₃ y₁₃ z₁ z₃ z₁₃ = KG0.⊤ˢ
  R03 (sucʷ i) y₁ y₃ y₁₃ z₁ z₃ z₁₃ =
    KG0.Rs (R03 i (fst y₁) (fst y₃) (fst y₁₃) (fst z₁) (fst z₃) (fst z₁₃)) (snd y₁) (snd z₁) (snd y₃) (snd z₃) (snd y₁₃) (snd z₁₃)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module N1 = LR1.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module Fs = KF.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module G0N = KG0.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module P3 = G3.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    -- face 013's builder closure at level i
    ptB : (i : ℕʷ) → _
    ptB i = M2.GI013.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)

    -- Ξ′ at {0,3}, the cell part, at one level (suc i) alone (no level-i
    -- datum, no third face)
    Ξ03c : (i : ℕʷ) (y₁ : FL2.c₁ (CB (sucʷ i))) (y₂ : FL2.c₂ (CB (sucʷ i))) (y₃ : FL2.c₃ (CB (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (CB (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CB (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CB (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (CB (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → _
    Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      G0g.co3 (c-∘ (c-inv (E1.tV0 (Fs.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.ψlab0 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tV1 (Fs.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.ψlab1 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tE (Fs.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.ψlabE (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))

    -- the level-i relation, moved to the first components at suc i (pv0,
    -- pv1, pve; the builder's fibredness ptfibᶠ)
    Ξ03mv : (i : ℕʷ) (y₁ : FL2.c₁ (CB (sucʷ i))) (y₂ : FL2.c₂ (CB (sucʷ i))) (y₃ : FL2.c₃ (CB (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (CB (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (CB (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (CB (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (CB (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → R03 i (fst y₁) (fst y₃) (fst y₁₃)
             (R0.HG.b0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (ptB i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))))
             (R0.HG.b1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (ptB i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))))
             (R0.HG.eB {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (ptB i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))))
          → R03 i (fst y₁) (fst y₃) (fst y₁₃)
             (fst (R0.HG.b0 {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN02 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (fst (R0.HG.b1 {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN02 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (fst (R0.HG.eB {Cxf (Γₖ (sucʷ i))} (CC (Γₖ (sucʷ i))) (N1.ψN02 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
    Ξ03mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ r =
      G0g.mvR (R03 i (fst y₁) (fst y₃) (fst y₁₃))
              (P3.pv0 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.pv1 (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (P3.pve (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s013 ⊙ᵉ σ₂) e02 (ptB (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))
              (G0g.tr1 (λ d → R03 i (fst y₁) (fst y₃) (fst y₁₃) (R0.HG.b0 {Cxf (Γₖ i)} (CC (Γₖ i)) (d)) (R0.HG.b1 {Cxf (Γₖ i)} (CC (Γₖ i)) (d)) (R0.HG.eB {Cxf (Γₖ i)} (CC (Γₖ i)) (d)))
                       (apᶠ (λ p → N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 p)) (Fs.ptfibᶠ (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
                       r)

    -- Ξ at {0,3}, at every level: level 0 by ⊤ η, level suc i from the
    -- level below (Ξ03mv) and the cell part (Ξ03c)
    Ξ03 : (i : ℕʷ) (y₁ : FL2.c₁ (CB i)) (y₂ : FL2.c₂ (CB i)) (y₃ : FL2.c₃ (CB i))
          (y₁₂ : FL2.c₁₂ (CB i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CB i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CB i) y₁ y₃)
          (yᵀ : FL2.cT (CB i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
        → R03 i y₁ y₃ y₁₃
             (R0.HG.b0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (ptB i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
             (R0.HG.b1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (ptB i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
             (R0.HG.eB {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (ptB i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
    Ξ03 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ = KG0.ttˢ
    Ξ03 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      KG0.rs (Ξ03mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (Ξ03 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
             (G0g.k0 (Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.k1 (Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.ke (Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
