{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At any graph chain, an extended horn whose edges come from built faces
-- reads back as the naturality data of those faces.
--
-- This is Step16 for the reading L₀ of Step13.  The edges may also be moved
-- along the identification of the 3-face with the identity, as the cube's
-- are.
--
--   MvL.mvL     a given horn has the edges {0,2}, {0,3} of the apex
--               readings (moved along the σ-identity p) and the edge {2,3}
--               of the base's (moved along another, p′), in another
--               spelling of the context tower (e).  A reading that takes
--               the value g at the unmoved edges for all strongly IsO
--               vertex paths takes it at the moved ones (outer K);
--   ΞL₀         Horns.Step16.ΞG for L₀: strongly IsO paths of vertex
--               closures give strongly IsO agreements g0, g2, g3.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step17 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; _≡ᶠ_)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (res)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table013 using (s013)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step11 as KG0
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs)
import Cayley.Comparison.Cube.Horns.Step10 as F4g
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; keep ; reflᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS)
open import Cayley.Comparison.Cube.ContextWedges.Step13 using (_≡¹_ ; refl¹ ; tr¹ ; module At)
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (isos-inn ; isos-∙ ; isos-sym ; isos-ap)
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3 ; δb3)
import Cayley.Comparison.Cube.Setup.TriangleEdges as Tw
import Cayley.Comparison.Cube.ContextWedges.Step31 as E7
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
import Cayley.Comparison.Cube.Horns.Step11 as GL0
import Cayley.Comparison.Cube.Horns.Step13 as GL2
import Cayley.Comparison.Cube.Horns.Step16 as M1

n3 : ℕᵉ
n3 = suc (suc (suc zero))

------------------------------------------------------------------------
-- A given horn: the edges {0,2}, {0,3} of the apex faces' readings
-- and the edge {2,3} of the base's, moved along the σ-identities (the
-- apex faces along p, the base along p′) and between two spellings of the
-- context tower.  A reading R of extended horns at σ = id3 that takes the
-- value g at the unmoved edges for all strongly IsO vertex paths takes it
-- at the moved ones.

module MvL (k : ℕᵉ) (Γ : CTw (suc k) n3) where

  EA : {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (σ : Thᵉ n3 n3) (p : σ ≡ᵉ id3) → CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01) → W0.At.E01 k Γ' σ
  EA {Γ'} e σ p c = W0.At.a01 k Γ' σ (At.mvD k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep Tw.e01)) e c))
  EB : {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (σ : Thᵉ n3 n3) (p : σ ≡ᵉ id3) → CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e02) → W0.At.E03 k Γ' σ
  EB {Γ'} e σ p c = W0.At.g03 k Γ' σ (E7.mvB k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep Tw.e02)) e c))
  EX : {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (σ : Thᵉ n3 n3) (p : σ ≡ᵉ id3) → CS (suc k) Γ (keep id3 ⊙ᵉ δb3) → GL0.At.E23 k Γ' σ
  EX {Γ'} e σ p c = GL0.At.b23 k Γ' σ (At.mvX k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ δb3)) e c))

  -- the unmoved edges
  EA₀ : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01) → W0.At.E01 k Γ id3
  EA₀ = res (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01) Tw.e02
  EB₀ : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e02) → W0.At.E03 k Γ id3
  EB₀ = res (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e02) Tw.e02
  EX₀ : CS (suc k) Γ (keep id3 ⊙ᵉ δb3) → GL0.At.E23 k Γ id3
  EX₀ = res (suc k) Γ (keep id3 ⊙ᵉ δb3) Tw.e12

  mvL : {B : Set} {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (R : GL0.At.H⁺ k Γ' id3 reflᵉ → B) (g₀ : B) (σ : Thᵉ n3 n3) (p p' : σ ≡ᵉ id3)
        (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e02)) (c'' : CS (suc k) Γ (keep id3 ⊙ᵉ δb3))
      → ((s : W0.At.v01 k Γ id3 (EA₀ c) ≡ W0.At.v03 k Γ id3 (EB₀ c')) (t2 : GL0.At.xa k Γ id3 (EA₀ c) ≡ GL0.At.xc k Γ id3 reflᵉ (EX₀ c''))
         (t3 : GL0.At.xb k Γ id3 (EB₀ c') ≡ GL0.At.xd k Γ id3 reflᵉ (EX₀ c''))
         → IsOs s → IsOs t2 → IsOs t3
         → R (tr¹ (λ G → GL0.At.H⁺ k G id3 reflᵉ) e ((EA₀ c , EB₀ c' , s) , EX₀ c'' , t2 , t3)) ≡ᶠ g₀)
      → {s : W0.At.v01 k Γ' σ (EA e σ p c) ≡ W0.At.v03 k Γ' σ (EB e σ p c')}
        {t2 : GL0.At.xa k Γ' σ (EA e σ p c) ≡ GL0.At.xc k Γ' σ p (EX e σ p' c'')}
        {t3 : GL0.At.xb k Γ' σ (EB e σ p c') ≡ GL0.At.xd k Γ' σ p (EX e σ p' c'')}
      → IsOs s → IsOs t2 → IsOs t3
      → R (GL0.At.mvH k Γ' σ p ((EA e σ p c , EB e σ p c' , s) , EX e σ p' c'' , t2 , t3)) ≡ᶠ g₀
  mvL refl¹ R g₀ .id3 reflᵉ reflᵉ c c' c'' K i0 i2 i3 = K _ _ _ i0 i2 i3

------------------------------------------------------------------------
-- Ξ for the reading L₀ of extended horns, at a graph chain.

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  module G0 = KG0.St X c Hv mv lc lm cmp lcmp

  module F4 = F4g.FY X c Hv mv lc lm cmp lcmp

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module G0N = KG0.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module F4N = F4g.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    module L2 = GL2.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module M1N = M1.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    -- L₀ of the horn of three builders' edges, glued by any strongly IsO
    -- vertex paths, is the given lower data related to the builders'
    ΞL₀ : (i : ℕʷ)
          (y₁ : FL2.c₁ (G0.CD i)) (y₂ : FL2.c₂ (G0.CD i)) (y₃ : FL2.c₃ (G0.CD i))
          (y₁₂ : FL2.c₁₂ (G0.CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD i) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          (w₁ : FL2.c₁ (F4.CB i)) (w₂ : FL2.c₂ (F4.CB i)) (w₃ : FL2.c₃ (F4.CB i))
          (w₁₂ : FL2.c₁₂ (F4.CB i) w₁ w₂) (w₂₃ : FL2.c₂₃ (F4.CB i) w₂ w₃) (w₁₃ : FL2.c₁₃ (F4.CB i) w₁ w₃)
          (wᵀ : FL2.cT (F4.CB i) w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
          (z₁ : FL2.c₁ (G0.CN i)) (z₂ : FL2.c₂ (G0.CN i)) (z₃ : FL2.c₃ (G0.CN i))
          (z₁₂ : FL2.c₁₂ (G0.CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (G0.CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (G0.CN i) z₁ z₃)
          (zᵀ : FL2.cT (G0.CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
          {g₂ : FL2.c₂ (G0.CA i)} {g₃ : FL2.c₃ (G0.CA i)} {g₂₃ : FL2.c₂₃ (G0.CA i) g₂ g₃}
          {g₁ : FL2.c₁ (G0.CA i)} {g₁₂ : FL2.c₁₂ (G0.CA i) g₁ g₂} {g₁₃ : FL2.c₁₃ (G0.CA i) g₁ g₃}
        → G0.R02 i y₁ y₃ y₁₃ g₁ g₂ g₁₂ → F4.R03 i w₁ w₃ w₁₃ g₁ g₃ g₁₃ → G0.R23 i g₂ g₃ g₂₃ z₂ z₃ z₂₃
        → (s : W0.At.v01 n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) ≡ W0.At.v03 n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (F4N.ptB i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)))
          (t2 : GL0.At.xa n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) ≡ GL0.At.xc n3 (G0N.MG i) id3 reflᵉ (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))
          (t3 : GL0.At.xb n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (F4N.ptB i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)) ≡ GL0.At.xd n3 (G0N.MG i) id3 reflᵉ (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))
        → IsOs s → IsOs t2 → IsOs t3
        → L2.L₀ (Γₖ i) (((res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) , (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (F4N.ptB i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)) , s) , (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)) , t2 , t3) ≡ᶠ (g₂ , g₃ , g₂₃ , g₁ , g₁₂ , g₁₃)
    ΞL₀ i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r02 r03 r23 s t2 t3 i0 i2 i3 =
      M1N.ΞG i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r02 r03 r23 _ _ _
        (isos-∙ (isos-inn _) (isos-∙ (isos-ap (L2.νN0 (Γₖ i)) (isos-sym i0)) (isos-sym (isos-inn _))))
        (isos-∙ (isos-inn _) (isos-∙ (isos-ap (L2.νN2 (Γₖ i)) i2) (isos-sym (isos-inn _))))
        (isos-∙ (isos-inn _) (isos-∙ (isos-ap (L2.νN3 (Γₖ i)) i3) (isos-sym (isos-inn _))))
