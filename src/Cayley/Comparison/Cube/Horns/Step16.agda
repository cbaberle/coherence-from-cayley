{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At any graph chain, lower data glued from the readings of three built
-- faces are the naturality data from which the faces were built.
--
-- This joins the three edges of Ξ (Step05, Step08, Step10).
--
-- Step05's Ξ02, Step10's Ξ03, and Step08's Ξ23 relate, level by level, the
-- values read off a face builder's restricted closure to the builder's own
-- data (R02, R03, R23).  Hence:
--
--   uniq02, uniq03, uniq23   two triples of the face 023's values (two
--               vertices and the edge over them) related to the same
--               builder data are equal (outer), by level induction: level
--               0 by ⊤ η, the step Horns.Step15.ustep;
--   ΞG          the reading HG.F of the edges {0,2} (face 012's builder at
--               y), {0,3} (face 013's at w), and {2,3} (face 123's at z),
--               glued by any strongly IsO vertex paths, is the lower data g
--               related to y, w, z (outer; Step15.Glue.glue).
--
-- The third face itself does not enter: only g's six components do.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step16 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; _≡ᶠ_ ; reflᶠ)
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
import Cayley.Comparison.Cube.ContextWedges.Step11 as KG0
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Links.Step04 as LR1
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.Reindexing using (c-inv)
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs)
import Cayley.Comparison.Cube.Horns.Step05 as E4
import Cayley.Comparison.Cube.Horns.Step08 as F2
import Cayley.Comparison.Cube.Horns.Step10 as F4g
import Cayley.Comparison.Cube.Horns.Step15 as M0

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
  module F4 = F4g.FY X c Hv mv lc lm cmp lcmp

  ----------------------------------------------------------------------
  -- Two values of the face 023 related to the same builder data are
  -- equal, at every level.

  uniq02 : (i : ℕʷ) {b₀ : _} {b₁ : _} {bₑ : _}
           (a : FL2.c₁ (G0.CA i)) (b : FL2.c₂ (G0.CA i)) (e : FL2.c₁₂ (G0.CA i) a b)
           (a' : FL2.c₁ (G0.CA i)) (b' : FL2.c₂ (G0.CA i)) (e' : FL2.c₁₂ (G0.CA i) a' b')
         → G0.R02 i b₀ b₁ bₑ a b e → G0.R02 i b₀ b₁ bₑ a' b' e'
         → _≡ᶠ_ {A = M0.T3 (FL2.c₁ (G0.CA i)) (FL2.c₂ (G0.CA i)) (FL2.c₁₂ (G0.CA i))} (a , b , e) (a' , b' , e')
  uniq02 zeroʷ    a b e a' b' e' r r' = reflᶠ
  uniq02 (sucʷ i) a b e a' b' e' r r' =
    M0.ustep (uniq02 i (fst a) (fst b) (fst e) (fst a') (fst b') (fst e') (KG0.below r) (KG0.below r'))
             (c-inv (KG0.c0 r)) (c-inv (KG0.c0 r')) (c-inv (KG0.c1 r)) (c-inv (KG0.c1 r')) (c-inv (KG0.ce r)) (c-inv (KG0.ce r'))

  uniq03 : (i : ℕʷ) {b₀ : _} {b₁ : _} {bₑ : _}
           (a : FL2.c₁ (G0.CA i)) (b : FL2.c₃ (G0.CA i)) (e : FL2.c₁₃ (G0.CA i) a b)
           (a' : FL2.c₁ (G0.CA i)) (b' : FL2.c₃ (G0.CA i)) (e' : FL2.c₁₃ (G0.CA i) a' b')
         → F4.R03 i b₀ b₁ bₑ a b e → F4.R03 i b₀ b₁ bₑ a' b' e'
         → _≡ᶠ_ {A = M0.T3 (FL2.c₁ (G0.CA i)) (FL2.c₃ (G0.CA i)) (FL2.c₁₃ (G0.CA i))} (a , b , e) (a' , b' , e')
  uniq03 zeroʷ    a b e a' b' e' r r' = reflᶠ
  uniq03 (sucʷ i) a b e a' b' e' r r' =
    M0.ustep (uniq03 i (fst a) (fst b) (fst e) (fst a') (fst b') (fst e') (KG0.below r) (KG0.below r'))
             (c-inv (KG0.c0 r)) (c-inv (KG0.c0 r')) (c-inv (KG0.c1 r)) (c-inv (KG0.c1 r')) (c-inv (KG0.ce r)) (c-inv (KG0.ce r'))

  uniq23 : (i : ℕʷ) {b₀ : _} {b₁ : _} {bₑ : _}
           (a : FL2.c₂ (G0.CA i)) (b : FL2.c₃ (G0.CA i)) (e : FL2.c₂₃ (G0.CA i) a b)
           (a' : FL2.c₂ (G0.CA i)) (b' : FL2.c₃ (G0.CA i)) (e' : FL2.c₂₃ (G0.CA i) a' b')
         → G0.R23 i a b e b₀ b₁ bₑ → G0.R23 i a' b' e' b₀ b₁ bₑ
         → _≡ᶠ_ {A = M0.T3 (FL2.c₂ (G0.CA i)) (FL2.c₃ (G0.CA i)) (FL2.c₂₃ (G0.CA i))} (a , b , e) (a' , b' , e')
  uniq23 zeroʷ    a b e a' b' e' r r' = reflᶠ
  uniq23 (sucʷ i) a b e a' b' e' r r' =
    M0.ustep (uniq23 i (fst a) (fst b) (fst e) (fst a') (fst b') (fst e') (KG0.below r) (KG0.below r'))
             (KG0.c0 r) (KG0.c0 r') (KG0.c1 r) (KG0.c1 r') (KG0.ce r) (KG0.ce r')

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module N1 = LR1.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module G0N = KG0.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module F4N = F4g.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module E4N = E4.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module F2N = F2.FY.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    -- the reading of three builders' edges, glued along strongly IsO
    -- vertex paths, is the given lower data
    ΞG : (i : ℕʷ)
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
        → (h0 : (R0.HG.b0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (F4N.ptB i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)))) ≡ (R0.HG.a0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
          (h2 : (R0.HG.a1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))) ≡ (R0.HG.c0 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))))
          (h3 : (R0.HG.b1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (F4N.ptB i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)))) ≡ (R0.HG.c1 {Cxf (Γₖ i)} (CC (Γₖ i)) (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))))
        → IsOs h0 → IsOs h2 → IsOs h3
        → R0.HG.F {Cxf (Γₖ i)} (CC (Γₖ i)) ((N1.ψN01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e02 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) , (N1.ψN02 (Γₖ i) (res N4 (G0N.MG i) (s013 ⊙ᵉ σ₂) e02 (F4N.ptB i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ))) , (N1.ψN12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e12 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ))) , h0 , h2 , h3) ≡ᶠ (g₂ , g₃ , g₂₃ , g₁ , g₁₂ , g₁₃)
    ΞG i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r02 r03 r23 h0 h2 h3 i0 i2 i3 =
      M0.Glue.glue (FL2.c₂₃ (G0.CA i)) (FL2.c₁₂ (G0.CA i)) (FL2.c₁₃ (G0.CA i))
        (uniq02 i _ _ _ _ _ _ (E4N.Ξ02 i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) r02)
        (uniq03 i _ _ _ _ _ _ (F4N.Ξ03 i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ) r03)
        (uniq23 i _ _ _ _ _ _ (F2N.Ξ23 i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ) r23)
        i0 i2 i3
