{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Each edge of the third face {0,1,3}, taken from a given triangle and read
-- back, is the edge that the given triangle started from, at every level.
--
-- This is Horns.Step05, Step08, and Step10 for the face {0,1,3}, for any
-- graph chain; the proof is by induction on the level.
--
-- The edges {0,1}, {0,3}, {1,3} of the third face {0,1,3} are, by the
-- horn, edges of the three given faces: {0,1,2}'s e01, {0,2,3}'s e02,
-- and {1,2,3}'s e02.  Reading them with the face {0,1,3}'s edge readings
-- (Chain3.Step30.uM, Links.Step03.L.ψB, then HG's values):
--
--   Rυ        the given face's edge data against edge data of the face
--             013, level by level (ContextWedges.Step11's Rs: each value one
--             level up is a coercion of the other);
--   uniqυ     two edge data of the face 013 related to one given edge
--             data are equal (outer; Horns.Step15.ustep);
--   Ξυc, Ξυmv, Ξυ   as Horns.Step10's: the given face's builder closure,
--             restricted to the edge and read, is related to the face's
--             given edge data, by level induction (level 0 by ⊤ η).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step34 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; _≡ᶠ_ ; reflᶠ ; apᶠ)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e01 ; e02 ; e12)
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
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step02 as E1
import Cayley.Comparison.Cube.ContextWedges.Step06 as KC3F2
import Cayley.Comparison.Cube.ContextWedges.Step26 as KCE3
import Cayley.Comparison.Cube.ContextWedges.Step07 as KC3F3
import Cayley.Comparison.Cube.Chain3.Step33 as KLX2
import Cayley.Comparison.Cube.ContextWedges.Step08 as KC3F4
import Cayley.Comparison.Cube.ContextWedges.Step27 as KCE4
import Cayley.Comparison.Cube.ContextWedges.Step11 as KG0
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step15 as M0
import Cayley.Comparison.Cube.Chain3.Step30 as Q1
import Cayley.Comparison.Cube.Chain3.Step32 as Q3

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  module G0 = KG0.St X c Hv mv lc lm cmp lcmp
  -- the reader's names are Chain3.Step32's own (no module copies), so
  -- that its lemmas meet the relations at names, not at whnf
  CB : (i : ℕʷ) → _
  CB i = Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)

  -- {0,1}: the face {0,1,2}'s (y₁, y₂, y₁₂) against the face 013's
  -- (z₁, z₂, z₁₂), level by level
  R01 : (i : ℕʷ) (y : FL2.c₁ (G0.CD i)) (y' : FL2.c₂ (G0.CD i)) (yₑ : FL2.c₁₂ (G0.CD i) y y')
        (z : FL2.c₁ (CB i)) (z' : FL2.c₂ (CB i)) (zₑ : FL2.c₁₂ (CB i) z z') → SSet₁
  R01 zeroʷ    y y' yₑ z z' zₑ = KG0.⊤ˢ
  R01 (sucʷ i) y y' yₑ z z' zₑ =
    KG0.Rs (R01 i (fst y) (fst y') (fst yₑ) (fst z) (fst z') (fst zₑ)) (snd y) (snd z) (snd y') (snd z') (snd yₑ) (snd zₑ)

  uniq01 : (i : ℕʷ) {y : _} {y' : _} {yₑ : _} (a : FL2.c₁ (CB i)) (b : FL2.c₂ (CB i)) (e : FL2.c₁₂ (CB i) a b)
           (a' : FL2.c₁ (CB i)) (b' : FL2.c₂ (CB i)) (e' : FL2.c₁₂ (CB i) a' b')
         → R01 i y y' yₑ a b e → R01 i y y' yₑ a' b' e' → _≡ᶠ_ {A = M0.T3 (FL2.c₁ (CB i)) (FL2.c₂ (CB i)) (FL2.c₁₂ (CB i))} (a , b , e) (a' , b' , e')
  uniq01 zeroʷ    a b e a' b' e' r r' = reflᶠ
  uniq01 (sucʷ i) a b e a' b' e' r r' =
    M0.ustep (uniq01 i (fst a) (fst b) (fst e) (fst a') (fst b') (fst e') (KG0.below r) (KG0.below r'))
             (c-inv (KG0.c0 r)) (c-inv (KG0.c0 r')) (c-inv (KG0.c1 r)) (c-inv (KG0.c1 r')) (c-inv (KG0.ce r)) (c-inv (KG0.ce r'))

  -- {0,3}: the face {0,2,3}'s (y₁, y₃, y₁₃) against the face 013's
  -- (z₁, z₃, z₁₃), level by level
  R03 : (i : ℕʷ) (y : FL2.c₁ (G0.CA i)) (y' : FL2.c₃ (G0.CA i)) (yₑ : FL2.c₁₃ (G0.CA i) y y')
        (z : FL2.c₁ (CB i)) (z' : FL2.c₃ (CB i)) (zₑ : FL2.c₁₃ (CB i) z z') → SSet₁
  R03 zeroʷ    y y' yₑ z z' zₑ = KG0.⊤ˢ
  R03 (sucʷ i) y y' yₑ z z' zₑ =
    KG0.Rs (R03 i (fst y) (fst y') (fst yₑ) (fst z) (fst z') (fst zₑ)) (snd y) (snd z) (snd y') (snd z') (snd yₑ) (snd zₑ)

  uniq03 : (i : ℕʷ) {y : _} {y' : _} {yₑ : _} (a : FL2.c₁ (CB i)) (b : FL2.c₃ (CB i)) (e : FL2.c₁₃ (CB i) a b)
           (a' : FL2.c₁ (CB i)) (b' : FL2.c₃ (CB i)) (e' : FL2.c₁₃ (CB i) a' b')
         → R03 i y y' yₑ a b e → R03 i y y' yₑ a' b' e' → _≡ᶠ_ {A = M0.T3 (FL2.c₁ (CB i)) (FL2.c₃ (CB i)) (FL2.c₁₃ (CB i))} (a , b , e) (a' , b' , e')
  uniq03 zeroʷ    a b e a' b' e' r r' = reflᶠ
  uniq03 (sucʷ i) a b e a' b' e' r r' =
    M0.ustep (uniq03 i (fst a) (fst b) (fst e) (fst a') (fst b') (fst e') (KG0.below r) (KG0.below r'))
             (c-inv (KG0.c0 r)) (c-inv (KG0.c0 r')) (c-inv (KG0.c1 r)) (c-inv (KG0.c1 r')) (c-inv (KG0.ce r)) (c-inv (KG0.ce r'))

  -- {1,3}: the face {1,2,3}'s (y₁, y₃, y₁₃) against the face 013's
  -- (z₂, z₃, z₂₃), level by level
  R13 : (i : ℕʷ) (y : FL2.c₁ (G0.CN i)) (y' : FL2.c₃ (G0.CN i)) (yₑ : FL2.c₁₃ (G0.CN i) y y')
        (z : FL2.c₂ (CB i)) (z' : FL2.c₃ (CB i)) (zₑ : FL2.c₂₃ (CB i) z z') → SSet₁
  R13 zeroʷ    y y' yₑ z z' zₑ = KG0.⊤ˢ
  R13 (sucʷ i) y y' yₑ z z' zₑ =
    KG0.Rs (R13 i (fst y) (fst y') (fst yₑ) (fst z) (fst z') (fst zₑ)) (snd y) (snd z) (snd y') (snd z') (snd yₑ) (snd zₑ)

  uniq13 : (i : ℕʷ) {y : _} {y' : _} {yₑ : _} (a : FL2.c₂ (CB i)) (b : FL2.c₃ (CB i)) (e : FL2.c₂₃ (CB i) a b)
           (a' : FL2.c₂ (CB i)) (b' : FL2.c₃ (CB i)) (e' : FL2.c₂₃ (CB i) a' b')
         → R13 i y y' yₑ a b e → R13 i y y' yₑ a' b' e' → _≡ᶠ_ {A = M0.T3 (FL2.c₂ (CB i)) (FL2.c₃ (CB i)) (FL2.c₂₃ (CB i))} (a , b , e) (a' , b' , e')
  uniq13 zeroʷ    a b e a' b' e' r r' = reflᶠ
  uniq13 (sucʷ i) a b e a' b' e' r r' =
    M0.ustep (uniq13 i (fst a) (fst b) (fst e) (fst a') (fst b') (fst e') (KG0.below r) (KG0.below r'))
             (c-inv (KG0.c0 r)) (c-inv (KG0.c0 r')) (c-inv (KG0.c1 r)) (c-inv (KG0.c1 r')) (c-inv (KG0.ce r)) (c-inv (KG0.ce r'))

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module G0N = KG0.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    ------------------------------------------------------------------
    -- {0,1}: the face {0,1,2}'s e01, read by the face 013's ψN01.
    module Fl01 = KCE3.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module Fs01 = KC3F2.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    Ξ01c : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CD (sucʷ i))) (y₂ : FL2.c₂ (G0.CD (sucʷ i))) (y₃ : FL2.c₃ (G0.CD (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CD (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → _
    Ξ01c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      G0g.co3 (c-∘ (c-inv (E1.tV0 (Fl01.labe01 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ01lab0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tV1 (Fl01.labe01 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ01lab1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tE (Fl01.labe01 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ01labE X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))

    Ξ01mv : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CD (sucʷ i))) (y₂ : FL2.c₂ (G0.CD (sucʷ i))) (y₃ : FL2.c₃ (G0.CD (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CD (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → R01 i (fst y₁) (fst y₂) (fst y₁₂)
             (Q3.FY.L.HG.a0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
             (Q3.FY.L.HG.a1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
             (Q3.FY.L.HG.eA X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
          → R01 i (fst y₁) (fst y₂) (fst y₁₂)
             (fst (Q3.FY.L.HG.a0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
             (fst (Q3.FY.L.HG.a1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
             (fst (Q3.FY.L.HG.eA X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
    Ξ01mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ r =
      Q3.FY.AtN.lv01 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (R01 i (fst y₁) (fst y₂) (fst y₁₂)) (res N4 (G0N.MG (sucʷ i)) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
              (apᶠ (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01) (Fs01.ptfibᶠ (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) r

    Ξ01 : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CD i)) (y₂ : FL2.c₂ (G0.CD i)) (y₃ : FL2.c₃ (G0.CD i))
          (y₁₂ : FL2.c₁₂ (G0.CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD i) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
        → R01 i y₁ y₂ y₁₂
             (Q3.FY.L.HG.a0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (Q3.FY.L.HG.a1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (Q3.FY.L.HG.eA X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB01 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e01 (Γₖ i) (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
    Ξ01 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ = KG0.ttˢ
    Ξ01 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      KG0.rs (Ξ01mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (Ξ01 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
             (G0g.k0 (Ξ01c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.k1 (Ξ01c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.ke (Ξ01c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))

    ------------------------------------------------------------------
    -- {0,3}: the face {0,2,3}'s e02, read by the face 013's ψN02.
    module Fl03 = KLX2.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module Fs03 = KC3F3.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    Ξ03c : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CA (sucʷ i))) (y₂ : FL2.c₂ (G0.CA (sucʷ i))) (y₃ : FL2.c₃ (G0.CA (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CA (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CA (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CA (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CA (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → _
    Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      G0g.co3 (c-∘ (c-inv (E1.tV0 (Fl03.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ02lab0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tV1 (Fl03.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ02lab1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tE (Fl03.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ02labE X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))

    Ξ03mv : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CA (sucʷ i))) (y₂ : FL2.c₂ (G0.CA (sucʷ i))) (y₃ : FL2.c₃ (G0.CA (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CA (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CA (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CA (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CA (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → R03 i (fst y₁) (fst y₃) (fst y₁₃)
             (Q3.FY.L.HG.b0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ i) (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
             (Q3.FY.L.HG.b1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ i) (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
             (Q3.FY.L.HG.eB X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ i) (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
          → R03 i (fst y₁) (fst y₃) (fst y₁₃)
             (fst (Q3.FY.L.HG.b0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
             (fst (Q3.FY.L.HG.b1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
             (fst (Q3.FY.L.HG.eB X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
    Ξ03mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ r =
      Q3.FY.AtN.lv02 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (R03 i (fst y₁) (fst y₃) (fst y₁₃)) (res N4 (G0N.MG (sucʷ i)) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
              (apᶠ (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02) (Fs03.ptfibᶠ (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) r

    Ξ03 : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CA i)) (y₂ : FL2.c₂ (G0.CA i)) (y₃ : FL2.c₃ (G0.CA i))
          (y₁₂ : FL2.c₁₂ (G0.CA i) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CA i) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CA i) y₁ y₃)
          (yᵀ : FL2.cT (G0.CA i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
        → R03 i y₁ y₃ y₁₃
             (Q3.FY.L.HG.b0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ i) (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (Q3.FY.L.HG.b1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ i) (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (Q3.FY.L.HG.eB X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB02 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e02 (Γₖ i) (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
    Ξ03 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ = KG0.ttˢ
    Ξ03 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      KG0.rs (Ξ03mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (Ξ03 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
             (G0g.k0 (Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.k1 (Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.ke (Ξ03c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))

    ------------------------------------------------------------------
    -- {1,3}: the face {1,2,3}'s e02, read by the face 013's ψN12.
    module Fl13 = KCE4.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module Fs13 = KC3F4.Fa.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    Ξ13c : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CN (sucʷ i))) (y₂ : FL2.c₂ (G0.CN (sucʷ i))) (y₃ : FL2.c₃ (G0.CN (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CN (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CN (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CN (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CN (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → _
    Ξ13c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      G0g.co3 (c-∘ (c-inv (E1.tV0 (Fl13.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ12lab0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tV1 (Fl13.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ12lab1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))
              (c-∘ (c-inv (E1.tE (Fl13.labe02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))) (Q3.FY.AtN.ψ12labE X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))

    Ξ13mv : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CN (sucʷ i))) (y₂ : FL2.c₂ (G0.CN (sucʷ i))) (y₃ : FL2.c₃ (G0.CN (sucʷ i)))
          (y₁₂ : FL2.c₁₂ (G0.CN (sucʷ i)) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CN (sucʷ i)) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CN (sucʷ i)) y₁ y₃)
          (yᵀ : FL2.cT (G0.CN (sucʷ i)) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → R13 i (fst y₁) (fst y₃) (fst y₁₃)
             (Q3.FY.L.HG.c0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
             (Q3.FY.L.HG.c1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
             (Q3.FY.L.HG.eC X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))))))
          → R13 i (fst y₁) (fst y₃) (fst y₁₃)
             (fst (Q3.FY.L.HG.c0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
             (fst (Q3.FY.L.HG.c1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
             (fst (Q3.FY.L.HG.eC X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i))) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ (sucʷ i)) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ (sucʷ i)) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))))))
    Ξ13mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ r =
      Q3.FY.AtN.lv12 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (Aₖ i) (R13 i (fst y₁) (fst y₃) (fst y₁₃)) (res N4 (G0N.MG (sucʷ i)) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
              (apᶠ (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02) (Fs13.ptfibᶠ (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) r

    Ξ13 : (i : ℕʷ) (y₁ : FL2.c₁ (G0.CN i)) (y₂ : FL2.c₂ (G0.CN i)) (y₃ : FL2.c₃ (G0.CN i))
          (y₁₂ : FL2.c₁₂ (G0.CN i) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CN i) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CN i) y₁ y₃)
          (yᵀ : FL2.cT (G0.CN i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
        → R13 i y₁ y₃ y₁₃
             (Q3.FY.L.HG.c0 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (Q3.FY.L.HG.c1 X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
             (Q3.FY.L.HG.eC X c Hv mv lc lm cmp lcmp {Q3.FY.L.Cxg X c Hv mv lc lm cmp lcmp (Γₖ i)} (Q3.FY.L.Cg X c Hv mv lc lm cmp lcmp (Γₖ i)) (Q3.FY.L.ψB12 X c Hv mv lc lm cmp lcmp (Γₖ i) (Q1.FY.AtN.uM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose e12 (Γₖ i) (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)))))
    Ξ13 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ = KG0.ttˢ
    Ξ13 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ =
      KG0.rs (Ξ13mv i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (Ξ13 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
             (G0g.k0 (Ξ13c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.k1 (Ξ13c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) (G0g.ke (Ξ13c i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
