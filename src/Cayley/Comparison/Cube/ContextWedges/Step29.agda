{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the face pattern of chains 1 and 2, two faces built from related
-- naturality data agree at the edges {0,1} and {1,3}, at every level.
--
-- The third shared edge {1,2} is in Step11 (Ag12).
--
--   R01, R13      the two faces' data at the edge are related level by
--                 level (the level below and three coercions);
--   Ag01, Ag13    over related data, the two faces' closures restricted
--                 to the shared edge are equal (outer): ⊤ η at level 0,
--                 ContextWedges.Step28.step01, step13 at suc i;
--   MG, AgG01, AgG13
--                 the same in GI's spelling of the chain's K = 4 model.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step29 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; zero ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; _≡ᶠ_ ; reflᶠ)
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
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table013 using (s013)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step05 as K0
import Cayley.Comparison.Cube.ContextWedges.Step15 as M2
import Cayley.Comparison.Cube.Readings.Step13 as RD
import Cayley.Comparison.Cube.ContextWedges.Step10 as F6
open import Cayley.Comparison.Cube.ContextWedges.Step11 using (crefl ; ⊤ˢ ; Rs ; below ; c0 ; c1 ; ce)
import Cayley.Comparison.Cube.ContextWedges.Step28 as E5

module St (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  -- the three faces' FL₂ contexts at level i
  CD : (i : ℕʷ) → _
  CD i = K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γₖ i)

  CB : (i : ℕʷ) → _
  CB i = M2.GI013.CxF X c Hv mv lc lm cmp lcmp (Γₖ i)

  CN : (i : ℕʷ) → _
  CN i = GI.CxF X c Hv mv lc lm cmp lcmp (Γₖ i)

  -- {0,1}: the face 012's (y₁, y₂, y₁₂) against the face 013's (z₁, z₂, z₁₂)
  R01 : (i : ℕʷ) (y₁ : FL2.c₁ (CD i)) (y₂ : FL2.c₂ (CD i)) (y₁₂ : FL2.c₁₂ (CD i) y₁ y₂)
        (z₁ : FL2.c₁ (CB i)) (z₂ : FL2.c₂ (CB i)) (z₁₂ : FL2.c₁₂ (CB i) z₁ z₂) → SSet₁
  R01 zeroʷ    y₁ y₂ y₁₂ z₁ z₂ z₁₂ = ⊤ˢ
  R01 (sucʷ i) y₁ y₂ y₁₂ z₁ z₂ z₁₂ =
    Rs (R01 i (fst y₁) (fst y₂) (fst y₁₂) (fst z₁) (fst z₂) (fst z₁₂)) (snd y₁) (snd z₁) (snd y₂) (snd z₂) (snd y₁₂) (snd z₁₂)

  -- {1,3}: the face 013's (y₂, y₃, y₂₃) against the face 123's (z₁, z₃, z₁₃)
  R13 : (i : ℕʷ) (y₂ : FL2.c₂ (CB i)) (y₃ : FL2.c₃ (CB i)) (y₂₃ : FL2.c₂₃ (CB i) y₂ y₃)
        (z₁ : FL2.c₁ (CN i)) (z₃ : FL2.c₃ (CN i)) (z₁₃ : FL2.c₁₃ (CN i) z₁ z₃) → SSet₁
  R13 zeroʷ    y₂ y₃ y₂₃ z₁ z₃ z₁₃ = ⊤ˢ
  R13 (sucʷ i) y₂ y₃ y₂₃ z₁ z₃ z₁₃ =
    Rs (R13 i (fst y₂) (fst y₃) (fst y₂₃) (fst z₁) (fst z₃) (fst z₁₃)) (snd y₂) (snd z₁) (snd y₃) (snd z₃) (snd y₂₃) (snd z₁₃)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module S6 = F6.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose
    module S5 = E5.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    ptD : (i : ℕʷ) → _
    ptD i = K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)

    ptB : (i : ℕʷ) → _
    ptB i = M2.GI013.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)

    ptX : (i : ℕʷ) → _
    ptX i = RD.GN.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)

    Ag01 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CD i)) (y₂ : FL2.c₂ (CD i)) (y₃ : FL2.c₃ (CD i))
           (y₁₂ : FL2.c₁₂ (CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CD i) y₁ y₃)
           (yᵀ : FL2.cT (CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CB i)) (z₂ : FL2.c₂ (CB i)) (z₃ : FL2.c₃ (CB i))
           (z₁₂ : FL2.c₁₂ (CB i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CB i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CB i) z₁ z₃)
           (zᵀ : FL2.cT (CB i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R01 i y₁ y₂ y₁₂ z₁ z₂ z₁₂
         → res N4 (S6.D.G (Γₖ i)) (s012 ⊙ᵉ σ₂) e01 (ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (S5.B.G (Γₖ i)) (s013 ⊙ᵉ σ₂) e01 (ptB i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    Ag01 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r = reflᶠ
    Ag01 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r =
      S5.step01 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ
        (Ag01 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ) (below r))
        (c0 r) (c1 r) (ce r) (crefl (snd z₁)) (crefl (snd z₂)) (crefl (snd z₁₂))

    Ag13 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CB i)) (y₂ : FL2.c₂ (CB i)) (y₃ : FL2.c₃ (CB i))
           (y₁₂ : FL2.c₁₂ (CB i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CB i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CB i) y₁ y₃)
           (yᵀ : FL2.cT (CB i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CN i)) (z₂ : FL2.c₂ (CN i)) (z₃ : FL2.c₃ (CN i))
           (z₁₂ : FL2.c₁₂ (CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CN i) z₁ z₃)
           (zᵀ : FL2.cT (CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R13 i y₂ y₃ y₂₃ z₁ z₃ z₁₃
         → res N4 (S5.B.G (Γₖ i)) (s013 ⊙ᵉ σ₂) e12 (ptB i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (S6.N.G (Γₖ i)) (s123 ⊙ᵉ σ₂) e02 (ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    Ag13 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r = reflᶠ
    Ag13 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r =
      S5.step13 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ
        (Ag13 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ) (below r))
        (c0 r) (c1 r) (ce r) (crefl (snd z₁)) (crefl (snd z₃)) (crefl (snd z₁₃))

    -- The same in GI's spelling of the chain's K = 4 model (the spelling
    -- of the builder's closures), as G0's MG.
    MG : (i : ℕʷ) → _
    MG i = IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γₖ i)

    AgG01 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CD i)) (y₂ : FL2.c₂ (CD i)) (y₃ : FL2.c₃ (CD i))
           (y₁₂ : FL2.c₁₂ (CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CD i) y₁ y₃)
           (yᵀ : FL2.cT (CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CB i)) (z₂ : FL2.c₂ (CB i)) (z₃ : FL2.c₃ (CB i))
           (z₁₂ : FL2.c₁₂ (CB i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CB i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CB i) z₁ z₃)
           (zᵀ : FL2.cT (CB i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R01 i y₁ y₂ y₁₂ z₁ z₂ z₁₂
         → res N4 (MG i) (s012 ⊙ᵉ σ₂) e01 (ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (MG i) (s013 ⊙ᵉ σ₂) e01 (ptB i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    AgG01 = Ag01

    AgG13 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CB i)) (y₂ : FL2.c₂ (CB i)) (y₃ : FL2.c₃ (CB i))
           (y₁₂ : FL2.c₁₂ (CB i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CB i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CB i) y₁ y₃)
           (yᵀ : FL2.cT (CB i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CN i)) (z₂ : FL2.c₂ (CN i)) (z₃ : FL2.c₃ (CN i))
           (z₁₂ : FL2.c₁₂ (CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CN i) z₁ z₃)
           (zᵀ : FL2.cT (CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R13 i y₂ y₃ y₂₃ z₁ z₃ z₁₃
         → res N4 (MG i) (s013 ⊙ᵉ σ₂) e12 (ptB i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (MG i) (s123 ⊙ᵉ σ₂) e02 (ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    AgG13 = Ag13
