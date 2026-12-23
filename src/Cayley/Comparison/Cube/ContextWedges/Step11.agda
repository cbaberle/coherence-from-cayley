{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For chain 3's face pattern, two faces built from related naturality data
-- agree at their shared edge, at every level.
--
-- The induction is on the level: a relation between the two faces' data that
-- matches the values at the edge gives an outer equality of the restricted
-- closures.
--
-- At ContextWedges.Step10.St.AtN (one nose for the faces {0,1,2}, {0,2,3},
-- {1,2,3} of a graph chain), at every level i of the signature tower:
--
--   R12, R23, R02   the two faces' data at an edge are related at every
--                   level: level by level, each of the three
--                   values (the two vertices and the edge) of one face
--                   is a coercion of the other's (CoeOf; outer);
--   Ag12, Ag23, Ag02
--                   over related data, the two faces' closures (the
--                   builder followed by F′) restricted to the shared
--                   edge are equal (outer): at level 0 by ⊤ η at the
--                   empty context, at level suc i by Step10's steps
--                   over the level below;
--   MG, AgG12, AgG23, AgG02
--                   the same in the spelling of the chain's model that the
--                   builder's closures use.  The change of spelling is made
--                   here, at a general chain, where it is cheap.
--
-- The faces' data may type the shared values differently (at {0,2} they do,
-- on a general chain): R only relates them by coercions.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step11 where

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
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table012 using (s012)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.ContextWedges.Step05 as K0
import Cayley.Comparison.Cube.Readings.Step13 as RD
import Cayley.Comparison.Cube.Readings.Step05 as FY1
import Cayley.Comparison.Cube.ContextWedges.Step10 as F6

-- A coercion of a point to itself.
crefl : {A : Set} (x : A) → CoeOf x x
crefl x = cmk reflᶠ reflᶠ

record ⊤ˢ : SSet₁ where
  constructor ttˢ

-- One level of a relation: the level below, and three coercions.
record Rs (r : SSet₁) {A₀ B₀ A₁ B₁ Aₑ Bₑ : Set} (a₀ : A₀) (b₀ : B₀) (a₁ : A₁) (b₁ : B₁) (aₑ : Aₑ) (bₑ : Bₑ) : SSet₁ where
  constructor rs
  field
    below : r
    c0    : CoeOf a₀ b₀
    c1    : CoeOf a₁ b₁
    ce    : CoeOf aₑ bₑ
open Rs public

module St (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  -- the three faces' FL₂ contexts at level i
  CD : (i : ℕʷ) → _
  CD i = K0.GI012.CxF X c Hv mv lc lm cmp lcmp (Γₖ i)

  CA : (i : ℕʷ) → _
  CA i = FY1.GI3.CxF X c Hv mv lc lm cmp lcmp (Γₖ i)

  CN : (i : ℕʷ) → _
  CN i = GI.CxF X c Hv mv lc lm cmp lcmp (Γₖ i)

  -- {1,2}: the face 012's (y₂, y₃, y₂₃) against the face 123's (z₁, z₂, z₁₂)
  R12 : (i : ℕʷ) (y₂ : FL2.c₂ (CD i)) (y₃ : FL2.c₃ (CD i)) (y₂₃ : FL2.c₂₃ (CD i) y₂ y₃)
        (z₁ : FL2.c₁ (CN i)) (z₂ : FL2.c₂ (CN i)) (z₁₂ : FL2.c₁₂ (CN i) z₁ z₂) → SSet₁
  R12 zeroʷ    y₂ y₃ y₂₃ z₁ z₂ z₁₂ = ⊤ˢ
  R12 (sucʷ i) y₂ y₃ y₂₃ z₁ z₂ z₁₂ =
    Rs (R12 i (fst y₂) (fst y₃) (fst y₂₃) (fst z₁) (fst z₂) (fst z₁₂)) (snd y₂) (snd z₁) (snd y₃) (snd z₂) (snd y₂₃) (snd z₁₂)

  -- {2,3}: the face 023's (y₂, y₃, y₂₃) against the face 123's (z₂, z₃, z₂₃)
  R23 : (i : ℕʷ) (y₂ : FL2.c₂ (CA i)) (y₃ : FL2.c₃ (CA i)) (y₂₃ : FL2.c₂₃ (CA i) y₂ y₃)
        (z₂ : FL2.c₂ (CN i)) (z₃ : FL2.c₃ (CN i)) (z₂₃ : FL2.c₂₃ (CN i) z₂ z₃) → SSet₁
  R23 zeroʷ    y₂ y₃ y₂₃ z₂ z₃ z₂₃ = ⊤ˢ
  R23 (sucʷ i) y₂ y₃ y₂₃ z₂ z₃ z₂₃ =
    Rs (R23 i (fst y₂) (fst y₃) (fst y₂₃) (fst z₂) (fst z₃) (fst z₂₃)) (snd y₂) (snd z₂) (snd y₃) (snd z₃) (snd y₂₃) (snd z₂₃)

  -- {0,2}: the face 012's (y₁, y₃, y₁₃) against the face 023's (z₁, z₂, z₁₂)
  R02 : (i : ℕʷ) (y₁ : FL2.c₁ (CD i)) (y₃ : FL2.c₃ (CD i)) (y₁₃ : FL2.c₁₃ (CD i) y₁ y₃)
        (z₁ : FL2.c₁ (CA i)) (z₂ : FL2.c₂ (CA i)) (z₁₂ : FL2.c₁₂ (CA i) z₁ z₂) → SSet₁
  R02 zeroʷ    y₁ y₃ y₁₃ z₁ z₂ z₁₂ = ⊤ˢ
  R02 (sucʷ i) y₁ y₃ y₁₃ z₁ z₂ z₁₂ =
    Rs (R02 i (fst y₁) (fst y₃) (fst y₁₃) (fst z₁) (fst z₂) (fst z₁₂)) (snd y₁) (snd z₁) (snd y₃) (snd z₂) (snd y₁₃) (snd z₁₂)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module S6 = F6.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    ptD : (i : ℕʷ) → _
    ptD i = K0.GI012.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)

    ptA : (i : ℕʷ) → _
    ptA i = FY1.GI3.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)

    ptX : (i : ℕʷ) → _
    ptX i = RD.GN.AtN.ptN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)

    Ag12 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CD i)) (y₂ : FL2.c₂ (CD i)) (y₃ : FL2.c₃ (CD i))
           (y₁₂ : FL2.c₁₂ (CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CD i) y₁ y₃)
           (yᵀ : FL2.cT (CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CN i)) (z₂ : FL2.c₂ (CN i)) (z₃ : FL2.c₃ (CN i))
           (z₁₂ : FL2.c₁₂ (CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CN i) z₁ z₃)
           (zᵀ : FL2.cT (CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R12 i y₂ y₃ y₂₃ z₁ z₂ z₁₂
         → res N4 (S6.D.G (Γₖ i)) (s012 ⊙ᵉ σ₂) e12 (ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (S6.N.G (Γₖ i)) (s123 ⊙ᵉ σ₂) e01 (ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    Ag12 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r = reflᶠ
    Ag12 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r =
      S6.step12 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ
        (Ag12 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ) (below r))
        (c0 r) (c1 r) (ce r) (crefl (snd z₁)) (crefl (snd z₂)) (crefl (snd z₁₂))

    Ag23 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CA i)) (y₂ : FL2.c₂ (CA i)) (y₃ : FL2.c₃ (CA i))
           (y₁₂ : FL2.c₁₂ (CA i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CA i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CA i) y₁ y₃)
           (yᵀ : FL2.cT (CA i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CN i)) (z₂ : FL2.c₂ (CN i)) (z₃ : FL2.c₃ (CN i))
           (z₁₂ : FL2.c₁₂ (CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CN i) z₁ z₃)
           (zᵀ : FL2.cT (CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R23 i y₂ y₃ y₂₃ z₂ z₃ z₂₃
         → res N4 (S6.A′.G (Γₖ i)) (s023 ⊙ᵉ σ₂) e12 (ptA i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (S6.N.G (Γₖ i)) (s123 ⊙ᵉ σ₂) e12 (ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    Ag23 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r = reflᶠ
    Ag23 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r =
      S6.step23 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ
        (Ag23 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ) (below r))
        (c0 r) (c1 r) (ce r) (crefl (snd z₂)) (crefl (snd z₃)) (crefl (snd z₂₃))

    Ag02 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CD i)) (y₂ : FL2.c₂ (CD i)) (y₃ : FL2.c₃ (CD i))
           (y₁₂ : FL2.c₁₂ (CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CD i) y₁ y₃)
           (yᵀ : FL2.cT (CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CA i)) (z₂ : FL2.c₂ (CA i)) (z₃ : FL2.c₃ (CA i))
           (z₁₂ : FL2.c₁₂ (CA i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CA i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CA i) z₁ z₃)
           (zᵀ : FL2.cT (CA i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R02 i y₁ y₃ y₁₃ z₁ z₂ z₁₂
         → res N4 (S6.D.G (Γₖ i)) (s012 ⊙ᵉ σ₂) e02 (ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (S6.A′.G (Γₖ i)) (s023 ⊙ᵉ σ₂) e01 (ptA i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    Ag02 zeroʷ    y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r = reflᶠ
    Ag02 (sucʷ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r =
      S6.step02 (Γₖ i) (Aₖ i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ
        (Ag02 i (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                (fst z₁) (fst z₂) (fst z₃) (fst z₁₂) (fst z₂₃) (fst z₁₃) (fst zᵀ) (below r))
        (c0 r) (c1 r) (ce r) (crefl (snd z₁)) (crefl (snd z₂)) (crefl (snd z₁₂))

    -- The same in GI's spelling of the chain's K = 4 model (the spelling
    -- of the builder's closures, ContextWedges.Step05.GI012.AtN.ptN's type):
    -- the change of spelling from FaceS's (F6's) is made here, at a
    -- generic chain.
    MG : (i : ℕʷ) → _
    MG i = IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γₖ i)

    AgG12 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CD i)) (y₂ : FL2.c₂ (CD i)) (y₃ : FL2.c₃ (CD i))
           (y₁₂ : FL2.c₁₂ (CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CD i) y₁ y₃)
           (yᵀ : FL2.cT (CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CN i)) (z₂ : FL2.c₂ (CN i)) (z₃ : FL2.c₃ (CN i))
           (z₁₂ : FL2.c₁₂ (CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CN i) z₁ z₃)
           (zᵀ : FL2.cT (CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R12 i y₂ y₃ y₂₃ z₁ z₂ z₁₂
         → res N4 (MG i) (s012 ⊙ᵉ σ₂) e12 (ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (MG i) (s123 ⊙ᵉ σ₂) e01 (ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    AgG12 = Ag12

    AgG23 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CA i)) (y₂ : FL2.c₂ (CA i)) (y₃ : FL2.c₃ (CA i))
           (y₁₂ : FL2.c₁₂ (CA i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CA i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CA i) y₁ y₃)
           (yᵀ : FL2.cT (CA i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CN i)) (z₂ : FL2.c₂ (CN i)) (z₃ : FL2.c₃ (CN i))
           (z₁₂ : FL2.c₁₂ (CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CN i) z₁ z₃)
           (zᵀ : FL2.cT (CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R23 i y₂ y₃ y₂₃ z₂ z₃ z₂₃
         → res N4 (MG i) (s023 ⊙ᵉ σ₂) e12 (ptA i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (MG i) (s123 ⊙ᵉ σ₂) e12 (ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    AgG23 = Ag23

    AgG02 : (i : ℕʷ)
           (y₁ : FL2.c₁ (CD i)) (y₂ : FL2.c₂ (CD i)) (y₃ : FL2.c₃ (CD i))
           (y₁₂ : FL2.c₁₂ (CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (CD i) y₁ y₃)
           (yᵀ : FL2.cT (CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           (z₁ : FL2.c₁ (CA i)) (z₂ : FL2.c₂ (CA i)) (z₃ : FL2.c₃ (CA i))
           (z₁₂ : FL2.c₁₂ (CA i) z₁ z₂) (z₂₃ : FL2.c₂₃ (CA i) z₂ z₃) (z₁₃ : FL2.c₁₃ (CA i) z₁ z₃)
           (zᵀ : FL2.cT (CA i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
         → R02 i y₁ y₃ y₁₃ z₁ z₂ z₁₂
         → res N4 (MG i) (s012 ⊙ᵉ σ₂) e02 (ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
           ≡ᶠ res N4 (MG i) (s023 ⊙ᵉ σ₂) e01 (ptA i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)
    AgG02 = Ag02
