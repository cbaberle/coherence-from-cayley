{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The horn formed by the edges {0,1}, {0,3}, and {1,3} of three given
-- triangles, read back, is the given lower data of the face {0,1,3}.
--
-- This is Horns.Step16 and Horns.Step17 at the face {0,1,3}, for any graph
-- chain.
--
--   MvL.mvL     the horn's edges moved along the σ-identities and
--               between two spellings of the context tower (any reading);
--   selfLow     the opaque self-reading's lower data are those of
--               Chain3.Step30.rdBC (refl, selfΣ unfolded, at variable FL₂
--               data: at the face's own data the same refl runs past 80 s);
--   ΞL₀         at a graph chain, every level: L₀ (Chain3.Step37) of the
--               horn of the three builders' edges ({0,1,2}'s e01, {0,2,3}'s
--               e02, {1,2,3}'s e02), glued by any strongly IsO vertex
--               paths, is the lower data (g₁, g₂, g₃, g₁₂, g₂₃, g₁₃) of the
--               face {0,1,3} related to the builders' (Chain3.Step34's
--               R01, R03, R13): outer.  Horns.Step15.Glue.glue over the
--               Ξ and uniq of Chain3.Step34.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step38 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; Thᵉ ; zero ; suc ; keep ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module NvIx)
open NvIx using (e01 ; e02)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res)
open import Cayley.Comparison.Model.Terms using (DSec)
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
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs ; isos-inn ; isos-∙ ; isos-sym ; isos-ap)
open import Cayley.Comparison.Cube.ContextWedges.Step13 using (_≡¹_ ; refl¹ ; tr¹)
import Cayley.Comparison.Cube.Setup.TriangleEdges as Tw
import Cayley.Comparison.Cube.ContextWedges.Step11 as KG0
import Cayley.Comparison.Cube.ContextWedges.Step13 as G1
import Cayley.Comparison.Cube.ContextWedges.Step19 as T2
open T2 using (id3 ; δb3)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
open import Cayley.Comparison.Model.Contexts using (module LvlR)
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Chain3.Step27 as NA
import Cayley.Comparison.Cube.Horns.Step15 as M0
import Cayley.Comparison.Cube.Chain3.Step34 as Q4
import Cayley.Comparison.Cube.Chain3.Step36 as Q5
import Cayley.Comparison.Cube.Chain3.Step37 as Q6

n3 : ℕᵉ
n3 = suc (suc (suc zero))

module MvL (k : ℕᵉ) (Γ : CTw (suc k) n3) where

  EA : {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (σ : Thᵉ n3 n3) (p : σ ≡ᵉ id3) → CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01) → T2.At.E01 k Γ' σ
  EA {Γ'} e σ p c = T2.At.a01 k Γ' σ (G1.At.mvD k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep Tw.e01)) e c))
  EB : {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (σ : Thᵉ n3 n3) (p : σ ≡ᵉ id3) → CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e12) → T2.At.E03 k Γ' σ
  EB {Γ'} e σ p c = T2.At.g03 k Γ' σ (G1.At.mvA k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep Tw.e12)) e c))
  EX : {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (σ : Thᵉ n3 n3) (p : σ ≡ᵉ id3) → CS (suc k) Γ (keep id3 ⊙ᵉ δb3) → Q5.At.E13 k Γ' σ
  EX {Γ'} e σ p c = Q5.At.b13 k Γ' σ (G1.At.mvX k Γ' p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ δb3)) e c))

  -- the unmoved edges
  EA₀ : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01) → T2.At.E01 k Γ id3
  EA₀ = res (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01) Tw.e01
  EB₀ : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e12) → T2.At.E03 k Γ id3
  EB₀ = res (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e12) Tw.e02
  EX₀ : CS (suc k) Γ (keep id3 ⊙ᵉ δb3) → Q5.At.E13 k Γ id3
  EX₀ = res (suc k) Γ (keep id3 ⊙ᵉ δb3) Tw.e02

  mvL : {B : Set} {Γ' : CTw (suc k) n3} (e : Γ ≡¹ Γ') (R : Q5.At.H⁺ k Γ' id3 reflᵉ → B) (g₀ : B) (σ : Thᵉ n3 n3) (p p' : σ ≡ᵉ id3)
        (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e01)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ keep Tw.e12)) (c'' : CS (suc k) Γ (keep id3 ⊙ᵉ δb3))
      → ((s : T2.At.v01 k Γ id3 (EA₀ c) ≡ T2.At.v03 k Γ id3 (EB₀ c')) (t1 : Q5.At.xa k Γ id3 (EA₀ c) ≡ Q5.At.xc k Γ id3 reflᵉ (EX₀ c''))
         (t3 : Q5.At.xb k Γ id3 (EB₀ c') ≡ Q5.At.xd k Γ id3 reflᵉ (EX₀ c''))
         → IsOs s → IsOs t1 → IsOs t3
         → R (tr¹ (λ G → Q5.At.H⁺ k G id3 reflᵉ) e ((EA₀ c , EB₀ c' , s) , EX₀ c'' , t1 , t3)) ≡ᶠ g₀)
      → {s : T2.At.v01 k Γ' σ (EA e σ p c) ≡ T2.At.v03 k Γ' σ (EB e σ p c')}
        {t1 : Q5.At.xa k Γ' σ (EA e σ p c) ≡ Q5.At.xc k Γ' σ p (EX e σ p' c'')}
        {t3 : Q5.At.xb k Γ' σ (EB e σ p c') ≡ Q5.At.xd k Γ' σ p (EX e σ p' c'')}
      → IsOs s → IsOs t1 → IsOs t3
      → R (Q5.At.mvH k Γ' σ p ((EA e σ p c , EB e σ p c' , s) , EX e σ p' c'' , t1 , t3)) ≡ᶠ g₀
  mvL refl¹ R g₀ .id3 reflᵉ reflᵉ c c' c'' K i0 i1 i3 = K _ _ _ i0 i1 i3

-- the lower data of the opaque self-read Σ (Chain3.Step27.selfΣ) are
-- Links.Step01.ΦL's (stated at variable data)
module SelfLow {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
           (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
           (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
           (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
           (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
           (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
                → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
           (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
           (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
                → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
           (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
           (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                 → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
           (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
           (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (Cx ; FLC ; cM)

  opaque
    unfolding NA.RdS.selfΣ
    selfLow : {Γ : Cx} (C : FLC Γ) (sc : CS ₑ3 (cM Γ) σ₂)
            → let r = NA.RdS.selfΣ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm {Γ} C sc in
              (fst (snd r) , fst (snd (snd r)) , fst (snd (snd (snd (snd r)))) , fst r , fst (snd (snd (snd r))) , fst (snd (snd (snd (snd (snd r))))))
              ≡ LR0.L.ΦL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm {Γ} C (LvlR.dec (sndᵉ (cM Γ)) σ₂ sc)
    selfLow C sc = refl

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)
  module G0 = KG0.St X c Hv mv lc lm cmp lcmp

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    module G0N = KG0.St.AtN X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose

    ΞL₀ : (i : ℕʷ)
          (y₁ : FL2.c₁ (G0.CD i)) (y₂ : FL2.c₂ (G0.CD i)) (y₃ : FL2.c₃ (G0.CD i))
          (y₁₂ : FL2.c₁₂ (G0.CD i) y₁ y₂) (y₂₃ : FL2.c₂₃ (G0.CD i) y₂ y₃) (y₁₃ : FL2.c₁₃ (G0.CD i) y₁ y₃)
          (yᵀ : FL2.cT (G0.CD i) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          (w₁ : FL2.c₁ (G0.CA i)) (w₂ : FL2.c₂ (G0.CA i)) (w₃ : FL2.c₃ (G0.CA i))
          (w₁₂ : FL2.c₁₂ (G0.CA i) w₁ w₂) (w₂₃ : FL2.c₂₃ (G0.CA i) w₂ w₃) (w₁₃ : FL2.c₁₃ (G0.CA i) w₁ w₃)
          (wᵀ : FL2.cT (G0.CA i) w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
          (z₁ : FL2.c₁ (G0.CN i)) (z₂ : FL2.c₂ (G0.CN i)) (z₃ : FL2.c₃ (G0.CN i))
          (z₁₂ : FL2.c₁₂ (G0.CN i) z₁ z₂) (z₂₃ : FL2.c₂₃ (G0.CN i) z₂ z₃) (z₁₃ : FL2.c₁₃ (G0.CN i) z₁ z₃)
          (zᵀ : FL2.cT (G0.CN i) z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
          {g₂ : FL2.c₂ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i)} {g₃ : FL2.c₃ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i)} {g₂₃ : FL2.c₂₃ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i) g₂ g₃}
          {g₁ : FL2.c₁ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i)} {g₁₂ : FL2.c₁₂ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i) g₁ g₂} {g₁₃ : FL2.c₁₃ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i) g₁ g₃}
        → Q4.FY.R01 X c Hv mv lc lm cmp lcmp i y₁ y₂ y₁₂ g₁ g₂ g₁₂ → Q4.FY.R03 X c Hv mv lc lm cmp lcmp i w₁ w₃ w₁₃ g₁ g₃ g₁₃ → Q4.FY.R13 X c Hv mv lc lm cmp lcmp i z₁ z₃ z₁₃ g₂ g₃ g₂₃
        → (s : T2.At.v01 n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) ≡ T2.At.v03 n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)))
          (t1 : Q5.At.xa n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) ≡ Q5.At.xc n3 (G0N.MG i) id3 reflᵉ (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))
          (t3 : Q5.At.xb n3 (G0N.MG i) id3 (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)) ≡ Q5.At.xd n3 (G0N.MG i) id3 reflᵉ (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)))
        → IsOs s → IsOs t1 → IsOs t3
        → Q6.FY.AtN.L₀ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i) (((res N4 (G0N.MG i) (s012 ⊙ᵉ σ₂) e01 (G0N.ptD i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) , (res N4 (G0N.MG i) (s023 ⊙ᵉ σ₂) e02 (G0N.ptA i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)) , s) , (res N4 (G0N.MG i) (s123 ⊙ᵉ σ₂) e02 (G0N.ptX i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ)) , t1 , t3) ≡ᶠ (g₂ , g₃ , g₂₃ , g₁ , g₁₂ , g₁₃)
    ΞL₀ i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r01 r03 r13 s t1 t3 i0 i1 i3 =
      M0.Glue.glue (FL2.c₂₃ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i)) (FL2.c₁₂ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i)) (FL2.c₁₃ (Q4.FY.CB X c Hv mv lc lm cmp lcmp i))
        (Q4.FY.uniq01 X c Hv mv lc lm cmp lcmp i _ _ _ _ _ _ (Q4.FY.AtN.Ξ01 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose i y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) r01)
        (Q4.FY.uniq03 X c Hv mv lc lm cmp lcmp i _ _ _ _ _ _ (Q4.FY.AtN.Ξ03 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose i w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ) r03)
        (Q4.FY.uniq13 X c Hv mv lc lm cmp lcmp i _ _ _ _ _ _ (Q4.FY.AtN.Ξ13 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose i z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ) r13)
        (isos-∙ (isos-inn _) (isos-∙ (isos-ap (Q6.FY.AtN.νN0 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)) (isos-sym i0)) (isos-sym (isos-inn _))))
        (isos-∙ (isos-inn _) (isos-∙ (isos-ap (Q6.FY.AtN.νN2 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)) i1) (isos-sym (isos-inn _))))
        (isos-∙ (isos-inn _) (isos-∙ (isos-ap (Q6.FY.AtN.νN3 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γₖ i)) i3) (isos-sym (isos-inn _))))
