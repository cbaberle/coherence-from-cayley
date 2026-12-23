{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Over a chain of composition-preserving maps of graphs, the canonical
-- points at every triangle are closed under composition, as Graphs.Chains
-- asks.
--
-- Each step of the chain is extended to composable pairs with their
-- composites; at every triangle, Step02 then applies to the chain and its
-- extension.
--
-- Data: as Graphs.Chains (a chain c, graphs Hv with compositions mv, a
-- letter chain lc over c and, along it, preservation of composition
-- lm : LMu).
--
--   stepY, lcY   the letter chain over the composite graphs HY
--                (Graphs.Step02): each step sends (b , g , f , h , p) to
--                (f b , F g , F f , F h , ap F p ∙ M g f);
--   trHIπ, hdLπ, Gcπ
--                the first four components of the HY letter composites
--                are the objects' and letters' composites (by the same
--                recursion as Strict.Main.hdL, Gc);
--   Mρ, Yρ, μE   at every edge, the HY letter map in standard form
--                (Graphs.Step02.Face.GYs), its witness family Mρ, and
--                the edge's preservation witness μE := μ Mρ;
--   SY           Strict.Step03.SD for the HY chain, at placeholder
--                relations and triangle data (its ∫cmp does not use
--                them);
--   LcTy         (module GCY0, over the object equation cmp) the letter
--                equations' type at every 2-face (Graphs.Step02.Face.LTyM);
--   clo          (module GCY, over cmp and letter equations lcmp)
--                Graphs.Chains.GC's CloAt for the graph chain
--                with μE and cmp, at every 2-face, from
--                Graphs.Step02.Face.clo with the graph chain's ∫cmp (Q)
--                and the HY chain's (R).  GCY re-exports GCY0.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Graphs.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀ ; none ; none-⊙)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Uniqueness using (none-uniq)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; fn)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; e01 ; e02 ; e12 ; module Lt)
open import Cayley.Comparison.Model.Letters.Strict.Step03 using (module SD)
open import Cayley.Comparison.Model.Letters.Strict.Main using (fnL ; LChain ; trHI ; hdL ; Gc ; module LCh)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (fnM ; LMu ; module GC)
open import Cayley.Comparison.Model.Letters.Graphs.Step02

------------------------------------------------------------------------
-- The letter chain over the composite graphs.

stepY : {A B : Set} (HA : A → A → Set) (HB : B → B → Set)
        (mA : (a b c : A) → HA b c → HA a b → HA a c) (mB : (a b c : B) → HB b c → HB a b → HB a c)
        (f : A → B) (F : {a b : A} → HA a b → HB (f a) (f b))
        (M : (a b c : A) (g : HA b c) (h : HA a b) → F (mA a b c g h) ≡ mB (f a) (f b) (f c) (F g) (F h))
      → {a c : A} → HY₀ A HA mA a c → HY₀ B HB mB (f a) (f c)
stepY HA HB mA mB f F M {a} {c} ((b , (g , (h , k))) , p) = (f b , (F g , (F h , F k))) , (ap F p ∙ M a b c g h)

lcY : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
      (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
      (c : Chain d X) (lc : LChain d X Hv c) → LMu d X Hv mv c lc → LChain d X (HY X Hv mv) c
lcY zero    X Hv mv c            lc               lm               = record {}
lcY (suc d) X Hv mv (fn f ,ᵉ c) (fnL F ,ᵉ lc) (fnM M ,ᵉ lm) =
  fnL (stepY (Hv (keep (none (suc d)))) (Hv (skip (keep (none d)))) (mv _) (mv _) f F M) ,ᵉ
  lcY d (λ v → X (skip v)) (λ v → Hv (skip v)) (λ v → mv (skip v)) c lc lm

------------------------------------------------------------------------
-- The first four components of the HY composites.

trHIπ : {J : SSet} (Xj : J → Set) (Hj : (j : J) → Xj j → Xj j → Set)
        (mj : (j : J) (a b c : Xj j) → Hj j b c → Hj j a b → Hj j a c) {j j' : J} (e : j ≡ᵉ j')
        {a c : Xj j} (w : HY Xj Hj mj j a c)
      → fst (trHI Xj (HY Xj Hj mj) e w)
        ≡ᶠ (trᵉ Xj e (fst (fst w)) , (trHI Xj Hj e (fst (snd (fst w))) ,
             (trHI Xj Hj e (fst (snd (snd (fst w)))) , trHI Xj Hj e (snd (snd (snd (fst w)))))))
trHIπ Xj Hj mj reflᵉ w = reflᶠ

hdLπ : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
       (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
       (c : Chain d X) (lc : LChain d X Hv c) (lm : LMu d X Hv mv c lc)
       (v : Thᵉ ₑ1 (suc d)) {a c' : X (ν₀ d)} (w : HY X Hv mv (ν₀ d) a c')
     → fst (hdL d X (HY X Hv mv) c (lcY d X Hv mv c lc lm) v w)
       ≡ᶠ (Ch.hd d X c v (fst (fst w)) , (hdL d X Hv c lc v (fst (snd (fst w))) ,
            (hdL d X Hv c lc v (fst (snd (snd (fst w)))) , hdL d X Hv c lc v (snd (snd (snd (fst w)))))))
hdLπ d       X Hv mv c           lc               lm               (keep t) w =
  trHIπ (λ t → X (keep t)) (λ t → Hv (keep t)) (λ t → mv (keep t)) (none-uniq t) w
hdLπ zero    X Hv mv c           lc               lm               (skip ()) w
hdLπ (suc d) X Hv mv (fn f ,ᵉ c) (fnL F ,ᵉ lc) (fnM M ,ᵉ lm) (skip v) w =
  hdLπ d (λ u → X (skip u)) (λ u → Hv (skip u)) (λ u → mv (skip u)) c lc lm v
       (stepY (Hv (keep (none (suc d)))) (Hv (skip (keep (none d)))) (mv _) (mv _) f F M w)

Gcπ : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
      (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
      (c : Chain d X) (lc : LChain d X Hv c) (lm : LMu d X Hv mv c lc)
      {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a c' : X (σ ⊙ᵉ ν₀ m)} (w : HY X Hv mv (σ ⊙ᵉ ν₀ m) a c')
    → fst (Gc d X (HY X Hv mv) c (lcY d X Hv mv c lc lm) σ v w)
      ≡ᶠ (Ch.g d X c σ v (fst (fst w)) , (Gc d X Hv c lc σ v (fst (snd (fst w))) ,
           (Gc d X Hv c lc σ v (fst (snd (snd (fst w)))) , Gc d X Hv c lc σ v (snd (snd (snd (fst w)))))))
Gcπ d       X Hv mv c           lc               lm               (keep σ') v w =
     hdLπ d X Hv mv c lc lm (keep σ' ⊙ᵉ v) (trHI X (HY X Hv mv) (apᵉ keep (none-⊙ σ')) w)
  ∙ᶠ apᶠ (λ q → Ch.hd d X c (keep σ' ⊙ᵉ v) (fst q) , (hdL d X Hv c lc (keep σ' ⊙ᵉ v) (fst (snd q)) ,
                 (hdL d X Hv c lc (keep σ' ⊙ᵉ v) (fst (snd (snd q))) , hdL d X Hv c lc (keep σ' ⊙ᵉ v) (snd (snd (snd q))))))
         (trHIπ X Hv mv (apᵉ keep (none-⊙ σ')) w)
Gcπ zero    X Hv mv c           lc               lm               (skip ()) v w
Gcπ (suc d) X Hv mv (fn f ,ᵉ c) (fnL F ,ᵉ lc) (fnM M ,ᵉ lm) (skip σ') v w =
  Gcπ d (λ u → X (skip u)) (λ u → Hv (skip u)) (λ u → mv (skip u)) c lc lm σ' v w

------------------------------------------------------------------------
-- Σ-paths along the first component.

sndC : {A : Set} {B : A → Set} (z : Σ A B) {a' : A} → fst z ≡ᶠ a' → B a'
sndC {B = B} z E = coeᶠ (apᶠ B E) (snd z)

ΣpathC : {A : Set} {B : A → Set} (z : Σ A B) {a' : A} (E : fst z ≡ᶠ a') → z ≡ᶠ (a' , sndC z E)
ΣpathC z reflᶠ = reflᶠ

------------------------------------------------------------------------
-- The instance.

module GCY0 (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (c : Chain d X)
            (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
            (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
            (lc : LChain d X Hv c) (lm : LMu d X Hv mv c lc)
            (cmp : Mv.CmpTy X (Ch.g d X c)) where

  HYv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set
  HYv = HY X Hv mv

  mvY : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → HYv v b c → HYv v a b → HYv v a c
  mvY v a b c y₁ y₂ =
    (b , (snd (snd (snd (fst y₁))) , (snd (snd (snd (fst y₂))) , mv v a b c (snd (snd (snd (fst y₁)))) (snd (snd (snd (fst y₂))))))) ,
    refl

  module F = Face X Hv mv mvY

  lcy : LChain d X HYv c
  lcy = lcY d X Hv mv c lc lm

  G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
    → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (Ch.g d X c σ v a) (Ch.g d X c σ v b)
  G = LCh.G d X Hv c lc

  GY : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
     → HYv (σ ⊙ᵉ ν₀ m) a b → HYv (σ ⊙ᵉ v) (Ch.g d X c σ v a) (Ch.g d X c σ v b)
  GY = LCh.G d X HYv c lcy

  Mρ : (ρ : Thᵉ ₑ2 (suc d)) → F.MTy (ρ ⊙ᵉ ν₀ ₑ1) (ρ ⊙ᵉ ν₁') (Ch.g d X c ρ ν₁') (G ρ ν₁')
  Mρ ρ w = sndC (GY ρ ν₁' w) (Gcπ d X Hv mv c lc lm ρ ν₁' w)

  Yρ : (ρ : Thᵉ ₑ2 (suc d)) → F.YTy (ρ ⊙ᵉ ν₀ ₑ1) (ρ ⊙ᵉ ν₁') (Ch.g d X c ρ ν₁') (G ρ ν₁') (GY ρ ν₁') (Mρ ρ)
  Yρ ρ w = ΣpathC (GY ρ ν₁' w) (Gcπ d X Hv mv c lc lm ρ ν₁' w)

  μE : (ρ : Thᵉ ₑ2 (suc d)) → F.GP.MuTy (Ch.g d X c ρ ν₁') (G ρ ν₁')
  μE ρ = F.μ (Mρ ρ)

  -- The graph chain with these witnesses and the object equation cmp.
  module C = GC d X c Hv mv lc μE cmp

  open Mv X C.g using (a₀ ; a₁)

  -- SD for the HY chain, at placeholder relations and triangle data.
  SY₀ : (σ : Thᵉ ₑ2 (suc d)) (a b : X (σ ⊙ᵉ ν₀ ₑ1)) → HYv (σ ⊙ᵉ ν₀ ₑ1) a b
      → HYv (σ ⊙ᵉ ν₁') (C.g σ ν₁' a) (C.g σ ν₁' b) → Set
  SY₀ σ a b u u' = ⊤

  SmY₀ : (σ : Thᵉ ₑ2 (suc d)) (a b c' : X (σ ⊙ᵉ ν₀ ₑ1))
         {g' : HYv (σ ⊙ᵉ ν₀ ₑ1) b c'} {g : HYv (σ ⊙ᵉ ν₁') (C.g σ ν₁' b) (C.g σ ν₁' c')}
         {f' : HYv (σ ⊙ᵉ ν₀ ₑ1) a b} {f : HYv (σ ⊙ᵉ ν₁') (C.g σ ν₁' a) (C.g σ ν₁' b)}
       → SY₀ σ b c' g' g → SY₀ σ a b f' f
       → SY₀ σ a c' (mvY (σ ⊙ᵉ ν₀ ₑ1) a b c' g' f') (mvY (σ ⊙ᵉ ν₁') (C.g σ ν₁' a) (C.g σ ν₁' b) (C.g σ ν₁' c') g f)
  SmY₀ σ a b c' x y = tt

  TlY₀ : Lt.Lt1.TlTy X C.g C.gc HYv mvY SY₀ SmY₀ C.cmp
  TlY₀ σ a b u₀ u₁ u₂ s₁₂ s₂₃ s₁₃ = ⊤

  TlmY₀ : Lt.Lt1.TlmTyσ X C.g C.gc HYv mvY SY₀ SmY₀ C.cmp TlY₀
  TlmY₀ σ a b c' h₁ h₂ = tt

  module SY = SD X C.g C.gc C.gid HYv mvY SY₀ SmY₀ C.cmp TlY₀ TlmY₀ GY
                 (LCh.gc'Ch d X HYv c lcy) (LCh.gid'Ch d X HYv c lcy) (λ σ y → tt)

  ----------------------------------------------------------------------
  -- The letter equations over cmp: their type, and the default (Face's
  -- LdefM at the graph chain's ∫cmp).

  LcTy : SSet
  LcTy = (σ : Thᵉ ₑ3 (suc d))
       → F.LTyM (a₀ σ e01) (a₁ σ e01) (a₀ σ e12) (a₁ σ e12) (a₀ σ e02) (a₁ σ e02)
                (C.g (σ ⊙ᵉ e01) ν₁') (G (σ ⊙ᵉ e01) ν₁') (C.g (σ ⊙ᵉ e12) ν₁') (G (σ ⊙ᵉ e12) ν₁')
                (C.g (σ ⊙ᵉ e02) ν₁') (G (σ ⊙ᵉ e02) ν₁') (C.cmp σ)

------------------------------------------------------------------------
-- CloAt, over the object equations cmp and the letter equations lcmp.

module GCY (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (c : Chain d X)
           (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
           (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
           (lc : LChain d X Hv c) (lm : LMu d X Hv mv c lc)
           (cmp : Mv.CmpTy X (Ch.g d X c)) (lcmp : GCY0.LcTy d X c Hv mv lc lm cmp) where

  open GCY0 d X c Hv mv lc lm cmp public
  open Mv X C.g using (a₀ ; a₁)

  clo : C.CloAt
  clo σ =
    F.clo (a₀ σ e01) (a₁ σ e01) (a₀ σ e12) (a₁ σ e12) (a₀ σ e02) (a₁ σ e02)
          (C.g (σ ⊙ᵉ e01) ν₁') (G (σ ⊙ᵉ e01) ν₁') (GY (σ ⊙ᵉ e01) ν₁') (Mρ (σ ⊙ᵉ e01)) (Yρ (σ ⊙ᵉ e01))
          (C.g (σ ⊙ᵉ e12) ν₁') (G (σ ⊙ᵉ e12) ν₁') (GY (σ ⊙ᵉ e12) ν₁') (Mρ (σ ⊙ᵉ e12)) (Yρ (σ ⊙ᵉ e12))
          (C.g (σ ⊙ᵉ e02) ν₁') (G (σ ⊙ᵉ e02) ν₁') (GY (σ ⊙ᵉ e02) ν₁') (Mρ (σ ⊙ᵉ e02)) (Yρ (σ ⊙ᵉ e02))
          (C.cmp σ) (lcmp σ) (C.S₀.∫cmp σ) (SY.∫cmp σ)
