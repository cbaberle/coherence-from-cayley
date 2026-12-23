{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The arrow type over a chain of graphs and composition-preserving maps,
-- with the graph of each map as the relation on edges.
--
-- The edge relations are then functional.  The ternary relation holds at one
-- canonical point over each first letter, so it is functional too.  The
-- module asks that these points be closed under composition (clo), which
-- Step02 and Step03 prove.
--
-- Data: a chain of functions c (Nerve.Chains), graphs Hv with
-- compositions mv at the vertices, a letter chain lc over c
-- (Strict.Main.LChain) and, along it, preservation of composition lm
-- (LMu: each letter map F has F (mv g f) ≡ mv (F g) (F f)).
--
--   S, Sm, ê           (module GC, over any preservation witnesses μE of
--                      the edges' letter maps, and any object equation cmp)
--                      at every edge, the graph package of G ρ ν₁'
--                      (Graphs.Step01.Gr), closed by μE, with witnesses
--                      refl;
--   cpt                at every 2-face σ, the canonical point
--                      ((Gσ01 u , êσ01) , ((Gσ12 (Gσ01 u) , coe TS₁₃ êσ02) ,
--                      êσ12)), read from Strict.Step03.SD at placeholder
--                      Tl, Tlm (SD's Gσ, êσ and TS₁₃ do not use them);
--   Tl                 "is the canonical point" (Graphs.Step01.CanTri.TlC);
--   t̂                  inn of outer K (coe-irrᶠ): SD's TS₁₃ at the real
--                      Tl and at the placeholder are both outer paths
--                      between the same types; everything else agrees
--                      judgmentally;
--   funS, triF         every edge relation is a graph; TriFun from FunS
--                      of the moved 01 and 02 packages.
--
-- Module GC1, over one more hypothesis clo (CloAt: at every 2-face, the
-- canonical points are closed under composition), gives Tlm, the
-- strict letter data's ψ₃, nat₃, fv₃ (Strict.Step04.T3), and the letter
-- tower HN at every level K = 3 + j.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Graphs.Chains where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Terms using (⊤ₒ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀ ; none)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; fn)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (∫L ; module N)
open import Cayley.Comparison.Model.Letters.Strict.Step03 using (module SD)
open import Cayley.Comparison.Model.Letters.Strict.Step04 using (module T3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (FnL ; LChain ; module LCh)
open import Cayley.Comparison.Model.Letters.Edges using (module E)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step01 using (module F2)
open import Cayley.Comparison.Model.Letters.Graphs.Step01

------------------------------------------------------------------------
-- Preservation of composition along a chain of letter maps.

record FnM {A B : Set} (HA : A → A → Set) (HB : B → B → Set) (mA : (a b c : A) → HA b c → HA a b → HA a c)
           (mB : (a b c : B) → HB b c → HB a b → HB a c) (f : A → B) (F : FnL HA HB f) : SSet where
  constructor fnM
  field appM : (a b c : A) (g : HA b c) (h : HA a b)
             → FnL.appL F (mA a b c g h) ≡ mB (f a) (f b) (f c) (FnL.appL F g) (FnL.appL F h)

LMu : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
      (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c) (c : Chain d X) → LChain d X Hv c → SSet
LMu zero    X Hv mv c            lc         = ⊤ₒ
LMu (suc d) X Hv mv (fn f ,ᵉ c) (F ,ᵉ lc) =
  Σᵉ (FnM (Hv (keep (none (suc d)))) (Hv (skip (keep (none d)))) (mv _) (mv _) f F)
     (λ _ → LMu d (λ v → X (skip v)) (λ v → Hv (skip v)) (λ v → mv (skip v)) c lc)

------------------------------------------------------------------------
-- The graph chain, over any preservation witnesses μE of the edges'
-- letter maps (μGcm d X Hv mv c lc lm for LMu data).

module GC (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (c : Chain d X)
          (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain d X Hv c)
          (μE : (ρ : Thᵉ ₑ2 (suc d)) → Gr.MuTy X Hv mv (Ch.g d X c ρ ν₁') (LCh.G d X Hv c lc ρ ν₁'))
          (cmp' : Mv.CmpTy X (Ch.g d X c)) where

  g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v)
  g = Ch.g d X c

  gc = Ch.gc d X c
  gid = Ch.gid d X c

  open LCh d X Hv c lc using (G ; gc'Ch ; gid'Ch)
  module GP = Gr X Hv mv

  S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁')
  S σ = GP.GrR (g σ ν₁') (G σ ν₁')

  Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ)
  Sm σ = GP.GrClo (g σ ν₁') (G σ ν₁') (μE σ)

  -- The object equation: an input.
  cmp : Mv.CmpTy X g
  cmp = cmp'

  ê : (σ : Thᵉ ₑ2 (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ ₑ1)) → S σ (fst y) (fst (snd y)) (snd (snd y)) (G σ ν₁' (snd (snd y)))
  ê σ y = refl

  open Lt X g gc Hv mv S Sm cmp
  open Lt1

  ----------------------------------------------------------------------
  -- SD's moved letter maps and witnesses, at placeholder Tl, Tlm.

  Tl₀ : TlTy
  Tl₀ σ a b u₀ u₁ u₂ s₁₂ s₂₃ s₁₃ = ⊤

  Tlm₀ : TlmTyσ Tl₀
  Tlm₀ σ a b c' h₁ h₂ = tt

  module S₀ = SD X g gc gid Hv mv S Sm cmp Tl₀ Tlm₀ G gc'Ch gid'Ch ê

  ----------------------------------------------------------------------
  -- Canonical triangle witnesses.

  module CT (σ : Thᵉ ₑ3 (suc d)) =
    CanTri (ισ σ e01) (ισ σ e12) (Hv _) (Hv _) (Hv _) (mv _) (mv _) (mv _)
           (Sσ σ e01) (Smσ σ e01) (Sσ σ e12) (Smσ σ e12) (S₁₃ σ) (Sm₁₃ σ)

  cpt : (σ : Thᵉ ₑ3 (suc d)) (a b : X (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1))) (u₀ : Hv (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) a b) → CT.Tot σ a b u₀
  cpt σ a b u₀ =
    (S₀.Gσ σ e01 u₀ , S₀.êσ σ e01 a b u₀) ,
    ((S₀.Gσ σ e12 (S₀.Gσ σ e01 u₀) , coeᶠ (S₀.TS₁₃ σ (a , (b , u₀))) (S₀.êσ σ e02 a b u₀)) ,
     S₀.êσ σ e12 (ισ σ e01 a) (ισ σ e01 b) (S₀.Gσ σ e01 u₀))

  Tl : TlTy
  Tl σ = CT.TlC σ (cpt σ)

  -- The remaining hypothesis: closure of the canonical points.
  CloAt : SSet
  CloAt = (σ : Thᵉ ₑ3 (suc d)) → CT.CloTy σ (cpt σ)

  ----------------------------------------------------------------------
  -- FunS, EmbS, TriFun.

  funS : E.FunS X g gc Hv mv S Sm cmp
  funS ρ = GP.funGr (g ρ ν₁') (G ρ ν₁')

  fun01 : (σ : Thᵉ ₑ3 (suc d)) → GP.FunR (ισ σ e01) (Sσ σ e01)
  fun01 σ = GP.funR-trS (a₀ σ e01) (a₁ σ e01) (g (σ ⊙ᵉ e01) ν₁') (S (σ ⊙ᵉ e01)) (funS (σ ⊙ᵉ e01))

  fun13 : (σ : Thᵉ ₑ3 (suc d)) → GP.FunR (ι₁₃ σ) (S₁₃ σ)
  fun13 σ = GP.funR-trSc (cmp σ) (Sσ σ e02)
              (GP.funR-trS (a₀ σ e02) (a₁ σ e02) (g (σ ⊙ᵉ e02) ν₁') (S (σ ⊙ᵉ e02)) (funS (σ ⊙ᵉ e02)))

  triF : F2.TriFun X g gc Hv mv S Sm cmp Tl
  triF σ = CT.TriFunC σ (cpt σ) (fun01 σ) (fun13 σ)

  ----------------------------------------------------------------------
  -- Given closure of the canonical points.

  module GC1 (clo : CloAt) where

    Tlm : TlmTyσ Tl
    Tlm σ = CT.TlmC σ (cpt σ) (clo σ)

    t̂ : SD.TlPTy X g gc gid Hv mv S Sm cmp Tl Tlm G gc'Ch gid'Ch ê
    t̂ σ y =
      inn (apᶠ (λ z → (S₀.Gσ σ e01 u , S₀.êσ σ e01 a b u) ,
                      ((S₀.Gσ σ e12 (S₀.Gσ σ e01 u) , z) , S₀.êσ σ e12 (ισ σ e01 a) (ισ σ e01 b) (S₀.Gσ σ e01 u)))
               (coe-irrᶠ (SD.TS₁₃ X g gc gid Hv mv S Sm cmp Tl Tlm G gc'Ch gid'Ch ê σ y) (S₀.TS₁₃ σ y)
                         (S₀.êσ σ e02 a b u)))
      where
        a = fst y
        b = fst (snd y)
        u = snd (snd y)

    module T = T3 X g gc gid Hv mv S Sm cmp Tl Tlm G gc'Ch gid'Ch ê t̂

    -- The letter tower above dimension 2.
    HN : (j : ℕᵉ) → DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))
    HN = N.Up.HN X g gc Hv mv S Sm cmp Tl Tlm G gc'Ch T.ψ₃ T.nat₃
