{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the cone of an actual simplex x, the data through a face θ in the split
-- of a cone are the layered relation of Assembly.LayeredRelationWhole.
--
--   dEx : D θ c x ≃ Rel K (lay (Ftx x, φtx x, μx x)).
--
-- Assembly.ConeSplit's (R1) hypotheses hT, h⊤, r⊤ (at the labels of top
-- simplices) are derived from their level-by-level forms at every label of
-- the cone (HTG, WGT: Assembly.FaceRelation's R1T and StT), in an opaque
-- block that unfolds Assembly.ConePeeling's ⊤⊤-model and
-- Assembly.FaceRelation's: there the two are the same definitions.  WGT
-- quantifies only over the top parts τ of the label cone's points over its
-- own lower cells λs (over every point it would be false from level 1 on);
-- h⊤d and r⊤d read it at τ := fst (μx x), since fst (λu x) is uOf (fst (μx
-- x)) judgmentally.  D's Θ is Assembly.FaceRelation's Θu at the cells μx x
-- (bridgeΘ, by ≃-refl in two steps: the ⊤⊤-models at λu x, then the point λu
-- x as uTop (μx x)).  The cone's (R1) is given at every label (rB);
-- Assembly.ConeSplit's ρu is its value at Ftx x, φtx x.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Assembly.LayeredRelationInstance (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.DependentSide.Layers using (Rel)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeSplit as ConeSplit
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Assembly.LayeredRelationWhole as KAl
open ConePeeling k using (M)
open KTh k using (module TTk)

module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
  (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
  (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
      → F' a c (SL.Δ≤-comp (suc M) a b c g f)
      ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
  (hM : M < suc M) where

  module SP = ConeSplit.AtD k n hn' X' F' φ' hM
  module KA = KAl.AtD k n hn' X' F' φ' hM
  module A = KA.A

  module In (λb : A.Bg.TS.Pc (suc k) A.Bg.gs) (λs : A.Sm.TS.Pc k A.Sm.gs)
            (ρ : (t : A.Sm.Ftop) (p : A.Sm.φtop t) → A.Sm.AtTop.R1c t p)
            (ρ' : (t' : A.Bg.Ftop) (p' : A.Bg.φtop t') → A.Bg.AtTop.R1c t' p')
            (rB : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) → A.Tp.AtTop.R1c tz pz)
            (μx : (x : X' fzero) → A.U.Cells x (rB (A.Ftx x) (A.φtx x)) λs) where

    module I = SP.In λb λs ρ ρ' (λ x → rB (A.Ftx x) (A.φtx x)) μx

    module G (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
             (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) =
      KA.KT0.KD.AtC.ThG t p (ρ t p) λs θ tz pz q (rB tz pz)

    -- (R1) for the ⊤⊤-models at every label of the cone: the first peel,
    -- and the second as a tower over the label cone's points over λs
    -- (Assembly.FaceRelation.StT).
    HTG : Set
    HTG = (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
          (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) → G.R1T t p θ tz pz q

    WGT : HTG → Set
    WGT hTG = (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
              (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) → G.StT t p θ tz pz q (hTG t p θ tz pz q)

    -- Assembly.FaceRelation's Final at the point λu x, with the tower read at
    -- the top part fst (μx x) (fst (λu x) is uOf (fst (μx x)), judgmentally).
    ΘAt : (hTG : HTG) (WG : WGT hTG) (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (x : X' fzero)
          (q : A.Qθ θ t x) → Σ (I.P.Sml.P t p k (I.P.Sml.top t p)) (I.P.Sml.A t p k (I.P.Sml.top t p)) → Set
    ΘAt hTG WG t p θ x q μ =
      G.T.Final t p θ (A.Ftx x) (A.φtx x) q k (G.topG t p θ (A.Ftx x) (A.φtx x) q (hTG t p θ (A.Ftx x) (A.φtx x) q) (I.λu x))
        (I.P.Sml.top t p)
        (G.rl t p θ (A.Ftx x) (A.φtx x) q k (G.qT' t p θ (A.Ftx x) (A.φtx x) q (hTG t p θ (A.Ftx x) (A.φtx x) q))
              (fst (WG t p θ (A.Ftx x) (A.φtx x) q)) (fst (μx x)))
        (snd (WG t p θ (A.Ftx x) (A.φtx x) q) (fst (μx x))) μ

    opaque
      unfolding ConePeeling.AtData.AtTP.Th.R1T ConePeeling.AtData.AtTP.Th.Mod.pr ConePeeling.AtData.AtTP.Th.Mod.P
                ConePeeling.AtData.AtTP.Th.Mod.pt ConePeeling.AtData.AtTP.Th.Mod.A ConePeeling.AtData.AtTP.Th.Mod.st
                ConePeeling.AtData.AtTP.Th.Mod.z ConePeeling.AtData.AtTP.Th.Mod.Top ConePeeling.AtData.AtTP.Th.Mod.Rest
                ConePeeling.AtData.AtTP.Th.Mod.spl ConePeeling.AtData.AtTP.Th.Mod.top
                KTh.AtD.AtC.ThG.Pm KTh.AtD.AtC.ThG.pt KTh.AtD.AtC.ThG.Am KTh.AtD.AtC.ThG.stm KTh.AtD.AtC.ThG.zm
                KTh.AtD.AtC.ThG.Topm KTh.AtD.AtC.ThG.Restm KTh.AtD.AtC.ThG.splm

      -- Assembly.ConeSplit's hT, h⊤, r⊤, at the cones of the top simplices.
      hTd : HTG → I.HT
      hTd hTG t p θ x q = hTG t p θ (A.Ftx x) (A.φtx x) q

      h⊤d : (hTG : HTG) → WGT hTG → I.H⊤T (hTd hTG)
      h⊤d hTG WG t p θ x q =
        G.rl t p θ (A.Ftx x) (A.φtx x) q k (G.qT' t p θ (A.Ftx x) (A.φtx x) q (hTG t p θ (A.Ftx x) (A.φtx x) q))
             (fst (WG t p θ (A.Ftx x) (A.φtx x) q)) (fst (μx x))

      r⊤d : (hTG : HTG) (WG : WGT hTG) → I.R⊤T (hTd hTG) (h⊤d hTG WG)
      r⊤d hTG WG t p θ x q = snd (WG t p θ (A.Ftx x) (A.φtx x) q) (fst (μx x))

      -- D's Θ is Assembly.FaceRelation's Final at the point λu x: the two
      -- ⊤⊤-models' definitions, compared after unfolding.
      bridgeΘ₁ : (hTG : HTG) (WG : WGT hTG) (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (x : X' fzero)
                 (q : A.Qθ θ t x) (μ : I.P.SA.Cells t p (ρ t p) λs)
               → I.P.Th.Θ t p θ x q (hTd hTG t p θ x q) (I.λu x) (h⊤d hTG WG t p θ x q) (r⊤d hTG WG t p θ x q) (fst (I.P.Sml.cellsS t p) μ)
               ≃ ΘAt hTG WG t p θ x q (fst (I.P.Sml.cellsS t p) μ)
      bridgeΘ₁ hTG WG t p θ x q μ = ≃-refl

    -- ΘAt is Θu at the cells μx x: the point uTop (μx x) is λu x, both
    -- unfolded.  (In two steps: a single ≃-refl that meets both
    -- differences at once takes more than five minutes.)
    bridgeΘ₂ : (hTG : HTG) (WG : WGT hTG) (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (x : X' fzero)
               (q : A.Qθ θ t x) (μ : Σ (I.P.Sml.P t p k (I.P.Sml.top t p)) (I.P.Sml.A t p k (I.P.Sml.top t p)))
             → ΘAt hTG WG t p θ x q μ ≃ G.Θu t p θ (A.Ftx x) (A.φtx x) q (hTG t p θ (A.Ftx x) (A.φtx x) q) (WG t p θ (A.Ftx x) (A.φtx x) q) (μx x) μ
    bridgeΘ₂ hTG WG t p θ x q μ = ≃-refl

    -- D's Θ is Θu at the cells μx x.
    bridgeΘ : (hTG : HTG) (WG : WGT hTG) (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (x : X' fzero)
              (q : A.Qθ θ t x) (μ : I.P.SA.Cells t p (ρ t p) λs)
            → I.P.Th.Θ t p θ x q (hTd hTG t p θ x q) (I.λu x) (h⊤d hTG WG t p θ x q) (r⊤d hTG WG t p θ x q) (fst (I.P.Sml.cellsS t p) μ)
            ≃ G.Θu t p θ (A.Ftx x) (A.φtx x) q (hTG t p θ (A.Ftx x) (A.φtx x) q) (WG t p θ (A.Ftx x) (A.φtx x) q) (μx x)
                   (fst (I.P.Sml.cellsS t p) μ)
    bridgeΘ hTG WG t p θ x q μ = bridgeΘ₁ hTG WG t p θ x q μ ● bridgeΘ₂ hTG WG t p θ x q (fst (I.P.Sml.cellsS t p) μ)

    -- dE at the cone of a top simplex, in Assembly.ConePeeling's spelling.
    module AtH (hTG : HTG) (WG : WGT hTG) where

      module KX (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (μ : I.P.SA.Cells t p (ρ t p) λs) =
        KA.AtC.KAll t p (ρ t p) λs θ rB (hTG t p θ) (WG t p θ) (fst (I.P.Sml.cellsS t p) μ)

      dEx : (θ : Δ₊ (suc M) n) (t : A.Sm.Ftop) (p : A.Sm.φtop t) (μ : I.P.SA.Cells t p (ρ t p) λs) (x : X' fzero)
          → I.Hyps1.D (hTd hTG) (h⊤d hTG WG) (r⊤d hTG WG) θ (t , p , μ) x
          ≃ Rel (suc (suc (suc ⌈ k ⌉))) (KX.TLK t p θ μ) (KX.K t p θ μ) (fst (KA.LyB.layE rB λs) (A.Ftx x , A.φtx x , μx x))
      dEx θ t p μ x = Σ-fib (λ q → bridgeΘ hTG WG t p θ x q μ) ● KX.dEG t p θ μ (A.Ftx x , A.φtx x , μx x)
