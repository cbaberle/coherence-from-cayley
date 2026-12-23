{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- All hypotheses of the split of a cone are proved, except that the parts at
-- the top faces match (the cube).
--
-- The big cone over a simplex splits into the small cone and, for each face
-- θ of top dimension, the data through θ.  This rests on (R1) for the first
-- and the second peel, proved in RestParts and in this folder, and on (R2)
-- for the last peel, which the folder Cube supplies.  At the Cayley side's
-- level j:
--
--   hX-pf, rX-pf  SecondPeel.SplitHypotheses.AtJ.AtW's HXc and RXc at WG-pf:
--                 by cases on the index proof h, so that the big cone's (R1)
--                 (Assembly.ConeStepBase.ρat at ρ₊, ρN₊) reduces to r1N (suc
--                 j)'s; the small lower cells are KI's λs, which is r1big's
--                 image of λb on the nose (Assembly.PeelingStepInstance,
--                 cellsStep);
--   Asm           SecondPeel.SplitHypotheses.AtJ.Asm at WG-pf, hX-pf, rX-pf:
--                 the split hypotheses sh', and their splitting by root
--                 (splitSH), over the three components of the cube, g2, q2,
--                 and f2.
--
-- r2 is (R2) for the big model (Assembly.PeelingHypotheses.R2big), a
-- parameter that TopParts.Main.hP supplies.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.Main where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤s)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; ltA ; module Lvl)
import Cayley.Comparison.Naturality.RestParts.Main as R1I
import Cayley.Comparison.Naturality.SecondPeel.SplitHypotheses as SH
import Cayley.Comparison.Naturality.SecondPeel.SplitHypothesesInstance as SHC2
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT

module AtJ (j : W.ℕᵉ) (r2 : H.R2big j (R1I.r1cone j) (R1I.r1big j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  ρ₊ : H.R1cone (W.suc j)
  ρ₊ = R1I.r1cone (W.suc j)

  ρN₊ : R1N (W.suc j)
  ρN₊ = R1I.r1N (W.suc j)

  hp : HypP j
  hp = SHC2.AtJ.hp j r2 ρ₊ ρN₊ K eK

  ρN : R1N j
  ρN = SHC2.AtJ.ρN j r2 ρ₊ ρN₊ K eK

  WG-pf : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → SH.AtJ.WGc j hp ρN ρ₊ ρN₊ K eK n h L'
  WG-pf = SHC2.AtJ.WG-pf j r2 ρ₊ ρN₊ K eK

  -- The HXT square, and its last level.
  hX-pf : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
        → SH.AtJ.AtW.HXc j hp ρN ρ₊ ρN₊ K eK n h L' (WG-pf n h L')
  hX-pf n ≤r L' t p w =
    HT.Sp.AtD.AtL.AtB.HX j (num (suc (H.M (W.suc j))) {suc K} ≤r) (ltA (W.suc j) {suc K} ≤r)
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p w _ _ _ _ (snd (snd (snd L')))
  hX-pf n (≤s h) L' t p w =
    HT.Sp.AtD.AtL.AtB.HX j (num (suc (H.M (W.suc j))) (≤s h)) (ltA (W.suc j) (≤s h))
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p w _ _ _ _ (snd (snd (snd L')))

  rX-pf : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
        → SH.AtJ.AtW.RXc j hp ρN ρ₊ ρN₊ K eK n h L' (WG-pf n h L') (hX-pf n h L')
  rX-pf n ≤r L' t p w =
    HT.Sp.AtD.AtL.AtB.RX j (num (suc (H.M (W.suc j))) {suc K} ≤r) (ltA (W.suc j) {suc K} ≤r)
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p w _ _ _ _ (snd (snd (snd L')))
  rX-pf n (≤s h) L' t p w =
    HT.Sp.AtD.AtL.AtB.RX j (num (suc (H.M (W.suc j))) (≤s h)) (ltA (W.suc j) (≤s h))
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p w _ _ _ _ (snd (snd (snd L')))

  -- sh', over the (R2)-type cube.
  module Asm = SH.AtJ.Asm j hp ρN ρ₊ ρN₊ K eK WG-pf hX-pf rX-pf
