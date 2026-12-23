{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (R1) for the second peel of the models at all faces, as the hypothesis WG
-- of SecondPeel.SplitHypotheses.
--
-- The (R1) of the two cones is fixed to be the one of RestParts.Main:
-- hp = (r1cone j, r1big j, r2) and ρN = r1N j.
--
--   WG-pf   SecondPeel.SplitHypotheses.AtJ.WGc
--           (Assembly.LayeredRelationInstance's WGT at hTG-pf): at every big
--           cone and label, SecondPeel.LabelConeTower's WG, the second
--           peel's tower at the concrete towers.  The "nothing maps into
--           fzero" proofs of r1N's towers and the last levels of the two
--           cones' (R1) are solved by unification (r1N binds the former in a
--           where block).
--
-- r2 (Assembly.PeelingHypotheses.R2big at r1cone, r1big) is a parameter of
-- its exact type.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.SplitHypothesesInstance where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; ltA ; module Lvl)
import Cayley.Comparison.Naturality.RestParts.Main as R1I
import Cayley.Comparison.Naturality.SecondPeel.SplitHypotheses as SH
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow

module AtJ (j : W.ℕᵉ) (r2 : H.R2big j (R1I.r1cone j) (R1I.r1big j))
           (ρ₊ : H.R1cone (W.suc j)) (ρN₊ : R1N (W.suc j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  hp : HypP j
  hp = R1I.r1cone j , R1I.r1big j , r2

  ρN : R1N j
  ρN = R1I.r1N j

  -- The second peel's (R1) tower at hTG-pf (the square WGT).
  WG-pf : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → SH.AtJ.WGc j hp ρN ρ₊ ρN₊ K eK n h L'
  WG-pf n h L' t p θ tz pz q =
    Tow.Sp.AtD.AtTh.AtL.WG j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p θ tz pz q _ _ _ _ (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
