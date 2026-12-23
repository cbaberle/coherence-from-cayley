{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The splitting data and hypothesis (H1), assembled from the three outputs
-- of the cube at every level.
--
-- These are the two parameters of the comparison that depend on the cube.
--
--   shC   the splitting data sh' of SecondPeel.Main, at g2, q2, and f2;
--   h1C   (H1) for them, from FreeFaceInstance.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step01 where

import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
open import Cayley.Comparison.Assembly.TowerHypotheses using (hρ ; hr2 ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (module Lvl)
import Cayley.Comparison.Assembly.ConeStepFields as KI
import Cayley.Comparison.Naturality.TopParts.Main as HP
import Cayley.Comparison.Naturality.RestParts.Main as R1I
import Cayley.Comparison.Naturality.SecondPeel.SplitHypotheses as SH
import Cayley.Comparison.Naturality.SecondPeel.Main as WA
open import Cayley.Comparison.Coherence.FreeFaceInstance using (h1Sq)

module AtC
  (g2 : (j : W.ℕᵉ) (n : DepN.ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n) (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)))
      → SH.AtJ.AtW.G2c j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)) n h L' (WA.AtJ.WG-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.hX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L'))
  (q2 : (j : W.ℕᵉ) (n : DepN.ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n) (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)))
      → SH.AtJ.AtW.Q2c j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)) n h L' (WA.AtJ.WG-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.hX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (g2 j n h L'))
  (f2 : (j : W.ℕᵉ) (n : DepN.ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n) (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)))
      → SH.AtJ.AtW.F2c j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)) n h L' (WA.AtJ.WG-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.hX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.rX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (g2 j n h L') (q2 j n h L'))
  where

  shC : (j : W.ℕᵉ) → KI.KI.SplitHyp' j (HP.hP j) (R1I.r1N j) (hρ (HP.hP (W.suc j))) (R1I.r1N (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
  shC j = WA.AtJ.Asm.sh' j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) (g2 j) (q2 j) (f2 j)

  h1C : (j : W.ℕᵉ) → KI.KI.WithS.H1Hyp j (HP.hP j) (R1I.r1N j) (hρ (HP.hP (W.suc j))) (R1I.r1N (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (shC j)
  h1C j = h1Sq j (g2 j) (q2 j) (f2 j)
