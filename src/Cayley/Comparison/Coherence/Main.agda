{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison SST≤ N ≃ Dep≤ N holds for every N, given only the three
-- outputs g2, q2, and f2 of the cube.
--
-- The cube says that the top parts of a cone, split off at the second
-- object, match on the Cayley side and at the faces.  Every other hypothesis
-- of the comparison has been proved by this point.  (C), that the comparison
-- commutes with restriction to a face, is proved in NextLevel, so it does
-- not appear as a parameter.  Cube.LastLevel.Main uses the theorem.
--
--   AtCube.SST≃Dep″ : (N : ℕᵉ) → SST≤ ⌈ N ⌉ ≃ Dep≤ N
--
-- Its only parameters are the outputs of the cube, whose types are G2c, Q2c,
-- and F2c of SecondPeel.SplitHypotheses.AtJ.AtW at the proved (R1) and (R2).
-- The other parameters of NextLevel.Step11.AtFinal have these values:
--
--   hP   TopParts.Main.hP          ((R1), (R2) for the cones);
--   ρN   RestParts.Main.r1N        ((R1) for the nerve side);
--   sh'  NextLevel.Step01.AtC.shC  (the split hypotheses, over the cube);
--   r2J  TopParts.Joint.r2J-pf     ((R2) at the joint);
--   h1   NextLevel.Step01.AtC.h1C  ((H1), over the cube).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Main where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
open import Cayley.Comparison.Assembly.TowerHypotheses using (hr2 ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (module Lvl)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.Naturality.TopParts.Main as HP
import Cayley.Comparison.Naturality.RestParts.Main as R1I
import Cayley.Comparison.Naturality.SecondPeel.SplitHypotheses as SH
import Cayley.Comparison.Naturality.SecondPeel.Main as WA
open import Cayley.Comparison.Naturality.TopParts.Joint using (r2J-pf)
import Cayley.Comparison.Coherence.NextLevel.Step01 as FC2
import Cayley.Comparison.Coherence.NextLevel.Step11 as Jt2

module AtCube
  (g2 : (j : W.ℕᵉ) (n : DepN.ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n) (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)))
      → SH.AtJ.AtW.G2c j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)) n h L' (WA.AtJ.WG-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.hX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L'))
  (q2 : (j : W.ℕᵉ) (n : DepN.ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n) (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)))
      → SH.AtJ.AtW.Q2c j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)) n h L' (WA.AtJ.WG-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.hX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (g2 j n h L'))
  (f2 : (j : W.ℕᵉ) (n : DepN.ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n) (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)))
      → SH.AtJ.AtW.F2c j (WA.AtJ.hp j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j))) (dim (W.suc j)) (dimN (W.suc j)) n h L' (WA.AtJ.WG-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.hX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (WA.AtJ.rX-pf j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) n h L') (g2 j n h L') (q2 j n h L'))
  where

  module C = FC2.AtC g2 q2 f2

  SST≃Dep″ : (N : DepN.ℕᵉ) → SL.SST≤ DepN.⌈ N ⌉ ≃ DepN.Dep≤ N
  SST≃Dep″ = Jt2.AtFinal.SST≃Dep′ HP.hP R1I.r1N C.shC r2J-pf C.h1C
