{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the split of the cones that the cube provides, each cell through a
-- face contains the matching cell of the smaller cone exactly once, as a
-- free face.
--
-- This is hypothesis (H1) at the splitting data sh' of SecondPeel.Main,
-- which are built from the three outputs g2, q2, and f2 of the cube.  The
-- general statement is FreeFace.Main.h1G; here we apply it at these data.
--
-- At level j of the Cayley side, let r2 := hr2 (hP j), the (R2) of
-- TopParts.Main.hP, K := dim (suc j), and eK := dimN (suc j).  The data sh'
-- are split by root (splitSH), so
--
--   h1Sq j g2 q2 f2 : KI.WithS.H1Hyp j (hP j) (r1N j) (hρ (hP (suc j)))
--                       (r1N (suc j)) (dim (suc j)) (dimN (suc j))
--                       (SecondPeel.Main.AtJ.Asm.sh' j r2 K eK g2 q2 f2),
--
-- which is FreeFace.Main.h1G there, and has the type of the parameter h1 of
-- Assembly.Tower.Main at level j.  The types of g2, q2, and f2 are those of
-- Asm's parameters, left to inference.  The base cases in SecondPeel.Main
-- (r1cone j, r1big j, r2, r1N j, r1cone (suc j), and r1N (suc j)) are the
-- arguments above by unfolding hP.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.FreeFaceInstance where

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (hρ ; hr2 ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Naturality.TopParts.Main as HP
import Cayley.Comparison.Naturality.RestParts.Main as R1I
import Cayley.Comparison.Naturality.SecondPeel.Main as SqW
import Cayley.Comparison.FreeFace.Main as W0

h1Sq : (j : W.ℕᵉ) (g2 : _) (q2 : _) (f2 : _)
     → KI.WithS.H1Hyp j (HP.hP j) (R1I.r1N j) (hρ (HP.hP (W.suc j))) (R1I.r1N (W.suc j))
                        (dim (W.suc j)) (dimN (W.suc j))
                        (SqW.AtJ.Asm.sh' j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) g2 q2 f2)
h1Sq j g2 q2 f2 =
  W0.h1G j (HP.hP j) (R1I.r1N j) (hρ (HP.hP (W.suc j))) (R1I.r1N (W.suc j))
         (dim (W.suc j)) (dimN (W.suc j))
         (SqW.AtJ.Asm.sh' j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) g2 q2 f2)
         (SqW.AtJ.Asm.splitSH j (hr2 (HP.hP j)) (dim (W.suc j)) (dimN (W.suc j)) g2 q2 f2)
