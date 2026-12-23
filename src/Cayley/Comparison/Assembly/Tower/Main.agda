{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- SST≤ N ≃ Dep≤ N for every N, given (R1) and (R2) at every level and (H1)
-- and (C) above degree 2; at the joint, (H1) and (C) are proved.
--
-- In words, (R1) says that the part of a cone that does not involve the top
-- object is the smaller cone, (R2) that the part at the top object is a
-- product over the top simplices, (H1) that each cell through a face has a
-- free face, and (C) that the comparison commutes with restriction.  These
-- are the hypotheses that FreeFace, Naturality, Coherence, and Cube
-- discharge.
--
--   SST≃Dep : (N : ℕᵉ) → SST≤ ⌈ N ⌉ ≃ Dep≤ N,
--
-- Tower.OverHypotheses with the degree-2 joint's (H1) and (C) discharged:
--
--   h1J  := Joint.FreeFace.h1J-pf;
--   cJ   := Joint.Step05.Assemble.cJ-pf zc-pf sg-pf (Joint.Step10,
--        Joint.Step09).
--
-- Remaining parameters, each at the Cayley side's readings: hP, ρN, sh', r2J
-- ((R1), (R2)); h1 ((H1)); cen ((C), as the tower Tower.InputsBuilt.HypsO,
-- stated over h1J-pf and cJ-pf).  In sh', the (R1) tower WGT of the second
-- peel (Assembly.FaceRelation.StT) quantifies only over the top parts τ of
-- the label cone's points over its own lower cells.  Over every point it
-- would be false from level 1 on.
--
-- cen is not provable over hP, ρN, sh', and h1 as variables.  Its level j
-- holds or fails together with a twist of sh' j's second-peel (R1) (and the
-- big cone's TopR (R1)) by a fibrewise automorphism of the small cone's top
-- telescope, which keeps every other hypothesis.  So it has to be proved at
-- the concrete instances of (R1) and (R2), from the functoriality of the
-- naturality relation along composites.
------------------------------------------------------------------------

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Assembly.Joint.FreeFace using (h1J-pf)
open import Cayley.Comparison.Assembly.Joint.Step10 using (zc-pf)
open import Cayley.Comparison.Assembly.Joint.Step09 using (sg-pf)
import Cayley.Comparison.Assembly.Joint.Step05 as C3

module Cayley.Comparison.Assembly.Tower.Main
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  (cen : (j : W.ℕᵉ) → KC.HypsO hP ρN sh' r2J h1J-pf (C3.Assemble.cJ-pf zc-pf sg-pf hP) h1 j)
  where

open import Cayley.Comparison.Assembly.Tower.OverHypotheses hP ρN sh' r2J h1J-pf (C3.Assemble.cJ-pf zc-pf sg-pf hP) h1 cen
  using (SST≃Dep) public
