{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- SST≤ N ≃ Dep≤ N for every N, over the four hypotheses (R1), (R2), (H1),
-- and (C), at every level and at the joint.
--
--   SST≃Dep : (N : ℕᵉ) → SST≤ ⌈ N ⌉ ≃ Dep≤ N,
--
-- The parameters, each at the Cayley side's readings:
--
--   (R1), (R2)  hP   the hypotheses of the first peel, per level (HypP);
--               ρN   (R1) for the cones at every top degree (R1N);
--               sh'  those of Assembly.ConeSplit at every level, with hT,
--                    h⊤, r⊤ stated at every label of the cone, level by
--                    level (Assembly.ConeStepFields.SplitHyp': HTG, WGT,
--                    then hX … f2); WGT (Assembly.FaceRelation.StT)
--                    quantifies only over the points of the label cone's
--                    ⊤-model over its own lower cells, through their top
--                    parts τ;
--               r2J  the joint's (R2);
--   (H1)        h1   at every level (Assembly.ConeStepFields.WithS.H1Hyp:
--                    based path spaces at the paths, products of
--                    Support.FreeFaceProperty.Lift at the cells);
--               h1J  the joint's;
--   (C)         cen  at every level, as a tower (Tower.InputsBuilt.HypsO);
--               cJ   the joint's.
--
-- This is Tower.OverInputs with its inputs built in Tower.InputsBuilt.
------------------------------------------------------------------------

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC

module Cayley.Comparison.Assembly.Tower.OverHypotheses
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  (cen : (j : W.ℕᵉ) → KC.HypsO hP ρN sh' r2J h1J cJ h1 j)
  where

open import Cayley.Comparison.Assembly.Tower.OverInputs hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ
                              (KC.Kθ hP ρN sh' r2J h1J cJ h1) (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1)
                              (λ j → KC.conv hP ρN sh' r2J h1J cJ h1 j (cen j))
  using (SST≃Dep) public
