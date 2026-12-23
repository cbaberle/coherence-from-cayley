{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- SST≤ N ≃ Dep≤ N for every N, over the four hypotheses, with the layered
-- relation at each face still taken as an input.
--
--   SST≃Dep : (N : ℕᵉ) → SST≤ ⌈ N ⌉ ≃ Dep≤ N,
--
-- This is Tower.Comparison with stepSA filled by Tower.Inputs (the Cayley
-- side's StepS at every level) and its joint by Joint.Main.joint.
--
-- Parameters (hypotheses, each at the Cayley side's readings):
--   hP    the StepP hypotheses, per Cayley-side level
--         (Assembly.TowerHypotheses.HypP: (R1), (R2) for the first peel);
--   ρN    (R1) for the cones at every top degree
--         (Assembly.ConeStepBase.R1N); the joint's ρN₀ is ρN zero;
--   sh    Assembly.ConeSplit's hypotheses at every level, (R1) and (R2)
--         (Assembly.ConeStepBase.Lvl.SplitHyp);
--   r2J, h1J, cJ
--         the degree-2 joint's (R2), (H1), and (C) (Joint.Main);
--   cen   (C) at every level, as a tower (Tower.Inputs.Hyps): each level's
--         centre is stated with the comparison the levels below build.
-- Inputs, which Tower.InputsBuilt supplies:
--   Kθ, ffl, dE
--         the layered relation and the consequences of (H1) and (R2), over
--         Assembly.LayeredCones's lay.
------------------------------------------------------------------------

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; module Lvl)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
open import Cayley.Comparison.Assembly.LayeredCones using (module AtLvl)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)

module Cayley.Comparison.Assembly.Tower.OverInputs
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh : (j : W.ℕᵉ) → Lvl.SplitHyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  -- the degree-2 joint's hypotheses (Joint.Main)
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  -- the layered relation's fields over Assembly.LayeredCones's lay
  -- (construction inputs)
  (Kθ : (j : W.ℕᵉ) → LvlS.KT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))))
  (ffl : (j : W.ℕᵉ) → LvlS.FFT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j))
  (dE : (j : W.ℕᵉ) → LvlS.DET j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j) (sh j) (AtLvl.layA j (hP j) (ρN j) (dim (W.suc j))))
  -- (C), as a tower
  (cen : (j : W.ℕᵉ) → Fill.Hyps hP ρN sh r2J h1J cJ Kθ ffl dE j)
  where

open import Cayley.Comparison.Assembly.Tower.Comparison hP (Fill.joint hP ρN sh r2J h1J cJ Kθ ffl dE) (λ j → Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE j (cen j)) using (SST≃Dep) public
