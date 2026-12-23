{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The peel and the split of the assembly's tower at each level, along the
-- sequence of data that the proof of (C) builds.
--
--   Pj j ho     the tower's StepP at level j, over the instances ho of (C)
--               below it;
--   Sj j ho c   its StepS, given also an instance c of (C) at that level.
--
-- The spelling is that of Relations.Hypotheses.stateOf.  The parameters are
-- those of Transfer.Step01.Diag.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step08 where

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepSᵀ ; Cᵀ ; CSᵀ ; _,ᵉ_ ; fstᵉ)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
import Cayley.Comparison.Coherence.Transfer.Step01 as P1

module Diag
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  (base : (i : Fill.B.Ins hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                          (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero))
        → State (dim (W.suc W.zero))
                (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                            (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero) i))
  where

  module D = P1.Diag hP ρN sh' r2J h1J cJ h1 base
  open D.B using (twr')

  ----------------------------------------------------------------------
  -- The tower's StepP and StepS at level j, spelled as stateOf spells them.

  Pj : (j : W.ℕᵉ) (ho : D.HO (W.suc j)) → StepP (dim (W.suc j)) (Cᵀ (dim (W.suc j)) (twr' j ho)) (CSᵀ (dim (W.suc j)) (twr' j ho))
  Pj j ho =
    Fill.B.PK hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
              (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
      (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
              (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
              (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) ho))

  Sj : (j : W.ℕᵉ) (ho : D.HO (W.suc j)) (c : KC.CenO hP ρN sh' r2J h1J cJ h1 (W.suc j) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) ho))
     → StepSᵀ (dim (W.suc j)) (twr' j ho ,ᵉ Pj j ho)
  Sj j ho c =
    fstᵉ (Fill.s hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                 (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
                 (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) ho)
                 (KC.cenConv hP ρN sh' r2J h1J cJ h1 (W.suc j) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) ho) c))
