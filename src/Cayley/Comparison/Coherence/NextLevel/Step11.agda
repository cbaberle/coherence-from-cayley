{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Hypothesis (C) holds at the lowest level, hence at every level, and the
-- comparison SST≤ N ≃ Dep≤ N follows without it.
--
-- The remaining hypotheses are (R1), (R2), the splitting data, and (H1).
-- The proof uses the parametricity axiom, through the folders Loops, Lower,
-- and Transfer.
--
-- At Assembly.Tower.Main's parameters (hP, ρN, sh', r2J, h1), with
-- Relations.Step07's base, (H1) at the joint h1J-pf and (C) at the joint
-- Transfer.Step01.AtFinal.cJ':
--
--   base₀     R(0, 1) for Step08's relation at level 0, from Step10 (the two
--             spellings of the relation agree on the nose);
--   r1T₀      (C) at level 0, NextLevel.Step08.AtFinal.R1T₀ (=
--             Relations.Hypotheses.R1T 0 at level 0 of the diagonal): base₀
--             read at the label faces (Step06.Diag0.r1t0, with lf₀ of
--             Step08);
--   SST≃Dep′  SST≤ ⌈ N ⌉ ≃ Dep≤ N for every outer N, from
--             NextLevel.Step08.AtFinal.SST≃Dep at r1T₀.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step11 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (ttᵉ)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
open import Cayley.Comparison.Assembly.Joint.FreeFace using (h1J-pf)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.Coherence.Relations.Step07 as BB
import Cayley.Comparison.Coherence.Transfer.Step01 as P1
import Cayley.Comparison.Coherence.NextLevel.Step06 as IC3
import Cayley.Comparison.Coherence.NextLevel.Step08 as IC6
import Cayley.Comparison.Coherence.NextLevel.Step10 as Jt1

module AtFinal
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  where

  cJ' = P1.AtFinal.cJ' hP ρN sh' r2J h1

  base = BB.At.base hP ρN sh' r2J h1J-pf cJ' h1

  ho₀ = IC6.Inst.ho₀ hP ρN sh' r2J h1J-pf cJ' h1 base

  -- R(0, 1) for IC6's level-0 relation, from RS(−1, 1) at the joint.
  base₀ : IC3.Diag0.AS0.R1T0 hP ρN sh' r2J h1J-pf cJ' h1 base W.zero ttᵉ (IC6.Inst.G0.RI₀ hP ρN sh' r2J h1J-pf cJ' h1 base)
  base₀ = Jt1.AtJt.G.r1₆ hP ρN sh' r2J h1J-pf cJ' h1 ho₀

  -- (C) at level 0.
  r1T₀ : IC6.AtFinal.R1T₀ hP ρN sh' r2J h1
  r1T₀ = IC3.Diag0.r1t0 hP ρN sh' r2J h1J-pf cJ' h1 base W.zero ttᵉ
           (IC6.Inst.G0.RI₀ hP ρN sh' r2J h1J-pf cJ' h1 base) (IC6.Inst.G0.lf₀ hP ρN sh' r2J h1J-pf cJ' h1 base) base₀

  -- SST≃Dep, with no (C) hypothesis.
  SST≃Dep′ : (N : DepN.ℕᵉ) → SL.SST≤ DepN.⌈ N ⌉ ≃ DepN.Dep≤ N
  SST≃Dep′ = IC6.AtFinal.SST≃Dep hP ρN sh' r2J h1 r1T₀
