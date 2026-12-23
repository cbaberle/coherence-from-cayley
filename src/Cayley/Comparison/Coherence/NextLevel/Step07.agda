{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The recursion of Step06 applies: at every level above the lowest the
-- relation of Step05 has the form that it needs, so (C) follows from the
-- lowest level.
--
-- The level J is variable here; at a variable level the two spellings agree
-- on the nose.
--
--   RIn      the relation at level 1 + J on the diagonal, in the form of
--            Step06: Step05's InvLF and icLF;
--   kDat     Keep at the label faces, by cases on J (kD₁, kDS);
--   rsAt     RS(J, 1), for any relation RI at level J, with R(J, 1) and the
--            reading of its label faces there: Step05's rs;
--   lfAt     the reading of the label faces of RIn;
--   FromBase the recursion, from a relation, its label faces, and R(0, 1) at
--            level 0.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step07 where

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (_,ᵉ_ ; ttᵉ)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
import Cayley.Comparison.Coherence.NextLevel.Step05 as IC2
import Cayley.Comparison.Coherence.NextLevel.Step06 as IC3

module Inst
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

  module D0 = IC3.Diag0 hP ρN sh' r2J h1J cJ h1 base

  -- The simplicial model at level 1 + J on the diagonal, for every J.
  RIn : (J : W.ℕᵉ) (t : D0.M.D.R1D (W.suc J)) → D0.AS0.RT0 (W.suc J) t
  RIn J t = record
    { Inv = IC2.Inst.AtJ.InvLF hP ρN sh' r2J h1J cJ h1 base J (D0.M.D.dg (W.suc J) t)
    ; ic  = IC2.Inst.AtJ.icLF hP ρN sh' r2J h1J cJ h1 base J (D0.M.D.dg (W.suc J) t)
    }

  -- Keep at the label faces, by cases on J (NextLevel.Step04's two frames).
  kDat : (J : W.ℕᵉ) (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc J)))
       → IC2.Inst.AtJ.KeepDG hP ρN sh' r2J h1J cJ h1 base J ho
  kDat W.zero    ho = IC2.Inst.kD₁ hP ρN sh' r2J h1J cJ h1 base ho
  kDat (W.suc j) ho = IC2.Inst.kDS hP ρN sh' r2J h1J cJ h1 base j ho

  -- The Wire's rs at level J, for any model relation RI at level J,
  -- R(J, 1) and the label faces' reading there (at a variable level, where
  -- Fill's tower is stuck: at J = 1 + j the same junction ran past 100 s).
  rsAt : (J : W.ℕᵉ) (t : D0.M.D.R1D J) (RI : D0.AS0.RT0 J t)
         (lf : D0.LFj0 J t RI) (R1 : D0.AS0.R1T0 J t RI)
       → D0.AS0.Up0.RSTy0 J t RI R1
           (D0.M.Sj J (D0.M.D.dg J t) (D0.M.D.cenAt1 J (D0.M.D.dg J t) (D0.r1t0 J t RI lf R1)))
           (D0.M.Pj (W.suc J) (D0.M.D.dg (W.suc J) (t ,ᵉ D0.r1t0 J t RI lf R1)))
           (RIn J (t ,ᵉ D0.r1t0 J t RI lf R1))
  rsAt J t RI lf R1 =
    IC2.Inst.AtJ.WithKD.WithRI.rs hP ρN sh' r2J h1J cJ h1 base J (D0.M.D.dg (W.suc J) (t ,ᵉ D0.r1t0 J t RI lf R1))
      (kDat J (D0.M.D.dg (W.suc J) (t ,ᵉ D0.r1t0 J t RI lf R1)))
      (D0.AS0.fullS J t RI R1) R1

  -- The label faces' reading at level 1 + J on the diagonal.
  lfAt : (J : W.ℕᵉ) (t : D0.M.D.R1D (W.suc J)) → D0.LFj0 (W.suc J) t (RIn J t)
  lfAt J t = IC2.Inst.AtJ.lf hP ρN sh' r2J h1J cJ h1 base J (D0.M.D.dg (W.suc J) t)

  -- The Wire0 instance from level 0 alone: the simplicial model's relation,
  -- the label faces' reading and R(0, 1) at the joint's State; above it RIn,
  -- lfAt and rsAt.
  module FromBase (RI₀ : D0.AS0.RT0 W.zero ttᵉ) (lf₀ : D0.LFj0 W.zero ttᵉ RI₀) (base₀ : D0.AS0.R1T0 W.zero ttᵉ RI₀) where

    RI : (j : W.ℕᵉ) (t : D0.M.D.R1D j) → D0.AS0.RT0 j t
    RI W.zero    t = RI₀
    RI (W.suc J) t = RIn J t

    lf : (j : W.ℕᵉ) (t : D0.M.D.R1D j) → D0.LFj0 j t (RI j t)
    lf W.zero    t = lf₀
    lf (W.suc J) t = lfAt J t

    module Wi = D0.Wire0 RI lf base₀ (λ j t R1 → rsAt j t (RI j t) (lf j t) R1)

    diag : (j : W.ℕᵉ) → D0.M.D.R1D j
    diag = Wi.diag
