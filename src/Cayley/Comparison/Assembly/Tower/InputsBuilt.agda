{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The inputs of the tower from the hypotheses (R1), (R2), (H1), and (C) in
-- the forms in which later modules prove them.
--
--   sh, Kθ, ffl, dE   from Assembly.ConeStepFields at every level:
--                     Assembly.ConeSplit's hypotheses (with hT, h⊤, r⊤ at
--                     every label; h⊤, r⊤ as Assembly.FaceRelation's tower
--                     StT, over the points of the label cone's ⊤-model over
--                     its own lower cells only), and (H1) as products of
--                     lifts and based path spaces;
--   HypsO j           (C) below level j, each level's in the original form
--                     (Assembly.ConeStepFields.WithS.WC.CentreO: an element
--                     of the data through θ at the restricted cone), stated
--                     with the comparison that the levels below build
--                     (Tower.Inputs's b and its tower B.twr, at conv of the
--                     levels below);
--   conv              HypsO j → Tower.Inputs.Hyps j, by
--                     Assembly.ConeStepFields's centreOf at each level.
------------------------------------------------------------------------

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; module Lvl)
open import Cayley.Comparison.Assembly.Interface using (Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ ; ⊤ᵉ ; ttᵉ ; e< ; eSk)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
open import Cayley.Comparison.Assembly.LayeredCones using (module AtLvl)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)

module Cayley.Comparison.Assembly.Tower.InputsBuilt
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  -- Assembly.ConeSplit's (R1) and (R2), with hT, h⊤, r⊤ at every label
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  -- the degree-2 joint's hypotheses (Joint.Main)
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  -- (H1) in support form
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  where

sh : (j : W.ℕᵉ) → Lvl.SplitHyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
sh j = KI.shOf j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j)

Kθ : (j : W.ℕᵉ) → LvlS.KT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j)))
Kθ j = KI.WithS.Kθ j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j)

ffl : (j : W.ℕᵉ) → LvlS.FFT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j)
ffl j = KI.WithS.ffl j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j) (h1 j)

dE : (j : W.ℕᵉ) → LvlS.DET j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j) (sh j) (AtLvl.layA j (hP j) (ρN j) (dim (W.suc j)))
dE j = KI.WithS.dE j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j)

------------------------------------------------------------------------
-- (C) in its original form, as a tower.

HypsO   : W.ℕᵉ → SSet₂
conv    : (j : W.ℕᵉ) → HypsO j → Fill.Hyps hP ρN sh r2J h1J cJ Kθ ffl dE j
CenO    : (j : W.ℕᵉ) → Fill.Hyps hP ρN sh r2J h1J cJ Kθ ffl dE j → SSet₁
cenConv : (j : W.ℕᵉ) (hs : Fill.Hyps hP ρN sh r2J h1J cJ Kθ ffl dE j) → CenO j hs → Fill.CenT hP ρN sh r2J h1J cJ Kθ ffl dE j hs

CenO W.zero hs = Fill.CenT hP ρN sh r2J h1J cJ Kθ ffl dE W.zero hs
CenO (W.suc W.zero) hs =
  KI.WithS.WC.CentreO W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (sh' W.zero)
    (e< (dim (W.suc W.zero)) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) hs)))
    (eSk (dim (W.suc W.zero)) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) hs)))
CenO (W.suc (W.suc j)) hs =
  KI.WithS.WC.CentreO (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) (sh' (W.suc j))
    (e< (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) hs)))
    (eSk (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) hs)))

cenConv W.zero hs c = c
cenConv (W.suc W.zero) hs c =
  KI.WithS.WC.centreOf W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (sh' W.zero)
    (e< (dim (W.suc W.zero)) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) hs)))
    (eSk (dim (W.suc W.zero)) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) hs)))
    c
cenConv (W.suc (W.suc j)) hs c =
  KI.WithS.WC.centreOf (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) (sh' (W.suc j))
    (e< (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) hs)))
    (eSk (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) (Fill.b hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) hs)))
    c

HypsO W.zero    = ⊤ᵉ
HypsO (W.suc j) = Σᵉ (HypsO j) (λ ho → CenO j (conv j ho))

conv W.zero    ho = ttᵉ
conv (W.suc j) ho = conv j (fstᵉ ho) ,ᵉ cenConv j (conv j (fstᵉ ho)) (sndᵉ ho)
