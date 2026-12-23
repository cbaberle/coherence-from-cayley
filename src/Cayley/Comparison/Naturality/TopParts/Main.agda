{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (R1) and (R2) for the big model and the cones over its top simplices, at
-- every level: all that is needed to split off the top simplices.
--
-- (R1) says that the part of a cone that does not involve the top object is
-- the smaller cone; (R2) says that the part at the top object is a product
-- over the top simplices.  They are bundled as
-- Assembly.TowerHypotheses.HypP:
--
--   hP j = (R1cone, R1big, R2big) at the Cayley side's level j,
--
-- with (R1) from RestParts.Main (r1cone, r1big) and (R2) from TopParts.Tower
-- (r2top at Assembly.PeelingHypotheses's base points).  The ⊤ towers' proofs
-- that nothing maps into the top object are bound in r1N's where block;
-- r2top takes them as a parameter, solved here by unification.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.Main where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
import Cayley.Comparison.Assembly.PeelingHypotheses as PHyp
import Cayley.Comparison.Naturality.RestParts.Main as R1I
import Cayley.Comparison.Naturality.TopParts.Tower as WTow

hP : (j : W.ℕᵉ) → HypP j
hP j =
    R1I.r1cone j
  , R1I.r1big j
  , λ X F φ → WTow.AtX.r2top j X F φ _ j (PHyp.Big.gX j X F φ) (PHyp.Big.C.g⊤ j X F φ) (PHyp.Big.C.gs j X F φ)
