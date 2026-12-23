{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- SST≤ N ≃ Dep≤ N for every N, with the steps of the tower above degree 1
-- taken as inputs.
--
--   SST≃Dep : (N : ℕᵉ) → SST≤ ⌈ N ⌉ ≃ Dep≤ N
--
-- The cases are:
--
--   N = 0      CayleySide.TruncatedTypes (SST≤-Data), its data in degree 0,
--              and the tower's cmp 0;
--   N = 1      LowDegrees.Degree2.SST≤1≃Dep≤1, and Dep≤ 1 as Dep≤1 (the
--              degree is given to coeS as the literal 1, as that module
--              spells it: with suc zero the check ran for minutes, comparing
--              SST≤ at two spellings of its degree);
--   N = 2 + K  the Cayley side at level j = toW K
--              (CayleySide.Main j .SST≃Dataᴾ γδ) and the tower's
--              cmpH j (stepSA j) : Cj j ≃ Dep≤ (dim j).
--
-- The two copies of ℕᵉ meet only here, in the degrees: CayleySide.Main's
-- degree CayleySide.Main.N (toW K) against ⌈ 2 + K ⌉ (coeS (degE K), on
-- SST≤), and the tower's dim (toW K) against 2 + K (coeD (dimEq K), on
-- Dep≤); both reflᶠ / reflᵉ at closed K.  Spelled through CayleySide.Main.N,
-- the source of CayleySide.Main's comparison is SST≤ on the nose.
--
-- Parameters:
--   hP       the hypotheses of the StepPs, per Cayley-side level
--            (Assembly.PeelingHypotheses);
--   joint    the degree-2 joint: StepS 2 over Assembly.Degrees01's T₂ and
--            P₂A, with cv₀ (Joint.Main);
--   stepSA   the Cayley side's StepS at dimensions 3, 4, …, as a tower
--            (Joint.Tower.Build.Ins): for each level j, the StepS at
--            dimensions 3 … 1 + j, each over the prefix that the ones below
--            it produce, with its cv (Assembly.Tower.Inputs).
------------------------------------------------------------------------

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
import Cayley.Comparison.Assembly.Joint.Tower as Tw
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)

module Cayley.Comparison.Assembly.Tower.Comparison (hP : (j : W.ℕᵉ) → HypP j) (joint : Tw.Joint hP)
                        (stepSA : (j : W.ℕᵉ) → Tw.Build.Ins hP joint j) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (z<s)
open import Cayley.Comparison.DependentSide.Tower using (zero ; suc ; ⌈_⌉ ; reflᶠ ; Dep≤)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.CayleySide.Main as CayleySide
open import Cayley.Comparison.CayleySide.TruncatedData using (base)
open import Cayley.Comparison.LowDegrees.Degree2 using (SST≤1≃Dep≤1)
open import Cayley.Comparison.Assembly.Interface using (cmp ; _,ᵉ_)
open import Cayley.Comparison.Assembly.Degrees01 using (T₀ ; P₀)
open import Cayley.Comparison.Assembly.TowerHypotheses using (toW ; degE ; coeS ; dimEq ; coeD ; agree1)
open Tw hP using (module Build)
open Build joint using (cmpH)

SST≃Dep : (N : ℕᵉ) → SL.SST≤ ⌈ N ⌉ ≃ Dep≤ N
SST≃Dep zero =
    coeS {⌈ zero ⌉} {zero} reflᶠ
  ● SL.SST≤-Data zero z<s
  ● ≃-sym base
  ● cmp zero (T₀ ,ᵉ P₀)
SST≃Dep (suc zero) =
    coeS {⌈ suc zero ⌉} {1} reflᶠ
  ● SST≤1≃Dep≤1
  ● ≃-sym agree1
SST≃Dep (suc (suc K)) =
    coeS {⌈ suc (suc K) ⌉} {CayleySide.N (toW K)} (degE K)
  ● CayleySide.SST≃Dataᴾ (toW K) (CayleySide.γδ (toW K))
  ● cmpH (toW K) (stepSA (toW K))
  ● coeD (dimEq K)
