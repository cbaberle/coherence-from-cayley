{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The labels that the tower of the assembly reads are those that the
-- splitting at a single level reads.
--
-- The tower's splitting at level j is brj j followed by that of
-- Assembly.ConeStep.LvlS j, and brj is an identity equivalence, so the two
-- agree by refl, with one clause for each case of j.
--
--   splitJ₀, splitJS   the tower's split label is LvlS j's (refl), at
--            j = 0 and at j = 1 + j'.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Keep.Step04 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; module Lvl)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; StepS ; fstᵉ)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
open import Cayley.Comparison.Assembly.LayeredCones using (module AtLvl)
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.Tower.Inputs as Fill

module AtFill
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh : (j : W.ℕᵉ) → Lvl.SplitHyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (Kθ : (j : W.ℕᵉ) → LvlS.KT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))))
  (ffl : (j : W.ℕᵉ) → LvlS.FFT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j))
  (dE : (j : W.ℕᵉ) → LvlS.DET j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j) (sh j) (AtLvl.layA j (hP j) (ρN j) (dim (W.suc j))))
  where

  -- One lemma for each case of j: the tower's labels are peelK's, and
  -- the two label types meet only once j is a constructor.
  splitJ₀ : (hs : Fill.Hyps hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero)) (c : Fill.CenT hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) hs)
           (L' : CayleySide.Dataᴾ (W.suc W.zero) (CayleySide.γδ (W.suc W.zero))) (n : DepN.ℕᵉ) (h : suc (dim (W.suc W.zero)) ≤ᵉ n)
           (cw : Fill.CSd hP ρN sh r2J h1J cJ Kθ ffl dE W.zero L' n h) (θ : Th DepN.⌈ suc (dim (W.suc W.zero)) ⌉ DepN.⌈ suc n ⌉)
         → fst (snd (fst (StepS.split (fstᵉ (Fill.s hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc W.zero) hs c)) L' n h) cw) θ)
         ≡ fst (snd (fst (LvlS.AtS.split W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (sh W.zero) n h L') cw) θ)
  splitJ₀ hs c L' n h cw θ = refl

  splitJS : (j : W.ℕᵉ) (hs : Fill.Hyps hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j))) (c : Fill.CenT hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) hs)
           (L' : CayleySide.Dataᴾ (W.suc (W.suc j)) (CayleySide.γδ (W.suc (W.suc j)))) (n : DepN.ℕᵉ) (h : suc (dim (W.suc (W.suc j))) ≤ᵉ n)
           (cw : Fill.CSd hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc j) L' n h) (θ : Th DepN.⌈ suc (dim (W.suc (W.suc j))) ⌉ DepN.⌈ suc n ⌉)
         → fst (snd (fst (StepS.split (fstᵉ (Fill.s hP ρN sh r2J h1J cJ Kθ ffl dE (W.suc (W.suc j)) hs c)) L' n h) cw) θ)
         ≡ fst (snd (fst (LvlS.AtS.split (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) (sh (W.suc j)) n h L') cw) θ)
  splitJS j hs c L' n h cw θ = refl
