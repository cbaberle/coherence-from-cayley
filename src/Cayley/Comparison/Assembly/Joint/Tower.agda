{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The tower of all degrees: explicit steps in dimensions 0 and 1, the joint
-- in dimension 2, and above it one step for each level of the Cayley side.
--
--   dimensions 0, 1   Assembly.Degrees01 (T₂);
--   StepP 2           P₂J: Joint.Peeling.P₂A (the Cayley side's degree-2
--                     data, Data₁ below), its data spelled Cj zero;
--   StepS 2           the joint: a StepS over T₂ ,ᵉ P₂J, with cv₀ (its
--                     cone at n = 3 is that of the first peel at level 0);
--   StepP (3 + j)     Assembly.PeelingStepInstance.stepP at the Cayley
--                     side's level j, over the cones of the StepS at
--                     dimension 2 + j, through its cv;
--   StepS (3 + j)     an input here (Ins, below); Assembly.Tower.Inputs
--                     builds it.
--
-- The tower recurses on the Cayley side's level j (Translation.Words's ℕᵉ),
-- its dimension dim j = 2 + j (DependentSide.Tower's): the data of degrees
-- ≤ 2 + j are Cj j = CayleySide.Main j's Dataᴾ γδ, so the next level's lower
-- data are this level's data with the same spelling (CayleySide.Main (suc
-- j)).  Recursing on DependentSide.Tower's K with the Cayley side at toW K,
-- the two spellings CayleySide.Main (toW (suc K)) and CayleySide.Main (suc
-- (toW K)) met, and their comparison did not finish in 10 minutes
-- (Assembly.TowerHypotheses).  On the DependentSide.Tower side, dim (suc j)
-- reduces to suc (dim j) wherever a type needs it.  Dimension 3 is built
-- from the joint directly (twr, peelK at suc zero), never by comparing the
-- joint's type with the tower's (see twr).
--
-- The StepS at dimension k has the type StepSᵀ k (the tower prefix), and the
-- prefix is built from the StepS below it, so the inputs form a tower: Ins j
-- is the StepS at dimensions 3 … 1 + j, each over the prefix that the ones
-- below it produce, each with its cv (the cone of the first peel at level j'
-- against its cones at n = 3 + j': λ L → ≃-refl when its CS' at n = 3 + j',
-- h = ≤r is Assembly.PeelingStep's ConeA on the nose).
--
-- The StepP at dimension 2 + j is a record whose C' is Cj j for variable
-- j and whose peel is by cases (peelK), so that the next level's StepP
-- finds its lower data on the nose.  The comparison in degree ≤ 2 + j is
-- then cmpH j i = cmp (dim j) (instH j i) : Cj j ≃ Dep≤ (dim j), with no
-- coercion between the two copies of ℕᵉ.
--
-- Parameters: hP, exactly the hypotheses of the StepPs
-- (Assembly.PeelingHypotheses, per Cayley-side level).
------------------------------------------------------------------------

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)

module Cayley.Comparison.Assembly.Joint.Tower (hP : (j : W.ℕᵉ) → HypP j) where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Dep≤)
open import Cayley.Comparison.Assembly.Interface
open import Cayley.Comparison.Assembly.Degrees01 using (T₂)
open import Cayley.Comparison.Assembly.Joint.Peeling using (peel₂)
import Cayley.Comparison.Assembly.PeelingStepInstance as PeelingStepInstance
import Cayley.Comparison.Assembly.PeelingStep as PeelingStep
import Cayley.Comparison.CayleySide.Main as CayleySide
open import Cayley.Comparison.Assembly.TowerHypotheses using (dim ; hρ ; hρB ; hr2)

-- The Cayley side's StepP and the first peel's cone at level j.
module PS (j : W.ℕᵉ) = PeelingStep j (hρ (hP j)) (hρB (hP j)) (hr2 (hP j))
module PI (j : W.ℕᵉ) = PeelingStepInstance j (hρ (hP j)) (hρB (hP j)) (hr2 (hP j))

------------------------------------------------------------------------
-- The data of degrees ≤ 2 + j, and cv.

Cj : W.ℕᵉ → Set₁
Cj j = CayleySide.Dataᴾ j (CayleySide.γδ j)

-- An inner type as an outer one (the second component of Σᵉ is outer).
record Box (A : Set₁) : SSet₁ where
  constructor box
  field
    unbox : A
open Box public

-- The first peel's cone at level j against the cones CS of dimension ≤ 2 + j,
-- at n = 3 + j.
Cv : (j : W.ℕᵉ) → (Cj j → (n : ℕᵉ) → suc (dim j) ≤ᵉ n → Set) → SSet₁
Cv j CS = Box ((L : Cj j) → PS.ConeA j L ≃ CS L (suc (dim j)) ≤r)

-- The StepP at dimension 2: Joint.Peeling.P₂A with its data spelled Cj zero
-- and its dimension dim zero, as the tower spells them, so that the
-- joint's prefix is the tower's on the nose at dimension 3 (twr).
P₂J : StepP (dim W.zero) (Cᵀ (dim W.zero) T₂) (CSᵀ (dim W.zero) T₂)
P₂J = record { C' = Cj W.zero ; peel = peel₂ }

-- The degree-2 joint: StepS 2 over Assembly.Degrees01's T₂ and P₂J, with cv₀.
Joint : SSet₂
Joint = Σᵉ (StepSᵀ (dim W.zero) (T₂ ,ᵉ P₂J)) (λ S → Cv W.zero (StepS.CS' S))

------------------------------------------------------------------------
-- The tower, over the joint and the inputs.

module Build (joint : Joint) where

  -- The signatures first: each type may mention the ones above it.
  Ins   : W.ℕᵉ → SSet₂
  InS   : (j : W.ℕᵉ) → Ins j → SSet₂
  twr   : (j : W.ℕᵉ) → Ins j → Tower (dim j)
  peelK : (j : W.ℕᵉ) (i : Ins j)
        → Cj j ≃ Σ (Cᵀ (dim j) (twr j i)) (λ L → Σ Set (λ X → X → CSᵀ (dim j) (twr j i) L (dim j) ≤r))
  PK    : (j : W.ℕᵉ) (i : Ins j) → StepP (dim j) (Cᵀ (dim j) (twr j i)) (CSᵀ (dim j) (twr j i))
  instH : (j : W.ℕᵉ) → Ins j → TowerP (dim j)

  -- The construction inputs for TowerP (2 + j): the StepS at dimensions
  -- 3 … 1 + j.
  Ins W.zero    = ⊤ᵉ
  Ins (W.suc j) = Σᵉ (Ins j) (InS j)

  -- The clauses, each after those its type-checking unfolds.

  -- The StepP at 2 + j: its data are Cj j for variable j.
  PK j i = record { C' = Cj j ; peel = peelK j i }

  instH j i = twr j i ,ᵉ PK j i

  InS W.zero    i = ⊤ᵉ
  InS (W.suc j) i = Σᵉ (StepSᵀ (dim (W.suc j)) (instH (W.suc j) i)) (λ S → Cv (W.suc j) (StepS.CS' S))

  -- Dimension 3 is built from the joint over T₂ ,ᵉ P₂J, not over
  -- instH zero _: the joint's type against StepSᵀ (dim zero)
  -- (instH zero _) unfolded StepSᵀ before reducing twr zero _ to T₂, and
  -- compared e< (dim zero) T₂ with e< (dim zero) (twr zero _) past 12 GB.
  twr W.zero             i = T₂
  twr (W.suc W.zero)     i = (T₂ ,ᵉ P₂J) ,ᵉ fstᵉ joint
  twr (W.suc (W.suc j))  i = instH (W.suc j) (fstᵉ i) ,ᵉ fstᵉ (sndᵉ i)

  peelK W.zero            i = peel₂
  peelK (W.suc W.zero)    i =
    StepP.peel (PI.stepP W.zero (dim (W.suc W.zero)) (StepS.CS' (fstᵉ joint)) (unbox (sndᵉ joint)))
  peelK (W.suc (W.suc j)) i =
    StepP.peel (PI.stepP (W.suc j) (dim (W.suc (W.suc j))) (StepS.CS' (fstᵉ (sndᵉ i))) (unbox (sndᵉ (sndᵉ i))))

  -- The comparison in degree ≤ 2 + j, with no coercion.
  cmpH : (j : W.ℕᵉ) (i : Ins j) → Cj j ≃ Dep≤ (dim j)
  cmpH j i = cmp (dim j) (instH j i)
