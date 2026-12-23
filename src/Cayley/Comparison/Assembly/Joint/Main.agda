{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The joint: in dimension 2 the explicit data of degrees at most 1 meet the
-- Cayley side, in the form of one step of the induction, given (R1), (R2),
-- (H1), and (C).
--
-- Joint.FreeFace proves this (H1), and Joint.Step05, Joint.Step09, and
-- Joint.Step10 prove this (C).
--
--   joint : Joint.Tower.Joint hP
--
-- the StepS at dimension 2 over Assembly.Degrees01's T₂ and the tower's P₂J
-- (the Cayley side's degree-2 data over Data₁), with its cv.
--
--   CS'      the Cayley side's cones at level 0 (Assembly.ConeStepBase.CSA
--            zero), on the nose: the StepS at dimension 3 reads them as its
--            CS;
--   D        the layer-0 paths q and the ⊤⊤-model's level-0 part Θ
--            through θ, at the cone of the label (Joint.LayeredRelation.D);
--   split    Joint.Split.splitM, then S₁'s cones over [m] and the faces
--            of [m] transported to DependentSide.Tower's [n];
--   lay, K   one layer (S₁'s cone over [2]) and the relation R
--            (Joint.LayeredRelation);
--   ffl      (H1) through cEm at [2];
--   dE       cEm's round trip at the cone of the label (RT.toA-β), the cone
--            being cEm at the face maps' values on the nose
--            (Joint.LayeredRelation.pC-β), with the implicit points of trE
--            given;
--   centre   (C), as stated over the tower's P₂J;
--   cv       Assembly.ConeStepBase.cvA zero (definitionally ≃-refl).
--
-- Parameters, beyond the tower's hP: exactly the hypotheses consumed,
-- each a property of the Cayley side's readings:
--   ρN₀   (R1) for the cones at level 0 at every top degree
--         (Assembly.ConeStepBase.R1N zero; only to spell CS' as CSA zero
--         does);
--   r2J   (R2) at the second object, level 0 (Joint.Split.R2J);
--   h1J   (H1) at level 0 (Joint.FaceModel.H1J);
--   cJ    (C) (Joint.LayeredRelation.CJ hP: hP only through P₂J's spelling).
------------------------------------------------------------------------

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)

module Cayley.Comparison.Assembly.Joint.Main (hP : (j : W.ℕᵉ) → HypP j) (ρN₀ : R1N W.zero) (r2J : R2J) (h1J : H1J) (cJ : CJ hP) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-base ; trE)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (ℕᵉ ; zero ; suc ; ⌈_⌉)
open import Cayley.Comparison.Assembly.Interface using (StepP ; module StepS ; StepSᵀ ; _≤ᵉ_ ; ≤p ; _,ᵉ_)
open import Cayley.Comparison.Assembly.Degrees01 using (T₂ ; S₁)
open import Cayley.Comparison.Assembly.Joint.Peeling using (P₂A)
open import Cayley.Comparison.Assembly.TowerHypotheses using (dim ; hρ ; hρB ; hr2)
open import Cayley.Comparison.Assembly.ConeStepBase using (CSA ; cvA ; num ; ltA ; ρat ; cellsC)
open import Cayley.Comparison.DependentSide.Layers using (Rel ; FFL)
open import Cayley.Comparison.Assembly.Peeling using (Σ⊤)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.Joint.Tower as Tw
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (C₂ ; module AD ; D ; TL ; lay ; K ; R ; coneN ; thEJ ; pC-β)

------------------------------------------------------------------------
-- The cones of dimension ≤ 2: the Cayley side's at level 0, as the StepS at
-- dimension 3 reads them (its CS is CSA zero on the nose).

CS'J : C₂ → (n : ℕᵉ) → suc (dim W.zero) ≤ᵉ n → Set
CS'J L' n h = CSA W.zero (hρ (hP W.zero)) ρN₀ L' {suc (dim W.zero)} {n} h

------------------------------------------------------------------------
-- The split.

module SpAt (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) where

  module A = AD L' n h
  module I = A.In (ρat W.zero (hρ (hP W.zero)) ρN₀ {suc (dim W.zero)} {n} h (fst L') (fst (snd L')) (fst (snd (snd L'))))
                  (cellsC W.zero L' (num (suc (H.M W.zero)) h) (ltA W.zero h))
                  (r2J (num (suc (H.M W.zero)) h) (ltA W.zero h) (fst L') (fst (snd L')) (fst (snd (snd L'))))

  split : CS'J L' n h
        ≃ Σ (StepS.CS' S₁ (StepP.pL P₂A L') n (≤p h))
            (λ c → (θ : Th (suc (suc (suc zero))) (suc ⌈ n ⌉)) → Σ (StepP.pX P₂A L') (D L' n h θ c))
  split = I.splitM
        ● ≃-sym (Σ-base (coneN L' n h)
                   (λ c₁ → (θ : Th (suc (suc (suc zero))) (suc (num (suc (H.M W.zero)) h))) → Σ (fst L' fzero) (A.DS c₁ θ)))
        ● Σ-fib (λ c → Π-base (thEJ n h) (λ θ → Σ (fst L' fzero) (A.DS (fst (coneN L' n h) c) θ)))

------------------------------------------------------------------------
-- (H1), and (R2) at the label's cone.

fflJ : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) (θ : Th (suc (suc (suc zero))) (suc ⌈ n ⌉))
       (c : StepS.CS' S₁ (StepP.pL P₂A L') n (≤p h))
     → FFL (suc zero) (TL (StepP.pL P₂A L')) (K L' n h θ c)
fflJ L' n h θ c =
    contr-≃ (Σ-base (AD.RT2.toA L' n h) (AD.BS L' n h (fst (coneN L' n h) c) (fst (thEJ n h) θ)))
            (h1J (num (suc (H.M W.zero)) h) (fst (AD.LB.ThΔ L' n h) (fst (thEJ n h) θ))
                 (AD.LB.X L' n h) (AD.LB.F L' n h) (AD.LB.φ L' n h)
                 (fst (fst (AD.RTm.toA L' n h) (fst (coneN L' n h) c))) (snd (fst (AD.RTm.toA L' n h) (fst (coneN L' n h) c))))
  , (λ _ _ → tt)

------------------------------------------------------------------------
-- dE.

dEJ : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) (θ : Th (suc (suc (suc zero))) (suc ⌈ n ⌉))
      (c : StepS.CS' S₁ (StepP.pL P₂A L') n (≤p h)) (x : StepP.pX P₂A L')
    → D L' n h θ c x ≃ Rel (suc zero) (TL (StepP.pL P₂A L')) (K L' n h θ c) (fst (lay (StepP.pL P₂A L')) (StepP.pC P₂A L' x))
dEJ L' n h θ c x =
    trE (AD.BS L' n h (fst (coneN L' n h) c) (fst (thEJ n h) θ))
        {x = AD.Ftx L' n h x , AD.φtx L' n h x}
        {y = fst (AD.RT2.toA L' n h) (fst (AD.T2.cEm L' n h) (AD.Ftx L' n h x , AD.φtx L' n h x))}
        (sym (AD.RT2.toA-β L' n h (AD.Ftx L' n h x , AD.φtx L' n h x)))
  ● trE (R L' n h θ c) {x = fst (AD.T2.cEm L' n h) (AD.Ftx L' n h x , AD.φtx L' n h x)} {y = StepP.pC P₂A L' x}
        (sym (pC-β L' n h x))
  ● ≃-sym Σ⊤

------------------------------------------------------------------------
-- The StepS at dimension 2, and the joint.

SJ : StepSᵀ (dim W.zero) (T₂ ,ᵉ Tw.P₂J hP)
SJ = record
  { CS'    = CS'J
  ; D      = D
  ; split  = SpAt.split
  ; nL     = λ _ → suc zero
  ; TL     = TL
  ; lay    = lay
  ; K      = K
  ; ffl    = fflJ
  ; dE     = dEJ
  ; centre = λ L' n h θ c → cJ L' n h θ c , tt }

joint : Tw.Joint hP
joint = SJ ,ᵉ Tw.box (λ L → cvA W.zero (hρ (hP W.zero)) ρN₀ {suc (dim W.zero)} (hρB (hP W.zero)) (hr2 (hP W.zero)) L)
