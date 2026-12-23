{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The cone of a top simplex is a telescope of layers: its labels, its paths,
-- and then its cells, level by level.
--
-- This is the form of a cone that the contraction of a face needs
-- (DependentSide.Layers).
--
--   labels t, paths p, then the cells level by level
--   (Assembly.Layers.Lay.layC: Peel's top telescope Tops i, and the last
--   level),
--
-- so ⌈ i ⌉ + 3 layers at the Cayley side's level i.  layE's forward map
-- computes layer by layer (Σ-fib, then layCE backwards: its forward
-- direction is snocE and Σ-base, so the inverse is the one that reads the
-- levels).
--
-- At level j of the StepS (Assembly.ConeStep.LvlS), lay is layE at the cone
-- of Assembly.ConeStepBase.CSA at ≤r, spelled as CSA unfolds there.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Assembly.LayeredCones where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib)
open import Cayley.Instances.SemiSimplicialTypes using (_<_)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
open import Cayley.Comparison.DependentSide.Layers using (Tel ; Pt)
open import Cayley.Comparison.Assembly.Layers using (module Lay)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (≤r)
import Cayley.Comparison.CayleySide.Main as CayleySide
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; ltA ; ρat ; cellsC ; CSA)

module Layers (i : ℕᵉ) (m : ℕ) (hm : H.M i < m) (X : H.Sp.ObS i → Set) (F : H.Sp.SmallF i X) (φ : H.Sp.Smallφ i X F) where

  -- Peel's top telescope of the cone at top data t, p, as layers.
  module LC (t : H.CN.AtL.Ftop i m hm X F φ) (p : H.CN.AtL.φtop i m hm X F φ t) =
    Lay (H.CN.AtL.B⊤.G i m hm X F φ) (H.CN.AtL.B⊤.pr i m hm X F φ) (H.CN.AtL.BS.G i m hm X F φ) (H.CN.AtL.BS.pr i m hm X F φ)
        (H.CN.AtL.AtTop.T⊤.Pc i m hm X F φ t p) (H.CN.AtL.AtTop.T⊤.Ac i m hm X F φ t p)
        (H.CN.AtL.AtTop.T⊤.stc i m hm X F φ t p) (H.CN.AtL.AtTop.T⊤.zc i m hm X F φ t p)
        (H.CN.AtL.TS.Pc i m hm X F φ) (H.CN.AtL.TS.Ac i m hm X F φ) (H.CN.AtL.TS.stc i m hm X F φ) (H.CN.AtL.TS.zc i m hm X F φ)
        (H.CN.AtL.AtTop.T⊤.Top i m hm X F φ t p) (H.CN.AtL.AtTop.T⊤.Rest i m hm X F φ t p) (H.CN.AtL.AtTop.T⊤.spl i m hm X F φ t p)

  module _ (r : (t : H.CN.AtL.Ftop i m hm X F φ) (p : H.CN.AtL.φtop i m hm X F φ t) → H.CN.AtL.AtTop.R1c i m hm X F φ t p)
           (λ' : H.CN.AtL.TS.Pc i m hm X F φ i (H.CN.AtL.gs i m hm X F φ)) where

    -- The cells at labels t, p.
    layP : (t : H.CN.AtL.Ftop i m hm X F φ) (p : H.CN.AtL.φtop i m hm X F φ t) → Tel (suc ⌈ i ⌉)
    layP t p = LC.layC t p i (H.CN.AtL.g⊤ i m hm X F φ) (H.CN.AtL.gs i m hm X F φ) (fst (r t p)) λ'

    -- The cone's layers.
    TLc : Tel (suc (suc (suc ⌈ i ⌉)))
    TLc = H.CN.AtL.Ftop i m hm X F φ , (λ t → H.CN.AtL.φtop i m hm X F φ t , (λ p → layP t p))

    layE : H.CN.AtL.Cone i m hm X F φ r λ' ≃ Pt (suc (suc (suc ⌈ i ⌉))) TLc
    layE = Σ-fib {A = H.CN.AtL.Ftop i m hm X F φ}
                 {B = λ t → Σ (H.CN.AtL.φtop i m hm X F φ t) (λ p → H.CN.AtL.AtTop.Cells i m hm X F φ t p (r t p) λ')}
                 {C = λ t → Σ (H.CN.AtL.φtop i m hm X F φ t) (λ p → Pt (suc ⌈ i ⌉) (layP t p))}
                 (λ t → Σ-fib {A = H.CN.AtL.φtop i m hm X F φ t}
                              {B = λ p → H.CN.AtL.AtTop.Cells i m hm X F φ t p (r t p) λ'}
                              {C = λ p → Pt (suc ⌈ i ⌉) (layP t p)}
                              (λ p → ≃-sym (LC.layCE t p i (H.CN.AtL.g⊤ i m hm X F φ) (H.CN.AtL.gs i m hm X F φ) (fst (r t p)) λ')))

------------------------------------------------------------------------
-- At the StepS of level j (core dimension K): the cones CSA at ≤r, the first
-- peel's cones of the top simplices, in layers.  Every argument is spelled as
-- CSA unfolds at ≤r.

module AtLvl (j : ℕᵉ) (hp : HypP j) (ρN : R1N j) (K : DepN.ℕᵉ) where

  nLA : CayleySide.Dataᴾ j (CayleySide.γδ j) → ℕ
  nLA L = suc (suc (suc ⌈ j ⌉))

  TLA : (L : CayleySide.Dataᴾ j (CayleySide.γδ j)) → Tel (nLA L)
  TLA L = Layers.TLc j (num (suc (H.M j)) {K} {K} ≤r) (ltA j {K} {K} ≤r) (fst L) (fst (snd L)) (fst (snd (snd L)))
                     (ρat j (hρ hp) ρN {K} {K} ≤r (fst L) (fst (snd L)) (fst (snd (snd L))))
                     (cellsC j L (num (suc (H.M j)) {K} {K} ≤r) (ltA j {K} {K} ≤r))

  layA : (L : CayleySide.Dataᴾ j (CayleySide.γδ j)) → CSA j (hρ hp) ρN L {K} ≤r ≃ Pt (nLA L) (TLA L)
  layA L = Layers.layE j (num (suc (H.M j)) {K} {K} ≤r) (ltA j {K} {K} ≤r) (fst L) (fst (snd L)) (fst (snd (snd L)))
                       (ρat j (hρ hp) ρN {K} {K} ≤r (fst L) (fst (snd L)) (fst (snd (snd L))))
                       (cellsC j L (num (suc (H.M j)) {K} {K} ≤r) (ltA j {K} {K} ≤r))
