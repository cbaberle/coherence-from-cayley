{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For a cone c and a face θ, there is exactly one cone that is related to c
-- by the data through θ, given (H1).
--
-- (C) says which one it is.
--
--   icDG   Σ z. KX.DG … θ c z is contractible: KX.dEG (DG z ≃ the layered
--          relation at the cone's layers), Σ-base along the layers'
--          equivalence (Assembly.LayeredCones.AtLvl.layA), and
--          DependentSide.Layers.layers at Assembly.ConeStepFields's ffl
--          (from h1).
--
-- Relations.Hypotheses.DGat j is KX.DG at sh' j in this spelling, so icDG at
-- level suc J gives the unique centre at the label faces at every level
-- (Step03).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step02 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc ; Thᵉ)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; module Lvl)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
open import Cayley.Comparison.Assembly.LayeredCones using (module AtLvl)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
open import Cayley.Comparison.DependentSide.Layers using (Rel ; layers)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)

module G (j : W.ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (W.suc j)) (ρN₊ : R1N (W.suc j))
         (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j))
         (sh' : KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK)
         (h1 : KI.WithS.H1Hyp j hp ρN ρ₊ ρN₊ K eK sh') where

  icDG : (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) {n : DepN.ℕᵉ} (h : suc K ≤ᵉ n) (θ : Thᵉ (suc K) (suc n))
         (c : LvlS.CS j hp ρN ρ₊ ρN₊ K eK (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L') n (≤p h))
       → isContr (Σ (LvlS.CS j hp ρN ρ₊ ρN₊ K eK (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L') K ≤r)
                    (KI.At.IB.AtH.KX.DG j hp ρN ρ₊ ρN₊ K eK n h L' (fst (sh' n h L')) (fst (snd (sh' n h L')))
                       (fst (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') c))
                       (fst (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') c)))
                       (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') ⌜ θ ⌝)
                       (snd (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') c)))))
  icDG L' {n} h θ c =
    contr-≃ (Σ-fib (λ z → KI.At.IB.AtH.KX.dEG j hp ρN ρ₊ ρN₊ K eK n h L' (fst (sh' n h L')) (fst (snd (sh' n h L')))
                              (fst (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') c))
                              (fst (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') c)))
                              (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') ⌜ θ ⌝)
                              (snd (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (KI.shOf j hp ρN ρ₊ ρN₊ K eK sh') n h L') c)))
                              z))
      (contr-≃ (Σ-base (AtLvl.layA j hp ρN K (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L'))
                       (Rel (AtLvl.nLA j hp ρN K (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L')) (AtLvl.TLA j hp ρN K (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L'))
                            (KI.WithS.Kθ j hp ρN ρ₊ ρN₊ K eK sh' L' n h ⌜ θ ⌝ c)))
               (layers (AtLvl.nLA j hp ρN K (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L')) (AtLvl.TLA j hp ρN K (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L'))
                       (KI.WithS.Kθ j hp ρN ρ₊ ρN₊ K eK sh' L' n h ⌜ θ ⌝ c)
                       (KI.WithS.ffl j hp ρN ρ₊ ρN₊ K eK sh' h1 L' n h ⌜ θ ⌝ c)))
