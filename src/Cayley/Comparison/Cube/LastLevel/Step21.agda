{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the last level the new cells of U and U′ are related, at the cube's
-- points.
--
-- This is Step20's hypothesis, from Steps 18 and 19.
--
--   ρUU      Step20's RUUT at every cX, μ, wL and θ: Step19.ruu (the
--            relation moved to the canonical partners over NxU k) at
--            Step18.ruu0 (the top roots) at h := huu.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.LastLevel.Step21 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow
import Cayley.Comparison.Cube.Tower.Step19 as CW
import Cayley.Comparison.Cube.TowerState.Step08 as KR
import Cayley.Comparison.Cube.TowerState.State as KR2
open import Cayley.Correctness.Translation.Words using ()
import Cayley.Comparison.Cube.TowerState.ParameterTypes as KR5
import Cayley.Comparison.Cube.LastLevel.Step02 as KR6
import Cayley.Comparison.Assembly.PeelingTails as PeelingTails

import Cayley.Comparison.Cube.LastLevel.Step20 as KV3
import Cayley.Comparison.Cube.LastLevel.Step18 as KUU1
import Cayley.Comparison.Cube.LastLevel.Step19 as KUU2

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtW (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥)
               (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))))
                     → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (ν : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (cz : (θ : Δ₊ (suc M) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) where

      module Last (TetSt : KR5.Sp.AtD.AtW.TetStT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (fib : KR5.Sp.AtD.AtW.FibT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz TetSt)
                  (agr : KR5.Sp.AtD.AtW.AgrT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz TetSt fib) (tetW : KR5.Sp.AtD.AtW.TetWT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz TetSt fib)
                  (ts0 : KR5.Sp.AtD.AtW.Ts0T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz TetSt) where

        opaque
          unfolding KR.Sp.AtD.AtW.R2T HT.Sp.AtD.AtL.AtB.HX ConePeeling.AtData.AtTP.AtW.Big.top ConePeeling.AtData.AtTP.Sml.top KR2.Sp.AtD.AtW.EVθ CW.Sp.AtD.AtTh.AtL.StepW KR5.Sp.AtD.AtW.TowerQ.Q2GT KR5.Sp.AtD.AtW.TowerQ.F2GT PeelingTails.EvalTail.R2F Tow.Sp.AtD.AtTh.AtL.stp HT.Sp.AtD.AtL.AtB.W.W.Mod.Top Tow.Sp.AtD.AtTh.AtL.G.Pm KR.Sp.AtD.AtW.LevT KR.Sp.AtD.AtW.BR2T HT.Sp.AtD.AtL.AtB.W.W.Mod.pt KV3.Sp.AtD.AtW.Last.RUUT KUU1.Sp.AtD.AtW.RUU0T KUU2.Sp.AtD.AtW.RUUS

          -- LastLevel.Step20's RUUT: the top roots (KUU1, at h := huu) moved
          -- to the canonical partners over NxU k (KUU2).
          ρUU : (cX : (KR6.Sp.AtD.AtW.CXT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz)) (μ : (KR6.Sp.AtD.AtW.MuT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz)) (wL : (KR6.Sp.AtD.AtW.WLT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) μ) (θ : Δ₊ (suc M) n)
              → KV3.Sp.AtD.AtW.Last.RUUT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz TetSt fib agr tetW ts0 cX μ wL θ
          ρUU cX μ wL θ = KUU2.Sp.AtD.AtW.ruu k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz cX θ (KUU1.Sp.AtD.AtW.ruu0 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz cX θ (KUU1.Sp.AtD.AtW.huu k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz cX θ))
