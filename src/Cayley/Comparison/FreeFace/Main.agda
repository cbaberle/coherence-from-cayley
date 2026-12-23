{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (H1), at every level: each cell through a face contains the matching cell
-- of the smaller cone exactly once, as a free face.
--
-- The only condition is that the equivalence (R1) of the first peel respects
-- the object at which words start (SplitSH, from FreeFace.RootSplit).
-- Naturality.RestParts proves this, and Coherence.FreeFaceInstance combines
-- the two.
--
--   s0W       FreeFace.Cells.S0, the level-0 slot below the top at every
--             Cayley-side level k: LevelZero.Step24's LOP0.lvlOb0F (its slot
--             form LiftFormP IdArg IdPt IdLift is Assembly.SlotForms.SFM.SF
--             zero by computation);
--   top0W     FreeFace.Cells.TopAll zero, the top slot at Cayley-side level
--             0: LevelZero.Step24's L0Top.LTP0.topOb0F;
--   topAllW   TopAll j at every j: top0W at zero, FreeFace.Cells.topAll-suc
--             with Word.Step08's genH-pf at suc;
--   h1G       FreeFace.Cells.AtJ.h1 with genH-pf j, s0W, topAllW j: for any
--             hp, ρN, ρ₊, ρN₊, K, eK and sh', SplitSH sh' → H1Hyp sh'.
--
-- Every name from another module is the original one, applied to the
-- whole telescope.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Main where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open W using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.DependentSide.Tower as DepN
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
import Cayley.Comparison.Assembly.ConeStepFields as KI
import Cayley.Comparison.FreeFace.OverParts as H1
import Cayley.Comparison.FreeFace.Cells as CA
import Cayley.Comparison.FreeFace.Word.Step08 as KCo
import Cayley.Comparison.FreeFace.LevelZero.Step24 as L0

------------------------------------------------------------------------
-- The level-0 slots.

s0W : CA.S0
s0W k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz gb gs h λ' g hV gc μ ws π τ spA =
  L0.L0KabI.AtD.AtC.AtG.LOP0.lvlOb0F k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
    gb gs h λ' g hV gc μ ws π τ spA

top0W : CA.TopAll zero
top0W n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ spA =
  L0.L0Top.AtD.AtC.AtG.LTP0.topOb0F n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
    hT Wt μ π τ spA

------------------------------------------------------------------------
-- The top slot at every stage-A level.

topAllW : (j : ℕᵉ) → CA.TopAll j
topAllW zero    = top0W
topAllW (suc j) = CA.topAll-suc j (KCo.KC.genH-pf (suc j))

------------------------------------------------------------------------
-- (H1) over any bases and any sh' split by root.

h1G : (j : ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (suc j)) (ρN₊ : R1N (suc j))
      (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j))
      (sh' : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK)
    → H1.AtJ.SplitSH j hp ρN ρ₊ ρN₊ K eK sh'
    → KI.KI.WithS.H1Hyp j hp ρN ρ₊ ρN₊ K eK sh'
h1G j hp ρN ρ₊ ρN₊ K eK sh' sp =
  CA.AtJ.h1 j hp ρN ρ₊ ρN₊ K eK (KCo.KC.genH-pf j) s0W (topAllW j) sh' sp
