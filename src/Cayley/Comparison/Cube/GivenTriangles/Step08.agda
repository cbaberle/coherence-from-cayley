{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Carrying the triangle (L, T, T′) to the model's canonical form and back is
-- the identity, in chains 1 and 2.
--
-- This is the triangle in which the two chains meet.  For F = 1·023 and
-- 2·023:
--
--   fromC-toC·F   the round trip between the restated side and the canonical
--                 one (CanonicalPoints's triTl-ε along canPath);
--   roundε·F      tr3 (cellTr-ε …) (from (to t)) ≡ t, where to = toC ∘ toG
--                 goes from the given triangles over the given packages to
--                 ClosureConditionFaces's canonical ones, and from =
--                 fromG ∘ fromC goes back.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.DependentSide.Tower using (suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition using (module CCF)
open import Cayley.Comparison.Cube.GivenTriangles.Step07 using (module Round)
import Cayley.Comparison.Cube.GivenTriangles.ClosureConditionFaces as CF
import Cayley.Comparison.Cube.GivenTriangles.Step06 as LM

module Sp (k : ℕʷ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    hM : M < suc M
    hM = Models.<-suc M M

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- References.

      HL = LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT = LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT
      mL = LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT = LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT
      X1 = CF.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv1 = CF.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv1 = CF.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY1 = CF.Sp.AtD.AtL.mY1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT' = LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT' = LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLT = LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιθ = LM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LT·1 = LM.Sp.AtD.AtL.e·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·TT′·1 = LM.Sp.AtD.AtL.e·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₃1·023 = LM.Sp.AtD.AtL.e₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E1·023 = LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      L1·023 = LM.Sp.AtD.AtL.L1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      σ1·023 = LM.Sp.AtD.AtL.σ1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₁1·023 = CF.Sp.AtD.AtL.ι₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁1·023 = CF.Sp.AtD.AtL.G₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁1·023 = CF.Sp.AtD.AtL.GY₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁1·023 = CF.Sp.AtD.AtL.M₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁1·023 = CF.Sp.AtD.AtL.Y₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂1·023 = CF.Sp.AtD.AtL.ι₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂1·023 = CF.Sp.AtD.AtL.G₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂1·023 = CF.Sp.AtD.AtL.GY₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂1·023 = CF.Sp.AtD.AtL.M₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂1·023 = CF.Sp.AtD.AtL.Y₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃1·023 = CF.Sp.AtD.AtL.GY₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃1·023 = CF.Sp.AtD.AtL.Y₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl1·023 = CF.Sp.AtD.AtL.Tl1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm1·023 = CF.Sp.AtD.AtL.Tlm1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀1·023 = CF.Sp.AtD.AtL.d₀1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Q1·023 = CF.Sp.AtD.AtL.Q1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R1·023 = CF.Sp.AtD.AtL.R1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      dq1·023 = CF.Sp.AtD.AtL.dq1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      cc1·023 = CF.Sp.AtD.AtL.cc1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      toC1·023 = LM.Sp.AtD.AtL.toC1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      fromC1·023 = LM.Sp.AtD.AtL.fromC1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      X2 = CF.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv2 = CF.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv2 = CF.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY2 = CF.Sp.AtD.AtL.mY2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LT·2 = LM.Sp.AtD.AtL.e·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·TT′·2 = LM.Sp.AtD.AtL.e·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₃2·023 = LM.Sp.AtD.AtL.e₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E2·023 = LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      L2·023 = LM.Sp.AtD.AtL.L2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      σ2·023 = LM.Sp.AtD.AtL.σ2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₁2·023 = CF.Sp.AtD.AtL.ι₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁2·023 = CF.Sp.AtD.AtL.G₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁2·023 = CF.Sp.AtD.AtL.GY₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁2·023 = CF.Sp.AtD.AtL.M₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁2·023 = CF.Sp.AtD.AtL.Y₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂2·023 = CF.Sp.AtD.AtL.ι₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂2·023 = CF.Sp.AtD.AtL.G₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂2·023 = CF.Sp.AtD.AtL.GY₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂2·023 = CF.Sp.AtD.AtL.M₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂2·023 = CF.Sp.AtD.AtL.Y₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃2·023 = CF.Sp.AtD.AtL.GY₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃2·023 = CF.Sp.AtD.AtL.Y₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl2·023 = CF.Sp.AtD.AtL.Tl2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm2·023 = CF.Sp.AtD.AtL.Tlm2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀2·023 = CF.Sp.AtD.AtL.d₀2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Q2·023 = CF.Sp.AtD.AtL.Q2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R2·023 = CF.Sp.AtD.AtL.R2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      dq2·023 = CF.Sp.AtD.AtL.dq2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      cc2·023 = CF.Sp.AtD.AtL.cc2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      toC2·023 = LM.Sp.AtD.AtL.toC2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      fromC2·023 = LM.Sp.AtD.AtL.fromC2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- (L, T, T′), chain 1.
      fromC-toC·1·023 : _
      fromC-toC·1·023 = CCF.At.Gv.Cmp.fromC-toC X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 GY₃1·023 Y₃1·023 (Tl1·023 , Tlm1·023) d₀1·023 E1·023 L1·023 Q1·023 R1·023 dq1·023 cc1·023

      roundε·1·023 : _
      roundε·1·023 = Round.roundε ιLT ιθ HL HT HT' mL mT mT' e·LT·1 e·TT′·1 (e₃1·023 E1·023) (σ1·023 E1·023) _ toC1·023 fromC1·023 fromC-toC·1·023

      -- (L, T, T′), chain 2.
      fromC-toC·2·023 : _
      fromC-toC·2·023 = CCF.At.Gv.Cmp.fromC-toC X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 GY₃2·023 Y₃2·023 (Tl2·023 , Tlm2·023) d₀2·023 E2·023 L2·023 Q2·023 R2·023 dq2·023 cc2·023

      roundε·2·023 : _
      roundε·2·023 = Round.roundε ιLT ιθ HL HT HT' mL mT mT' e·LT·2 e·TT′·2 (e₃2·023 E2·023) (σ2·023 E2·023) _ toC2·023 fromC2·023 fromC-toC·2·023
