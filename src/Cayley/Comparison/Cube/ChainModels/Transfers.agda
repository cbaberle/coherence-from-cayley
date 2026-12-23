{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The composition of arrows over the tetrahedron, at each of the cube's
-- three chains.
--
-- It combines TransferAtChains with the conditions of ClosureCube (module
-- CQ), so no hypotheses remain.
--
--   Chk       TransferAtChains.J3 at chain k's data, instantiated once (each
--             instantiation checks the chain data against J3's telescope);
--   Wk        Chk.W4G at chain k's condition.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.Transfers where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
import Cayley.Comparison.Cube.ChainModels.ClosureCube as Q5
open import Cayley.Comparison.Cube.ChainModels.TransferAtChains using (module J3)

module CQ (k : ℕʷ) where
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

      open Q5.Sp.AtD.AtL k n hn' X' F' φ' t p w θ nIc nIU nIT using (X1 ; c1 ; Hv1 ; mv1 ; lc1 ; lm1 ; cmp1 ; lcmp1 ; cl1 ; X2 ; c2 ; Hv2 ; mv2 ; lc2 ; lm2 ; cmp2 ; lcmp2 ; cl2 ; X3 ; c3 ; Hv3 ; mv3 ; lc3 ; lm3 ; cmp3 ; lcmp3 ; cl3)

      -- chain 1: J3 instantiated once
      module Ch1 = J3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1
      module W1 = Ch1.W4G cl1

      -- chain 2: J3 instantiated once
      module Ch2 = J3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2
      module W2 = Ch2.W4G cl2

      -- chain 3: J3 instantiated once
      module Ch3 = J3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3
      module W3 = Ch3.W4G cl3

