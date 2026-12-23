{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The half of the base 3-cell's data that belongs to one level, instantiated
-- at the peel of the big cone at a variable level.
--
--   G1      Chain3.Step13.F1 at that peel, applied once.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step15 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Cube.Chain3.Step13 as R0

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ'))
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- R0.F1 at a variable level's peel, applied once.
      module G1 (j : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) = R0.F1 ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL))
