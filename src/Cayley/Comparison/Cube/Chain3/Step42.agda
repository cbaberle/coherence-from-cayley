{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The level step of the bridge β in the form in which the triangle
-- (L, U′, T′) uses it.
--
-- The given triangles must share their edges on the nose.  D = (L, U, U′)
-- and A′ = (L, U′, T′) do not share (L, U′): D's is the (R2) tower's
-- relocated relation (Tower.Step24.relUη), and A′'s is the big cone's R-LU,
-- joined to it by the bridge Chain3.Step01.shLU′.  So A′ is moved back along
-- the bridge, and its level step is over D's edge step exactly when β's
-- step holds:
--
--   BetaIn    β's shape: ap pE br₁ ≡ sED ∙ br₀ ∙ sym sEA (the bridge one
--             level up, projected, is the D edge's step, the bridge, and
--             the A′ edge's step back);
--   betaIn    Chain3.Step21.betaS is BetaIn at the cube.  D's edge step is
--             Chain3.Step20.qStep, then the (R2) step under relUη.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step42 where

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
import Cayley.Comparison.Cube.Chain3.Step01 as P1
import Cayley.Comparison.Cube.Chain3.Step21 as A6

------------------------------------------------------------------------
-- Generic.

BetaIn : {E₁ E₀ : Set} (pE : E₁ → E₀) {eD₁ eA₁ : E₁} {eD₀ eA₀ : E₀}
         (br₁ : eD₁ ≡ eA₁) (br₀ : eD₀ ≡ eA₀) (sED : pE eD₁ ≡ eD₀) (sEA : pE eA₁ ≡ eA₀) → Set
BetaIn pE br₁ br₀ sED sEA = ap pE br₁ ≡ sED ∙ br₀ ∙ sym sEA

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

      -- β's stated level step (Chain3.Step21.betaS) is MoveA's
      -- hypothesis at the cube: br := Chain3.Step01.shLU′, the D edge's step
      -- sED := A5.qStep ∙ ap V.relUη (RX.relNT-step) (solved by
      -- unification), the A′ edge's step sEA := XB.relNBπ-step.
      betaIn : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU)
             → BetaIn fst ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)
                       ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU))
                       _ ((GlH.Sp.AtD.AtL.XB.relNBπ-step k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL λU)
      betaIn i gU gL λU = A6.Sp.AtD.AtL.betaS k n hn' X' F' φ' t p w θ nIc nIU nIT i gU gL λU
