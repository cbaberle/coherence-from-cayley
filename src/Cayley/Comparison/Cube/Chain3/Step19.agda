{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The level step of the bridge β at the cube's point, by substitution into
-- the general statement of Chain3.Step08.
--
--   inst   Chain3.Step08.compZ at the cube's point: its points, paths, and
--          junctions are those of Chain3.Step16 to Chain3.Step18 and of
--          Tower.Step24 (ηX, ηX₀, ηX-coh), and its base 3-cell is that of
--          Chain3.Step14's G.  Its type is TA's, a δ-redex.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step19 where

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
import Cayley.Comparison.Cube.Tower.Step24 as V
import Cayley.Comparison.Cube.Chain3.Step14 as R1
import Cayley.Comparison.Cube.Chain3.Step16 as P4
import Cayley.Comparison.Cube.Chain3.Step17 as P5
import Cayley.Comparison.Cube.Chain3.Step18 as P6
import Cayley.Comparison.Cube.Chain3.Step08 as A3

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

      -- The composed J lemma at the cube's point, by substitution.
      Tinst : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      Tinst i gU gL λU = (A3.Sp.AtD.AtL.TA k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU) ((V.Sp.AtD.AtL.ηX₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX-coh k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.cohPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jq₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jcqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P6.Sp.AtD.AtL.jcePL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iH₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.H0z k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((R1.Sp.AtD.AtL.G.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) λU ((R1.Sp.AtD.AtL.G.iM k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iq₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iH₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU))

      inst : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Tinst i gU gL λU
      inst i gU gL λU = (A3.Sp.AtD.AtL.compZ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU) ((V.Sp.AtD.AtL.ηX₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX-coh k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.cohPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jq₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jcqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P6.Sp.AtD.AtL.jcePL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.ψF k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL) (λ x → refl) ((R1.Sp.AtD.AtL.G.iH₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.H0z k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((R1.Sp.AtD.AtL.G.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) λU ((R1.Sp.AtD.AtL.G.iM k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iq₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iH₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)) ((R1.Sp.AtD.AtL.G.cellF k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)
