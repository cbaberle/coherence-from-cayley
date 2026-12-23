{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The statement of β's level step: one level up, the bridge projects to the
-- bridge, along the steps of the two relations that it joins.
--
--   qStep   the relocation's level step at the cube's point, in the
--           free-path form Chain3.Step05.gQ.  Its type is that of
--           Tower.Step24.relUη-step (read off by PathOf: writing it out
--           costs more than 60 s);
--   BetaS   ap fst of the bridge at suc i is qStep, then the (R2) tower's
--           step relNT-step under the relocation relUη, then the bridge at
--           i, then the big cone's step relNBπ-step, reversed.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step20 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.TopParts.Invariant as R2WI
import Cayley.Comparison.Cube.Tower.Step24 as V
import Cayley.Comparison.Cube.Chain3.Step01 as P1
import Cayley.Comparison.Cube.Chain3.Step16 as P4
import Cayley.Comparison.Cube.Chain3.Step17 as P5
import Cayley.Comparison.Cube.Chain3.Step18 as P6
import Cayley.Comparison.Cube.Chain3.Step05 as A0
import Cayley.Comparison.Cube.Chain3.Step08 as A3
open A3 using (PathOf)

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

      -- The relocation's step at the cube's point, at relUη-step's type,
      -- in the stated free-path form.
      TqStep : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TqStep i gU gL λU = PathOf ((V.Sp.AtD.AtL.relUη-step k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU (λ γ → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i) (fst ((GlH.Sp.AtD.AtL.XB.TR.can k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU)))) γ) (λ γ a r → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Tᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Aₖ i) r (snd (fst ((GlH.Sp.AtD.AtL.XB.TR.can k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL λU)))) a) ((R2WI.AtX.RX.relNT k X' F' φ' (λ _ → nIU)) (suc i) gU gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL λU , snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL)) λU))))

      qStep : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TqStep i gU gL λU
      qStep i gU gL λU = (A0.Sp.AtD.AtL.gQ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU) ((V.Sp.AtD.AtL.ηX₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX-coh k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.cohPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jq₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jcqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P6.Sp.AtD.AtL.jcePL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)

      -- β's level step at the cube's point, with qStep for relUη-step.
      BetaS : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      BetaS i gU gL λU =
          _≡_ {A = _} (ap fst ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU))
          ((qStep i gU gL λU ∙ ap (λ v → (V.Sp.AtD.AtL.relUη k n hn' X' F' φ' t p w θ nIc nIU nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU) (λ γ → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i) (fst ((GlH.Sp.AtD.AtL.XB.TR.can k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU)))) γ) v) ((R2WI.AtX.RX.relNT-step k X' F' φ' (λ _ → nIU)) i gU gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL λU , snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL)) λU))))
           ∙ (P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU)
           ∙ sym ((GlH.Sp.AtD.AtL.XB.relNBπ-step k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL λU))
