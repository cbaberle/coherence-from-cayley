{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- What the edge U → T′ needs in order to step: the relation that the (R2)
-- tower carries at one level must project to the one at the level below.
--
-- Step07 proves this condition.
--
--   NxStepT  the condition: the (R2) tower's relation Nx at x_θ := fst (w θ)
--            (Tower.Step25.NxP) steps by its context projection, fst (NxP
--            (suc i) …) ≡ NxP i (pr …).  It is the argument h of
--            Tower.Step25.NxB-step, NxU-step and eUN-step.  It holds because
--            the state of the (R2) tower at level i + 1 computes to a pair
--            whose first component is that at level i, through the round
--            trip outA-inA of TopParts.Invariant;
--   eUN-stepH  Tower.Step25.eUN-step from the condition.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step02 where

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
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Cube.Tower.Step25 as VN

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
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥)
               where

      -- The level hypothesis on Nx.
      NxStepT : SSet
      NxStepT = (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (g⊤ : (Gl.Sp.AtD.AtTh.XU.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → fst ((VN.Sp.AtD.AtL.NxP k n hn' X' F' φ' t p w θ nIc nI nIT) (suc i) gU g⊤ gL λU) ≡ (VN.Sp.AtD.AtL.NxP k n hn' X' F' φ' t p w θ nIc nI nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((Gl.Sp.AtD.AtTh.XU.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) i g⊤) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU)

      -- The U-edge's step under it.
      eUN-stepH : (nx : NxStepT) (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (g⊤ : (Gl.Sp.AtD.AtTh.XU.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) (g : (GlH.Sp.AtD.AtL.XT.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (π : (GlH.Sp.AtD.AtL.XT.CP.Tops k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) g gU ((GlH.Sp.AtD.AtL.XT.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) g gU) λU)
                → (VN.Sp.AtD.AtL.eUN k n hn' X' F' φ' t p w θ nIc nI nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((Gl.Sp.AtD.AtTh.XU.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) i g⊤) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU) ((GlH.Sp.AtD.AtL.XT.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i g) (fst π) ≡ fst ((VN.Sp.AtD.AtL.eUN k n hn' X' F' φ' t p w θ nIc nI nIT) (suc i) gU g⊤ gL λU g π)
      eUN-stepH nx i gU g⊤ gL λU g π = (VN.Sp.AtD.AtL.eUN-step k n hn' X' F' φ' t p w θ nIc nI nIT) i gU g⊤ gL λU g π (nx i gU g⊤ gL λU)
