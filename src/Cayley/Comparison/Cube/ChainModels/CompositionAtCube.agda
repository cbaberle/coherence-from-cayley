{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At each of the cube's three chains, the opaque composition of arrows has
-- the explicit lower part of CompositionAtChain, by unfolding.
--
-- The composition itself is kept opaque, for the sake of checking time
-- (Interpretations).  Reading a point of the model back as naturality data
-- needs its lower part, and this module exposes it.
--
-- For each chain i and face θ, with Oᵢ and Hᵢ the objects and arrows of
-- ChainModels.Models, and mcᵢ θ the opaque section of
-- ChainModels.Interpretations, at j = 0:
--
--   noseᵢ θ   the lower part FaceRestriction.Step62.mc₃ Oᵢ Hᵢ (mcᵢ θ) is
--             CompositionAtChain's mcW₃ at chain i, moved to the spelling of
--             ChainModels.Models: reflᵉ, once mcᵢ is unfolded.
--
-- The chain's data are passed exactly as ChainModels.Transfers passes them;
-- with another spelling the type of the condition of ClosureCube is checked
-- again at the concrete chain, which takes much longer.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.CompositionAtCube where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.ChainModels.Models as KF0
import Cayley.Comparison.DependentSide.Tower as D
open D using (_≡ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
import Cayley.Comparison.Cube.ChainModels.ClosureCube as Q5
import Cayley.Comparison.Cube.ChainModels.Interpretations as KP
open import Cayley.Comparison.Model.FaceRestriction.Step62 using (mc₃)
open import Cayley.Comparison.Cube.ChainModels.CompositionAtChain using (module WD)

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

      ----------------------------------------------------------------
      -- Chain 1.

      opaque
        unfolding KP.Sp.AtD.AtW.mc₁

        nose₁ : (θ : Δ₊ (suc M) n)
              → mc₃ (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KP.Sp.AtD.AtW.mc₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)
                ≡ᵉ KP.Sp.AtD.AtW.castM₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ (λ O' H' → DSec N3 (CompM.G (fstᵉ O') (fstᵉ H')) (CompM.Hac (fstᵉ O') (fstᵉ H')))
                     (WD.mcW₃ (Q5.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lc1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lm1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cmp1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lcmp1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cl1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))
        nose₁ θ = D.reflᵉ

      ----------------------------------------------------------------
      -- Chain 2.

      opaque
        unfolding KP.Sp.AtD.AtW.mc₂

        nose₂ : (θ : Δ₊ (suc M) n)
              → mc₃ (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KP.Sp.AtD.AtW.mc₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)
                ≡ᵉ KP.Sp.AtD.AtW.castM₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ (λ O' H' → DSec N3 (CompM.G (fstᵉ O') (fstᵉ H')) (CompM.Hac (fstᵉ O') (fstᵉ H')))
                     (WD.mcW₃ (Q5.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lc2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lm2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cmp2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lcmp2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cl2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))
        nose₂ θ = D.reflᵉ

      ----------------------------------------------------------------
      -- Chain 3.

      opaque
        unfolding KP.Sp.AtD.AtW.mc₃

        nose₃ : (θ : Δ₊ (suc M) n)
              → mc₃ (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KP.Sp.AtD.AtW.mc₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)
                ≡ᵉ KP.Sp.AtD.AtW.castM₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ (λ O' H' → DSec N3 (CompM.G (fstᵉ O') (fstᵉ H')) (CompM.Hac (fstᵉ O') (fstᵉ H')))
                     (WD.mcW₃ (Q5.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.Hv3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.mv3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lc3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lm3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cmp3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lcmp3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cl3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))
        nose₃ θ = D.reflᵉ
