{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 1's model, (L, c, T, T′), in the form in which the readings at a
-- general graph chain take their data.
--
-- The comparison is by conversion, under an arbitrary family, so that Agda
-- compares only the towers themselves:
--
--   cast1       ChainModels.Models's towers against Step03.GI's;
--   mcG, JNG    the chain's composition section and J in GI's names;
--   cast2       the same comparison with the section and J included.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step06 where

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
import Cayley.Comparison.Cube.Setup.Chains as CQCh
import Cayley.Comparison.DependentSide.Tower as D
import Cayley.Comparison.Cube.ChainModels.Interpretations as KP
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Contexts using ()
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Terms using (ext) renaming (ε to εₜ)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
import Cayley.Comparison.Cube.Readings.Step03 as Rb0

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

      module C1 (θ : Δ₊ (suc M) n) where

        -- KF0's towers against GI's, under abstract families (as
        -- ChainModels.Interpretations's castM)
        cast1 : {ℓ : Level} (P : (O' : DTw N4 (εₜ N4 {ₑ3})) → DTw N4 (prod N4 (ext N4 (εₜ N4) O') (ext N4 (εₜ N4) O')) → SSet ℓ)
              → P (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) → P (Rb0.GI.O (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Rb0.GI.H (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))
        cast1 P x = x

        mcG : IntM.Tmᴹ (Rb0.GI.O (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Rb0.GI.H (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (CompM.G (Rb0.GI.O (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Rb0.GI.H (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))) (CompM.Hac (Rb0.GI.O (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Rb0.GI.H (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)))
        mcG = cast1 (λ O' H' → IntM.Tmᴹ O' H' (CompM.G O' H') (CompM.Hac O' H')) (KP.Sp.AtD.AtW.mc₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)

        JNG : IntM.JNTy (Rb0.GI.O (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Rb0.GI.H (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))
        JNG = cast1 (λ O' H' → IntM.JNTy O' H') (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)

        cast2 : (P : (O' : DTw N4 (εₜ N4 {ₑ3})) (H' : DTw N4 (prod N4 (ext N4 (εₜ N4) O') (ext N4 (εₜ N4) O')))
                   → IntM.Tmᴹ O' H' (CompM.G O' H') (CompM.Hac O' H') → IntM.JNTy O' H' → Set)
              → P (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KP.Sp.AtD.AtW.mc₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) → P (Rb0.GI.O (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Rb0.GI.H (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) mcG JNG
        cast2 P x = x
