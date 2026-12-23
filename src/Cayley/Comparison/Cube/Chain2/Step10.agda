{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The context tower of chain 2's model in three spellings, and that they
-- agree.
--
-- This is Chain1.Step05 for chain 2.
--
-- In CoherenceState.Predicate2's frame (ChainModels.Interpretations's
-- telescope, the 3-face keep σ), at a state (level i, InvR I, face θ):
--
--   MKc, eΓ0, eΓ2   the chain's model in ChainModels.Models's spelling,
--                outer-equal to the builders'
--                (ContextWedges.Step11.St.AtN.MG) and to the chain's tower
--                Γₖ i (refl¹ each, as in Chain2.Wedge).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain2.Step10 where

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
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Comparison.Model.Contexts using ()
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.DependentSide.Tower using ()
import Cayley.Comparison.Cube.Readings.Step15 as Rd5
import Cayley.Comparison.Cube.ChainModels.CompositionAtCube as CD3
open import Cayley.Comparison.Model.Contexts using (CTw)
import Cayley.Comparison.Cube.ContextWedges.Step11 as G0
import Cayley.Comparison.Cube.ContextWedges.Step13 as G1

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
               (cz : (θ : Δ₊ (suc M) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (σ : D.Thᵉ ₑ3 ₑ3) where

      -- the chain's towers, in three spellings
      MKc : (i : ℕᵉ) (θ : Δ₊ (suc M) n) → CTw N4 ₑ3
      MKc i θ = (IntM.Interp.⟦_⟧C {N4} {ₑ3} (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (CompM.FromSection.comp (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KP.Sp.AtD.AtW.mc₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)) (CompM.FromSection.compC (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KP.Sp.AtD.AtW.mc₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)) (CompM.FromSection.compN (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero) (KP.Sp.AtD.AtW.mc₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ)) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (Γₖ i))

      eΓ0 : (i : ℕᵉ) (θ : Δ₊ (suc M) n) → G1._≡¹_ (G0.St.AtN.MG (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Rd5.Sp.AtD.AtW.C2.mcG₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Rd5.Sp.AtD.AtW.C2.JNG₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (CD3.Sp.AtD.AtW.nose₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz θ) i) (MKc i θ)
      eΓ0 i θ = G1.refl¹

      eΓ2 : (i : ℕᵉ) (θ : Δ₊ (suc M) n) → G1._≡¹_ (MKc i θ) (KF0.Sp.AtD.AtL.ChM.Γ₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i)
      eΓ2 i θ = G1.refl¹
