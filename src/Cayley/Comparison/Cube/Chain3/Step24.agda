{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The level steps of chain 3's three face readings, without the legs, each
-- under one name.
--
-- A leg is the path along which a given triangle is moved to the canonical
-- form that the model expects.
--
-- In Chain3.Step22's frame:
--
--   FfibD, FfibA, FfibX    the faces' readings are fibred over context
--                          extension after the leg (K3's stepϕ's
--                          hypothesis, by the same term, named once at
--                          G1.FibT.FibTy, so that statements and proofs
--                          elaborate it once).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step24 where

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
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; symᵉ)
open import Cayley.Comparison.Model.Contexts using (CS)
import Cayley.Comparison.Cube.GivenTriangles.Step09 as XM
import Cayley.Comparison.Cube.GivenTriangles.Step06 as LM
import Cayley.Comparison.Cube.GivenTriangles.Step04 as DM
import Cayley.Comparison.Cube.Chain3.Step22 as K3
import Cayley.Comparison.Cube.ContextWedges.Step13 as G1
import Cayley.Comparison.Cube.Chain3.Step23 as G2
import Cayley.Comparison.Cube.ContextWedges.Step12 as K1
import Cayley.Comparison.Cube.ContextWedges.Step14 as K2
import Cayley.Comparison.Cube.Setup.TriangleEdges as Tw
open import Cayley.Comparison.Cube.ContextWedges.Step12 using (σ-id)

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

      module Ch3 (θ : Δ₊ (suc M) n) where

        -- the face 012's reading is fibred (K3's step012 without the leg), named
        FfibD : (i : ℕᵉ) → G1.FibT.FibTy (XM.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (XM.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (XM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (XM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (XM.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (XM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (XM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (XM.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (XM.Sp.AtD.AtL.e·LU·3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (XM.Sp.AtD.AtL.e·UU′ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (XM.Sp.AtD.AtL.e₃3·012 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (XM.Sp.AtD.AtL.E3·012 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))) (G2.Sp.AtD.AtW.G2src k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (K3.Sp.AtD.AtW.Ch3.κ012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ)) (Γₖ i) (Aₖ i) (λ z → fst z) ((K3.Sp.AtD.AtW.Ch3.F012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) ((K3.Sp.AtD.AtW.Ch3.F012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (suc i))
        FfibD i y₁₂ y₂₃ y₁₃ u = K1.trᵉ-fst _ _ (symᵉ (σ-id σ)) _ ∙ ap (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ D.keep Tw.e01)) (symᵉ (σ-id σ))) (K2.F012.AtN.ptfib (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (K3.Sp.AtD.AtW.C3.mcG₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (K3.Sp.AtD.AtW.C3.JNG₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (K3.Sp.AtD.AtW.Ch3.noseG012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Γₖ i) (Aₖ i) u)

        -- the face 023's reading is fibred (K3's step023 without the leg), named
        FfibA : (i : ℕᵉ) → G1.FibT.FibTy (λ a → (LM.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((LM.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) a)) (LM.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (LM.Sp.AtD.AtL.e·LU′ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (LM.Sp.AtD.AtL.e·U′T′ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (LM.Sp.AtD.AtL.e₃3·023 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (LM.Sp.AtD.AtL.E3·023 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))) (G2.Sp.AtD.AtW.G2src k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (K3.Sp.AtD.AtW.Ch3.κ023 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ)) (Γₖ i) (Aₖ i) (λ z → fst z) ((K3.Sp.AtD.AtW.Ch3.F023 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) ((K3.Sp.AtD.AtW.Ch3.F023 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (suc i))
        FfibA i y₁₂ y₂₃ y₁₃ u = K1.trᵉ-fst _ _ (symᵉ (σ-id σ)) _ ∙ ap (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ D.keep Tw.e12)) (symᵉ (σ-id σ))) (K2.F023.AtN.ptfib (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (K3.Sp.AtD.AtW.C3.mcG₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (K3.Sp.AtD.AtW.C3.JNG₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (K3.Sp.AtD.AtW.Ch3.noseG023 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Γₖ i) (Aₖ i) u)

        -- the face 123's reading is fibred (K3's step123 without the leg), named
        FfibX : (i : ℕᵉ) → G1.FibT.FibTy (DM.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (DM.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (DM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (DM.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (DM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (DM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (DM.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (DM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (DM.Sp.AtD.AtL.e·UU′ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (DM.Sp.AtD.AtL.e·U′T′ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (G2.Sp.AtD.AtW.G2tgt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (DM.Sp.AtD.AtL.e₃3·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (DM.Sp.AtD.AtL.E3·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))) (G2.Sp.AtD.AtW.G2src k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (K3.Sp.AtD.AtW.Ch3.κ123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ)) (Γₖ i) (Aₖ i) (λ z → fst z) ((K3.Sp.AtD.AtW.Ch3.F123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) ((K3.Sp.AtD.AtW.Ch3.F123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (suc i))
        FfibX i y₁₂ y₂₃ y₁₃ u = K1.trᵉ-fst _ _ (symᵉ (σ-id σ)) _ ∙ ap (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) (symᵉ (σ-id σ))) (K2.F123.AtN.ptfib (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (K3.Sp.AtD.AtW.C3.mcG₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (K3.Sp.AtD.AtW.C3.JNG₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (K3.Sp.AtD.AtW.Ch3.noseG123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Γₖ i) (Aₖ i) u)
