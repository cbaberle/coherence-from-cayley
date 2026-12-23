{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At trivial legs, the level steps of the readings of chain 1's given
-- triangles come from outer equalities.
--
-- A leg is the path along which a given triangle is moved to the canonical
-- form that the model expects.
--
-- In ContextWedges.Step21's frame, at chain 1:
--
--   isosF012, isosF013, isosF123   the steps of the readings at the faces
--            {0,1,2} and {0,1,3} (ContextWedges.Step21) and {1,2,3}
--            (ContextWedges.Step22), at refl legs, are strongly IsO
--            (Links.Step05.FibS), by Links.Step05.isos-trfst and
--            Links.Step06's isosPt.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain1.Step10 where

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
open import Cayley.Comparison.Model.Contexts using (CS)
import Cayley.Comparison.Cube.Setup.TriangleEdges as Tw
import Cayley.Comparison.Cube.GivenTriangles.Step03 as CC2
import Cayley.Comparison.Cube.GivenTriangles.Step06 as LM
import Cayley.Comparison.Cube.Readings.Step14 as Rd4
import Cayley.Comparison.Cube.ContextWedges.Step12 as K1
import Cayley.Comparison.Cube.ContextWedges.Step20 as B0
import Cayley.Comparison.Cube.ContextWedges.Step21 as B1
import Cayley.Comparison.Cube.ContextWedges.Step22 as B3
open K1 using (σ-id)
open B0 using (tgtᴾ ; srcᴾ)
import Cayley.Comparison.Cube.Links.Step05 as LS3
import Cayley.Comparison.Cube.Links.Step06 as LS4
import Cayley.Comparison.Cube.Readings.Step06 as Rb1
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; symᵉ)
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (isos-∙ ; isos-ap)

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

      module Ch1 (θ : Δ₊ (suc M) n) where

        ----------------------------------------------------------------
        -- The faces' fibredness (the readings' steps at refl legs) is
        -- strongly IsO: Links.Step05.isos-trfst, then Links.Step06's
        -- isosPt.

        isosF012 : (i : ℕᵉ) → LS3.FibS.IsOsFib (LM.Sp.AtD.AtL.ιLc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (tgtᴾ (LM.Sp.AtD.AtL.e·Lc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (tgtᴾ (LM.Sp.AtD.AtL.e·cT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (tgtᴾ (LM.Sp.AtD.AtL.e₃1·012 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (LM.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))) (srcᴾ (B1.Sp.AtD.AtW.Ch1.κ012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ)) (Γₖ i) (Aₖ i) (λ z → fst z) ((B1.Sp.AtD.AtW.Ch1.F012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) ((B1.Sp.AtD.AtW.Ch1.F012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (suc i)) ((B1.Sp.AtD.AtW.Ch1.Ffib012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i)
        isosF012 i y₁₂ y₂₃ y₁₃ u = isos-∙ (LS3.isos-trfst _ _ (symᵉ (σ-id σ)) _) (isos-ap (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ D.keep Tw.e01)) (symᵉ (σ-id σ))) (LS4.F012.AtN.isosPt (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (B1.Sp.AtD.AtW.C1.mcG₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (B1.Sp.AtD.AtW.C1.JNG₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (B1.Sp.AtD.AtW.Ch1.noseG012 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Γₖ i) (Aₖ i) u))

        isosF013 : (i : ℕᵉ) → LS3.FibS.IsOsFib (LM.Sp.AtD.AtL.ιLc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (tgtᴾ (LM.Sp.AtD.AtL.e·Lc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (tgtᴾ (LM.Sp.AtD.AtL.e·cT′ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (tgtᴾ (LM.Sp.AtD.AtL.e₃1·013 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (LM.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))) (srcᴾ (B1.Sp.AtD.AtW.Ch1.κ013 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ)) (Γₖ i) (Aₖ i) (λ z → fst z) ((B1.Sp.AtD.AtW.Ch1.F013 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) ((B1.Sp.AtD.AtW.Ch1.F013 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (suc i)) ((B1.Sp.AtD.AtW.Ch1.Ffib013 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i)
        isosF013 i y₁₂ y₂₃ y₁₃ u = isos-∙ (LS3.isos-trfst _ _ (symᵉ (σ-id σ)) _) (isos-ap (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ D.keep Tw.e02)) (symᵉ (σ-id σ))) (LS4.F013.AtN.isosPt (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (B1.Sp.AtD.AtW.C1.mcG₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (B1.Sp.AtD.AtW.C1.JNG₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (B1.Sp.AtD.AtW.Ch1.noseG013 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Γₖ i) (Aₖ i) u))

        isosF123 : (i : ℕᵉ) → LS3.FibS.IsOsFib (CC2.Sp.AtD.AtL.ι₁1·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.ι₂1·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((CC2.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v0c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v1c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v2c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v0c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v1c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v2c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (tgtᴾ (CC2.Sp.AtD.AtL.e₁c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (tgtᴾ (CC2.Sp.AtD.AtL.e₂c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (tgtᴾ (CC2.Sp.AtD.AtL.e₃c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT))) (srcᴾ (B3.Sp.AtD.AtW.Base1.κ123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ)) (Γₖ i) (Aₖ i) (λ z → fst z) ((B3.Sp.AtD.AtW.Base1.F123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) ((B3.Sp.AtD.AtW.Base1.F123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (suc i)) ((B3.Sp.AtD.AtW.Base1.Ffib123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i)
        isosF123 i y₁₂ y₂₃ y₁₃ u = isos-∙ (LS3.isos-trfst _ _ (symᵉ (Rd4.σ-id σ)) _) (isos-ap (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) (symᵉ (Rd4.σ-id σ))) (LS4.F123.AtN.isosPt (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Rb1.Sp.AtD.AtW.C1.mcG k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz θ) (Rb1.Sp.AtD.AtW.C1.JNG k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz θ) (Rd4.Sp.AtD.AtW.Ch1.noseG k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Γₖ i) (Aₖ i) u))
