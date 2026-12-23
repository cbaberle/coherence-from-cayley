{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 3's three given triangles (L, U, U′), (U, U′, T′), and (L, U′, T′),
-- sharing their edges, at every point of the cube.
--
-- They are built in Chain3.Step47, Step44, and Step45; the last enters moved
-- along the bridge β of Chain3.Step01, which is what makes the edge (L, U′)
-- shared.  Chain3.Step73 gives their step from level to level.
--
--   Tg      at the cube's level-j point (gU, g⊤, gL, λU, g, π), the four
--           vertices, the six edges, and the three triangles, in
--           Chain3.WedgeTower.TT j.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.GivenTriangles where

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
import Cayley.Comparison.DependentSide.Tower as D
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.Assembly.PeelingHypotheses as PHyp
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Naturality.TopParts.Invariant as R2WI
import Cayley.Comparison.Naturality.TopParts.Tower as R2T
import Cayley.Comparison.Cube.Tower.Step24 as V
import Cayley.Comparison.Cube.Tower.Step25 as VN
import Cayley.Comparison.Cube.Chain3.Step47 as V5
import Cayley.Comparison.Cube.Chain3.Step44 as V11
import Cayley.Comparison.Cube.Chain3.Step45 as V12
import Cayley.Comparison.Cube.Chain3.WedgeTower as T4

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

        Tg : (j : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (g⊤ : (Gl.Sp.AtD.AtTh.XU.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) j) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) (g : (GlH.Sp.AtD.AtL.XT.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (π : (GlH.Sp.AtD.AtL.XT.CP.Tops k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j g gU ((GlH.Sp.AtD.AtL.XT.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j g gU) λU) → (T4.Sp.AtD.AtW.Ch3.TT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) j
        Tg j gU g⊤ gL λU g π = ((fst ((GlH.Sp.AtD.AtL.XB.TR.can k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU))) , (fst ((Gl.Sp.AtD.AtTh.XU.canB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) j g⊤ ((Gl.Sp.AtD.AtTh.XU.ptB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) j g⊤ gL (((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU) , (fst (PHyp.Big.ET.EvE k X' F' φ' j gU g⊤ gL ((R2T.AtX.r1X k X' F' φ' nI) j gU gL) (λ x' → (R2T.AtX.r1⊤ k X' F' φ' nI) x' j g⊤ gL) ((R2T.AtX.r2 k X' F' φ' nI) j gU g⊤ gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU)) (snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL)) λU)) (fst (w θ))))))) , (fst ((GlH.Sp.AtD.AtL.XB.canB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU λU)) , (fst (fst ((GlH.Sp.AtD.AtL.XT.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j g gU ((GlH.Sp.AtD.AtL.Tpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j g gU λU π)))) , ((Gl.Sp.AtD.AtTh.R-LU k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) j g⊤ gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU) (fst (PHyp.Big.ET.EvE k X' F' φ' j gU g⊤ gL ((R2T.AtX.r1X k X' F' φ' nI) j gU gL) (λ x' → (R2T.AtX.r1⊤ k X' F' φ' nI) x' j g⊤ gL) ((R2T.AtX.r2 k X' F' φ' nI) j gU g⊤ gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU)) (snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL)) λU)) (fst (w θ)))) , ((VN.Sp.AtD.AtL.NxU k n hn' X' F' φ' t p w θ nIc nI nIT) j gU g⊤ gL λU) , ((V.Sp.AtD.AtL.relUη k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) j gU gL λU (λ γ → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j) (fst ((GlH.Sp.AtD.AtL.XB.TR.can k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU))) γ) ((R2WI.AtX.RX.relNT k X' F' φ' (λ _ → nI (fst (w θ)))) j gU gL (((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU) , (snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL)) λU))))) , ((GlH.Sp.AtD.AtL.R-UT k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j g gU λU π) , (fst (fst ((V11.Sp.AtD.AtL.ctxX k n hn' X' F' φ' t p w θ nIc nI nIT) j gU g⊤ gL λU g π))) , (fst (fst ((GlH.Sp.AtD.AtL.ctxCA k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j ((GlH.Sp.AtD.AtL.R-LU k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL λU) ((GlH.Sp.AtD.AtL.R-UT k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j g gU λU π)))) , (V5.Sp.AtD.AtL.D k n hn' X' F' φ' t p w θ nIc nI nIT) j gU g⊤ gL λU , (V11.Sp.AtD.AtL.Xn k n hn' X' F' φ' t p w θ nIc nI nIT) j gU g⊤ gL λU g π , (V12.Sp.AtD.AtL.A′ k n hn' X' F' φ' t p w θ nIc nI nIT) j gU gL λU g π)
