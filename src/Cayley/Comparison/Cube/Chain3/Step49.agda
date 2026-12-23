{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The vertices and edges of (L, U, T′) in chain 3's given triangles at a
-- state are the state's own.
--
-- So a triangle over them is the face (L, U, T′) that chain 2 needs.
--
--   Tg₂      chain 3's given triangles (Chain3.GivenTriangles.Tg) at a
--            state's cells;
--   TgT₂     chain 2's (L, U, T′) at every state, over the vertices and
--            edges of Tg₂;
--   faceOf₂  those ARE the state's vertices and edges (the identity, under
--            the two R-LT's unfoldings): TgT₂ → Chain2.WedgeAsParameter's
--            FaceT₂.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step49 where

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
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.Cube.TowerState.Step08 as KR
import Cayley.Comparison.Cube.TowerState.State as KR2
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Cube.Tower.Step15 as R
import Cayley.Comparison.Cube.Setup.Vertices as BrC
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Cube.Chain3.WedgeTower as T4
import Cayley.Comparison.Cube.Chain3.GivenTriangles as V13
import Cayley.Comparison.Cube.Chain3.Step25 as M1
import Cayley.Comparison.Cube.Chain2.WedgeAsParameter as Q2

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

      -- chain 3's given triangles at a state
      Tg₂ : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) → T4.Sp.AtD.AtW.Ch3.TT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i
      Tg₂ i g gU λU gC gL gθ gUθ r λ' τ θ = V13.Sp.AtD.AtW.Ch3.Tg k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i gU (gUθ θ) gL λU ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i g) ((R.Sp.AtD.AtL.AtB.πX k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL (λ' , τ))

      -- chain 2's (L, U, T′) over their vertices and edges, at every state
      TgT₂ : SSet
      TgT₂ = (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) → FaceG.TriAt (M1.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((M1.Sp.AtD.AtL.SLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (M1.Sp.AtD.AtL.SmLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((M1.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (M1.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((M1.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (M1.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((M1.Sp.AtD.AtL.TLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (M1.Sp.AtD.AtL.TLUm k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Γₖ i) (fst (Tg₂ i g gU λU gC gL gθ gUθ r λ' τ θ)) (fst (snd (Tg₂ i g gU λU gC gL gθ gUθ r λ' τ θ))) (fst (snd (snd (snd (Tg₂ i g gU λU gC gL gθ gUθ r λ' τ θ))))) (fst (snd (snd (snd (snd (Tg₂ i g gU λU gC gL gθ gUθ r λ' τ θ)))))) (BrC.Sp.AtD.AtL.cellsU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Γₖ i) (fst (snd (snd (snd (snd (snd (snd (snd (snd (Tg₂ i g gU λU gC gL gθ gUθ r λ' τ θ))))))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (Tg₂ i g gU λU gC gL gθ gUθ r λ' τ θ)))))))))))

      opaque
        unfolding Gl.Sp.AtD.AtTh.R-LT GlH.Sp.AtD.AtL.R-LT

        -- these are the state's vertices and edges
        faceOf₂ : TgT₂ → Q2.Sp.AtD.AtW.FaceT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
        faceOf₂ x i g gU λU gC gL gθ gUθ r λ' τ θ = x i g gU λU gC gL gθ gUθ r λ' τ θ
