{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 2's Ξ at every state, and one level up at the step's cells, for any
-- choice f of the face (L, U, T′).
--
-- This is Chain1.Step08 for chain 2.  The given wedge is built here from the
-- face (L, U, T) under a name of its own, so that the face's edges are the
-- state's; this is the wedge that the later steps use.
--
--   A₂²        the face (L, U, T) at a state (the centre of
--              SecondPeel.LabelConeGlue.ctxCA), its type at the vertices and
--              edges, as GivenWedges.Step13.A₂'s is (opaque; R-LT unfolded
--              in its definition only);
--   wvN₂       Chain2.Wedge's wedge at A₂², f, and T_U's value: of
--              Chain2.WedgeAsParameter.wvOf₂'s type, so usable for
--              Chain2.Step03 to Chain2.Step08's parameter wv (wvOf₂ names no
--              face, and its wedge's implicit edges are ctxCA's spelling,
--              which is dear to compare one level up);
--   ΞgenN₂     Chain2.Step11.Ξ at a state's value, over wvN₂ f;
--   ΞN₂        Chain2.Step03.ΞT₂ (κof₂'s one input): ΞgenN₂ at outA I θ;
--   Ξ⁺N₂       Ξ⁺T₂ at wvN₂ f, as Chain1.Step08.Ξ⁺₁: Chain2.Step11.ΞU i at
--              the step's cells, A₂², f, and the extended T_U.  So
--              Chain2.Step15.step is about it as it stands.
--
-- None of them reads the state's triangles T_L = (L, T, T′) or
-- T_c = (c, T, T′).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain2.Step16 where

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
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.Cube.Tower.State as S
import Cayley.Comparison.Cube.Tower.StateAllFaces as SA
import Cayley.Comparison.Cube.TowerState.StateStep as KR2S
import Cayley.Comparison.Cube.TowerState.EdgeSteps as KR2E
import Cayley.Comparison.Cube.TowerState.Step08 as KR
import Cayley.Comparison.Cube.TowerState.State as KR2
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Cube.Chain2.Step01 as Q0
import Cayley.Comparison.Cube.Chain2.WedgeAsParameter as Q2
import Cayley.Comparison.Cube.Chain2.Step03 as Q3
import Cayley.Comparison.Cube.Chain2.Step04 as Q4
import Cayley.Comparison.Cube.Chain2.Step06 as Q6
import Cayley.Comparison.Cube.Chain2.Step11 as T0
import Cayley.Comparison.Cube.Chain2.Step12 as T1
import Cayley.Comparison.Cube.Chain2.Wedge as KCI4
import Cayley.Comparison.Cube.GivenTriangles.Step06 as LM
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)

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
               (σ : D.Thᵉ ₑ3 ₑ3) (f : Q2.Sp.AtD.AtW.FaceT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) where

      opaque
        unfolding Gl.Sp.AtD.AtTh.R-LT

        A₂² : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) → FaceG.TriAt (LM.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((LM.Sp.AtD.AtL.gS·LU·2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (LM.Sp.AtD.AtL.gSm·LU·2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((LM.Sp.AtD.AtL.gS·UT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (LM.Sp.AtD.AtL.gSm·UT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((LM.Sp.AtD.AtL.gS·LT·2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (LM.Sp.AtD.AtL.gSm·LT·2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((LM.Sp.AtD.AtL.gT2·012 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) , (LM.Sp.AtD.AtL.gTm2·012 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Γₖ i) (KR2.Sp.AtD.AtW.PL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.P₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (Q2.Sp.AtD.AtW.LU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ)
        A₂² i g gU λU gC gL gθ gUθ r λ' τ θ = (snd (fst ((Gl.Sp.AtD.AtTh.ctxCA k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ)))) i (Q2.Sp.AtD.AtW.LU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ))))

      wvN₂ : Q2.Sp.AtD.AtW.FaceT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ → Q2.Sp.AtD.AtW.WvT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
      wvN₂ x i g gU λU gC gL gθ gUθ r λ' τ θ e y = KCI4.Sp.AtD.AtW.Ch2.wedge k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (A₂² i g gU λU gC gL gθ gUθ r λ' τ θ) (x i g gU λU gC gL gθ gUθ r λ' τ θ) y

      opaque
        unfolding Q6.Sp.AtD.AtW.bw₂

        ΞgenN₂ : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) (x : S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Γₖ i) (KR2.Sp.AtD.AtW.P₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.P₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) (KR2.Sp.AtD.AtW.Pc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ))
               → Q0.Sp.AtD.AtW.L₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i θ (Q0.Sp.AtD.AtW.hgiv₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i θ (fst (Q6.Sp.AtD.AtW.bw₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (wvN₂ f) i g gU λU gC gL gθ gUθ r λ' τ θ x)) (snd (Q6.Sp.AtD.AtW.bw₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (wvN₂ f) i g gU λU gC gL gθ gUθ r λ' τ θ x)))
                 ≡ T1.Sp.AtD.AtW.lowg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f i g gU λU gC gL gθ gUθ r λ' τ θ x
        ΞgenN₂ i g gU λU gC gL gθ gUθ r λ' τ θ x = T0.Sp.AtD.AtW.Ch2.Ξ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (A₂² i g gU λU gC gL gθ gUθ r λ' τ θ) (f i g gU λU gC gL gθ gUθ r λ' τ θ) (fst (snd (snd x)))

        ΞN₂ : Q3.Sp.AtD.AtW.ΞT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (wvN₂ f)
        ΞN₂ i g gU λU gC gL gθ gUθ r λ' τ I θ = ΞgenN₂ i g gU λU gC gL gθ gUθ r λ' τ θ (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ)

      opaque
        unfolding KR2S.Sp.AtD.AtW.stepC Q3.Sp.AtD.AtW.wG⁺₂

        Ξ⁺N₂ : Q4.Sp.AtD.AtW.Ξ⁺T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (wvN₂ f)
        Ξ⁺N₂ i g gU λU gC gL gθ gUθ r λ' τ I θ nn tc = T0.Sp.AtD.AtW.Ch2.ΞU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γ₁ = (_ , ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₂ = (_ , ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₃ = (_ , ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₄ = (_ , ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₂₃ = ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} {γ₁₃ = ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} {γ₃₄ = (fst (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) , nn)} {γ₂₄ = ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} {γ₁₄ = ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} (A₂² (suc i) g gU λU gC gL gθ gUθ r λ' τ θ) (f (suc i) g gU λU gC gL gθ gUθ r λ' τ θ) ((S.Sp.AtD.AtL.StepAt.trU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)) , tc)
