{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The given wedge of chain 1 at a state: the triangles (L, c, T) and
-- (L, c, T′), read in the simplicial model, over the reading of the state's
-- triangle (c, T, T′).
--
-- In CoherenceState.Predicate1's frame (ChainModels.Interpretations's
-- telescope, the 3-face keep σ), at a state (level i, InvR I, face θ):
--
--   wG₁         the given wedge over the base reading φ of the state's
--                T_c: Chain1.Wedge's wedge at GivenWedges.Step13's apex
--                faces A₂, A₃ and the state's T_c; they share their
--                edges once Tower.Step19.relCᵒ is unfolded (A₂'s c → T
--                edge is GivenWedges.Step11.RELW, a relocation of T_c's), so
--                wG₁ is opaque, with that unfolding.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain1.Step01 where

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
import Cayley.Comparison.Cube.ChainModels.Interpretations as KP
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Comparison.DependentSide.Tower using ()
import Cayley.Comparison.Cube.Tower.StateAllFaces as SA
import Cayley.Comparison.Cube.TowerState.Step08 as KR
import Cayley.Comparison.Cube.TowerState.State as KR2
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow
import Cayley.Comparison.Cube.Readings.Step14 as Rd4
import Cayley.Comparison.Cube.Chain1.Wedge as KCI1
import Cayley.Comparison.Cube.GivenWedges.Step13 as C1I1
import Cayley.Comparison.Cube.Tower.Step19 as Wq
import Cayley.Comparison.Cube.ContextWedges.Step12 as K1
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0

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

      opaque
        unfolding Wq.Sp.AtD.AtTh.relCᵒ

        -- the given wedge over the base reading of the state's T_c
        wG₁ : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (I : (KR2.Sp.AtD.AtW.InvR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ r λ' τ) (θ : Δ₊ (suc M) n) → W0.At.Wd' (D.suc (D.suc (D.suc D.zero))) (KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) σ (K1.σ-id σ) (Rd4.Sp.AtD.AtW.Ch1.readc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (fst (snd (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ))))
        wG₁ i g gU λU gC gL gθ gUθ r λ' τ I θ = KCI1.Sp.AtD.AtW.Ch1.wedge k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (C1I1.Sp.AtD.AtW.A₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (C1I1.Sp.AtD.AtW.A₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (fst (snd (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ)))
