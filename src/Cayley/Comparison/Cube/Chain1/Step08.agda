{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 1's Ξ at every state and face, and one level up at the step's cells.
--
--   Ξgen₁       a function of a state's VALUE x at any level: M3.Ξ i at
--               GivenWedges.Step13's apex faces A₂, A₃ and x's T_c, over
--               Chain1.Step07.bw₁ at x, ending at lowg₁ x;
--   Ξ₁          Chain1.Step02.ΞT₁ (κof₁'s one input): Ξgen₁ at outA I θ;
--   Ξ⁺₁         Chain1.Step03.Ξ⁺T₁: M3.ΞU i, that is M3.Ξ (suc i) at A₂,
--               A₃ one level up and the extended T_c, then M3.lowS (the
--               lower data one level up as the step's pairs).
--
-- Neither reads T_L: the three triangles are at the faces {0,1,2},
-- {0,1,3}, {1,2,3}.  Opaque, under the unfoldings that KKP1's wG₁ and
-- Chain1.Step02's wG⁺₁ need.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain1.Step08 where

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
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.DependentSide.Tower using ()
import Cayley.Comparison.Cube.Tower.State as S
import Cayley.Comparison.Cube.Tower.StateAllFaces as SA
import Cayley.Comparison.Cube.TowerState.StateStep as KR2S
import Cayley.Comparison.Cube.TowerState.EdgeSteps as KR2E
import Cayley.Comparison.Cube.TowerState.Step08 as KR
import Cayley.Comparison.Cube.TowerState.State as KR2
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow
import Cayley.Comparison.Cube.Readings.Step08 as KL0
import Cayley.Comparison.Cube.GivenWedges.Step13 as C1I1
import Cayley.Comparison.Cube.Tower.Step19 as Wq
import Cayley.Comparison.Cube.Chain1.Step01 as KKP1
import Cayley.Comparison.Cube.Chain1.Step02 as GL3
import Cayley.Comparison.Cube.Chain1.Step03 as GL5
import Cayley.Comparison.Cube.Chain1.Step07 as GP0
import Cayley.Comparison.Cube.Chain1.Step06 as M3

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

      -- the given lower data, read off a state's value
      -- (CoherenceState.Predicate1's givLow₁ is lowg₁ at outA I θ)
      lowg₁ : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) → S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Γₖ i) (KR2.Sp.AtD.AtW.P₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.P₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) (KR2.Sp.AtD.AtW.Pc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) → GL5.Sp.AtD.AtW.B₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i θ
      lowg₁ i g gU λU gC gL gθ gUθ r λ' τ θ x = ((KR2.Sp.AtD.AtW.P₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) , (KR2.Sp.AtD.AtW.P₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) , (Pk.cellTr (KL0.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ i) (KL0.Sp.AtD.AtL.eθ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (fst x)) , (KR2.Sp.AtD.AtW.PL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) , (Pk.cellTr (KL0.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ i) (KL0.Sp.AtD.AtL.eLT₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KR2.Sp.AtD.AtW.eL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ)) , (Pk.cellTr (KL0.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (λ a → (KL0.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((KL0.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) a)) (Γₖ i) (KL0.Sp.AtD.AtL.e₃₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KR2.Sp.AtD.AtW.eL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ)))

      opaque
        unfolding Wq.Sp.AtD.AtTh.relCᵒ KKP1.Sp.AtD.AtW.wG₁ GP0.Sp.AtD.AtW.bw₁

        -- Ξ as one function of a state's value, at any level, over
        -- Chain1.Step07's base and wedge
        Ξgen₁ : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) (x : S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Γₖ i) (KR2.Sp.AtD.AtW.P₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.P₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) (KR2.Sp.AtD.AtW.Pc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ))
              → GL3.Sp.AtD.AtW.L₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i θ (GL3.Sp.AtD.AtW.hgiv₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i θ (fst (GP0.Sp.AtD.AtW.bw₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ x)) (snd (GP0.Sp.AtD.AtW.bw₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ x)))
                ≡ lowg₁ i g gU λU gC gL gθ gUθ r λ' τ θ x
        Ξgen₁ i g gU λU gC gL gθ gUθ r λ' τ θ x = M3.Sp.AtD.AtW.Ch1.Ξ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (C1I1.Sp.AtD.AtW.A₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (C1I1.Sp.AtD.AtW.A₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (fst (snd x))

        Ξ₁ : GL3.Sp.AtD.AtW.ΞT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
        Ξ₁ i g gU λU gC gL gθ gUθ r λ' τ I θ = Ξgen₁ i g gU λU gC gL gθ gUθ r λ' τ θ (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ)

      opaque
        unfolding Wq.Sp.AtD.AtTh.relCᵒ KR2S.Sp.AtD.AtW.stepC GL3.Sp.AtD.AtW.wG⁺₁

        Ξ⁺₁ : GL5.Sp.AtD.AtW.Ξ⁺T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
        Ξ⁺₁ i g gU λU gC gL gθ gUθ r λ' τ I θ nn tc = M3.Sp.AtD.AtW.Ch1.ΞU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γ₁ = (_ , ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₂ = (_ , ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₃ = (_ , ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₄ = (_ , ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))} {γ₂₃ = ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} {γ₁₃ = ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} {γ₃₄ = (fst (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) , nn)} {γ₂₄ = ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} {γ₁₄ = ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)} (C1I1.Sp.AtD.AtW.A₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz (suc i) g gU λU gC gL gθ gUθ r λ' τ θ) (C1I1.Sp.AtD.AtW.A₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz (suc i) g gU λU gC gL gθ gUθ r λ' τ θ) ((S.Sp.AtD.AtL.StepAt.trc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)) , tc)
