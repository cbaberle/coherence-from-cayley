{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 2's given lower data as a function of a state's value alone.
--
-- The given lower data are the state's own vertices and edges of the face
-- (L, T, T′); Chain1.Step08 has the same function for chain 1.
--
--   lowe₂, lowg₂   the given lower data as a function of N_θ's edge
--               {T, T′}, and of a state's value (CoherenceState.Predicate2's
--               givLow₂ is lowg₂ at outA I θ).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain2.Step12 where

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
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
import Cayley.Comparison.Cube.Tower.State as S
import Cayley.Comparison.Cube.TowerState.StateStep as KR2S
import Cayley.Comparison.Cube.TowerState.Step08 as KR
import Cayley.Comparison.Cube.TowerState.State as KR2
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow
import Cayley.Comparison.Cube.Readings.Step08 as KL0
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Cube.Chain2.WedgeAsParameter as Q2
import Cayley.Comparison.Cube.Chain2.Step03 as Q3
import Cayley.Comparison.Cube.Chain2.Step04 as Q4
import Cayley.Comparison.Cube.Chain2.Step06 as Q6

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

      -- the given lower data, from N_θ's edge, and read off a state's value
      lowe₂ : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) → Q2.Sp.AtD.AtW.NE₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ → Q4.Sp.AtD.AtW.B₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (Q2.Sp.AtD.AtW.wvOf₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) i θ
      lowe₂ i g gU λU gC gL gθ gUθ r λ' τ θ e = ((KR2.Sp.AtD.AtW.P₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) , (KR2.Sp.AtD.AtW.P₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) , (Pk.cellTr (KL0.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ i) (KL0.Sp.AtD.AtL.eθ₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) e) , (KR2.Sp.AtD.AtW.PL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) , (Pk.cellTr (KL0.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ i) (KL0.Sp.AtD.AtL.eLT₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KR2.Sp.AtD.AtW.eL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ)) , (Pk.cellTr (KL0.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KL0.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (λ a → (KL0.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((KL0.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) a)) (Γₖ i) (KL0.Sp.AtD.AtL.e₃₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KR2.Sp.AtD.AtW.eL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ)))

      lowg₂ : (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i)) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL) λ') (θ : Δ₊ (suc M) n) → S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Γₖ i) (KR2.Sp.AtD.AtW.P₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.P₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) (KR2.Sp.AtD.AtW.Pc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.PL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.e₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) (KR2.Sp.AtD.AtW.eL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ θ) → Q4.Sp.AtD.AtW.B₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (Q2.Sp.AtD.AtW.wvOf₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) i θ
      lowg₂ i g gU λU gC gL gθ gUθ r λ' τ θ x = lowe₂ i g gU λU gC gL gθ gUθ r λ' τ θ (fst x)
