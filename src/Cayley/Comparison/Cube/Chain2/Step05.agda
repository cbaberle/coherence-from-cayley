{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The statement of chain 2's N3 at the κ and κ′ built from Ξ, and the one
-- condition from which it will follow.
--
-- This is Chain1.Step04 for chain 2.
--
--   N3G₂   n3²'s exact type (LastLevel.Main.N3T₂) at Chain2.Step03's κof₂
--          and Chain2.Step04's κ′₂, chain 1's κ¹, κ′¹ variables;
--   sJT₂   κof₂ Ξ at the stepped state is Chain2.Step04's composite one
--          level up, between CoherenceState.Step19's e1₂ and
--          CoherenceState.Step20's N2₂.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain2.Step05 where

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
import Cayley.Comparison.Cube.Setup.Chains as CQCh
import Cayley.Comparison.DependentSide.Tower as D
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.Cube.Tower.StateAllFaces as SA
import Cayley.Comparison.Cube.TowerState.Step19 as KW1
import Cayley.Comparison.Cube.TowerState.StateStep as KR2S
import Cayley.Comparison.Cube.TowerState.EdgeSteps as KR2E
import Cayley.Comparison.Cube.TowerState.Step08 as KR
import Cayley.Comparison.Cube.TowerState.State as KR2
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tow
import Cayley.Comparison.Cube.Readings.Step15 as Rd5
import Cayley.Comparison.Cube.ChainModels.CompositionAtCube as CD3
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.CoherenceState.Predicate1 as TT2
import Cayley.Comparison.Cube.CoherenceState.Step05 as OP0
import Cayley.Comparison.Cube.CoherenceState.Step16 as X0
import Cayley.Comparison.Cube.CoherenceState.Step12 as X2
import Cayley.Comparison.Cube.LastLevel.Main as KI1
import Cayley.Comparison.Cube.Chain2.Step03 as Q3
import Cayley.Comparison.Cube.Chain2.Step04 as Q4
import Cayley.Comparison.Cube.TowerState.Step16 as KR9S
import Cayley.Comparison.Cube.TowerState.Step11 as KR4
import Cayley.Comparison.Cube.CoherenceState.State as TT4
import Cayley.Comparison.Cube.CoherenceState.Step07 as OP2
import Cayley.Comparison.Cube.CoherenceState.Step17 as X1
import Cayley.Comparison.Cube.CoherenceState.Step19 as X4
import Cayley.Comparison.Cube.CoherenceState.Step20 as TN4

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
               (σ : D.Thᵉ ₑ3 ₑ3) (wv : Q2.Sp.AtD.AtW.WvT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) where

      module N3 (Ξ : Q3.Sp.AtD.AtW.ΞT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv) (Lπ : Q4.Sp.AtD.AtW.LπT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv) (Ξ⁺ : Q4.Sp.AtD.AtW.Ξ⁺T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv) (qc : Q4.Sp.AtD.AtW.qcT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv) (qg : Q4.Sp.AtD.AtW.qgT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv)
                (pE : Q4.Sp.AtD.AtW.pET₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Lπ qc) (sC : Q4.Sp.AtD.AtW.sCT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv qc qg) (pΞ : Q4.Sp.AtD.AtW.pΞT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qg)
                (κ¹ : TT2.Sp.AtD.AtW.KT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′¹ : OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)) where

        N3G₂ : SSet
        N3G₂ = KI1.Sp.AtD.AtW.N3T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ) κ′¹ (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qc qg pE sC pΞ)

        opaque
          unfolding X2.FY.AtN.u1

          sJT₂ : SSet
          sJT₂ = (i : ℕᵉ) (g : (ConePeeling.AtData.Bg.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc (suc i))) (gU : (ConePeeling.AtData.Bg.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (λU : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i) gU) (gC : (ConePeeling.AtData.Sm.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc (suc i))) (gL : (ConePeeling.AtData.Sm.BS.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (gθ : (θ : Δ₊ (suc M) n) → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc (suc i))) (gUθ : (θ : Δ₊ (suc M) n) → (ConePeeling.AtData.Tp.B⊤.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i)) (r : (KR.Sp.AtD.AtW.R2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (suc i) g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (suc i) g gU λU gC gL gθ gUθ)) (λ' : (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) gC gL gU λU)) (τ : (HT.Sp.AtD.AtL.AtB.W.ET.EI.PX.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) λ') (I : (KR2.Sp.AtD.AtW.InvR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i) g) ((ConePeeling.AtData.Bg.BS.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (fst λU) ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i) gC) ((ConePeeling.AtData.Sm.BS.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gL) (λ θ → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i) (gθ θ)) (λ θ → (ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i (gUθ θ)) ((KR.Sp.AtD.AtW.pjT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (suc i) g gU λU gC gL gθ gUθ) r) (fst λ') (fst τ)) (ts : (TT4.Sp.AtD.AtW.TetSt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ)) i ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i) g) ((ConePeeling.AtData.Bg.BS.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gU) (fst λU) ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc i) gC) ((ConePeeling.AtData.Sm.BS.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i gL) (λ θ → (Tow.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) (snd (w θ)) nIc (nI (fst (w θ))) cs (cz θ) (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc i) (gθ θ)) (λ θ → (ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) i (gUθ θ)) ((KR.Sp.AtD.AtW.pjT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (suc i) g gU λU gC gL gθ gUθ) r) (fst λ') (fst τ) I) (H : (KR.Sp.AtD.AtW.HypT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (suc i) g gU λU gC gL gθ gUθ) r λ' τ ((KR4.Sp.AtD.AtW.levR4 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR.Sp.AtD.AtW.pjT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ ((KR2.Sp.AtD.AtW.τR k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (suc i) g gU λU gC gL gθ gUθ) r) (fst λ') (fst τ) I)) (θ : Δ₊ (suc M) n)
            → Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ (suc i) g gU λU gC gL gθ gUθ r λ' τ (X4.Sp.AtD.AtW.Jst₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ) κ′¹ (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qc qg pE sC pΞ) i g gU λU gC gL gθ gUθ r λ' τ I ts H) θ
            ≡ ap (TT1.FY.AtN.canLowᶠ (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Rd5.Sp.AtD.AtW.C2.mcG₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (Rd5.Sp.AtD.AtW.C2.JNG₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) (CD3.Sp.AtD.AtW.nose₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz θ) (Γₖ (suc i))) (X4.Sp.AtD.AtW.e1₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ) κ′¹ (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qc qg pE sC pΞ) i g gU λU gC gL gθ gUθ r λ' τ I ts H θ)
              ∙ Q4.Sp.AtD.AtW.Cell.κ⁺₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qc qg pE sC pΞ i g gU λU gC gL gθ gUθ r λ' τ I θ (fst ((KW1.Sp.AtD.AtL.AtCell.agOf k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)) ((KR9S.Sp.AtD.AtW.top2H4 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ r λ' τ I H θ) ((OP2.Sp.AtD.AtW.fibᴼ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ) (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) κ′¹ (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qc qg pE sC pΞ)) i g gU λU gC gL gθ gUθ r λ' τ I ts θ))) (fst (snd (snd ((KW1.Sp.AtD.AtL.AtCell.agOf k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)) ((KR9S.Sp.AtD.AtW.top2H4 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) i g gU λU gC gL gθ gUθ r λ' τ I H θ) ((OP2.Sp.AtD.AtW.fibᴼ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ) (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) κ′¹ (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qc qg pE sC pΞ)) i g gU λU gC gL gθ gUθ r λ' τ I ts θ)))))
              ∙ sym (ap fst (TN4.Sp.AtD.AtW.N2₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ) κ′¹ (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wv Ξ Lπ Ξ⁺ qc qg pE sC pΞ) i g gU λU gC gL gθ gUθ r λ' τ I ts H θ))
