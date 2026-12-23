{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At coherent states, the transfers of chains 1 and 2 give the cell fibres
-- that the tower of top parts asks for.
--
--   fibᴼ   TowerState.Step06.OfP.fibOfP of the two transfers (Step05.Pᴼ₁ at
--          the state's Coh₁, Step06.Pᴼ₂ at its Coh₂), typed as
--          TowerState.ParameterTypes.FibT at State.TetSt κ¹ κ²; the tower's
--          P1, P2 are Pᴼ₁, Pᴼ₂ by refl.  Its arguments are κ¹, κ², the paths
--          Pz¹, Pz² between closures, and κ′¹, κ′².
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step07 where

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
import Cayley.Comparison.Cube.Tower.StateAllFaces as SA
import Cayley.Comparison.Cube.TowerState.Step19 as KW1
import Cayley.Comparison.Cube.TowerState.StateStep as KR2S
import Cayley.Comparison.Cube.TowerState.EdgeSteps as KR2E
import Cayley.Comparison.Cube.TowerState.ParameterTypes as KR5
import Cayley.Comparison.Cube.TowerState.Step06 as KI0
import Cayley.Comparison.Cube.CoherenceState.Predicate1 as TT2
import Cayley.Comparison.Cube.CoherenceState.Predicate2 as TT3
import Cayley.Comparison.Cube.CoherenceState.State as TT4
import Cayley.Comparison.Cube.CoherenceState.Step05 as OP0
import Cayley.Comparison.Cube.CoherenceState.Step06 as OP1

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

      fibᴼ : (κ¹ : TT2.Sp.AtD.AtW.KT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ² : TT3.Sp.AtD.AtW.KT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
             (Pz¹ : OP0.Sp.AtD.AtW.PzT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′¹ : OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ Pz¹)
             (Pz² : OP1.Sp.AtD.AtW.PzT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′² : OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ² Pz²)
           → KR5.Sp.AtD.AtW.FibT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz (TT4.Sp.AtD.AtW.TetSt k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ κ²)
      fibᴼ κ¹ κ² Pz¹ κ′¹ Pz² κ′² i g gU λU gC gL gθ gUθ r λ' τ I ts θ =
        KI0.OfP.fibOfP (KW1.Sp.AtD.AtL.AtCell.CR k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)) (KW1.Sp.AtD.AtL.AtCell.TBc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)) (KW1.Sp.AtD.AtL.AtCell.TBU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ)) (KW1.Sp.AtD.AtL.AtCell.TL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Lvl.m (tower i)) {Γₖ i} (Lvl.B (tower i)) (NC.bodyTw i) (SA.Sp.AtD.AtW.outA k n hn' X' F' φ' t p w nIc nI nIT I θ) ((KR2S.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.c₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cc k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cU k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.cL k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₂c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.d₃c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dU₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2S.Sp.AtD.AtW.dL₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pc3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pU3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL2E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ) ((KR2E.Sp.AtD.AtW.pL3E k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz i g gU λU gC gL gθ gUθ r λ' τ) θ))
          (OP0.Sp.AtD.AtW.Pᴼ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ i g gU λU gC gL gθ gUθ r λ' τ I θ (fst (ts θ)) (Pz¹ i g gU λU gC gL gθ gUθ r λ' τ I θ) (κ′¹ i g gU λU gC gL gθ gUθ r λ' τ I θ))
          (OP1.Sp.AtD.AtW.Pᴼ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ² i g gU λU gC gL gθ gUθ r λ' τ I θ (snd (ts θ)) (Pz² i g gU λU gC gL gθ gUθ r λ' τ I θ) (κ′² i g gU λU gC gL gθ gUθ r λ' τ I θ))
