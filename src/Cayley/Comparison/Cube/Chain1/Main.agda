{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 1's κ′ and N3, which together with κ are all that the comparison
-- needs from chain 1.
--
-- κ′ is the agreement of κ one level up, for the cells; N3 says that κ at
-- the next state is the pair of κ and κ′.  Both follow from the level steps
-- of the pieces of κ, which the steps of this folder have proved one by one.
--
--   pΞ₁ᵀ   Ξ's first-projection step (Chain1.Step21) at Chain1.Step13's
--          Lπ₁, LπO₁;
--   pair₁  the next two, in one opaque term;
--   κ′₁ᵀ   CoherenceState.Step05.KT′T₁ at Chain1.LowerAgreement.κ₁ and
--          CoherenceState.Step16.Pz₁: Chain1.Step03.Cell.κ′₁ at the proved
--          Ξ₁, Lπ₁, Ξ⁺₁, qc₁, qg₁, pE₁, sC₁, and pΞ₁ᵀ;
--   N3₁ᵀ   LastLevel.Main.N3T₁ at κ₁ and κ′₁ᵀ, for every κ² and κ′²
--          (n3₁: Chain1.LevelStep.N3at₁).
--
-- With Chain1.LowerAgreement.κ₁ these are the first, third, and fifth inputs
-- of LastLevel.Main.Inst; the other three are chain 2's.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain1.Main where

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
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
import Cayley.Comparison.Cube.Chain1.LevelStep as GS5
import Cayley.Comparison.Cube.Chain1.LowerAgreement as GM9
import Cayley.Comparison.Cube.Chain1.Step12 as GN3
import Cayley.Comparison.Cube.Chain1.Step13 as GN8
import Cayley.Comparison.Cube.Chain1.Step21 as GR5
import Cayley.Comparison.Cube.Chain1.Step26 as GX1
import Cayley.Comparison.Cube.CoherenceState.Step05 as OP0
import Cayley.Comparison.Cube.CoherenceState.Step16 as X0
import Cayley.Comparison.Cube.LastLevel.Main as KI1
import Cayley.Comparison.Cube.Chain1.Step08 as M4
import Cayley.Comparison.Cube.Chain1.Step03 as GL5
import Cayley.Comparison.Cube.CoherenceState.Predicate2 as TT3
import Cayley.Comparison.Cube.CoherenceState.Step06 as OP1
import Cayley.Comparison.Cube.CoherenceState.Step17 as X1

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

      -- Ξ's first-projection step at Chain1.Step13's reading compatibility
      pΞ₁ᵀ : GL5.Sp.AtD.AtW.pΞT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (M4.Sp.AtD.AtW.Ξ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN8.Sp.AtD.AtW.Lπ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (M4.Sp.AtD.AtW.Ξ⁺₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.qg₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
      pΞ₁ᵀ = GR5.Sp.AtD.AtW.pΞ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GN8.Sp.AtD.AtW.Lπ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN8.Sp.AtD.AtW.LπO₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)

      -- the level step, at κ₁ and at the cells' own definition
      n3₁ : (κ² : TT3.Sp.AtD.AtW.KT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′² : OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ² (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ))
           → KI1.Sp.AtD.AtW.N3T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GM9.Sp.AtD.AtW.κ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) κ² (GL5.Sp.AtD.AtW.Cell.κ′₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (M4.Sp.AtD.AtW.Ξ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN8.Sp.AtD.AtW.Lπ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (M4.Sp.AtD.AtW.Ξ⁺₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.qc₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.qg₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GX1.Sp.AtD.AtW.pE₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.sC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) pΞ₁ᵀ) κ′²
      n3₁ κ² κ′² = GS5.Sp.AtD.AtW.N3.N3at₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GN8.Sp.AtD.AtW.Lπ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.qc₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.qg₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GX1.Sp.AtD.AtW.pE₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.sC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) pΞ₁ᵀ κ² κ′²

      -- the two in one opaque pair (a name for the cells, compared with
      -- their definition, runs past 20 GB: here it never is)
      opaque
        pair₁ : Σᵉ (OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GM9.Sp.AtD.AtW.κ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ))
                   (λ κ′ → (κ² : TT3.Sp.AtD.AtW.KT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′² : OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ² (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)) → KI1.Sp.AtD.AtW.N3T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GM9.Sp.AtD.AtW.κ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) κ² κ′ κ′²)
        pair₁ = (GL5.Sp.AtD.AtW.Cell.κ′₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (M4.Sp.AtD.AtW.Ξ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN8.Sp.AtD.AtW.Lπ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (M4.Sp.AtD.AtW.Ξ⁺₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.qc₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.qg₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GX1.Sp.AtD.AtW.pE₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GN3.Sp.AtD.AtW.sC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) pΞ₁ᵀ) ,ᵉ n3₁

      -- chain 1's cells, and its level step for any κ² and κ′²
      κ′₁ᵀ : OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GM9.Sp.AtD.AtW.κ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
      κ′₁ᵀ = fstᵉ pair₁

      N3₁ᵀ : (κ² : TT3.Sp.AtD.AtW.KT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′² : OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ² (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)) → KI1.Sp.AtD.AtW.N3T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GM9.Sp.AtD.AtW.κ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) κ² κ′₁ᵀ κ′²
      N3₁ᵀ = sndᵉ pair₁
