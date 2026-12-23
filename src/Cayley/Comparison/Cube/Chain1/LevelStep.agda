{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 1's N3 at the κ and κ′ built from Ξ, over the level steps of the
-- pieces that κ and κ′ are made of.
--
-- N3 says that κ at the next state is the pair of κ and κ′ at this one.
-- Chain1.Main supplies the level steps.
--
--   N3at₁   Chain1.Step04.N3.N3G₁, i.e. LastLevel.Main's N3T₁ at κ₁ and
--           κ′₁, at Chain1.Step08's Ξ₁, Ξ⁺₁: Chain1.Step17.N3₁ at
--           Chain1.Step24.sΞ₁.  What is left are Chain1.Step03's inputs
--           Lπ, qc, qg, pE, sC, and pΞ (the module's parameters).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain1.LevelStep where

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
import Cayley.Comparison.Cube.Chain1.Step24 as GS3
import Cayley.Comparison.Cube.Chain1.Step17 as P4
import Cayley.Comparison.Cube.Chain1.Step04 as GL6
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

      module N3 (Lπ : GL5.Sp.AtD.AtW.LπT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (qc : GL5.Sp.AtD.AtW.qcT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (qg : GL5.Sp.AtD.AtW.qgT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
                (pE : GL5.Sp.AtD.AtW.pET₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ Lπ qc) (sC : GL5.Sp.AtD.AtW.sCT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ qc qg) (pΞ : GL5.Sp.AtD.AtW.pΞT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (M4.Sp.AtD.AtW.Ξ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) Lπ (M4.Sp.AtD.AtW.Ξ⁺₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) qg)
                (κ² : TT3.Sp.AtD.AtW.KT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′² : OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ² (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)) where

        N3at₁ : GL6.Sp.AtD.AtW.N3.N3G₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (M4.Sp.AtD.AtW.Ξ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) Lπ (M4.Sp.AtD.AtW.Ξ⁺₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) qc qg pE sC pΞ κ² κ′²
        N3at₁ = P4.Sp.AtD.AtW.N3.N3₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (M4.Sp.AtD.AtW.Ξ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) Lπ (M4.Sp.AtD.AtW.Ξ⁺₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) qc qg pE sC pΞ κ² κ′² (GS3.Sp.AtD.AtW.N3.sΞ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ Lπ qc qg pE sC pΞ κ² κ′²)
