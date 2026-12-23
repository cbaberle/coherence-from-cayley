{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 2's N3 at the κ and κ′ built from Ξ, over the level steps of their
-- pieces, for any choice of the face (L, U, T′).
--
-- N3 says that κ at the next state is the pair of κ and κ′ at this one.
-- This is Chain1.LevelStep for chain 2; Chain2.Main supplies the level
-- steps.
--
--   N3at₂   Chain2.Step05.N3.N3G₂, i.e. LastLevel.Main's N3T₂ at κof₂ and
--           κ′₂, at Chain2.Step16's ΞN₂, Ξ⁺N₂: Chain2.Step08.N3₂ at
--           Chain2.Step23.sΞ₂.  What is left are Chain2.Step04's inputs
--           Lπ, qc, qg, pE, sC, and pΞ (the module's parameters).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain2.LevelStep where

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
import Cayley.Comparison.Cube.Chain2.WedgeAsParameter as Q2
import Cayley.Comparison.Cube.Chain2.Step23 as Z1
import Cayley.Comparison.Cube.Chain2.Step08 as Q8
import Cayley.Comparison.Cube.Chain2.Step05 as Q5
import Cayley.Comparison.Cube.Chain2.Step16 as T4
import Cayley.Comparison.Cube.Chain2.Step04 as Q4
import Cayley.Comparison.Cube.CoherenceState.Predicate1 as TT2
import Cayley.Comparison.Cube.CoherenceState.Step05 as OP0
import Cayley.Comparison.Cube.CoherenceState.Step16 as X0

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

      module N3 (Lπ : Q4.Sp.AtD.AtW.LπT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f)) (qc : Q4.Sp.AtD.AtW.qcT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f)) (qg : Q4.Sp.AtD.AtW.qgT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f))
                (pE : Q4.Sp.AtD.AtW.pET₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) Lπ qc) (sC : Q4.Sp.AtD.AtW.sCT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) qc qg) (pΞ : Q4.Sp.AtD.AtW.pΞT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) Lπ (T4.Sp.AtD.AtW.Ξ⁺N₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) qg)
                (κ¹ : TT2.Sp.AtD.AtW.KT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′¹ : OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)) where

        N3at₂ : Q5.Sp.AtD.AtW.N3.N3G₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) Lπ (T4.Sp.AtD.AtW.Ξ⁺N₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) qc qg pE sC pΞ κ¹ κ′¹
        N3at₂ = Q8.Sp.AtD.AtW.N3.N3₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) Lπ (T4.Sp.AtD.AtW.Ξ⁺N₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) qc qg pE sC pΞ κ¹ κ′¹ (Z1.Sp.AtD.AtW.N3.sΞ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f Lπ qc qg pE sC pΞ κ¹ κ′¹)
