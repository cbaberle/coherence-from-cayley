{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 2's κ, κ′, and N3 for any choice of the face (L, U, T′) that steps
-- from level to level along the state's own edges.
--
-- κ says that the canonical third face (L, T, T′) of chain 2 has the given
-- lower data, κ′ says the same one level up for the cells, and N3 that both
-- are compatible with the step to the next level.  This is Chain1.Main for
-- chain 2.  Chain 3 supplies the face and its step (Chain3.ThirdFace,
-- Chain3.Step59).
--
--   κ₂ᶠ    chain 2's κ over the wedge of f: Chain2.Step03.κof₂ at
--          Chain2.Step16.ΞN₂ f (Chain3.Step50.κ₂ is this at its f₂);
--   pΞ₂ᵀ   Ξ's first-projection step (Chain2.Step30) at Chain2.Step21's
--          Lπ₂, LπO₂;
--   pair₂  the next two, in one opaque term;
--   κ′₂ᵀ   CoherenceState.Step06.KT′T₂ at κ₂ᶠ and CoherenceState.Step17.Pz₂:
--          Chain2.Step04's Cell.κ′₂ at the proved ΞN₂, Lπ₂, Ξ⁺N₂, qc₂, qg₂,
--          pE₂, sC₂, and pΞ₂ᵀ;
--   N3₂ᵀ   LastLevel.Main.N3T₂ at κ₂ᶠ and κ′₂ᵀ, for every κ¹ and κ′¹ of
--          chain 1 (n3₂: Chain2.LevelStep.N3at₂).
--
-- With κ₂ᶠ these are the second, fourth, and sixth inputs of
-- LastLevel.Main.Inst.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain2.Main where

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
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
import Cayley.Comparison.Cube.Chain2.LevelStep as Z2
import Cayley.Comparison.Cube.Chain2.Step20 as Y0
import Cayley.Comparison.Cube.Chain2.Step21 as Y1
import Cayley.Comparison.Cube.Chain2.Step18 as E1
import Cayley.Comparison.Cube.Chain2.Step30 as HB3
import Cayley.Comparison.Cube.Chain2.Step26 as HA2
import Cayley.Comparison.Cube.CoherenceState.Step06 as OP1
import Cayley.Comparison.Cube.CoherenceState.Step17 as X1
import Cayley.Comparison.Cube.CoherenceState.Predicate2 as TT3
import Cayley.Comparison.Cube.Chain2.Step03 as Q3
import Cayley.Comparison.Cube.LastLevel.Main as KI1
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
               (σ : D.Thᵉ ₑ3 ₑ3) (f : Q2.Sp.AtD.AtW.FaceT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (sf : E1.Sp.AtD.AtW.SfT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) where

      -- chain 2's κ over the wedge of f
      κ₂ᶠ : TT3.Sp.AtD.AtW.KT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
      κ₂ᶠ = Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f)

      -- Ξ's first-projection step at Chain2.Step21's reading compatibility
      pΞ₂ᵀ : Q4.Sp.AtD.AtW.pΞT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y1.Sp.AtD.AtW.Lπ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (T4.Sp.AtD.AtW.Ξ⁺N₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.qg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f)
      pΞ₂ᵀ = HB3.Sp.AtD.AtW.pΞ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f sf (Y1.Sp.AtD.AtW.Lπ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y1.Sp.AtD.AtW.LπO₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f)

      -- the level step, at κ₂ᶠ and at the cells' own definition
      n3₂ : (κ¹ : TT2.Sp.AtD.AtW.KT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′¹ : OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ))
           → KI1.Sp.AtD.AtW.N3T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ κ₂ᶠ κ′¹ (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y1.Sp.AtD.AtW.Lπ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (T4.Sp.AtD.AtW.Ξ⁺N₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.qc₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.qg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (HA2.Sp.AtD.AtW.pE₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.sC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) pΞ₂ᵀ)
      n3₂ κ¹ κ′¹ = Z2.Sp.AtD.AtW.N3.N3at₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f (Y1.Sp.AtD.AtW.Lπ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.qc₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.qg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (HA2.Sp.AtD.AtW.pE₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.sC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) pΞ₂ᵀ κ¹ κ′¹

      -- the two in one opaque pair (a name for the cells, compared with
      -- their definition, runs past 20 GB: here it never is)
      opaque
        pair₂ : Σᵉ (OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ₂ᶠ (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ))
                   (λ κ′ → (κ¹ : TT2.Sp.AtD.AtW.KT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′¹ : OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)) → KI1.Sp.AtD.AtW.N3T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ κ₂ᶠ κ′¹ κ′)
        pair₂ = (Q4.Sp.AtD.AtW.Cell.κ′₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f f) (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y1.Sp.AtD.AtW.Lπ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (T4.Sp.AtD.AtW.Ξ⁺N₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.qc₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.qg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (HA2.Sp.AtD.AtW.pE₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) (Y0.Sp.AtD.AtW.sC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f) pΞ₂ᵀ) ,ᵉ n3₂

      -- chain 2's cells, and its level step for any κ¹ and κ′¹
      κ′₂ᵀ : OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ₂ᶠ (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
      κ′₂ᵀ = fstᵉ pair₂

      N3₂ᵀ : (κ¹ : TT2.Sp.AtD.AtW.KT₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′¹ : OP0.Sp.AtD.AtW.KT′T₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ (X0.Sp.AtD.AtW.Pz₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)) → KI1.Sp.AtD.AtW.N3T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ κ¹ κ₂ᶠ κ′¹ κ′₂ᵀ
      N3₂ᵀ = sndᵉ pair₂
