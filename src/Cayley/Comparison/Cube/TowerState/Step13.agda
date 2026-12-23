{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At the last level, where L has no point of its own, the relation N_θ can
-- still be extended by a cell.
--
-- The small cone has no cells at level k + 1.  The relation of the new cells
-- along T → T′ does not depend on L, nor on the transfers.
--
--   StepN     Tower.State.StepAt without L: the state I at Γ, the cells of
--             T, T′, c, and U, and the edges out of c and U one cell up,
--             with paths from the given ones;
--     nnL     N_θ's new cell relation: T_c's division
--             (Agreement.Division.DivC) with U's quotients
--             (Agreement.WordTriangles.Leg.ptG) as the given part, at the
--             Top2 leaves;
--     nNew    N_θ at Γ ▷ ΠW j B: (fst I, nnL).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step13 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (module SqTw)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN)
open import Cayley.Comparison.Cube.Agreement.WordTriangles using (module Leg)
open import Cayley.Comparison.Cube.Agreement.Division using (module DivC)
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Cube.Tower.State as S

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      module StepN (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {r : Obj (Γ ▷W j)} (bt : Tw r B)
        {γ₂ : Interp.⟦_⟧C (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ} {γ₃ : Interp.⟦_⟧C (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ}
        {γc : Interp.⟦_⟧C (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ} {γU : Interp.⟦_⟧C (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ} {γL : Interp.⟦_⟧C (S.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ}
        {γc2 : NatI.⟦_⟧Cᴺ (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γc γ₂}
        {γc3 : NatI.⟦_⟧Cᴺ (λ a → (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γc γ₃}
        {γU2 : NatI.⟦_⟧Cᴺ (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γU γ₂}
        {γU3 : NatI.⟦_⟧Cᴺ (λ a → (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γU γ₃}
        {γL2 : NatI.⟦_⟧Cᴺ (S.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γL γ₂}
        {γL3 : NatI.⟦_⟧Cᴺ (λ a → (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((S.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (S.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γL γ₃}
        (I : (S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3)
        -- the cells
        (cT : Interp.⟦_⟧T (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γ₂) (cT' : Interp.⟦_⟧T (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γ₃)
        (cc : Interp.⟦_⟧T (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γc) (cU : Interp.⟦_⟧T (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γU)
        -- the edges one cell type up, and the paths from the given ones
        (δc2 : NatI.⟦_⟧Cᴺ (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γc , cc) (γ₂ , cT))
        (δc3 : NatI.⟦_⟧Cᴺ (λ a → (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γc , cc) (γ₃ , cT'))
        (δU2 : NatI.⟦_⟧Cᴺ (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γU , cU) (γ₂ , cT))
        (δU3 : NatI.⟦_⟧Cᴺ (λ a → (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γU , cU) (γ₃ , cT'))
        (pc2 : γc2 ≡ fst δc2) (pc3 : γc3 ≡ fst δc3) (pU2 : γU2 ≡ fst δU2) (pU3 : γU3 ≡ fst δU3) where

        -- The context triangles carried along the edges' paths.
        trc : NatTri.⟦_⟧Cᵀ (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γc γ₂ γ₃ (fst δc2) (fst I) (fst δc3)
        trc = trTri (NatTri.⟦_⟧Cᵀ (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ) pc2 pc3 (fst (snd I))

        trU : NatTri.⟦_⟧Cᵀ (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γU γ₂ γ₃ (fst δU2) (fst I) (fst δU3)
        trU = trTri (NatTri.⟦_⟧Cᵀ (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ) pU2 pU3 (fst (snd (snd I)))

        -- N_θ's cell relation, the Top2 leaves, the face transfers.
        CR : Set
        CR = NatI.⟦_⟧Tᴺ (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) (fst I) cT cT'

        Top2T : Set
        Top2T = (S.Sp.AtD.AtL.Top2At k n hn' X' F' φ' t p w θ nIc nIU nIT) j B (fst I) cT cT'

        -- The quotients at the body (Squares.IdentityTowers.twCD's second
        -- component).
        DBc = λ {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ →
          snd (SqTw.twCD (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TcC k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TcD k n hn' X' F' φ' t p w θ nIc nIU nIT) bt
                         {γ₁ = δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ)

        DBU = λ {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ →
          snd (SqTw.twCD (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUC k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUD k n hn' X' F' φ' t p w θ nIc nIU nIT) bt
                         {γ₁ = δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ)
        -- N_θ's new component without L: T_c's division with U's quotients
        -- as the given part (Agreement.Agreement.Agree.AtCell.Cells.nθ, which reads
        -- neither the L-cell nor the face transfers).
        nnL : Top2T → CR
        nnL top2 =
          WordsN.lamN (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) j B (fst I) cT cT'
            (DivC.AtCell.F₂₃ (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TcC k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.F21c k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.embc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.decc k n hn' X' F' φ' t p w θ nIc nIU nIT) trc j B DBc cc cT cT' (snd δc2) (snd δc3) top2
               (λ w₂ w₃ w₂₃ nq → fst (fst (Leg.ptG (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUC k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.F21U k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.embU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.cloU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.decU k n hn' X' F' φ' t p w θ nIc nIU nIT) j B trU DBU cU cT cT' (snd δU2) (snd δU3)
                                            w₂ w₃ w₂₃ ((S.Sp.AtD.AtL.cov k n hn' X' F' φ' t p w θ nIc nIU nIT) (Words.root (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) j γ₂ w₂) nq)))))

        -- N_θ one cell type up.
        nNew : Top2T → (S.Sp.AtD.AtL.NAt k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γ₂ , cT) (γ₃ , cT')
        nNew top2 = fst I , nnL top2
