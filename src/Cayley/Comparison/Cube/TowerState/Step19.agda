{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At a state, the data of the three tetrahedra one cell up give the two
-- transfers of triangles, and the condition that they agree on (L, T, T′).
--
--   AtCell     Tower.State.StepAt's frame (one cell type up):
--     TBc, TBU, TL   NatTri's cell labels over N_θ's cell relation;
--     Fib       Step05.Fib at these labels;
--     P1of, P2of     TowerState.Step03.Read.P at chains 1 and 2;
--     Agr       the shared-face agreement at the step's own N_θ, T_c
--               and T_U (StepAt.ag at P1of, P2of): P2 nθ T_U ≡ P1 nθ T_c;
--     cellOf    the three cell-level tetrahedra at the step's labels, over
--               T_L(nθ) := P1of nθ T_c(nθ) (Step05.cellTet).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step19 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Cube.Tower.State as S
import Cayley.Comparison.Cube.TowerState.Step05 as KW0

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

      ----------------------------------------------------------------
      -- One cell type up: Tower.State.StepAt's frame.

      module AtCell (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {r : Obj (Γ ▷W j)} (bt : Tw r B)
        {γ₂ : (S.Sp.AtD.AtL.C₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ} {γ₃ : (S.Sp.AtD.AtL.C₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ} {γc : (S.Sp.AtD.AtL.Cc k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ} {γU : (S.Sp.AtD.AtL.CU k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ} {γL : (S.Sp.AtD.AtL.CL k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ}
        {γc2 : (S.Sp.AtD.AtL.Ec2 k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γc γ₂} {γc3 : (S.Sp.AtD.AtL.Ec3 k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γc γ₃} {γU2 : (S.Sp.AtD.AtL.EU2 k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γU γ₂} {γU3 : (S.Sp.AtD.AtL.EU3 k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γU γ₃}
        {γL2 : (S.Sp.AtD.AtL.EL2 k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γL γ₂} {γL3 : (S.Sp.AtD.AtL.EL3 k n hn' X' F' φ' t p w θ nIc nIU nIT) Γ γL γ₃}
        (I : S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc nIU nIT Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3)
        (cT : (S.Sp.AtD.AtL.V₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γ₂) (cT' : (S.Sp.AtD.AtL.V₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γ₃)
        (cc : (S.Sp.AtD.AtL.Vc k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γc) (cU : (S.Sp.AtD.AtL.VU k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γU) (cL : (S.Sp.AtD.AtL.VL k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) γL)
        (δc2 : (S.Sp.AtD.AtL.Ec2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γc , cc) (γ₂ , cT)) (δc3 : (S.Sp.AtD.AtL.Ec3 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γc , cc) (γ₃ , cT'))
        (δU2 : (S.Sp.AtD.AtL.EU2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γU , cU) (γ₂ , cT)) (δU3 : (S.Sp.AtD.AtL.EU3 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γU , cU) (γ₃ , cT'))
        (δL2 : (S.Sp.AtD.AtL.EL2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γL , cL) (γ₂ , cT)) (δL3 : (S.Sp.AtD.AtL.EL3 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γ ▷ ΠW j B) (γL , cL) (γ₃ , cT'))
        (pc2 : γc2 ≡ fst δc2) (pc3 : γc3 ≡ fst δc3) (pU2 : γU2 ≡ fst δU2) (pU3 : γU3 ≡ fst δU3)
        (pL2 : γL2 ≡ fst δL2) (pL3 : γL3 ≡ fst δL3) where

        CR : Set
        CR = S.Sp.AtD.AtL.StepAt.CR k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3

        TBc TBU TL : CR → Set
        TBc nn = NatTri.⟦_⟧Tᵀ (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) (S.Sp.AtD.AtL.StepAt.trc k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3) cc cT cT' (snd δc2) nn (snd δc3)
        TBU nn = NatTri.⟦_⟧Tᵀ (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) (S.Sp.AtD.AtL.StepAt.trU k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3) cU cT cT' (snd δU2) nn (snd δU3)
        TL nn = NatTri.⟦_⟧Tᵀ (S.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.TLTm k n hn' X' F' φ' t p w θ nIc nIU nIT) (ΠW j B) (S.Sp.AtD.AtL.StepAt.trL k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3) cL cT cT' (snd δL2) nn (snd δL3)

        -- The three chains' cell-level fibres, readings and shared face.
        Fib : Set₁
        Fib = KW0.Fib CR TBc TBU TL

        P1of : Fib → S.Sp.AtD.AtL.StepAt.P1T k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3
        P1of F = KW0.TetCell.P1 CR TBc TBU TL F

        P2of : Fib → S.Sp.AtD.AtL.StepAt.P2T k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3
        P2of F = KW0.TetCell.P2 CR TBc TBU TL F

        -- The agreement at the cell: N_θ's relation and the triangles the
        -- step builds (StepAt.ag at P1of, P2of).
        agOf : S.Sp.AtD.AtL.StepAt.Top2T k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3 → Fib → Σ CR (λ nn → TBc nn × (TBU nn × TL nn))
        agOf top2 F = S.Sp.AtD.AtL.StepAt.ag k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3 top2 (P1of F) (P2of F)

        Agr : S.Sp.AtD.AtL.StepAt.Top2T k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3 → Fib → Set
        Agr top2 F = P2of F (fst (agOf top2 F)) (fst (snd (snd (agOf top2 F))))
                   ≡ P1of F (fst (agOf top2 F)) (fst (snd (agOf top2 F)))

        CellAt : S.Sp.AtD.AtL.StepAt.Top2T k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3 → Fib → Set
        CellAt top2 F = KW0.TetCell.CellTet CR TBc TBU TL F (fst (agOf top2 F)) (fst (snd (agOf top2 F)))
                          (fst (snd (snd (agOf top2 F)))) (P1of F (fst (agOf top2 F)) (fst (snd (agOf top2 F))))

        cellOf : (top2 : S.Sp.AtD.AtL.StepAt.Top2T k n hn' X' F' φ' t p w θ nIc nIU nIT j B bt I cT cT' cc cU cL δc2 δc3 δU2 δU3 δL2 δL3 pc2 pc3 pU2 pU3 pL2 pL3) (F : Fib) → Agr top2 F → CellAt top2 F
        cellOf top2 F a = KW0.TetCell.cellTet CR TBc TBU TL F (fst (agOf top2 F)) (fst (snd (agOf top2 F)))
                            (fst (snd (snd (agOf top2 F)))) a
