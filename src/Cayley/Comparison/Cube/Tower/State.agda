{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- What the induction on levels carries at a face θ: a naturality relation
-- along T → T′ that fits the triangles from c, U, and L; and its step.
--
-- The relation N_θ is what the cube asks for.  To extend it by a cell one
-- needs the relation of the cells along T → T′, which Agreement constructs
-- from the triangles and three further inputs: the values at the words
-- through the top and the second object (Top2), and the transfers P1 and P2.
--
--   NAt, Top2At  N_θ's context relation and the values at the words through
--                the top and the second object at a cell;
--   C₂ … EL3   the five models' contexts (C) and types (V), and the six
--              edges' relations (E);
--   Inv Γ …    the state over the six edges at a context Γ: N_θ between
--              the T- and T′-partners (γ₂₃), and NatTri's context
--              triangles T_c = (c, T, T′), T_U = (U, T, T′) and
--              T_L = (L, T, T′) over the edges and γ₂₃;
--   inv0       the state at the empty context;
--   StepAt     one cell type ΠW j B with body tower bt, the state I at
--              Γ, the cells and the six edges at Γ ▷ ΠW j B with paths
--              from the given ones to their first components (the
--              towers' relNT-step):
--     trc, trU, trL  the triangles carried along the paths
--              (TopParts.Relocation.trTri, as TopParts.Invariant.stepX's
--              carried);
--     CR, Top2T, P1T, P2T  the types of N_θ's cell relation, of the
--              Top2 leaves (AgreeC's form) and of the face transfers;
--     step     Inv at Γ ▷ ΠW j B: (γ₂₃, nn) with the carried triangles
--              extended by Agreement.AgreementDivided's agree3C, whose
--              quotients DBc, DBU, DBL are those of
--              Squares.IdentityTowers.twCD at bt.  The new N_θ is (γ₂₃, nn)
--              on the nose.
--
-- The Top2 values and P1, P2 are the step's arguments: the values come from
-- the equivalence of Step11 (Step13.nrelTop2θ), and the transfers from
-- uniqueness of completion in the simplicial model.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.State where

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
open import Cayley.Comparison.Cube.Agreement.AgreementDivided using (module AgreeC)
import Cayley.Comparison.Cube.Agreement.Main as Ag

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
      -- Agreement.Main's names (references).

      ObL : _
      ObL = Ag.Sp.AtD.AtL.ObL k n hn' X' F' φ' t p w θ nIc nIU nIT

      HL : _
      HL = Ag.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT

      mL : _
      mL = Ag.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT

      Hc : _
      Hc = Ag.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT

      mc : _
      mc = Ag.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObU : _
      ObU = Ag.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT

      HU : _
      HU = Ag.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT

      mU : _
      mU = Ag.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT : _
      ObT = Ag.Sp.AtD.AtL.ObT k n hn' X' F' φ' t p w θ nIc nIU nIT

      HT : _
      HT = Ag.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT

      mT : _
      mT = Ag.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT

      HT' : _
      HT' = Ag.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      mT' : _
      mT' = Ag.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιcT : _
      ιcT = Ag.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιUT : _
      ιUT = Ag.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιθ : _
      ιθ = Ag.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιLT : _
      ιLT = Ag.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SLT : _
      SLT = Ag.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmLT : _
      SmLT = Ag.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ScT : _
      ScT = Ag.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmcT : _
      SmcT = Ag.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SUT : _
      SUT = Ag.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmUT : _
      SmUT = Ag.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      Sθ : _
      Sθ = Ag.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      Smθ : _
      Smθ = Ag.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      Sc : _
      Sc = Ag.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Smc : _
      Smc = Ag.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT

      SU : _
      SU = Ag.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmU : _
      SmU = Ag.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SLT' : _
      SLT' = Ag.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmLT' : _
      SmLT' = Ag.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      Tc : _
      Tc = Ag.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Tcm : _
      Tcm = Ag.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT

      TcC : _
      TcC = Ag.Sp.AtD.AtL.TcC k n hn' X' F' φ' t p w θ nIc nIU nIT

      TcD : _
      TcD = Ag.Sp.AtD.AtL.TcD k n hn' X' F' φ' t p w θ nIc nIU nIT

      TU : _
      TU = Ag.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT

      TUm : _
      TUm = Ag.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT

      TUC : _
      TUC = Ag.Sp.AtD.AtL.TUC k n hn' X' F' φ' t p w θ nIc nIU nIT

      TUD : _
      TUD = Ag.Sp.AtD.AtL.TUD k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLT : _
      TLT = Ag.Sp.AtD.AtL.TLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLTm : _
      TLTm = Ag.Sp.AtD.AtL.TLTm k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLTC : _
      TLTC = Ag.Sp.AtD.AtL.TLTC k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLTD : _
      TLTD = Ag.Sp.AtD.AtL.TLTD k n hn' X' F' φ' t p w θ nIc nIU nIT

      embU : _
      embU = Ag.Sp.AtD.AtL.embU k n hn' X' F' φ' t p w θ nIc nIU nIT

      decU : _
      decU = Ag.Sp.AtD.AtL.decU k n hn' X' F' φ' t p w θ nIc nIU nIT

      cloU : _
      cloU = Ag.Sp.AtD.AtL.cloU k n hn' X' F' φ' t p w θ nIc nIU nIT

      F21U : _
      F21U = Ag.Sp.AtD.AtL.F21U k n hn' X' F' φ' t p w θ nIc nIU nIT

      embL : _
      embL = Ag.Sp.AtD.AtL.embL k n hn' X' F' φ' t p w θ nIc nIU nIT

      decL : _
      decL = Ag.Sp.AtD.AtL.decL k n hn' X' F' φ' t p w θ nIc nIU nIT

      cloL : _
      cloL = Ag.Sp.AtD.AtL.cloL k n hn' X' F' φ' t p w θ nIc nIU nIT

      F21L : _
      F21L = Ag.Sp.AtD.AtL.F21L k n hn' X' F' φ' t p w θ nIc nIU nIT

      embc : _
      embc = Ag.Sp.AtD.AtL.embc k n hn' X' F' φ' t p w θ nIc nIU nIT

      decc : _
      decc = Ag.Sp.AtD.AtL.decc k n hn' X' F' φ' t p w θ nIc nIU nIT

      F21c : _
      F21c = Ag.Sp.AtD.AtL.F21c k n hn' X' F' φ' t p w θ nIc nIU nIT

      cov : _
      cov = Ag.Sp.AtD.AtL.cov k n hn' X' F' φ' t p w θ nIc nIU nIT

      meet : _
      meet = Ag.Sp.AtD.AtL.meet k n hn' X' F' φ' t p w θ nIc nIU nIT
      ----------------------------------------------------------------
      -- N_θ's context relation, and the Top2 leaves at a cell
      -- (AgreeC.AtCell.Top2), by name.

      NAt : (Γ : Con) → Interp.⟦_⟧C HT mT Γ → Interp.⟦_⟧C HT' mT' Γ → Set
      NAt = NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ

      Top2At : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
               (γ₂₃ : NAt Γ γ₂ γ₃) → Interp.⟦_⟧T HT mT (ΠW j B) γ₂ → Interp.⟦_⟧T HT' mT' (ΠW j B) γ₃ → Set
      Top2At = AgreeC.AtCell.Top2 ιθ HT HT' mT mT' Sθ Smθ ιcT Hc mc ScT SmcT Sc Smc Tc Tcm ιUT HU mU SUT SmUT SU SmU TU TUm TUC F21U embU cloU decU ιLT HL mL SLT SmLT SLT' SmLT' TLT TLTm TLTC F21L embL cloL decL decc cov meet TcC F21c embc

      ----------------------------------------------------------------
      -- The five models' contexts and the six edges' relations, by name.

      C₂ C₃ Cc CU CL : Con → Set
      C₂ = Interp.⟦_⟧C HT mT
      C₃ = Interp.⟦_⟧C HT' mT'
      Cc = Interp.⟦_⟧C Hc mc
      CU = Interp.⟦_⟧C HU mU
      CL = Interp.⟦_⟧C HL mL

      V₂ : {Γ : Con} → Ty Γ → C₂ Γ → Set
      V₂ = Interp.⟦_⟧T HT mT

      V₃ : {Γ : Con} → Ty Γ → C₃ Γ → Set
      V₃ = Interp.⟦_⟧T HT' mT'

      Vc : {Γ : Con} → Ty Γ → Cc Γ → Set
      Vc = Interp.⟦_⟧T Hc mc

      VU : {Γ : Con} → Ty Γ → CU Γ → Set
      VU = Interp.⟦_⟧T HU mU

      VL : {Γ : Con} → Ty Γ → CL Γ → Set
      VL = Interp.⟦_⟧T HL mL

      Ec2 : (Γ : Con) → Cc Γ → C₂ Γ → Set
      Ec2 = NatI.⟦_⟧Cᴺ ιcT Hc HT mc mT ScT SmcT

      Ec3 : (Γ : Con) → Cc Γ → C₃ Γ → Set
      Ec3 = NatI.⟦_⟧Cᴺ (λ a → ιθ (ιcT a)) Hc HT' mc mT' Sc Smc

      EU2 : (Γ : Con) → CU Γ → C₂ Γ → Set
      EU2 = NatI.⟦_⟧Cᴺ ιUT HU HT mU mT SUT SmUT

      EU3 : (Γ : Con) → CU Γ → C₃ Γ → Set
      EU3 = NatI.⟦_⟧Cᴺ (λ a → ιθ (ιUT a)) HU HT' mU mT' SU SmU

      EL2 : (Γ : Con) → CL Γ → C₂ Γ → Set
      EL2 = NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT

      EL3 : (Γ : Con) → CL Γ → C₃ Γ → Set
      EL3 = NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT'

      ----------------------------------------------------------------
      -- The state at a context Γ, over the six edges.

      Inv : (Γ : Con) (γ₂ : C₂ Γ) (γ₃ : C₃ Γ) (γc : Cc Γ) (γU : CU Γ) (γL : CL Γ)
            (γc2 : Ec2 Γ γc γ₂) (γc3 : Ec3 Γ γc γ₃) (γU2 : EU2 Γ γU γ₂) (γU3 : EU3 Γ γU γ₃)
            (γL2 : EL2 Γ γL γ₂) (γL3 : EL3 Γ γL γ₃) → Set
      Inv Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3 =
        Σ (NAt Γ γ₂ γ₃)
          (λ γ₂₃ → NatTri.⟦_⟧Cᵀ ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc Tcm Γ γc γ₂ γ₃ γc2 γ₂₃ γc3
                 × (NatTri.⟦_⟧Cᵀ ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU TUm Γ γU γ₂ γ₃ γU2 γ₂₃ γU3
                 × NatTri.⟦_⟧Cᵀ ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT TLTm Γ γL γ₂ γ₃ γL2 γ₂₃ γL3))

      inv0 : Inv ε tt tt tt tt tt tt tt tt tt tt tt
      inv0 = tt , tt , tt , tt

      ----------------------------------------------------------------
      -- One cell type up.

      module StepAt (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {r : Obj (Γ ▷W j)} (bt : Tw r B)
        {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
        {γc : Interp.⟦_⟧C Hc mc Γ} {γU : Interp.⟦_⟧C HU mU Γ} {γL : Interp.⟦_⟧C HL mL Γ}
        {γc2 : NatI.⟦_⟧Cᴺ ιcT Hc HT mc mT ScT SmcT Γ γc γ₂}
        {γc3 : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιcT a)) Hc HT' mc mT' Sc Smc Γ γc γ₃}
        {γU2 : NatI.⟦_⟧Cᴺ ιUT HU HT mU mT SUT SmUT Γ γU γ₂}
        {γU3 : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιUT a)) HU HT' mU mT' SU SmU Γ γU γ₃}
        {γL2 : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT Γ γL γ₂}
        {γL3 : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' Γ γL γ₃}
        (I : Inv Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3)
        -- the cells
        (cT : Interp.⟦_⟧T HT mT (ΠW j B) γ₂) (cT' : Interp.⟦_⟧T HT' mT' (ΠW j B) γ₃)
        (cc : Interp.⟦_⟧T Hc mc (ΠW j B) γc) (cU : Interp.⟦_⟧T HU mU (ΠW j B) γU) (cL : Interp.⟦_⟧T HL mL (ΠW j B) γL)
        -- the edges one cell type up, and the paths from the given ones
        (δc2 : NatI.⟦_⟧Cᴺ ιcT Hc HT mc mT ScT SmcT (Γ ▷ ΠW j B) (γc , cc) (γ₂ , cT))
        (δc3 : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιcT a)) Hc HT' mc mT' Sc Smc (Γ ▷ ΠW j B) (γc , cc) (γ₃ , cT'))
        (δU2 : NatI.⟦_⟧Cᴺ ιUT HU HT mU mT SUT SmUT (Γ ▷ ΠW j B) (γU , cU) (γ₂ , cT))
        (δU3 : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιUT a)) HU HT' mU mT' SU SmU (Γ ▷ ΠW j B) (γU , cU) (γ₃ , cT'))
        (δL2 : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT (Γ ▷ ΠW j B) (γL , cL) (γ₂ , cT))
        (δL3 : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' (Γ ▷ ΠW j B) (γL , cL) (γ₃ , cT'))
        (pc2 : γc2 ≡ fst δc2) (pc3 : γc3 ≡ fst δc3) (pU2 : γU2 ≡ fst δU2) (pU3 : γU3 ≡ fst δU3)
        (pL2 : γL2 ≡ fst δL2) (pL3 : γL3 ≡ fst δL3) where

        -- The context triangles carried along the edges' paths.
        trc : NatTri.⟦_⟧Cᵀ ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc Tcm Γ γc γ₂ γ₃ (fst δc2) (fst I) (fst δc3)
        trc = trTri (NatTri.⟦_⟧Cᵀ ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc Tcm Γ) pc2 pc3 (fst (snd I))

        trU : NatTri.⟦_⟧Cᵀ ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU TUm Γ γU γ₂ γ₃ (fst δU2) (fst I) (fst δU3)
        trU = trTri (NatTri.⟦_⟧Cᵀ ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU TUm Γ) pU2 pU3 (fst (snd (snd I)))

        trL : NatTri.⟦_⟧Cᵀ ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT TLTm Γ γL γ₂ γ₃ (fst δL2) (fst I) (fst δL3)
        trL = trTri (NatTri.⟦_⟧Cᵀ ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT TLTm Γ) pL2 pL3 (snd (snd (snd I)))

        -- N_θ's cell relation, the Top2 leaves, the face transfers.
        CR : Set
        CR = NatI.⟦_⟧Tᴺ ιθ HT HT' mT mT' Sθ Smθ (ΠW j B) (fst I) cT cT'

        Top2T : Set
        Top2T = Top2At j B (fst I) cT cT'

        P1T : Set
        P1T = (nn : CR) → NatTri.⟦_⟧Tᵀ ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc Tcm (ΠW j B) trc cc cT cT' (snd δc2) nn (snd δc3)
                       → NatTri.⟦_⟧Tᵀ ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT TLTm (ΠW j B) trL cL cT cT' (snd δL2) nn (snd δL3)

        P2T : Set
        P2T = (nn : CR) → NatTri.⟦_⟧Tᵀ ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU TUm (ΠW j B) trU cU cT cT' (snd δU2) nn (snd δU3)
                       → NatTri.⟦_⟧Tᵀ ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT TLTm (ΠW j B) trL cL cT cT' (snd δL2) nn (snd δL3)

        -- The quotients at the body (Squares.IdentityTowers.twCD's second
        -- component).
        DBc = λ {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ →
          snd (SqTw.twCD ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc Tcm TcC TcD bt
                         {γ₁ = δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ)

        DBU = λ {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ →
          snd (SqTw.twCD ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU TUm TUC TUD bt
                         {γ₁ = δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ)

        DBL = λ {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ →
          snd (SqTw.twCD ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT TLTm TLTC TLTD bt
                         {γ₁ = δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ)

        -- The agreement at the cell.
        ag : Top2T → P1T → P2T
           → Σ CR (λ nn → NatTri.⟦_⟧Tᵀ ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc Tcm (ΠW j B) trc cc cT cT' (snd δc2) nn (snd δc3)
                        × (NatTri.⟦_⟧Tᵀ ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU TUm (ΠW j B) trU cU cT cT' (snd δU2) nn (snd δU3)
                        × NatTri.⟦_⟧Tᵀ ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT TLTm (ΠW j B) trL cL cT cT' (snd δL2) nn (snd δL3)))
        ag top2 P1 P2 =
          AgreeC.AtCell.Cells.agree3C ιθ HT HT' mT mT' Sθ Smθ ιcT Hc mc ScT SmcT Sc Smc Tc Tcm ιUT HU mU SUT SmUT SU SmU TU TUm TUC F21U embU cloU decU ιLT HL mL SLT SmLT SLT' SmLT' TLT TLTm TLTC F21L embL cloL decL decc cov meet TcC F21c embc
            j B (fst I) cT cT' trc cc (snd δc2) (snd δc3) trU cU (snd δU2) (snd δU3) trL cL (snd δL2) (snd δL3)
            DBU DBL DBc top2 P1 P2

        -- The state one cell type up.
        step : Top2T → P1T → P2T
             → Inv (Γ ▷ ΠW j B) (γ₂ , cT) (γ₃ , cT') (γc , cc) (γU , cU) (γL , cL) δc2 δc3 δU2 δU3 δL2 δL3
        step top2 P1 P2 =
            (fst I , fst (ag top2 P1 P2))
          , (trc , fst (snd (ag top2 P1 P2)))
          , (trU , fst (snd (snd (ag top2 P1 P2))))
          , (trL , snd (snd (snd (ag top2 P1 P2))))
