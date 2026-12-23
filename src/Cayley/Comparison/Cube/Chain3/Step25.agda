{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The triangle (L, U, T′) moved from chain 3's spelling of its edge (U, T′)
-- to chain 2's, with its level step.
--
-- Below, D is the triangle (U, U′, T′), as in Setup.Triangles; the other
-- steps call it Xn.
--
-- Chain 3 (L, U, U′, T′) sees the edge (U, T′) along D's composite
-- ι_U′T′ ∘ ι_x with D's package SD; chain 2 (L, U, T, T′) along
-- ι_θ ∘ ι_UT = ι_UT′ with SU, D's package moved along the homotopy hU
-- (Setup.Vertices).  hU is by cases on objects, refl on the nose only at
-- the images of L, so the two chains' face data at {0,1,3} are related
-- by an inner homotopy, not by an outer path, and no conversion crosses
-- from one chain to the other.
-- At the given level the move is Setup.TriangleHomotopy's bridge, as
-- Setup.Vertices.cellsB′ is for (L, c, T′) along hc:
--
--   cells-LUT′    NatTri's context triangles (L, U, T′) over D's package
--                SD (Setup.Triangles.TLU′, chain 3's face 3·013) to those
--                over SU (TLU, chain 2's face 2·013), over the same
--                (L, U) and (L, T′) cells and the (U, T′) cell moved by
--                Setup.Vertices.cellsU;
--   stepLUT′     its level step: the bridged triangle one context
--                extension up projects, over cellsU's step on the
--                (U, T′) side (Tower.Step20.bridgeC-fst), to the bridged
--                projection (GivenWedges.Step08.BrFst.AtΓ.N at hU, with
--                KK7's cohβ: hU is refl at the images of L).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step25 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax using (Con ; Ty ; _▷_)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Cube.Setup.PackageHomotopy using (module Bridge)
open import Cayley.Comparison.Cube.Setup.TriangleHomotopy using (trTri23 ; module BridgeT)
open import Cayley.Comparison.Cube.Tower.Step20 using (bridgeC-fst)
open import Cayley.Comparison.Cube.GivenWedges.Step01 using (tr3)
import Cayley.Comparison.Cube.Setup.Vertices as BC
import Cayley.Comparison.Cube.Setup.Triangles as TR
import Cayley.Comparison.Cube.GivenWedges.Step08 as KK7

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    hM : M < suc M
    hM = Models.<-suc M M

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      ----------------------------------------------------------------
      -- Setup.Triangles's names (references).

      HL = TR.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT
      mL = TR.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU = TR.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU = TR.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT' = TR.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT' = TR.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLU = TR.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιx = TR.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιU'T' = TR.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιUT' = TR.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      SLU = TR.Sp.AtD.AtL.SLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      SmLU = TR.Sp.AtD.AtL.SmLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      SD = TR.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT
      SmD = TR.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT
      SU = TR.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT
      SmU = TR.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT
      SLT' = TR.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      SmLT' = TR.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      TLU = TR.Sp.AtD.AtL.TLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      TLUm = TR.Sp.AtD.AtL.TLUm k n hn' X' F' φ' t p w θ nIc nIU nIT
      TLU' = TR.Sp.AtD.AtL.TLU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      TLUm' = TR.Sp.AtD.AtL.TLUm' k n hn' X' F' φ' t p w θ nIc nIU nIT
      hU = BC.Sp.AtD.AtL.hU k n hn' X' F' φ' t p w θ nIc nIU nIT
      cellsU = BC.Sp.AtD.AtL.cellsU k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- (L, U, T′): chain 3's face 3·013 (over SD) to chain 2's 2·013
      -- (over SU), as cellsB′.

      cells-LUT′ : (Γ : Con) {γ₁ : _} {γ₂ : _} {γ₃ : _} {γ₁₂ : _} {γ₂₃ : _} {γ₁₃ : _}
                → NatTri.⟦_⟧Cᵀ ιLU (λ o → ιU'T' (ιx o)) HL HU HT' mL mU mT' SLU SmLU SD SmD SLT' SmLT' TLU' TLUm'
                               Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
                → NatTri.⟦_⟧Cᵀ ιLU ιUT' HL HU HT' mL mU mT' SLU SmLU SU SmU SLT' SmLT' TLU TLUm
                               Γ γ₁ γ₂ γ₃ γ₁₂ (cellsU Γ γ₂₃) γ₁₃
      cells-LUT′ Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} c =
        trTri23 (NatTri.⟦_⟧Cᵀ ιLU ιUT' HL HU HT' mL mU mT' SLU SmLU SU SmU SLT' SmLT' TLU TLUm Γ) refl
                (Bridge.bridgeC-β HL HT' mL mT' {λ a → ιU'T' (ιx (ιLU a))} SLT' SmLT' Γ γ₁₃)
                (BridgeT.bridgeT ιLU HL HU HT' mL mU mT' SLU SmLU (λ o → ιU'T' (ιx o)) SD SmD SLT' SmLT' TLU' TLUm'
                                 Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} ιUT' hU c)

      -- its level step, over cellsU's step on the (U, T′) side
      stepLUT′ : (Γ : Con) (A : Ty Γ)
                 (γ₁ : Interp.⟦_⟧C HL mL (Γ ▷ A)) (γ₂ : Interp.⟦_⟧C HU mU (Γ ▷ A)) (γ₃ : Interp.⟦_⟧C HT' mT' (Γ ▷ A))
                 (γ₁₂ : NatI.⟦_⟧Cᴺ ιLU HL HU mL mU SLU SmLU (Γ ▷ A) γ₁ γ₂)
                 (γ₂₃ : NatI.⟦_⟧Cᴺ (λ o → ιU'T' (ιx o)) HU HT' mU mT' SD SmD (Γ ▷ A) γ₂ γ₃)
                 (γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ιU'T' (ιx (ιLU a))) HL HT' mL mT' SLT' SmLT' (Γ ▷ A) γ₁ γ₃)
                 (c : NatTri.⟦_⟧Cᵀ ιLU (λ o → ιU'T' (ιx o)) HL HU HT' mL mU mT' SLU SmLU SD SmD SLT' SmLT' TLU' TLUm'
                                   (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
               → tr3 (NatTri.⟦_⟧Cᵀ ιLU ιUT' HL HU HT' mL mU mT' SLU SmLU SU SmU SLT' SmLT' TLU TLUm
                                   Γ (fst γ₁) (fst γ₂) (fst γ₃))
                     refl (bridgeC-fst HU HT' mU mT' SD SmD ιUT' hU Γ A γ₂₃) refl
                     (fst (cells-LUT′ (Γ ▷ A) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} c))
                 ≡ cells-LUT′ Γ {fst γ₁} {fst γ₂} {fst γ₃} {fst γ₁₂} {fst γ₂₃} {fst γ₁₃} (fst c)
      stepLUT′ Γ A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ c =
        KK7.BrFst.AtΓ.N ιLU HL HU HT' mL mU mT' SLU SmLU (λ o → ιU'T' (ιx o)) SD SmD SLT' SmLT' TLU' TLUm'
                        Γ A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ ιUT' hU
                        (KK7.BrFst.AtΓ.β₁₃▷ ιLU HL HU HT' mL mU mT' SLU SmLU (λ o → ιU'T' (ιx o)) SD SmD SLT' SmLT' TLU' TLUm'
                                            Γ A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
                        (KK7.BrFst.AtΓ.β₁₃ ιLU HL HU HT' mL mU mT' SLU SmLU (λ o → ιU'T' (ιx o)) SD SmD SLT' SmLT' TLU' TLUm'
                                           Γ A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
                        (KK7.BrFst.AtΓ.cohβ ιLU HL HU HT' mL mU mT' SLU SmLU (λ o → ιU'T' (ιx o)) SD SmD SLT' SmLT' TLU' TLUm'
                                            Γ A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
                        c
