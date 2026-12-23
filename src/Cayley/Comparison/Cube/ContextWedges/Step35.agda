{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- In chains 1 and 2, a cell over the edge {0,1} is determined by its value
-- at the vertex 1, at every level.
--
-- This is the one instance of uniqueness of completion that the wedges of
-- chains 1 and 2 need beyond those of ChainModels.Models: their two apex
-- faces share this edge.
--
--   e01f, e01g   the edge (0,1) through the face (0,1,2), resp. (0,1,3);
--   uc₁·01, uc₂·01   uniqueness of completion at the edge (0,1) for the
--                chains 1 and 2, at every level (Uniqueness.Main.At.ucA at
--                ChainsGeneric.ChG.hyp0).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step35 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS)
open import Cayley.Comparison.Model.SectionMaps using (prod)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (UCat)
open import Cayley.Comparison.Model.Uniqueness.Main using (module UCW)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step02 using (Ge ; ge-refl ; ge-suc)
open import Cayley.Comparison.Cube.Setup.ChainsGeneric using (module ChG)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
import Cayley.Comparison.Cube.Setup.Chains as CQCh
import Cayley.Comparison.Cube.ChainModels.Models as KF0

------------------------------------------------------------------------
-- Thinnings.

ge1 : (j : ℕᵉ) → Ge (suc zero) (suc j)
ge1 zero    = ge-refl
ge1 (suc j) = ge-suc (ge1 j)

-- the edge (0,1) of the 3-face keep σ, through (0,1,2) and through (0,1,3)
e01f e01g : (σ : Thᵉ ₑ3 ₑ3) → Thᵉ (suc (suc zero)) (suc ₑ3)
e01f σ = (keep σ ⊙ᵉ keep e01) ⊙ᵉ e01
e01g σ = (keep σ ⊙ᵉ keep e02) ⊙ᵉ e01

module Sp (k : ℕʷ) where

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

      O₁ : (j : ℕᵉ) → DTw (KF0.K4 j) (Sig.ε (KF0.K4 j) {ₑ3})
      O₁ j = KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc nIU nIT j

      H₁ : (j : ℕᵉ) → DTw (KF0.K4 j) (prod (KF0.K4 j) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) (O₁ j)) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) (O₁ j)))
      H₁ j = KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc nIU nIT j

      O₂ : (j : ℕᵉ) → DTw (KF0.K4 j) (Sig.ε (KF0.K4 j) {ₑ3})
      O₂ j = KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc nIU nIT j

      H₂ : (j : ℕᵉ) → DTw (KF0.K4 j) (prod (KF0.K4 j) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) (O₂ j)) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) (O₂ j)))
      H₂ j = KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc nIU nIT j

      O₃ : (j : ℕᵉ) → DTw (KF0.K4 j) (Sig.ε (KF0.K4 j) {ₑ3})
      O₃ j = KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc nIU nIT j

      H₃ : (j : ℕᵉ) → DTw (KF0.K4 j) (prod (KF0.K4 j) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) (O₃ j)) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) (O₃ j)))
      H₃ j = KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc nIU nIT j

      module ChM (j : ℕᵉ) (σ : Thᵉ ₑ3 ₑ3)
                 (comp₁ : IntM.CompTy (O₁ j) (H₁ j)) (compC₁ : IntM.CompCTy (O₁ j) (H₁ j) comp₁)
                 (compN₁ : IntM.CompNTy (O₁ j) (H₁ j) comp₁) (JNᴹ₁ : IntM.JNTy (O₁ j) (H₁ j))
                 (comp₂ : IntM.CompTy (O₂ j) (H₂ j)) (compC₂ : IntM.CompCTy (O₂ j) (H₂ j) comp₂)
                 (compN₂ : IntM.CompNTy (O₂ j) (H₂ j) comp₂) (JNᴹ₂ : IntM.JNTy (O₂ j) (H₂ j))
                 (comp₃ : IntM.CompTy (O₃ j) (H₃ j)) (compC₃ : IntM.CompCTy (O₃ j) (H₃ j) comp₃)
                 (compN₃ : IntM.CompNTy (O₃ j) (H₃ j) comp₃) (JNᴹ₃ : IntM.JNTy (O₃ j) (H₃ j)) where

        K : ℕᵉ
        K = KF0.K4 j

        Γ₁ : ℕʷ → CTw K ₑ3
        Γ₁ i = KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃ i

        A₁ : (i : ℕʷ) → DTw K (Γ₁ i)
        A₁ i = KF0.Sp.AtD.AtL.ChM.A₁ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃ i

        Γ₂ : ℕʷ → CTw K ₑ3
        Γ₂ i = KF0.Sp.AtD.AtL.ChM.Γ₂ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃ i

        A₂ : (i : ℕʷ) → DTw K (Γ₂ i)
        A₂ i = KF0.Sp.AtD.AtL.ChM.A₂ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃ i

        --------------------------------------------------------------
        -- UC at the edge (0,1), every level.

        uc₁·01 : (i : ℕʷ) (z : CS K (Γ₁ i) (e01f σ)) → UCat K (Γ₁ i) (A₁ i) (e01f σ) z
        uc₁·01 i = UCW.At.ucA (O₁ j) (H₁ j) comp₁ compC₁ compN₁ JNᴹ₁ (e01f σ)
                     (ChG.hyp0 (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₁ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                               (suc j) comp₁ compC₁ compN₁ JNᴹ₁ {zero} ((σ ⊙ᵉ e01) ⊙ᵉ keep (skip done)) (ge1 (suc (suc j)))) i

        uc₂·01 : (i : ℕʷ) (z : CS K (Γ₂ i) (e01f σ)) → UCat K (Γ₂ i) (A₂ i) (e01f σ) z
        uc₂·01 i = UCW.At.ucA (O₂ j) (H₂ j) comp₂ compC₂ compN₂ JNᴹ₂ (e01f σ)
                     (ChG.hyp0 (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₂ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                               (suc j) comp₂ compC₂ compN₂ JNᴹ₂ {zero} ((σ ⊙ᵉ e01) ⊙ᵉ keep (skip done)) (ge1 (suc (suc j)))) i
