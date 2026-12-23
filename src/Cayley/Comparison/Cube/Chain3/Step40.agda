{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- In chain 3's model, points over the whole tetrahedron and over the faces
-- (L, U, U′) and (L, U′, T′) are determined by their restrictions away from
-- L.
--
-- At KF0's frame (one face θ, letter level 4 + j, the 3-face keep σ, any
-- interpretation parameters of the three chain models):
--
--   ucC₃·3, ucC₃·012, ucC₃·023
--               UC of the contexts ⟦Γₖ i⟧C at the 3-face and at these two
--               faces: res along δ₀ is an equivalence, for every i
--               (TowerState.Step18.Ind.ucC at the UC of the types ⟦Aₖ i⟧T
--               in ChainModels.Models).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step40 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; res)
open import Cayley.Comparison.Model.SectionMaps using (prod)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e12)
import Cayley.Comparison.Cube.ChainModels.Models as KF0
import Cayley.Comparison.Cube.TowerState.Step18 as U1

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

        Γ₃ : ℕʷ → CTw (KF0.K4 j) ₑ3
        Γ₃ i = KF0.Sp.AtD.AtL.ChM.Γ₃ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃ i

        ----------------------------------------------------------------
        -- UC of the contexts at the 3-face and its faces through L.

        ucC₃·3 : (i : ℕʷ) → isEquiv (res (KF0.K4 j) (Γ₃ i) (keep σ) (δ₀ (suc (suc zero))))
        ucC₃·3 = U1.Ind.ucC (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (keep σ) (KF0.Sp.AtD.AtL.ChM.uc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃)

        ucC₃·012 : (i : ℕʷ) → isEquiv (res (KF0.K4 j) (Γ₃ i) (keep σ ⊙ᵉ keep e01) (δ₀ (suc zero)))
        ucC₃·012 = U1.Ind.ucC (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (keep σ ⊙ᵉ keep e01) (KF0.Sp.AtD.AtL.ChM.uc₃·012 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃)

        ucC₃·023 : (i : ℕʷ) → isEquiv (res (KF0.K4 j) (Γ₃ i) (keep σ ⊙ᵉ keep e12) (δ₀ (suc zero)))
        ucC₃·023 = U1.Ind.ucC (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (keep σ ⊙ᵉ keep e12) (KF0.Sp.AtD.AtL.ChM.uc₃·023 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃)
