{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The wedges of chains 1 and 2 are contractible at every level, for the
-- cube's own chain models.
--
-- In ChainModels.Models's frame (one face θ, letter level 4 + j, the 3-face
-- keep σ, any interpretation parameters of the three chain models), Step34
-- at chain k = 1, 2:
--
--   Cₖ, Uₖ     the chain's model, with ChainModels.Models's uniqueness of
--              completion at the 3-face and at the apex faces {0,1,2} and
--              {0,1,3}, and Step35's at the edge {0,1}; Uₖ.Wc is the
--              contractibility.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step36 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.SectionMaps using (prod)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
import Cayley.Comparison.Cube.ChainModels.Models as KF0
import Cayley.Comparison.Cube.ContextWedges.Step35 as DR0
import Cayley.Comparison.Cube.ContextWedges.Step34 as W2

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

        --------------------------------------------------------------
        -- Chain 1.

        module C₁ = W2.Ch (suc (suc (suc j))) (O₁ j) (H₁ j) comp₁ compC₁ compN₁ JNᴹ₁

        module U₁ = C₁.U σ (KF0.Sp.AtD.AtL.ChM.uc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃) (KF0.Sp.AtD.AtL.ChM.uc₁·012 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃)
                           (KF0.Sp.AtD.AtL.ChM.uc₁·013 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃) (DR0.Sp.AtD.AtL.ChM.uc₁·01 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃)

        --------------------------------------------------------------
        -- Chain 2.

        module C₂ = W2.Ch (suc (suc (suc j))) (O₂ j) (H₂ j) comp₂ compC₂ compN₂ JNᴹ₂

        module U₂ = C₂.U σ (KF0.Sp.AtD.AtL.ChM.uc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃) (KF0.Sp.AtD.AtL.ChM.uc₂·012 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃)
                           (KF0.Sp.AtD.AtL.ChM.uc₂·013 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃) (DR0.Sp.AtD.AtL.ChM.uc₂·01 k n hn' X' F' φ' t p w θ nIc nIU nIT j σ comp₁ compC₁ compN₁ JNᴹ₁ comp₂ compC₂ compN₂ JNᴹ₂ comp₃ compC₃ compN₃ JNᴹ₃)
