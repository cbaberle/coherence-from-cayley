{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At any chain model, the wedges of chains 1 and 2 over a base are
-- contractible at every level.
--
-- The hypotheses are uniqueness of completion for the cell types at the
-- 3-face, at the two apex faces, and at their shared edge {0,1}.
--
-- At any chain model (O, Hm, comp, compC, compN, JNᴹ), whose contexts
-- Γ i = ⟦Γₖ i⟧C satisfy Γ (suc i) = Γ i ▷ A i on the nose, and uniqueness of
-- completion for A i at the 3-face keep σ (uZ), at the apex faces {0,1,2},
-- {0,1,3} (u012, u013) and at the edge {0,1} (u01):
--
--   uc3, uc012, uc013, uc01   uniqueness of completion for the contexts
--              (TowerState.Step18.Ind.ucC);
--   Wc i       the wedges over any base are contractible.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step34 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; res)
open import Cayley.Comparison.Model.SectionMaps using (prod)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; UCat)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Cube.ContextWedges.Step12 using (σ-id)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0

module Ch (k : ℕᵉ)
          (O : DTw (suc k) (Sig.ε (suc k) {ₑ3}))
          (Hm : DTw (suc k) (prod (suc k) (Sig.ext (suc k) (Sig.ε (suc k)) O) (Sig.ext (suc k) (Sig.ε (suc k)) O)))
          (comp : IntM.CompTy O Hm) (compC : IntM.CompCTy O Hm comp)
          (compN : IntM.CompNTy O Hm comp) (JNᴹ : IntM.JNTy O Hm) where

  Γ : ℕʷ → CTw (suc k) ₑ3
  Γ i = IntM.Interp.⟦_⟧C {suc k} {ₑ3} O Hm comp compC compN JNᴹ (Γₖ i)

  A : (i : ℕʷ) → DTw (suc k) (Γ i)
  A i = IntM.Interp.⟦_⟧T {suc k} {ₑ3} O Hm comp compC compN JNᴹ (Aₖ i)

  module U (σ : Thᵉ ₑ3 ₑ3)
           (uZ : (i : ℕʷ) (z : CS (suc k) (Γ i) (keep σ)) → UCat (suc k) (Γ i) (A i) (keep σ) z)
           (u012 : (i : ℕʷ) (z : CS (suc k) (Γ i) (keep σ ⊙ᵉ keep e01)) → UCat (suc k) (Γ i) (A i) (keep σ ⊙ᵉ keep e01) z)
           (u013 : (i : ℕʷ) (z : CS (suc k) (Γ i) (keep σ ⊙ᵉ keep e02)) → UCat (suc k) (Γ i) (A i) (keep σ ⊙ᵉ keep e02) z)
           (u01 : (i : ℕʷ) (z : CS (suc k) (Γ i) ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01))
                → UCat (suc k) (Γ i) (A i) ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) z) where

    uc3 : (i : ℕʷ) → isEquiv (res (suc k) (Γ i) (keep σ) (δ₀ (suc (suc zero))))
    uc3 = U1.Ind.ucC O Hm comp compC compN JNᴹ (keep σ) uZ

    uc012 : (i : ℕʷ) → isEquiv (res (suc k) (Γ i) (keep σ ⊙ᵉ keep e01) (δ₀ (suc zero)))
    uc012 = U1.Ind.ucC O Hm comp compC compN JNᴹ (keep σ ⊙ᵉ keep e01) u012

    uc013 : (i : ℕʷ) → isEquiv (res (suc k) (Γ i) (keep σ ⊙ᵉ keep e02) (δ₀ (suc zero)))
    uc013 = U1.Ind.ucC O Hm comp compC compN JNᴹ (keep σ ⊙ᵉ keep e02) u013

    uc01 : (i : ℕʷ) → isEquiv (res (suc k) (Γ i) ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) (δ₀ zero))
    uc01 = U1.Ind.ucC O Hm comp compC compN JNᴹ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) u01

    -- the wedges over any base are contractible
    Wc : (i : ℕʷ) (b : W0.At.Fb k (Γ i) σ) → isContr (W0.At.Wd' k (Γ i) σ (σ-id σ) b)
    Wc i = W0.At.Wc k (Γ i) σ (σ-id σ) (uc012 i) (uc013 i) (uc01 i)
