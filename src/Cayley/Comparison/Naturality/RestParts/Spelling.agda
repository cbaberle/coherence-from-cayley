{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The formula for the cell over the category of elements that is related to
-- a pointwise cell, in the spelling that later modules use.
--
-- RestParts.PointwiseCells's partT-β spells the ∫-words-to-source-words
-- equivalence SI one way, and its Full module (SIf, RSf) another way that is
-- judgmentally equal but not syntactically so: comparing the two unfolds
-- SI's leaf hypothesis (sucSIL, ptSIL) with its proofs of equivalence, which
-- costs about 100 s and 6 GB each time.  This module pays that once,
-- generically in the model, so that its users (RestParts.Tower) compare only
-- Full's spelling with itself.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.Spelling where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)

module PartF {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
             (Q : Ob → ⊤ → Set)
             (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open AtModel H m Q F φ

  partT-βF : (j : ℕᵉ) {Γ : Con} (B' : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B')
             (hP : (w : I₁.⟦ Γ ▷W suc j ⟧C) → isProp (I₁.⟦ B' ⟧T w)) {Y : Set} (ι₀ : Y → Ob)
             {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
             (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ ΠW (suc j) B' ⟧T γ₁)
             (c : SrcL (suc j) B' (PtLeaf (suc j) t) γᵣ ⊤ (λ _ → ω) c₁)
           → partT (suc j) t hP g c₁ c ≡ inv (IΠE (suc j) B' γ∫) (inv (Full.SIf j B' t hP ι₀ g c₁) c)
  partT-βF j B' t hP ι₀ g c₁ c = partT-β (suc j) t hP g c₁ c
