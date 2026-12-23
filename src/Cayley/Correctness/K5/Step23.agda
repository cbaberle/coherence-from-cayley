{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- Converting the sides of a pasted square is converting the sides of the
-- squares it is pasted from.
--
-- These are the generic lemmas for the left hemisphere (K5.Step25), over
-- free paths.
--
--   tm≡-split  tm≡ of K5.Step17 with a non-refl second equation, split;
--   G2         the square of a composite of cells (compᵒ), with its
--              sides converted, is the pasting of the cells' converted
--              squares (from compSq in K5.Step22);
--   G3         trHᴮ of K5.Step17 along a family equation built pointwise
--              by funext, followed by the square, is the square of the
--              cell with its sides converted and its base path changed (the
--              form of the hemispheres of toK5B);
--   CR.CVred, CR.CVred2
--              the explicit template with refl in its second path, or in
--              both its second and last, reduces to compᵒ of its cells, or
--              to its first cell.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step23 where

open import Cayley.Foundations.Prelude
open import Cayley.LowLevels.Cells.Squares
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ ; l₁ ; l₂)
open import Cayley.Correctness.K5.Step03 using (compᵒ ; apᵒ)
open import Cayley.Correctness.K5.Step17 using (trQᴮ ; trHᴮ ; ap2Set ; tm≡)
open import Cayley.Correctness.K5.Step22 using (compSq ; trH-happly ; happly³-funext)
open import Cayley.Correctness.K5.Step18 using (∙-runit)

-- G1: tm≡ with a non-refl second equation, split.
tm≡-split : {A B : Set} (f : A → B) {x w : B} {u v : A} (P : x ≡ f u) (U : u ≡ v)
            (Q : f v ≡ w) {Q' : f v ≡ w} (eQ : Q ≡ Q')
          → tm≡ f P U refl Q eQ ≡ ap (λ q → (P ∙J apJ f U) ∙J q) eQ ∙ tm≡ f P U refl Q' refl
tm≡-split f P U Q refl = refl

-- G2: the square of a composite of cells, with converted sides, is the
-- pasting of the cells' converted squares.
G2 : {X₀ Y₀ : Set} (L : X₀ → Y₀) {b : Y₀} {u₁ u₂ u₃ : X₀} (q₁ : u₁ ≡ u₂) (q₂ : u₂ ≡ u₃)
     {X₁ Y₁ : L u₁ ≡ b} (p₁ : X₁ ≡ Y₁) {X₂ Y₂ : L u₂ ≡ b} (p₂ : X₂ ≡ Y₂) {X₃ Y₃ : L u₃ ≡ b} (p₃ : X₃ ≡ Y₃)
     (Q₁ : X₁ ≡ trJ (λ v → L v ≡ b) (symJ q₁) X₂) (Q₂ : X₂ ≡ trJ (λ v → L v ≡ b) (symJ q₂) X₃)
   → (trQᴮ {Â = λ v → L v ≡ b} {q₀ = q₁ ∙J q₂} p₁ p₃ (compᵒ (λ v → L v ≡ b) q₁ Q₁ u₃ q₂ X₃ Q₂) ∙ʳ l₂ L (q₁ ∙J q₂) Y₃)
       ∙ ap (λ e → ap L e ∙ Y₃) (l₁ q₁ q₂)
     ≡ pasteʳL {L = L} {b = b} {Z₁ = Y₁} {Z₂ = Y₂} {Z₃ = Y₃} {e₁ = q₁} {e₂ = q₂}
               (trQᴮ {Â = λ v → L v ≡ b} {q₀ = q₁} p₁ p₂ Q₁ ∙ʳ l₂ L q₁ Y₂) (trQᴮ {Â = λ v → L v ≡ b} {q₀ = q₂} p₂ p₃ Q₂ ∙ʳ l₂ L q₂ Y₃)
G2 L q₁ q₂ refl refl refl Q₁ Q₂ = compSq L q₁ q₂ Q₁ Q₂

-- G3: K5.Step17.trHᴮ along a family equation built pointwise by funext,
-- followed by the square, is the square of the cell with converted sides,
-- then the base path changed.
module _ {I : Set} {J : I → Set} {X₀ Y₀ : Set} (L : X₀ → Y₀) {b : Y₀} (κ : I → X₀) {W : X₀}
         (T₁ T₂ : (w : I) → J w → L (κ w) ≡ b) (pT : (w : I) (ŵ : J w) → T₁ w ŵ ≡ T₂ w ŵ) where

  private
    F : {w : I} → κ w ≡ W → L (κ w) ≡ b → L W ≡ b → Set
    F y A' R = A' ≡ trJ (λ v → L v ≡ b) (symJ y) R

  G3b : {Ŵ Ŵ' : L W ≡ b} (pW : Ŵ ≡ Ŵ') {s : I} {ŝ ŝ' : J s} (pŝ : ŝ ≡ ŝ') {y y' : κ s ≡ W} (py : y ≡ y')
        {Z : L (κ s) ≡ b} (π : T₁ s ŝ' ≡ Z) (X : T₁ s ŝ ≡ trJ (λ v → L v ≡ b) (symJ y) Ŵ)
      → tr (λ A → A) (ap2Set (F y') π pW)
           (trHᴮ {A₀ = I} {Â = J} {Pδ = λ w → κ w ≡ W} {P̂ = λ w ŵ y → F y (T₁ w ŵ) Ŵ} {P̂' = λ w ŵ y → F y (T₁ w ŵ) Ŵ} refl pŝ py X)
          ∙ʳ l₂ L y' Ŵ'
        ≡ (trQᴮ {Â = λ v → L v ≡ b} {q₀ = y} (ap (T₁ s) pŝ ∙ π) pW X ∙ʳ l₂ L y Ŵ') ∙ ap (λ e → ap L e ∙ Ŵ') py
  G3b refl refl refl refl X = sym (∙-runit _)

  G3 : {Ŵ Ŵ' : L W ≡ b} (pW : Ŵ ≡ Ŵ') {s : I} {ŝ ŝ' : J s} (pŝ : ŝ ≡ ŝ') {y y' : κ s ≡ W} (py : y ≡ y')
       (X : T₁ s ŝ ≡ trJ (λ v → L v ≡ b) (symJ y) Ŵ)
     → trHᴮ {A₀ = I} {Â = J} {Pδ = λ w → κ w ≡ W} {P̂ = λ w ŵ y → F y (T₁ w ŵ) Ŵ} {P̂' = λ w ŵ y → F y (T₂ w ŵ) Ŵ'}
            (funext λ w → funext λ ŵ → funext λ y → ap2Set (F y) (pT w ŵ) pW) pŝ py X
         ∙ʳ l₂ L y' Ŵ'
       ≡ (trQᴮ {Â = λ v → L v ≡ b} {q₀ = y} (ap (T₁ s) pŝ ∙ pT s ŝ') pW X ∙ʳ l₂ L y Ŵ') ∙ ap (λ e → ap L e ∙ Ŵ') py
  G3 {Ŵ} {Ŵ'} pW {s} {ŝ} {ŝ'} pŝ {y} {y'} py X =
      ap (λ Z → Z ∙ʳ l₂ L y' Ŵ') (trH-happly (funext λ w → funext λ ŵ → funext λ y → ap2Set (F y) (pT w ŵ) pW) pŝ py X)
    ∙ ap (λ E → tr (λ A → A) E (trHᴮ {A₀ = I} {Â = J} {Pδ = λ w → κ w ≡ W} {P̂ = λ w ŵ y → F y (T₁ w ŵ) Ŵ} {P̂' = λ w ŵ y → F y (T₁ w ŵ) Ŵ} refl pŝ py X) ∙ʳ l₂ L y' Ŵ')
         (happly³-funext {A₀ = I} {Â = J} {Pδ = λ w → κ w ≡ W} (λ w ŵ y → ap2Set (F y) (pT w ŵ) pW) s ŝ' y')
    ∙ G3b pW pŝ py (pT s ŝ') X

open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step11 using (module Clean)
import Cayley.LowLevels.Level1 as L1

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  -- The clean template with its second path refl (and its translation
  -- refl) is the composite of its associator cell with its last cell.
  module CR (α₀ : L1.Assoc Ob {H} m) (y₀ : Ob) (α : L1.Assoc Ob {H} m) (y : Ob) (ŷ : H y₀ y)
            (a : Ob) (â : H y₀ a) (b : Ob) (b̂ : H y₀ b) (c : Ob) (ĉ : H y₀ c)
            (wa : H y a) (ŵa : wa ⊙ ŷ ≡ â) (s : H b c) (ŝl : s ⊙ b̂ ≡ ĉ) (t : H a b) (t̂l : t ⊙ â ≡ b̂) where

    Tw' : (t ⊙ wa) ⊙ ŷ ≡ b̂
    Tw' = (α₀ y a b t wa y₀ ŷ ∙J apJ (t ⊙_) ŵa) ∙J t̂l

    module _ (wc : H y c) (ŵc : wc ⊙ ŷ ≡ ĉ) (ŝ : s ⊙ (t ⊙ wa) ≡ wc) where
      module C = Clean H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa (t ⊙ wa) Tw' wc ŵc s ŝl t t̂l ŝ refl

      opaque
        unfolding compᵒ apᵒ
        CVred : (Â : C.STw ≡ trJ C.T̂c (symJ (α a b c s t y wa)) C.S-Tw) (ŝ̂ : C.Sw ≡ trJ C.T̂c (symJ ŝ) ŵc)
              → C.CV Â refl ŝ̂ ≡ compᵒ C.T̂c (α a b c s t y wa) Â wc ŝ ŵc ŝ̂
        CVred Â ŝ̂ = refl

    module C2 = Clean H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa (t ⊙ wa) Tw' (s ⊙ (t ⊙ wa))
                      ((α₀ y b c s (t ⊙ wa) y₀ ŷ ∙J apJ (s ⊙_) Tw') ∙J ŝl) s ŝl t t̂l refl refl

    opaque
      unfolding compᵒ apᵒ
      CVred2 : (Â : C2.STw ≡ trJ C2.T̂c (symJ (α a b c s t y wa)) C2.S-Tw) → C2.CV Â refl refl ≡ Â
      CVred2 Â = refl
