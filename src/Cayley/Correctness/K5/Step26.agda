{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The image of a cell under a translated function has as its square the
-- naturality square of the cell's, also after its sides are converted.
--
-- These are the generic lemmas for the right hemisphere (K5.Step28), over
-- free paths:
--
--   tm≡-splitU  tm≡ of K5.Step17 with a non-refl first equation, split;
--   G2R         G2 of K5.Step23 with the second cell's base apJ f U and
--               the base change l₃;
--   apSqConv    the image of a cell under a translated function, with
--               converted sides, is natTL of the cell's converted square,
--               with the function converted pointwise;
--   CRR.CVredR, CRR.CVredR'
--               the explicit template with its last path refl reduces to
--               compᵒ of its associator cell with the image of its second
--               cell.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step26 where

open import Cayley.Foundations.Prelude
open import Cayley.LowLevels.Cells.Squares
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ ; l₂ ; l₃)
open import Cayley.Correctness.K5.Step03 using (compᵒ ; apᵒ)
open import Cayley.Correctness.K5.Step17 using (trQᴮ ; tm≡)
open import Cayley.Correctness.K5.Step22 using (compSq ; apJ≡ap)
open import Cayley.Correctness.K5.Step18 using (∙-runit)

-- tm≡ with a non-refl first equation, split.
tm≡-splitU : {A B : Set} (f : A → B) {x w : B} {u v : A} (P : x ≡ f u) (U : u ≡ v) {U' : u ≡ v} (eU : U ≡ U')
             (Q : f v ≡ w) → tm≡ f P U eU Q refl ≡ ap (λ r → (P ∙J apJ f r) ∙J Q) eU ∙ tm≡ f P U' refl Q refl
tm≡-splitU f P U refl Q = refl

-- G2 with the second cell's base apJ f U and the base change l₃.
G2R : {X₀ Y₀ : Set} (L : X₀ → Y₀) {b : Y₀} {Z₀ : Set} (f : Z₀ → X₀) {u₁ : X₀} {v₂ v₃ : Z₀}
      (q₁ : u₁ ≡ f v₂) (U : v₂ ≡ v₃)
      {X₁ Y₁ : L u₁ ≡ b} (p₁ : X₁ ≡ Y₁) {X₂ Y₂ : L (f v₂) ≡ b} (p₂ : X₂ ≡ Y₂) {X₃ Y₃ : L (f v₃) ≡ b} (p₃ : X₃ ≡ Y₃)
      (Q₁ : X₁ ≡ trJ (λ v → L v ≡ b) (symJ q₁) X₂) (Q₂ : X₂ ≡ trJ (λ v → L v ≡ b) (symJ (apJ f U)) X₃)
    → (trQᴮ {Â = λ v → L v ≡ b} {q₀ = q₁ ∙J apJ f U} p₁ p₃ (compᵒ (λ v → L v ≡ b) q₁ Q₁ (f v₃) (apJ f U) X₃ Q₂) ∙ʳ l₂ L (q₁ ∙J apJ f U) Y₃)
        ∙ ap (λ e → ap L e ∙ Y₃) (l₃ f q₁ U)
      ≡ pasteʳL {L = L} {b = b} {Z₁ = Y₁} {Z₂ = Y₂} {Z₃ = Y₃} {e₁ = q₁} {e₂ = ap f U}
                (trQᴮ {Â = λ v → L v ≡ b} {q₀ = q₁} p₁ p₂ Q₁ ∙ʳ l₂ L q₁ Y₂)
                ((trQᴮ {Â = λ v → L v ≡ b} {q₀ = apJ f U} p₂ p₃ Q₂ ∙ʳ l₂ L (apJ f U) Y₃) ∙ ap (λ e → ap L e ∙ Y₃) (apJ≡ap f U))
G2R L f q₁ refl refl refl refl Q₁ Q₂ =
  compSq L q₁ refl Q₁ Q₂ ∙ ap (λ S → pasteʳL {L = L} {e₁ = q₁} {e₂ = refl} (Q₁ ∙ʳ l₂ L q₁ _) S) (sym (∙-runit _))

-- A trQᴮ with the same conversion on both sides of a refl cell.
trQ-refl : {X₀ Y₀ : Set} (L : X₀ → Y₀) {b : Y₀} {u : X₀} {X Y : L u ≡ b} (π : X ≡ Y)
         → (trQᴮ {Â = λ v → L v ≡ b} {q₀ = refl} π π refl ∙ʳ l₂ L refl Y) ∙ refl ≡ refl
trQ-refl L refl = refl

-- The image of a cell under a translated function, with converted sides,
-- is natTL of the cell's converted square.
opaque
 unfolding apᵒ
 apSqConv : {X Y X₀ Y₀ : Set} (L₁ : X → Y) {b₁ : Y} (L₀ : X₀ → Y₀) {b₀ : Y₀} (c : X → X₀)
            (T₁ T₂ : (a : X) → L₁ a ≡ b₁ → L₀ (c a) ≡ b₀) (pT : (a : X) (r : L₁ a ≡ b₁) → T₁ a r ≡ T₂ a r)
            {x y : X} (q : x ≡ y) {X₁ Y₁ : L₁ x ≡ b₁} (px : X₁ ≡ Y₁) {X₂ Y₂ : L₁ y ≡ b₁} (py : X₂ ≡ Y₂)
            (Q : X₁ ≡ trJ (λ w → L₁ w ≡ b₁) (symJ q) X₂)
          → (trQᴮ {Â = λ w → L₀ w ≡ b₀} {q₀ = apJ c q} (ap (T₁ x) px ∙ pT x Y₁) (ap (T₁ y) py ∙ pT y Y₂)
                  (apᵒ (λ w → L₁ w ≡ b₁) (λ w → L₀ w ≡ b₀) c T₁ y q X₂ Q) ∙ʳ l₂ L₀ (apJ c q) (T₂ y Y₂))
              ∙ ap (λ e → ap L₀ e ∙ T₂ y Y₂) (apJ≡ap c q)
            ≡ natTL {L₁ = L₁} {b₁} {L₀} {b₀} c (λ {a} → T₂ a) (trQᴮ {Â = λ w → L₁ w ≡ b₁} {q₀ = q} px py Q ∙ʳ l₂ L₁ q Y₂)
 apSqConv L₁ L₀ c T₁ T₂ pT {x} refl {X₁} refl refl refl = trQ-refl L₀ (pT x X₁)

open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step11 using (module Clean)
import Cayley.LowLevels.Level1 as L1

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  -- The clean template with its last path refl (and its translation refl)
  -- is the composite of its associator cell with the image of its second.
  module CRR (α₀ : L1.Assoc Ob {H} m) (y₀ : Ob) (α : L1.Assoc Ob {H} m) (y : Ob) (ŷ : H y₀ y)
             (a : Ob) (â : H y₀ a) (b : Ob) (b̂ : H y₀ b) (c : Ob) (ĉ : H y₀ c)
             (wa : H y a) (ŵa : wa ⊙ ŷ ≡ â) (wb : H y b) (ŵb : wb ⊙ ŷ ≡ b̂)
             (s : H b c) (ŝl : s ⊙ b̂ ≡ ĉ) (t : H a b) (t̂l : t ⊙ â ≡ b̂) (t̂ : t ⊙ wa ≡ wb) where

    Sw' : (s ⊙ wb) ⊙ ŷ ≡ ĉ
    Sw' = (α₀ y b c s wb y₀ ŷ ∙J apJ (s ⊙_) ŵb) ∙J ŝl

    module C = Clean H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb (s ⊙ wb) Sw' s ŝl t t̂l refl t̂

    opaque
      unfolding compᵒ
      CVredR : (Â : C.STw ≡ trJ C.T̂c (symJ (α a b c s t y wa)) C.S-Tw)
               (t̂̂ : C.Tw ≡ trJ (λ z → z ⊙ ŷ ≡ b̂) (symJ t̂) ŵb)
             → C.CV Â t̂̂ refl
               ≡ compᵒ C.T̂c (α a b c s t y wa) Â (s ⊙ wb) (apJ (s ⊙_) t̂) C.Sw (apᵒ (λ z → z ⊙ ŷ ≡ b̂) C.T̂c (s ⊙_) C.F̂ wb t̂ ŵb t̂̂)
      CVredR Â t̂̂ = refl

    CVredR' : (Â : C.STw ≡ trJ C.T̂c (symJ (α a b c s t y wa)) C.S-Tw)
              (t̂̂ t̂̂' : C.Tw ≡ trJ (λ z → z ⊙ ŷ ≡ b̂) (symJ t̂) ŵb) → t̂̂ ≡ t̂̂'
            → C.CV Â t̂̂ refl
              ≡ compᵒ C.T̂c (α a b c s t y wa) Â (s ⊙ wb) (apJ (s ⊙_) t̂) C.Sw (apᵒ (λ z → z ⊙ ŷ ≡ b̂) C.T̂c (s ⊙_) C.F̂ wb t̂ ŵb t̂̂')
    CVredR' Â t̂̂ .t̂̂ refl = CVredR Â t̂̂
