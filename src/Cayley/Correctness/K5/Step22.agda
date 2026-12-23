{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The square of a composite of paths over paths is the pasting of their
-- squares.
--
-- At K₅'s canonical point the two twice-translated composites are the
-- explicit template (CV in K5.Step11) with the translated associator at
-- lifts in its first slot: the left one a composite of two translated
-- associators, the right one a translated associator composed with the image
-- of a second under g ·.  Their squares are the hemispheres CL₄ and pasteʳL
-- Ŝ4 Ŝ5 of Cells.K4K5K6 once each translated associator's square is Cα (extU
-- in K5.Step17).  The generic part:
--
--   compSq        the square of a composite of paths over paths
--                 (compᵒ) is the pasting (pasteʳL) of their squares;
--   trH-happly, happly³-funext
--                 trHᴮ of K5.Step17 along a family equation built by
--                 funext is transport along its value at the point.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step22 where

open import Cayley.Foundations.Prelude
open import Cayley.LowLevels.Cells.Squares
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ ; l₁ ; l₂)
open import Cayley.Correctness.K5.Step03 using (compᵒ ; apᵒ)

-- The square of a path over a path.
sqOf : {A B : Set} (L : A → B) {W : B} {u v : A} (q : u ≡ v) {X : L u ≡ W} {Y : L v ≡ W}
     → X ≡ trJ (λ w → L w ≡ W) (symJ q) Y → SqL L X Y q
sqOf L q {Y = Y} Q = Q ∙ʳ l₂ L q Y

apJ≡ap : {A B : Set} (f : A → B) {x y : A} (q : x ≡ y) → apJ f q ≡ ap f q
apJ≡ap f refl = refl

opaque
  unfolding compᵒ apᵒ

  -- The composite of two paths over paths is the pasting of their squares.
  compSq : {A B : Set} (L : A → B) {W : B} {u₁ u₂ u₃ : A} (q₁ : u₁ ≡ u₂) (q₂ : u₂ ≡ u₃)
           {X₁ : L u₁ ≡ W} {X₂ : L u₂ ≡ W} {X₃ : L u₃ ≡ W}
           (Q₁ : X₁ ≡ trJ (λ w → L w ≡ W) (symJ q₁) X₂) (Q₂ : X₂ ≡ trJ (λ w → L w ≡ W) (symJ q₂) X₃)
         → sqOf L (q₁ ∙J q₂) (compᵒ (λ w → L w ≡ W) q₁ Q₁ u₃ q₂ X₃ Q₂) ∙ ap (λ e → ap L e ∙ X₃) (l₁ q₁ q₂)
           ≡ pasteʳL {L = L} {b = W} {Z₁ = X₁} {Z₂ = X₂} {Z₃ = X₃} {e₁ = q₁} {e₂ = q₂} (sqOf L q₁ Q₁) (sqOf L q₂ Q₂)
  compSq L refl refl refl refl = refl

open import Cayley.Correctness.K5.Step17 using (trHᴮ)

-- trHᴮ along any family equation is transport along its value at the point.
trH-happly : {A₀ : Set} {Â Pδ : A₀ → Set} {P̂ P̂' : (z : A₀) → Â z → Pδ z → Set} (hP : P̂ ≡ P̂')
             {s : A₀} {ŝ ŝ' : Â s} {p p' : Pδ s} (pŝ : ŝ ≡ ŝ') (pp : p ≡ p') (X : P̂ s ŝ p)
           → trHᴮ {P̂ = P̂} {P̂'} hP pŝ pp X ≡ tr (λ A → A) (happly (happly (happly hP s) ŝ') p') (trHᴮ {P̂ = P̂} {P̂} refl pŝ pp X)
trH-happly refl refl refl X = refl

-- … and along a family equation built by funext, transport along its
-- pointwise value.
happly³-funext : {A₀ : Set} {Â Pδ : A₀ → Set} {P̂ P̂' : (z : A₀) → Â z → Pδ z → Set}
                 (e : (z : A₀) (ẑ : Â z) (p : Pδ z) → P̂ z ẑ p ≡ P̂' z ẑ p) (s : A₀) (ŝ : Â s) (p : Pδ s)
               → happly (happly (happly (funext λ z → funext λ ẑ → funext λ p → e z ẑ p) s) ŝ) p ≡ e s ŝ p
happly³-funext e s ŝ p =
  ap (λ F → happly (happly F ŝ) p) (happly (happly-funext (λ z → funext λ ẑ → funext λ p → e z ẑ p)) s)
  ∙ ap (λ F → happly F p) (happly (happly-funext (λ ẑ → funext λ p → e s ẑ p)) ŝ)
  ∙ happly (happly-funext (λ p → e s ŝ p)) p
