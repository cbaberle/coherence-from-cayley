{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The interpretation of the translated types of arrows and identity types,
-- and of the translated composite, computed at generic terms.
--
-- The interpretation of a translated cell cannot be compared with its normal
-- form by refl at a closed instance, even a small one: the conversion
-- checker re-evaluates the interpreted substitutions and conversion
-- derivations at every projection, without sharing.  At generic syntax
-- (variable terms, substitutions, and objects) the same unfolding is cheap,
-- because it stops at variables.  So the interpretation is computed here
-- clause by clause, at generic arguments:
--
--   * homT-β: the translated hom type at a point is u ⊙ w_a ≡ w_b, with
--     u read at its substituted objects (⟦ vhom p ⟧);
--   * IdT-β: the translated identity type at a path q is ŝ ≡ t̂
--     transported back along q (trJ, symJ: Evaluation.K4Template);
--   * compT-β: the translated composite is (α ∙ ap (s ⊙_) t̂) ∙ ŝ, up to
--     heterogeneous outer equality (_≅ᶠ_).
--
-- At a variable substitution p the coercions along object substitution
-- (Interp.oL) do not reduce.  They are removed by K for outer equality
-- (coe-irrᶠ), through _≅ᶠ_ and a congruence for the composite's
-- template (tmpl≅).
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.Generic where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Composition using (compT ; Tmpl)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ)

------------------------------------------------------------------------
-- Heterogeneous outer equality.

record _≅ᶠ_ {A B : Set} (x : A) (y : B) : SSet₁ where
  constructor hᶠ
  field
    tyᶠ : A ≡ᶠ B
    tmᶠ : coeᶠ tyᶠ x ≡ᶠ y

coe≅ᶠ : {A B : Set} (P : A ≡ᶠ B) (x : A) → coeᶠ P x ≅ᶠ x
coe≅ᶠ reflᶠ x = hᶠ reflᶠ reflᶠ

≡→≅ᶠ : {A : Set} {x y : A} → x ≡ᶠ y → x ≅ᶠ y
≡→≅ᶠ reflᶠ = hᶠ reflᶠ reflᶠ

-- By K.
≅→≡ᶠ : {A : Set} {x y : A} → x ≅ᶠ y → x ≡ᶠ y
≅→≡ᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ

≅ᶠ-sym : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → y ≅ᶠ x
≅ᶠ-sym (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

≅ᶠ-tr : {A B C : Set} {x : A} {y : B} {z : C} → x ≅ᶠ y → y ≅ᶠ z → x ≅ᶠ z
≅ᶠ-tr {x = x} (hᶠ P e) (hᶠ Q e') = hᶠ (trᶠ P Q) (trᶠ (symᶠ (coe-trᶠ P Q x)) (trᶠ (apᶠ (coeᶠ Q) e) e'))

------------------------------------------------------------------------
-- Syntactic equality of terms, heterogeneous in their types.  A lemma
-- about the interpretation of a term x with x ≅ᵗ c (c built by a generic
-- constructor) finds c's arguments by unification, keeps the caller's
-- spelling of x's type, and states its result at ⟦ x ⟧, which stays
-- neutral when compared with another module's statement.

data _≅ᵗ_ {X : Con} {U : Ty X} (x : Tm X U) : {U' : Ty X} → Tm X U' → SSet where
  reflᵗ : x ≅ᵗ x

≡→≅ᵗ : {X : Con} {U : Ty X} {x y : Tm X U} → x ≡ˢ y → x ≅ᵗ y
≡→≅ᵗ reflˢ = reflᵗ

------------------------------------------------------------------------

module Ev {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m

  infixr 8 _⊙_
  _⊙_ : {a b c : Ob} → H b c → H a b → H a c
  _⊙_ {a} {b} {c} g f = m a b c g f

  -- The translated hom type.
  opaque
    unfolding lazyᶠ
    homT-β : {Γ X : Con} {a b : Obj Γ} (p : Sub X Γ) (y : Obj X)
             (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (u : Tm X (hom a b [ p ]T)) (γ : ⟦ X ⟧C)
           → ⟦ homT p y wa wb [ ⟨ u ⟩ ]T ⟧T γ ≡ᶠ (⟦ vhom p ⟧t (γ , ⟦ u ⟧t γ) ⊙ ⟦ wa ⟧t γ ≡ ⟦ wb ⟧t γ)
    homT-β p y wa wb u γ = reflᶠ

  -- The translated identity type.
  opaque
    unfolding IdTr.IdT lazyᶠ
    IdT-β : {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
            (γ : ⟦ X ⟧C) (q : ⟦ s ⟧t γ ≡ ⟦ t ⟧t γ)
          → ⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ , q) ≡ᶠ (⟦ ŝ ⟧t γ ≡ trJ (λ z → ⟦ T ⟧T (γ , z)) (symJ q) (⟦ t̂ ⟧t γ))
    IdT-β T s t ŝ t̂ γ q = reflᶠ

  -- The translated composite, with the coercions of its instance.
  opaque
    unfolding compT Tmpl assocApp lazyᶠ
    compT-raw : {Γ X : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
       (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
       (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T)) (γ : ⟦ X ⟧C)
     → ⟦ compT s t p y bs wa wb wc ŝ t̂ ⟧t γ
       ≅ᶠ ((snd (fst (⟦ bs ⟧S γ)) (⟦ a [ p ]o ⟧o γ) (⟦ b [ p ]o ⟧o γ) (⟦ c [ p ]o ⟧o γ)
              (coeᶠ (hap ⟦ hom[] {a = b} {b = c} {σ = p} ⟧≈ γ) (⟦ s ⟧t (⟦ p ⟧S γ)))
              (coeᶠ (hap ⟦ hom[] {a = a} {b = b} {σ = p} ⟧≈ γ) (⟦ t ⟧t (⟦ p ⟧S γ)))
              (⟦ y ⟧o γ) (⟦ wa ⟧t γ)
           ∙J apJ (coeᶠ (hap ⟦ hom[] {a = b} {b = c} {σ = p} ⟧≈ γ) (⟦ s ⟧t (⟦ p ⟧S γ)) ⊙_)
                  (coeᶠ (hap ⟦ homAtG p y wa wb (t [ p ]t) ⟧≈ γ) (⟦ t̂ ⟧t γ)))
          ∙J coeᶠ (hap ⟦ homAtG p y wb wc (s [ p ]t) ⟧≈ γ) (⟦ ŝ ⟧t γ))
    compT-raw s t p y bs wa wb wc ŝ t̂ γ = coe≅ᶠ _ _

  -- The composite's template respects heterogeneous equality of its
  -- arguments.
  tmpl≅ : (α : ⟦ Assocᴸ ⟧T tt) (Y A B C : Ob) (WA : H Y A) (WB : H Y B) (WC : H Y C)
          {S S' : H B C} {T T' : H A B} (eS : S ≡ᶠ S') (eT : T ≡ᶠ T')
          {T̂ : T ⊙ WA ≡ WB} {T̂' : T' ⊙ WA ≡ WB} {Ŝ : S ⊙ WB ≡ WC} {Ŝ' : S' ⊙ WB ≡ WC}
        → T̂ ≅ᶠ T̂' → Ŝ ≅ᶠ Ŝ'
        → ((α A B C S T Y WA ∙J apJ (S ⊙_) T̂) ∙J Ŝ) ≅ᶠ ((α A B C S' T' Y WA ∙J apJ (S' ⊙_) T̂') ∙J Ŝ')
  tmpl≅ α Y A B C WA WB WC reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- The translated composite: (α ∙ ap (s ⊙_) t̂) ∙ ŝ, with s and t read at
  -- their substituted objects, and ŝ, t̂ as they are.
  compT-β : {Γ X : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
       (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
       (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T)) (γ : ⟦ X ⟧C)
     → ⟦ compT s t p y bs wa wb wc ŝ t̂ ⟧t γ
       ≅ᶠ ((snd (fst (⟦ bs ⟧S γ)) (⟦ a [ p ]o ⟧o γ) (⟦ b [ p ]o ⟧o γ) (⟦ c [ p ]o ⟧o γ)
              (⟦ vhom p ⟧t (γ , ⟦ s ⟧t (⟦ p ⟧S γ))) (⟦ vhom p ⟧t (γ , ⟦ t ⟧t (⟦ p ⟧S γ)))
              (⟦ y ⟧o γ) (⟦ wa ⟧t γ)
           ∙J apJ (⟦ vhom p ⟧t (γ , ⟦ s ⟧t (⟦ p ⟧S γ)) ⊙_) (⟦ t̂ ⟧t γ))
          ∙J ⟦ ŝ ⟧t γ)
  compT-β {a = a} {b} {c} s t p y bs wa wb wc ŝ t̂ γ =
    ≅ᶠ-tr (compT-raw s t p y bs wa wb wc ŝ t̂ γ)
          (tmpl≅ (snd (fst (⟦ bs ⟧S γ))) (⟦ y ⟧o γ) (⟦ a [ p ]o ⟧o γ) (⟦ b [ p ]o ⟧o γ) (⟦ c [ p ]o ⟧o γ)
                 (⟦ wa ⟧t γ) (⟦ wb ⟧t γ) (⟦ wc ⟧t γ)
                 (coe-irrᶠ (hap ⟦ hom[] {a = b} {b = c} {σ = p} ⟧≈ γ) _ (⟦ s ⟧t (⟦ p ⟧S γ)))
                 (coe-irrᶠ (hap ⟦ hom[] {a = a} {b = b} {σ = p} ⟧≈ γ) _ (⟦ t ⟧t (⟦ p ⟧S γ)))
                 (coe≅ᶠ (hap ⟦ homAtG p y wa wb (t [ p ]t) ⟧≈ γ) (⟦ t̂ ⟧t γ))
                 (coe≅ᶠ (hap ⟦ homAtG p y wb wc (s [ p ]t) ⟧≈ γ) (⟦ ŝ ⟧t γ)))
