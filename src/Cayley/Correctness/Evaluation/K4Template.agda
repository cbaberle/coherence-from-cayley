{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The pentagon with its composites and transports written by J, as the
-- interpretation of the tower's K₄ produces them, is equivalent to the K₄
-- computed directly in LowLevels.Cells.
--
-- In any graph with a composition, the interpretation of the tower's K₄ at
-- an associator α computes to K4N α: the pentagon with the translated
-- composites as J-compositions (nested to the left, so that at canonical
-- lifts the composite is α ∙ ŝ) and its right side in transport form, the
-- J-transport of t̂ along the inverse of α(g,f,h).  That step is not checked
-- here by refl, because the conversion check exhausts the memory;
-- Correctness.K5.K4 proves it from generic lemmas.
--
-- What is proved here is K4N α ≃ Cells.K4K5K6.Cells.K₄ m α (K4N≃), and the
-- interpretation of the composite template at a generic point of its
-- universal context, by refl (Tmpl-β).  The two forms of K₄ are the same
-- pentagon up to three path inductions (l₁, l₃: J's composition and ap
-- against ∙ʳ and ap; l₂: transport form against the square SqL, ap … ∙) and
-- the order of the binders.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.K4Template where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.LowLevels.Cells.Squares using (_∙ʳ_)
import Cayley.LowLevels.Cells.K4K5K6 as M6
open import Cayley.Correctness.Syntax.Base using (Jstd ; lazyᶠ ; module Interp ; module Check)
open import Cayley.Correctness.Translation.Composition using (Tmpl)
open import Cayley.Correctness.Syntax.Conversions using (assocApp)

------------------------------------------------------------------------
-- Composition, application, symmetry and transport by J, as the
-- interpretation produces them.

_∙J_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙J_ {x = x} p q = Jstd (λ w r → x ≡ w) p q

apJ : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
apJ f {x} q = Jstd (λ w r → f x ≡ f w) refl q

symJ : {A : Set} {x y : A} → x ≡ y → y ≡ x
symJ {x = x} q = Jstd (λ w r → w ≡ x) refl q

trJ : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
trJ P q d = Jstd (λ w r → P w) d q

-- Against the pattern-matching operations.
l₁ : {A : Set} {x y z : A} (P : x ≡ y) (Q : y ≡ z) → P ∙J Q ≡ P ∙ʳ Q
l₁ P refl = refl

l₂ : {A B : Set} (L : A → B) {u u' : A} {T : B} (R : u ≡ u') (X : L u' ≡ T)
   → trJ (λ w → L w ≡ T) (symJ R) X ≡ ap L R ∙ X
l₂ L refl X = refl

l₃ : {A B : Set} (f : A → B) {x : B} {u v : A} (S : x ≡ f u) (U : u ≡ v) → S ∙J apJ f U ≡ S ∙ʳ ap f U
l₃ f S refl = refl

≡E : {A : Set} {x x' y y' : A} → x ≡ x' → y ≡ y' → (x ≡ y) ≃ (x' ≡ y')
≡E refl refl = ≃-refl

------------------------------------------------------------------------

module K4Cmp {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m

  infixr 8 _·_
  _·_ : {a b c : Ob} → H b c → H a b → H a c
  _·_ {a} {b} {c} g f = m a b c g f

  opaque
    unfolding lazyᶠ Tmpl assocApp
    -- The composite template, interpreted at a generic point of its
    -- universal context: (α ∙ ap (s ·) t̂) ∙ ŝ, Cells.K4K5K6's V clause in J-form.
    Tmpl-β : (α : ⟦ Check.Assocᴸ ⟧T tt) (y a b c : Ob) (wa : H y a) (wb : H y b) (wc : H y c) (s : H b c) (t : H a b)
             (ŝ : s · wb ≡ wc) (t̂ : t · wa ≡ wb)
           → ⟦ Tmpl ⟧t ((((((((((((tt , α) , y) , a) , b) , c) , wa) , wb) , wc) , s) , t) , ŝ) , t̂)
             ≡ (α a b c s t y wa ∙J apJ (s ·_) t̂) ∙J ŝ
    Tmpl-β α y a b c wa wb wc s t ŝ t̂ = refl

    -- The normal form of the interpretation of K₄.
    K4N : ⟦ Check.Assocᴸ ⟧T tt → Set
    K4N α = (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x)
          → α x a c (g · f) h z k ∙J α a b c g f z (h · k)
            ≡ trJ (λ w → w · k ≡ g · (f · (h · k))) (symJ (α a b c g f x h))
                  (α x b c g (f · h) z k ∙J apJ (g ·_) (α x a b f h z k))

    -- Cells.K4K5K6's K₄, with the binders in the syntax's order.
    K4M : ⟦ Check.Assocᴸ ⟧T tt → Set
    K4M α = (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x)
          → α x a c (g · f) h z k ∙ʳ α a b c g f z (h · k)
            ≡ ap (_· k) (α a b c g f x h) ∙ (α x b c g (f · h) z k ∙ʳ ap (g ·_) (α x a b f h z k))

    pointwise : (α : ⟦ Check.Assocᴸ ⟧T tt) → K4N α ≃ K4M α
    pointwise α =
      Π-fib λ a → Π-fib λ b → Π-fib λ c → Π-fib λ g → Π-fib λ f → Π-fib λ x → Π-fib λ h → Π-fib λ z → Π-fib λ k →
        ≡E (l₁ (α x a c (g · f) h z k) (α a b c g f z (h · k)))
           (l₂ (_· k) (α a b c g f x h) (α x b c g (f · h) z k ∙J apJ (g ·_) (α x a b f h z k))
            ∙ ap (ap (_· k) (α a b c g f x h) ∙_) (l₃ (_·_ {z} g) (α x b c g (f · h) z k) (α x a b f h z k)))

    reorder : (α : ⟦ Check.Assocᴸ ⟧T tt) → K4M α ≃ M6.Cells.K₄ Ob m α
    reorder α = (λ F {a} {b} {d} {x} {z} g f h k → F a b d g f x h z k)
              , qinv→isEquiv (λ G a b c g f x h z k → G {a} {b} {c} {x} {z} g f h k) (λ _ → refl) (λ _ → refl)

    K4N≃ : (α : ⟦ Check.Assocᴸ ⟧T tt) → K4N α ≃ M6.Cells.K₄ Ob m α
    K4N≃ α = pointwise α ● reorder α
