{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The basic definitions of homotopy type theory used throughout: paths,
-- equivalences, function extensionality, univalence, contractible types,
-- propositions, fibres, and the type hProp of small propositions.
--
-- No standard library: everything here is vanilla Agda with --without-K.
-- The postulates of the whole development are in Cayley.Axioms:
--   * function extensionality, and univalence   (Axioms.Univalence)
--   * Lord's parametricity axiom                (Axioms.Parametricity)
--   * function extensionality for outer equality, in the two-level
--     modules only                              (Axioms.OuterFunext)
------------------------------------------------------------------------

module Cayley.Foundations.Prelude where

open import Cayley.Axioms.Basics public
open import Cayley.Axioms.Univalence public

------------------------------------------------------------------------
-- Function extensionality and univalence, in their usual forms

funext : {A : Set ℓ} {B : A → Set ℓ'} {f g : (x : A) → B x} → f ~ g → f ≡ g
funext = inv (happly , funext-isEquiv)

happly-funext : {A : Set ℓ} {B : A → Set ℓ'} {f g : (x : A) → B x}
                (H : f ~ g) → happly (funext H) ≡ H
happly-funext = inv-ε (happly , funext-isEquiv)

ua : {A B : Set ℓ} → A ≃ B → A ≡ B
ua = inv (idtoeqv , univalence)

ua-β : {A B : Set ℓ} (e : A ≃ B) → idtoeqv (ua e) ≡ e
ua-β = inv-ε (idtoeqv , univalence)

idtoeqv-tr : {A B : Set ℓ} (p : A ≡ B) (x : A) → fst (idtoeqv p) x ≡ tr id p x
idtoeqv-tr refl x = refl

-- Transport along ua computes to the equivalence (propositionally).
tr-ua : {A B : Set ℓ} (e : A ≃ B) (x : A) → tr id (ua e) x ≡ fst e x
tr-ua e x = sym (idtoeqv-tr (ua e) x) ∙ happly (ap fst (ua-β e)) x

------------------------------------------------------------------------
-- Contractible types, propositions, fibres

isContr : Set ℓ → Set ℓ
isContr A = Σ A (λ c → (x : A) → c ≡ x)

isProp : Set ℓ → Set ℓ
isProp A = (x y : A) → x ≡ y

isContr→isProp : {A : Set ℓ} → isContr A → isProp A
isContr→isProp (c , h) x y = sym (h x) ∙ h y

fib : {A : Set ℓ} {B : Set ℓ'} → (A → B) → B → Set (ℓ ⊔ ℓ')
fib {A = A} f y = Σ A (λ x → f x ≡ y)

-- Based path spaces are contractible.
singl-contr : {A : Set ℓ} (a : A) → isContr (Σ A (λ x → a ≡ x))
singl-contr a = (a , refl) , λ { (x , refl) → refl }

------------------------------------------------------------------------
-- The universe of propositions: this is the interval of the development.

hProp : Set₁
hProp = Σ Set isProp

⟨_⟩ : hProp → Set
⟨ p ⟩ = fst p

⊤-isProp : isProp ⊤
⊤-isProp _ _ = refl

⊥-isProp : isProp ⊥
⊥-isProp ()

⊤ₚ ⊥ₚ : hProp
⊤ₚ = ⊤ , ⊤-isProp
⊥ₚ = ⊥ , ⊥-isProp
