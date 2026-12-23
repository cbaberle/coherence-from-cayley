{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Being a proposition and being contractible are propositions, and logically
-- equivalent propositions are equal.
--
-- These are the facts needed to use hProp as an interval: propositional
-- extensionality, binary meets, and the map that sends a type to the
-- proposition that it is contractible.
------------------------------------------------------------------------

module Cayley.Foundations.Propositions where

open import Cayley.Foundations.Prelude

tr-path-right : {A : Set ℓ} {x y z : A} (p : y ≡ z) (r : x ≡ y)
              → tr (λ w → x ≡ w) p r ≡ r ∙ p
tr-path-right refl refl = refl

-- Every proposition is a set.
isProp→isSet : {A : Set ℓ} → isProp A → {x y : A} (p q : x ≡ y) → p ≡ q
isProp→isSet {A = A} h {x} {y} p q = lemma p ∙ sym (lemma q)
  where
    k : (w : A) → x ≡ w
    k w = h x w

    cancel : {a b c : A} (r : a ≡ b) (s : b ≡ c) (t : a ≡ c)
           → r ∙ s ≡ t → s ≡ sym r ∙ t
    cancel refl s t e = e

    lemma : (p : x ≡ y) → p ≡ sym (k x) ∙ k y
    lemma p = cancel (k x) p (k y) (sym (tr-path-right p (k x)) ∙ apd k p)

isProp-isProp : {A : Set ℓ} → isProp (isProp A)
isProp-isProp f g = funext (λ x → funext (λ y → isProp→isSet f (f x y) (g x y)))

isContr-isProp : {A : Set ℓ} → isProp (isContr A)
isContr-isProp {A = A} (c , h) (c' , h') = Σ-path (h c') (funext λ x → isProp→isSet pr _ _)
  where
    pr : isProp A
    pr = isContr→isProp (c , h)

isProp-Π : {A : Set ℓ} {B : A → Set ℓ'} → ((x : A) → isProp (B x)) → isProp ((x : A) → B x)
isProp-Π h f g = funext (λ x → h x (f x) (g x))

-- An inhabited proposition is contractible.
inhab-prop→contr : {A : Set ℓ} → isProp A → A → isContr A
inhab-prop→contr h a = a , h a

-- Logically equivalent propositions are equivalent.
prop-≃ : {A : Set ℓ} {B : Set ℓ'} → isProp A → isProp B → (A → B) → (B → A) → A ≃ B
prop-≃ hA hB f g = f , qinv→isEquiv g (λ a → hA _ _) (λ b → hB _ _)

-- Propositional extensionality for hProp, from univalence.
propext : {P Q : hProp} → (⟨ P ⟩ → ⟨ Q ⟩) → (⟨ Q ⟩ → ⟨ P ⟩) → P ≡ Q
propext {P} {Q} f g = Σ-path (ua (prop-≃ (snd P) (snd Q) f g)) (isProp-isProp _ _)

-- Every type determines a proposition: being contractible.
contrₚ : Set → hProp
contrₚ X = isContr X , isContr-isProp

-- On propositions, contrₚ is the identity (up to propext).
contrₚ-on-prop : (p : hProp) → contrₚ ⟨ p ⟩ ≡ p
contrₚ-on-prop p = propext (λ c → fst c) (inhab-prop→contr (snd p))

-- Path types in a contractible type are contractible.
isContr-path : {A : Set ℓ} → isContr A → (x y : A) → isContr (x ≡ y)
isContr-path c x y = isContr→isProp c x y , λ q → isProp→isSet (isContr→isProp c) _ q

-- Paths in the unit type (of level 1) are all equal.
⊤₁-path : {x y : ⊤₁} (p : x ≡ y) → p ≡ refl
⊤₁-path refl = refl

⊤₁-path-prop : {x y : ⊤₁} → isProp (x ≡ y)
⊤₁-path-prop p q = ⊤₁-path p ∙ sym (⊤₁-path q)

-- Binary meets of propositions.
_∧ₚ_ : hProp → hProp → hProp
p ∧ₚ q = (⟨ p ⟩ × ⟨ q ⟩) , λ { (a , b) (a' , b') → ×-path (snd p a a') (snd q b b') }
