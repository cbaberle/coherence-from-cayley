{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The definitions needed to state the postulates: basic types, paths,
-- equivalences, and the maps that function extensionality and univalence
-- assert to be equivalences.
--
-- Foundations.Prelude re-exports everything here; other modules should
-- import that.
------------------------------------------------------------------------

module Cayley.Axioms.Basics where

open import Agda.Primitive public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Unit public
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

variable
  ℓ ℓ' ℓ'' ℓ''' : Level

infixr 2 _×_
infixr 30 _∙_
infixr 9 _∘_
infix  4 _~_ _≃_

------------------------------------------------------------------------
-- Basic types

data ⊥ : Set where

⊥-elim : {A : Set ℓ} → ⊥ → A
⊥-elim ()

record ⊤₁ : Set₁ where
  constructor tt₁

record ⊤₂ : Set₂ where
  constructor tt₂

-- Lifting a small type to Set₁.
record Lift₁ (A : Set) : Set₁ where
  constructor lift
  field lower : A
open Lift₁ public

_×_ : Set ℓ → Set ℓ' → Set (ℓ ⊔ ℓ')
A × B = Σ A (λ _ → B)

id : {A : Set ℓ} → A → A
id x = x

_∘_ : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} → (B → C) → (A → B) → A → C
(g ∘ f) x = g (f x)

------------------------------------------------------------------------
-- Paths

sym : {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

_∙_ : {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

ap : {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl

tr : {A : Set ℓ} (P : A → Set ℓ') {x y : A} → x ≡ y → P x → P y
tr P refl u = u

apd : {A : Set ℓ} {P : A → Set ℓ'} (f : (x : A) → P x) {x y : A}
      (p : x ≡ y) → tr P p (f x) ≡ f y
apd f refl = refl

∙-unitʳ : {A : Set ℓ} {x y : A} (p : x ≡ y) → p ∙ refl ≡ p
∙-unitʳ refl = refl

∙-invˡ : {A : Set ℓ} {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
∙-invˡ refl = refl

-- Transport in a Σ-family, first component.
tr-fst : {A : Set ℓ} {B : A → Set ℓ'} {C : (a : A) → B a → Set ℓ''}
         {x y : A} (p : x ≡ y) (u : Σ (B x) (C x))
       → fst (tr (λ a → Σ (B a) (C a)) p u) ≡ tr B p (fst u)
tr-fst refl u = refl

-- Transport commutes with a fibrewise map.
tr-nat : {A : Set ℓ} (P : A → Set ℓ') (Q : A → Set ℓ'')
         (π : {a : A} → P a → Q a) {x y : A} (p : x ≡ y) (u : P x)
       → tr Q p (π u) ≡ π (tr P p u)
tr-nat P Q π refl u = refl

-- Transport in a constant family.
tr-const : {A : Set ℓ} {B : Set ℓ'} {x y : A} (p : x ≡ y) (b : B)
         → tr (λ _ → B) p b ≡ b
tr-const refl b = refl

-- Two-sided transport.
tr₂ : {A : Set ℓ} {B : Set ℓ'} (P : A → B → Set ℓ'')
      {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → P a b → P a' b'
tr₂ P refl refl u = u

-- Paths in Σ-types.
Σ-path : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B}
         (p : fst u ≡ fst v) → tr B p (snd u) ≡ snd v → u ≡ v
Σ-path {u = a , b} {v = .a , .b} refl refl = refl

×-path : {A : Set ℓ} {B : Set ℓ'} {u v : A × B}
       → fst u ≡ fst v → snd u ≡ snd v → u ≡ v
×-path {u = a , b} {v = .a , .b} refl refl = refl

------------------------------------------------------------------------
-- Homotopies and equivalences (bi-invertible maps)

_~_ : {A : Set ℓ} {B : A → Set ℓ'} (f g : (x : A) → B x) → Set (ℓ ⊔ ℓ')
f ~ g = ∀ x → f x ≡ g x

happly : {A : Set ℓ} {B : A → Set ℓ'} {f g : (x : A) → B x} → f ≡ g → f ~ g
happly refl x = refl

isEquiv : {A : Set ℓ} {B : Set ℓ'} → (A → B) → Set (ℓ ⊔ ℓ')
isEquiv {A = A} {B} f =
  Σ (B → A) (λ g → g ∘ f ~ id) × Σ (B → A) (λ h → f ∘ h ~ id)

_≃_ : Set ℓ → Set ℓ' → Set (ℓ ⊔ ℓ')
A ≃ B = Σ (A → B) isEquiv

qinv→isEquiv : {A : Set ℓ} {B : Set ℓ'} {f : A → B} (g : B → A)
             → g ∘ f ~ id → f ∘ g ~ id → isEquiv f
qinv→isEquiv g η ε = (g , η) , (g , ε)

-- A two-sided inverse, extracted from bi-invertibility.
module _ {A : Set ℓ} {B : Set ℓ'} (e : A ≃ B) where
  private
    f = fst e
    g = fst (fst (snd e))
    η = snd (fst (snd e))
    h = fst (snd (snd e))
    ε = snd (snd (snd e))

  inv : B → A
  inv = g

  inv-η : inv ∘ f ~ id
  inv-η = η

  inv-ε : f ∘ inv ~ id
  inv-ε y = ap (f ∘ g) (sym (ε y)) ∙ ap f (η (h y)) ∙ ε y

≃-refl : {A : Set ℓ} → A ≃ A
≃-refl = id , qinv→isEquiv id (λ _ → refl) (λ _ → refl)

≃-sym : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → B ≃ A
≃-sym e = inv e , qinv→isEquiv (fst e) (inv-ε e) (inv-η e)

_●_ : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} → A ≃ B → B ≃ C → A ≃ C
e ● e' = fst e' ∘ fst e
       , qinv→isEquiv (inv e ∘ inv e')
           (λ x → ap (inv e) (inv-η e' (fst e x)) ∙ inv-η e x)
           (λ z → ap (fst e') (inv-ε e (inv e' z)) ∙ inv-ε e' z)
infixr 5 _●_

------------------------------------------------------------------------
-- From paths between types to equivalences

idtoeqv : {A B : Set ℓ} → A ≡ B → A ≃ B
idtoeqv refl = ≃-refl
