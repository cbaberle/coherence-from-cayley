{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Generic lemmas: restricting hom data along a family of equivalences of
-- structures is an equivalence, and products over based path spaces
-- contract.
--
--   * restrictE: restriction of hom data along a family of equivalences
--     of structures e : {G} → S G ≃ S' G is an equivalence,
--     Hom S F s t ≃ Hom S' F (e s) (e t), with forward map restrict
--     (Instances.FamilyHomsLevel2.resE is the case of level 1).  It is
--     postcomposition of sections, with the ends moved by tr-nat.
--   * ΠJ: Π over a based path space is the value at refl (forward map:
--     evaluation at refl; inverse: path induction).  Π over objects with
--     object paths is ΠoJ.  These contract the relational letters.
--   * mulSC: the composition of a coherent sequence of structures is
--     its level-0 composition, at every level.
--   * h-levels: isSet, and moving isSet and isProp along outer
--     equalities of type families.
------------------------------------------------------------------------

module Cayley.Comparison.CayleySide.RestrictionLemmas where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_ ; reflᶠ)
import Cayley.Recursion.Structures as Rec

------------------------------------------------------------------------
-- h-levels.

isSet : Set ℓ → Set ℓ
isSet A = (x y : A) → isProp (x ≡ y)

prop→set : {A : Set ℓ} → isProp A → isSet A
prop→set h x y p q = isProp→isSet h p q

-- Moving an h-level along an outer equality of families.
setᶠ : {X : Set} {F F' : X → Set} → F ≡ᶠ F' → ((x : X) → isSet (F x)) → (x : X) → isSet (F' x)
setᶠ reflᶠ h = h

propᶠ : {X : Set} {F F' : X → Set} → F ≡ᶠ F' → ((x : X) → isProp (F x)) → (x : X) → isProp (F' x)
propᶠ reflᶠ h = h

Π-isProp : {A : Set ℓ} {B : A → Set ℓ'} → ((x : A) → isProp (B x)) → isProp ((x : A) → B x)
Π-isProp h f g = funext (λ x → h x (f x) (g x))

Σ-isProp' : {A : Set ℓ} {B : A → Set ℓ'} → isProp A → ((a : A) → isProp (B a)) → isProp (Σ A B)
Σ-isProp' hA hB (a , b) (a' , b') = Σ-path (hA a a') (hB a' _ b')

------------------------------------------------------------------------
-- Π over a based path space.

elimJ : {A : Set} {a : A} (R : (b : A) → a ≡ b → Set) → R a refl → (b : A) (r : a ≡ b) → R b r
elimJ R d b refl = d

ΠJ : {A : Set} {a : A} (R : (b : A) → a ≡ b → Set) → ((b : A) (r : a ≡ b) → R b r) ≃ R a refl
ΠJ {A} {a} R = (λ f → f a refl) , qinv→isEquiv (elimJ R) (λ f → funext (λ b → funext (λ r → η f b r))) (λ d → refl)
  where
    η : (f : (b : A) (r : a ≡ b) → R b r) (b : A) (r : a ≡ b) → elimJ R (f a refl) b r ≡ f b r
    η f b refl = refl

-- Π over pairs of objects with a path between them.
ΠoJ : {O : Set} (R : (o₁ o₂ : O) → o₁ ≡ o₂ → Set)
    → ((o₁ o₂ : O) (p : o₁ ≡ o₂) → R o₁ o₂ p) ≃ ((o : O) → R o o refl)
ΠoJ R = Π-fib (λ o₁ → ΠJ (R o₁))

------------------------------------------------------------------------
-- Restriction along a family of equivalences of structures.

-- Precomposition with a path, with forward map p ∙_ on the nose.
pre∙' : {A : Set ℓ} {x y z : A} (p : x ≡ y) → (y ≡ z) ≃ (x ≡ z)
pre∙' p = (λ q → p ∙ q) , qinv→isEquiv (λ q → sym p ∙ q) (λ q → l p q) (λ q → r p q)
  where
    l : {x y z : _} (p : x ≡ y) (q : y ≡ z) → sym p ∙ (p ∙ q) ≡ q
    l refl q = refl
    r : {x y z : _} (p : x ≡ y) (q : x ≡ z) → p ∙ (sym p ∙ q) ≡ q
    r refl q = refl

module _ (Ob : Set) where

  open Rec Ob using (Graph ; GMap ; Hom ; restrict ; GIG ; GIG-⊤ ; GIG-⊥)

  module _ {S S' : Graph → Set₁} (e : {G : Graph} → S G ≃ S' G) {H K : Graph} {F : GMap H K}
           {s : S H} {t : S K} where

    private
      π : {G : Graph} → S G → S' G
      π {G} = fst (e {G})

      E1 : Hom S F s t
         ≃ Σ ((p : hProp) → S (GIG F p))
             (λ σ → (tr S' (GIG-⊤ F) (π (σ ⊤ₚ)) ≡ π s) × (tr S' (GIG-⊥ F) (π (σ ⊥ₚ)) ≡ π t))
      E1 = Σ-fib (λ σ → ×-equiv (apE e ● pre∙' (tr-nat S S' π (GIG-⊤ F) (σ ⊤ₚ)))
                                (apE e ● pre∙' (tr-nat S S' π (GIG-⊥ F) (σ ⊥ₚ))))

      E2 : Σ ((p : hProp) → S (GIG F p))
             (λ σ → (tr S' (GIG-⊤ F) (π (σ ⊤ₚ)) ≡ π s) × (tr S' (GIG-⊥ F) (π (σ ⊥ₚ)) ≡ π t))
         ≃ Hom S' F (π s) (π t)
      E2 = Σ-base (Π-fib (λ p → e {GIG F p}))
                  (λ σ' → (tr S' (GIG-⊤ F) (σ' ⊤ₚ) ≡ π s) × (tr S' (GIG-⊥ F) (σ' ⊥ₚ) ≡ π t))

    -- Restriction along e is an equivalence.
    restrictE : Hom S F s t ≃ Hom S' F (π s) (π t)
    restrictE = restrict {S = S} {S' = S'} (λ {G} → π {G}) {F = F} {s = s} {t = t} , snd (E1 ● E2)

  ----------------------------------------------------------------------
  -- The composition of a coherent sequence of structures.

  open Rec Ob using (SC ; S ; Stage∞ ; mul)

  mulSC : {G : Graph} (s : SC G) (n : ℕ) → mul (Stage∞ n) (fst s n) ≡ lower (fst s 0)
  mulSC s zero    = refl
  mulSC s (suc n) = ap (mul (Stage∞ n)) (snd s n) ∙ mulSC s n
