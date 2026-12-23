{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The category Δ₊ᵒᵖ carries exactly one ∞-semicategory structure over its
-- composition, so the type SST∞ of semi-simplicial types is defined without
-- further assumptions.
--
-- The hom-types of Δ₊ᵒᵖ are sets (strictly monotone maps between finite
-- ordinals), and its composition is associative.  By
-- Instances.SetValuedGraphs, its composition therefore extends to an
-- ∞-semicategory structure, and uniquely so (δΔ, δΔ-unique).  Instantiating
-- Instances.SemiSimplicialTypes at δΔ gives the type SST∞ of semi-simplicial
-- types, which does not depend on a choice of structure.
------------------------------------------------------------------------

module Cayley.Instances.SimplexStructure where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Instances.SemiSimplicialTypes
import Cayley.Recursion.Structures ℕ as R
open import Cayley.LowLevels.Level1 ℕ using (Assoc)
open import Cayley.Instances.SetValuedGraphs ℕ
  using (isSet ; isSetG ; prop→set ; Σ-isSet ; Π-isSet ; ×-isProp ; SC-on ; SC-contr)

------------------------------------------------------------------------
-- Hedberg's theorem.

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : (A → ⊥) → Dec A

module _ {A : Set} (d : (x y : A) → Dec (x ≡ y)) where

  private
    f : (x y : A) → x ≡ y → x ≡ y
    f x y p with d x y
    ... | yes q = q
    ... | no n  = ⊥-elim (n p)

    f-const : (x y : A) (p q : x ≡ y) → f x y p ≡ f x y q
    f-const x y p q with d x y
    ... | yes r = refl
    ... | no n  = ⊥-elim (n p)

    f-left : {x y : A} (p : x ≡ y) → p ≡ sym (f x x refl) ∙ f x y p
    f-left {x} refl = sym (∙-invˡ (f x x refl))

  hedberg : isSet A
  hedberg x y p q = f-left p ∙ ap (λ r → sym (f x x refl) ∙ r) (f-const x y p q) ∙ sym (f-left q)

------------------------------------------------------------------------
-- The hom-types of Δ₊ are sets.

private
  fpred : {n : ℕ} → Fin (suc n) → Fin n → Fin n
  fpred fzero    d = d
  fpred (fsuc i) d = i

  fsuc-inj : {n : ℕ} {i j : Fin n} → _≡_ {A = Fin (suc n)} (fsuc i) (fsuc j) → i ≡ j
  fsuc-inj {i = i} q = ap (λ k → fpred k i) q

  Fin-dec : {n : ℕ} (i j : Fin n) → Dec (i ≡ j)
  Fin-dec fzero    fzero    = yes refl
  Fin-dec fzero    (fsuc j) = no (λ ())
  Fin-dec (fsuc i) fzero    = no (λ ())
  Fin-dec (fsuc i) (fsuc j) with Fin-dec i j
  ... | yes p = yes (ap fsuc p)
  ... | no n  = no (λ q → n (fsuc-inj q))

Fin-isSet : {n : ℕ} → isSet (Fin n)
Fin-isSet = hedberg Fin-dec

<-isProp : {m n : ℕ} → isProp (m < n)
<-isProp z<s     z<s     = refl
<-isProp (s<s p) (s<s q) = ap s<s (<-isProp p q)

mono-isProp : {m n : ℕ} (f : Fin m → Fin n) → isProp (isStrictMono f)
mono-isProp f = isProp-Π λ i → isProp-Π λ j → isProp-Π λ _ → <-isProp

Δ₊-isSet : (m n : ℕ) → isSet (Δ₊ m n)
Δ₊-isSet m n = Σ-isSet (Π-isSet (λ _ → Fin-isSet)) (λ f → prop→set (×-isProp (mono-isProp f) <-isProp))

Δ₊ᵒᵖ-isSet : isSetG Δ₊ᵒᵖ
Δ₊ᵒᵖ-isSet a b = Δ₊-isSet b a

-- Composition in Δ₊ᵒᵖ is associative: on the maps it is composition of
-- functions, and the rest is a proposition.
Δ₊ᵒᵖ-assoc : Assoc {Δ₊ᵒᵖ} Δ₊ᵒᵖ-comp
Δ₊ᵒᵖ-assoc a b c (g , gm , gl) (f , fm , fl) x (h , hm , hl) =
  Σ-path refl (×-isProp (mono-isProp _) <-isProp _ _)

------------------------------------------------------------------------
-- δ, and its uniqueness.

δΔ : Σ (R.SC Δ₊ᵒᵖ) (λ δ → lower (fst δ 0) ≡ Δ₊ᵒᵖ-comp)
δΔ = SC-on Δ₊ᵒᵖ-isSet Δ₊ᵒᵖ-comp Δ₊ᵒᵖ-assoc

δΔ-unique : isContr (Σ (R.SC Δ₊ᵒᵖ) (λ δ → lower (fst δ 0) ≡ Δ₊ᵒᵖ-comp))
δΔ-unique = SC-contr Δ₊ᵒᵖ-isSet Δ₊ᵒᵖ-comp Δ₊ᵒᵖ-assoc

-- Semi-simplicial types, unconditionally.
SST∞ : Set₁
SST∞ = SST (fst δΔ) (snd δΔ)
