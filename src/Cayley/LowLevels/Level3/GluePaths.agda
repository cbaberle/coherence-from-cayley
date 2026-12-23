{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Composites and images of paths in a glue type are computed on the codomain
-- and fibre parts separately.
--
-- A point of a glue type at fixed (p , y , u) is a pair (c , κ) of a
-- codomain part and a partial fibre part.  Paths are componentwise (PE).
-- This module proves the two comparison lemmas that put path composites
-- at the collage into normal form:
--
--   PE-∙  : PE (P ∙ Q)  ≡ comp (PE P) (PE Q)
--   PE-ap : PE (ap W P) ≡ apComp (PE P)      for W of normal form
--
-- where comp and apComp are the corresponding operations on components.
-- Both are proved by path induction, once, for arbitrary glue types; they
-- are what "normal-form evaluation of path expressions" needs at every
-- level.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.GluePaths where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Glue using (tr-Π-dom)

tr-∙ᵍ : {A : Set ℓ} (P : A → Set ℓ') {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : P x)
      → tr P (p ∙ q) u ≡ tr P q (tr P p u)
tr-∙ᵍ P refl q u = refl

-- The component operations, for a single fibre family (no partiality).
compF' : {C₀ : Set} (B : C₀ → Set) {c₁ c₂ c₃ : C₀} (q₁ : c₁ ≡ c₂) (q₂ : c₂ ≡ c₃)
         {b₁ : B c₁} {b₂ : B c₂} {b₃ : B c₃}
       → tr B q₁ b₁ ≡ b₂ → tr B q₂ b₂ ≡ b₃ → tr B (q₁ ∙ q₂) b₁ ≡ b₃
compF' B q₁ q₂ {b₁} k₁ k₂ = tr-∙ᵍ B q₁ q₂ b₁ ∙ ap (tr B q₂) k₁ ∙ k₂

trNat' : {C₀ C₁ : Set} (B : C₀ → Set) (B' : C₁ → Set) (G : C₀ → C₁)
         (M : (c : C₀) → B c → B' (G c)) {c₁ c₂ : C₀} (q : c₁ ≡ c₂) (b : B c₁)
       → tr B' (ap G q) (M c₁ b) ≡ M c₂ (tr B q b)
trNat' B B' G M refl b = refl

module PathSig {C₀ : Set} {Pr : Set} (B : C₀ → Pr → Set) where

  Tot : Set
  Tot = Σ C₀ (λ c → (π : Pr) → B c π)

  Comps : Tot → Tot → Set
  Comps x₁ x₂ = Σ (fst x₁ ≡ fst x₂) (λ q → (π : Pr) → tr (λ c → B c π) q (snd x₁ π) ≡ snd x₂ π)

  PE : {x₁ x₂ : Tot} → (x₁ ≡ x₂) ≃ Comps x₁ x₂
  PE {x₁} = Σ≡E ● Σ-fib (λ q → pre∙ (sym (tr-Π-dom B q (snd x₁))) ● happlyE)

  -- Composition of fibre components over a composite codomain path.
  compF : {π : Pr} {c₁ c₂ c₃ : C₀} (q₁ : c₁ ≡ c₂) (q₂ : c₂ ≡ c₃)
          {b₁ : B c₁ π} {b₂ : B c₂ π} {b₃ : B c₃ π}
        → tr (λ c → B c π) q₁ b₁ ≡ b₂ → tr (λ c → B c π) q₂ b₂ ≡ b₃
        → tr (λ c → B c π) (q₁ ∙ q₂) b₁ ≡ b₃
  compF {π} q₁ q₂ k₁ k₂ = compF' (λ c → B c π) q₁ q₂ k₁ k₂

  comp : {x₁ x₂ x₃ : Tot} → Comps x₁ x₂ → Comps x₂ x₃ → Comps x₁ x₃
  comp (q₁ , k₁) (q₂ , k₂) = q₁ ∙ q₂ , λ π → compF q₁ q₂ (k₁ π) (k₂ π)

  PE-∙ : {x₁ x₂ x₃ : Tot} (P₁ : x₁ ≡ x₂) (P₂ : x₂ ≡ x₃)
       → fst PE (P₁ ∙ P₂) ≡ comp (fst PE P₁) (fst PE P₂)
  PE-∙ refl P₂ = refl

-- The action of a normal-form map on components.
module PathMap {C₀ C₁ : Set} {Pr : Set} (B : C₀ → Pr → Set) (B' : C₁ → Pr → Set)
               (G : C₀ → C₁) (M : (c : C₀) (π : Pr) → B c π → B' (G c) π) where

  open PathSig B using (Tot ; Comps ; PE)
  open PathSig B' using () renaming (Tot to Tot' ; Comps to Comps' ; PE to PE')

  W : Tot → Tot'
  W x = G (fst x) , λ π → M (fst x) π (snd x π)

  trNat : {π : Pr} {c₁ c₂ : C₀} (q : c₁ ≡ c₂) (b : B c₁ π)
        → tr (λ c → B' c π) (ap G q) (M c₁ π b) ≡ M c₂ π (tr (λ c → B c π) q b)
  trNat {π} q b = trNat' (λ c → B c π) (λ c → B' c π) G (λ c → M c π) q b

  apComp : {x₁ x₂ : Tot} → Comps x₁ x₂ → Comps' (W x₁) (W x₂)
  apComp {x₁} {x₂} (q , k) = ap G q , λ π → trNat q (snd x₁ π) ∙ ap (M (fst x₂) π) (k π)

  PE-ap : {x₁ x₂ : Tot} (P : x₁ ≡ x₂) → fst PE' (ap W P) ≡ apComp (fst PE P)
  PE-ap refl = refl
