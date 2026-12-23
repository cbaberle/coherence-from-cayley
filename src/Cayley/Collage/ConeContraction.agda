{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, a map from partial elements into a small
-- type is determined by its value at the empty partial element.
--
-- A partial element of A is a proposition p with a map ⟨p⟩ → A.  This is
-- what makes the codomain part of a homomorphism constant whenever the
-- structure has inputs.
--
-- The lemma is stated for pairs of partial elements.  The path from (p , u)
-- to (⊥ , !) is the hProp-indexed family q ↦ (p ∧ q , u ∘ fst), which PA
-- forces to be constant after applying the map.
------------------------------------------------------------------------

module Cayley.Collage.ConeContraction where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Parametricity

module _ {A B C : Set} (g : (p : hProp) → (⟨ p ⟩ → A) → (⟨ p ⟩ → B) → C) where

  -- g respects logical equivalence of its proposition argument.
  private
    J-part : {P Q : hProp} (e : P ≡ Q) (u : ⟨ Q ⟩ → A) (v : ⟨ Q ⟩ → B)
           → g P (u ∘ tr ⟨_⟩ e) (v ∘ tr ⟨_⟩ e) ≡ g Q u v
    J-part refl u v = refl

  resp : {P Q : hProp} (φ : ⟨ P ⟩ → ⟨ Q ⟩) (ψ : ⟨ Q ⟩ → ⟨ P ⟩)
         (u : ⟨ Q ⟩ → A) (v : ⟨ Q ⟩ → B)
       → g P (u ∘ φ) (v ∘ φ) ≡ g Q u v
  resp {P} {Q} φ ψ u v =
      ap (λ h → g P (u ∘ h) (v ∘ h)) (funext (λ w → snd Q (φ w) (tr ⟨_⟩ e w)))
    ∙ J-part e u v
    where
      e : P ≡ Q
      e = propext {P} {Q} φ ψ

  -- The cone-contraction lemma.
  cone : (p : hProp) (u : ⟨ p ⟩ → A) (v : ⟨ p ⟩ → B)
       → g ⊥ₚ ⊥-elim ⊥-elim ≡ g p u v
  cone p u v = bot ∙ hProp-const k ⊥ₚ ⊤ₚ ∙ top
    where
      k : hProp → C
      k q = g (p ∧ₚ q) (u ∘ fst) (v ∘ fst)

      u≡ : (u ∘ fst) ≡ (⊥-elim ∘ snd)
      u≡ = funext (λ { (_ , ()) })

      v≡ : (v ∘ fst) ≡ (⊥-elim ∘ snd)
      v≡ = funext (λ { (_ , ()) })

      bot : g ⊥ₚ ⊥-elim ⊥-elim ≡ k ⊥ₚ
      bot = sym ( ap (λ u' → g (p ∧ₚ ⊥ₚ) u' (v ∘ fst)) u≡
                ∙ ap (λ v' → g (p ∧ₚ ⊥ₚ) (⊥-elim ∘ snd) v') v≡
                ∙ resp {p ∧ₚ ⊥ₚ} {⊥ₚ} snd ⊥-elim ⊥-elim ⊥-elim )

      top : k ⊤ₚ ≡ g p u v
      top = resp {p ∧ₚ ⊤ₚ} {p} fst (λ w → w , tt) u v

-- Maps out of pairs of partial elements, as an equivalence.
coneE : {Y₁ Y₂ Y₃ : Set} (A : Y₁ → Set) (B : Y₂ → Set)
      → (Y₁ → Y₂ → Y₃)
      ≃ ((p : hProp) (y₁ : Y₁) (u₁ : ⟨ p ⟩ → A y₁)
                     (y₂ : Y₂) (u₂ : ⟨ p ⟩ → B y₂) → Y₃)
coneE A B =
    (λ n p y₁ u₁ y₂ u₂ → n y₁ y₂)
  , qinv→isEquiv (λ ν y₁ y₂ → ν ⊥ₚ y₁ ⊥-elim y₂ ⊥-elim)
      (λ _ → refl)
      (λ ν → funext λ p → funext λ y₁ → funext λ u₁ → funext λ y₂ → funext λ u₂ →
               cone (λ p' u₁' u₂' → ν p' y₁ u₁' y₂ u₂') p u₁ u₂)
