{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- An equivalence of Σ-types that lies over an equivalence of the bases is an
-- equivalence on the fibres, and its inverse is computed fibrewise.
--
-- Given e : Σ A B ≃ Σ A' B' and f : A ≃ A' with fst ∘ e ~ f ∘ fst, the
-- fibres of e are equivalences
--
--   fibE a : B a ≃ B' (f a)
--   fibE a b = tr B' (c (a , b)) (snd (e (a , b)))
--
-- and the inverse of e is computed fibrewise:
--
--   inv e (a' , b')
--     ≡ (inv f a' , inv (fibE (inv f a')) (tr B' (sym (ε' f a')) b'))
--
-- In the correctness proofs this derives the core lemma at one level, as the
-- fibre of the explicit base equivalence at the next level over the one at
-- this level.
------------------------------------------------------------------------

module Cayley.Foundations.SigmaSplitting where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences

-- Equivalences are closed under homotopy.
≃-htpy : {A : Set ℓ} {B : Set ℓ'} (e : A ≃ B) {g : A → B} → fst e ~ g → isEquiv g
≃-htpy e {g} H =
  qinv→isEquiv (inv e)
    (λ a → ap (inv e) (sym (H a)) ∙ inv-η e a)
    (λ b → sym (H (inv e b)) ∙ inv-ε e b)

-- Homotopic equivalences have homotopic inverses.
inv-htpy : {A : Set ℓ} {B : Set ℓ'} (e e' : A ≃ B) → fst e ~ fst e' → inv e ~ inv e'
inv-htpy e e' H b = sym (ap (inv e) (H (inv e' b) ∙ inv-ε e' b)) ∙ inv-η e (inv e' b)

------------------------------------------------------------------------
-- A fibrewise map whose total map is an equivalence is a fibrewise
-- equivalence.

module _ {A : Set ℓ} {B : A → Set ℓ'} {C : A → Set ℓ''} (φ : (a : A) → B a → C a) where

  tot : Σ A B → Σ A C
  tot w = fst w , φ (fst w) (snd w)

  module _ (t : isEquiv tot) where

    private
      T : Σ A B ≃ Σ A C
      T = tot , t

      tnat : {x y : A} (q : x ≡ y) (v : B x) → tr C q (φ x v) ≡ φ y (tr B q v)
      tnat refl v = refl

      ψ : (a : A) → C a → B a
      ψ a c = tr B (ap fst (ε' T (a , c))) (snd (inv T (a , c)))

      φψ : (a : A) (c : C a) → φ a (ψ a c) ≡ c
      φψ a c =
          sym (tnat (ap fst (ε' T (a , c))) (snd (inv T (a , c))))
        ∙ ap (λ q → tr C q (φ (fst (inv T (a , c))) (snd (inv T (a , c)))))
             (sym (Σ≡-to-fst (ε' T (a , c))))
        ∙ snd (Σ≡-to (ε' T (a , c)))

      ψφ : (a : A) (b : B a) → ψ a (φ a b) ≡ b
      ψφ a b =
          ap (λ q → tr B q (snd (inv T (a , φ a b))))
             ( ap (ap fst) (sym (τ T (a , b)))
             ∙ sym (ap-∘ tot fst (inv-η T (a , b)))
             ∙ sym (Σ≡-to-fst (inv-η T (a , b))))
        ∙ snd (Σ≡-to (inv-η T (a , b)))

    -- Opaque: its inverse is never unfolded downstream.
    abstract
      tot→fib : (a : A) → isEquiv (φ a)
      tot→fib a = qinv→isEquiv (ψ a) (ψφ a) (φψ a)

------------------------------------------------------------------------
-- The splitting.

module Split {A : Set ℓ} {A' : Set ℓ'} {B : A → Set ℓ''} {B' : A' → Set ℓ'''}
             (e : Σ A B ≃ Σ A' B') (f : A ≃ A')
             (c : (w : Σ A B) → fst (fst e w) ≡ fst f (fst w)) where

  fibmap : (a : A) → B a → B' (fst f a)
  fibmap a b = tr B' (c (a , b)) (snd (fst e (a , b)))

  private
    Σb : Σ A (λ a → B' (fst f a)) ≃ Σ A' B'
    Σb = Σ-base f B'

    -- The base change of the total fibre map is e.
    htpy : (w : Σ A B) → fst Σb (tot fibmap w) ≡ fst e w
    htpy w = sym (Σ-path {u = fst e w} {v = fst f (fst w) , fibmap (fst w) (snd w)} (c w) refl)

    tot-equiv : isEquiv (tot fibmap)
    tot-equiv = ≃-htpy (e ● ≃-sym Σb)
                  (λ w → ap (inv Σb) (sym (htpy w)) ∙ inv-η Σb (tot fibmap w))

  fibE : (a : A) → B a ≃ B' (fst f a)
  fibE a = fibmap a , tot→fib fibmap tot-equiv a

  -- The split form of e.
  e₂ : Σ A B ≃ Σ A' B'
  e₂ = Σ-fib fibE ● Σb

  e~e₂ : (w : Σ A B) → fst e w ≡ fst e₂ w
  e~e₂ w = sym (htpy w)

  -- The inverse of e, fibrewise.
  inv-split₀ : (a' : A') (b' : B' a') → inv e (a' , b') ≡ inv e₂ (a' , b')
  inv-split₀ a' b' = inv-htpy e e₂ e~e₂ (a' , b')

  inv-e₂ : (a' : A') (b' : B' a')
         → inv e₂ (a' , b') ≡ (inv f a' , inv (fibE (inv f a')) (tr B' (sym (ε' f a')) b'))
  inv-e₂ a' b' = refl

  inv-split : (a' : A') (b' : B' a')
            → inv e (a' , b')
            ≡ (inv f a' , inv (fibE (inv f a')) (tr B' (sym (ε' f a')) b'))
  inv-split a' b' = inv-split₀ a' b' ∙ inv-e₂ a' b'
