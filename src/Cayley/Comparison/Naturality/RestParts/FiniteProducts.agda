{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A Π over Fin (suc n) whose component at fzero is contractible is the Π
-- over the remaining objects.
--
-- In a model, fzero is the top object and nothing maps into it.  So this
-- lemma identifies the rest part, the words that do not start at the top
-- object, with a Π over the smaller model's objects.
--
--   ΠFin     the lemma as stated;
--   OffFin   the rest part (Support.RootedWords.Split.Off, at fzero) is the
--            Π over the fsuc components.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.FiniteProducts where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-contr)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Translation.Words using (suc)
open import Cayley.Comparison.Support.RootedWords using (module Split)
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)

------------------------------------------------------------------------
-- Generic lemmas.

Π⊥-contr : {E : Set} {P : E → Set} → (E → ⊥) → isContr ((e : E) → P e)
Π⊥-contr ne = (λ e → ⊥-elim (ne e)) , (λ f → funext (λ e → ⊥-elim (ne e)))

Π-isContr : {A : Set} {P : A → Set} → ((a : A) → isContr (P a)) → isContr ((a : A) → P a)
Π-isContr h = (λ a → fst (h a)) , (λ f → funext (λ a → snd (h a) (f a)))

-- A Π over Fin (suc n) with a contractible fzero component.
ΠFin : {n : ℕ} (P : Fin (suc n) → Set) → isContr (P fzero) → ((i : Fin (suc n)) → P i) ≃ ((i : Fin n) → P (fsuc i))
ΠFin {n} P c = (λ φ i → φ (fsuc i)) , qinv→isEquiv bwd η (λ _ → refl)
  where
    bwd : ((i : Fin n) → P (fsuc i)) → (i : Fin (suc n)) → P i
    bwd ψ fzero    = fst c
    bwd ψ (fsuc i) = ψ i

    η' : (φ : (i : Fin (suc n)) → P i) (i : Fin (suc n)) → bwd (λ j → φ (fsuc j)) i ≡ φ i
    η' φ fzero    = snd c (φ fzero)
    η' φ (fsuc i) = refl

    η : (φ : (i : Fin (suc n)) → P i) → bwd (λ j → φ (fsuc j)) ≡ φ
    η φ = funext (η' φ)

-- The rest part, at fzero: the Π over the fsuc components.
OffFin : {n : ℕ} (P : Fin (suc n) → Set) → Split.Off finDec fzero P ≃ ((i : Fin n) → P (fsuc i))
OffFin P =
    ΠFin (λ x → (x ≡ fzero → ⊥) → P x) (Π⊥-contr (λ k → k refl))
  ● Π-fib (λ i → Π-contr ((λ ()) , (λ k → funext (λ p → ⊥-elim (k p)))))

------------------------------------------------------------------------
-- At the Cayley side's readings, in degree M + 1.

    -- The level-0 body and its pointwise reading.
