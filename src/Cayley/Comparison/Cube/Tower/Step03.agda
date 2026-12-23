{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A product over all objects is the product over those other than the first
-- two, if its values at the first two are contractible.
--
-- At the words considered here nothing maps into the top object, and only
-- the top maps into the second, so both drop out of the inner binders.
--
--   ΠR2      a Π over Σ (Fin (2 + N)) W whose components over fzero and fsuc
--            fzero are contractible is the Π over the rest (two steps of
--            RestParts.FiniteProducts.ΠFin);
--   preΠ2    ΠR2 on both sides of ι_θ, with the lower objects matched by a
--            label equivalence (≃-refl at ι_θ, the identity on lower
--            objects).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (ΠFin ; Π-isContr)

-- A Π over a Σ, curried.
ΠΣc : {N : ℕ} (W : Fin N → Set) (P : Σ (Fin N) W → Set)
    → ((o : Σ (Fin N) W) → P o) ≃ ((a : Fin N) (v : W a) → P (a , v))
ΠΣc W P = (λ φ a v → φ (a , v)) , qinv→isEquiv (λ ψ o → ψ (fst o) (snd o)) (λ _ → refl) (λ _ → refl)

-- The top and sec components dropped.
ΠR2 : {N : ℕ} (W : Fin (suc (suc N)) → Set) (P : Σ (Fin (suc (suc N))) W → Set)
    → ((u : W fzero) → isContr (P (fzero , u))) → ((u : W (fsuc fzero)) → isContr (P (fsuc fzero , u)))
    → ((o : Σ (Fin (suc (suc N))) W) → P o) ≃ ((a : Fin N) (v : W (fsuc (fsuc a))) → P (fsuc (fsuc a) , v))
ΠR2 W P c0 c1 =
    ΠΣc W P
  ● ΠFin (λ a → (v : W a) → P (a , v)) (Π-isContr c0)
  ● ΠFin (λ a → (v : W (fsuc a)) → P (fsuc a , v)) (Π-isContr c1)

-- On both sides, the lower objects matched.
module Pre2 {N : ℕ} (W₂ W₃ : Fin (suc (suc N)) → Set)
            (eL : (a : Fin N) → W₂ (fsuc (fsuc a)) ≃ W₃ (fsuc (fsuc a))) where

  O₂ O₃ : Set
  O₂ = Σ (Fin (suc (suc N))) W₂
  O₃ = Σ (Fin (suc (suc N))) W₃

  preΠ2 : (Q : O₃ → Set) (Q' : O₂ → Set)
        → ((u : W₃ fzero) → isContr (Q (fzero , u))) → ((u : W₃ (fsuc fzero)) → isContr (Q (fsuc fzero , u)))
        → ((u : W₂ fzero) → isContr (Q' (fzero , u))) → ((u : W₂ (fsuc fzero)) → isContr (Q' (fsuc fzero , u)))
        → ((a : Fin N) (v : W₂ (fsuc (fsuc a))) → Q (fsuc (fsuc a) , fst (eL a) v) ≃ Q' (fsuc (fsuc a) , v))
        → ((o : O₃) → Q o) ≃ ((o : O₂) → Q' o)
  preΠ2 Q Q' c0 c1 c0' c1' θ =
      ΠR2 W₃ Q c0 c1
    ● Π-fib (λ a → Π-base (eL a) (λ v → Q (fsuc (fsuc a) , v)) ● Π-fib (θ a))
    ● ≃-sym (ΠR2 W₂ Q' c0' c1')
