{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Applying an equivalence to the path that its injectivity provides gives
-- back the path one started from.
--
-- Chain3.Step11 uses this to compute the image of a path that is defined by
-- injectivity.
--
--   ap-inj       an equivalence is injective on paths (apE);
--   ap-inj-ret   ap (ap f) (ap-inj e p q H) ≡ H, by the half-adjoint law τ
--                of apE.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step10 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; τ ; ap-∘ ; ap-∙ ; ap-sym ; apE)

------------------------------------------------------------------------
-- Path lemmas.

cong3 : {A : Set} {x y z w : A} {a a' : x ≡ y} {b b' : y ≡ z} {c c' : z ≡ w}
      → a ≡ a' → b ≡ b' → c ≡ c' → a ∙ b ∙ c ≡ a' ∙ b' ∙ c'
cong3 refl refl refl = refl

nat-ε : {A B : Set} (e : A ≃ B) {b b' : B} (q : b ≡ b') → sym (ε' e b) ∙ ap (λ y → fst e (inv e y)) q ∙ ε' e b' ≡ q
nat-ε e {b} refl = ∙-invˡ (ε' e b)

------------------------------------------------------------------------
-- Injectivity of ap along an equivalence, and its retraction.

ap-inj : {A B : Set} (e : A ≃ B) {x y : A} (p q : x ≡ y) → ap (fst e) p ≡ ap (fst e) q → p ≡ q
ap-inj e p q H = sym (inv-η (apE e) p) ∙ ap (inv (apE e)) H ∙ inv-η (apE e) q

ap-inj-ret : {A B : Set} (e : A ≃ B) {x y : A} (p q : x ≡ y) (H : ap (fst e) p ≡ ap (fst e) q)
           → ap (ap (fst e)) (ap-inj e p q H) ≡ H
ap-inj-ret e p q H =
    ap-∙ (fst E') (sym (inv-η E' p)) (ap (inv E') H ∙ inv-η E' q)
  ∙ ap (λ r → ap (fst E') (sym (inv-η E' p)) ∙ r) (ap-∙ (fst E') (ap (inv E') H) (inv-η E' q))
  ∙ cong3 (ap-sym (fst E') (inv-η E' p) ∙ ap sym (τ E' p)) (sym (ap-∘ (inv E') (fst E') H)) (τ E' q)
  ∙ nat-ε E' H
  where
    E' = apE e
