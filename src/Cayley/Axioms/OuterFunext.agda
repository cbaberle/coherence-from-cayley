{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Function extensionality for outer equality: the only postulate that is
-- special to the two-level modules.
--
-- Two-level type theory commonly assumes it for the outer level, with UIP
-- (Annenkov, Capriotti, Kraus and Sattler); the presheaf models validate it.
-- Coercions along paths built with it do not compute, so what is proved with
-- it is used propositionally (as outer equalities, or inner equivalences
-- built from them).  The plain modules do not import it: --two-level would
-- spread to them.
------------------------------------------------------------------------

module Cayley.Axioms.OuterFunext where

open import Agda.Primitive
open import Cayley.Axioms.OuterEquality

postulate
  funextᶠ : {ℓ ℓ' : Level} {A : Set ℓ} {B : A → Set ℓ'} {f g : (a : A) → B a}
          → ((a : A) → f a ≡ᶠ g a) → f ≡ᶠ g
