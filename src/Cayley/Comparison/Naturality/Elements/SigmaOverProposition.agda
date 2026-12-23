{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A Σ-type over a proposition is equivalent to its fibre over any given
-- point of the proposition.
--
-- RestParts.PointwiseCells uses this over a set-valued source graph.  There
-- the source component of a cell over the category of elements is a point of
-- a proposition, so only the component above it is left.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Elements.SigmaOverProposition where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Correctness.Syntax.Base using (module Interp)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Naturality.Elements.Graph using (module El)

-- Σ over a proposition with a point.
Σ-prop-base : {A : Set} (B : A → Set) → isProp A → (a₀ : A) → Σ A B ≃ B a₀
Σ-prop-base {A} B hA a₀ =
    (λ z → tr B (hA (fst z) a₀) (snd z))
  , qinv→isEquiv (λ b → a₀ , b) (λ z → gen (hA (fst z) a₀) (snd z))
                 (λ b → ap (λ q → tr B q b) (isProp→isSet hA (hA a₀ a₀) refl))
  where
    gen : {a a' : A} (p : a ≡ a') (b : B a) → _≡_ {A = Σ A B} (a' , tr B p b) (a , b)
    gen refl b = refl

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
         (Q : Ob → ⊤ → Set)
         (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
         (φ : (a b c : Ob) (g : H b c) (f : H a b)
            → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open El H m Q F φ
  module I₁ = Interp H m
  module I∫ = Interp ∫H ∫m

  ----------------------------------------------------------------------
  -- Step 2: the fibre of the ∫F associator over a source associator is
  -- the Cayley side's square.

  -- The same, in the order of the ∫-flag.
