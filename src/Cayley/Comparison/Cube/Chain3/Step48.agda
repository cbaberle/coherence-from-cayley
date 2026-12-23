{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Moving a triangle along a path of its middle edge alone is moving it along
-- paths of all three edges, the outer two trivial.
--
--   trTr3₂   a transport in the middle slot is tr3ᵛ with refl outside.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step48 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.Cube.Chain3.Step43 as V2
open V2 using (tr3ᵛ)

opaque
 unfolding V2.tr3ᵛ
 trTr3₂ : {A B C : Set} (T : A → B → C → Set) {a : A} {b b' : B} {c : C} (q : b ≡ b') {x : T a b c} {y : T a b' c}
        → tr (λ s → T a s c) q x ≡ y → tr3ᵛ T refl q refl x ≡ y
 trTr3₂ T refl s = s
