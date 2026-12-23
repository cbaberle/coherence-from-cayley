{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The inverse of the last peel of the big lower data returns its top part,
-- and a relation moves along a path of points together with its projection.
--
--   EtopTop.top-inv   the top part of the last cell of a point built
--            through Assembly.Peeling.Peel.Etop's inverse is the given top
--            part (Σ-base's ε', then the inverse of Σ-fib's trE along
--            inv-η, cancel by SecondPeel.PathLemmas.topTr), stated at Etop's
--            reduced form with the rest component free (at an instance
--            it is fst of the contractibility proof);
--   trSpl    the top part of a cell moved along a path of points is the
--            top part moved along trE (path induction);
--   back, back-fst   a point with its cell moved back along p, joined
--            to the original: a path of pairs over p;
--   tr-∙'    transport along a composite;
--   moveG    a relation one level up moved along a path P of
--            (point, partner) pairs, read one level down, is the
--            relation moved along any path p with P's base path (path
--            induction, then the uniqueness of lifts).  Stated over free
--            types, so that an instance meets the cube's spellings only
--            in its arguments.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.LastLevel.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; trE)
open import Cayley.Comparison.Naturality.SecondPeel.PathLemmas using (inv-trE ; topTr)

------------------------------------------------------------------------
-- Etop's inverse, read back at the top part.

module EtopTop {A B : Set} (E : A ≃ B) (Top Rest Ac : A → Set)
               (spl : (π : A) → Ac π ≃ (Top π × Rest π)) where

  top-inv : (μ : B) (t : Top (inv E μ)) (r : Rest (inv E μ))
          → fst (fst (spl (inv E μ))
                  (inv (spl (inv E μ))
                       ( inv (trE Top (sym (inv-η E (inv E μ)))) (tr (λ μ' → Top (inv E μ')) (sym (ε' E μ)) t)
                       , r)))
            ≡ t
  top-inv μ t r =
      ap fst (inv-ε (spl (inv E μ)) (inv (trE Top (sym (inv-η E (inv E μ)))) b , r))
    ∙ inv-trE Top (sym (inv-η E (inv E μ))) b
    ∙ topTr E Top μ t
    where
      b : Top (inv E (fst E (inv E μ)))
      b = tr (λ μ' → Top (inv E μ')) (sym (ε' E μ)) t

------------------------------------------------------------------------
-- Path induction lemmas.

trSpl : {A : Set} (Ac Top Rest : A → Set) (spl : (π : A) → Ac π ≃ (Top π × Rest π))
        {π₁ π₂ : A} (p : π₁ ≡ π₂) (a : Ac π₁)
      → fst (fst (spl π₂) (tr Ac p a)) ≡ fst (trE Top p) (fst (fst (spl π₁) a))
trSpl Ac Top Rest spl refl a = refl

back : {A : Set} (B : A → Set) {x y : A} (p : x ≡ y) (b : B y)
     → _≡_ {A = Σ A B} (x , tr B (sym p) b) (y , b)
back B refl b = refl

back-fst : {A : Set} (B : A → Set) {x y : A} (p : x ≡ y) (b : B y) → ap fst (back B p b) ≡ p
back-fst B refl b = refl

tr-∙' : {A : Set} (B : A → Set) {x y z : A} (p : x ≡ y) (q : y ≡ z) (b : B x)
      → tr B (p ∙ q) b ≡ tr B q (tr B p b)
tr-∙' B refl q b = refl

------------------------------------------------------------------------
-- A relation one level up moved along a path P of pairs, read at the
-- level below: for any path p with the same base path as P's
-- projection (given the uniqueness of such paths, as Lift.unique), its
-- first part is the relation moved along p.

moveG : {A₁ A₀ X : Set} (pr : A₁ → A₀) (g : A₀ → X) (B₁ : A₁ → Set) (B₀ : A₀ → Set)
        (f : (a : A₁) → B₁ a → B₀ (pr a))
        (unq : {a b : A₀} (p q : a ≡ b) → ap g p ≡ ap g q → p ≡ q)
        {u v : A₁} (P : u ≡ v) (p : pr u ≡ pr v) (Hp : ap g (ap pr P) ≡ ap g p)
        (x : B₁ u) {y : B₀ (pr u)} (e : f u x ≡ y)
      → f v (tr B₁ P x) ≡ tr B₀ p y
moveG pr g B₁ B₀ f unq refl p Hp x refl = ap (λ q → tr B₀ q (f _ x)) (unq refl p Hp)
