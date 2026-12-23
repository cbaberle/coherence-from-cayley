{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The collage of a map f : X → Y is a family of types over the propositions
-- that interpolates between X, at the true proposition, and Y, at the false
-- one.
--
-- A point of the collage is a point of Y with a partial preimage of it,
-- which exists to the extent that the proposition holds.
--
--   GI f p  :≡  Σ (y : Y). (⟨p⟩ → fib f y)
--
-- At p = ⊤ it is equivalent to X, and at p = ⊥ to Y.  It is the directed
-- glue type of Gratzer–Weinberger–Buchholtz with the interval replaced by
-- hProp, and the wide pullback Lord uses to interpolate between the
-- factorisations (f , id) and (id , f).
------------------------------------------------------------------------

module Cayley.Collage.Base where

open import Cayley.Foundations.Prelude

GI : {X Y : Set} → (X → Y) → hProp → Set
GI {Y = Y} f p = Σ Y (λ y → ⟨ p ⟩ → fib f y)

module _ {X Y : Set} (f : X → Y) where

  -- The ⊤-end of the collage is the domain.
  GI-⊤ : GI f ⊤ₚ ≃ X
  GI-⊤ = to , qinv→isEquiv from from-to (λ _ → refl)
    where
      to : GI f ⊤ₚ → X
      to (y , u) = fst (u tt)

      from : X → GI f ⊤ₚ
      from x = f x , λ _ → x , refl

      aux : (y : Y) (x : X) (q : f x ≡ y)
          → _≡_ {A = GI f ⊤ₚ} (f x , λ _ → x , refl) (y , λ _ → x , q)
      aux .(f x) x refl = refl

      from-to : (w : GI f ⊤ₚ) → from (to w) ≡ w
      from-to (y , u) = aux y (fst (u tt)) (snd (u tt))

  -- The ⊥-end of the collage is the codomain.
  GI-⊥ : GI f ⊥ₚ ≃ Y
  GI-⊥ = fst , qinv→isEquiv (λ y → y , λ ())
              (λ { (y , u) → ap (λ v → y , v) (funext (λ ())) })
              (λ _ → refl)

  GI-⊤-path : GI f ⊤ₚ ≡ X
  GI-⊤-path = ua GI-⊤

  GI-⊥-path : GI f ⊥ₚ ≡ Y
  GI-⊥-path = ua GI-⊥

------------------------------------------------------------------------
-- Graphs on a fixed type of objects, and their collages.

module Graphs (Ob : Set) where

  Graph : Set₁
  Graph = Ob → Ob → Set

  -- An identity-on-objects map of graphs.
  GMap : Graph → Graph → Set
  GMap H K = (a b : Ob) → H a b → K a b

  -- The collage of an identity-on-objects graph map, pointwise.
  GIG : {H K : Graph} → GMap H K → hProp → Graph
  GIG F p a b = GI (F a b) p

  -- Pointwise equivalences of graphs give paths of graphs.
  graph-ua : {H K : Graph} → ((a b : Ob) → H a b ≃ K a b) → H ≡ K
  graph-ua e = funext (λ a → funext (λ b → ua (e a b)))

  module _ {H K : Graph} (F : GMap H K) where
    GIG-⊤ : GIG F ⊤ₚ ≡ H
    GIG-⊤ = graph-ua (λ a b → GI-⊤ (F a b))

    GIG-⊥ : GIG F ⊥ₚ ≡ K
    GIG-⊥ = graph-ua (λ a b → GI-⊥ (F a b))
