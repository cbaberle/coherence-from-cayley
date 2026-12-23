{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Every bracketing of a composable word of arrows has a path to its right
-- normal form, defined by recursion on the bracketing.
--
-- The bracketings, and the numbers that measure them, belong to the outer
-- level of two-level type theory, and the arrows to the inner one.
--
-- Outer natural numbers and their embedding; outer bracketings of composable
-- (inner) arrows, their values and right normal forms; and the normalising
-- paths V[w](β) : ⟦β⟧ w ≡ nf(β, w), by outer recursion on β.  As a check, V
-- at the five vertices of the pentagon on g, f, h, k, evaluated at l, is
-- *judgmentally* the vertical paths V1 … V5 of K₅ (Level3.MacLaneK5.K5Args).
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.Bracketings (Ob : Set) where

open import Agda.Primitive
open import Cayley.Foundations.Prelude
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.MacLaneK5 Ob using (module K5Args)

------------------------------------------------------------------------
-- Outer natural numbers.

data ℕᵉ : SSet where
  zero : ℕᵉ
  suc  : ℕᵉ → ℕᵉ

⌈_⌉ : ℕᵉ → ℕ
⌈ zero ⌉  = zero
⌈ suc n ⌉ = suc ⌈ n ⌉

------------------------------------------------------------------------
-- Bracketings of composable arrows, as outer syntax over inner arrows.

module _ {H : Graph} where

  data Br : Ob → Ob → SSet where
    lf : {a b : Ob} → H a b → Br a b
    _⊗_ : {a b c : Ob} → Br b c → Br a b → Br a c

  infixr 6 _⊗_

  module _ (m : Comp H) where

    -- The value of a bracketing.
    ⟦_⟧ : {a b : Ob} → Br a b → H a b
    ⟦ (lf x) ⟧ = x
    ⟦ _⊗_ {a} {b} {c} β γ ⟧ = m a b c ⟦ β ⟧ ⟦ γ ⟧

    -- The right normal form of a bracketing followed by an arrow w.
    nf : {a b y : Ob} → Br a b → H y a → H y b
    nf {a} {b} {y} (lf x) w = m y a b x w
    nf (β ⊗ γ) w = nf β (nf γ w)

    module _ (α : Assoc m) where

      -- The normalising paths.  The clauses for single arrows avoid
      -- padding by refl.
      V : {a b y : Ob} (β : Br a b) (w : H y a) → m y a b ⟦ β ⟧ w ≡ nf β w
      V (lf x) w = refl
      V {y = y} (_⊗_ {a} {b} {c} (lf x) (lf x')) w = α a b c x x' y w
      V {y = y} (_⊗_ {a} {b} {c} (lf x) (γ₁ ⊗ γ₂)) w =
        α a b c x ⟦ γ₁ ⊗ γ₂ ⟧ y w ∙ ap (m y b c x) (V (γ₁ ⊗ γ₂) w)
      V {y = y} (_⊗_ {a} {b} {c} (β₁ ⊗ β₂) (lf x')) w =
        α a b c ⟦ β₁ ⊗ β₂ ⟧ x' y w ∙ V (β₁ ⊗ β₂) (m y a b x' w)
      V {y = y} (_⊗_ {a} {b} {c} (β₁ ⊗ β₂) (γ₁ ⊗ γ₂)) w =
        α a b c ⟦ β₁ ⊗ β₂ ⟧ ⟦ γ₁ ⊗ γ₂ ⟧ y w
        ∙ (ap (m y b c ⟦ β₁ ⊗ β₂ ⟧) (V (γ₁ ⊗ γ₂) w) ∙ V (β₁ ⊗ β₂) (nf (γ₁ ⊗ γ₂) w))

      ------------------------------------------------------------------
      -- Check: the five vertices of the pentagon.

      module _ (π : Pent m α) (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a)
               (z : Ob) (k : H z x) (y : Ob) (l : H y z) where

        open K5Args m α π a b d x g f h z k y l using (V1 ; V2 ; V3 ; V4 ; V5)

        V1-β : V ((((lf g) ⊗ (lf f)) ⊗ (lf h)) ⊗ (lf k)) l ≡ V1
        V1-β = refl

        V2-β : V (((lf g) ⊗ (lf f)) ⊗ ((lf h) ⊗ (lf k))) l ≡ V2
        V2-β = refl

        V3-β : V ((lf g) ⊗ ((lf f) ⊗ ((lf h) ⊗ (lf k)))) l ≡ V3
        V3-β = refl

        V4-β : V (((lf g) ⊗ ((lf f) ⊗ (lf h))) ⊗ (lf k)) l ≡ V4
        V4-β = refl

        V5-β : V ((lf g) ⊗ (((lf f) ⊗ (lf h)) ⊗ (lf k))) l ≡ V5
        V5-β = refl
