{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Paths of paths between functions of two arguments are pointwise,
-- compatibly with pasting squares.
--
-- For 2-paths Θ : P ≡ Q between paths of binary functions,
--
--   ev₂ Θ a b = ap (λ R → H2 R a b) Θ : H2 P a b ≡ H2 Q a b,
--
-- and 3-paths are pointwise (PathPath3E).  Squares Φa ∙ B ≡ ap F' A ∙ Φb
-- evaluate to squares in the codomain (evSq), and evaluation commutes with
-- horizontal pasting (ev-paste).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.PointwisePaths (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.LowLevels.Level2.Correctness Ob using (H2 ; H2-∙ ; H2-ap ; PathPathE)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste)

module _ {A : Set} {B : A → Set} {C : (a : A) → B a → Set} where

  private
    T : Set
    T = (a : A) (b : B a) → C a b

  ev₂ : {f g : T} {P Q : f ≡ g} → P ≡ Q → (a : A) (b : B a) → H2 P a b ≡ H2 Q a b
  ev₂ Θ a b = ap (λ R → H2 R a b) Θ

  private
    PP-ev : {f g : T} {P Q : f ≡ g} (Θ : P ≡ Q) (a : A) (b : B a)
          → fst PathPathE Θ a b ≡ ev₂ Θ a b
    PP-ev refl a b = refl

    post∙' : {X : Set} {x y z : X} (r : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
    post∙' refl = ≃-refl

  -- Paths between 2-paths of binary functions are pointwise.
  PathPath3E : {f g : T} {P Q : f ≡ g} {Θ Θ' : P ≡ Q}
             → (Θ ≡ Θ') ≃ ((a : A) (b : B a) → ev₂ Θ a b ≡ ev₂ Θ' a b)
  PathPath3E {Θ = Θ} {Θ'} =
      apE PathPathE
    ● happly₂E
    ● Π-fib (λ a → Π-fib (λ b → pre∙ (sym (PP-ev Θ a b)) ● post∙' (PP-ev Θ' a b)))

  ----------------------------------------------------------------------
  -- Squares.

  module _ {X : Set} (F' : X → T) (a : A) (b : B a) where

    Fe : X → C a b
    Fe w = F' w a b

    evSq : {xa xb : X} {ya yb : T} {Φa : F' xa ≡ ya} {Φb : F' xb ≡ yb} {A₁ : xa ≡ xb} {B₁ : ya ≡ yb}
         → Φa ∙ B₁ ≡ ap F' A₁ ∙ Φb
         → H2 Φa a b ∙ H2 B₁ a b ≡ ap Fe A₁ ∙ H2 Φb a b
    evSq {Φa = Φa} {Φb} {A₁} {B₁} S =
        sym (H2-∙ Φa B₁ a b)
      ∙ ev₂ S a b
      ∙ H2-∙ (ap F' A₁) Φb a b
      ∙ ap (λ Z → Z ∙ H2 Φb a b) (H2-ap F' A₁ a b)

    -- Evaluation commutes with horizontal pasting.
    ev-paste : {xa xb xc : X} {ya yb yc : T}
               {Φa : F' xa ≡ ya} {Φb : F' xb ≡ yb} {Φc : F' xc ≡ yc}
               {A₁ : xa ≡ xb} {A₂ : xb ≡ xc} {B₁ : ya ≡ yb} {B₂ : yb ≡ yc}
               (S₁ : Φa ∙ B₁ ≡ ap F' A₁ ∙ Φb) (S₂ : Φb ∙ B₂ ≡ ap F' A₂ ∙ Φc)
             → evSq {Φa = Φa} {Φc} {A₁ ∙ A₂} {B₁ ∙ B₂}
                    (paste F' {Φa = Φa} {Φb = Φb} {Φc = Φc} {A₁ = A₁} {A₂ = A₂} {B₁ = B₁} {B₂ = B₂} S₁ S₂)
             ≡ ap (λ Z → H2 Φa a b ∙ Z) (H2-∙ B₁ B₂ a b)
               ∙ paste Fe {Φa = H2 Φa a b} {Φb = H2 Φb a b} {Φc = H2 Φc a b}
                       {A₁ = A₁} {A₂ = A₂} {B₁ = H2 B₁ a b} {B₂ = H2 B₂ a b}
                       (evSq {Φa = Φa} {Φb} {A₁} {B₁} S₁) (evSq {Φa = Φb} {Φc} {A₂} {B₂} S₂)
    ev-paste {Φa = refl} {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} refl refl = refl
