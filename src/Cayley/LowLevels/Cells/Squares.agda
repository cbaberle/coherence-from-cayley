{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The operations on squares that the Cayley translation needs: pasting, and
-- the naturality of a family of maps along a path.
--
-- The conventions are chosen so that the translation of a reflexivity is a
-- reflexivity, judgmentally.
--
-- * _∙ʳ_ is path composition by induction on its *right* argument, so
--   p ∙ʳ refl = p.  The normalising paths V use it, with their lifts at
--   the right ends, so that a letter is literally a lifted letter with
--   lift refl.
--
-- * The Cayley translation relates a value to its strict counterpart,
--   and every strict path is refl.  So the families it produces have a
--   *fixed* strict side, and come in two shapes, which alternate with
--   the dimension:
--
--     L-type   a ↦ (L a ≡ b)    squares  SqL L Z Z' e = Z ≡ ap L e ∙ Z'
--     R-type   a ↦ (b ≡ R a)    squares  SqR R Z Z' e = Z ∙ʳ ap R e ≡ Z'
--
--   The family of L-type squares over e is R-type (R' e = ap L e ∙ Z'),
--   and the family of R-type squares over e is L-type
--   (L' e = Z ∙ʳ ap R e).  With ∙ʳ on the left and the left-unital ∙ of
--   Foundations.Prelude on the right, both shapes are Z ≡ Z' at e = refl,
--   so the translation of refl is refl, and every family below is a based
--   path space once its edge is refl: the J-extensions can be defined by
--   pattern matching.  Keeping the strict side fixed, rather than a
--   variable, is what lets the translation of a function on fibres be
--   defined only at the strict point (natTL, natTR), as the J-extensions
--   over lifted letters need.
--
-- The operations are the translations of the identity-type operations,
-- each by path induction, and each generic in the family, hence usable
-- at every dimension:
--
--   pasteʳL, pasteʳR   translate _∙ʳ_;
--   pasteˡL, pasteˡR   translate _∙_;
--   natTL, natTR       translate ap along a function c, given the
--                      translation T of c on the fibres.
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.Squares where

open import Cayley.Foundations.Prelude

infixl 30 _∙ʳ_

_∙ʳ_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
p ∙ʳ refl = p

∙ʳ≡∙ : {A : Set} {x y z : A} (p : x ≡ y) (q : y ≡ z) → p ∙ʳ q ≡ p ∙ q
∙ʳ≡∙ refl refl = refl

------------------------------------------------------------------------
-- L-type squares.

SqL : {X Y : Set} (L : X → Y) {b : Y} {a₁ a₂ : X} → L a₁ ≡ b → L a₂ ≡ b → a₁ ≡ a₂ → Set
SqL L Z Z' e = Z ≡ ap L e ∙ Z'

module _ {X Y : Set} {L : X → Y} {b : Y} where

  pasteʳL : {a₁ a₂ a₃ : X} {Z₁ : L a₁ ≡ b} {Z₂ : L a₂ ≡ b} {Z₃ : L a₃ ≡ b}
            {e₁ : a₁ ≡ a₂} {e₂ : a₂ ≡ a₃}
          → SqL L Z₁ Z₂ e₁ → SqL L Z₂ Z₃ e₂ → SqL L Z₁ Z₃ (e₁ ∙ʳ e₂)
  pasteʳL {e₂ = refl} S refl = S

  pasteˡL : {a₁ a₂ a₃ : X} {Z₁ : L a₁ ≡ b} {Z₂ : L a₂ ≡ b} {Z₃ : L a₃ ≡ b}
            {e₁ : a₁ ≡ a₂} {e₂ : a₂ ≡ a₃}
          → SqL L Z₁ Z₂ e₁ → SqL L Z₂ Z₃ e₂ → SqL L Z₁ Z₃ (e₁ ∙ e₂)
  pasteˡL {e₁ = refl} refl S = S

------------------------------------------------------------------------
-- R-type squares.

SqR : {X Y : Set} (R : X → Y) {b : Y} {a₁ a₂ : X} → b ≡ R a₁ → b ≡ R a₂ → a₁ ≡ a₂ → Set
SqR R Z Z' e = Z ∙ʳ ap R e ≡ Z'

module _ {X Y : Set} {R : X → Y} {b : Y} where

  pasteʳR : {a₁ a₂ a₃ : X} {Z₁ : b ≡ R a₁} {Z₂ : b ≡ R a₂} {Z₃ : b ≡ R a₃}
            {e₁ : a₁ ≡ a₂} {e₂ : a₂ ≡ a₃}
          → SqR R Z₁ Z₂ e₁ → SqR R Z₂ Z₃ e₂ → SqR R Z₁ Z₃ (e₁ ∙ʳ e₂)
  pasteʳR {e₂ = refl} S refl = S

  pasteˡR : {a₁ a₂ a₃ : X} {Z₁ : b ≡ R a₁} {Z₂ : b ≡ R a₂} {Z₃ : b ≡ R a₃}
            {e₁ : a₁ ≡ a₂} {e₂ : a₂ ≡ a₃}
          → SqR R Z₁ Z₂ e₁ → SqR R Z₂ Z₃ e₂ → SqR R Z₁ Z₃ (e₁ ∙ e₂)
  pasteˡR {e₁ = refl} refl S = S

------------------------------------------------------------------------
-- The translation of ap along a function c, given its translation T on
-- the fibres over the fixed strict points.

module _ {X Y X₀ Y₀ : Set} {L₁ : X → Y} {b₁ : Y} {L₀ : X₀ → Y₀} {b₀ : Y₀}
         (c : X → X₀) (T : {a : X} → L₁ a ≡ b₁ → L₀ (c a) ≡ b₀) where

  natTL : {a₁ a₂ : X} {Z₁ : L₁ a₁ ≡ b₁} {Z₂ : L₁ a₂ ≡ b₁} {e : a₁ ≡ a₂}
        → SqL L₁ Z₁ Z₂ e → SqL L₀ (T Z₁) (T Z₂) (ap c e)
  natTL {e = refl} refl = refl

module _ {X Y X₀ Y₀ : Set} {R₁ : X → Y} {b₁ : Y} {R₀ : X₀ → Y₀} {b₀ : Y₀}
         (c : X → X₀) (T : {a : X} → b₁ ≡ R₁ a → b₀ ≡ R₀ (c a)) where

  natTR : {a₁ a₂ : X} {Z₁ : b₁ ≡ R₁ a₁} {Z₂ : b₁ ≡ R₁ a₂} {e : a₁ ≡ a₂}
        → SqR R₁ Z₁ Z₂ e → SqR R₀ (T Z₁) (T Z₂) (ap c e)
  natTR {e = refl} refl = refl
