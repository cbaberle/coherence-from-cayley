{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At identity towers, naturality relations along composable maps compose and
-- divide uniquely, if the relations of arrows do.
--
-- The setting is that of the ternary relation (Triangles.Main): three
-- naturality relations N₁₂, N₂₃, and N₁₃ along ι₁, ι₂, and ι₂ ∘ ι₁, and a
-- ternary letter relation Tl.  We assume, at the letters:
--
--   TlC  given s₁₂, s₂₃, the composites (s₁₃, Tl s₁₂ s₂₃ s₁₃) form a
--        contractible type, and
--   TlD  given s₁₂, s₁₃, the quotients (s₂₃, Tl s₁₂ s₂₃ s₁₃) do,
--
-- then the same holds at every identity tower t : Tw r A, over every
-- triangle γᵀ of points:
--
--   twCD t γᵀ : C13 (⟦ A ⟧Tᵀ γᵀ) × D23 (⟦ A ⟧Tᵀ γᵀ)
--
--   C13   a 1→2 and a 2→3 witness have a unique 1→3 witness with a ternary
--         one;
--   D23   a 1→2 and a 1→3 witness have a unique 2→3 witness with a ternary
--         one.
--
-- This is what a square of peels needs at the bodies of the cells: the
-- composite of two naturality relations (C), and the relation along one side
-- of a square from the other three (D, with the 1→2 side an isomorphism onto
-- its image).
--
-- By induction on the tower: hom from TlC, TlD after path induction on
-- the object paths and their triangles; Id by IdCo, IdDi (a Σ of a path
-- and a PO3 is a path in the Σ over the ternary relation, which is
-- contractible); conversions by outer K.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.IdentityTowers where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ)
open Syntax
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Correctness.Syntax.RelationalModel using (RelF ; rx ; PathOver2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3 ; TriF ; rxT)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)

------------------------------------------------------------------------
-- Contractibility.

contr-≃ : {A B : Set} → A ≃ B → isContr B → isContr A
contr-≃ e (b , k) = inv e b , λ a → ap (inv e) (k (fst e a)) ∙ inv-η e a

contr-path : {X : Set} → isContr X → (x y : X) → isContr (x ≡ y)
contr-path {X} (c , k) x y = (sym (k x) ∙ k y) , J'
  where
    J' : (p : x ≡ y) → sym (k x) ∙ k y ≡ p
    J' refl = ∙-invˡ (k x)

------------------------------------------------------------------------
-- Two out of three, for one ternary relation.

C13 : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set} → Tri R₁₂ R₂₃ R₁₃ → Set
C13 {A₁} {A₂} {A₃} {R₁₂} {R₂₃} {R₁₃} T =
  (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) (r₁₂ : R₁₂ a₁ a₂) (r₂₃ : R₂₃ a₂ a₃) → isContr (Σ (R₁₃ a₁ a₃) (T a₁ a₂ a₃ r₁₂ r₂₃))

D23 : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set} → Tri R₁₂ R₂₃ R₁₃ → Set
D23 {A₁} {A₂} {A₃} {R₁₂} {R₂₃} {R₁₃} T =
  (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) (r₁₂ : R₁₂ a₁ a₂) (r₁₃ : R₁₃ a₁ a₃) → isContr (Σ (R₂₃ a₂ a₃) (λ r₂₃ → T a₁ a₂ a₃ r₁₂ r₂₃ r₁₃))

module _ {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set} where

  module _ (T : Tri R₁₂ R₂₃ R₁₃) {s₁ : A₁} {s₂ : A₂} {s₃ : A₃}
           (rs₁₂ : R₁₂ s₁ s₂) (rs₂₃ : R₂₃ s₂ s₃) (rs₁₃ : R₁₃ s₁ s₃) (rsᵀ : T s₁ s₂ s₃ rs₁₂ rs₂₃ rs₁₃) where

    -- A path and a PO3 over refl, refl, refl, refl, refl is a path in the
    -- Σ over the 1→3 side.
    poC : (ru₁₃ : R₁₃ s₁ s₃) (ruᵀ : T s₁ s₂ s₃ rs₁₂ rs₂₃ ru₁₃)
        → Σ (rs₁₃ ≡ ru₁₃) (λ q → PO3 T {a₁₂ = rs₁₂} {b₁₂ = rs₁₂} {a₂₃ = rs₂₃} {b₂₃ = rs₂₃} refl refl refl refl refl q rsᵀ ruᵀ)
        ≃ _≡_ {A = Σ (R₁₃ s₁ s₃) (T s₁ s₂ s₃ rs₁₂ rs₂₃)} (rs₁₃ , rsᵀ) (ru₁₃ , ruᵀ)
    poC ru₁₃ ruᵀ = f , qinv→isEquiv g gf fg
      where
        f : Σ (rs₁₃ ≡ ru₁₃) (λ q → PO3 T refl refl refl refl refl q rsᵀ ruᵀ) → _≡_ {A = Σ (R₁₃ s₁ s₃) (T s₁ s₂ s₃ rs₁₂ rs₂₃)} (rs₁₃ , rsᵀ) (ru₁₃ , ruᵀ)
        f (refl , refl) = refl
        g : _≡_ {A = Σ (R₁₃ s₁ s₃) (T s₁ s₂ s₃ rs₁₂ rs₂₃)} (rs₁₃ , rsᵀ) (ru₁₃ , ruᵀ) → Σ (rs₁₃ ≡ ru₁₃) (λ q → PO3 T refl refl refl refl refl q rsᵀ ruᵀ)
        g refl = refl , refl
        gf : (x : Σ (rs₁₃ ≡ ru₁₃) (λ q → PO3 T refl refl refl refl refl q rsᵀ ruᵀ)) → g (f x) ≡ x
        gf (refl , refl) = refl
        fg : (y : _≡_ {A = Σ (R₁₃ s₁ s₃) (T s₁ s₂ s₃ rs₁₂ rs₂₃)} (rs₁₃ , rsᵀ) (ru₁₃ , ruᵀ)) → f (g y) ≡ y
        fg refl = refl

    -- The same over the 2→3 side.
    poD : (ru₂₃ : R₂₃ s₂ s₃) (ruᵀ : T s₁ s₂ s₃ rs₁₂ ru₂₃ rs₁₃)
        → Σ (rs₂₃ ≡ ru₂₃) (λ q → PO3 T {a₁₂ = rs₁₂} {b₁₂ = rs₁₂} {a₁₃ = rs₁₃} {b₁₃ = rs₁₃} refl refl refl refl q refl rsᵀ ruᵀ)
        ≃ _≡_ {A = Σ (R₂₃ s₂ s₃) (λ r₂₃ → T s₁ s₂ s₃ rs₁₂ r₂₃ rs₁₃)} (rs₂₃ , rsᵀ) (ru₂₃ , ruᵀ)
    poD ru₂₃ ruᵀ = f , qinv→isEquiv g gf fg
      where
        f : Σ (rs₂₃ ≡ ru₂₃) (λ q → PO3 T refl refl refl refl q refl rsᵀ ruᵀ) → _≡_ {A = Σ (R₂₃ s₂ s₃) (λ r₂₃ → T s₁ s₂ s₃ rs₁₂ r₂₃ rs₁₃)} (rs₂₃ , rsᵀ) (ru₂₃ , ruᵀ)
        f (refl , refl) = refl
        g : _≡_ {A = Σ (R₂₃ s₂ s₃) (λ r₂₃ → T s₁ s₂ s₃ rs₁₂ r₂₃ rs₁₃)} (rs₂₃ , rsᵀ) (ru₂₃ , ruᵀ) → Σ (rs₂₃ ≡ ru₂₃) (λ q → PO3 T refl refl refl refl q refl rsᵀ ruᵀ)
        g refl = refl , refl
        gf : (x : Σ (rs₂₃ ≡ ru₂₃) (λ q → PO3 T refl refl refl refl q refl rsᵀ ruᵀ)) → g (f x) ≡ x
        gf (refl , refl) = refl
        fg : (y : _≡_ {A = Σ (R₂₃ s₂ s₃) (λ r₂₃ → T s₁ s₂ s₃ rs₁₂ r₂₃ rs₁₃)} (rs₂₃ , rsᵀ) (ru₂₃ , ruᵀ)) → f (g y) ≡ y
        fg refl = refl

  -- Identity types: two out of three lifts to PO3 over PathOver2.
  IdCo : (T : Tri R₁₂ R₂₃ R₁₃) → C13 T
      → {s₁ u₁ : A₁} {s₂ u₂ : A₂} {s₃ u₃ : A₃} (rs₁₂ : R₁₂ s₁ s₂) (rs₂₃ : R₂₃ s₂ s₃) (rs₁₃ : R₁₃ s₁ s₃) (rsᵀ : T s₁ s₂ s₃ rs₁₂ rs₂₃ rs₁₃)
        (ru₁₂ : R₁₂ u₁ u₂) (ru₂₃ : R₂₃ u₂ u₃) (ru₁₃ : R₁₃ u₁ u₃) (ruᵀ : T u₁ u₂ u₃ ru₁₂ ru₂₃ ru₁₃)
      → C13 {R₁₂ = λ p₁ p₂ → PathOver2 R₁₂ p₁ p₂ rs₁₂ ru₁₂} {R₂₃ = λ p₂ p₃ → PathOver2 R₂₃ p₂ p₃ rs₂₃ ru₂₃}
            {R₁₃ = λ p₁ p₃ → PathOver2 R₁₃ p₁ p₃ rs₁₃ ru₁₃} (λ p₁ p₂ p₃ q₁₂ q₂₃ q₁₃ → PO3 T p₁ p₂ p₃ q₁₂ q₂₃ q₁₃ rsᵀ ruᵀ)
  IdCo T c rs₁₂ rs₂₃ rs₁₃ rsᵀ _ _ ru₁₃ ruᵀ refl refl refl refl refl =
    contr-≃ (poC T rs₁₂ rs₂₃ rs₁₃ rsᵀ ru₁₃ ruᵀ) (contr-path (c _ _ _ rs₁₂ rs₂₃) (rs₁₃ , rsᵀ) (ru₁₃ , ruᵀ))

  IdDi : (T : Tri R₁₂ R₂₃ R₁₃) → D23 T
      → {s₁ u₁ : A₁} {s₂ u₂ : A₂} {s₃ u₃ : A₃} (rs₁₂ : R₁₂ s₁ s₂) (rs₂₃ : R₂₃ s₂ s₃) (rs₁₃ : R₁₃ s₁ s₃) (rsᵀ : T s₁ s₂ s₃ rs₁₂ rs₂₃ rs₁₃)
        (ru₁₂ : R₁₂ u₁ u₂) (ru₂₃ : R₂₃ u₂ u₃) (ru₁₃ : R₁₃ u₁ u₃) (ruᵀ : T u₁ u₂ u₃ ru₁₂ ru₂₃ ru₁₃)
      → D23 {R₁₂ = λ p₁ p₂ → PathOver2 R₁₂ p₁ p₂ rs₁₂ ru₁₂} {R₂₃ = λ p₂ p₃ → PathOver2 R₂₃ p₂ p₃ rs₂₃ ru₂₃}
            {R₁₃ = λ p₁ p₃ → PathOver2 R₁₃ p₁ p₃ rs₁₃ ru₁₃} (λ p₁ p₂ p₃ q₁₂ q₂₃ q₁₃ → PO3 T p₁ p₂ p₃ q₁₂ q₂₃ q₁₃ rsᵀ ruᵀ)
  IdDi T d rs₁₂ rs₂₃ rs₁₃ rsᵀ _ ru₂₃ _ ruᵀ refl refl refl refl refl =
    contr-≃ (poD T rs₁₂ rs₂₃ rs₁₃ rsᵀ ru₂₃ ruᵀ) (contr-path (d _ _ _ rs₁₂ rs₁₃) (rs₂₃ , rsᵀ) (ru₂₃ , ruᵀ))

------------------------------------------------------------------------
-- Conversions, by outer K.

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

  convCD : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂) (P₃ : F₃ ≡ᶠ G₃)
           {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
           {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
           (P₁₂ : RA₁₂ ≡ᶠ rx P₁ P₂ RB₁₂) (P₂₃ : RA₂₃ ≡ᶠ rx P₂ P₃ RB₂₃) (P₁₃ : RA₁₃ ≡ᶠ rx P₁ P₃ RB₁₃)
           {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} (Pᵀ : TA ≡ᶠ rxT P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ TB)
           (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₁₂ : X₁₂ x₁ x₂) (x₂₃ : X₂₃ x₂ x₃) (x₁₃ : X₁₃ x₁ x₃) (xᵀ : Xᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃)
         → (C13 (TA x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) × D23 (TA x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
         → (C13 (TB x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) × D23 (TB x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
  convCD reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ cd = cd

------------------------------------------------------------------------
-- The induction on identity towers.

module SqTw {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
       (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
       (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
       (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
       (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
       (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
            → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
       (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
       (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
            → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
       (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
       (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
             → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
       (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
       (Tlm : (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
              {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
              {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
              {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
            → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
            → Tl a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
                    (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃))
       -- two out of three at the letters
       (TlC : (a b : Ob₁) → C13 (Tl a b))
       (TlD : (a b : Ob₁) → D23 (Tl a b)) where

  open NatTri ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm public

  homCD : {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} {x₃ y₃ : Ob₃}
          (px₁₂ : ι₁ x₁ ≡ x₂) (px₂₃ : ι₂ x₂ ≡ x₃) (px₁₃ : ι₂ (ι₁ x₁) ≡ x₃) (pxᵀ : TriO px₁₂ px₂₃ px₁₃)
          (py₁₂ : ι₁ y₁ ≡ y₂) (py₂₃ : ι₂ y₂ ≡ y₃) (py₁₃ : ι₂ (ι₁ y₁) ≡ y₃) (pyᵀ : TriO py₁₂ py₂₃ py₁₃)
        → C13 {R₁₂ = N₁₂.homN px₁₂ py₁₂} {R₂₃ = N₂₃.homN px₂₃ py₂₃} {R₁₃ = N₁₃.homN px₁₃ py₁₃} (homT px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ)
        × D23 {R₁₂ = N₁₂.homN px₁₂ py₁₂} {R₂₃ = N₂₃.homN px₂₃ py₂₃} {R₁₃ = N₁₃.homN px₁₃ py₁₃} (homT px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ)
  homCD {x} {y} refl refl _ refl refl refl _ refl = TlC x y , TlD x y

  twCD : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
         {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃} (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
       → C13 (⟦ A ⟧Tᵀ γᵀ) × D23 (⟦ A ⟧Tᵀ γᵀ)
  twCD (twHom c d _) {γ₁₂ = γ₁₂} {γ₂₃} {γ₁₃} γᵀ =
    homCD (N₁₂.⟦ c ⟧oᴺ γ₁₂) (N₂₃.⟦ c ⟧oᴺ γ₂₃) (N₁₃.⟦ c ⟧oᴺ γ₁₃) (⟦ c ⟧oᵀ γᵀ)
          (N₁₂.⟦ d ⟧oᴺ γ₁₂) (N₂₃.⟦ d ⟧oᴺ γ₂₃) (N₁₃.⟦ d ⟧oᴺ γ₁₃) (⟦ d ⟧oᵀ γᵀ)
  twCD (twId {A} t s u) {γ₁₂ = γ₁₂} {γ₂₃} {γ₁₃} γᵀ =
      IdCo (⟦ A ⟧Tᵀ γᵀ) (fst (twCD t γᵀ))
          (N₁₂.⟦ s ⟧tᴺ γ₁₂) (N₂₃.⟦ s ⟧tᴺ γ₂₃) (N₁₃.⟦ s ⟧tᴺ γ₁₃) (⟦ s ⟧tᵀ γᵀ)
          (N₁₂.⟦ u ⟧tᴺ γ₁₂) (N₂₃.⟦ u ⟧tᴺ γ₂₃) (N₁₃.⟦ u ⟧tᴺ γ₁₃) (⟦ u ⟧tᵀ γᵀ)
    , IdDi (⟦ A ⟧Tᵀ γᵀ) (snd (twCD t γᵀ))
          (N₁₂.⟦ s ⟧tᴺ γ₁₂) (N₂₃.⟦ s ⟧tᴺ γ₂₃) (N₁₃.⟦ s ⟧tᴺ γ₁₃) (⟦ s ⟧tᵀ γᵀ)
          (N₁₂.⟦ u ⟧tᴺ γ₁₂) (N₂₃.⟦ u ⟧tᴺ γ₂₃) (N₁₃.⟦ u ⟧tᴺ γ₁₃) (⟦ u ⟧tᵀ γᵀ)
  twCD {Γ} (twConv {A} {A'} e t) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ =
    convCD {Xᵀ = ⟦ Γ ⟧Cᵀ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I₃.⟦ e ⟧≈ N₁₂.⟦ e ⟧≈ᴺ N₂₃.⟦ e ⟧≈ᴺ N₁₃.⟦ e ⟧≈ᴺ ⟦ e ⟧≈ᵀ
           γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ (twCD t γᵀ)
