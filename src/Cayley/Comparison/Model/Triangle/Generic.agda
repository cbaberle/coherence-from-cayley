{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Outer equality between elements of different types, and congruences for Σ,
-- Π, identity types, and J over it.
--
-- Every comparison between the model and the naturality relations is stated
-- with this equality.
--
--   _≅ᶠ_           x ≅ᶠ y: a path of types and a path of values over it
--                  (DependentSide.Tower's outer equality;
--                  Evaluation.Generic's _≅ᶠ_ is over Syntax.Base's);
--   ΣC, ΠC, ≅pair, ≅app, ≅fst, ≅snd, ≅lam
--                  Σ and Π at related indices, and their terms;
--   ≡C, PO2C, reflC, JstdC, JRC
--                  identity types, PathOver2, refl, Jstd and JR at
--                  related arguments (paths related by ≅ and matched
--                  through hᶠ reflᶠ reflᶠ);
--   coeS≅          coercions along Syntax.Base's outer equality (Interp's
--                  and NatI's coercions).
--
-- Every such statement is a property (outer K), so each clause of the
-- induction is a congruence.  Σ and Π use funextᶠ (Evaluation.OuterFunext).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Generic where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
open import Agda.Primitive
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; coeᶠ ; symᶠ ; apᶠ)
import Cayley.Correctness.Syntax.Base as S
import Cayley.Correctness.Evaluation.OuterFunext as OF
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)

-- Heterogeneous outer equality over DependentSide.Tower's _≡ᶠ_ (the model
-- modules' equality; Evaluation.Generic's _≅ᶠ_ is over Syntax.Base's).
record _≅ᶠ_ {A B : Set} (x : A) (y : B) : SSet₁ where
  constructor hᶠ
  field
    tyᶠ : A ≡ᶠ B
    tmᶠ : coeᶠ tyᶠ x ≡ᶠ y
open _≅ᶠ_ public

private
  s→d : {ℓ : Level} {A : Set ℓ} {x y : A} → x S.≡ᶠ y → x ≡ᶠ y
  s→d S.reflᶠ = reflᶠ
  d→s : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ᶠ y → x S.≡ᶠ y
  d→s reflᶠ = S.reflᶠ

funextᶠ : {ℓ ℓ' : Level} {A : Set ℓ} {B : A → Set ℓ'} {f g : (a : A) → B a} → ((a : A) → f a ≡ᶠ g a) → f ≡ᶠ g
funextᶠ h = s→d (OF.funextᶠ (λ a → d→s (h a)))

-- Related indices: x ≅ᶠ x' between two index types.
Fam≅ : {X X' : Set} (Y : X → Set) (Y' : X' → Set) → SSet₁
Fam≅ {X} {X'} Y Y' = (x : X) (x' : X') → x ≅ᶠ x' → Y x ≡ᶠ Y' x'

fam≡ : {X : Set} {Y Y' : X → Set} → Fam≅ Y Y' → Y ≡ᶠ Y'
fam≡ h = funextᶠ (λ x → h x x (hᶠ reflᶠ reflᶠ))

≅refl : {X : Set} {x : X} → x ≅ᶠ x
≅refl = hᶠ reflᶠ reflᶠ

≅sym : {X X' : Set} {x : X} {x' : X'} → x ≅ᶠ x' → x' ≅ᶠ x
≅sym (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

≅tr : {X X' X'' : Set} {x : X} {x' : X'} {x'' : X''} → x ≅ᶠ x' → x' ≅ᶠ x'' → x ≅ᶠ x''
≅tr (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

≡≅ : {X : Set} {x y : X} → x ≡ᶠ y → x ≅ᶠ y
≡≅ reflᶠ = hᶠ reflᶠ reflᶠ

≅≡ : {X : Set} {x y : X} → x ≅ᶠ y → x ≡ᶠ y
≅≡ (hᶠ reflᶠ reflᶠ) = reflᶠ

coe≅ : {X Y : Set} (p : X ≡ᶠ Y) (x : X) → x ≅ᶠ coeᶠ p x
coe≅ reflᶠ x = hᶠ reflᶠ reflᶠ

-- CoeOf y x is y ≅ᶠ x, read the other way.
co≅ : {A B : Set} {y : B} {x : A} → CoeOf y x → x ≅ᶠ y
co≅ (cmk p e) = hᶠ p (symᶠ e)

-- Σ and Π over related indices.
ΣC : {X X' : Set} {Y : X → Set} {Y' : X' → Set} → X ≡ᶠ X' → Fam≅ Y Y' → Σ X Y ≡ᶠ Σ X' Y'
ΣC {X} reflᶠ h = apᶠ (Σ X) (fam≡ h)

ΠC : {X X' : Set} {Y : X → Set} {Y' : X' → Set} → X ≡ᶠ X' → Fam≅ Y Y' → ((x : X) → Y x) ≡ᶠ ((x' : X') → Y' x')
ΠC {X} reflᶠ h = apᶠ (λ F → (x : X) → F x) (fam≡ h)

private
  pairE : {X : Set} {Y Y' : X → Set} → Y ≡ᶠ Y' → {x : X} {y : Y x} {y' : Y' x} → y ≅ᶠ y' → _≅ᶠ_ {Σ X Y} {Σ X Y'} (x , y) (x , y')
  pairE reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  appE : {X : Set} {Y Y' : X → Set} → Y ≡ᶠ Y' → {f : (x : X) → Y x} {f' : (x : X) → Y' x} → f ≅ᶠ f' → (x : X) → f x ≅ᶠ f' x
  appE reflᶠ (hᶠ reflᶠ reflᶠ) x = hᶠ reflᶠ reflᶠ

  fstE : {X : Set} {Y Y' : X → Set} → Y ≡ᶠ Y' → {p : Σ X Y} {p' : Σ X Y'} → p ≅ᶠ p' → fst p ≅ᶠ fst p'
  fstE reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  sndE : {X : Set} {Y Y' : X → Set} → Y ≡ᶠ Y' → {p : Σ X Y} {p' : Σ X Y'} → p ≅ᶠ p' → snd p ≅ᶠ snd p'
  sndE reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

≅pair : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y')
        {x : X} {x' : X'} {y : Y x} {y' : Y' x'} → x ≅ᶠ x' → y ≅ᶠ y' → _≅ᶠ_ {Σ X Y} {Σ X' Y'} (x , y) (x' , y')
≅pair reflᶠ Q (hᶠ reflᶠ reflᶠ) yy = pairE (fam≡ Q) yy

≅app : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y')
       {f : (x : X) → Y x} {f' : (x' : X') → Y' x'} → f ≅ᶠ f' → {x : X} {x' : X'} → x ≅ᶠ x' → f x ≅ᶠ f' x'
≅app reflᶠ Q ff (hᶠ reflᶠ reflᶠ) = appE (fam≡ Q) ff _

≅fst : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y')
       {p : Σ X Y} {p' : Σ X' Y'} → p ≅ᶠ p' → fst p ≅ᶠ fst p'
≅fst reflᶠ Q pp = fstE (fam≡ Q) pp

≅snd : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y')
       {p : Σ X Y} {p' : Σ X' Y'} → p ≅ᶠ p' → snd p ≅ᶠ snd p'
≅snd reflᶠ Q pp = sndE (fam≡ Q) pp

-- λ over related domains: pointwise related results.
≅lam : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y')
       {f : (x : X) → Y x} {f' : (x' : X') → Y' x'} → ((x : X) (x' : X') → x ≅ᶠ x' → f x ≅ᶠ f' x') → f ≅ᶠ f'
≅lam {X} {Y = Y} reflᶠ Q {f} {f'} h = go (fam≡ Q) (funextᶠ (λ x → ≅≡' (fam≡ Q) (h x x (hᶠ reflᶠ reflᶠ))))
  where
    ≅≡' : {Y' : X → Set} (E : Y ≡ᶠ Y') {x : X} {y : Y x} {y' : Y' x} → y ≅ᶠ y' → coeᶠ (apᶠ (λ F → F x) E) y ≡ᶠ y'
    ≅≡' reflᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ
    go : {Y' : X → Set} (E : Y ≡ᶠ Y') {g : (x : X) → Y' x}
       → (λ x → coeᶠ (apᶠ (λ F → F x) E) (f x)) ≡ᶠ g → f ≅ᶠ g
    go reflᶠ reflᶠ = hᶠ reflᶠ reflᶠ

-- Inner paths between related points, and their types.
≡C : {X X' : Set} (P : X ≡ᶠ X') {x y : X} {x' y' : X'} → x ≅ᶠ x' → y ≅ᶠ y' → (x ≡ y) ≡ᶠ (x' ≡ y')
≡C reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

-- PathOver2 at related arguments.
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)

private
  fam2≡ : {A₁ A₂ : Set} {R R' : A₁ → A₂ → Set}
        → ((a₁ a₁' : A₁) (a₂ a₂' : A₂) → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → R a₁ a₂ ≡ᶠ R' a₁' a₂') → R ≡ᶠ R'
  fam2≡ Q = funextᶠ (λ a₁ → funextᶠ (λ a₂ → Q a₁ a₁ a₂ a₂ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)))

  po2 : {A₁ A₂ : Set} {R R' : A₁ → A₂ → Set} → R ≡ᶠ R' → {a₁ b₁ : A₁} {a₂ b₂ : A₂}
        {p₁ p₁' : a₁ ≡ b₁} {p₂ p₂' : a₂ ≡ b₂} → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂'
      → {rs : R a₁ a₂} {rs' : R' a₁ a₂} → rs ≅ᶠ rs' → {ru : R b₁ b₂} {ru' : R' b₁ b₂} → ru ≅ᶠ ru'
      → PathOver2 R p₁ p₂ rs ru ≡ᶠ PathOver2 R' p₁' p₂' rs' ru'
  po2 reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

PO2C : {A₁ A₁' A₂ A₂' : Set} (P₁ : A₁ ≡ᶠ A₁') (P₂ : A₂ ≡ᶠ A₂') {R : A₁ → A₂ → Set} {R' : A₁' → A₂' → Set}
       (Q : (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → R a₁ a₂ ≡ᶠ R' a₁' a₂')
       {a₁ b₁ : A₁} {a₂ b₂ : A₂} {a₁' b₁' : A₁'} {a₂' b₂' : A₂'}
     → a₁ ≅ᶠ a₁' → b₁ ≅ᶠ b₁' → a₂ ≅ᶠ a₂' → b₂ ≅ᶠ b₂'
     → {p₁ : a₁ ≡ b₁} {p₂ : a₂ ≡ b₂} {p₁' : a₁' ≡ b₁'} {p₂' : a₂' ≡ b₂'} → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂'
     → {rs : R a₁ a₂} {rs' : R' a₁' a₂'} → rs ≅ᶠ rs' → {ru : R b₁ b₂} {ru' : R' b₁' b₂'} → ru ≅ᶠ ru'
     → PathOver2 R p₁ p₂ rs ru ≡ᶠ PathOver2 R' p₁' p₂' rs' ru'
PO2C reflᶠ reflᶠ Q (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) pp₁ pp₂ rr uu =
  po2 (fam2≡ Q) pp₁ pp₂ rr uu

-- refl between related points.
reflC : {X X' : Set} (P : X ≡ᶠ X') {x : X} {x' : X'} → x ≅ᶠ x' → _≅ᶠ_ {x ≡ x} {x' ≡ x'} refl refl
reflC reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Jstd and JR at related arguments.
open import Cayley.Correctness.Syntax.Base using (Jstd)
open import Cayley.Correctness.Syntax.RelationalModel using (JR)

private
  fJ : {A : Set} {a : A} {C C' : (y : A) → a ≡ y → Set}
     → ((y y' : A) → y ≅ᶠ y' → (q : a ≡ y) (q' : a ≡ y') → q ≅ᶠ q' → C y q ≡ᶠ C' y' q') → C ≡ᶠ C'
  fJ Q = funextᶠ (λ y → funextᶠ (λ q → Q y y ≅refl q q ≅refl))

JstdC : {Z Z' : Set} → Z ≡ᶠ Z' → {z₀ : Z} {z₀' : Z'} → z₀ ≅ᶠ z₀' → {P : (z : Z) → z₀ ≡ z → Set} {P' : (z : Z') → z₀' ≡ z → Set}
      → ((y : Z) (y' : Z') → y ≅ᶠ y' → (q : z₀ ≡ y) (q' : z₀' ≡ y') → q ≅ᶠ q' → P y q ≡ᶠ P' y' q')
      → {d : P z₀ refl} {d' : P' z₀' refl} → d ≅ᶠ d' → {z : Z} {z' : Z'} → z ≅ᶠ z' → {q : z₀ ≡ z} {q' : z₀' ≡ z'} → q ≅ᶠ q'
      → Jstd P d q ≅ᶠ Jstd P' d' q'
JstdC reflᶠ (hᶠ reflᶠ reflᶠ) QP dd zz qq with fJ QP
JstdC reflᶠ (hᶠ reflᶠ reflᶠ) QP (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) | reflᶠ = hᶠ reflᶠ reflᶠ

private
  fJR : {A₁ A₂ : Set} {R : A₁ → A₂ → Set} {a₁ : A₁} {a₂ : A₂} {aᵣ : R a₁ a₂}
        {C₁ : (y : A₁) → a₁ ≡ y → Set} {C₂ : (y : A₂) → a₂ ≡ y → Set}
        {Cᵣ Cᵣ' : (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂)
                → PathOver2 R q₁ q₂ aᵣ yᵣ → C₁ y₁ q₁ → C₂ y₂ q₂ → Set}
      → ((y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
         (c₁ : C₁ y₁ q₁) (c₂ : C₂ y₂ q₂) → Cᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ ≡ᶠ Cᵣ' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂)
      → Cᵣ ≡ᶠ Cᵣ'
  fJR h = funextᶠ λ y₁ → funextᶠ λ y₂ → funextᶠ λ yᵣ → funextᶠ λ q₁ → funextᶠ λ q₂ → funextᶠ λ qᵣ →
          funextᶠ λ c₁ → funextᶠ λ c₂ → h y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂

  fR : {A₁ A₂ : Set} {R R' : A₁ → A₂ → Set}
     → ((a₁ a₁' : A₁) (a₂ a₂' : A₂) → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → R a₁ a₂ ≡ᶠ R' a₁' a₂') → R ≡ᶠ R'
  fR Q = funextᶠ (λ a₁ → funextᶠ (λ a₂ → Q a₁ a₁ a₂ a₂ ≅refl ≅refl))

-- JR at related data (all arguments related).
JRC : {A₁ A₁' A₂ A₂' : Set} → A₁ ≡ᶠ A₁' → A₂ ≡ᶠ A₂' → {R : A₁ → A₂ → Set} {R' : A₁' → A₂' → Set}
      (QR : (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → R a₁ a₂ ≡ᶠ R' a₁' a₂')
      {a₁ : A₁} {a₁' : A₁'} {a₂ : A₂} {a₂' : A₂'} → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂'
    → {aᵣ : R a₁ a₂} {aᵣ' : R' a₁' a₂'} → aᵣ ≅ᶠ aᵣ'
    → {C₁ : (y : A₁) → a₁ ≡ y → Set} {C₁' : (y : A₁') → a₁' ≡ y → Set}
      (QC₁ : (y : A₁) (y' : A₁') → y ≅ᶠ y' → (q : a₁ ≡ y) (q' : a₁' ≡ y') → q ≅ᶠ q' → C₁ y q ≡ᶠ C₁' y' q')
      {C₂ : (y : A₂) → a₂ ≡ y → Set} {C₂' : (y : A₂') → a₂' ≡ y → Set}
      (QC₂ : (y : A₂) (y' : A₂') → y ≅ᶠ y' → (q : a₂ ≡ y) (q' : a₂' ≡ y') → q ≅ᶠ q' → C₂ y q ≡ᶠ C₂' y' q')
      {Cᵣ : (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) → PathOver2 R q₁ q₂ aᵣ yᵣ → C₁ y₁ q₁ → C₂ y₂ q₂ → Set}
      {Cᵣ' : (y₁ : A₁') (y₂ : A₂') (yᵣ : R' y₁ y₂) (q₁ : a₁' ≡ y₁) (q₂ : a₂' ≡ y₂) → PathOver2 R' q₁ q₂ aᵣ' yᵣ → C₁' y₁ q₁ → C₂' y₂ q₂ → Set}
      (QCᵣ : (y₁ : A₁) (y₁' : A₁') → y₁ ≅ᶠ y₁' → (y₂ : A₂) (y₂' : A₂') → y₂ ≅ᶠ y₂'
           → (yᵣ : R y₁ y₂) (yᵣ' : R' y₁' y₂') → yᵣ ≅ᶠ yᵣ'
           → (q₁ : a₁ ≡ y₁) (q₁' : a₁' ≡ y₁') → q₁ ≅ᶠ q₁' → (q₂ : a₂ ≡ y₂) (q₂' : a₂' ≡ y₂') → q₂ ≅ᶠ q₂'
           → (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ) (qᵣ' : PathOver2 R' q₁' q₂' aᵣ' yᵣ') → qᵣ ≅ᶠ qᵣ'
           → (c₁ : C₁ y₁ q₁) (c₁' : C₁' y₁' q₁') → c₁ ≅ᶠ c₁' → (c₂ : C₂ y₂ q₂) (c₂' : C₂' y₂' q₂') → c₂ ≅ᶠ c₂'
           → Cᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ ≡ᶠ Cᵣ' y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂')
      {d₁ : C₁ a₁ refl} {d₁' : C₁' a₁' refl} {d₂ : C₂ a₂ refl} {d₂' : C₂' a₂' refl}
      {dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂} {dᵣ' : Cᵣ' a₁' a₂' aᵣ' refl refl refl d₁' d₂'}
    → d₁ ≅ᶠ d₁' → d₂ ≅ᶠ d₂' → dᵣ ≅ᶠ dᵣ'
    → {y₁ : A₁} {y₁' : A₁'} → y₁ ≅ᶠ y₁' → {y₂ : A₂} {y₂' : A₂'} → y₂ ≅ᶠ y₂'
    → {yᵣ : R y₁ y₂} {yᵣ' : R' y₁' y₂'} → yᵣ ≅ᶠ yᵣ'
    → {q₁ : a₁ ≡ y₁} {q₁' : a₁' ≡ y₁'} → q₁ ≅ᶠ q₁' → {q₂ : a₂ ≡ y₂} {q₂' : a₂' ≡ y₂'} → q₂ ≅ᶠ q₂'
    → {qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ} {qᵣ' : PathOver2 R' q₁' q₂' aᵣ' yᵣ'} → qᵣ ≅ᶠ qᵣ'
    → JR R aᵣ C₁ C₂ Cᵣ dᵣ q₁ q₂ qᵣ ≅ᶠ JR R' aᵣ' C₁' C₂' Cᵣ' dᵣ' q₁' q₂' qᵣ'
JRC reflᶠ reflᶠ QR (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) ea QC₁ QC₂ QCᵣ e₁ e₂ eᵣ ey₁ ey₂ ey eq₁ eq₂ eq with fR QR | fJ QC₁ | fJ QC₂
JRC reflᶠ reflᶠ QR (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) QC₁ QC₂ QCᵣ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) eᵣ
    (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) eq | reflᶠ | reflᶠ | reflᶠ
  with fJR (λ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ → QCᵣ y₁ y₁ ≅refl y₂ y₂ ≅refl yᵣ yᵣ ≅refl q₁ q₁ ≅refl q₂ q₂ ≅refl qᵣ qᵣ ≅refl c₁ c₁ ≅refl c₂ c₂ ≅refl)
JRC reflᶠ reflᶠ QR (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) QC₁ QC₂ QCᵣ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
    (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) | reflᶠ | reflᶠ | reflᶠ | reflᶠ = hᶠ reflᶠ reflᶠ

-- Coercions along Syntax.Base's outer equality (Interp's and NatI's).
coeS≅ : {X Y : Set} (p : X S.≡ᶠ Y) (x : X) → x ≅ᶠ S.coeᶠ p x
coeS≅ S.reflᶠ x = hᶠ reflᶠ reflᶠ
