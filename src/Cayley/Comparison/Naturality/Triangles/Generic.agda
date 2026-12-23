{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Generic notions and lemmas for a ternary relation that lies over three
-- binary relations, as used for a composite of two maps of graphs.
--
-- The naturality relations (NatI) along ι₁, along ι₂, and along ι₂ ∘ ι₁ are
-- compared by a ternary relation (NatTri, Triangles.Main).  This module
-- holds the part of that construction that mentions neither objects nor
-- arrows.
--
-- Three interpretations I₁, I₂, I₃, three binary relations N₁₂, N₂₃,
-- N₁₃ (NatI along ι₁, ι₂ and ι₂ ∘ ι₁), and over them a ternary relation:
-- a value is related in seven components
--
--   a₁, a₂, a₃,   a₁₂ : N₁₂ a₁ a₂,  a₂₃ : N₂₃ a₂ a₃,  a₁₃ : N₁₃ a₁ a₃,
--   aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃,
--
-- over a ternary relation of points (Tri, TriF).  Syntax.RelationalModel's
-- generic layer with two sides replaced by seven:
--
--   Tri, TriF, rxT, hapT    ternary relations, families of them over a
--                           ternary relation of points, their reindexing
--                           along outer equalities of the six lower
--                           families, and pointwise application;
--   TmT, coeTT, SubT, coeST, ΣT   related values, maps, extension;
--   PO3, JT                 paths over six paths, and J on all of them;
--   the conversion lemmas (Syntax.RelationalModel's list, without ΠC,
--   unlam-ΠC and JN, which are in Triangles.Pi and Triangles.J, and without
--   those that mention objects, in Triangles.Objects).  Every model's
--   equalities are arguments, matched on reflᶠ (outer K), the conclusions of
--   the six lower models last, so these lemmas never mention
--   Syntax.RelationalModel's lemmas.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Triangles.Generic where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel

------------------------------------------------------------------------
-- Ternary relations, paths over them, and J.

Tri : {A₁ A₂ A₃ : Set} → (A₁ → A₂ → Set) → (A₂ → A₃ → Set) → (A₁ → A₃ → Set) → Set₁
Tri {A₁} {A₂} {A₃} A₁₂ A₂₃ A₁₃ = (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) → A₁₂ a₁ a₂ → A₂₃ a₂ a₃ → A₁₃ a₁ a₃ → Set

PO3 : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (Aᵀ : Tri A₁₂ A₂₃ A₁₃)
      {a₁ b₁ : A₁} {a₂ b₂ : A₂} {a₃ b₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {b₁₂ : A₁₂ b₁ b₂} {a₂₃ : A₂₃ a₂ a₃} {b₂₃ : A₂₃ b₂ b₃}
      {a₁₃ : A₁₃ a₁ a₃} {b₁₃ : A₁₃ b₁ b₃} (p₁ : a₁ ≡ b₁) (p₂ : a₂ ≡ b₂) (p₃ : a₃ ≡ b₃)
    → PathOver2 A₁₂ p₁ p₂ a₁₂ b₁₂ → PathOver2 A₂₃ p₂ p₃ a₂₃ b₂₃ → PathOver2 A₁₃ p₁ p₃ a₁₃ b₁₃
    → Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ → Aᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ → Set
PO3 Aᵀ refl refl refl refl refl refl r s = r ≡ s

JT : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (Aᵀ : Tri A₁₂ A₂₃ A₁₃)
     {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃} (aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
     (C₁ : (z : A₁) → a₁ ≡ z → Set) (C₂ : (z : A₂) → a₂ ≡ z → Set) (C₃ : (z : A₃) → a₃ ≡ z → Set)
     (C₁₂ : (z₁ : A₁) (z₂ : A₂) (z₁₂ : A₁₂ z₁ z₂) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) → PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂ → C₁ z₁ r₁ → C₂ z₂ r₂ → Set)
     (C₂₃ : (z₂ : A₂) (z₃ : A₃) (z₂₃ : A₂₃ z₂ z₃) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) → PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃ → C₂ z₂ r₂ → C₃ z₃ r₃ → Set)
     (C₁₃ : (z₁ : A₁) (z₃ : A₃) (z₁₃ : A₁₃ z₁ z₃) (r₁ : a₁ ≡ z₁) (r₃ : a₃ ≡ z₃) → PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃ → C₁ z₁ r₁ → C₃ z₃ r₃ → Set)
     (Cᵀ : (z₁ : A₁) (z₂ : A₂) (z₃ : A₃) (z₁₂ : A₁₂ z₁ z₂) (z₂₃ : A₂₃ z₂ z₃) (z₁₃ : A₁₃ z₁ z₃) (zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
           (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
           (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) → PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ
         → (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) (c₃ : C₃ z₃ r₃) → C₁₂ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → C₂₃ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃
         → C₁₃ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → Set)
     {d₁ : C₁ a₁ refl} {d₂ : C₂ a₂ refl} {d₃ : C₃ a₃ refl}
     {d₁₂ : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁ d₂} {d₂₃ : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂ d₃} {d₁₃ : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁ d₃}
     (dᵀ : Cᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁ d₂ d₃ d₁₂ d₂₃ d₁₃)
     {z₁ : A₁} {z₂ : A₂} {z₃ : A₃} {z₁₂ : A₁₂ z₁ z₂} {z₂₃ : A₂₃ z₂ z₃} {z₁₃ : A₁₃ z₁ z₃} {zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃}
     (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
     (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ)
   → Cᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ (Jstd C₁ d₁ r₁) (Jstd C₂ d₂ r₂) (Jstd C₃ d₃ r₃)
        (JR A₁₂ a₁₂ C₁ C₂ C₁₂ d₁₂ r₁ r₂ r₁₂) (JR A₂₃ a₂₃ C₂ C₃ C₂₃ d₂₃ r₂ r₃ r₂₃) (JR A₁₃ a₁₃ C₁ C₃ C₁₃ d₁₃ r₁ r₃ r₁₃)
JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ refl refl refl refl refl refl refl = dᵀ

------------------------------------------------------------------------
-- Ternary families over a ternary relation of points.

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} where

  TriF : Tri X₁₂ X₂₃ X₁₃ → (F₁ : X₁ → Set) (F₂ : X₂ → Set) (F₃ : X₃ → Set)
       → RelF X₁₂ F₁ F₂ → RelF X₂₃ F₂ F₃ → RelF X₁₃ F₁ F₃ → Set₁
  TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃ =
    (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₁₂ : X₁₂ x₁ x₂) (x₂₃ : X₂₃ x₂ x₃) (x₁₃ : X₁₃ x₁ x₃) → Xᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
    → Tri (R₁₂ x₁ x₂ x₁₂) (R₂₃ x₂ x₃ x₂₃) (R₁₃ x₁ x₃ x₁₃)

  rxT : {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set}
        {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃}
        {R₁₂' : RelF X₁₂ G₁ G₂} {R₂₃' : RelF X₂₃ G₂ G₃} {R₁₃' : RelF X₁₃ G₁ G₃}
        (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂) (P₃ : F₃ ≡ᶠ G₃)
        (P₁₂ : R₁₂ ≡ᶠ rx P₁ P₂ R₁₂') (P₂₃ : R₂₃ ≡ᶠ rx P₂ P₃ R₂₃') (P₁₃ : R₁₃ ≡ᶠ rx P₁ P₃ R₁₃')
      → TriF Xᵀ G₁ G₂ G₃ R₁₂' R₂₃' R₁₃' → TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃
  rxT P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ T x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ =
    T x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (coeᶠ (hap P₁ x₁) a₁) (coeᶠ (hap P₂ x₂) a₂) (coeᶠ (hap P₃ x₃) a₃)
      (coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ a₁ a₂) a₁₂) (coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ a₂ a₃) a₂₃) (coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ a₁ a₃) a₁₃)

  hapT : {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set}
         {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃} {T T' : TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃}
       → T ≡ᶠ T' → (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₁₂ : X₁₂ x₁ x₂) (x₂₃ : X₂₃ x₂ x₃) (x₁₃ : X₁₃ x₁ x₃)
         (xᵀ : Xᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃) (a₁ : F₁ x₁) (a₂ : F₂ x₂) (a₃ : F₃ x₃)
         (a₁₂ : R₁₂ x₁ x₂ x₁₂ a₁ a₂) (a₂₃ : R₂₃ x₂ x₃ x₂₃ a₂ a₃) (a₁₃ : R₁₃ x₁ x₃ x₁₃ a₁ a₃)
       → T x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ ≡ᶠ T' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃
  hapT reflᶠ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ = reflᶠ

  -- Related values of terms, and their transport.
  TmT : (Xᵀ : Tri X₁₂ X₂₃ X₁₃) {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set}
        {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃} → TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃
      → (s₁ : (x : X₁) → F₁ x) (s₂ : (x : X₂) → F₂ x) (s₃ : (x : X₃) → F₃ x)
      → TmR X₁₂ R₁₂ s₁ s₂ → TmR X₂₃ R₂₃ s₂ s₃ → TmR X₁₃ R₁₃ s₁ s₃ → Set
  TmT Xᵀ T s₁ s₂ s₃ s₁₂ s₂₃ s₁₃ =
    (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₁₂ : X₁₂ x₁ x₂) (x₂₃ : X₂₃ x₂ x₃) (x₁₃ : X₁₃ x₁ x₃) (xᵀ : Xᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃)
    → T x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃)

  coeTT : {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set}
          {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃} {T : TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃}
          {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x} {s₃ t₃ : (x : X₃) → F₃ x}
          {s₁₂ : TmR X₁₂ R₁₂ s₁ s₂} {t₁₂ : TmR X₁₂ R₁₂ t₁ t₂} {s₂₃ : TmR X₂₃ R₂₃ s₂ s₃} {t₂₃ : TmR X₂₃ R₂₃ t₂ t₃}
          {s₁₃ : TmR X₁₃ R₁₃ s₁ s₃} {t₁₃ : TmR X₁₃ R₁₃ t₁ t₃}
          (S₁ : s₁ ≡ᶠ t₁) (S₂ : s₂ ≡ᶠ t₂) (S₃ : s₃ ≡ᶠ t₃) (S₁₂ : coeT {Xᵣ = X₁₂} {R = R₁₂} S₁ S₂ s₁₂ ≡ᶠ t₁₂)
          (S₂₃ : coeT {Xᵣ = X₂₃} {R = R₂₃} S₂ S₃ s₂₃ ≡ᶠ t₂₃) (S₁₃ : coeT {Xᵣ = X₁₃} {R = R₁₃} S₁ S₃ s₁₃ ≡ᶠ t₁₃)
        → TmT Xᵀ T s₁ s₂ s₃ s₁₂ s₂₃ s₁₃ → TmT Xᵀ T t₁ t₂ t₃ t₁₂ t₂₃ t₁₃
  coeTT reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

  -- Context extension.
  ΣT : (Xᵀ : Tri X₁₂ X₂₃ X₁₃) {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set}
       {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃}
     → TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃ → Tri (ΣR X₁₂ R₁₂) (ΣR X₂₃ R₂₃) (ΣR X₁₃ R₁₃)
  ΣT Xᵀ T y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ =
    Σ (Xᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃))
      (λ xᵀ → T (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) xᵀ (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃))

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} where

  -- The based path space of a point of a family (Γ ▷ A ▷ IdV A a).
  BPT : (Xᵀ : Tri X₁₂ X₂₃ X₁₃) {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set}
        {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃} (T : TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃)
        {a₁ : (x : X₁) → F₁ x} {a₂ : (x : X₂) → F₂ x} {a₃ : (x : X₃) → F₃ x}
        {a₁₂ : TmR X₁₂ R₁₂ a₁ a₂} {a₂₃ : TmR X₂₃ R₂₃ a₂ a₃} {a₁₃ : TmR X₁₃ R₁₃ a₁ a₃} → TmT Xᵀ T a₁ a₂ a₃ a₁₂ a₂₃ a₁₃
      → Tri (ΣR (ΣR X₁₂ R₁₂) (λ x₁ x₂ x₁₂ q₁ q₂ → PathOver2 (R₁₂ (fst x₁) (fst x₂) (fst x₁₂)) q₁ q₂ (a₁₂ (fst x₁) (fst x₂) (fst x₁₂)) (snd x₁₂)))
            (ΣR (ΣR X₂₃ R₂₃) (λ x₂ x₃ x₂₃ q₂ q₃ → PathOver2 (R₂₃ (fst x₂) (fst x₃) (fst x₂₃)) q₂ q₃ (a₂₃ (fst x₂) (fst x₃) (fst x₂₃)) (snd x₂₃)))
            (ΣR (ΣR X₁₃ R₁₃) (λ x₁ x₃ x₁₃ q₁ q₃ → PathOver2 (R₁₃ (fst x₁) (fst x₃) (fst x₁₃)) q₁ q₃ (a₁₃ (fst x₁) (fst x₃) (fst x₁₃)) (snd x₁₃)))
  BPT Xᵀ T aᵀ = ΣT (ΣT Xᵀ T) (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ →
                  PO3 (T (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)) q₁ q₂ q₃ q₁₂ q₂₃ q₁₃
                      (aᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)) (snd yᵀ))

-- Related maps of points.
module _ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set}
         {Y₁₂ : Y₁ → Y₂ → Set} {Y₂₃ : Y₂ → Y₃ → Set} {Y₁₃ : Y₁ → Y₃ → Set} where

  SubT : Tri X₁₂ X₂₃ X₁₃ → Tri Y₁₂ Y₂₃ Y₁₃ → (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂) (f₃ : X₃ → Y₃)
       → SubR X₁₂ Y₁₂ f₁ f₂ → SubR X₂₃ Y₂₃ f₂ f₃ → SubR X₁₃ Y₁₃ f₁ f₃ → Set
  SubT Xᵀ Yᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ =
    (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₁₂ : X₁₂ x₁ x₂) (x₂₃ : X₂₃ x₂ x₃) (x₁₃ : X₁₃ x₁ x₃) → Xᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
    → Yᵀ (f₁ x₁) (f₂ x₂) (f₃ x₃) (f₁₂ x₁ x₂ x₁₂) (f₂₃ x₂ x₃ x₂₃) (f₁₃ x₁ x₃ x₁₃)

  coeST : {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {Yᵀ : Tri Y₁₂ Y₂₃ Y₁₃} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} {f₃ g₃ : X₃ → Y₃}
          {f₁₂ : SubR X₁₂ Y₁₂ f₁ f₂} {g₁₂ : SubR X₁₂ Y₁₂ g₁ g₂} {f₂₃ : SubR X₂₃ Y₂₃ f₂ f₃} {g₂₃ : SubR X₂₃ Y₂₃ g₂ g₃}
          {f₁₃ : SubR X₁₃ Y₁₃ f₁ f₃} {g₁₃ : SubR X₁₃ Y₁₃ g₁ g₃}
          (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (P₃ : f₃ ≡ᶠ g₃) (P₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} P₁ P₂ f₁₂ ≡ᶠ g₁₂)
          (P₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} P₂ P₃ f₂₃ ≡ᶠ g₂₃) (P₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} P₁ P₃ f₁₃ ≡ᶠ g₁₃)
        → SubT Xᵀ Yᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ → SubT Xᵀ Yᵀ g₁ g₂ g₃ g₁₂ g₂₃ g₁₃
  coeST reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

------------------------------------------------------------------------
-- Type conversions.

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

  symR3 : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set} (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (p₃ : F₃ ≡ᶠ G₃)
          {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
          {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
          (p₁₂ : RA₁₂ ≡ᶠ rx p₁ p₂ RB₁₂) (p₂₃ : RA₂₃ ≡ᶠ rx p₂ p₃ RB₂₃) (p₁₃ : RA₁₃ ≡ᶠ rx p₁ p₃ RB₁₃)
          (q₁₂ : RB₁₂ ≡ᶠ rx (symᶠ p₁) (symᶠ p₂) RA₁₂) (q₂₃ : RB₂₃ ≡ᶠ rx (symᶠ p₂) (symᶠ p₃) RA₂₃) (q₁₃ : RB₁₃ ≡ᶠ rx (symᶠ p₁) (symᶠ p₃) RA₁₃)
          {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
        → TA ≡ᶠ rxT p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ TB → TB ≡ᶠ rxT (symᶠ p₁) (symᶠ p₂) (symᶠ p₃) q₁₂ q₂₃ q₁₃ TA
  symR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  trR3 : {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set} {F₃ G₃ L₃ : X₃ → Set}
         (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (p₃ : F₃ ≡ᶠ G₃) (q₁ : G₁ ≡ᶠ L₁) (q₂ : G₂ ≡ᶠ L₂) (q₃ : G₃ ≡ᶠ L₃)
         {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
         {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
         {RC₁₂ : RelF X₁₂ L₁ L₂} {RC₂₃ : RelF X₂₃ L₂ L₃} {RC₁₃ : RelF X₁₃ L₁ L₃}
         (p₁₂ : RA₁₂ ≡ᶠ rx p₁ p₂ RB₁₂) (p₂₃ : RA₂₃ ≡ᶠ rx p₂ p₃ RB₂₃) (p₁₃ : RA₁₃ ≡ᶠ rx p₁ p₃ RB₁₃)
         (q₁₂ : RB₁₂ ≡ᶠ rx q₁ q₂ RC₁₂) (q₂₃ : RB₂₃ ≡ᶠ rx q₂ q₃ RC₂₃) (q₁₃ : RB₁₃ ≡ᶠ rx q₁ q₃ RC₁₃)
         (t₁₂ : RA₁₂ ≡ᶠ rx (trᶠ p₁ q₁) (trᶠ p₂ q₂) RC₁₂) (t₂₃ : RA₂₃ ≡ᶠ rx (trᶠ p₂ q₂) (trᶠ p₃ q₃) RC₂₃)
         (t₁₃ : RA₁₃ ≡ᶠ rx (trᶠ p₁ q₁) (trᶠ p₃ q₃) RC₁₃)
         {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} {TC : TriF Xᵀ L₁ L₂ L₃ RC₁₂ RC₂₃ RC₁₃}
       → TA ≡ᶠ rxT p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ TB → TB ≡ᶠ rxT q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ TC
       → TA ≡ᶠ rxT (trᶠ p₁ q₁) (trᶠ p₂ q₂) (trᶠ p₃ q₃) t₁₂ t₂₃ t₁₃ TC
  trR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (The ternary IdC is lazy, as Interp's: see the model.)
  IdCR3 : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂) (P₃ : F₃ ≡ᶠ G₃)
          {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
          {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
          (P₁₂ : RA₁₂ ≡ᶠ rx P₁ P₂ RB₁₂) (P₂₃ : RA₂₃ ≡ᶠ rx P₂ P₃ RB₂₃) (P₁₃ : RA₁₃ ≡ᶠ rx P₁ P₃ RB₁₃)
          {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} (Pᵀ : TA ≡ᶠ rxT P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ TB)
          {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x} {s₃ t₃ : (x : X₃) → F₃ x}
          {s₁' t₁' : (x : X₁) → G₁ x} {s₂' t₂' : (x : X₂) → G₂ x} {s₃' t₃' : (x : X₃) → G₃ x}
          {s₁₂ : TmR X₁₂ RA₁₂ s₁ s₂} {t₁₂ : TmR X₁₂ RA₁₂ t₁ t₂} {s₂₃ : TmR X₂₃ RA₂₃ s₂ s₃} {t₂₃ : TmR X₂₃ RA₂₃ t₂ t₃}
          {s₁₃ : TmR X₁₃ RA₁₃ s₁ s₃} {t₁₃ : TmR X₁₃ RA₁₃ t₁ t₃}
          {s₁₂' : TmR X₁₂ RB₁₂ s₁' s₂'} {t₁₂' : TmR X₁₂ RB₁₂ t₁' t₂'} {s₂₃' : TmR X₂₃ RB₂₃ s₂' s₃'} {t₂₃' : TmR X₂₃ RB₂₃ t₂' t₃'}
          {s₁₃' : TmR X₁₃ RB₁₃ s₁' s₃'} {t₁₃' : TmR X₁₃ RB₁₃ t₁' t₃'}
          {sᵀ : TmT Xᵀ TA s₁ s₂ s₃ s₁₂ s₂₃ s₁₃} {tᵀ : TmT Xᵀ TA t₁ t₂ t₃ t₁₂ t₂₃ t₁₃}
          {sᵀ' : TmT Xᵀ TB s₁' s₂' s₃' s₁₂' s₂₃' s₁₃'} {tᵀ' : TmT Xᵀ TB t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
          (S₁ : (λ x → coeᶠ (hap P₁ x) (s₁ x)) ≡ᶠ s₁') (S₂ : (λ x → coeᶠ (hap P₂ x) (s₂ x)) ≡ᶠ s₂')
          (S₃ : (λ x → coeᶠ (hap P₃ x) (s₃ x)) ≡ᶠ s₃')
          (S₁₂ : coeT {R = RB₁₂} S₁ S₂ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (s₁ x₁) (s₂ x₂)) (s₁₂ x₁ x₂ x₁₂)) ≡ᶠ s₁₂')
          (S₂₃ : coeT {R = RB₂₃} S₂ S₃ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (s₂ x₂) (s₃ x₃)) (s₂₃ x₂ x₃ x₂₃)) ≡ᶠ s₂₃')
          (S₁₃ : coeT {R = RB₁₃} S₁ S₃ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (s₁ x₁) (s₃ x₃)) (s₁₃ x₁ x₃ x₁₃)) ≡ᶠ s₁₃')
          (Sᵀ : coeTT {T = TB} S₁ S₂ S₃ S₁₂ S₂₃ S₁₃
                      (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Pᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (s₁ x₁) (s₂ x₂) (s₃ x₃)
                                                          (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃))
                                                     (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) ≡ᶠ sᵀ')
          (T₁ : (λ x → coeᶠ (hap P₁ x) (t₁ x)) ≡ᶠ t₁') (T₂ : (λ x → coeᶠ (hap P₂ x) (t₂ x)) ≡ᶠ t₂')
          (T₃ : (λ x → coeᶠ (hap P₃ x) (t₃ x)) ≡ᶠ t₃')
          (T₁₂ : coeT {R = RB₁₂} T₁ T₂ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂)) ≡ᶠ t₁₂')
          (T₂₃ : coeT {R = RB₂₃} T₂ T₃ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃)) ≡ᶠ t₂₃')
          (T₁₃ : coeT {R = RB₁₃} T₁ T₃ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃)) ≡ᶠ t₁₃')
          (Tᵀ : coeTT {T = TB} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃
                      (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Pᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃)
                                                          (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃))
                                                     (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) ≡ᶠ tᵀ')
          (L₁ : (λ x → s₁ x ≡ t₁ x) ≡ᶠ (λ x → s₁' x ≡ t₁' x)) (L₂ : (λ x → s₂ x ≡ t₂ x) ≡ᶠ (λ x → s₂' x ≡ t₂' x))
          (L₃ : (λ x → s₃ x ≡ t₃ x) ≡ᶠ (λ x → s₃' x ≡ t₃' x))
          (L₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ x → s₁ x ≡ t₁ x) (λ x → s₂ x ≡ t₂ x)}
                      (λ x₁ x₂ x₁₂ p₁ p₂ → PathOver2 (RA₁₂ x₁ x₂ x₁₂) p₁ p₂ (s₁₂ x₁ x₂ x₁₂) (t₁₂ x₁ x₂ x₁₂))
                      (rx L₁ L₂ (λ x₁ x₂ x₁₂ p₁ p₂ → PathOver2 (RB₁₂ x₁ x₂ x₁₂) p₁ p₂ (s₁₂' x₁ x₂ x₁₂) (t₁₂' x₁ x₂ x₁₂))))
          (L₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ x → s₂ x ≡ t₂ x) (λ x → s₃ x ≡ t₃ x)}
                      (λ x₂ x₃ x₂₃ p₂ p₃ → PathOver2 (RA₂₃ x₂ x₃ x₂₃) p₂ p₃ (s₂₃ x₂ x₃ x₂₃) (t₂₃ x₂ x₃ x₂₃))
                      (rx L₂ L₃ (λ x₂ x₃ x₂₃ p₂ p₃ → PathOver2 (RB₂₃ x₂ x₃ x₂₃) p₂ p₃ (s₂₃' x₂ x₃ x₂₃) (t₂₃' x₂ x₃ x₂₃))))
          (L₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ x → s₁ x ≡ t₁ x) (λ x → s₃ x ≡ t₃ x)}
                      (λ x₁ x₃ x₁₃ p₁ p₃ → PathOver2 (RA₁₃ x₁ x₃ x₁₃) p₁ p₃ (s₁₃ x₁ x₃ x₁₃) (t₁₃ x₁ x₃ x₁₃))
                      (rx L₁ L₃ (λ x₁ x₃ x₁₃ p₁ p₃ → PathOver2 (RB₁₃ x₁ x₃ x₁₃) p₁ p₃ (s₁₃' x₁ x₃ x₁₃) (t₁₃' x₁ x₃ x₁₃))))
        → (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ →
             PO3 (TA x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
          ≡ᶠ rxT L₁ L₂ L₃ L₁₂ L₂₃ L₁₃
                 (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ →
                    PO3 (TB x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ (sᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (tᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
  IdCR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- Along a substitution (Y: its domain Δ, X: its codomain Γ).
module _ {Y₁ Y₂ Y₃ X₁ X₂ X₃ : Set} {Y₁₂ : Y₁ → Y₂ → Set} {Y₂₃ : Y₂ → Y₃ → Set} {Y₁₃ : Y₁ → Y₃ → Set}
         {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Yᵀ : Tri Y₁₂ Y₂₃ Y₁₃} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

  subR3 : (s₁ : Y₁ → X₁) (s₂ : Y₂ → X₂) (s₃ : Y₃ → X₃) (s₁₂ : SubR Y₁₂ X₁₂ s₁ s₂) (s₂₃ : SubR Y₂₃ X₂₃ s₂ s₃) (s₁₃ : SubR Y₁₃ X₁₃ s₁ s₃)
          (sᵀ : SubT Yᵀ Xᵀ s₁ s₂ s₃ s₁₂ s₂₃ s₁₃)
          {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set} (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (p₃ : F₃ ≡ᶠ G₃)
          {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
          {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
          (p₁₂ : RA₁₂ ≡ᶠ rx p₁ p₂ RB₁₂) (p₂₃ : RA₂₃ ≡ᶠ rx p₂ p₃ RB₂₃) (p₁₃ : RA₁₃ ≡ᶠ rx p₁ p₃ RB₁₃)
          (q₁₂ : _≡ᶠ_ {A = RelF Y₁₂ (λ y → F₁ (s₁ y)) (λ y → F₂ (s₂ y))} (λ y₁ y₂ y₁₂ → RA₁₂ (s₁ y₁) (s₂ y₂) (s₁₂ y₁ y₂ y₁₂))
                   (rx (apᶠ (λ F y → F (s₁ y)) p₁) (apᶠ (λ F y → F (s₂ y)) p₂) (λ y₁ y₂ y₁₂ → RB₁₂ (s₁ y₁) (s₂ y₂) (s₁₂ y₁ y₂ y₁₂))))
          (q₂₃ : _≡ᶠ_ {A = RelF Y₂₃ (λ y → F₂ (s₂ y)) (λ y → F₃ (s₃ y))} (λ y₂ y₃ y₂₃ → RA₂₃ (s₂ y₂) (s₃ y₃) (s₂₃ y₂ y₃ y₂₃))
                   (rx (apᶠ (λ F y → F (s₂ y)) p₂) (apᶠ (λ F y → F (s₃ y)) p₃) (λ y₂ y₃ y₂₃ → RB₂₃ (s₂ y₂) (s₃ y₃) (s₂₃ y₂ y₃ y₂₃))))
          (q₁₃ : _≡ᶠ_ {A = RelF Y₁₃ (λ y → F₁ (s₁ y)) (λ y → F₃ (s₃ y))} (λ y₁ y₃ y₁₃ → RA₁₃ (s₁ y₁) (s₃ y₃) (s₁₃ y₁ y₃ y₁₃))
                   (rx (apᶠ (λ F y → F (s₁ y)) p₁) (apᶠ (λ F y → F (s₃ y)) p₃) (λ y₁ y₃ y₁₃ → RB₁₃ (s₁ y₁) (s₃ y₃) (s₁₃ y₁ y₃ y₁₃))))
          {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
        → TA ≡ᶠ rxT p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ TB
        → (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA (s₁ y₁) (s₂ y₂) (s₃ y₃) (s₁₂ y₁ y₂ y₁₂) (s₂₃ y₂ y₃ y₂₃) (s₁₃ y₁ y₃ y₁₃) (sᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
          ≡ᶠ rxT {Xᵀ = Yᵀ} (apᶠ (λ F y → F (s₁ y)) p₁) (apᶠ (λ F y → F (s₂ y)) p₂) (apᶠ (λ F y → F (s₃ y)) p₃) q₁₂ q₂₃ q₁₃
                 (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TB (s₁ y₁) (s₂ y₂) (s₃ y₃) (s₁₂ y₁ y₂ y₁₂) (s₂₃ y₂ y₃ y₂₃) (s₁₃ y₁ y₃ y₁₃) (sᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
  subR3 s₁ s₂ s₃ s₁₂ s₂₃ s₁₃ sᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  sR3 : (FA₁ : X₁ → Set) (FA₂ : X₂ → Set) (FA₃ : X₃ → Set) (RA₁₂ : RelF X₁₂ FA₁ FA₂) (RA₂₃ : RelF X₂₃ FA₂ FA₃) (RA₁₃ : RelF X₁₃ FA₁ FA₃)
        (TA : TriF Xᵀ FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃)
        {f₁ g₁ : Y₁ → X₁} {f₂ g₂ : Y₂ → X₂} {f₃ g₃ : Y₃ → X₃} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂) (p₃ : f₃ ≡ᶠ g₃)
        {σ₁₂ : SubR Y₁₂ X₁₂ f₁ f₂} {τ₁₂ : SubR Y₁₂ X₁₂ g₁ g₂} {σ₂₃ : SubR Y₂₃ X₂₃ f₂ f₃} {τ₂₃ : SubR Y₂₃ X₂₃ g₂ g₃}
        {σ₁₃ : SubR Y₁₃ X₁₃ f₁ f₃} {τ₁₃ : SubR Y₁₃ X₁₃ g₁ g₃}
        (e₁₂ : coeS {Xᵣ = Y₁₂} {Yᵣ = X₁₂} p₁ p₂ σ₁₂ ≡ᶠ τ₁₂) (e₂₃ : coeS {Xᵣ = Y₂₃} {Yᵣ = X₂₃} p₂ p₃ σ₂₃ ≡ᶠ τ₂₃)
        (e₁₃ : coeS {Xᵣ = Y₁₃} {Yᵣ = X₁₃} p₁ p₃ σ₁₃ ≡ᶠ τ₁₃)
        (q₁₂ : _≡ᶠ_ {A = RelF Y₁₂ (λ y → FA₁ (f₁ y)) (λ y → FA₂ (f₂ y))} (λ y₁ y₂ y₁₂ → RA₁₂ (f₁ y₁) (f₂ y₂) (σ₁₂ y₁ y₂ y₁₂))
                 (rx (apᶠ (λ f γ → FA₁ (f γ)) p₁) (apᶠ (λ f γ → FA₂ (f γ)) p₂) (λ y₁ y₂ y₁₂ → RA₁₂ (g₁ y₁) (g₂ y₂) (τ₁₂ y₁ y₂ y₁₂))))
        (q₂₃ : _≡ᶠ_ {A = RelF Y₂₃ (λ y → FA₂ (f₂ y)) (λ y → FA₃ (f₃ y))} (λ y₂ y₃ y₂₃ → RA₂₃ (f₂ y₂) (f₃ y₃) (σ₂₃ y₂ y₃ y₂₃))
                 (rx (apᶠ (λ f γ → FA₂ (f γ)) p₂) (apᶠ (λ f γ → FA₃ (f γ)) p₃) (λ y₂ y₃ y₂₃ → RA₂₃ (g₂ y₂) (g₃ y₃) (τ₂₃ y₂ y₃ y₂₃))))
        (q₁₃ : _≡ᶠ_ {A = RelF Y₁₃ (λ y → FA₁ (f₁ y)) (λ y → FA₃ (f₃ y))} (λ y₁ y₃ y₁₃ → RA₁₃ (f₁ y₁) (f₃ y₃) (σ₁₃ y₁ y₃ y₁₃))
                 (rx (apᶠ (λ f γ → FA₁ (f γ)) p₁) (apᶠ (λ f γ → FA₃ (f γ)) p₃) (λ y₁ y₃ y₁₃ → RA₁₃ (g₁ y₁) (g₃ y₃) (τ₁₃ y₁ y₃ y₁₃))))
        {σᵀ : SubT Yᵀ Xᵀ f₁ f₂ f₃ σ₁₂ σ₂₃ σ₁₃} {τᵀ : SubT Yᵀ Xᵀ g₁ g₂ g₃ τ₁₂ τ₂₃ τ₁₃}
      → coeST {Xᵀ = Yᵀ} {Yᵀ = Xᵀ} p₁ p₂ p₃ e₁₂ e₂₃ e₁₃ σᵀ ≡ᶠ τᵀ
      → (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA (f₁ y₁) (f₂ y₂) (f₃ y₃) (σ₁₂ y₁ y₂ y₁₂) (σ₂₃ y₂ y₃ y₂₃) (σ₁₃ y₁ y₃ y₁₃) (σᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
        ≡ᶠ rxT {Xᵀ = Yᵀ} (apᶠ (λ f γ → FA₁ (f γ)) p₁) (apᶠ (λ f γ → FA₂ (f γ)) p₂) (apᶠ (λ f γ → FA₃ (f γ)) p₃) q₁₂ q₂₃ q₁₃
               (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA (g₁ y₁) (g₂ y₂) (g₃ y₃) (τ₁₂ y₁ y₂ y₁₂) (τ₂₃ y₂ y₃ y₂₃) (τ₁₃ y₁ y₃ y₁₃) (τᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
  sR3 FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃ TA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- The shape of the Π clauses.

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  ΠR' : {F₁ : X₁ → Set} {F₂ : X₂ → Set} (RA : RelF Xᵣ F₁ F₂) {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
      → RelF (ΣR Xᵣ RA) G₁ G₂ → RelF Xᵣ (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))
  ΠR' {F₁} {F₂} RA RB x₁ x₂ xᵣ f₁ f₂ =
    (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

  ΠTᶠ : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set} {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
        (TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃) {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set} {G₃ : Σ X₃ F₃ → Set}
        {RB₁₂ : RelF (ΣR X₁₂ RA₁₂) G₁ G₂} {RB₂₃ : RelF (ΣR X₂₃ RA₂₃) G₂ G₃} {RB₁₃ : RelF (ΣR X₁₃ RA₁₃) G₁ G₃}
      → TriF (ΣT Xᵀ TA) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃
      → TriF Xᵀ (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a)) (λ x → (a : F₃ x) → G₃ (x , a))
             (ΠR' RA₁₂ RB₁₂) (ΠR' RA₂₃ RB₂₃) (ΠR' RA₁₃ RB₁₃)
  ΠTᶠ {F₁} {F₂} {F₃} {RA₁₂} {RA₂₃} {RA₁₃} TA TB x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ =
    (a₁ : F₁ x₁) (a₂ : F₂ x₂) (a₃ : F₃ x₃) (a₁₂ : RA₁₂ x₁ x₂ x₁₂ a₁ a₂) (a₂₃ : RA₂₃ x₂ x₃ x₂₃ a₂ a₃) (a₁₃ : RA₁₃ x₁ x₃ x₁₃ a₁ a₃)
    (aᵀ : TA x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
    → TB (x₁ , a₁) (x₂ , a₂) (x₃ , a₃) (x₁₂ , a₁₂) (x₂₃ , a₂₃) (x₁₃ , a₁₃) (xᵀ , aᵀ) (f₁ a₁) (f₂ a₂) (f₃ a₃)
         (f₁₂ a₁ a₂ a₁₂) (f₂₃ a₂ a₃ a₂₃) (f₁₃ a₁ a₃ a₁₃)

------------------------------------------------------------------------
-- Substitution conversions.

module _ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set}
         {Y₁₂ : Y₁ → Y₂ → Set} {Y₂₃ : Y₂ → Y₃ → Set} {Y₁₃ : Y₁ → Y₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {Yᵀ : Tri Y₁₂ Y₂₃ Y₁₃} where

  symS3 : {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} {f₃ g₃ : X₃ → Y₃} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (P₃ : f₃ ≡ᶠ g₃)
          {σ₁₂ : SubR X₁₂ Y₁₂ f₁ f₂} {τ₁₂ : SubR X₁₂ Y₁₂ g₁ g₂} {σ₂₃ : SubR X₂₃ Y₂₃ f₂ f₃} {τ₂₃ : SubR X₂₃ Y₂₃ g₂ g₃}
          {σ₁₃ : SubR X₁₃ Y₁₃ f₁ f₃} {τ₁₃ : SubR X₁₃ Y₁₃ g₁ g₃}
          (E₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} P₁ P₂ σ₁₂ ≡ᶠ τ₁₂) (E₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} P₂ P₃ σ₂₃ ≡ᶠ τ₂₃)
          (E₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} P₁ P₃ σ₁₃ ≡ᶠ τ₁₃)
          (F₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} (symᶠ P₁) (symᶠ P₂) τ₁₂ ≡ᶠ σ₁₂) (F₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} (symᶠ P₂) (symᶠ P₃) τ₂₃ ≡ᶠ σ₂₃)
          (F₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} (symᶠ P₁) (symᶠ P₃) τ₁₃ ≡ᶠ σ₁₃)
          {σᵀ : SubT Xᵀ Yᵀ f₁ f₂ f₃ σ₁₂ σ₂₃ σ₁₃} {τᵀ : SubT Xᵀ Yᵀ g₁ g₂ g₃ τ₁₂ τ₂₃ τ₁₃}
        → coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} P₁ P₂ P₃ E₁₂ E₂₃ E₁₃ σᵀ ≡ᶠ τᵀ
        → coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} (symᶠ P₁) (symᶠ P₂) (symᶠ P₃) F₁₂ F₂₃ F₁₃ τᵀ ≡ᶠ σᵀ
  symS3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E = symᶠ E

  trS3 : {f₁ g₁ h₁ : X₁ → Y₁} {f₂ g₂ h₂ : X₂ → Y₂} {f₃ g₃ h₃ : X₃ → Y₃}
         (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (P₃ : f₃ ≡ᶠ g₃) (Q₁ : g₁ ≡ᶠ h₁) (Q₂ : g₂ ≡ᶠ h₂) (Q₃ : g₃ ≡ᶠ h₃)
         {σ₁₂ : SubR X₁₂ Y₁₂ f₁ f₂} {τ₁₂ : SubR X₁₂ Y₁₂ g₁ g₂} {ρ₁₂ : SubR X₁₂ Y₁₂ h₁ h₂}
         {σ₂₃ : SubR X₂₃ Y₂₃ f₂ f₃} {τ₂₃ : SubR X₂₃ Y₂₃ g₂ g₃} {ρ₂₃ : SubR X₂₃ Y₂₃ h₂ h₃}
         {σ₁₃ : SubR X₁₃ Y₁₃ f₁ f₃} {τ₁₃ : SubR X₁₃ Y₁₃ g₁ g₃} {ρ₁₃ : SubR X₁₃ Y₁₃ h₁ h₃}
         (E₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} P₁ P₂ σ₁₂ ≡ᶠ τ₁₂) (E₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} P₂ P₃ σ₂₃ ≡ᶠ τ₂₃)
         (E₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} P₁ P₃ σ₁₃ ≡ᶠ τ₁₃)
         (F₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} Q₁ Q₂ τ₁₂ ≡ᶠ ρ₁₂) (F₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} Q₂ Q₃ τ₂₃ ≡ᶠ ρ₂₃)
         (F₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} Q₁ Q₃ τ₁₃ ≡ᶠ ρ₁₃)
         (G₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) σ₁₂ ≡ᶠ ρ₁₂)
         (G₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} (trᶠ P₂ Q₂) (trᶠ P₃ Q₃) σ₂₃ ≡ᶠ ρ₂₃)
         (G₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} (trᶠ P₁ Q₁) (trᶠ P₃ Q₃) σ₁₃ ≡ᶠ ρ₁₃)
         {σᵀ : SubT Xᵀ Yᵀ f₁ f₂ f₃ σ₁₂ σ₂₃ σ₁₃} {τᵀ : SubT Xᵀ Yᵀ g₁ g₂ g₃ τ₁₂ τ₂₃ τ₁₃} {ρᵀ : SubT Xᵀ Yᵀ h₁ h₂ h₃ ρ₁₂ ρ₂₃ ρ₁₃}
       → coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} P₁ P₂ P₃ E₁₂ E₂₃ E₁₃ σᵀ ≡ᶠ τᵀ → coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} Q₁ Q₂ Q₃ F₁₂ F₂₃ F₁₃ τᵀ ≡ᶠ ρᵀ
       → coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) (trᶠ P₃ Q₃) G₁₂ G₂₃ G₁₃ σᵀ ≡ᶠ ρᵀ
  trS3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  ,CR3 : (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set) (FA₃ : Y₃ → Set) (RA₁₂ : RelF Y₁₂ FA₁ FA₂) (RA₂₃ : RelF Y₂₃ FA₂ FA₃) (RA₁₃ : RelF Y₁₃ FA₁ FA₃)
         (TA : TriF Yᵀ FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃)
         {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} {f₃ g₃ : X₃ → Y₃} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (P₃ : f₃ ≡ᶠ g₃)
         {σ₁₂ : SubR X₁₂ Y₁₂ f₁ f₂} {τ₁₂ : SubR X₁₂ Y₁₂ g₁ g₂} {σ₂₃ : SubR X₂₃ Y₂₃ f₂ f₃} {τ₂₃ : SubR X₂₃ Y₂₃ g₂ g₃}
         {σ₁₃ : SubR X₁₃ Y₁₃ f₁ f₃} {τ₁₃ : SubR X₁₃ Y₁₃ g₁ g₃}
         (P₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} P₁ P₂ σ₁₂ ≡ᶠ τ₁₂) (P₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} P₂ P₃ σ₂₃ ≡ᶠ τ₂₃)
         (P₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} P₁ P₃ σ₁₃ ≡ᶠ τ₁₃)
         {σᵀ : SubT Xᵀ Yᵀ f₁ f₂ f₃ σ₁₂ σ₂₃ σ₁₃} {τᵀ : SubT Xᵀ Yᵀ g₁ g₂ g₃ τ₁₂ τ₂₃ τ₁₃}
         (Pᵀ : coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ σᵀ ≡ᶠ τᵀ)
         -- the coercions along [≈s] e, in the lower models and in the ternary one
         (D₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ x → FA₁ (f₁ x)) (λ x → FA₂ (f₂ x))} (λ x₁ x₂ x₁₂ → RA₁₂ (f₁ x₁) (f₂ x₂) (σ₁₂ x₁ x₂ x₁₂))
                   (rx (apᶠ (λ f γ → FA₁ (f γ)) P₁) (apᶠ (λ f γ → FA₂ (f γ)) P₂) (λ x₁ x₂ x₁₂ → RA₁₂ (g₁ x₁) (g₂ x₂) (τ₁₂ x₁ x₂ x₁₂))))
         (D₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ x → FA₂ (f₂ x)) (λ x → FA₃ (f₃ x))} (λ x₂ x₃ x₂₃ → RA₂₃ (f₂ x₂) (f₃ x₃) (σ₂₃ x₂ x₃ x₂₃))
                   (rx (apᶠ (λ f γ → FA₂ (f γ)) P₂) (apᶠ (λ f γ → FA₃ (f γ)) P₃) (λ x₂ x₃ x₂₃ → RA₂₃ (g₂ x₂) (g₃ x₃) (τ₂₃ x₂ x₃ x₂₃))))
         (D₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ x → FA₁ (f₁ x)) (λ x → FA₃ (f₃ x))} (λ x₁ x₃ x₁₃ → RA₁₃ (f₁ x₁) (f₃ x₃) (σ₁₃ x₁ x₃ x₁₃))
                   (rx (apᶠ (λ f γ → FA₁ (f γ)) P₁) (apᶠ (λ f γ → FA₃ (f γ)) P₃) (λ x₁ x₃ x₁₃ → RA₁₃ (g₁ x₁) (g₃ x₃) (τ₁₃ x₁ x₃ x₁₃))))
         (Dᵀ : (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (f₁ x₁) (f₂ x₂) (f₃ x₃) (σ₁₂ x₁ x₂ x₁₂) (σ₂₃ x₂ x₃ x₂₃) (σ₁₃ x₁ x₃ x₁₃) (σᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
               ≡ᶠ rxT {Xᵀ = Xᵀ} (apᶠ (λ f γ → FA₁ (f γ)) P₁) (apᶠ (λ f γ → FA₂ (f γ)) P₂) (apᶠ (λ f γ → FA₃ (f γ)) P₃) D₁₂ D₂₃ D₁₃
                      (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (g₁ x₁) (g₂ x₂) (g₃ x₃) (τ₁₂ x₁ x₂ x₁₂) (τ₂₃ x₂ x₃ x₂₃) (τ₁₃ x₁ x₃ x₁₃) (τᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
         {t₁ : (x : X₁) → FA₁ (f₁ x)} {t₂ : (x : X₂) → FA₂ (f₂ x)} {t₃ : (x : X₃) → FA₃ (f₃ x)}
         {t₁' : (x : X₁) → FA₁ (g₁ x)} {t₂' : (x : X₂) → FA₂ (g₂ x)} {t₃' : (x : X₃) → FA₃ (g₃ x)}
         (T₁ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₁ (f γ)) P₁) x) (t₁ x)) ≡ᶠ t₁')
         (T₂ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₂ (f γ)) P₂) x) (t₂ x)) ≡ᶠ t₂')
         (T₃ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₃ (f γ)) P₃) x) (t₃ x)) ≡ᶠ t₃')
         {t₁₂ : TmR X₁₂ (λ x₁ x₂ x₁₂ → RA₁₂ (f₁ x₁) (f₂ x₂) (σ₁₂ x₁ x₂ x₁₂)) t₁ t₂}
         {t₂₃ : TmR X₂₃ (λ x₂ x₃ x₂₃ → RA₂₃ (f₂ x₂) (f₃ x₃) (σ₂₃ x₂ x₃ x₂₃)) t₂ t₃}
         {t₁₃ : TmR X₁₃ (λ x₁ x₃ x₁₃ → RA₁₃ (f₁ x₁) (f₃ x₃) (σ₁₃ x₁ x₃ x₁₃)) t₁ t₃}
         {t₁₂' : TmR X₁₂ (λ x₁ x₂ x₁₂ → RA₁₂ (g₁ x₁) (g₂ x₂) (τ₁₂ x₁ x₂ x₁₂)) t₁' t₂'}
         {t₂₃' : TmR X₂₃ (λ x₂ x₃ x₂₃ → RA₂₃ (g₂ x₂) (g₃ x₃) (τ₂₃ x₂ x₃ x₂₃)) t₂' t₃'}
         {t₁₃' : TmR X₁₃ (λ x₁ x₃ x₁₃ → RA₁₃ (g₁ x₁) (g₃ x₃) (τ₁₃ x₁ x₃ x₁₃)) t₁' t₃'}
         (T₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → RA₁₂ (g₁ x₁) (g₂ x₂) (τ₁₂ x₁ x₂ x₁₂)} T₁ T₂
                     (λ x₁ x₂ x₁₂ → coeᶠ (hap5 D₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂)) ≡ᶠ t₁₂')
         (T₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → RA₂₃ (g₂ x₂) (g₃ x₃) (τ₂₃ x₂ x₃ x₂₃)} T₂ T₃
                     (λ x₂ x₃ x₂₃ → coeᶠ (hap5 D₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃)) ≡ᶠ t₂₃')
         (T₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → RA₁₃ (g₁ x₁) (g₃ x₃) (τ₁₃ x₁ x₃ x₁₃)} T₁ T₃
                     (λ x₁ x₃ x₁₃ → coeᶠ (hap5 D₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃)) ≡ᶠ t₁₃')
         {tᵀ : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (f₁ x₁) (f₂ x₂) (f₃ x₃) (σ₁₂ x₁ x₂ x₁₂) (σ₂₃ x₂ x₃ x₂₃) (σ₁₃ x₁ x₃ x₁₃) (σᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
                  t₁ t₂ t₃ t₁₂ t₂₃ t₁₃}
         {tᵀ' : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (g₁ x₁) (g₂ x₂) (g₃ x₃) (τ₁₂ x₁ x₂ x₁₂) (τ₂₃ x₂ x₃ x₂₃) (τ₁₃ x₁ x₃ x₁₃) (τᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
                   t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
         (Tᵀ : coeTT {Xᵀ = Xᵀ} {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (g₁ x₁) (g₂ x₂) (g₃ x₃) (τ₁₂ x₁ x₂ x₁₂) (τ₂₃ x₂ x₃ x₂₃) (τ₁₃ x₁ x₃ x₁₃) (τᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)}
                     T₁ T₂ T₃ T₁₂ T₂₃ T₁₃
                     (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Dᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃) (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃))
                                                        (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) ≡ᶠ tᵀ')
         (L₁ : (λ x → f₁ x , t₁ x) ≡ᶠ (λ x → g₁ x , t₁' x)) (L₂ : (λ x → f₂ x , t₂ x) ≡ᶠ (λ x → g₂ x , t₂' x))
         (L₃ : (λ x → f₃ x , t₃ x) ≡ᶠ (λ x → g₃ x , t₃' x))
         (L₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = ΣR Y₁₂ RA₁₂} L₁ L₂ (λ x₁ x₂ x₁₂ → σ₁₂ x₁ x₂ x₁₂ , t₁₂ x₁ x₂ x₁₂) ≡ᶠ (λ x₁ x₂ x₁₂ → τ₁₂ x₁ x₂ x₁₂ , t₁₂' x₁ x₂ x₁₂))
         (L₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = ΣR Y₂₃ RA₂₃} L₂ L₃ (λ x₂ x₃ x₂₃ → σ₂₃ x₂ x₃ x₂₃ , t₂₃ x₂ x₃ x₂₃) ≡ᶠ (λ x₂ x₃ x₂₃ → τ₂₃ x₂ x₃ x₂₃ , t₂₃' x₂ x₃ x₂₃))
         (L₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = ΣR Y₁₃ RA₁₃} L₁ L₃ (λ x₁ x₃ x₁₃ → σ₁₃ x₁ x₃ x₁₃ , t₁₃ x₁ x₃ x₁₃) ≡ᶠ (λ x₁ x₃ x₁₃ → τ₁₃ x₁ x₃ x₁₃ , t₁₃' x₁ x₃ x₁₃))
       → coeST {Xᵀ = Xᵀ} {Yᵀ = ΣT Yᵀ TA} L₁ L₂ L₃ L₁₂ L₂₃ L₁₃
               (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → σᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ , tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)
         ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → τᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ , tᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)
  ,CR3 FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃ TA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
       reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set}
         {Y₁₂ : Y₁ → Y₂ → Set} {Y₂₃ : Y₂ → Y₃ → Set} {Y₁₃ : Y₁ → Y₃ → Set} {Z₁₂ : Z₁ → Z₂ → Set} {Z₂₃ : Z₂ → Z₃ → Set}
         {Z₁₃ : Z₁ → Z₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {Yᵀ : Tri Y₁₂ Y₂₃ Y₁₃} {Zᵀ : Tri Z₁₂ Z₂₃ Z₁₃} where

  -- Composition of substitutions (X: Θ, Y: Δ, Z: Γ).
  ∘CR3 : {f₁ f₁' : Y₁ → Z₁} {f₂ f₂' : Y₂ → Z₂} {f₃ f₃' : Y₃ → Z₃} (P₁ : f₁ ≡ᶠ f₁') (P₂ : f₂ ≡ᶠ f₂') (P₃ : f₃ ≡ᶠ f₃')
         {σ₁₂ : SubR Y₁₂ Z₁₂ f₁ f₂} {σ₁₂' : SubR Y₁₂ Z₁₂ f₁' f₂'} {σ₂₃ : SubR Y₂₃ Z₂₃ f₂ f₃} {σ₂₃' : SubR Y₂₃ Z₂₃ f₂' f₃'}
         {σ₁₃ : SubR Y₁₃ Z₁₃ f₁ f₃} {σ₁₃' : SubR Y₁₃ Z₁₃ f₁' f₃'}
         (P₁₂ : coeS {Xᵣ = Y₁₂} {Yᵣ = Z₁₂} P₁ P₂ σ₁₂ ≡ᶠ σ₁₂') (P₂₃ : coeS {Xᵣ = Y₂₃} {Yᵣ = Z₂₃} P₂ P₃ σ₂₃ ≡ᶠ σ₂₃')
         (P₁₃ : coeS {Xᵣ = Y₁₃} {Yᵣ = Z₁₃} P₁ P₃ σ₁₃ ≡ᶠ σ₁₃')
         {σᵀ : SubT Yᵀ Zᵀ f₁ f₂ f₃ σ₁₂ σ₂₃ σ₁₃} {σᵀ' : SubT Yᵀ Zᵀ f₁' f₂' f₃' σ₁₂' σ₂₃' σ₁₃'}
         (Pᵀ : coeST {Xᵀ = Yᵀ} {Yᵀ = Zᵀ} P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ σᵀ ≡ᶠ σᵀ')
         {g₁ g₁' : X₁ → Y₁} {g₂ g₂' : X₂ → Y₂} {g₃ g₃' : X₃ → Y₃} (Q₁ : g₁ ≡ᶠ g₁') (Q₂ : g₂ ≡ᶠ g₂') (Q₃ : g₃ ≡ᶠ g₃')
         {τ₁₂ : SubR X₁₂ Y₁₂ g₁ g₂} {τ₁₂' : SubR X₁₂ Y₁₂ g₁' g₂'} {τ₂₃ : SubR X₂₃ Y₂₃ g₂ g₃} {τ₂₃' : SubR X₂₃ Y₂₃ g₂' g₃'}
         {τ₁₃ : SubR X₁₃ Y₁₃ g₁ g₃} {τ₁₃' : SubR X₁₃ Y₁₃ g₁' g₃'}
         (Q₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} Q₁ Q₂ τ₁₂ ≡ᶠ τ₁₂') (Q₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} Q₂ Q₃ τ₂₃ ≡ᶠ τ₂₃')
         (Q₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} Q₁ Q₃ τ₁₃ ≡ᶠ τ₁₃')
         {τᵀ : SubT Xᵀ Yᵀ g₁ g₂ g₃ τ₁₂ τ₂₃ τ₁₃} {τᵀ' : SubT Xᵀ Yᵀ g₁' g₂' g₃' τ₁₂' τ₂₃' τ₁₃'}
         (Qᵀ : coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} Q₁ Q₂ Q₃ Q₁₂ Q₂₃ Q₁₃ τᵀ ≡ᶠ τᵀ')
         (W₁ : (λ x → f₁ (g₁ x)) ≡ᶠ (λ x → f₁' (g₁' x))) (W₂ : (λ x → f₂ (g₂ x)) ≡ᶠ (λ x → f₂' (g₂' x)))
         (W₃ : (λ x → f₃ (g₃ x)) ≡ᶠ (λ x → f₃' (g₃' x)))
         (W₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Z₁₂} W₁ W₂ (λ x₁ x₂ x₁₂ → σ₁₂ (g₁ x₁) (g₂ x₂) (τ₁₂ x₁ x₂ x₁₂))
                ≡ᶠ (λ x₁ x₂ x₁₂ → σ₁₂' (g₁' x₁) (g₂' x₂) (τ₁₂' x₁ x₂ x₁₂)))
         (W₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Z₂₃} W₂ W₃ (λ x₂ x₃ x₂₃ → σ₂₃ (g₂ x₂) (g₃ x₃) (τ₂₃ x₂ x₃ x₂₃))
                ≡ᶠ (λ x₂ x₃ x₂₃ → σ₂₃' (g₂' x₂) (g₃' x₃) (τ₂₃' x₂ x₃ x₂₃)))
         (W₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Z₁₃} W₁ W₃ (λ x₁ x₃ x₁₃ → σ₁₃ (g₁ x₁) (g₃ x₃) (τ₁₃ x₁ x₃ x₁₃))
                ≡ᶠ (λ x₁ x₃ x₁₃ → σ₁₃' (g₁' x₁) (g₃' x₃) (τ₁₃' x₁ x₃ x₁₃)))
       → coeST {Xᵀ = Xᵀ} {Yᵀ = Zᵀ} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
               (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → σᵀ (g₁ x₁) (g₂ x₂) (g₃ x₃) (τ₁₂ x₁ x₂ x₁₂) (τ₂₃ x₂ x₃ x₂₃) (τ₁₃ x₁ x₃ x₁₃) (τᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
         ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → σᵀ' (g₁' x₁) (g₂' x₂) (g₃' x₃) (τ₁₂' x₁ x₂ x₁₂) (τ₂₃' x₂ x₃ x₂₃) (τ₁₃' x₁ x₃ x₁₃) (τᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
  ∘CR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

  reflVR3 : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set} {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
            {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃}
            (a₁ : (x : X₁) → F₁ x) (a₂ : (x : X₂) → F₂ x) (a₃ : (x : X₃) → F₃ x)
            (a₁₂ : TmR X₁₂ RA₁₂ a₁ a₂) (a₂₃ : TmR X₂₃ RA₂₃ a₂ a₃) (a₁₃ : TmR X₁₃ RA₁₃ a₁ a₃) (aᵀ : TmT Xᵀ TA a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
            (E₁ : (λ x → a₁ x ≡ a₁ x) ≡ᶠ (λ x → a₁ x ≡ a₁ x)) (E₂ : (λ x → a₂ x ≡ a₂ x) ≡ᶠ (λ x → a₂ x ≡ a₂ x))
            (E₃ : (λ x → a₃ x ≡ a₃ x) ≡ᶠ (λ x → a₃ x ≡ a₃ x))
            (E₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ x → a₁ x ≡ a₁ x) (λ x → a₂ x ≡ a₂ x)}
                        (λ x₁ x₂ x₁₂ q₁ q₂ → PathOver2 (RA₁₂ x₁ x₂ x₁₂) q₁ q₂ (a₁₂ x₁ x₂ x₁₂) (a₁₂ x₁ x₂ x₁₂))
                        (rx E₁ E₂ (λ x₁ x₂ x₁₂ q₁ q₂ → PathOver2 (RA₁₂ x₁ x₂ x₁₂) q₁ q₂ (a₁₂ x₁ x₂ x₁₂) (a₁₂ x₁ x₂ x₁₂))))
            (E₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ x → a₂ x ≡ a₂ x) (λ x → a₃ x ≡ a₃ x)}
                        (λ x₂ x₃ x₂₃ q₂ q₃ → PathOver2 (RA₂₃ x₂ x₃ x₂₃) q₂ q₃ (a₂₃ x₂ x₃ x₂₃) (a₂₃ x₂ x₃ x₂₃))
                        (rx E₂ E₃ (λ x₂ x₃ x₂₃ q₂ q₃ → PathOver2 (RA₂₃ x₂ x₃ x₂₃) q₂ q₃ (a₂₃ x₂ x₃ x₂₃) (a₂₃ x₂ x₃ x₂₃))))
            (E₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ x → a₁ x ≡ a₁ x) (λ x → a₃ x ≡ a₃ x)}
                        (λ x₁ x₃ x₁₃ q₁ q₃ → PathOver2 (RA₁₃ x₁ x₃ x₁₃) q₁ q₃ (a₁₃ x₁ x₃ x₁₃) (a₁₃ x₁ x₃ x₁₃))
                        (rx E₁ E₃ (λ x₁ x₃ x₁₃ q₁ q₃ → PathOver2 (RA₁₃ x₁ x₃ x₁₃) q₁ q₃ (a₁₃ x₁ x₃ x₁₃) (a₁₃ x₁ x₃ x₁₃))))
            (Eᵀ : (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ →
                     PO3 (TA x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ (aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
                  ≡ᶠ rxT E₁ E₂ E₃ E₁₂ E₂₃ E₁₃
                         (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ →
                            PO3 (TA x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ (aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
            (W₁ : _≡ᶠ_ {A = X₁ → Σ (Σ X₁ F₁) (λ p → a₁ (fst p) ≡ snd p)} (λ x → (x , a₁ x) , refl) (λ x → (x , a₁ x) , coeᶠ (hap E₁ x) refl))
            (W₂ : _≡ᶠ_ {A = X₂ → Σ (Σ X₂ F₂) (λ p → a₂ (fst p) ≡ snd p)} (λ x → (x , a₂ x) , refl) (λ x → (x , a₂ x) , coeᶠ (hap E₂ x) refl))
            (W₃ : _≡ᶠ_ {A = X₃ → Σ (Σ X₃ F₃) (λ p → a₃ (fst p) ≡ snd p)} (λ x → (x , a₃ x) , refl) (λ x → (x , a₃ x) , coeᶠ (hap E₃ x) refl))
            (W₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = ΣR (ΣR X₁₂ RA₁₂) (λ x₁ x₂ x₁₂ q₁ q₂ → PathOver2 (RA₁₂ (fst x₁) (fst x₂) (fst x₁₂)) q₁ q₂
                                                                                    (a₁₂ (fst x₁) (fst x₂) (fst x₁₂)) (snd x₁₂))}
                        W₁ W₂ (λ x₁ x₂ x₁₂ → (x₁₂ , a₁₂ x₁ x₂ x₁₂) , refl)
                   ≡ᶠ (λ x₁ x₂ x₁₂ → (x₁₂ , a₁₂ x₁ x₂ x₁₂) , coeᶠ (hap5 E₁₂ x₁ x₂ x₁₂ refl refl) refl))
            (W₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = ΣR (ΣR X₂₃ RA₂₃) (λ x₂ x₃ x₂₃ q₂ q₃ → PathOver2 (RA₂₃ (fst x₂) (fst x₃) (fst x₂₃)) q₂ q₃
                                                                                    (a₂₃ (fst x₂) (fst x₃) (fst x₂₃)) (snd x₂₃))}
                        W₂ W₃ (λ x₂ x₃ x₂₃ → (x₂₃ , a₂₃ x₂ x₃ x₂₃) , refl)
                   ≡ᶠ (λ x₂ x₃ x₂₃ → (x₂₃ , a₂₃ x₂ x₃ x₂₃) , coeᶠ (hap5 E₂₃ x₂ x₃ x₂₃ refl refl) refl))
            (W₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = ΣR (ΣR X₁₃ RA₁₃) (λ x₁ x₃ x₁₃ q₁ q₃ → PathOver2 (RA₁₃ (fst x₁) (fst x₃) (fst x₁₃)) q₁ q₃
                                                                                    (a₁₃ (fst x₁) (fst x₃) (fst x₁₃)) (snd x₁₃))}
                        W₁ W₃ (λ x₁ x₃ x₁₃ → (x₁₃ , a₁₃ x₁ x₃ x₁₃) , refl)
                   ≡ᶠ (λ x₁ x₃ x₁₃ → (x₁₃ , a₁₃ x₁ x₃ x₁₃) , coeᶠ (hap5 E₁₃ x₁ x₃ x₁₃ refl refl) refl))
          → coeST {Xᵀ = Xᵀ} {Yᵀ = BPT Xᵀ TA aᵀ} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → (xᵀ , aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) , refl)
            ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → (xᵀ , aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) , coeᶠ (hapT Eᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ refl refl refl refl refl refl) refl)
  reflVR3 a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Term conversions.

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

  symT3 : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set} {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃}
          {T : TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x} {s₃ t₃ : (x : X₃) → F₃ x}
          (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂) (P₃ : s₃ ≡ᶠ t₃)
          {s₁₂ : TmR X₁₂ R₁₂ s₁ s₂} {t₁₂ : TmR X₁₂ R₁₂ t₁ t₂} {s₂₃ : TmR X₂₃ R₂₃ s₂ s₃} {t₂₃ : TmR X₂₃ R₂₃ t₂ t₃}
          {s₁₃ : TmR X₁₃ R₁₃ s₁ s₃} {t₁₃ : TmR X₁₃ R₁₃ t₁ t₃}
          (E₁₂ : coeT {Xᵣ = X₁₂} {R = R₁₂} P₁ P₂ s₁₂ ≡ᶠ t₁₂) (E₂₃ : coeT {Xᵣ = X₂₃} {R = R₂₃} P₂ P₃ s₂₃ ≡ᶠ t₂₃)
          (E₁₃ : coeT {Xᵣ = X₁₃} {R = R₁₃} P₁ P₃ s₁₃ ≡ᶠ t₁₃)
          (F₁₂ : coeT {Xᵣ = X₁₂} {R = R₁₂} (symᶠ P₁) (symᶠ P₂) t₁₂ ≡ᶠ s₁₂) (F₂₃ : coeT {Xᵣ = X₂₃} {R = R₂₃} (symᶠ P₂) (symᶠ P₃) t₂₃ ≡ᶠ s₂₃)
          (F₁₃ : coeT {Xᵣ = X₁₃} {R = R₁₃} (symᶠ P₁) (symᶠ P₃) t₁₃ ≡ᶠ s₁₃)
          {sᵀ : TmT Xᵀ T s₁ s₂ s₃ s₁₂ s₂₃ s₁₃} {tᵀ : TmT Xᵀ T t₁ t₂ t₃ t₁₂ t₂₃ t₁₃}
        → coeTT {T = T} P₁ P₂ P₃ E₁₂ E₂₃ E₁₃ sᵀ ≡ᶠ tᵀ → coeTT {T = T} (symᶠ P₁) (symᶠ P₂) (symᶠ P₃) F₁₂ F₂₃ F₁₃ tᵀ ≡ᶠ sᵀ
  symT3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E = symᶠ E

  trT3 : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set} {R₁₂ : RelF X₁₂ F₁ F₂} {R₂₃ : RelF X₂₃ F₂ F₃} {R₁₃ : RelF X₁₃ F₁ F₃}
         {T : TriF Xᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃} {s₁ t₁ u₁ : (x : X₁) → F₁ x} {s₂ t₂ u₂ : (x : X₂) → F₂ x} {s₃ t₃ u₃ : (x : X₃) → F₃ x}
         (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂) (P₃ : s₃ ≡ᶠ t₃) (Q₁ : t₁ ≡ᶠ u₁) (Q₂ : t₂ ≡ᶠ u₂) (Q₃ : t₃ ≡ᶠ u₃)
         {s₁₂ : TmR X₁₂ R₁₂ s₁ s₂} {t₁₂ : TmR X₁₂ R₁₂ t₁ t₂} {u₁₂ : TmR X₁₂ R₁₂ u₁ u₂}
         {s₂₃ : TmR X₂₃ R₂₃ s₂ s₃} {t₂₃ : TmR X₂₃ R₂₃ t₂ t₃} {u₂₃ : TmR X₂₃ R₂₃ u₂ u₃}
         {s₁₃ : TmR X₁₃ R₁₃ s₁ s₃} {t₁₃ : TmR X₁₃ R₁₃ t₁ t₃} {u₁₃ : TmR X₁₃ R₁₃ u₁ u₃}
         (E₁₂ : coeT {Xᵣ = X₁₂} {R = R₁₂} P₁ P₂ s₁₂ ≡ᶠ t₁₂) (E₂₃ : coeT {Xᵣ = X₂₃} {R = R₂₃} P₂ P₃ s₂₃ ≡ᶠ t₂₃)
         (E₁₃ : coeT {Xᵣ = X₁₃} {R = R₁₃} P₁ P₃ s₁₃ ≡ᶠ t₁₃)
         (F₁₂ : coeT {Xᵣ = X₁₂} {R = R₁₂} Q₁ Q₂ t₁₂ ≡ᶠ u₁₂) (F₂₃ : coeT {Xᵣ = X₂₃} {R = R₂₃} Q₂ Q₃ t₂₃ ≡ᶠ u₂₃)
         (F₁₃ : coeT {Xᵣ = X₁₃} {R = R₁₃} Q₁ Q₃ t₁₃ ≡ᶠ u₁₃)
         (G₁₂ : coeT {Xᵣ = X₁₂} {R = R₁₂} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) s₁₂ ≡ᶠ u₁₂) (G₂₃ : coeT {Xᵣ = X₂₃} {R = R₂₃} (trᶠ P₂ Q₂) (trᶠ P₃ Q₃) s₂₃ ≡ᶠ u₂₃)
         (G₁₃ : coeT {Xᵣ = X₁₃} {R = R₁₃} (trᶠ P₁ Q₁) (trᶠ P₃ Q₃) s₁₃ ≡ᶠ u₁₃)
         {sᵀ : TmT Xᵀ T s₁ s₂ s₃ s₁₂ s₂₃ s₁₃} {tᵀ : TmT Xᵀ T t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {uᵀ : TmT Xᵀ T u₁ u₂ u₃ u₁₂ u₂₃ u₁₃}
       → coeTT {T = T} P₁ P₂ P₃ E₁₂ E₂₃ E₁₃ sᵀ ≡ᶠ tᵀ → coeTT {T = T} Q₁ Q₂ Q₃ F₁₂ F₂₃ F₁₃ tᵀ ≡ᶠ uᵀ
       → coeTT {T = T} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) (trᶠ P₃ Q₃) G₁₂ G₂₃ G₁₃ sᵀ ≡ᶠ uᵀ
  trT3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  coeIrrR3 : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set}
             (p₁ q₁ : F₁ ≡ᶠ G₁) (p₂ q₂ : F₂ ≡ᶠ G₂) (p₃ q₃ : F₃ ≡ᶠ G₃)
             {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
             {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
             (P₁₂ : RA₁₂ ≡ᶠ rx p₁ p₂ RB₁₂) (Q₁₂ : RA₁₂ ≡ᶠ rx q₁ q₂ RB₁₂) (P₂₃ : RA₂₃ ≡ᶠ rx p₂ p₃ RB₂₃) (Q₂₃ : RA₂₃ ≡ᶠ rx q₂ q₃ RB₂₃)
             (P₁₃ : RA₁₃ ≡ᶠ rx p₁ p₃ RB₁₃) (Q₁₃ : RA₁₃ ≡ᶠ rx q₁ q₃ RB₁₃)
             {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃}
             (Pᵀ : TA ≡ᶠ rxT p₁ p₂ p₃ P₁₂ P₂₃ P₁₃ TB) (Qᵀ : TA ≡ᶠ rxT q₁ q₂ q₃ Q₁₂ Q₂₃ Q₁₃ TB)
             {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x} {t₃ : (x : X₃) → F₃ x}
             {t₁₂ : TmR X₁₂ RA₁₂ t₁ t₂} {t₂₃ : TmR X₂₃ RA₂₃ t₂ t₃} {t₁₃ : TmR X₁₃ RA₁₃ t₁ t₃} (tᵀ : TmT Xᵀ TA t₁ t₂ t₃ t₁₂ t₂₃ t₁₃)
             (W₁ : (λ x → coeᶠ (hap p₁ x) (t₁ x)) ≡ᶠ (λ x → coeᶠ (hap q₁ x) (t₁ x)))
             (W₂ : (λ x → coeᶠ (hap p₂ x) (t₂ x)) ≡ᶠ (λ x → coeᶠ (hap q₂ x) (t₂ x)))
             (W₃ : (λ x → coeᶠ (hap p₃ x) (t₃ x)) ≡ᶠ (λ x → coeᶠ (hap q₃ x) (t₃ x)))
             (W₁₂ : coeT {Xᵣ = X₁₂} {R = RB₁₂} W₁ W₂ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂))
                    ≡ᶠ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 Q₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂)))
             (W₂₃ : coeT {Xᵣ = X₂₃} {R = RB₂₃} W₂ W₃ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃))
                    ≡ᶠ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 Q₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃)))
             (W₁₃ : coeT {Xᵣ = X₁₃} {R = RB₁₃} W₁ W₃ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃))
                    ≡ᶠ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 Q₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃)))
           → coeTT {T = TB} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
               (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Pᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃) (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃))
                                                  (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
             ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Qᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃) (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃))
                                                  (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
  coeIrrR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coeCoeR3 : {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set} {F₃ G₃ L₃ : X₃ → Set}
             (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (p₃ : F₃ ≡ᶠ G₃) (q₁ : G₁ ≡ᶠ L₁) (q₂ : G₂ ≡ᶠ L₂) (q₃ : G₃ ≡ᶠ L₃)
             {RC₁₂ : RelF X₁₂ L₁ L₂} {RC₂₃ : RelF X₂₃ L₂ L₃} {RC₁₃ : RelF X₁₃ L₁ L₃}
             {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
             {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
             (P₁₂ : RA₁₂ ≡ᶠ rx p₁ p₂ RB₁₂) (P₂₃ : RA₂₃ ≡ᶠ rx p₂ p₃ RB₂₃) (P₁₃ : RA₁₃ ≡ᶠ rx p₁ p₃ RB₁₃)
             (Q₁₂ : RB₁₂ ≡ᶠ rx q₁ q₂ RC₁₂) (Q₂₃ : RB₂₃ ≡ᶠ rx q₂ q₃ RC₂₃) (Q₁₃ : RB₁₃ ≡ᶠ rx q₁ q₃ RC₁₃)
             (R₁₂ : RA₁₂ ≡ᶠ rx (trᶠ p₁ q₁) (trᶠ p₂ q₂) RC₁₂) (R₂₃ : RA₂₃ ≡ᶠ rx (trᶠ p₂ q₂) (trᶠ p₃ q₃) RC₂₃)
             (R₁₃ : RA₁₃ ≡ᶠ rx (trᶠ p₁ q₁) (trᶠ p₃ q₃) RC₁₃)
             {TC : TriF Xᵀ L₁ L₂ L₃ RC₁₂ RC₂₃ RC₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃}
             (Pᵀ : TA ≡ᶠ rxT p₁ p₂ p₃ P₁₂ P₂₃ P₁₃ TB) (Qᵀ : TB ≡ᶠ rxT q₁ q₂ q₃ Q₁₂ Q₂₃ Q₁₃ TC)
             (Rᵀ : TA ≡ᶠ rxT (trᶠ p₁ q₁) (trᶠ p₂ q₂) (trᶠ p₃ q₃) R₁₂ R₂₃ R₁₃ TC)
             {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x} {t₃ : (x : X₃) → F₃ x}
             {t₁₂ : TmR X₁₂ RA₁₂ t₁ t₂} {t₂₃ : TmR X₂₃ RA₂₃ t₂ t₃} {t₁₃ : TmR X₁₃ RA₁₃ t₁ t₃} (tᵀ : TmT Xᵀ TA t₁ t₂ t₃ t₁₂ t₂₃ t₁₃)
             (W₁ : (λ x → coeᶠ (hap q₁ x) (coeᶠ (hap p₁ x) (t₁ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₁ q₁) x) (t₁ x)))
             (W₂ : (λ x → coeᶠ (hap q₂ x) (coeᶠ (hap p₂ x) (t₂ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₂ q₂) x) (t₂ x)))
             (W₃ : (λ x → coeᶠ (hap q₃ x) (coeᶠ (hap p₃ x) (t₃ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₃ q₃) x) (t₃ x)))
             (W₁₂ : coeT {Xᵣ = X₁₂} {R = RC₁₂} W₁ W₂
                         (λ x₁ x₂ x₁₂ → coeᶠ (hap5 Q₁₂ x₁ x₂ x₁₂ (coeᶠ (hap p₁ x₁) (t₁ x₁)) (coeᶠ (hap p₂ x₂) (t₂ x₂)))
                                             (coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂)))
                    ≡ᶠ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 R₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂)))
             (W₂₃ : coeT {Xᵣ = X₂₃} {R = RC₂₃} W₂ W₃
                         (λ x₂ x₃ x₂₃ → coeᶠ (hap5 Q₂₃ x₂ x₃ x₂₃ (coeᶠ (hap p₂ x₂) (t₂ x₂)) (coeᶠ (hap p₃ x₃) (t₃ x₃)))
                                             (coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃)))
                    ≡ᶠ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 R₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃)))
             (W₁₃ : coeT {Xᵣ = X₁₃} {R = RC₁₃} W₁ W₃
                         (λ x₁ x₃ x₁₃ → coeᶠ (hap5 Q₁₃ x₁ x₃ x₁₃ (coeᶠ (hap p₁ x₁) (t₁ x₁)) (coeᶠ (hap p₃ x₃) (t₃ x₃)))
                                             (coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃)))
                    ≡ᶠ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 R₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃)))
           → coeTT {T = TC} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
               (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ →
                  coeᶠ (hapT Qᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (coeᶠ (hap p₁ x₁) (t₁ x₁)) (coeᶠ (hap p₂ x₂) (t₂ x₂)) (coeᶠ (hap p₃ x₃) (t₃ x₃))
                             (coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂)) (coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃))
                             (coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃)))
                       (coeᶠ (hapT Pᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃) (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃))
                             (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
             ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Rᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃) (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃))
                                                  (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
  coeCoeR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tᵀ
           reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coeCR3 : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂) (P₃ : F₃ ≡ᶠ G₃)
           {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
           {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
           (P₁₂ : RA₁₂ ≡ᶠ rx P₁ P₂ RB₁₂) (P₂₃ : RA₂₃ ≡ᶠ rx P₂ P₃ RB₂₃) (P₁₃ : RA₁₃ ≡ᶠ rx P₁ P₃ RB₁₃)
           {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} (Pᵀ : TA ≡ᶠ rxT P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ TB)
           {t₁ t₁' : (x : X₁) → F₁ x} {t₂ t₂' : (x : X₂) → F₂ x} {t₃ t₃' : (x : X₃) → F₃ x}
           (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') (T₃ : t₃ ≡ᶠ t₃')
           {t₁₂ : TmR X₁₂ RA₁₂ t₁ t₂} {t₁₂' : TmR X₁₂ RA₁₂ t₁' t₂'} {t₂₃ : TmR X₂₃ RA₂₃ t₂ t₃} {t₂₃' : TmR X₂₃ RA₂₃ t₂' t₃'}
           {t₁₃ : TmR X₁₃ RA₁₃ t₁ t₃} {t₁₃' : TmR X₁₃ RA₁₃ t₁' t₃'}
           (T₁₂ : coeT {Xᵣ = X₁₂} {R = RA₁₂} T₁ T₂ t₁₂ ≡ᶠ t₁₂') (T₂₃ : coeT {Xᵣ = X₂₃} {R = RA₂₃} T₂ T₃ t₂₃ ≡ᶠ t₂₃')
           (T₁₃ : coeT {Xᵣ = X₁₃} {R = RA₁₃} T₁ T₃ t₁₃ ≡ᶠ t₁₃')
           {tᵀ : TmT Xᵀ TA t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {tᵀ' : TmT Xᵀ TA t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
           (Tᵀ : coeTT {T = TA} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃ tᵀ ≡ᶠ tᵀ')
           (W₁₂ : coeT {Xᵣ = X₁₂} {R = RB₁₂} (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁) (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂)
                       (λ x₁ x₂ x₁₂ → coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂))
                  ≡ᶠ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (t₁' x₁) (t₂' x₂)) (t₁₂' x₁ x₂ x₁₂)))
           (W₂₃ : coeT {Xᵣ = X₂₃} {R = RB₂₃} (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂) (apᶠ (λ f γ → coeᶠ (hap P₃ γ) (f γ)) T₃)
                       (λ x₂ x₃ x₂₃ → coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃))
                  ≡ᶠ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (t₂' x₂) (t₃' x₃)) (t₂₃' x₂ x₃ x₂₃)))
           (W₁₃ : coeT {Xᵣ = X₁₃} {R = RB₁₃} (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁) (apᶠ (λ f γ → coeᶠ (hap P₃ γ) (f γ)) T₃)
                       (λ x₁ x₃ x₁₃ → coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃))
                  ≡ᶠ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (t₁' x₁) (t₃' x₃)) (t₁₃' x₁ x₃ x₁₃)))
         → coeTT {T = TB} (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁) (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂)
                 (apᶠ (λ f γ → coeᶠ (hap P₃ γ) (f γ)) T₃) W₁₂ W₂₃ W₁₃
                 (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Pᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃) (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃))
                                                    (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
           ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Pᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁' x₁) (t₂' x₂) (t₃' x₃) (t₁₂' x₁ x₂ x₁₂) (t₂₃' x₂ x₃ x₂₃) (t₁₃' x₁ x₃ x₁₃))
                                                (tᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
  coeCR3 P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ Pᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Congruences under binders.
  lamCR3 : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set} {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
           {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set} {G₃ : Σ X₃ F₃ → Set}
           {RB₁₂ : RelF (ΣR X₁₂ RA₁₂) G₁ G₂} {RB₂₃ : RelF (ΣR X₂₃ RA₂₃) G₂ G₃} {RB₁₃ : RelF (ΣR X₁₃ RA₁₃) G₁ G₃}
           {TB : TriF (ΣT Xᵀ TA) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
           {t₁ t₁' : (xa : Σ X₁ F₁) → G₁ xa} {t₂ t₂' : (xa : Σ X₂ F₂) → G₂ xa} {t₃ t₃' : (xa : Σ X₃ F₃) → G₃ xa}
           (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') (T₃ : t₃ ≡ᶠ t₃')
           {t₁₂ : TmR (ΣR X₁₂ RA₁₂) RB₁₂ t₁ t₂} {t₁₂' : TmR (ΣR X₁₂ RA₁₂) RB₁₂ t₁' t₂'}
           {t₂₃ : TmR (ΣR X₂₃ RA₂₃) RB₂₃ t₂ t₃} {t₂₃' : TmR (ΣR X₂₃ RA₂₃) RB₂₃ t₂' t₃'}
           {t₁₃ : TmR (ΣR X₁₃ RA₁₃) RB₁₃ t₁ t₃} {t₁₃' : TmR (ΣR X₁₃ RA₁₃) RB₁₃ t₁' t₃'}
           (T₁₂ : coeT {Xᵣ = ΣR X₁₂ RA₁₂} {R = RB₁₂} T₁ T₂ t₁₂ ≡ᶠ t₁₂') (T₂₃ : coeT {Xᵣ = ΣR X₂₃ RA₂₃} {R = RB₂₃} T₂ T₃ t₂₃ ≡ᶠ t₂₃')
           (T₁₃ : coeT {Xᵣ = ΣR X₁₃ RA₁₃} {R = RB₁₃} T₁ T₃ t₁₃ ≡ᶠ t₁₃')
           {tᵀ : TmT (ΣT Xᵀ TA) TB t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {tᵀ' : TmT (ΣT Xᵀ TA) TB t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
           (Tᵀ : coeTT {Xᵀ = ΣT Xᵀ TA} {T = TB} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃ tᵀ ≡ᶠ tᵀ')
           (W₁₂ : coeT {Xᵣ = X₁₂} {R = ΠR' RA₁₂ RB₁₂} (apᶠ (λ f γ a → f (γ , a)) T₁) (apᶠ (λ f γ a → f (γ , a)) T₂)
                       (λ x₁ x₂ x₁₂ a₁ a₂ a₁₂ → t₁₂ (x₁ , a₁) (x₂ , a₂) (x₁₂ , a₁₂))
                  ≡ᶠ (λ x₁ x₂ x₁₂ a₁ a₂ a₁₂ → t₁₂' (x₁ , a₁) (x₂ , a₂) (x₁₂ , a₁₂)))
           (W₂₃ : coeT {Xᵣ = X₂₃} {R = ΠR' RA₂₃ RB₂₃} (apᶠ (λ f γ a → f (γ , a)) T₂) (apᶠ (λ f γ a → f (γ , a)) T₃)
                       (λ x₂ x₃ x₂₃ a₂ a₃ a₂₃ → t₂₃ (x₂ , a₂) (x₃ , a₃) (x₂₃ , a₂₃))
                  ≡ᶠ (λ x₂ x₃ x₂₃ a₂ a₃ a₂₃ → t₂₃' (x₂ , a₂) (x₃ , a₃) (x₂₃ , a₂₃)))
           (W₁₃ : coeT {Xᵣ = X₁₃} {R = ΠR' RA₁₃ RB₁₃} (apᶠ (λ f γ a → f (γ , a)) T₁) (apᶠ (λ f γ a → f (γ , a)) T₃)
                       (λ x₁ x₃ x₁₃ a₁ a₃ a₁₃ → t₁₃ (x₁ , a₁) (x₃ , a₃) (x₁₃ , a₁₃))
                  ≡ᶠ (λ x₁ x₃ x₁₃ a₁ a₃ a₁₃ → t₁₃' (x₁ , a₁) (x₃ , a₃) (x₁₃ , a₁₃)))
         → coeTT {Xᵀ = Xᵀ} {T = ΠTᶠ TA TB} (apᶠ (λ f γ a → f (γ , a)) T₁) (apᶠ (λ f γ a → f (γ , a)) T₂) (apᶠ (λ f γ a → f (γ , a)) T₃) W₁₂ W₂₃ W₁₃
                 (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ → tᵀ (x₁ , a₁) (x₂ , a₂) (x₃ , a₃) (x₁₂ , a₁₂) (x₂₃ , a₂₃) (x₁₃ , a₁₃) (xᵀ , aᵀ))
           ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ → tᵀ' (x₁ , a₁) (x₂ , a₂) (x₃ , a₃) (x₁₂ , a₁₂) (x₂₃ , a₂₃) (x₁₃ , a₁₃) (xᵀ , aᵀ))
  lamCR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamCR3 : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {F₃ : X₃ → Set} {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
             {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set} {G₃ : Σ X₃ F₃ → Set}
             {RB₁₂ : RelF (ΣR X₁₂ RA₁₂) G₁ G₂} {RB₂₃ : RelF (ΣR X₂₃ RA₂₃) G₂ G₃} {RB₁₃ : RelF (ΣR X₁₃ RA₁₃) G₁ G₃}
             {TB : TriF (ΣT Xᵀ TA) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
             {t₁ t₁' : (x : X₁) (a : F₁ x) → G₁ (x , a)} {t₂ t₂' : (x : X₂) (a : F₂ x) → G₂ (x , a)}
             {t₃ t₃' : (x : X₃) (a : F₃ x) → G₃ (x , a)} (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') (T₃ : t₃ ≡ᶠ t₃')
             {t₁₂ : TmR X₁₂ (ΠR' RA₁₂ RB₁₂) t₁ t₂} {t₁₂' : TmR X₁₂ (ΠR' RA₁₂ RB₁₂) t₁' t₂'}
             {t₂₃ : TmR X₂₃ (ΠR' RA₂₃ RB₂₃) t₂ t₃} {t₂₃' : TmR X₂₃ (ΠR' RA₂₃ RB₂₃) t₂' t₃'}
             {t₁₃ : TmR X₁₃ (ΠR' RA₁₃ RB₁₃) t₁ t₃} {t₁₃' : TmR X₁₃ (ΠR' RA₁₃ RB₁₃) t₁' t₃'}
             (T₁₂ : coeT {Xᵣ = X₁₂} {R = ΠR' RA₁₂ RB₁₂} T₁ T₂ t₁₂ ≡ᶠ t₁₂') (T₂₃ : coeT {Xᵣ = X₂₃} {R = ΠR' RA₂₃ RB₂₃} T₂ T₃ t₂₃ ≡ᶠ t₂₃')
             (T₁₃ : coeT {Xᵣ = X₁₃} {R = ΠR' RA₁₃ RB₁₃} T₁ T₃ t₁₃ ≡ᶠ t₁₃')
             {tᵀ : TmT Xᵀ (ΠTᶠ TA TB) t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {tᵀ' : TmT Xᵀ (ΠTᶠ TA TB) t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
             (Tᵀ : coeTT {Xᵀ = Xᵀ} {T = ΠTᶠ TA TB} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃ tᵀ ≡ᶠ tᵀ')
             (W₁₂ : coeT {Xᵣ = ΣR X₁₂ RA₁₂} {R = RB₁₂} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                         (λ xa₁ xa₂ xa₁₂ → t₁₂ (fst xa₁) (fst xa₂) (fst xa₁₂) (snd xa₁) (snd xa₂) (snd xa₁₂))
                    ≡ᶠ (λ xa₁ xa₂ xa₁₂ → t₁₂' (fst xa₁) (fst xa₂) (fst xa₁₂) (snd xa₁) (snd xa₂) (snd xa₁₂)))
             (W₂₃ : coeT {Xᵣ = ΣR X₂₃ RA₂₃} {R = RB₂₃} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₃)
                         (λ xa₂ xa₃ xa₂₃ → t₂₃ (fst xa₂) (fst xa₃) (fst xa₂₃) (snd xa₂) (snd xa₃) (snd xa₂₃))
                    ≡ᶠ (λ xa₂ xa₃ xa₂₃ → t₂₃' (fst xa₂) (fst xa₃) (fst xa₂₃) (snd xa₂) (snd xa₃) (snd xa₂₃)))
             (W₁₃ : coeT {Xᵣ = ΣR X₁₃ RA₁₃} {R = RB₁₃} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₃)
                         (λ xa₁ xa₃ xa₁₃ → t₁₃ (fst xa₁) (fst xa₃) (fst xa₁₃) (snd xa₁) (snd xa₃) (snd xa₁₃))
                    ≡ᶠ (λ xa₁ xa₃ xa₁₃ → t₁₃' (fst xa₁) (fst xa₃) (fst xa₁₃) (snd xa₁) (snd xa₃) (snd xa₁₃)))
           → coeTT {Xᵀ = ΣT Xᵀ TA} {T = TB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                   (apᶠ (λ f γ → f (fst γ) (snd γ)) T₃) W₁₂ W₂₃ W₁₃
                   (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → tᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                                                   (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ))
             ≡ᶠ (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → tᵀ' (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                                                  (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ))
  unlamCR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (The ternary IdC is lazy: unfolded only here.)
  opaque
    unfolding lazyᶠ
    rflCR3 : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {F₃ G₃ : X₃ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂) (P₃ : F₃ ≡ᶠ G₃)
             {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
             {RB₁₂ : RelF X₁₂ G₁ G₂} {RB₂₃ : RelF X₂₃ G₂ G₃} {RB₁₃ : RelF X₁₃ G₁ G₃}
             (P₁₂ : RA₁₂ ≡ᶠ rx P₁ P₂ RB₁₂) (P₂₃ : RA₂₃ ≡ᶠ rx P₂ P₃ RB₂₃) (P₁₃ : RA₁₃ ≡ᶠ rx P₁ P₃ RB₁₃)
             {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TB : TriF Xᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} (Pᵀ : TA ≡ᶠ rxT P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ TB)
             {u₁ : (x : X₁) → F₁ x} {u₂ : (x : X₂) → F₂ x} {u₃ : (x : X₃) → F₃ x}
             {u₁' : (x : X₁) → G₁ x} {u₂' : (x : X₂) → G₂ x} {u₃' : (x : X₃) → G₃ x}
             {u₁₂ : TmR X₁₂ RA₁₂ u₁ u₂} {u₂₃ : TmR X₂₃ RA₂₃ u₂ u₃} {u₁₃ : TmR X₁₃ RA₁₃ u₁ u₃}
             {u₁₂' : TmR X₁₂ RB₁₂ u₁' u₂'} {u₂₃' : TmR X₂₃ RB₂₃ u₂' u₃'} {u₁₃' : TmR X₁₃ RB₁₃ u₁' u₃'}
             {uᵀ : TmT Xᵀ TA u₁ u₂ u₃ u₁₂ u₂₃ u₁₃} {uᵀ' : TmT Xᵀ TB u₁' u₂' u₃' u₁₂' u₂₃' u₁₃'}
             (S₁ : (λ x → coeᶠ (hap P₁ x) (u₁ x)) ≡ᶠ u₁') (S₂ : (λ x → coeᶠ (hap P₂ x) (u₂ x)) ≡ᶠ u₂')
             (S₃ : (λ x → coeᶠ (hap P₃ x) (u₃ x)) ≡ᶠ u₃')
             (S₁₂ : coeT {R = RB₁₂} S₁ S₂ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 P₁₂ x₁ x₂ x₁₂ (u₁ x₁) (u₂ x₂)) (u₁₂ x₁ x₂ x₁₂)) ≡ᶠ u₁₂')
             (S₂₃ : coeT {R = RB₂₃} S₂ S₃ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 P₂₃ x₂ x₃ x₂₃ (u₂ x₂) (u₃ x₃)) (u₂₃ x₂ x₃ x₂₃)) ≡ᶠ u₂₃')
             (S₁₃ : coeT {R = RB₁₃} S₁ S₃ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 P₁₃ x₁ x₃ x₁₃ (u₁ x₁) (u₃ x₃)) (u₁₃ x₁ x₃ x₁₃)) ≡ᶠ u₁₃')
             (Sᵀ : coeTT {T = TB} S₁ S₂ S₃ S₁₂ S₂₃ S₁₃
                         (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT Pᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (u₁ x₁) (u₂ x₂) (u₃ x₃)
                                                             (u₁₂ x₁ x₂ x₁₂) (u₂₃ x₂ x₃ x₂₃) (u₁₃ x₁ x₃ x₁₃))
                                                        (uᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) ≡ᶠ uᵀ')
             (L₁ : (λ x → u₁ x ≡ u₁ x) ≡ᶠ (λ x → u₁' x ≡ u₁' x)) (L₂ : (λ x → u₂ x ≡ u₂ x) ≡ᶠ (λ x → u₂' x ≡ u₂' x))
             (L₃ : (λ x → u₃ x ≡ u₃ x) ≡ᶠ (λ x → u₃' x ≡ u₃' x))
             (L₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ x → u₁ x ≡ u₁ x) (λ x → u₂ x ≡ u₂ x)}
                         (λ x₁ x₂ x₁₂ p₁ p₂ → PathOver2 (RA₁₂ x₁ x₂ x₁₂) p₁ p₂ (u₁₂ x₁ x₂ x₁₂) (u₁₂ x₁ x₂ x₁₂))
                         (rx L₁ L₂ (λ x₁ x₂ x₁₂ p₁ p₂ → PathOver2 (RB₁₂ x₁ x₂ x₁₂) p₁ p₂ (u₁₂' x₁ x₂ x₁₂) (u₁₂' x₁ x₂ x₁₂))))
             (L₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ x → u₂ x ≡ u₂ x) (λ x → u₃ x ≡ u₃ x)}
                         (λ x₂ x₃ x₂₃ p₂ p₃ → PathOver2 (RA₂₃ x₂ x₃ x₂₃) p₂ p₃ (u₂₃ x₂ x₃ x₂₃) (u₂₃ x₂ x₃ x₂₃))
                         (rx L₂ L₃ (λ x₂ x₃ x₂₃ p₂ p₃ → PathOver2 (RB₂₃ x₂ x₃ x₂₃) p₂ p₃ (u₂₃' x₂ x₃ x₂₃) (u₂₃' x₂ x₃ x₂₃))))
             (L₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ x → u₁ x ≡ u₁ x) (λ x → u₃ x ≡ u₃ x)}
                         (λ x₁ x₃ x₁₃ p₁ p₃ → PathOver2 (RA₁₃ x₁ x₃ x₁₃) p₁ p₃ (u₁₃ x₁ x₃ x₁₃) (u₁₃ x₁ x₃ x₁₃))
                         (rx L₁ L₃ (λ x₁ x₃ x₁₃ p₁ p₃ → PathOver2 (RB₁₃ x₁ x₃ x₁₃) p₁ p₃ (u₁₃' x₁ x₃ x₁₃) (u₁₃' x₁ x₃ x₁₃))))
             (W₁ : (λ x → coeᶠ (hap L₁ x) refl) ≡ᶠ (λ x → refl {x = u₁' x})) (W₂ : (λ x → coeᶠ (hap L₂ x) refl) ≡ᶠ (λ x → refl {x = u₂' x}))
             (W₃ : (λ x → coeᶠ (hap L₃ x) refl) ≡ᶠ (λ x → refl {x = u₃' x}))
             (W₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ p₁ p₂ → PathOver2 (RB₁₂ x₁ x₂ x₁₂) p₁ p₂ (u₁₂' x₁ x₂ x₁₂) (u₁₂' x₁ x₂ x₁₂)} W₁ W₂
                         (λ x₁ x₂ x₁₂ → coeᶠ (hap5 L₁₂ x₁ x₂ x₁₂ refl refl) refl) ≡ᶠ (λ x₁ x₂ x₁₂ → refl))
             (W₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ p₂ p₃ → PathOver2 (RB₂₃ x₂ x₃ x₂₃) p₂ p₃ (u₂₃' x₂ x₃ x₂₃) (u₂₃' x₂ x₃ x₂₃)} W₂ W₃
                         (λ x₂ x₃ x₂₃ → coeᶠ (hap5 L₂₃ x₂ x₃ x₂₃ refl refl) refl) ≡ᶠ (λ x₂ x₃ x₂₃ → refl))
             (W₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ p₁ p₃ → PathOver2 (RB₁₃ x₁ x₃ x₁₃) p₁ p₃ (u₁₃' x₁ x₃ x₁₃) (u₁₃' x₁ x₃ x₁₃)} W₁ W₃
                         (λ x₁ x₃ x₁₃ → coeᶠ (hap5 L₁₃ x₁ x₃ x₁₃ refl refl) refl) ≡ᶠ (λ x₁ x₃ x₁₃ → refl))
           → coeTT {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ →
                          PO3 (TB x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ (uᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)}
                   W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
                   (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT (lazyᶠ (IdCR3 P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ Pᵀ S₁ S₂ S₃ S₁₂ S₂₃ S₁₃ Sᵀ
                                                                         S₁ S₂ S₃ S₁₂ S₂₃ S₁₃ Sᵀ L₁ L₂ L₃ L₁₂ L₂₃ L₁₃))
                                                              x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ refl refl refl refl refl refl) refl)
             ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → refl)
    rflCR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
           reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- Along a substitution (X: its domain Δ, Y: its codomain Γ).
module _ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set}
         {Y₁₂ : Y₁ → Y₂ → Set} {Y₂₃ : Y₂ → Y₃ → Set} {Y₁₃ : Y₁ → Y₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {Yᵀ : Tri Y₁₂ Y₂₃ Y₁₃} where

  []tCR3 : (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂) (s₃ : X₃ → Y₃) (s₁₂ : SubR X₁₂ Y₁₂ s₁ s₂) (s₂₃ : SubR X₂₃ Y₂₃ s₂ s₃) (s₁₃ : SubR X₁₃ Y₁₃ s₁ s₃)
           (sᵀ : SubT Xᵀ Yᵀ s₁ s₂ s₃ s₁₂ s₂₃ s₁₃)
           {F₁ : Y₁ → Set} {F₂ : Y₂ → Set} {F₃ : Y₃ → Set} {R₁₂ : RelF Y₁₂ F₁ F₂} {R₂₃ : RelF Y₂₃ F₂ F₃} {R₁₃ : RelF Y₁₃ F₁ F₃}
           {T : TriF Yᵀ F₁ F₂ F₃ R₁₂ R₂₃ R₁₃}
           {t₁ t₁' : (y : Y₁) → F₁ y} {t₂ t₂' : (y : Y₂) → F₂ y} {t₃ t₃' : (y : Y₃) → F₃ y}
           (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') (T₃ : t₃ ≡ᶠ t₃')
           {t₁₂ : TmR Y₁₂ R₁₂ t₁ t₂} {t₁₂' : TmR Y₁₂ R₁₂ t₁' t₂'} {t₂₃ : TmR Y₂₃ R₂₃ t₂ t₃} {t₂₃' : TmR Y₂₃ R₂₃ t₂' t₃'}
           {t₁₃ : TmR Y₁₃ R₁₃ t₁ t₃} {t₁₃' : TmR Y₁₃ R₁₃ t₁' t₃'}
           (T₁₂ : coeT {Xᵣ = Y₁₂} {R = R₁₂} T₁ T₂ t₁₂ ≡ᶠ t₁₂') (T₂₃ : coeT {Xᵣ = Y₂₃} {R = R₂₃} T₂ T₃ t₂₃ ≡ᶠ t₂₃')
           (T₁₃ : coeT {Xᵣ = Y₁₃} {R = R₁₃} T₁ T₃ t₁₃ ≡ᶠ t₁₃')
           {tᵀ : TmT Yᵀ T t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {tᵀ' : TmT Yᵀ T t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
           (Tᵀ : coeTT {Xᵀ = Yᵀ} {T = T} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃ tᵀ ≡ᶠ tᵀ')
           (W₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → R₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂)} (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₂ γ)) T₂)
                       (λ x₁ x₂ x₁₂ → t₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂)) ≡ᶠ (λ x₁ x₂ x₁₂ → t₁₂' (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂)))
           (W₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → R₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃)} (apᶠ (λ f γ → f (s₂ γ)) T₂) (apᶠ (λ f γ → f (s₃ γ)) T₃)
                       (λ x₂ x₃ x₂₃ → t₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃)) ≡ᶠ (λ x₂ x₃ x₂₃ → t₂₃' (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃)))
           (W₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → R₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃)} (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₃ γ)) T₃)
                       (λ x₁ x₃ x₁₃ → t₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃)) ≡ᶠ (λ x₁ x₃ x₁₃ → t₁₃' (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃)))
         → coeTT {Xᵀ = Xᵀ} {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → T (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)}
                 (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₂ γ)) T₂) (apᶠ (λ f γ → f (s₃ γ)) T₃) W₁₂ W₂₃ W₁₃
                 (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → tᵀ (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
           ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → tᵀ' (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
  []tCR3 s₁ s₂ s₃ s₁₂ s₂₃ s₁₃ sᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  subtR3 : (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set) (FA₃ : Y₃ → Set) (RA₁₂ : RelF Y₁₂ FA₁ FA₂) (RA₂₃ : RelF Y₂₃ FA₂ FA₃) (RA₁₃ : RelF Y₁₃ FA₁ FA₃)
           (TA : TriF Yᵀ FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃)
           (t₁ : (y : Y₁) → FA₁ y) (t₂ : (y : Y₂) → FA₂ y) (t₃ : (y : Y₃) → FA₃ y)
           (t₁₂ : TmR Y₁₂ RA₁₂ t₁ t₂) (t₂₃ : TmR Y₂₃ RA₂₃ t₂ t₃) (t₁₃ : TmR Y₁₃ RA₁₃ t₁ t₃) (tᵀ : TmT Yᵀ TA t₁ t₂ t₃ t₁₂ t₂₃ t₁₃)
           {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} {f₃ g₃ : X₃ → Y₃} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (P₃ : f₃ ≡ᶠ g₃)
           {σ₁₂ : SubR X₁₂ Y₁₂ f₁ f₂} {τ₁₂ : SubR X₁₂ Y₁₂ g₁ g₂} {σ₂₃ : SubR X₂₃ Y₂₃ f₂ f₃} {τ₂₃ : SubR X₂₃ Y₂₃ g₂ g₃}
           {σ₁₃ : SubR X₁₃ Y₁₃ f₁ f₃} {τ₁₃ : SubR X₁₃ Y₁₃ g₁ g₃}
           (P₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} P₁ P₂ σ₁₂ ≡ᶠ τ₁₂) (P₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} P₂ P₃ σ₂₃ ≡ᶠ τ₂₃)
           (P₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} P₁ P₃ σ₁₃ ≡ᶠ τ₁₃)
           {σᵀ : SubT Xᵀ Yᵀ f₁ f₂ f₃ σ₁₂ σ₂₃ σ₁₃} {τᵀ : SubT Xᵀ Yᵀ g₁ g₂ g₃ τ₁₂ τ₂₃ τ₁₃}
           (Pᵀ : coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ σᵀ ≡ᶠ τᵀ)
           -- the coercions along [≈s] (sym≈s e)
           (D₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ x → FA₁ (g₁ x)) (λ x → FA₂ (g₂ x))} (λ x₁ x₂ x₁₂ → RA₁₂ (g₁ x₁) (g₂ x₂) (τ₁₂ x₁ x₂ x₁₂))
                     (rx (apᶠ (λ f γ → FA₁ (f γ)) (symᶠ P₁)) (apᶠ (λ f γ → FA₂ (f γ)) (symᶠ P₂))
                         (λ x₁ x₂ x₁₂ → RA₁₂ (f₁ x₁) (f₂ x₂) (σ₁₂ x₁ x₂ x₁₂))))
           (D₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ x → FA₂ (g₂ x)) (λ x → FA₃ (g₃ x))} (λ x₂ x₃ x₂₃ → RA₂₃ (g₂ x₂) (g₃ x₃) (τ₂₃ x₂ x₃ x₂₃))
                     (rx (apᶠ (λ f γ → FA₂ (f γ)) (symᶠ P₂)) (apᶠ (λ f γ → FA₃ (f γ)) (symᶠ P₃))
                         (λ x₂ x₃ x₂₃ → RA₂₃ (f₂ x₂) (f₃ x₃) (σ₂₃ x₂ x₃ x₂₃))))
           (D₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ x → FA₁ (g₁ x)) (λ x → FA₃ (g₃ x))} (λ x₁ x₃ x₁₃ → RA₁₃ (g₁ x₁) (g₃ x₃) (τ₁₃ x₁ x₃ x₁₃))
                     (rx (apᶠ (λ f γ → FA₁ (f γ)) (symᶠ P₁)) (apᶠ (λ f γ → FA₃ (f γ)) (symᶠ P₃))
                         (λ x₁ x₃ x₁₃ → RA₁₃ (f₁ x₁) (f₃ x₃) (σ₁₃ x₁ x₃ x₁₃))))
           (Dᵀ : (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (g₁ x₁) (g₂ x₂) (g₃ x₃) (τ₁₂ x₁ x₂ x₁₂) (τ₂₃ x₂ x₃ x₂₃) (τ₁₃ x₁ x₃ x₁₃) (τᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
                 ≡ᶠ rxT {Xᵀ = Xᵀ} (apᶠ (λ f γ → FA₁ (f γ)) (symᶠ P₁)) (apᶠ (λ f γ → FA₂ (f γ)) (symᶠ P₂)) (apᶠ (λ f γ → FA₃ (f γ)) (symᶠ P₃))
                        D₁₂ D₂₃ D₁₃
                        (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (f₁ x₁) (f₂ x₂) (f₃ x₃) (σ₁₂ x₁ x₂ x₁₂) (σ₂₃ x₂ x₃ x₂₃) (σ₁₃ x₁ x₃ x₁₃) (σᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
           (W₁ : (λ x → t₁ (f₁ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₁ (h y')) (symᶠ P₁)) x) (t₁ (g₁ x))))
           (W₂ : (λ x → t₂ (f₂ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₂ (h y')) (symᶠ P₂)) x) (t₂ (g₂ x))))
           (W₃ : (λ x → t₃ (f₃ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₃ (h y')) (symᶠ P₃)) x) (t₃ (g₃ x))))
           (W₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → RA₁₂ (f₁ x₁) (f₂ x₂) (σ₁₂ x₁ x₂ x₁₂)} W₁ W₂ (λ x₁ x₂ x₁₂ → t₁₂ (f₁ x₁) (f₂ x₂) (σ₁₂ x₁ x₂ x₁₂))
                  ≡ᶠ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 D₁₂ x₁ x₂ x₁₂ (t₁ (g₁ x₁)) (t₂ (g₂ x₂))) (t₁₂ (g₁ x₁) (g₂ x₂) (τ₁₂ x₁ x₂ x₁₂))))
           (W₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → RA₂₃ (f₂ x₂) (f₃ x₃) (σ₂₃ x₂ x₃ x₂₃)} W₂ W₃ (λ x₂ x₃ x₂₃ → t₂₃ (f₂ x₂) (f₃ x₃) (σ₂₃ x₂ x₃ x₂₃))
                  ≡ᶠ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 D₂₃ x₂ x₃ x₂₃ (t₂ (g₂ x₂)) (t₃ (g₃ x₃))) (t₂₃ (g₂ x₂) (g₃ x₃) (τ₂₃ x₂ x₃ x₂₃))))
           (W₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → RA₁₃ (f₁ x₁) (f₃ x₃) (σ₁₃ x₁ x₃ x₁₃)} W₁ W₃ (λ x₁ x₃ x₁₃ → t₁₃ (f₁ x₁) (f₃ x₃) (σ₁₃ x₁ x₃ x₁₃))
                  ≡ᶠ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 D₁₃ x₁ x₃ x₁₃ (t₁ (g₁ x₁)) (t₃ (g₃ x₃))) (t₁₃ (g₁ x₁) (g₃ x₃) (τ₁₃ x₁ x₃ x₁₃))))
         → coeTT {Xᵀ = Xᵀ} {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (f₁ x₁) (f₂ x₂) (f₃ x₃) (σ₁₂ x₁ x₂ x₁₂) (σ₂₃ x₂ x₃ x₂₃) (σ₁₃ x₁ x₃ x₁₃) (σᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)}
                 W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
                 (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → tᵀ (f₁ x₁) (f₂ x₂) (f₃ x₃) (σ₁₂ x₁ x₂ x₁₂) (σ₂₃ x₂ x₃ x₂₃) (σ₁₃ x₁ x₃ x₁₃) (σᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
           ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ →
                 coeᶠ (hapT Dᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ (g₁ x₁)) (t₂ (g₂ x₂)) (t₃ (g₃ x₃))
                            (t₁₂ (g₁ x₁) (g₂ x₂) (τ₁₂ x₁ x₂ x₁₂)) (t₂₃ (g₂ x₂) (g₃ x₃) (τ₂₃ x₂ x₃ x₂₃)) (t₁₃ (g₁ x₁) (g₃ x₃) (τ₁₃ x₁ x₃ x₁₃)))
                      (tᵀ (g₁ x₁) (g₂ x₂) (g₃ x₃) (τ₁₂ x₁ x₂ x₁₂) (τ₂₃ x₂ x₃ x₂₃) (τ₁₃ x₁ x₃ x₁₃) (τᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
  subtR3 FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃ TA t₁ t₂ t₃ t₁₂ t₂₃ t₁₃ tᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
         reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coe[]R3 : (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂) (s₃ : X₃ → Y₃) (s₁₂ : SubR X₁₂ Y₁₂ s₁ s₂) (s₂₃ : SubR X₂₃ Y₂₃ s₂ s₃) (s₁₃ : SubR X₁₃ Y₁₃ s₁ s₃)
            (sᵀ : SubT Xᵀ Yᵀ s₁ s₂ s₃ s₁₂ s₂₃ s₁₃)
            {F₁ G₁ : Y₁ → Set} {F₂ G₂ : Y₂ → Set} {F₃ G₃ : Y₃ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂) (P₃ : F₃ ≡ᶠ G₃)
            {RB₁₂ : RelF Y₁₂ G₁ G₂} {RB₂₃ : RelF Y₂₃ G₂ G₃} {RB₁₃ : RelF Y₁₃ G₁ G₃}
            {RA₁₂ : RelF Y₁₂ F₁ F₂} {RA₂₃ : RelF Y₂₃ F₂ F₃} {RA₁₃ : RelF Y₁₃ F₁ F₃}
            (P₁₂ : RA₁₂ ≡ᶠ rx P₁ P₂ RB₁₂) (P₂₃ : RA₂₃ ≡ᶠ rx P₂ P₃ RB₂₃) (P₁₃ : RA₁₃ ≡ᶠ rx P₁ P₃ RB₁₃)
            {TB : TriF Yᵀ G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} {TA : TriF Yᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} (Pᵀ : TA ≡ᶠ rxT P₁ P₂ P₃ P₁₂ P₂₃ P₁₃ TB)
            -- the coercions along []≈ e
            (D₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ x → F₁ (s₁ x)) (λ x → F₂ (s₂ x))} (λ x₁ x₂ x₁₂ → RA₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂))
                      (rx (apᶠ (λ K y' → K (s₁ y')) P₁) (apᶠ (λ K y' → K (s₂ y')) P₂) (λ x₁ x₂ x₁₂ → RB₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂))))
            (D₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ x → F₂ (s₂ x)) (λ x → F₃ (s₃ x))} (λ x₂ x₃ x₂₃ → RA₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃))
                      (rx (apᶠ (λ K y' → K (s₂ y')) P₂) (apᶠ (λ K y' → K (s₃ y')) P₃) (λ x₂ x₃ x₂₃ → RB₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃))))
            (D₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ x → F₁ (s₁ x)) (λ x → F₃ (s₃ x))} (λ x₁ x₃ x₁₃ → RA₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃))
                      (rx (apᶠ (λ K y' → K (s₁ y')) P₁) (apᶠ (λ K y' → K (s₃ y')) P₃) (λ x₁ x₃ x₁₃ → RB₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃))))
            (Dᵀ : (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TA (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
                  ≡ᶠ rxT {Xᵀ = Xᵀ} (apᶠ (λ K y' → K (s₁ y')) P₁) (apᶠ (λ K y' → K (s₂ y')) P₂) (apᶠ (λ K y' → K (s₃ y')) P₃) D₁₂ D₂₃ D₁₃
                         (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TB (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
            {t₁ : (y : Y₁) → F₁ y} {t₂ : (y : Y₂) → F₂ y} {t₃ : (y : Y₃) → F₃ y}
            {t₁₂ : TmR Y₁₂ RA₁₂ t₁ t₂} {t₂₃ : TmR Y₂₃ RA₂₃ t₂ t₃} {t₁₃ : TmR Y₁₃ RA₁₃ t₁ t₃} (tᵀ : TmT Yᵀ TA t₁ t₂ t₃ t₁₂ t₂₃ t₁₃)
            (W₁ : (λ x → coeᶠ (hap P₁ (s₁ x)) (t₁ (s₁ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₁ y')) P₁) x) (t₁ (s₁ x))))
            (W₂ : (λ x → coeᶠ (hap P₂ (s₂ x)) (t₂ (s₂ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₂ y')) P₂) x) (t₂ (s₂ x))))
            (W₃ : (λ x → coeᶠ (hap P₃ (s₃ x)) (t₃ (s₃ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₃ y')) P₃) x) (t₃ (s₃ x))))
            (W₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → RB₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂)} W₁ W₂
                        (λ x₁ x₂ x₁₂ → coeᶠ (hap5 P₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂) (t₁ (s₁ x₁)) (t₂ (s₂ x₂))) (t₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂)))
                   ≡ᶠ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 D₁₂ x₁ x₂ x₁₂ (t₁ (s₁ x₁)) (t₂ (s₂ x₂))) (t₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂))))
            (W₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → RB₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃)} W₂ W₃
                        (λ x₂ x₃ x₂₃ → coeᶠ (hap5 P₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃) (t₂ (s₂ x₂)) (t₃ (s₃ x₃))) (t₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃)))
                   ≡ᶠ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 D₂₃ x₂ x₃ x₂₃ (t₂ (s₂ x₂)) (t₃ (s₃ x₃))) (t₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃))))
            (W₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → RB₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃)} W₁ W₃
                        (λ x₁ x₃ x₁₃ → coeᶠ (hap5 P₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃) (t₁ (s₁ x₁)) (t₃ (s₃ x₃))) (t₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃)))
                   ≡ᶠ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 D₁₃ x₁ x₃ x₁₃ (t₁ (s₁ x₁)) (t₃ (s₃ x₃))) (t₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃))))
          → coeTT {Xᵀ = Xᵀ} {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → TB (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)}
                  W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
                  (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ →
                     coeᶠ (hapT Pᵀ (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)
                                (t₁ (s₁ x₁)) (t₂ (s₂ x₂)) (t₃ (s₃ x₃)) (t₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂)) (t₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃))
                                (t₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃)))
                          (tᵀ (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
            ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ →
                  coeᶠ (hapT Dᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ (s₁ x₁)) (t₂ (s₂ x₂)) (t₃ (s₃ x₃)) (t₁₂ (s₁ x₁) (s₂ x₂) (s₁₂ x₁ x₂ x₁₂))
                             (t₂₃ (s₂ x₂) (s₃ x₃) (s₂₃ x₂ x₃ x₂₃)) (t₁₃ (s₁ x₁) (s₃ x₃) (s₁₃ x₁ x₃ x₁₃)))
                       (tᵀ (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)))
  coe[]R3 s₁ s₂ s₃ s₁₂ s₂₃ s₁₃ sᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
