{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Normal-form evidence as triangles of relational values, for every type
-- former of the language, and its compatibility with the conversions of
-- types.
--
-- Normal-form evidence relates the collage interpretation (subscript ₚ) to
-- the glue of the target interpretation (₂) with partial source data (₁, and
-- the relation ᵣ of Syntax.RelationalModel along F).  Its fibre part is
-- pointwise in the proposition, so that J can be eliminated at each point
-- (NormalForms.Model, NormalForms.Main): at a fixed π the normal-form
-- evidence relates three relational models,
--
--   ⊤  the collage to the source, along the strict projection at π,
--   ᵣ  the source to the target, along F,
--   ⊥  the collage to the target, along the codomain projection,
--
-- by a triangle: for a collage value, a source value and a target value
-- with the three relational values between them, a type gives a
-- predicate (NFF; at hom it says that the collage's fibre path is the
-- relational value ᵣ, over ⊤ and ⊥).  This module has the notions over
-- such predicates (exN, hapN; SubN, TmN, ObN and their coercions; ΣN,
-- ΣNo for context extensions; PON, the identity level; Jᴺ, J with the
-- evidence), the type formers (subN, IdN, ΠN, ΠoN, IdVN), and the
-- generic lemmas for the type conversions.
--
-- As in Syntax.IdentityExtensionGeneric, one level up: each lemma states an
-- outer equality of whole evidence families over the six underlying ones
-- (three interpretations, three relational models), and is proved by
-- matching all of them on reflᶠ (outer K).  Function extensionality for
-- outer equality is not used.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Types where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Foundations.Prelude using (_∙_)

------------------------------------------------------------------------
-- Triangle predicates.

-- A predicate on three relational points (or values) over a collage, a
-- source and a target point.
TB : {Xₚ X₁ X₂ : Set} → (Xₚ → X₁ → Set) → (X₁ → X₂ → Set) → (Xₚ → X₂ → Set) → Set₁
TB {Xₚ} {X₁} {X₂} X⊤ Xᵣ X⊥ = (xₚ : Xₚ) (x₁ : X₁) (x₂ : X₂) → X⊤ xₚ x₁ → Xᵣ x₁ x₂ → X⊥ xₚ x₂ → Set

-- Normal-form evidence of a type: a predicate on its values and their
-- three relational values, over the evidence of points.  A record, so
-- that its indices are solved by injectivity.
record NFF {Xₚ X₁ X₂ : Set} (X⊤ : Xₚ → X₁ → Set) (Xᵣ : X₁ → X₂ → Set) (X⊥ : Xₚ → X₂ → Set) (Xₙ : TB X⊤ Xᵣ X⊥)
           {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
           (R⊤ : RelF X⊤ Fₚ F₁) (Rᵣ : RelF Xᵣ F₁ F₂) (R⊥ : RelF X⊥ Fₚ F₂) : Set₁ where
  constructor nff
  field apn : (xₚ : Xₚ) (x₁ : X₁) (x₂ : X₂) (x⊤ : X⊤ xₚ x₁) (xᵣ : Xᵣ x₁ x₂) (x⊥ : X⊥ xₚ x₂) → Xₙ xₚ x₁ x₂ x⊤ xᵣ x⊥
            → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a₂ : F₂ x₂) → R⊤ xₚ x₁ x⊤ aₚ a₁ → Rᵣ x₁ x₂ xᵣ a₁ a₂ → R⊥ xₚ x₂ x⊥ aₚ a₂ → Set
open NFF public

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  -- Reindexing along outer equalities of the three families and their
  -- three relations (by a copattern).
  exN : {Fₚ Gₚ : Xₚ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
        {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
        {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
        (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
      → RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤ → RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ → RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥
      → NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥ → NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥
  apn (exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ N) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥ =
    apn N xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (coeᶠ (hap Pₚ xₚ) aₚ) (coeᶠ (hap P₁ x₁) a₁) (coeᶠ (hap P₂ x₂) a₂)
        (coeᶠ (hap5 P⊤ xₚ x₁ x⊤ aₚ a₁) a⊤) (coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ a₁ a₂) aᵣ) (coeᶠ (hap5 P⊥ xₚ x₂ x⊥ aₚ a₂) a⊥)

  hapN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
         {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂}
         {N N' : NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥} → N ≡ᶠ N'
       → (xₚ : Xₚ) (x₁ : X₁) (x₂ : X₂) (x⊤ : X⊤ xₚ x₁) (xᵣ : Xᵣ x₁ x₂) (x⊥ : X⊥ xₚ x₂) (xₙ : Xₙ xₚ x₁ x₂ x⊤ xᵣ x⊥)
         (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a₂ : F₂ x₂) (a⊤ : R⊤ xₚ x₁ x⊤ aₚ a₁) (aᵣ : Rᵣ x₁ x₂ xᵣ a₁ a₂) (a⊥ : R⊥ xₚ x₂ x⊥ aₚ a₂)
       → apn N xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥ ≡ᶠ apn N' xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥
  hapN reflᶠ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥ = reflᶠ

------------------------------------------------------------------------
-- Evidence of maps of points, of values, and of object paths, and their
-- transport along outer equalities of the underlying data.

SubN : {Xₚ X₁ X₂ Yₚ Y₁ Y₂ : Set}
       (X⊤ : Xₚ → X₁ → Set) (Xᵣ : X₁ → X₂ → Set) (X⊥ : Xₚ → X₂ → Set)
       (Y⊤ : Yₚ → Y₁ → Set) (Yᵣ : Y₁ → Y₂ → Set) (Y⊥ : Yₚ → Y₂ → Set)
       (Xₙ : TB X⊤ Xᵣ X⊥) (Yₙ : TB Y⊤ Yᵣ Y⊥)
       (fₚ : Xₚ → Yₚ) (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂)
     → SubR X⊤ Y⊤ fₚ f₁ → SubR Xᵣ Yᵣ f₁ f₂ → SubR X⊥ Y⊥ fₚ f₂ → Set
SubN {Xₚ} {X₁} {X₂} X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ f⊤ fᵣ f⊥ =
  (xₚ : Xₚ) (x₁ : X₁) (x₂ : X₂) (x⊤ : X⊤ xₚ x₁) (xᵣ : Xᵣ x₁ x₂) (x⊥ : X⊥ xₚ x₂) → Xₙ xₚ x₁ x₂ x⊤ xᵣ x⊥
  → Yₙ (fₚ xₚ) (f₁ x₁) (f₂ x₂) (f⊤ xₚ x₁ x⊤) (fᵣ x₁ x₂ xᵣ) (f⊥ xₚ x₂ x⊥)

module _ {Xₚ X₁ X₂ Yₚ Y₁ Y₂ : Set}
         {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set}
         {Y⊤ : Yₚ → Y₁ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Y⊥ : Yₚ → Y₂ → Set}
         {Xₙ : TB X⊤ Xᵣ X⊥} {Yₙ : TB Y⊤ Yᵣ Y⊥} where

  coeSN : {fₚ gₚ : Xₚ → Yₚ} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
          {f⊤ : SubR X⊤ Y⊤ fₚ f₁} {fᵣ : SubR Xᵣ Yᵣ f₁ f₂} {f⊥ : SubR X⊥ Y⊥ fₚ f₂}
          {g⊤ : SubR X⊤ Y⊤ gₚ g₁} {gᵣ : SubR Xᵣ Yᵣ g₁ g₂} {g⊥ : SubR X⊥ Y⊥ gₚ g₂}
          (Pₚ : fₚ ≡ᶠ gₚ) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
        → coeS {Xᵣ = X⊤} {Yᵣ = Y⊤} Pₚ P₁ f⊤ ≡ᶠ g⊤ → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ fᵣ ≡ᶠ gᵣ
        → coeS {Xᵣ = X⊥} {Yᵣ = Y⊥} Pₚ P₂ f⊥ ≡ᶠ g⊥
        → SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ f⊤ fᵣ f⊥ → SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ gₚ g₁ g₂ g⊤ gᵣ g⊥
  coeSN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

TmN : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥}
      {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
      {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂}
    → NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥
    → (sₚ : (x : Xₚ) → Fₚ x) (s₁ : (x : X₁) → F₁ x) (s₂ : (x : X₂) → F₂ x)
    → TmR X⊤ R⊤ sₚ s₁ → TmR Xᵣ Rᵣ s₁ s₂ → TmR X⊥ R⊥ sₚ s₂ → Set
TmN {Xₚ} {X₁} {X₂} {X⊤} {Xᵣ} {X⊥} {Xₙ} N sₚ s₁ s₂ s⊤ sᵣ s⊥ =
  (xₚ : Xₚ) (x₁ : X₁) (x₂ : X₂) (x⊤ : X⊤ xₚ x₁) (xᵣ : Xᵣ x₁ x₂) (x⊥ : X⊥ xₚ x₂) (xₙ : Xₙ xₚ x₁ x₂ x⊤ xᵣ x⊥)
  → apn N xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (sₚ xₚ) (s₁ x₁) (s₂ x₂) (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥)

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  coeTN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
          {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂} {N : NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥}
          {sₚ tₚ : (x : Xₚ) → Fₚ x} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
          {s⊤ : TmR X⊤ R⊤ sₚ s₁} {sᵣ : TmR Xᵣ Rᵣ s₁ s₂} {s⊥ : TmR X⊥ R⊥ sₚ s₂}
          {t⊤ : TmR X⊤ R⊤ tₚ t₁} {tᵣ : TmR Xᵣ Rᵣ t₁ t₂} {t⊥ : TmR X⊥ R⊥ tₚ t₂}
          (Sₚ : sₚ ≡ᶠ tₚ) (S₁ : s₁ ≡ᶠ t₁) (S₂ : s₂ ≡ᶠ t₂)
        → coeT {Xᵣ = X⊤} {R = R⊤} Sₚ S₁ s⊤ ≡ᶠ t⊤ → coeT {Xᵣ = Xᵣ} {R = Rᵣ} S₁ S₂ sᵣ ≡ᶠ tᵣ
        → coeT {Xᵣ = X⊥} {R = R⊥} Sₚ S₂ s⊥ ≡ᶠ t⊥
        → TmN N sₚ s₁ s₂ s⊤ sᵣ s⊥ → TmN N tₚ t₁ t₂ t⊤ tᵣ t⊥
  coeTN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

  -- Objects: the three object paths form a triangle.
  ObN : {O : Set} {fₚ : Xₚ → O} {f₁ : X₁ → O} {f₂ : X₂ → O}
      → ObR {Xᵣ = X⊤} fₚ f₁ → ObR {Xᵣ = Xᵣ} f₁ f₂ → ObR {Xᵣ = X⊥} fₚ f₂ → Set
  ObN u⊤ uᵣ u⊥ =
    (xₚ : Xₚ) (x₁ : X₁) (x₂ : X₂) (x⊤ : X⊤ xₚ x₁) (xᵣ : Xᵣ x₁ x₂) (x⊥ : X⊥ xₚ x₂) → Xₙ xₚ x₁ x₂ x⊤ xᵣ x⊥
    → u⊥ xₚ x₂ x⊥ ≡ u⊤ xₚ x₁ x⊤ ∙ uᵣ x₁ x₂ xᵣ

  coeON : {O : Set} {fₚ gₚ : Xₚ → O} {f₁ g₁ : X₁ → O} {f₂ g₂ : X₂ → O}
          {u⊤ : ObR {Xᵣ = X⊤} fₚ f₁} {uᵣ : ObR {Xᵣ = Xᵣ} f₁ f₂} {u⊥ : ObR {Xᵣ = X⊥} fₚ f₂}
          {v⊤ : ObR {Xᵣ = X⊤} gₚ g₁} {vᵣ : ObR {Xᵣ = Xᵣ} g₁ g₂} {v⊥ : ObR {Xᵣ = X⊥} gₚ g₂}
          (pₚ : fₚ ≡ᶠ gₚ) (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
        → coeO pₚ p₁ u⊤ ≡ᶠ v⊤ → coeO p₁ p₂ uᵣ ≡ᶠ vᵣ → coeO pₚ p₂ u⊥ ≡ᶠ v⊥
        → ObN u⊤ uᵣ u⊥ → ObN v⊤ vᵣ v⊥
  coeON reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

------------------------------------------------------------------------
-- Evidence at context extensions, by a type and by an object.

ΣN : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} (Xₙ : TB X⊤ Xᵣ X⊥)
     {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
     {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂}
   → NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥ → TB (ΣR X⊤ R⊤) (ΣR Xᵣ Rᵣ) (ΣR X⊥ R⊥)
ΣN Xₙ N yₚ y₁ y₂ y⊤ yᵣ y⊥ =
  Σ (Xₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥))
    (λ xₙ → apn N (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) xₙ
                  (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥))

-- The relation of objects.
OR : {X₁ X₂ : Set} (Xᵣ : X₁ → X₂ → Set) {O : Set} → RelF Xᵣ (λ _ → O) (λ _ → O)
OR Xᵣ x₁ x₂ xᵣ o₁ o₂ = o₁ ≡ o₂

ΣNo : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} (Xₙ : TB X⊤ Xᵣ X⊥) {O : Set}
    → TB (ΣR X⊤ (OR X⊤ {O})) (ΣR Xᵣ (OR Xᵣ {O})) (ΣR X⊥ (OR X⊥ {O}))
ΣNo Xₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ =
  Σ (Xₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥)) (λ _ → snd y⊥ ≡ snd y⊤ ∙ snd yᵣ)

------------------------------------------------------------------------
-- The identity level: paths over three paths and three relational
-- paths over them, in a triangle predicate.

PON : {Aₚ A₁ A₂ : Set} (R⊤ : Aₚ → A₁ → Set) (Rᵣ : A₁ → A₂ → Set) (R⊥ : Aₚ → A₂ → Set) (Q : TB R⊤ Rᵣ R⊥)
      {sₚ tₚ : Aₚ} {s₁ t₁ : A₁} {s₂ t₂ : A₂}
      {s⊤ : R⊤ sₚ s₁} {t⊤ : R⊤ tₚ t₁} {sᵣ : Rᵣ s₁ s₂} {tᵣ : Rᵣ t₁ t₂} {s⊥ : R⊥ sₚ s₂} {t⊥ : R⊥ tₚ t₂}
      (qₚ : sₚ ≡ tₚ) (q₁ : s₁ ≡ t₁) (q₂ : s₂ ≡ t₂)
    → PathOver2 R⊤ qₚ q₁ s⊤ t⊤ → PathOver2 Rᵣ q₁ q₂ sᵣ tᵣ → PathOver2 R⊥ qₚ q₂ s⊥ t⊥
    → Q sₚ s₁ s₂ s⊤ sᵣ s⊥ → Q tₚ t₁ t₂ t⊤ tᵣ t⊥ → Set
PON R⊤ Rᵣ R⊥ Q refl refl refl refl refl refl n n' = n ≡ n'

-- J on the based path spaces of the three values, the three relations
-- and the evidence.
Jᴺ : {Aₚ A₁ A₂ : Set} (R⊤ : Aₚ → A₁ → Set) (Rᵣ : A₁ → A₂ → Set) (R⊥ : Aₚ → A₂ → Set) (Q : TB R⊤ Rᵣ R⊥)
     {sₚ : Aₚ} {s₁ : A₁} {s₂ : A₂} {s⊤ : R⊤ sₚ s₁} {sᵣ : Rᵣ s₁ s₂} {s⊥ : R⊥ sₚ s₂} (sₙ : Q sₚ s₁ s₂ s⊤ sᵣ s⊥)
     (Cₚ : (z : Aₚ) → sₚ ≡ z → Set) (C₁ : (z : A₁) → s₁ ≡ z → Set) (C₂ : (z : A₂) → s₂ ≡ z → Set)
     (C⊤ : (zₚ : Aₚ) (z₁ : A₁) (z⊤ : R⊤ zₚ z₁) (qₚ : sₚ ≡ zₚ) (q₁ : s₁ ≡ z₁) → PathOver2 R⊤ qₚ q₁ s⊤ z⊤
         → Cₚ zₚ qₚ → C₁ z₁ q₁ → Set)
     (Cᵣ : (z₁ : A₁) (z₂ : A₂) (zᵣ : Rᵣ z₁ z₂) (q₁ : s₁ ≡ z₁) (q₂ : s₂ ≡ z₂) → PathOver2 Rᵣ q₁ q₂ sᵣ zᵣ
         → C₁ z₁ q₁ → C₂ z₂ q₂ → Set)
     (C⊥ : (zₚ : Aₚ) (z₂ : A₂) (z⊥ : R⊥ zₚ z₂) (qₚ : sₚ ≡ zₚ) (q₂ : s₂ ≡ z₂) → PathOver2 R⊥ qₚ q₂ s⊥ z⊥
         → Cₚ zₚ qₚ → C₂ z₂ q₂ → Set)
     (M : (zₚ : Aₚ) (z₁ : A₁) (z₂ : A₂) (z⊤ : R⊤ zₚ z₁) (zᵣ : Rᵣ z₁ z₂) (z⊥ : R⊥ zₚ z₂) (zₙ : Q zₚ z₁ z₂ z⊤ zᵣ z⊥)
          (qₚ : sₚ ≡ zₚ) (q₁ : s₁ ≡ z₁) (q₂ : s₂ ≡ z₂)
          (q⊤ : PathOver2 R⊤ qₚ q₁ s⊤ z⊤) (qᵣ : PathOver2 Rᵣ q₁ q₂ sᵣ zᵣ) (q⊥ : PathOver2 R⊥ qₚ q₂ s⊥ z⊥)
        → PON R⊤ Rᵣ R⊥ Q qₚ q₁ q₂ q⊤ qᵣ q⊥ sₙ zₙ
        → (cₚ : Cₚ zₚ qₚ) (c₁ : C₁ z₁ q₁) (c₂ : C₂ z₂ q₂)
        → C⊤ zₚ z₁ z⊤ qₚ q₁ q⊤ cₚ c₁ → Cᵣ z₁ z₂ zᵣ q₁ q₂ qᵣ c₁ c₂ → C⊥ zₚ z₂ z⊥ qₚ q₂ q⊥ cₚ c₂ → Set)
     {dₚ : Cₚ sₚ refl} {d₁ : C₁ s₁ refl} {d₂ : C₂ s₂ refl}
     {d⊤ : C⊤ sₚ s₁ s⊤ refl refl refl dₚ d₁} {dᵣ : Cᵣ s₁ s₂ sᵣ refl refl refl d₁ d₂} {d⊥ : C⊥ sₚ s₂ s⊥ refl refl refl dₚ d₂}
     (dₙ : M sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ refl refl refl refl refl refl refl dₚ d₁ d₂ d⊤ dᵣ d⊥)
     {zₚ : Aₚ} {z₁ : A₁} {z₂ : A₂} {z⊤ : R⊤ zₚ z₁} {zᵣ : Rᵣ z₁ z₂} {z⊥ : R⊥ zₚ z₂} (zₙ : Q zₚ z₁ z₂ z⊤ zᵣ z⊥)
     (qₚ : sₚ ≡ zₚ) (q₁ : s₁ ≡ z₁) (q₂ : s₂ ≡ z₂)
     (q⊤ : PathOver2 R⊤ qₚ q₁ s⊤ z⊤) (qᵣ : PathOver2 Rᵣ q₁ q₂ sᵣ zᵣ) (q⊥ : PathOver2 R⊥ qₚ q₂ s⊥ z⊥)
     (qₙ : PON R⊤ Rᵣ R⊥ Q qₚ q₁ q₂ q⊤ qᵣ q⊥ sₙ zₙ)
   → M zₚ z₁ z₂ z⊤ zᵣ z⊥ zₙ qₚ q₁ q₂ q⊤ qᵣ q⊥ qₙ (Jstd Cₚ dₚ qₚ) (Jstd C₁ d₁ q₁) (Jstd C₂ d₂ q₂)
       (JR R⊤ s⊤ Cₚ C₁ C⊤ d⊤ qₚ q₁ q⊤) (JR Rᵣ sᵣ C₁ C₂ Cᵣ dᵣ q₁ q₂ qᵣ) (JR R⊥ s⊥ Cₚ C₂ C⊥ d⊥ qₚ q₂ q⊥)
Jᴺ R⊤ Rᵣ R⊥ Q sₙ Cₚ C₁ C₂ C⊤ Cᵣ C⊥ M dₙ zₙ refl refl refl refl refl refl refl = dₙ

------------------------------------------------------------------------
-- The type formers (by copatterns).

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  -- Along a map of points.
  subN : {Yₚ Y₁ Y₂ : Set} {Y⊤ : Yₚ → Y₁ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Y⊥ : Yₚ → Y₂ → Set} {Yₙ : TB Y⊤ Yᵣ Y⊥}
         {Fₚ : Yₚ → Set} {F₁ : Y₁ → Set} {F₂ : Y₂ → Set}
         {R⊤ : RelF Y⊤ Fₚ F₁} {Rᵣ : RelF Yᵣ F₁ F₂} {R⊥ : RelF Y⊥ Fₚ F₂}
         (N : NFF Y⊤ Yᵣ Y⊥ Yₙ R⊤ Rᵣ R⊥)
         (fₚ : Xₚ → Yₚ) (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂)
         (f⊤ : SubR X⊤ Y⊤ fₚ f₁) (fᵣ : SubR Xᵣ Yᵣ f₁ f₂) (f⊥ : SubR X⊥ Y⊥ fₚ f₂)
         (fₙ : SubN X⊤ Xᵣ X⊥ Y⊤ Yᵣ Y⊥ Xₙ Yₙ fₚ f₁ f₂ f⊤ fᵣ f⊥)
       → NFF X⊤ Xᵣ X⊥ Xₙ {F₁ = λ x → F₁ (f₁ x)}
             (λ xₚ x₁ x⊤ → R⊤ (fₚ xₚ) (f₁ x₁) (f⊤ xₚ x₁ x⊤)) (λ x₁ x₂ xᵣ → Rᵣ (f₁ x₁) (f₂ x₂) (fᵣ x₁ x₂ xᵣ))
             (λ xₚ x₂ x⊥ → R⊥ (fₚ xₚ) (f₂ x₂) (f⊥ xₚ x₂ x⊥))
  apn (subN N fₚ f₁ f₂ f⊤ fᵣ f⊥ fₙ) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ =
    apn N (fₚ xₚ) (f₁ x₁) (f₂ x₂) (f⊤ xₚ x₁ x⊤) (fᵣ x₁ x₂ xᵣ) (f⊥ xₚ x₂ x⊥) (fₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)

  -- Identity types: paths over, between the evidence at the ends.
  IdN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
        {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂}
        (N : NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥)
        {sₚ tₚ : (x : Xₚ) → Fₚ x} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
        {s⊤ : TmR X⊤ R⊤ sₚ s₁} {sᵣ : TmR Xᵣ Rᵣ s₁ s₂} {s⊥ : TmR X⊥ R⊥ sₚ s₂}
        {t⊤ : TmR X⊤ R⊤ tₚ t₁} {tᵣ : TmR Xᵣ Rᵣ t₁ t₂} {t⊥ : TmR X⊥ R⊥ tₚ t₂}
        (sₙ : TmN N sₚ s₁ s₂ s⊤ sᵣ s⊥) (tₙ : TmN N tₚ t₁ t₂ t⊤ tᵣ t⊥)
      → NFF X⊤ Xᵣ X⊥ Xₙ {λ x → sₚ x ≡ tₚ x} {λ x → s₁ x ≡ t₁ x} {λ x → s₂ x ≡ t₂ x}
            (λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (R⊤ xₚ x₁ x⊤) qₚ q₁ (s⊤ xₚ x₁ x⊤) (t⊤ xₚ x₁ x⊤))
            (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (Rᵣ x₁ x₂ xᵣ) q₁ q₂ (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
            (λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (R⊥ xₚ x₂ x⊥) qₚ q₂ (s⊥ xₚ x₂ x⊥) (t⊥ xₚ x₂ x⊥))
  apn (IdN {R⊤ = R⊤} {Rᵣ} {R⊥} N sₙ tₙ) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ qₚ q₁ q₂ q⊤ qᵣ q⊥ =
    PON (R⊤ xₚ x₁ x⊤) (Rᵣ x₁ x₂ xᵣ) (R⊥ xₚ x₂ x⊥) (apn N xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) qₚ q₁ q₂ q⊤ qᵣ q⊥
        (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)

  -- Π: arguments with evidence to results with evidence.
  ΠN : {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
       {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
       (NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥)
       {Gₚ : Σ Xₚ Fₚ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
       {RB⊤ : RelF (ΣR X⊤ RA⊤) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ RAᵣ) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ RA⊥) Gₚ G₂}
       (NB : NFF (ΣR X⊤ RA⊤) (ΣR Xᵣ RAᵣ) (ΣR X⊥ RA⊥) (ΣN Xₙ NA) RB⊤ RBᵣ RB⊥)
     → NFF X⊤ Xᵣ X⊥ Xₙ {λ x → (a : Fₚ x) → Gₚ (x , a)} {λ x → (a : F₁ x) → G₁ (x , a)} {λ x → (a : F₂ x) → G₂ (x , a)}
           (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁)
                              → RB⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁))
           (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂)
                              → RBᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
           (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ xₚ) (a₂ : F₂ x₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
                              → RB⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂))
  apn (ΠN {Fₚ} {F₁} {F₂} {RA⊤} {RAᵣ} {RA⊥} NA NB) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ fₚ f₁ f₂ f⊤ fᵣ f⊥ =
    (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a₂ : F₂ x₂)
    (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
    (aₙ : apn NA xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥)
    → apn NB (xₚ , aₚ) (x₁ , a₁) (x₂ , a₂) (x⊤ , a⊤) (xᵣ , aᵣ) (x⊥ , a⊥) (xₙ , aₙ)
             (fₚ aₚ) (f₁ a₁) (f₂ a₂) (f⊤ aₚ a₁ a⊤) (fᵣ a₁ a₂ aᵣ) (f⊥ aₚ a₂ a⊥)

  -- Πo: objects related by a triangle of paths.
  ΠoN : {O : Set} {Gₚ : Σ Xₚ (λ _ → O) → Set} {G₁ : Σ X₁ (λ _ → O) → Set} {G₂ : Σ X₂ (λ _ → O) → Set}
        {RB⊤ : RelF (ΣR X⊤ (OR X⊤)) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ (OR Xᵣ)) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ (OR X⊥)) Gₚ G₂}
        (NB : NFF (ΣR X⊤ (OR X⊤)) (ΣR Xᵣ (OR Xᵣ)) (ΣR X⊥ (OR X⊥)) (ΣNo Xₙ) RB⊤ RBᵣ RB⊥)
      → NFF X⊤ Xᵣ X⊥ Xₙ {λ x → (o : O) → Gₚ (x , o)} {λ x → (o : O) → G₁ (x , o)} {λ x → (o : O) → G₂ (x , o)}
            (λ xₚ x₁ x⊤ fₚ f₁ → (oₚ o₁ : O) (q : oₚ ≡ o₁) → RB⊤ (xₚ , oₚ) (x₁ , o₁) (x⊤ , q) (fₚ oₚ) (f₁ o₁))
            (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (q : o₁ ≡ o₂) → RBᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , q) (f₁ o₁) (f₂ o₂))
            (λ xₚ x₂ x⊥ fₚ f₂ → (oₚ o₂ : O) (q : oₚ ≡ o₂) → RB⊥ (xₚ , oₚ) (x₂ , o₂) (x⊥ , q) (fₚ oₚ) (f₂ o₂))
  apn (ΠoN {O} NB) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ fₚ f₁ f₂ f⊤ fᵣ f⊥ =
    (oₚ o₁ o₂ : O) (q⊤ : oₚ ≡ o₁) (qᵣ : o₁ ≡ o₂) (q⊥ : oₚ ≡ o₂) (qₙ : q⊥ ≡ q⊤ ∙ qᵣ)
    → apn NB (xₚ , oₚ) (x₁ , o₁) (x₂ , o₂) (x⊤ , q⊤) (xᵣ , qᵣ) (x⊥ , q⊥) (xₙ , qₙ)
             (fₚ oₚ) (f₁ o₁) (f₂ o₂) (f⊤ oₚ o₁ q⊤) (fᵣ o₁ o₂ qᵣ) (f⊥ oₚ o₂ q⊥)

-- The relation of the based path space of a type and a point (the
-- context Γ ▷ A ▷ IdV A a in Syntax.RelationalModel's model).
ΣVR : {X₁ X₂ : Set} (Xᵣ : X₁ → X₂ → Set) {F₁ : X₁ → Set} {F₂ : X₂ → Set} (R : RelF Xᵣ F₁ F₂)
      {a₁ : (x : X₁) → F₁ x} {a₂ : (x : X₂) → F₂ x} (aᵣ : TmR Xᵣ R a₁ a₂)
    → Σ (Σ X₁ F₁) (λ p → a₁ (fst p) ≡ snd p) → Σ (Σ X₂ F₂) (λ p → a₂ (fst p) ≡ snd p) → Set
ΣVR Xᵣ R aᵣ =
  ΣR (ΣR Xᵣ R) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (R (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (aᵣ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))

-- IdV: the evidence path from the point's evidence to the variable's.
IdVN : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} (Xₙ : TB X⊤ Xᵣ X⊥)
       {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
       {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂}
       (N : NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥)
       {aₚ : (x : Xₚ) → Fₚ x} {a₁ : (x : X₁) → F₁ x} {a₂ : (x : X₂) → F₂ x}
       {a⊤ : TmR X⊤ R⊤ aₚ a₁} {aᵣ : TmR Xᵣ Rᵣ a₁ a₂} {a⊥ : TmR X⊥ R⊥ aₚ a₂}
       (aₙ : TmN N aₚ a₁ a₂ a⊤ aᵣ a⊥)
     → NFF (ΣR X⊤ R⊤) (ΣR Xᵣ Rᵣ) (ΣR X⊥ R⊥) (ΣN Xₙ N)
           {λ y → aₚ (fst y) ≡ snd y} {λ y → a₁ (fst y) ≡ snd y} {λ y → a₂ (fst y) ≡ snd y}
           (λ yₚ y₁ y⊤ qₚ q₁ → PathOver2 (R⊤ (fst yₚ) (fst y₁) (fst y⊤)) qₚ q₁ (a⊤ (fst yₚ) (fst y₁) (fst y⊤)) (snd y⊤))
           (λ y₁ y₂ yᵣ q₁ q₂ → PathOver2 (Rᵣ (fst y₁) (fst y₂) (fst yᵣ)) q₁ q₂ (aᵣ (fst y₁) (fst y₂) (fst yᵣ)) (snd yᵣ))
           (λ yₚ y₂ y⊥ qₚ q₂ → PathOver2 (R⊥ (fst yₚ) (fst y₂) (fst y⊥)) qₚ q₂ (a⊥ (fst yₚ) (fst y₂) (fst y⊥)) (snd y⊥))
apn (IdVN Xₙ {R⊤ = R⊤} {Rᵣ} {R⊥} N aₙ) yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ qₚ q₁ q₂ q⊤ qᵣ q⊥ =
  PON (R⊤ (fst yₚ) (fst y₁) (fst y⊤)) (Rᵣ (fst y₁) (fst y₂) (fst yᵣ)) (R⊥ (fst yₚ) (fst y₂) (fst y⊥))
      (apn N (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)) qₚ q₁ q₂ q⊤ qᵣ q⊥
      (aₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)) (snd yₙ)

-- The evidence of the based path space.
ΣVN : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} (Xₙ : TB X⊤ Xᵣ X⊥)
      {Fₚ : Xₚ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
      {R⊤ : RelF X⊤ Fₚ F₁} {Rᵣ : RelF Xᵣ F₁ F₂} {R⊥ : RelF X⊥ Fₚ F₂}
      (N : NFF X⊤ Xᵣ X⊥ Xₙ R⊤ Rᵣ R⊥)
      {aₚ : (x : Xₚ) → Fₚ x} {a₁ : (x : X₁) → F₁ x} {a₂ : (x : X₂) → F₂ x}
      {a⊤ : TmR X⊤ R⊤ aₚ a₁} {aᵣ : TmR Xᵣ Rᵣ a₁ a₂} {a⊥ : TmR X⊥ R⊥ aₚ a₂}
      (aₙ : TmN N aₚ a₁ a₂ a⊤ aᵣ a⊥)
    → TB (ΣVR X⊤ R⊤ a⊤) (ΣVR Xᵣ Rᵣ aᵣ) (ΣVR X⊥ R⊥ a⊥)
ΣVN Xₙ N aₙ = ΣN (ΣN Xₙ N) (IdVN Xₙ N aₙ)

------------------------------------------------------------------------
-- Generic lemmas for the type conversions.

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  symN : {Fₚ Gₚ : Xₚ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
         {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
         {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
         (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
         (P⊤ : RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥)
         {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥}
       → NA ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ NB
       → NB ≡ᶠ exN (symᶠ Pₚ) (symᶠ P₁) (symᶠ P₂) (symR {Xᵣ = X⊤} Pₚ P₁ {RA = RA⊤} {RB = RB⊤} P⊤)
                   (symR {Xᵣ = Xᵣ} P₁ P₂ {RA = RAᵣ} {RB = RBᵣ} Pᵣ) (symR {Xᵣ = X⊥} Pₚ P₂ {RA = RA⊥} {RB = RB⊥} P⊥) NA
  symN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  trN : {Fₚ Gₚ Lₚ : Xₚ → Set} {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set}
        {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
        {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
        {RC⊤ : RelF X⊤ Lₚ L₁} {RCᵣ : RelF Xᵣ L₁ L₂} {RC⊥ : RelF X⊥ Lₚ L₂}
        (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
        (P⊤ : RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥)
        (Qₚ : Gₚ ≡ᶠ Lₚ) (Q₁ : G₁ ≡ᶠ L₁) (Q₂ : G₂ ≡ᶠ L₂)
        (Q⊤ : RB⊤ ≡ᶠ rx Qₚ Q₁ RC⊤) (Qᵣ : RBᵣ ≡ᶠ rx Q₁ Q₂ RCᵣ) (Q⊥ : RB⊥ ≡ᶠ rx Qₚ Q₂ RC⊥)
        {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥} {NC : NFF X⊤ Xᵣ X⊥ Xₙ RC⊤ RCᵣ RC⊥}
      → NA ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ NB → NB ≡ᶠ exN Qₚ Q₁ Q₂ Q⊤ Qᵣ Q⊥ NC
      → NA ≡ᶠ exN (trᶠ Pₚ Qₚ) (trᶠ P₁ Q₁) (trᶠ P₂ Q₂)
                  (trR {Xᵣ = X⊤} Pₚ P₁ Qₚ Q₁ {RA = RA⊤} {RB = RB⊤} {RC = RC⊤} P⊤ Q⊤)
                  (trR {Xᵣ = Xᵣ} P₁ P₂ Q₁ Q₂ {RA = RAᵣ} {RB = RBᵣ} {RC = RCᵣ} Pᵣ Qᵣ)
                  (trR {Xᵣ = X⊥} Pₚ P₂ Qₚ Q₂ {RA = RA⊥} {RB = RB⊥} {RC = RC⊥} P⊥ Q⊥) NC
  trN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  IdCN : {Fₚ Gₚ : Xₚ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
         {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
         {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
         (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
         (P⊤ : RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥)
         {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥}
         (Pₙ : NA ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ NB)
         {sₚ tₚ : (x : Xₚ) → Fₚ x} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
         {sₚ' tₚ' : (x : Xₚ) → Gₚ x} {s₁' t₁' : (x : X₁) → G₁ x} {s₂' t₂' : (x : X₂) → G₂ x}
         {s⊤ : TmR X⊤ RA⊤ sₚ s₁} {sᵣ : TmR Xᵣ RAᵣ s₁ s₂} {s⊥ : TmR X⊥ RA⊥ sₚ s₂}
         {t⊤ : TmR X⊤ RA⊤ tₚ t₁} {tᵣ : TmR Xᵣ RAᵣ t₁ t₂} {t⊥ : TmR X⊥ RA⊥ tₚ t₂}
         {s'⊤ : TmR X⊤ RB⊤ sₚ' s₁'} {s'ᵣ : TmR Xᵣ RBᵣ s₁' s₂'} {s'⊥ : TmR X⊥ RB⊥ sₚ' s₂'}
         {t'⊤ : TmR X⊤ RB⊤ tₚ' t₁'} {t'ᵣ : TmR Xᵣ RBᵣ t₁' t₂'} {t'⊥ : TmR X⊥ RB⊥ tₚ' t₂'}
         {sₙ : TmN NA sₚ s₁ s₂ s⊤ sᵣ s⊥} {tₙ : TmN NA tₚ t₁ t₂ t⊤ tᵣ t⊥}
         {s'ₙ : TmN NB sₚ' s₁' s₂' s'⊤ s'ᵣ s'⊥} {t'ₙ : TmN NB tₚ' t₁' t₂' t'⊤ t'ᵣ t'⊥}
         (Sₚ : (λ x → coeᶠ (hap Pₚ x) (sₚ x)) ≡ᶠ sₚ') (S₁ : (λ x → coeᶠ (hap P₁ x) (s₁ x)) ≡ᶠ s₁')
         (S₂ : (λ x → coeᶠ (hap P₂ x) (s₂ x)) ≡ᶠ s₂')
         (S⊤ : coeT {Xᵣ = X⊤} {R = RB⊤} Sₚ S₁ (λ xₚ x₁ x⊤ → coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (sₚ xₚ) (s₁ x₁)) (s⊤ xₚ x₁ x⊤)) ≡ᶠ s'⊤)
         (Sᵣ : coeT {Xᵣ = Xᵣ} {R = RBᵣ} S₁ S₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᵣ x₁ x₂ xᵣ)) ≡ᶠ s'ᵣ)
         (S⊥ : coeT {Xᵣ = X⊥} {R = RB⊥} Sₚ S₂ (λ xₚ x₂ x⊥ → coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (sₚ xₚ) (s₂ x₂)) (s⊥ xₚ x₂ x⊥)) ≡ᶠ s'⊥)
         (Sₙ : coeTN {N = NB} Sₚ S₁ S₂ S⊤ Sᵣ S⊥
                     (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → coeᶠ (hapN Pₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (sₚ xₚ) (s₁ x₁) (s₂ x₂)
                                                           (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥))
                                                     (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
               ≡ᶠ s'ₙ)
         (Tₚ : (λ x → coeᶠ (hap Pₚ x) (tₚ x)) ≡ᶠ tₚ') (T₁ : (λ x → coeᶠ (hap P₁ x) (t₁ x)) ≡ᶠ t₁')
         (T₂ : (λ x → coeᶠ (hap P₂ x) (t₂ x)) ≡ᶠ t₂')
         (T⊤ : coeT {Xᵣ = X⊤} {R = RB⊤} Tₚ T₁ (λ xₚ x₁ x⊤ → coeᶠ (hap5 P⊤ xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤)) ≡ᶠ t'⊤)
         (Tᵣ : coeT {Xᵣ = Xᵣ} {R = RBᵣ} T₁ T₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)) ≡ᶠ t'ᵣ)
         (T⊥ : coeT {Xᵣ = X⊥} {R = RB⊥} Tₚ T₂ (λ xₚ x₂ x⊥ → coeᶠ (hap5 P⊥ xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥)) ≡ᶠ t'⊥)
         (Tₙ : coeTN {N = NB} Tₚ T₁ T₂ T⊤ Tᵣ T⊥
                     (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → coeᶠ (hapN Pₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (tₚ xₚ) (t₁ x₁) (t₂ x₂)
                                                           (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                                                     (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
               ≡ᶠ t'ₙ)
         (Lₚ : (λ x → sₚ x ≡ tₚ x) ≡ᶠ (λ x → sₚ' x ≡ tₚ' x)) (L₁ : (λ x → s₁ x ≡ t₁ x) ≡ᶠ (λ x → s₁' x ≡ t₁' x))
         (L₂ : (λ x → s₂ x ≡ t₂ x) ≡ᶠ (λ x → s₂' x ≡ t₂' x))
         (L⊤ : _≡ᶠ_ {A = RelF X⊤ (λ x → sₚ x ≡ tₚ x) (λ x → s₁ x ≡ t₁ x)}
                    (λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (RA⊤ xₚ x₁ x⊤) qₚ q₁ (s⊤ xₚ x₁ x⊤) (t⊤ xₚ x₁ x⊤))
                    (rx Lₚ L₁ (λ xₚ x₁ x⊤ qₚ q₁ → PathOver2 (RB⊤ xₚ x₁ x⊤) qₚ q₁ (s'⊤ xₚ x₁ x⊤) (t'⊤ xₚ x₁ x⊤))))
         (Lᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → s₁ x ≡ t₁ x) (λ x → s₂ x ≡ t₂ x)}
                    (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RAᵣ x₁ x₂ xᵣ) q₁ q₂ (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                    (rx L₁ L₂ (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RBᵣ x₁ x₂ xᵣ) q₁ q₂ (s'ᵣ x₁ x₂ xᵣ) (t'ᵣ x₁ x₂ xᵣ))))
         (L⊥ : _≡ᶠ_ {A = RelF X⊥ (λ x → sₚ x ≡ tₚ x) (λ x → s₂ x ≡ t₂ x)}
                    (λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (RA⊥ xₚ x₂ x⊥) qₚ q₂ (s⊥ xₚ x₂ x⊥) (t⊥ xₚ x₂ x⊥))
                    (rx Lₚ L₂ (λ xₚ x₂ x⊥ qₚ q₂ → PathOver2 (RB⊥ xₚ x₂ x⊥) qₚ q₂ (s'⊥ xₚ x₂ x⊥) (t'⊥ xₚ x₂ x⊥))))
       → IdN NA sₙ tₙ ≡ᶠ exN Lₚ L₁ L₂ L⊤ Lᵣ L⊥ (IdN NB s'ₙ t'ₙ)
  IdCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
       reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ΠoCN : {O : Set} {Gₚ Gₚ' : Σ Xₚ (λ _ → O) → Set} {G₁ G₁' : Σ X₁ (λ _ → O) → Set} {G₂ G₂' : Σ X₂ (λ _ → O) → Set}
         (Eₚ : Gₚ ≡ᶠ Gₚ') (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
         {RB⊤ : RelF (ΣR X⊤ (OR X⊤)) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ (OR Xᵣ)) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ (OR X⊥)) Gₚ G₂}
         {RB⊤' : RelF (ΣR X⊤ (OR X⊤)) Gₚ' G₁'} {RBᵣ' : RelF (ΣR Xᵣ (OR Xᵣ)) G₁' G₂'} {RB⊥' : RelF (ΣR X⊥ (OR X⊥)) Gₚ' G₂'}
         (E⊤ : RB⊤ ≡ᶠ rx Eₚ E₁ RB⊤') (Eᵣ : RBᵣ ≡ᶠ rx E₁ E₂ RBᵣ') (E⊥ : RB⊥ ≡ᶠ rx Eₚ E₂ RB⊥')
         {NB : NFF (ΣR X⊤ (OR X⊤)) (ΣR Xᵣ (OR Xᵣ)) (ΣR X⊥ (OR X⊥)) (ΣNo Xₙ) RB⊤ RBᵣ RB⊥}
         {NB' : NFF (ΣR X⊤ (OR X⊤)) (ΣR Xᵣ (OR Xᵣ)) (ΣR X⊥ (OR X⊥)) (ΣNo Xₙ) RB⊤' RBᵣ' RB⊥'}
         (Eₙ : NB ≡ᶠ exN Eₚ E₁ E₂ E⊤ Eᵣ E⊥ NB')
       → ΠoN NB ≡ᶠ exN (apᶠ (λ K x → (o : O) → K (x , o)) Eₚ) (apᶠ (λ K x → (o : O) → K (x , o)) E₁)
                       (apᶠ (λ K x → (o : O) → K (x , o)) E₂)
                       (ΠoCR {Xᵣ = X⊤} Eₚ E₁ {RB = RB⊤} {RB' = RB⊤'} E⊤) (ΠoCR {Xᵣ = Xᵣ} E₁ E₂ {RB = RBᵣ} {RB' = RBᵣ'} Eᵣ)
                       (ΠoCR {Xᵣ = X⊥} Eₚ E₂ {RB = RB⊥} {RB' = RB⊥'} E⊥) (ΠoN NB')
  ΠoCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {Yₚ Y₁ Y₂ Xₚ X₁ X₂ : Set}
         {Y⊤ : Yₚ → Y₁ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Y⊥ : Yₚ → Y₂ → Set}
         {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set}
         {Yₙ : TB Y⊤ Yᵣ Y⊥} {Xₙ : TB X⊤ Xᵣ X⊥} where

  -- (Y: the domain Δ of a substitution, X: its codomain Γ.)
  subNE : (sₚ : Yₚ → Xₚ) (s₁ : Y₁ → X₁) (s₂ : Y₂ → X₂)
          (s⊤ : SubR Y⊤ X⊤ sₚ s₁) (sᵣ : SubR Yᵣ Xᵣ s₁ s₂) (s⊥ : SubR Y⊥ X⊥ sₚ s₂)
          (sₙ : SubN Y⊤ Yᵣ Y⊥ X⊤ Xᵣ X⊥ Yₙ Xₙ sₚ s₁ s₂ s⊤ sᵣ s⊥)
          {Fₚ Gₚ : Xₚ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
          {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
          {RB⊤ : RelF X⊤ Gₚ G₁} {RBᵣ : RelF Xᵣ G₁ G₂} {RB⊥ : RelF X⊥ Gₚ G₂}
          (Pₚ : Fₚ ≡ᶠ Gₚ) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
          (P⊤ : RA⊤ ≡ᶠ rx Pₚ P₁ RB⊤) (Pᵣ : RAᵣ ≡ᶠ rx P₁ P₂ RBᵣ) (P⊥ : RA⊥ ≡ᶠ rx Pₚ P₂ RB⊥)
          {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NB : NFF X⊤ Xᵣ X⊥ Xₙ RB⊤ RBᵣ RB⊥}
        → NA ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ NB
        → subN NA sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ
          ≡ᶠ exN (apᶠ (λ F y → F (sₚ y)) Pₚ) (apᶠ (λ F y → F (s₁ y)) P₁) (apᶠ (λ F y → F (s₂ y)) P₂)
                 (subR {Yᵣ = Y⊤} {Xᵣ = X⊤} sₚ s₁ s⊤ Pₚ P₁ {RA = RA⊤} {RB = RB⊤} P⊤)
                 (subR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} s₁ s₂ sᵣ P₁ P₂ {RA = RAᵣ} {RB = RBᵣ} Pᵣ)
                 (subR {Yᵣ = Y⊥} {Xᵣ = X⊥} sₚ s₂ s⊥ Pₚ P₂ {RA = RA⊥} {RB = RB⊥} P⊥)
                 (subN NB sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ)
  subNE sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  sN : (FAₚ : Xₚ → Set) (FA₁ : X₁ → Set) (FA₂ : X₂ → Set)
       (RA⊤ : RelF X⊤ FAₚ FA₁) (RAᵣ : RelF Xᵣ FA₁ FA₂) (RA⊥ : RelF X⊥ FAₚ FA₂) (NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥)
       {fₚ gₚ : Yₚ → Xₚ} {f₁ g₁ : Y₁ → X₁} {f₂ g₂ : Y₂ → X₂}
       (Pₚ : fₚ ≡ᶠ gₚ) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
       {σ⊤ : SubR Y⊤ X⊤ fₚ f₁} {σᵣ : SubR Yᵣ Xᵣ f₁ f₂} {σ⊥ : SubR Y⊥ X⊥ fₚ f₂}
       {τ⊤ : SubR Y⊤ X⊤ gₚ g₁} {τᵣ : SubR Yᵣ Xᵣ g₁ g₂} {τ⊥ : SubR Y⊥ X⊥ gₚ g₂}
       (P⊤ : coeS {Xᵣ = Y⊤} {Yᵣ = X⊤} Pₚ P₁ σ⊤ ≡ᶠ τ⊤) (Pᵣ : coeS {Xᵣ = Yᵣ} {Yᵣ = Xᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
       (P⊥ : coeS {Xᵣ = Y⊥} {Yᵣ = X⊥} Pₚ P₂ σ⊥ ≡ᶠ τ⊥)
       {σₙ : SubN Y⊤ Yᵣ Y⊥ X⊤ Xᵣ X⊥ Yₙ Xₙ fₚ f₁ f₂ σ⊤ σᵣ σ⊥} {τₙ : SubN Y⊤ Yᵣ Y⊥ X⊤ Xᵣ X⊥ Yₙ Xₙ gₚ g₁ g₂ τ⊤ τᵣ τ⊥}
     → coeSN {Xₙ = Yₙ} {Yₙ = Xₙ} Pₚ P₁ P₂ P⊤ Pᵣ P⊥ σₙ ≡ᶠ τₙ
     → subN NA fₚ f₁ f₂ σ⊤ σᵣ σ⊥ σₙ
       ≡ᶠ exN (apᶠ (λ f γ → FAₚ (f γ)) Pₚ) (apᶠ (λ f γ → FA₁ (f γ)) P₁) (apᶠ (λ f γ → FA₂ (f γ)) P₂)
              (sR {Yᵣ = Y⊤} {Xᵣ = X⊤} FAₚ FA₁ RA⊤ Pₚ P₁ P⊤) (sR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} FA₁ FA₂ RAᵣ P₁ P₂ Pᵣ)
              (sR {Yᵣ = Y⊥} {Xᵣ = X⊥} FAₚ FA₂ RA⊥ Pₚ P₂ P⊥)
              (subN NA gₚ g₁ g₂ τ⊤ τᵣ τ⊥ τₙ)
  sN FAₚ FA₁ FA₂ RA⊤ RAᵣ RA⊥ NA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Object evidence: reindexing, and composition along a substitution.
  oApN : {O : Set} (tₚ : Yₚ → Xₚ) (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂)
         (t⊤ : SubR Y⊤ X⊤ tₚ t₁) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂) (t⊥ : SubR Y⊥ X⊥ tₚ t₂)
         (tₙ : SubN Y⊤ Yᵣ Y⊥ X⊤ Xᵣ X⊥ Yₙ Xₙ tₚ t₁ t₂ t⊤ tᵣ t⊥)
         {fₚ gₚ : Xₚ → O} {f₁ g₁ : X₁ → O} {f₂ g₂ : X₂ → O} (pₚ : fₚ ≡ᶠ gₚ) (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
         {u⊤ : ObR {Xᵣ = X⊤} fₚ f₁} {uᵣ : ObR {Xᵣ = Xᵣ} f₁ f₂} {u⊥ : ObR {Xᵣ = X⊥} fₚ f₂}
         {v⊤ : ObR {Xᵣ = X⊤} gₚ g₁} {vᵣ : ObR {Xᵣ = Xᵣ} g₁ g₂} {v⊥ : ObR {Xᵣ = X⊥} gₚ g₂}
         (U⊤ : coeO pₚ p₁ u⊤ ≡ᶠ v⊤) (Uᵣ : coeO p₁ p₂ uᵣ ≡ᶠ vᵣ) (U⊥ : coeO pₚ p₂ u⊥ ≡ᶠ v⊥)
         {uₙ : ObN {Xₙ = Xₙ} u⊤ uᵣ u⊥} {vₙ : ObN {Xₙ = Xₙ} v⊤ vᵣ v⊥}
       → coeON {Xₙ = Xₙ} pₚ p₁ p₂ U⊤ Uᵣ U⊥ uₙ ≡ᶠ vₙ
       → coeON {Xₙ = Yₙ} (apᶠ (λ f y → f (tₚ y)) pₚ) (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₂ y)) p₂)
               (oApR {Yᵣ = Y⊤} {Xᵣ = X⊤} tₚ t₁ t⊤ pₚ p₁ U⊤) (oApR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} t₁ t₂ tᵣ p₁ p₂ Uᵣ)
               (oApR {Yᵣ = Y⊥} {Xᵣ = X⊥} tₚ t₂ t⊥ pₚ p₂ U⊥)
               (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → uₙ (tₚ yₚ) (t₁ y₁) (t₂ y₂) (t⊤ yₚ y₁ y⊤) (tᵣ y₁ y₂ yᵣ) (t⊥ yₚ y₂ y⊥)
                                            (tₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ))
         ≡ᶠ (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → vₙ (tₚ yₚ) (t₁ y₁) (t₂ y₂) (t⊤ yₚ y₁ y⊤) (tᵣ y₁ y₂ yᵣ) (t⊥ yₚ y₂ y⊥)
                                            (tₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ))
  oApN tₚ t₁ t₂ t⊤ tᵣ t⊥ tₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  oTrN : {O : Set} (tₚ : Yₚ → Xₚ) (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂)
         (t⊤ : SubR Y⊤ X⊤ tₚ t₁) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂) (t⊥ : SubR Y⊥ X⊥ tₚ t₂)
         (tₙ : SubN Y⊤ Yᵣ Y⊥ X⊤ Xᵣ X⊥ Yₙ Xₙ tₚ t₁ t₂ t⊤ tᵣ t⊥)
         {fₚ gₚ : Xₚ → O} {f₁ g₁ : X₁ → O} {f₂ g₂ : X₂ → O} (pₚ : fₚ ≡ᶠ gₚ) (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
         {hₚ : Yₚ → O} {h₁ : Y₁ → O} {h₂ : Y₂ → O}
         (qₚ : (λ y → gₚ (tₚ y)) ≡ᶠ hₚ) (q₁ : (λ y → g₁ (t₁ y)) ≡ᶠ h₁) (q₂ : (λ y → g₂ (t₂ y)) ≡ᶠ h₂)
         {u⊤ : ObR {Xᵣ = X⊤} fₚ f₁} {uᵣ : ObR {Xᵣ = Xᵣ} f₁ f₂} {u⊥ : ObR {Xᵣ = X⊥} fₚ f₂}
         {v⊤ : ObR {Xᵣ = X⊤} gₚ g₁} {vᵣ : ObR {Xᵣ = Xᵣ} g₁ g₂} {v⊥ : ObR {Xᵣ = X⊥} gₚ g₂}
         {w⊤ : ObR {Xᵣ = Y⊤} hₚ h₁} {wᵣ : ObR {Xᵣ = Yᵣ} h₁ h₂} {w⊥ : ObR {Xᵣ = Y⊥} hₚ h₂}
         (U⊤ : coeO pₚ p₁ u⊤ ≡ᶠ v⊤) (Uᵣ : coeO p₁ p₂ uᵣ ≡ᶠ vᵣ) (U⊥ : coeO pₚ p₂ u⊥ ≡ᶠ v⊥)
         (W⊤ : coeO qₚ q₁ (λ yₚ y₁ y⊤ → v⊤ (tₚ yₚ) (t₁ y₁) (t⊤ yₚ y₁ y⊤)) ≡ᶠ w⊤)
         (Wᵣ : coeO q₁ q₂ (λ y₁ y₂ yᵣ → vᵣ (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ wᵣ)
         (W⊥ : coeO qₚ q₂ (λ yₚ y₂ y⊥ → v⊥ (tₚ yₚ) (t₂ y₂) (t⊥ yₚ y₂ y⊥)) ≡ᶠ w⊥)
         {uₙ : ObN {Xₙ = Xₙ} u⊤ uᵣ u⊥} {vₙ : ObN {Xₙ = Xₙ} v⊤ vᵣ v⊥} {wₙ : ObN {Xₙ = Yₙ} w⊤ wᵣ w⊥}
       → coeON {Xₙ = Xₙ} pₚ p₁ p₂ U⊤ Uᵣ U⊥ uₙ ≡ᶠ vₙ
       → coeON {Xₙ = Yₙ} qₚ q₁ q₂ W⊤ Wᵣ W⊥
               (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → vₙ (tₚ yₚ) (t₁ y₁) (t₂ y₂) (t⊤ yₚ y₁ y⊤) (tᵣ y₁ y₂ yᵣ) (t⊥ yₚ y₂ y⊥)
                                            (tₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ))
         ≡ᶠ wₙ
       → coeON {Xₙ = Yₙ} (trᶠ (apᶠ (λ f y → f (tₚ y)) pₚ) qₚ) (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁)
               (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂)
               (oTrR {Yᵣ = Y⊤} {Xᵣ = X⊤} tₚ t₁ t⊤ pₚ p₁ qₚ q₁ U⊤ W⊤) (oTrR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} t₁ t₂ tᵣ p₁ p₂ q₁ q₂ Uᵣ Wᵣ)
               (oTrR {Yᵣ = Y⊥} {Xᵣ = X⊥} tₚ t₂ t⊥ pₚ p₂ qₚ q₂ U⊥ W⊥)
               (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → uₙ (tₚ yₚ) (t₁ y₁) (t₂ y₂) (t⊤ yₚ y₁ y⊤) (tᵣ y₁ y₂ yᵣ) (t⊥ yₚ y₂ y⊥)
                                            (tₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ))
         ≡ᶠ wₙ
  oTrN tₚ t₁ t₂ t⊤ tᵣ t⊥ tₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  -- Π along a conversion of the domain and of the codomain over it.
  ΠCN : {Fₚ Fₚ' : Xₚ → Set} {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set}
        {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
        {RA⊤' : RelF X⊤ Fₚ' F₁'} {RAᵣ' : RelF Xᵣ F₁' F₂'} {RA⊥' : RelF X⊥ Fₚ' F₂'}
        (Dₚ : Fₚ ≡ᶠ Fₚ') (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂')
        (D⊤ : RA⊤ ≡ᶠ rx Dₚ D₁ RA⊤') (Dᵣ : RAᵣ ≡ᶠ rx D₁ D₂ RAᵣ') (D⊥ : RA⊥ ≡ᶠ rx Dₚ D₂ RA⊥')
        {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NA' : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤' RAᵣ' RA⊥'}
        (Dₙ : NA ≡ᶠ exN Dₚ D₁ D₂ D⊤ Dᵣ D⊥ NA')
        -- the coercions of the bound variable (the models' ⟦ []≈ d ⟧ at wk)
        (SD⊤ : _≡ᶠ_ {A = RelF (ΣR X⊤ RA⊤) (λ y → Fₚ (fst y)) (λ y → F₁ (fst y))}
                    (λ yₚ y₁ y⊤ → RA⊤ (fst yₚ) (fst y₁) (fst y⊤))
                    (rx (apᶠ (λ K ya → K (fst ya)) Dₚ) (apᶠ (λ K ya → K (fst ya)) D₁)
                        (λ yₚ y₁ y⊤ → RA⊤' (fst yₚ) (fst y₁) (fst y⊤))))
        (SDᵣ : _≡ᶠ_ {A = RelF (ΣR Xᵣ RAᵣ) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))}
                    (λ y₁ y₂ yᵣ → RAᵣ (fst y₁) (fst y₂) (fst yᵣ))
                    (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂)
                        (λ y₁ y₂ yᵣ → RAᵣ' (fst y₁) (fst y₂) (fst yᵣ))))
        (SD⊥ : _≡ᶠ_ {A = RelF (ΣR X⊥ RA⊥) (λ y → Fₚ (fst y)) (λ y → F₂ (fst y))}
                    (λ yₚ y₂ y⊥ → RA⊥ (fst yₚ) (fst y₂) (fst y⊥))
                    (rx (apᶠ (λ K ya → K (fst ya)) Dₚ) (apᶠ (λ K ya → K (fst ya)) D₂)
                        (λ yₚ y₂ y⊥ → RA⊥' (fst yₚ) (fst y₂) (fst y⊥))))
        (SDₙ : subN {Xₙ = ΣN Xₙ NA} NA fst fst fst (λ _ _ y⊤ → fst y⊤) (λ _ _ yᵣ → fst yᵣ) (λ _ _ y⊥ → fst y⊥)
                    (λ _ _ _ _ _ _ yₙ → fst yₙ)
               ≡ᶠ exN (apᶠ (λ K ya → K (fst ya)) Dₚ) (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂)
                      SD⊤ SDᵣ SD⊥
                      (subN {Xₙ = ΣN Xₙ NA} NA' fst fst fst (λ _ _ y⊤ → fst y⊤) (λ _ _ yᵣ → fst yᵣ) (λ _ _ y⊥ → fst y⊥)
                            (λ _ _ _ _ _ _ yₙ → fst yₙ)))
        {Gₚ : Σ Xₚ Fₚ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
        {Gₚ' : Σ Xₚ Fₚ' → Set} {G₁' : Σ X₁ F₁' → Set} {G₂' : Σ X₂ F₂' → Set}
        (Eₚ : Gₚ ≡ᶠ (λ xa → Gₚ' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) Dₚ) xa) (snd xa))))
        (E₁ : G₁ ≡ᶠ (λ xa → G₁' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))))
        (E₂ : G₂ ≡ᶠ (λ xa → G₂' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))))
        {RB⊤ : RelF (ΣR X⊤ RA⊤) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ RAᵣ) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ RA⊥) Gₚ G₂}
        {RB⊤' : RelF (ΣR X⊤ RA⊤') Gₚ' G₁'} {RBᵣ' : RelF (ΣR Xᵣ RAᵣ') G₁' G₂'} {RB⊥' : RelF (ΣR X⊥ RA⊥') Gₚ' G₂'}
        (E⊤ : RB⊤ ≡ᶠ rx {Xᵣ = ΣR X⊤ RA⊤} Eₚ E₁
                       (λ xa xb xr → RB⊤' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) Dₚ) xa) (snd xa))
                                          (fst xb , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xb) (snd xb))
                                          (fst xr , coeᶠ (hap5 SD⊤ xa xb xr (snd xa) (snd xb)) (snd xr))))
        (Eᵣ : RBᵣ ≡ᶠ rx {Xᵣ = ΣR Xᵣ RAᵣ} E₁ E₂
                       (λ xa xb xr → RBᵣ' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))
                                          (fst xb , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xb) (snd xb))
                                          (fst xr , coeᶠ (hap5 SDᵣ xa xb xr (snd xa) (snd xb)) (snd xr))))
        (E⊥ : RB⊥ ≡ᶠ rx {Xᵣ = ΣR X⊥ RA⊥} Eₚ E₂
                       (λ xa xb xr → RB⊥' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) Dₚ) xa) (snd xa))
                                          (fst xb , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xb) (snd xb))
                                          (fst xr , coeᶠ (hap5 SD⊥ xa xb xr (snd xa) (snd xb)) (snd xr))))
        {NB : NFF (ΣR X⊤ RA⊤) (ΣR Xᵣ RAᵣ) (ΣR X⊥ RA⊥) (ΣN Xₙ NA) RB⊤ RBᵣ RB⊥}
        {NB' : NFF (ΣR X⊤ RA⊤') (ΣR Xᵣ RAᵣ') (ΣR X⊥ RA⊥') (ΣN Xₙ NA') RB⊤' RBᵣ' RB⊥'}
        (Eₙ : NB ≡ᶠ exN Eₚ E₁ E₂ E⊤ Eᵣ E⊥
                        (subN NB' (λ xa → fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) Dₚ) xa) (snd xa))
                                  (λ xa → fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))
                                  (λ xa → fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))
                                  (λ xa xb xr → fst xr , coeᶠ (hap5 SD⊤ xa xb xr (snd xa) (snd xb)) (snd xr))
                                  (λ xa xb xr → fst xr , coeᶠ (hap5 SDᵣ xa xb xr (snd xa) (snd xb)) (snd xr))
                                  (λ xa xb xr → fst xr , coeᶠ (hap5 SD⊥ xa xb xr (snd xa) (snd xb)) (snd xr))
                                  (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → fst yₙ , coeᶠ (hapN SDₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ
                                                                               (snd yₚ) (snd y₁) (snd y₂)
                                                                               (snd y⊤) (snd yᵣ) (snd y⊥))
                                                                         (snd yₙ))))
        (Qₚ : (λ x → (a : Fₚ x) → Gₚ (x , a)) ≡ᶠ (λ x → (a : Fₚ' x) → Gₚ' (x , a)))
        (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
        (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
        (Q⊤ : _≡ᶠ_ {A = RelF X⊤ (λ x → (a : Fₚ x) → Gₚ (x , a)) (λ x → (a : F₁ x) → G₁ (x , a))}
                   (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁)
                                       → RB⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁))
                   (rx Qₚ Q₁ (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ' xₚ) (a₁ : F₁' x₁) (a⊤ : RA⊤' xₚ x₁ x⊤ aₚ a₁)
                                                 → RB⊤' (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁))))
        (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))}
                   (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂)
                                       → RBᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
                   (rx Q₁ Q₂ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁' x₁) (a₂ : F₂' x₂) (aᵣ : RAᵣ' x₁ x₂ xᵣ a₁ a₂)
                                                 → RBᵣ' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))))
        (Q⊥ : _≡ᶠ_ {A = RelF X⊥ (λ x → (a : Fₚ x) → Gₚ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))}
                   (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ xₚ) (a₂ : F₂ x₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
                                       → RB⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂))
                   (rx Qₚ Q₂ (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ' xₚ) (a₂ : F₂' x₂) (a⊥ : RA⊥' xₚ x₂ x⊥ aₚ a₂)
                                                 → RB⊥' (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂))))
      → ΠN NA NB ≡ᶠ exN Qₚ Q₁ Q₂ Q⊤ Qᵣ Q⊥ (ΠN NA' NB')
  ΠCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
