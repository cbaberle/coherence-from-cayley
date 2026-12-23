{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Generic notions and lemmas for a relation with five sides, which compares
-- the category of elements with the four readings on the Cayley side.
--
-- The bridge relates the interpretation of the outer syntax at the
-- category of elements ∫F (Elements.Graph) to the Cayley side's four
-- readings at once: the source interpretation I₁, the strict target I₂, the
-- relational model along F (Syntax.RelationalModel) and the Cayley lifts Ω
-- (Evaluation.StrictLifts). A value of a type is thus related in five
-- components
--
--   a∫ : I∫ A,   a₁ : I₁ A,   a₂ : I₂ A,   aᵣ : Aᴿ a₁ a₂,   aω : Ω A a₂,
--
-- over a five-sided relation of points (B5).  Everything here is
-- Syntax.RelationalModel's generic layer with two sides replaced by five:
--
--   RelB, rxB, hapB   relational families over a five-sided relation of
--                     points, their reindexing along outer equalities of
--                     all five families (the relational and Ω ones in
--                     Syntax.RelationalModel's and Evaluation.StrictLifts's
--                     forms), and pointwise application of an outer equality
--                     of them;
--   TmB, coeTB        related values of terms, and their transport;
--   SubB, coeSB       related maps of points (substitutions);
--   ΣB                context extension;
--   PO5, JB           paths over five paths, and J on all of them;
--   Obj5              objects: an ∫-object o∫ is related to a source
--                     object, a target object, their path and a world
--                     (label) ô by o∫ ≡ (o₂ , ô) (BO); families of
--                     related objects, object extension;
--   the conversion lemmas: one for each conversion rule that Interp
--   interprets by a generic lemma (Syntax.RelationalModel's list), each
--   matching all its outer equalities on reflᶠ (outer K).  The equalities of
--   all five models are arguments (the relational and Ω ones are
--   Syntax.RelationalModel's and Evaluation.StrictLifts's clauses at the use
--   site), matched last; so these lemmas never mention
--   Syntax.RelationalModel's or Evaluation.StrictLifts's lemmas, and the
--   lazy IdC and ,C are only ever arguments.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Elements.Generic where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; PredF ; px ; hapΩ ; ΣΩ ; SubΩ ; coeSΩ ; TmΩ ; coeTΩ ; ObΩ ; coeOΩ ; JΩ)

------------------------------------------------------------------------
-- Five-sided points and relational families.

B5 : (X∫ X₁ X₂ : Set) → (X₁ → X₂ → Set) → (X₂ → Set) → Set₁
B5 X∫ X₁ X₂ Xᵣ Xω = X∫ → (x₁ : X₁) (x₂ : X₂) → Xᵣ x₁ x₂ → Xω x₂ → Set

module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} where

  RelB : B5 X∫ X₁ X₂ Xᵣ Xω → (F∫ : X∫ → Set) (F₁ : X₁ → Set) (F₂ : X₂ → Set) → RelF Xᵣ F₁ F₂ → PredF Xω F₂ → Set₁
  RelB X𝔅 F∫ F₁ F₂ Fᵣ Fω =
    (x∫ : X∫) (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) → X𝔅 x∫ x₁ x₂ xᵣ xω
    → F∫ x∫ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) → Fᵣ x₁ x₂ xᵣ a₁ a₂ → Fω x₂ xω a₂ → Set

  rxB : {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
        {Fᵣ : RelF Xᵣ F₁ F₂} {Gᵣ : RelF Xᵣ G₁ G₂} {Fω : PredF Xω F₂} {Gω : PredF Xω G₂}
        (P∫ : F∫ ≡ᶠ G∫) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂) (Pᵣ : Fᵣ ≡ᶠ rx P₁ P₂ Gᵣ) (Pω : Fω ≡ᶠ px P₂ Gω)
      → RelB X𝔅 G∫ G₁ G₂ Gᵣ Gω → RelB X𝔅 F∫ F₁ F₂ Fᵣ Fω
  rxB P∫ P₁ P₂ Pᵣ Pω R x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω =
    R x∫ x₁ x₂ xᵣ xω x𝔅 (coeᶠ (hap P∫ x∫) a∫) (coeᶠ (hap P₁ x₁) a₁) (coeᶠ (hap P₂ x₂) a₂)
      (coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ a₁ a₂) aᵣ) (coeᶠ (hapΩ Pω x₂ xω a₂) aω)

  hapB : {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
         {Fᵣ : RelF Xᵣ F₁ F₂} {Fω : PredF Xω F₂} {R R' : RelB X𝔅 F∫ F₁ F₂ Fᵣ Fω} → R ≡ᶠ R'
       → (x∫ : X∫) (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (x𝔅 : X𝔅 x∫ x₁ x₂ xᵣ xω)
         (a∫ : F∫ x∫) (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : Fᵣ x₁ x₂ xᵣ a₁ a₂) (aω : Fω x₂ xω a₂)
       → R x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω ≡ᶠ R' x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω
  hapB reflᶠ x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω = reflᶠ

  -- Related values of terms.
  TmB : (X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω) {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
        {Fᵣ : RelF Xᵣ F₁ F₂} {Fω : PredF Xω F₂} → RelB X𝔅 F∫ F₁ F₂ Fᵣ Fω
      → (s∫ : (x : X∫) → F∫ x) (s₁ : (x : X₁) → F₁ x) (s₂ : (x : X₂) → F₂ x) → TmR Xᵣ Fᵣ s₁ s₂ → TmΩ Xω Fω s₂ → Set
  TmB X𝔅 R s∫ s₁ s₂ sᵣ sω =
    (x∫ : X∫) (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (x𝔅 : X𝔅 x∫ x₁ x₂ xᵣ xω)
    → R x∫ x₁ x₂ xᵣ xω x𝔅 (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω)

  coeTB : {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
          {Fᵣ : RelF Xᵣ F₁ F₂} {Fω : PredF Xω F₂} {R : RelB X𝔅 F∫ F₁ F₂ Fᵣ Fω}
          {s∫ t∫ : (x : X∫) → F∫ x} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
          {sᵣ : TmR Xᵣ Fᵣ s₁ s₂} {tᵣ : TmR Xᵣ Fᵣ t₁ t₂} {sω : TmΩ Xω Fω s₂} {tω : TmΩ Xω Fω t₂}
          (S∫ : s∫ ≡ᶠ t∫) (S₁ : s₁ ≡ᶠ t₁) (S₂ : s₂ ≡ᶠ t₂)
          (Sᵣ : coeT {Xᵣ = Xᵣ} {R = Fᵣ} S₁ S₂ sᵣ ≡ᶠ tᵣ) (Sω : coeTΩ {Xω = Xω} {P = Fω} S₂ sω ≡ᶠ tω)
        → TmB X𝔅 R s∫ s₁ s₂ sᵣ sω → TmB X𝔅 R t∫ t₁ t₂ tᵣ tω
  coeTB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

  -- Context extension.
  ΣB : (X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω) {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set}
       {Fᵣ : RelF Xᵣ F₁ F₂} {Fω : PredF Xω F₂} → RelB X𝔅 F∫ F₁ F₂ Fᵣ Fω
     → B5 (Σ X∫ F∫) (Σ X₁ F₁) (Σ X₂ F₂) (ΣR Xᵣ Fᵣ) (ΣΩ Xω Fω)
  ΣB X𝔅 R y∫ y₁ y₂ yᵣ yω =
    Σ (X𝔅 (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω))
      (λ x𝔅 → R (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) x𝔅 (snd y∫) (snd y₁) (snd y₂) (snd yᵣ) (snd yω))

-- The shapes of the Π clauses, for each reading.
module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  ΠRᶠ : {F₁ : X₁ → Set} {F₂ : X₂ → Set} (RA : RelF Xᵣ F₁ F₂) {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
      → RelF (ΣR Xᵣ RA) G₁ G₂ → RelF Xᵣ (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))
  ΠRᶠ {F₁} {F₂} RA RB x₁ x₂ xᵣ f₁ f₂ =
    (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)

module _ {X : Set} {Xω : X → Set} where

  ΠΩᶠ : {F : X → Set} (ΩA : PredF Xω F) {G : Σ X F → Set} → PredF (ΣΩ Xω ΩA) G → PredF Xω (λ x → (a : F x) → G (x , a))
  ΠΩᶠ {F} ΩA ΩB x w f = (a : F x) (ǎ : ΩA x w a) → ΩB (x , a) (w , ǎ) (f a)

module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

  ΠBᶠ : {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {ΩA : PredF Xω F₂}
        (BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA)
        {G∫ : Σ X∫ F∫ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set} {RB : RelF (ΣR Xᵣ RA) G₁ G₂} {ΩB : PredF (ΣΩ Xω ΩA) G₂}
      → RelB (ΣB X𝔅 BA) G∫ G₁ G₂ RB ΩB
      → RelB X𝔅 (λ x → (a : F∫ x) → G∫ (x , a)) (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))
             (ΠRᶠ RA RB) (ΠΩᶠ ΩA ΩB)
  ΠBᶠ {F∫} {F₁} {F₂} {RA} {ΩA} BA BB x∫ x₁ x₂ xᵣ xω x𝔅 f∫ f₁ f₂ fᵣ fω =
    (a∫ : F∫ x∫) (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) (aω : ΩA x₂ xω a₂) (a𝔅 : BA x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω)
    → BB (x∫ , a∫) (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (xω , aω) (x𝔅 , a𝔅) (f∫ a∫) (f₁ a₁) (f₂ a₂) (fᵣ a₁ a₂ aᵣ) (fω a₂ aω)

-- Related maps of points.
module _ {X∫ X₁ X₂ Y∫ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Yω : Y₂ → Set} where

  SubB : B5 X∫ X₁ X₂ Xᵣ Xω → B5 Y∫ Y₁ Y₂ Yᵣ Yω
       → (f∫ : X∫ → Y∫) (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂) → SubR Xᵣ Yᵣ f₁ f₂ → SubΩ Xω Yω f₂ → Set
  SubB X𝔅 Y𝔅 f∫ f₁ f₂ fᵣ fω =
    (x∫ : X∫) (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) → X𝔅 x∫ x₁ x₂ xᵣ xω
    → Y𝔅 (f∫ x∫) (f₁ x₁) (f₂ x₂) (fᵣ x₁ x₂ xᵣ) (fω x₂ xω)

  coeSB : {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {Y𝔅 : B5 Y∫ Y₁ Y₂ Yᵣ Yω}
          {f∫ g∫ : X∫ → Y∫} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
          {fᵣ : SubR Xᵣ Yᵣ f₁ f₂} {gᵣ : SubR Xᵣ Yᵣ g₁ g₂} {fω : SubΩ Xω Yω f₂} {gω : SubΩ Xω Yω g₂}
          (P∫ : f∫ ≡ᶠ g∫) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
          (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ fᵣ ≡ᶠ gᵣ) (Pω : coeSΩ {Xω = Xω} {Yω = Yω} P₂ fω ≡ᶠ gω)
        → SubB X𝔅 Y𝔅 f∫ f₁ f₂ fᵣ fω → SubB X𝔅 Y𝔅 g∫ g₁ g₂ gᵣ gω
  coeSB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

------------------------------------------------------------------------
-- Paths over five paths, and J on all of them.

PO5 : {A∫ A₁ A₂ : Set} {Aᵣ : A₁ → A₂ → Set} {Aω : A₂ → Set}
      (R : A∫ → (a₁ : A₁) (a₂ : A₂) → Aᵣ a₁ a₂ → Aω a₂ → Set)
      {x∫ y∫ : A∫} {x₁ y₁ : A₁} {x₂ y₂ : A₂} {xᵣ : Aᵣ x₁ x₂} {yᵣ : Aᵣ y₁ y₂} {xω : Aω x₂} {yω : Aω y₂}
    → x∫ ≡ y∫ → (p₁ : x₁ ≡ y₁) (p₂ : x₂ ≡ y₂) → PathOver2 Aᵣ p₁ p₂ xᵣ yᵣ → PO Aω p₂ xω yω
    → R x∫ x₁ x₂ xᵣ xω → R y∫ y₁ y₂ yᵣ yω → Set
PO5 R refl refl refl refl refl r s = r ≡ s

JB : {A∫ A₁ A₂ : Set} {Aᵣ : A₁ → A₂ → Set} {Aω : A₂ → Set}
     (R : A∫ → (a₁ : A₁) (a₂ : A₂) → Aᵣ a₁ a₂ → Aω a₂ → Set)
     {a∫ : A∫} {a₁ : A₁} {a₂ : A₂} {aᵣ : Aᵣ a₁ a₂} {aω : Aω a₂} (a𝔅 : R a∫ a₁ a₂ aᵣ aω)
     (C∫ : (z : A∫) → a∫ ≡ z → Set) (C₁ : (z : A₁) → a₁ ≡ z → Set) (C₂ : (z : A₂) → a₂ ≡ z → Set)
     (Cᵣ : (z₁ : A₁) (z₂ : A₂) (zᵣ : Aᵣ z₁ z₂) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂)
         → PathOver2 Aᵣ r₁ r₂ aᵣ zᵣ → C₁ z₁ r₁ → C₂ z₂ r₂ → Set)
     (Cω : (z : A₂) (zω : Aω z) (r : a₂ ≡ z) → PO Aω r aω zω → C₂ z r → Set)
     (C𝔅 : (z∫ : A∫) (z₁ : A₁) (z₂ : A₂) (zᵣ : Aᵣ z₁ z₂) (zω : Aω z₂) (z𝔅 : R z∫ z₁ z₂ zᵣ zω)
           (r∫ : a∫ ≡ z∫) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (rᵣ : PathOver2 Aᵣ r₁ r₂ aᵣ zᵣ) (rω : PO Aω r₂ aω zω)
         → PO5 R r∫ r₁ r₂ rᵣ rω a𝔅 z𝔅
         → (c∫ : C∫ z∫ r∫) (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) → Cᵣ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → Cω z₂ zω r₂ rω c₂ → Set)
     {d∫ : C∫ a∫ refl} {d₁ : C₁ a₁ refl} {d₂ : C₂ a₂ refl} {dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂}
     {dω : Cω a₂ aω refl refl d₂}
     (d𝔅 : C𝔅 a∫ a₁ a₂ aᵣ aω a𝔅 refl refl refl refl refl refl d∫ d₁ d₂ dᵣ dω)
     {z∫ : A∫} {z₁ : A₁} {z₂ : A₂} {zᵣ : Aᵣ z₁ z₂} {zω : Aω z₂} {z𝔅 : R z∫ z₁ z₂ zᵣ zω}
     (r∫ : a∫ ≡ z∫) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (rᵣ : PathOver2 Aᵣ r₁ r₂ aᵣ zᵣ) (rω : PO Aω r₂ aω zω)
     (r𝔅 : PO5 R r∫ r₁ r₂ rᵣ rω a𝔅 z𝔅)
   → C𝔅 z∫ z₁ z₂ zᵣ zω z𝔅 r∫ r₁ r₂ rᵣ rω r𝔅 (Jstd C∫ d∫ r∫) (Jstd C₁ d₁ r₁) (Jstd C₂ d₂ r₂)
        (JR Aᵣ aᵣ C₁ C₂ Cᵣ dᵣ r₁ r₂ rᵣ) (JΩ Aω aω C₂ Cω dω r₂ rω)
JB R a𝔅 C∫ C₁ C₂ Cᵣ Cω C𝔅 d𝔅 refl refl refl refl refl refl = d𝔅

------------------------------------------------------------------------
-- Type conversions.

module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

  symB : {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
         (P∫ : F∫ ≡ᶠ G∫) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
         {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB) (Qᵣ : RB ≡ᶠ rx (symᶠ P₁) (symᶠ P₂) RA)
         {ΩA : PredF Xω F₂} {ΩB : PredF Xω G₂} (Pω : ΩA ≡ᶠ px P₂ ΩB) (Qω : ΩB ≡ᶠ px (symᶠ P₂) ΩA)
         {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB}
       → BA ≡ᶠ rxB P∫ P₁ P₂ Pᵣ Pω BB → BB ≡ᶠ rxB (symᶠ P∫) (symᶠ P₁) (symᶠ P₂) Qᵣ Qω BA
  symB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  trB : {F∫ G∫ L∫ : X∫ → Set} {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set}
        (p∫ : F∫ ≡ᶠ G∫) (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (q∫ : G∫ ≡ᶠ L∫) (q₁ : G₁ ≡ᶠ L₁) (q₂ : G₂ ≡ᶠ L₂)
        {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} {RC : RelF Xᵣ L₁ L₂}
        (pᵣ : RA ≡ᶠ rx p₁ p₂ RB) (qᵣ : RB ≡ᶠ rx q₁ q₂ RC) (tᵣ : RA ≡ᶠ rx (trᶠ p₁ q₁) (trᶠ p₂ q₂) RC)
        {ΩA : PredF Xω F₂} {ΩB : PredF Xω G₂} {ΩC : PredF Xω L₂}
        (pω : ΩA ≡ᶠ px p₂ ΩB) (qω : ΩB ≡ᶠ px q₂ ΩC) (tω : ΩA ≡ᶠ px (trᶠ p₂ q₂) ΩC)
        {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB} {BC : RelB X𝔅 L∫ L₁ L₂ RC ΩC}
      → BA ≡ᶠ rxB p∫ p₁ p₂ pᵣ pω BB → BB ≡ᶠ rxB q∫ q₁ q₂ qᵣ qω BC
      → BA ≡ᶠ rxB (trᶠ p∫ q∫) (trᶠ p₁ q₁) (trᶠ p₂ q₂) tᵣ tω BC
  trB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  IdCB : {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
         (P∫ : F∫ ≡ᶠ G∫) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
         {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
         {ΩA : PredF Xω F₂} {ΩB : PredF Xω G₂} (Pω : ΩA ≡ᶠ px P₂ ΩB)
         {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB} (P𝔅 : BA ≡ᶠ rxB P∫ P₁ P₂ Pᵣ Pω BB)
         {s∫ t∫ : (x : X∫) → F∫ x} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
         {sᵣ : TmR Xᵣ RA s₁ s₂} {tᵣ : TmR Xᵣ RA t₁ t₂} {sω : TmΩ Xω ΩA s₂} {tω : TmΩ Xω ΩA t₂}
         {s𝔅 : TmB X𝔅 BA s∫ s₁ s₂ sᵣ sω} {t𝔅 : TmB X𝔅 BA t∫ t₁ t₂ tᵣ tω}
         {s∫' t∫' : (x : X∫) → G∫ x} {s₁' t₁' : (x : X₁) → G₁ x} {s₂' t₂' : (x : X₂) → G₂ x}
         {sᵣ' : TmR Xᵣ RB s₁' s₂'} {tᵣ' : TmR Xᵣ RB t₁' t₂'} {sω' : TmΩ Xω ΩB s₂'} {tω' : TmΩ Xω ΩB t₂'}
         {s𝔅' : TmB X𝔅 BB s∫' s₁' s₂' sᵣ' sω'} {t𝔅' : TmB X𝔅 BB t∫' t₁' t₂' tᵣ' tω'}
         (S∫ : (λ x → coeᶠ (hap P∫ x) (s∫ x)) ≡ᶠ s∫') (S₁ : (λ x → coeᶠ (hap P₁ x) (s₁ x)) ≡ᶠ s₁')
         (S₂ : (λ x → coeᶠ (hap P₂ x) (s₂ x)) ≡ᶠ s₂')
         (Sᵣ : coeT {R = RB} S₁ S₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᵣ x₁ x₂ xᵣ)) ≡ᶠ sᵣ')
         (Sω : coeTΩ {P = ΩB} S₂ (λ x w → coeᶠ (hapΩ Pω x w (s₂ x)) (sω x w)) ≡ᶠ sω')
         (S𝔅 : coeTB {R = BB} S∫ S₁ S₂ Sᵣ Sω
                     (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB P𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω))
                                                 (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)) ≡ᶠ s𝔅')
         (T∫ : (λ x → coeᶠ (hap P∫ x) (t∫ x)) ≡ᶠ t∫') (T₁ : (λ x → coeᶠ (hap P₁ x) (t₁ x)) ≡ᶠ t₁')
         (T₂ : (λ x → coeᶠ (hap P₂ x) (t₂ x)) ≡ᶠ t₂')
         (Tᵣ : coeT {R = RB} T₁ T₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)) ≡ᶠ tᵣ')
         (Tω : coeTΩ {P = ΩB} T₂ (λ x w → coeᶠ (hapΩ Pω x w (t₂ x)) (tω x w)) ≡ᶠ tω')
         (T𝔅 : coeTB {R = BB} T∫ T₁ T₂ Tᵣ Tω
                     (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB P𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω))
                                                 (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)) ≡ᶠ t𝔅')
         (L∫ : (λ x → s∫ x ≡ t∫ x) ≡ᶠ (λ x → s∫' x ≡ t∫' x)) (L₁ : (λ x → s₁ x ≡ t₁ x) ≡ᶠ (λ x → s₁' x ≡ t₁' x))
         (L₂ : (λ x → s₂ x ≡ t₂ x) ≡ᶠ (λ x → s₂' x ≡ t₂' x))
         (Lᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → s₁ x ≡ t₁ x) (λ x → s₂ x ≡ t₂ x)}
                    (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RA x₁ x₂ xᵣ) p₁ p₂ (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                    (rx L₁ L₂ (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (sᵣ' x₁ x₂ xᵣ) (tᵣ' x₁ x₂ xᵣ))))
         (Lω : _≡ᶠ_ {A = PredF Xω (λ x → s₂ x ≡ t₂ x)}
                    (λ x w p → PO (ΩA x w) p (sω x w) (tω x w))
                    (px L₂ (λ x w p → PO (ΩB x w) p (sω' x w) (tω' x w))))
       → _≡ᶠ_ {A = RelB X𝔅 (λ x → s∫ x ≡ t∫ x) (λ x → s₁ x ≡ t₁ x) (λ x → s₂ x ≡ t₂ x)
                       (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RA x₁ x₂ xᵣ) p₁ p₂ (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                       (λ x w p → PO (ΩA x w) p (sω x w) (tω x w))}
              (λ x∫ x₁ x₂ xᵣ xω x𝔅 p∫ p₁ p₂ pᵣ pω →
                 PO5 (BA x∫ x₁ x₂ xᵣ xω x𝔅) p∫ p₁ p₂ pᵣ pω (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
              (rxB L∫ L₁ L₂ Lᵣ Lω
                   (λ x∫ x₁ x₂ xᵣ xω x𝔅 p∫ p₁ p₂ pᵣ pω →
                      PO5 (BB x∫ x₁ x₂ xᵣ xω x𝔅) p∫ p₁ p₂ pᵣ pω (s𝔅' x∫ x₁ x₂ xᵣ xω x𝔅) (t𝔅' x∫ x₁ x₂ xᵣ xω x𝔅)))
  IdCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
       reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Π along a conversion of the domain and of the codomain over it.
  ΠCB : {F∫ F∫' : X∫ → Set} {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set}
        (D∫ : F∫ ≡ᶠ F∫') (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂')
        {RA : RelF Xᵣ F₁ F₂} {RA' : RelF Xᵣ F₁' F₂'} (Dᵣ : RA ≡ᶠ rx D₁ D₂ RA')
        {ΩA : PredF Xω F₂} {ΩA' : PredF Xω F₂'} (Dω : ΩA ≡ᶠ px D₂ ΩA')
        {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BA' : RelB X𝔅 F∫' F₁' F₂' RA' ΩA'} (D𝔅 : BA ≡ᶠ rxB D∫ D₁ D₂ Dᵣ Dω BA')
        -- the coercions of the bound variable (the models' []≈ d along wk)
        (SDᵣ : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))}
                    (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))
                    (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))))
        (SDω : _≡ᶠ_ {A = PredF (ΣΩ Xω ΩA) (λ y → F₂ (fst y))}
                    (λ y w → ΩA (fst y) (fst w))
                    (px (apᶠ (λ K ya → K (fst ya)) D₂) (λ y w → ΩA' (fst y) (fst w))))
        (SD𝔅 : _≡ᶠ_ {A = RelB (ΣB X𝔅 BA) (λ y → F∫ (fst y)) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))
                              (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ)) (λ y w → ΩA (fst y) (fst w))}
                    (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅))
                    (rxB (apᶠ (λ K ya → K (fst ya)) D∫) (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) SDᵣ SDω
                         (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA' (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅))))
        {G∫ : Σ X∫ F∫ → Set} {G∫' : Σ X∫ F∫' → Set} {G₁ : Σ X₁ F₁ → Set} {G₁' : Σ X₁ F₁' → Set}
        {G₂ : Σ X₂ F₂ → Set} {G₂' : Σ X₂ F₂' → Set}
        (E∫ : G∫ ≡ᶠ (λ xa → G∫' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D∫) xa) (snd xa))))
        (E₁ : G₁ ≡ᶠ (λ xa → G₁' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))))
        (E₂ : G₂ ≡ᶠ (λ xa → G₂' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))))
        {RB : RelF (ΣR Xᵣ RA) G₁ G₂} {RB' : RelF (ΣR Xᵣ RA') G₁' G₂'}
        (Eᵣ : RB ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA} E₁ E₂ (λ xa₁ xa₂ xaᵣ → RB' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                                                 (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                                                 (fst xaᵣ , coeᶠ (hap5 SDᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))))
        {ΩB : PredF (ΣΩ Xω ΩA) G₂} {ΩB' : PredF (ΣΩ Xω ΩA') G₂'}
        (Eω : ΩB ≡ᶠ px {Xω = ΣΩ Xω ΩA} E₂ (λ xa w → ΩB' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))
                                                         (fst w , coeᶠ (hapΩ SDω xa w (snd xa)) (snd w))))
        {BB : RelB (ΣB X𝔅 BA) G∫ G₁ G₂ RB ΩB} {BB' : RelB (ΣB X𝔅 BA') G∫' G₁' G₂' RB' ΩB'}
        (E𝔅 : BB ≡ᶠ rxB {X𝔅 = ΣB X𝔅 BA} E∫ E₁ E₂ Eᵣ Eω
                        (λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 →
                           BB' (fst xa∫ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D∫) xa∫) (snd xa∫))
                               (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                               (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                               (fst xaᵣ , coeᶠ (hap5 SDᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))
                               (fst xaω , coeᶠ (hapΩ SDω xa₂ xaω (snd xa₂)) (snd xaω))
                               (fst xa𝔅 , coeᶠ (hapB SD𝔅 xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 (snd xa∫) (snd xa₁) (snd xa₂) (snd xaᵣ) (snd xaω))
                                               (snd xa𝔅))))
        (Q∫ : (λ x → (a : F∫ x) → G∫ (x , a)) ≡ᶠ (λ x → (a : F∫' x) → G∫' (x , a)))
        (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
        (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
        (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))}
                   (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
                   (rx Q₁ Q₂ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁' x₁) (a₂ : F₂' x₂) (aᵣ : RA' x₁ x₂ xᵣ a₁ a₂)
                                               → RB' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))))
        (Qω : _≡ᶠ_ {A = PredF Xω (λ x → (a : F₂ x) → G₂ (x , a))}
                   (λ x w f → (a : F₂ x) (ǎ : ΩA x w a) → ΩB (x , a) (w , ǎ) (f a))
                   (px Q₂ (λ x w f → (a : F₂' x) (ǎ : ΩA' x w a) → ΩB' (x , a) (w , ǎ) (f a))))
      → _≡ᶠ_ {A = RelB X𝔅 (λ x → (a : F∫ x) → G∫ (x , a)) (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))
                      (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
                      (λ x w f → (a : F₂ x) (ǎ : ΩA x w a) → ΩB (x , a) (w , ǎ) (f a))}
             (λ x∫ x₁ x₂ xᵣ xω x𝔅 f∫ f₁ f₂ fᵣ fω →
                (a∫ : F∫ x∫) (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) (aω : ΩA x₂ xω a₂)
                (a𝔅 : BA x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω)
                → BB (x∫ , a∫) (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (xω , aω) (x𝔅 , a𝔅) (f∫ a∫) (f₁ a₁) (f₂ a₂) (fᵣ a₁ a₂ aᵣ) (fω a₂ aω))
             (rxB {Gᵣ = λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁' x₁) (a₂ : F₂' x₂) (aᵣ : RA' x₁ x₂ xᵣ a₁ a₂)
                                          → RB' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)}
                  {Gω = λ x w f → (a : F₂' x) (ǎ : ΩA' x w a) → ΩB' (x , a) (w , ǎ) (f a)}
                  Q∫ Q₁ Q₂ Qᵣ Qω
                (λ x∫ x₁ x₂ xᵣ xω x𝔅 f∫ f₁ f₂ fᵣ fω →
                   (a∫ : F∫' x∫) (a₁ : F₁' x₁) (a₂ : F₂' x₂) (aᵣ : RA' x₁ x₂ xᵣ a₁ a₂) (aω : ΩA' x₂ xω a₂)
                   (a𝔅 : BA' x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω)
                   → BB' (x∫ , a∫) (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (xω , aω) (x𝔅 , a𝔅) (f∫ a∫) (f₁ a₁) (f₂ a₂) (fᵣ a₁ a₂ aᵣ) (fω a₂ aω)))
  ΠCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- Along a substitution (Y: the domain Δ, X: the codomain Γ).
module _ {Y∫ Y₁ Y₂ X∫ X₁ X₂ : Set} {Yᵣ : Y₁ → Y₂ → Set} {Yω : Y₂ → Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set}
         {Y𝔅 : B5 Y∫ Y₁ Y₂ Yᵣ Yω} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

  subB : (s∫ : Y∫ → X∫) (s₁ : Y₁ → X₁) (s₂ : Y₂ → X₂) (sᵣ : SubR Yᵣ Xᵣ s₁ s₂) (sω : SubΩ Yω Xω s₂)
         (s𝔅 : SubB Y𝔅 X𝔅 s∫ s₁ s₂ sᵣ sω)
         {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (p∫ : F∫ ≡ᶠ G∫) (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂)
         {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (pᵣ : RA ≡ᶠ rx p₁ p₂ RB)
         (qᵣ : _≡ᶠ_ {A = RelF Yᵣ (λ y → F₁ (s₁ y)) (λ y → F₂ (s₂ y))} (λ y₁ y₂ yᵣ → RA (s₁ y₁) (s₂ y₂) (sᵣ y₁ y₂ yᵣ))
                   (rx (apᶠ (λ F y → F (s₁ y)) p₁) (apᶠ (λ F y → F (s₂ y)) p₂) (λ y₁ y₂ yᵣ → RB (s₁ y₁) (s₂ y₂) (sᵣ y₁ y₂ yᵣ))))
         {ΩA : PredF Xω F₂} {ΩB : PredF Xω G₂} (pω : ΩA ≡ᶠ px p₂ ΩB)
         (qω : _≡ᶠ_ {A = PredF Yω (λ y → F₂ (s₂ y))} (λ y w → ΩA (s₂ y) (sω y w))
                   (px (apᶠ (λ F y → F (s₂ y)) p₂) (λ y w → ΩB (s₂ y) (sω y w))))
         {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB}
       → BA ≡ᶠ rxB p∫ p₁ p₂ pᵣ pω BB
       → _≡ᶠ_ {A = RelB Y𝔅 (λ y → F∫ (s∫ y)) (λ y → F₁ (s₁ y)) (λ y → F₂ (s₂ y))
                       (λ y₁ y₂ yᵣ → RA (s₁ y₁) (s₂ y₂) (sᵣ y₁ y₂ yᵣ)) (λ y w → ΩA (s₂ y) (sω y w))}
              (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA (s∫ y∫) (s₁ y₁) (s₂ y₂) (sᵣ y₁ y₂ yᵣ) (sω y₂ yω) (s𝔅 y∫ y₁ y₂ yᵣ yω y𝔅))
              (rxB (apᶠ (λ F y → F (s∫ y)) p∫) (apᶠ (λ F y → F (s₁ y)) p₁) (apᶠ (λ F y → F (s₂ y)) p₂) qᵣ qω
                   (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BB (s∫ y∫) (s₁ y₁) (s₂ y₂) (sᵣ y₁ y₂ yᵣ) (sω y₂ yω) (s𝔅 y∫ y₁ y₂ yᵣ yω y𝔅)))
  subB s∫ s₁ s₂ sᵣ sω s𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  sB : (FA∫ : X∫ → Set) (FA₁ : X₁ → Set) (FA₂ : X₂ → Set) (RA : RelF Xᵣ FA₁ FA₂) (ΩA : PredF Xω FA₂)
       (BA : RelB X𝔅 FA∫ FA₁ FA₂ RA ΩA)
       {f∫ g∫ : Y∫ → X∫} {f₁ g₁ : Y₁ → X₁} {f₂ g₂ : Y₂ → X₂} (p∫ : f∫ ≡ᶠ g∫) (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
       {σᵣ : SubR Yᵣ Xᵣ f₁ f₂} {τᵣ : SubR Yᵣ Xᵣ g₁ g₂} (pᵣ : coeS {Xᵣ = Yᵣ} {Yᵣ = Xᵣ} p₁ p₂ σᵣ ≡ᶠ τᵣ)
       (qᵣ : _≡ᶠ_ {A = RelF Yᵣ (λ y → FA₁ (f₁ y)) (λ y → FA₂ (f₂ y))} (λ y₁ y₂ yᵣ → RA (f₁ y₁) (f₂ y₂) (σᵣ y₁ y₂ yᵣ))
                 (rx (apᶠ (λ f γ → FA₁ (f γ)) p₁) (apᶠ (λ f γ → FA₂ (f γ)) p₂) (λ y₁ y₂ yᵣ → RA (g₁ y₁) (g₂ y₂) (τᵣ y₁ y₂ yᵣ))))
       {σω : SubΩ Yω Xω f₂} {τω : SubΩ Yω Xω g₂} (pω : coeSΩ {Xω = Yω} {Yω = Xω} p₂ σω ≡ᶠ τω)
       (qω : _≡ᶠ_ {A = PredF Yω (λ y → FA₂ (f₂ y))} (λ y w → ΩA (f₂ y) (σω y w))
                 (px (apᶠ (λ f γ → FA₂ (f γ)) p₂) (λ y w → ΩA (g₂ y) (τω y w))))
       {σ𝔅 : SubB Y𝔅 X𝔅 f∫ f₁ f₂ σᵣ σω} {τ𝔅 : SubB Y𝔅 X𝔅 g∫ g₁ g₂ τᵣ τω}
     → coeSB {X𝔅 = Y𝔅} {Y𝔅 = X𝔅} p∫ p₁ p₂ pᵣ pω σ𝔅 ≡ᶠ τ𝔅
     → _≡ᶠ_ {A = RelB Y𝔅 (λ y → FA∫ (f∫ y)) (λ y → FA₁ (f₁ y)) (λ y → FA₂ (f₂ y))
                     (λ y₁ y₂ yᵣ → RA (f₁ y₁) (f₂ y₂) (σᵣ y₁ y₂ yᵣ)) (λ y w → ΩA (f₂ y) (σω y w))}
            (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA (f∫ y∫) (f₁ y₁) (f₂ y₂) (σᵣ y₁ y₂ yᵣ) (σω y₂ yω) (σ𝔅 y∫ y₁ y₂ yᵣ yω y𝔅))
            (rxB (apᶠ (λ f γ → FA∫ (f γ)) p∫) (apᶠ (λ f γ → FA₁ (f γ)) p₁) (apᶠ (λ f γ → FA₂ (f γ)) p₂) qᵣ qω
                 (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA (g∫ y∫) (g₁ y₁) (g₂ y₂) (τᵣ y₁ y₂ yᵣ) (τω y₂ yω) (τ𝔅 y∫ y₁ y₂ yᵣ yω y𝔅)))
  sB FA∫ FA₁ FA₂ RA ΩA BA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Term conversions.

module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

  symTB : {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {ΩA : PredF Xω F₂}
          {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA}
          {s∫ t∫ : (x : X∫) → F∫ x} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
          (P∫ : s∫ ≡ᶠ t∫) (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂)
          {sᵣ : TmR Xᵣ RA s₁ s₂} {tᵣ : TmR Xᵣ RA t₁ t₂}
          (Pᵣ : coeT {R = RA} P₁ P₂ sᵣ ≡ᶠ tᵣ) (Qᵣ : coeT {R = RA} (symᶠ P₁) (symᶠ P₂) tᵣ ≡ᶠ sᵣ)
          {sω : TmΩ Xω ΩA s₂} {tω : TmΩ Xω ΩA t₂}
          (Pω : coeTΩ {P = ΩA} P₂ sω ≡ᶠ tω) (Qω : coeTΩ {P = ΩA} (symᶠ P₂) tω ≡ᶠ sω)
          {s𝔅 : TmB X𝔅 BA s∫ s₁ s₂ sᵣ sω} {t𝔅 : TmB X𝔅 BA t∫ t₁ t₂ tᵣ tω}
        → coeTB {R = BA} P∫ P₁ P₂ Pᵣ Pω s𝔅 ≡ᶠ t𝔅 → coeTB {R = BA} (symᶠ P∫) (symᶠ P₁) (symᶠ P₂) Qᵣ Qω t𝔅 ≡ᶠ s𝔅
  symTB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  trTB : {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {ΩA : PredF Xω F₂}
         {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA}
         {s∫ t∫ u∫ : (x : X∫) → F∫ x} {s₁ t₁ u₁ : (x : X₁) → F₁ x} {s₂ t₂ u₂ : (x : X₂) → F₂ x}
         (P∫ : s∫ ≡ᶠ t∫) (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂) (Q∫ : t∫ ≡ᶠ u∫) (Q₁ : t₁ ≡ᶠ u₁) (Q₂ : t₂ ≡ᶠ u₂)
         {sᵣ : TmR Xᵣ RA s₁ s₂} {tᵣ : TmR Xᵣ RA t₁ t₂} {uᵣ : TmR Xᵣ RA u₁ u₂}
         (Pᵣ : coeT {R = RA} P₁ P₂ sᵣ ≡ᶠ tᵣ) (Qᵣ : coeT {R = RA} Q₁ Q₂ tᵣ ≡ᶠ uᵣ)
         (Rᵣ : coeT {R = RA} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) sᵣ ≡ᶠ uᵣ)
         {sω : TmΩ Xω ΩA s₂} {tω : TmΩ Xω ΩA t₂} {uω : TmΩ Xω ΩA u₂}
         (Pω : coeTΩ {P = ΩA} P₂ sω ≡ᶠ tω) (Qω : coeTΩ {P = ΩA} Q₂ tω ≡ᶠ uω) (Rω : coeTΩ {P = ΩA} (trᶠ P₂ Q₂) sω ≡ᶠ uω)
         {s𝔅 : TmB X𝔅 BA s∫ s₁ s₂ sᵣ sω} {t𝔅 : TmB X𝔅 BA t∫ t₁ t₂ tᵣ tω} {u𝔅 : TmB X𝔅 BA u∫ u₁ u₂ uᵣ uω}
       → coeTB {R = BA} P∫ P₁ P₂ Pᵣ Pω s𝔅 ≡ᶠ t𝔅 → coeTB {R = BA} Q∫ Q₁ Q₂ Qᵣ Qω t𝔅 ≡ᶠ u𝔅
       → coeTB {R = BA} (trᶠ P∫ Q∫) (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) Rᵣ Rω s𝔅 ≡ᶠ u𝔅
  trTB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coeIrrB : {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
            (p∫ q∫ : F∫ ≡ᶠ G∫) (p₁ q₁ : F₁ ≡ᶠ G₁) (p₂ q₂ : F₂ ≡ᶠ G₂)
            {RB : RelF Xᵣ G₁ G₂} {RA : RelF Xᵣ F₁ F₂} (pᵣ : RA ≡ᶠ rx p₁ p₂ RB) (qᵣ : RA ≡ᶠ rx q₁ q₂ RB)
            {ΩB : PredF Xω G₂} {ΩA : PredF Xω F₂} (pω : ΩA ≡ᶠ px p₂ ΩB) (qω : ΩA ≡ᶠ px q₂ ΩB)
            {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB} {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA}
            (p𝔅 : BA ≡ᶠ rxB p∫ p₁ p₂ pᵣ pω BB) (q𝔅 : BA ≡ᶠ rxB q∫ q₁ q₂ qᵣ qω BB)
            {t∫ : (x : X∫) → F∫ x} {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x}
            {tᵣ : TmR Xᵣ RA t₁ t₂} {tω : TmΩ Xω ΩA t₂} (t𝔅 : TmB X𝔅 BA t∫ t₁ t₂ tᵣ tω)
            (W∫ : (λ x → coeᶠ (hap p∫ x) (t∫ x)) ≡ᶠ (λ x → coeᶠ (hap q∫ x) (t∫ x)))
            (W₁ : (λ x → coeᶠ (hap p₁ x) (t₁ x)) ≡ᶠ (λ x → coeᶠ (hap q₁ x) (t₁ x)))
            (W₂ : (λ x → coeᶠ (hap p₂ x) (t₂ x)) ≡ᶠ (λ x → coeᶠ (hap q₂ x) (t₂ x)))
            (Wᵣ : coeT {R = RB} W₁ W₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ))
                  ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 qᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))
            (Wω : coeTΩ {P = ΩB} W₂ (λ x w → coeᶠ (hapΩ pω x w (t₂ x)) (tω x w)) ≡ᶠ (λ x w → coeᶠ (hapΩ qω x w (t₂ x)) (tω x w)))
          → coeTB {R = BB} W∫ W₁ W₂ Wᵣ Wω
                  (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB p𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω))
                                              (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
            ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB q𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω))
                                                (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
  coeIrrB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ t𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coeCoeB : {F∫ G∫ L∫ : X∫ → Set} {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set}
            (p∫ : F∫ ≡ᶠ G∫) (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (q∫ : G∫ ≡ᶠ L∫) (q₁ : G₁ ≡ᶠ L₁) (q₂ : G₂ ≡ᶠ L₂)
            {RC : RelF Xᵣ L₁ L₂} {RB : RelF Xᵣ G₁ G₂} {RA : RelF Xᵣ F₁ F₂}
            (pᵣ : RA ≡ᶠ rx p₁ p₂ RB) (qᵣ : RB ≡ᶠ rx q₁ q₂ RC) (rᵣ : RA ≡ᶠ rx (trᶠ p₁ q₁) (trᶠ p₂ q₂) RC)
            {ΩC : PredF Xω L₂} {ΩB : PredF Xω G₂} {ΩA : PredF Xω F₂}
            (pω : ΩA ≡ᶠ px p₂ ΩB) (qω : ΩB ≡ᶠ px q₂ ΩC) (rω : ΩA ≡ᶠ px (trᶠ p₂ q₂) ΩC)
            {BC : RelB X𝔅 L∫ L₁ L₂ RC ΩC} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB} {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA}
            (p𝔅 : BA ≡ᶠ rxB p∫ p₁ p₂ pᵣ pω BB) (q𝔅 : BB ≡ᶠ rxB q∫ q₁ q₂ qᵣ qω BC)
            (r𝔅 : BA ≡ᶠ rxB (trᶠ p∫ q∫) (trᶠ p₁ q₁) (trᶠ p₂ q₂) rᵣ rω BC)
            {t∫ : (x : X∫) → F∫ x} {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x}
            {tᵣ : TmR Xᵣ RA t₁ t₂} {tω : TmΩ Xω ΩA t₂} (t𝔅 : TmB X𝔅 BA t∫ t₁ t₂ tᵣ tω)
            (W∫ : (λ x → coeᶠ (hap q∫ x) (coeᶠ (hap p∫ x) (t∫ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p∫ q∫) x) (t∫ x)))
            (W₁ : (λ x → coeᶠ (hap q₁ x) (coeᶠ (hap p₁ x) (t₁ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₁ q₁) x) (t₁ x)))
            (W₂ : (λ x → coeᶠ (hap q₂ x) (coeᶠ (hap p₂ x) (t₂ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₂ q₂) x) (t₂ x)))
            (Wᵣ : coeT {R = RC} W₁ W₂
                       (λ x₁ x₂ xᵣ → coeᶠ (hap5 qᵣ x₁ x₂ xᵣ (coeᶠ (hap p₁ x₁) (t₁ x₁)) (coeᶠ (hap p₂ x₂) (t₂ x₂)))
                                          (coeᶠ (hap5 pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))
                  ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 rᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))
            (Wω : coeTΩ {P = ΩC} W₂
                        (λ x w → coeᶠ (hapΩ qω x w (coeᶠ (hap p₂ x) (t₂ x))) (coeᶠ (hapΩ pω x w (t₂ x)) (tω x w)))
                  ≡ᶠ (λ x w → coeᶠ (hapΩ rω x w (t₂ x)) (tω x w)))
          → coeTB {R = BC} W∫ W₁ W₂ Wᵣ Wω
                  (λ x∫ x₁ x₂ xᵣ xω x𝔅 →
                     coeᶠ (hapB q𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (coeᶠ (hap p∫ x∫) (t∫ x∫)) (coeᶠ (hap p₁ x₁) (t₁ x₁)) (coeᶠ (hap p₂ x₂) (t₂ x₂))
                                (coeᶠ (hap5 pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)) (coeᶠ (hapΩ pω x₂ xω (t₂ x₂)) (tω x₂ xω)))
                          (coeᶠ (hapB p𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω)) (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)))
            ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB r𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω))
                                                (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
  coeCoeB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ t𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coeCB : {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
          (P∫ : F∫ ≡ᶠ G∫) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
          {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
          {ΩA : PredF Xω F₂} {ΩB : PredF Xω G₂} (Pω : ΩA ≡ᶠ px P₂ ΩB)
          {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB} (P𝔅 : BA ≡ᶠ rxB P∫ P₁ P₂ Pᵣ Pω BB)
          {t∫ t∫' : (x : X∫) → F∫ x} {t₁ t₁' : (x : X₁) → F₁ x} {t₂ t₂' : (x : X₂) → F₂ x}
          (T∫ : t∫ ≡ᶠ t∫') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {tᵣ : TmR Xᵣ RA t₁ t₂} {tᵣ' : TmR Xᵣ RA t₁' t₂'} (Tᵣ : coeT {R = RA} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          {tω : TmΩ Xω ΩA t₂} {tω' : TmΩ Xω ΩA t₂'} (Tω : coeTΩ {P = ΩA} T₂ tω ≡ᶠ tω')
          {t𝔅 : TmB X𝔅 BA t∫ t₁ t₂ tᵣ tω} {t𝔅' : TmB X𝔅 BA t∫' t₁' t₂' tᵣ' tω'} (T𝔅 : coeTB {R = BA} T∫ T₁ T₂ Tᵣ Tω t𝔅 ≡ᶠ t𝔅')
          (Uᵣ : coeT {R = RB} (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁) (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂)
                     (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁' x₁) (t₂' x₂)) (tᵣ' x₁ x₂ xᵣ)))
          (Uω : coeTΩ {P = ΩB} (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂) (λ x w → coeᶠ (hapΩ Pω x w (t₂ x)) (tω x w))
                ≡ᶠ (λ x w → coeᶠ (hapΩ Pω x w (t₂' x)) (tω' x w)))
        → coeTB {R = BB} (apᶠ (λ f γ → coeᶠ (hap P∫ γ) (f γ)) T∫) (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁)
                (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂) Uᵣ Uω
                (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB P𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω))
                                            (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
          ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB P𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫' x∫) (t₁' x₁) (t₂' x₂) (tᵣ' x₁ x₂ xᵣ) (tω' x₂ xω))
                                              (t𝔅' x∫ x₁ x₂ xᵣ xω x𝔅))
  coeCB P∫ P₁ P₂ Pᵣ Pω P𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Congruences under a binder of a type.
  lamCB : {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {ΩA : PredF Xω F₂}
          {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA}
          {G∫ : Σ X∫ F∫ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set} {RB : RelF (ΣR Xᵣ RA) G₁ G₂}
          {ΩB : PredF (ΣΩ Xω ΩA) G₂} {BB : RelB (ΣB X𝔅 BA) G∫ G₁ G₂ RB ΩB}
          {t∫ t∫' : (xa : Σ X∫ F∫) → G∫ xa} {t₁ t₁' : (xa : Σ X₁ F₁) → G₁ xa} {t₂ t₂' : (xa : Σ X₂ F₂) → G₂ xa}
          (T∫ : t∫ ≡ᶠ t∫') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {tᵣ : TmR (ΣR Xᵣ RA) RB t₁ t₂} {tᵣ' : TmR (ΣR Xᵣ RA) RB t₁' t₂'} (Tᵣ : coeT {R = RB} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          {tω : TmΩ (ΣΩ Xω ΩA) ΩB t₂} {tω' : TmΩ (ΣΩ Xω ΩA) ΩB t₂'} (Tω : coeTΩ {P = ΩB} T₂ tω ≡ᶠ tω')
          (Qᵣ : coeT {Xᵣ = Xᵣ} {R = ΠRᶠ RA RB} (apᶠ (λ f γ a → f (γ , a)) T₁) (apᶠ (λ f γ a → f (γ , a)) T₂)
                     (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → tᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → tᵣ' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ)))
          (Qω : coeTΩ {Xω = Xω} {P = ΠΩᶠ ΩA ΩB} (apᶠ (λ f γ a → f (γ , a)) T₂) (λ x w a ǎ → tω (x , a) (w , ǎ))
                ≡ᶠ (λ x w a ǎ → tω' (x , a) (w , ǎ)))
          {t𝔅 : TmB (ΣB X𝔅 BA) BB t∫ t₁ t₂ tᵣ tω} {t𝔅' : TmB (ΣB X𝔅 BA) BB t∫' t₁' t₂' tᵣ' tω'}
        → coeTB {R = BB} T∫ T₁ T₂ Tᵣ Tω t𝔅 ≡ᶠ t𝔅'
        → coeTB {X𝔅 = X𝔅} {R = ΠBᶠ BA BB} (apᶠ (λ f γ a → f (γ , a)) T∫) (apᶠ (λ f γ a → f (γ , a)) T₁)
                (apᶠ (λ f γ a → f (γ , a)) T₂) Qᵣ Qω
                (λ x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω a𝔅 → t𝔅 (x∫ , a∫) (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (xω , aω) (x𝔅 , a𝔅))
          ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω a𝔅 → t𝔅' (x∫ , a∫) (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (xω , aω) (x𝔅 , a𝔅))
  lamCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamCB : {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {ΩA : PredF Xω F₂}
            {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA}
            {G∫ : Σ X∫ F∫ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set} {RB : RelF (ΣR Xᵣ RA) G₁ G₂}
            {ΩB : PredF (ΣΩ Xω ΩA) G₂} {BB : RelB (ΣB X𝔅 BA) G∫ G₁ G₂ RB ΩB}
            {t∫ t∫' : (x : X∫) (a : F∫ x) → G∫ (x , a)} {t₁ t₁' : (x : X₁) (a : F₁ x) → G₁ (x , a)}
            {t₂ t₂' : (x : X₂) (a : F₂ x) → G₂ (x , a)}
            (T∫ : t∫ ≡ᶠ t∫') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
            {tᵣ : TmR Xᵣ (ΠRᶠ RA RB) t₁ t₂} {tᵣ' : TmR Xᵣ (ΠRᶠ RA RB) t₁' t₂'} (Tᵣ : coeT {R = ΠRᶠ RA RB} T₁ T₂ tᵣ ≡ᶠ tᵣ')
            {tω : TmΩ Xω (ΠΩᶠ ΩA ΩB) t₂} {tω' : TmΩ Xω (ΠΩᶠ ΩA ΩB) t₂'} (Tω : coeTΩ {P = ΠΩᶠ ΩA ΩB} T₂ tω ≡ᶠ tω')
            (Qᵣ : coeT {Xᵣ = ΣR Xᵣ RA} {R = RB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                       (λ xa₁ xa₂ xaᵣ → tᵣ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ))
                  ≡ᶠ (λ xa₁ xa₂ xaᵣ → tᵣ' (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ)))
            (Qω : coeTΩ {Xω = ΣΩ Xω ΩA} {P = ΩB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                        (λ xa w → tω (fst xa) (fst w) (snd xa) (snd w))
                  ≡ᶠ (λ xa w → tω' (fst xa) (fst w) (snd xa) (snd w)))
            {t𝔅 : TmB X𝔅 (ΠBᶠ BA BB) t∫ t₁ t₂ tᵣ tω} {t𝔅' : TmB X𝔅 (ΠBᶠ BA BB) t∫' t₁' t₂' tᵣ' tω'}
          → coeTB {R = ΠBᶠ BA BB} T∫ T₁ T₂ Tᵣ Tω t𝔅 ≡ᶠ t𝔅'
          → coeTB {X𝔅 = ΣB X𝔅 BA} {R = BB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T∫) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁)
                  (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂) Qᵣ Qω
                  (λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → t𝔅 (fst xa∫) (fst xa₁) (fst xa₂) (fst xaᵣ) (fst xaω) (fst xa𝔅)
                                                    (snd xa∫) (snd xa₁) (snd xa₂) (snd xaᵣ) (snd xaω) (snd xa𝔅))
            ≡ᶠ (λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → t𝔅' (fst xa∫) (fst xa₁) (fst xa₂) (fst xaᵣ) (fst xaω) (fst xa𝔅)
                                                      (snd xa∫) (snd xa₁) (snd xa₂) (snd xaᵣ) (snd xaω) (snd xa𝔅))
  unlamCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- rfl along a conversion of its argument (rflC), with every model's
  -- IdC (all lazy) as arguments.
  rflCB : {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
          (P∫ : F∫ ≡ᶠ G∫) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
          {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
          {ΩA : PredF Xω F₂} {ΩB : PredF Xω G₂} (Pω : ΩA ≡ᶠ px P₂ ΩB)
          {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB} (P𝔅 : BA ≡ᶠ rxB P∫ P₁ P₂ Pᵣ Pω BB)
          {u∫ : (x : X∫) → F∫ x} {u₁ : (x : X₁) → F₁ x} {u₂ : (x : X₂) → F₂ x}
          {uᵣ : TmR Xᵣ RA u₁ u₂} {uω : TmΩ Xω ΩA u₂} {u𝔅 : TmB X𝔅 BA u∫ u₁ u₂ uᵣ uω}
          {u∫' : (x : X∫) → G∫ x} {u₁' : (x : X₁) → G₁ x} {u₂' : (x : X₂) → G₂ x}
          {uᵣ' : TmR Xᵣ RB u₁' u₂'} {uω' : TmΩ Xω ΩB u₂'} {u𝔅' : TmB X𝔅 BB u∫' u₁' u₂' uᵣ' uω'}
          (S∫ : (λ x → coeᶠ (hap P∫ x) (u∫ x)) ≡ᶠ u∫') (S₁ : (λ x → coeᶠ (hap P₁ x) (u₁ x)) ≡ᶠ u₁')
          (S₂ : (λ x → coeᶠ (hap P₂ x) (u₂ x)) ≡ᶠ u₂')
          (Sᵣ : coeT {R = RB} S₁ S₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (u₁ x₁) (u₂ x₂)) (uᵣ x₁ x₂ xᵣ)) ≡ᶠ uᵣ')
          (Sω : coeTΩ {P = ΩB} S₂ (λ x w → coeᶠ (hapΩ Pω x w (u₂ x)) (uω x w)) ≡ᶠ uω')
          (S𝔅 : coeTB {R = BB} S∫ S₁ S₂ Sᵣ Sω
                      (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB P𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (u∫ x∫) (u₁ x₁) (u₂ x₂) (uᵣ x₁ x₂ xᵣ) (uω x₂ xω))
                                                  (u𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)) ≡ᶠ u𝔅')
          (L∫ : (λ x → u∫ x ≡ u∫ x) ≡ᶠ (λ x → u∫' x ≡ u∫' x)) (L₁ : (λ x → u₁ x ≡ u₁ x) ≡ᶠ (λ x → u₁' x ≡ u₁' x))
          (L₂ : (λ x → u₂ x ≡ u₂ x) ≡ᶠ (λ x → u₂' x ≡ u₂' x))
          (Lᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → u₁ x ≡ u₁ x) (λ x → u₂ x ≡ u₂ x)}
                     (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RA x₁ x₂ xᵣ) p₁ p₂ (uᵣ x₁ x₂ xᵣ) (uᵣ x₁ x₂ xᵣ))
                     (rx L₁ L₂ (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (uᵣ' x₁ x₂ xᵣ) (uᵣ' x₁ x₂ xᵣ))))
          (Lω : _≡ᶠ_ {A = PredF Xω (λ x → u₂ x ≡ u₂ x)}
                     (λ x w p → PO (ΩA x w) p (uω x w) (uω x w))
                     (px L₂ (λ x w p → PO (ΩB x w) p (uω' x w) (uω' x w))))
          (L𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → u∫ x ≡ u∫ x) (λ x → u₁ x ≡ u₁ x) (λ x → u₂ x ≡ u₂ x)
                               (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RA x₁ x₂ xᵣ) p₁ p₂ (uᵣ x₁ x₂ xᵣ) (uᵣ x₁ x₂ xᵣ))
                               (λ x w p → PO (ΩA x w) p (uω x w) (uω x w))}
                     (λ x∫ x₁ x₂ xᵣ xω x𝔅 p∫ p₁ p₂ pᵣ pω →
                        PO5 (BA x∫ x₁ x₂ xᵣ xω x𝔅) p∫ p₁ p₂ pᵣ pω (u𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (u𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                     (rxB L∫ L₁ L₂ Lᵣ Lω
                          (λ x∫ x₁ x₂ xᵣ xω x𝔅 p∫ p₁ p₂ pᵣ pω →
                             PO5 (BB x∫ x₁ x₂ xᵣ xω x𝔅) p∫ p₁ p₂ pᵣ pω (u𝔅' x∫ x₁ x₂ xᵣ xω x𝔅) (u𝔅' x∫ x₁ x₂ xᵣ xω x𝔅))))
          (W∫ : (λ x → coeᶠ (hap L∫ x) refl) ≡ᶠ (λ x → refl {x = u∫' x}))
          (W₁ : (λ x → coeᶠ (hap L₁ x) refl) ≡ᶠ (λ x → refl {x = u₁' x}))
          (W₂ : (λ x → coeᶠ (hap L₂ x) refl) ≡ᶠ (λ x → refl {x = u₂' x}))
          (Wᵣ : coeT {R = λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (uᵣ' x₁ x₂ xᵣ) (uᵣ' x₁ x₂ xᵣ)} W₁ W₂
                     (λ x₁ x₂ xᵣ → coeᶠ (hap5 Lᵣ x₁ x₂ xᵣ refl refl) refl) ≡ᶠ (λ x₁ x₂ xᵣ → refl))
          (Wω : coeTΩ {P = λ x w p → PO (ΩB x w) p (uω' x w) (uω' x w)} W₂ (λ x w → coeᶠ (hapΩ Lω x w refl) refl)
                ≡ᶠ (λ x w → refl))
        → coeTB {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 p∫ p₁ p₂ pᵣ pω →
                       PO5 (BB x∫ x₁ x₂ xᵣ xω x𝔅) p∫ p₁ p₂ pᵣ pω (u𝔅' x∫ x₁ x₂ xᵣ xω x𝔅) (u𝔅' x∫ x₁ x₂ xᵣ xω x𝔅)}
                W∫ W₁ W₂ Wᵣ Wω (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB L𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 refl refl refl refl refl) refl)
          ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → refl)
  rflCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Substitution conversions, and term conversions along a substitution.

module _ {X∫ X₁ X₂ Y∫ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Yω : Y₂ → Set}
         {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {Y𝔅 : B5 Y∫ Y₁ Y₂ Yᵣ Yω} where

  symSB : {f∫ g∫ : X∫ → Y∫} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P∫ : f∫ ≡ᶠ g∫) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
          {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂}
          (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ) (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} (symᶠ P₁) (symᶠ P₂) τᵣ ≡ᶠ σᵣ)
          {σω : SubΩ Xω Yω f₂} {τω : SubΩ Xω Yω g₂}
          (Pω : coeSΩ {Xω = Xω} {Yω = Yω} P₂ σω ≡ᶠ τω) (Qω : coeSΩ {Xω = Xω} {Yω = Yω} (symᶠ P₂) τω ≡ᶠ σω)
          {σ𝔅 : SubB X𝔅 Y𝔅 f∫ f₁ f₂ σᵣ σω} {τ𝔅 : SubB X𝔅 Y𝔅 g∫ g₁ g₂ τᵣ τω}
        → coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} P∫ P₁ P₂ Pᵣ Pω σ𝔅 ≡ᶠ τ𝔅
        → coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} (symᶠ P∫) (symᶠ P₁) (symᶠ P₂) Qᵣ Qω τ𝔅 ≡ᶠ σ𝔅
  symSB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  trSB : {f∫ g∫ h∫ : X∫ → Y∫} {f₁ g₁ h₁ : X₁ → Y₁} {f₂ g₂ h₂ : X₂ → Y₂}
         (P∫ : f∫ ≡ᶠ g∫) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (Q∫ : g∫ ≡ᶠ h∫) (Q₁ : g₁ ≡ᶠ h₁) (Q₂ : g₂ ≡ᶠ h₂)
         {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {ρᵣ : SubR Xᵣ Yᵣ h₁ h₂}
         (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ) (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q₁ Q₂ τᵣ ≡ᶠ ρᵣ)
         (Rᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) σᵣ ≡ᶠ ρᵣ)
         {σω : SubΩ Xω Yω f₂} {τω : SubΩ Xω Yω g₂} {ρω : SubΩ Xω Yω h₂}
         (Pω : coeSΩ {Xω = Xω} {Yω = Yω} P₂ σω ≡ᶠ τω) (Qω : coeSΩ {Xω = Xω} {Yω = Yω} Q₂ τω ≡ᶠ ρω)
         (Rω : coeSΩ {Xω = Xω} {Yω = Yω} (trᶠ P₂ Q₂) σω ≡ᶠ ρω)
         {σ𝔅 : SubB X𝔅 Y𝔅 f∫ f₁ f₂ σᵣ σω} {τ𝔅 : SubB X𝔅 Y𝔅 g∫ g₁ g₂ τᵣ τω} {ρ𝔅 : SubB X𝔅 Y𝔅 h∫ h₁ h₂ ρᵣ ρω}
       → coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} P∫ P₁ P₂ Pᵣ Pω σ𝔅 ≡ᶠ τ𝔅 → coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} Q∫ Q₁ Q₂ Qᵣ Qω τ𝔅 ≡ᶠ ρ𝔅
       → coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} (trᶠ P∫ Q∫) (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) Rᵣ Rω σ𝔅 ≡ᶠ ρ𝔅
  trSB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ,CB : (FA∫ : Y∫ → Set) (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set) (RA : RelF Yᵣ FA₁ FA₂) (ΩA : PredF Yω FA₂)
        (BA : RelB Y𝔅 FA∫ FA₁ FA₂ RA ΩA)
        {f∫ g∫ : X∫ → Y∫} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P∫ : f∫ ≡ᶠ g∫) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
        {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
        {σω : SubΩ Xω Yω f₂} {τω : SubΩ Xω Yω g₂} (Pω : coeSΩ {Xω = Xω} {Yω = Yω} P₂ σω ≡ᶠ τω)
        {σ𝔅 : SubB X𝔅 Y𝔅 f∫ f₁ f₂ σᵣ σω} {τ𝔅 : SubB X𝔅 Y𝔅 g∫ g₁ g₂ τᵣ τω}
        (P𝔅 : coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} P∫ P₁ P₂ Pᵣ Pω σ𝔅 ≡ᶠ τ𝔅)
        -- the coercions along [≈s] e, in the relational, Ω and bridge models
        (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → FA₁ (f₁ x)) (λ x → FA₂ (f₂ x))} (λ x₁ x₂ xᵣ → RA (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ))
                   (rx (apᶠ (λ f γ → FA₁ (f γ)) P₁) (apᶠ (λ f γ → FA₂ (f γ)) P₂) (λ x₁ x₂ xᵣ → RA (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ))))
        (Qω : _≡ᶠ_ {A = PredF Xω (λ x → FA₂ (f₂ x))} (λ x w → ΩA (f₂ x) (σω x w))
                   (px (apᶠ (λ f γ → FA₂ (f γ)) P₂) (λ x w → ΩA (g₂ x) (τω x w))))
        (Q𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → FA∫ (f∫ x)) (λ x → FA₁ (f₁ x)) (λ x → FA₂ (f₂ x))
                             (λ x₁ x₂ xᵣ → RA (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ)) (λ x w → ΩA (f₂ x) (σω x w))}
                   (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (f∫ x∫) (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ) (σω x₂ xω) (σ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                   (rxB (apᶠ (λ f γ → FA∫ (f γ)) P∫) (apᶠ (λ f γ → FA₁ (f γ)) P₁) (apᶠ (λ f γ → FA₂ (f γ)) P₂) Qᵣ Qω
                        (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (g∫ x∫) (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ) (τω x₂ xω) (τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
        {t∫ : (x : X∫) → FA∫ (f∫ x)} {t₁ : (x : X₁) → FA₁ (f₁ x)} {t₂ : (x : X₂) → FA₂ (f₂ x)}
        {t∫' : (x : X∫) → FA∫ (g∫ x)} {t₁' : (x : X₁) → FA₁ (g₁ x)} {t₂' : (x : X₂) → FA₂ (g₂ x)}
        (T∫ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA∫ (f γ)) P∫) x) (t∫ x)) ≡ᶠ t∫')
        (T₁ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₁ (f γ)) P₁) x) (t₁ x)) ≡ᶠ t₁')
        (T₂ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₂ (f γ)) P₂) x) (t₂ x)) ≡ᶠ t₂')
        {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → RA (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ)) t₁ t₂}
        {tᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ → RA (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ)) t₁' t₂'}
        (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RA (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ)} T₁ T₂
                   (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)) ≡ᶠ tᵣ')
        {tω : TmΩ Xω (λ x w → ΩA (f₂ x) (σω x w)) t₂} {tω' : TmΩ Xω (λ x w → ΩA (g₂ x) (τω x w)) t₂'}
        (Tω : coeTΩ {Xω = Xω} {P = λ x w → ΩA (g₂ x) (τω x w)} T₂ (λ x w → coeᶠ (hapΩ Qω x w (t₂ x)) (tω x w)) ≡ᶠ tω')
        {t𝔅 : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (f∫ x∫) (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ) (σω x₂ xω) (σ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)) t∫ t₁ t₂ tᵣ tω}
        {t𝔅' : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (g∫ x∫) (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ) (τω x₂ xω) (τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)) t∫' t₁' t₂' tᵣ' tω'}
        (T𝔅 : coeTB {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (g∫ x∫) (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ) (τω x₂ xω) (τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                    T∫ T₁ T₂ Tᵣ Tω
                    (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB Q𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω))
                                                (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)) ≡ᶠ t𝔅')
        (L∫ : (λ x → f∫ x , t∫ x) ≡ᶠ (λ x → g∫ x , t∫' x)) (L₁ : (λ x → f₁ x , t₁ x) ≡ᶠ (λ x → g₁ x , t₁' x))
        (L₂ : (λ x → f₂ x , t₂ x) ≡ᶠ (λ x → g₂ x , t₂' x))
        (Lᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ RA} L₁ L₂ (λ x₁ x₂ xᵣ → σᵣ x₁ x₂ xᵣ , tᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → τᵣ x₁ x₂ xᵣ , tᵣ' x₁ x₂ xᵣ))
        (Lω : coeSΩ {Xω = Xω} {Yω = ΣΩ Yω ΩA} L₂ (λ x w → σω x w , tω x w) ≡ᶠ (λ x w → τω x w , tω' x w))
      → coeSB {X𝔅 = X𝔅} {Y𝔅 = ΣB Y𝔅 BA} L∫ L₁ L₂ Lᵣ Lω
              (λ x∫ x₁ x₂ xᵣ xω x𝔅 → σ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 , t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
        ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 , t𝔅' x∫ x₁ x₂ xᵣ xω x𝔅)
  ,CB FA∫ FA₁ FA₂ RA ΩA BA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (X: the domain Δ of a substitution, Y: its codomain Γ.)
  []tCB : (s∫ : X∫ → Y∫) (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂) (sᵣ : SubR Xᵣ Yᵣ s₁ s₂) (sω : SubΩ Xω Yω s₂)
          (s𝔅 : SubB X𝔅 Y𝔅 s∫ s₁ s₂ sᵣ sω)
          {F∫ : Y∫ → Set} {F₁ : Y₁ → Set} {F₂ : Y₂ → Set} {R : RelF Yᵣ F₁ F₂} {Ω : PredF Yω F₂} {B : RelB Y𝔅 F∫ F₁ F₂ R Ω}
          {t∫ t∫' : (y : Y∫) → F∫ y} {t₁ t₁' : (y : Y₁) → F₁ y} {t₂ t₂' : (y : Y₂) → F₂ y}
          (T∫ : t∫ ≡ᶠ t∫') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {tᵣ : TmR Yᵣ R t₁ t₂} {tᵣ' : TmR Yᵣ R t₁' t₂'} (Tᵣ : coeT {R = R} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          {tω : TmΩ Yω Ω t₂} {tω' : TmΩ Yω Ω t₂'} (Tω : coeTΩ {P = Ω} T₂ tω ≡ᶠ tω')
          (Qᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → R (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)} (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₂ γ)) T₂)
                     (λ x₁ x₂ xᵣ → tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) ≡ᶠ (λ x₁ x₂ xᵣ → tᵣ' (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)))
          (Qω : coeTΩ {Xω = Xω} {P = λ x w → Ω (s₂ x) (sω x w)} (apᶠ (λ f γ → f (s₂ γ)) T₂)
                      (λ x w → tω (s₂ x) (sω x w)) ≡ᶠ (λ x w → tω' (s₂ x) (sω x w)))
          {t𝔅 : TmB Y𝔅 B t∫ t₁ t₂ tᵣ tω} {t𝔅' : TmB Y𝔅 B t∫' t₁' t₂' tᵣ' tω'}
        → coeTB {R = B} T∫ T₁ T₂ Tᵣ Tω t𝔅 ≡ᶠ t𝔅'
        → coeTB {X𝔅 = X𝔅} {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → B (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                (apᶠ (λ f γ → f (s∫ γ)) T∫) (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₂ γ)) T₂) Qᵣ Qω
                (λ x∫ x₁ x₂ xᵣ xω x𝔅 → t𝔅 (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
          ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → t𝔅' (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
  []tCB s∫ s₁ s₂ sᵣ sω s𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- t [ σ ] ≈ coe ([≈s] (sym≈s e)) (t [ τ ]): Q is the coercion along
  -- [≈s] (sym≈s e) in each model.
  subtB : (FA∫ : Y∫ → Set) (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set) (RA : RelF Yᵣ FA₁ FA₂) (ΩA : PredF Yω FA₂)
          (BA : RelB Y𝔅 FA∫ FA₁ FA₂ RA ΩA)
          (t∫ : (y : Y∫) → FA∫ y) (t₁ : (y : Y₁) → FA₁ y) (t₂ : (y : Y₂) → FA₂ y) (tᵣ : TmR Yᵣ RA t₁ t₂) (tω : TmΩ Yω ΩA t₂)
          (t𝔅 : TmB Y𝔅 BA t∫ t₁ t₂ tᵣ tω)
          {f∫ g∫ : X∫ → Y∫} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P∫ : f∫ ≡ᶠ g∫) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
          {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
          {σω : SubΩ Xω Yω f₂} {τω : SubΩ Xω Yω g₂} (Pω : coeSΩ {Xω = Xω} {Yω = Yω} P₂ σω ≡ᶠ τω)
          {σ𝔅 : SubB X𝔅 Y𝔅 f∫ f₁ f₂ σᵣ σω} {τ𝔅 : SubB X𝔅 Y𝔅 g∫ g₁ g₂ τᵣ τω}
          (P𝔅 : coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} P∫ P₁ P₂ Pᵣ Pω σ𝔅 ≡ᶠ τ𝔅)
          (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → FA₁ (g₁ x)) (λ x → FA₂ (g₂ x))} (λ x₁ x₂ xᵣ → RA (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ))
                     (rx (apᶠ (λ h y' → FA₁ (h y')) (symᶠ P₁)) (apᶠ (λ h y' → FA₂ (h y')) (symᶠ P₂))
                         (λ x₁ x₂ xᵣ → RA (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ))))
          (Qω : _≡ᶠ_ {A = PredF Xω (λ x → FA₂ (g₂ x))} (λ x w → ΩA (g₂ x) (τω x w))
                     (px (apᶠ (λ h y' → FA₂ (h y')) (symᶠ P₂)) (λ x w → ΩA (f₂ x) (σω x w))))
          (Q𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → FA∫ (g∫ x)) (λ x → FA₁ (g₁ x)) (λ x → FA₂ (g₂ x))
                               (λ x₁ x₂ xᵣ → RA (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ)) (λ x w → ΩA (g₂ x) (τω x w))}
                     (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (g∫ x∫) (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ) (τω x₂ xω) (τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                     (rxB (apᶠ (λ h y' → FA∫ (h y')) (symᶠ P∫)) (apᶠ (λ h y' → FA₁ (h y')) (symᶠ P₁))
                          (apᶠ (λ h y' → FA₂ (h y')) (symᶠ P₂)) Qᵣ Qω
                          (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (f∫ x∫) (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ) (σω x₂ xω) (σ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
          (W∫ : (λ x → t∫ (f∫ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA∫ (h y')) (symᶠ P∫)) x) (t∫ (g∫ x))))
          (W₁ : (λ x → t₁ (f₁ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₁ (h y')) (symᶠ P₁)) x) (t₁ (g₁ x))))
          (W₂ : (λ x → t₂ (f₂ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₂ (h y')) (symᶠ P₂)) x) (t₂ (g₂ x))))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RA (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ)} W₁ W₂
                     (λ x₁ x₂ xᵣ → tᵣ (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (t₁ (g₁ x₁)) (t₂ (g₂ x₂))) (tᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ))))
          (Wω : coeTΩ {Xω = Xω} {P = λ x w → ΩA (f₂ x) (σω x w)} W₂ (λ x w → tω (f₂ x) (σω x w))
                ≡ᶠ (λ x w → coeᶠ (hapΩ Qω x w (t₂ (g₂ x))) (tω (g₂ x) (τω x w))))
        → coeTB {X𝔅 = X𝔅} {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (f∫ x∫) (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ) (σω x₂ xω) (σ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                W∫ W₁ W₂ Wᵣ Wω
                (λ x∫ x₁ x₂ xᵣ xω x𝔅 → t𝔅 (f∫ x∫) (f₁ x₁) (f₂ x₂) (σᵣ x₁ x₂ xᵣ) (σω x₂ xω) (σ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
          ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB Q𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ (g∫ x∫)) (t₁ (g₁ x₁)) (t₂ (g₂ x₂))
                                                     (tᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ)) (tω (g₂ x₂) (τω x₂ xω)))
                                              (t𝔅 (g∫ x∫) (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ) (τω x₂ xω) (τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)))
  subtB FA∫ FA₁ FA₂ RA ΩA BA t∫ t₁ t₂ tᵣ tω t𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (coe e t) [ σ ] ≈ coe ([]≈ e) (t [ σ ]): Q is the coercion along []≈ e.
  coe[]B : (s∫ : X∫ → Y∫) (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂) (sᵣ : SubR Xᵣ Yᵣ s₁ s₂) (sω : SubΩ Xω Yω s₂)
           (s𝔅 : SubB X𝔅 Y𝔅 s∫ s₁ s₂ sᵣ sω)
           {F∫ G∫ : Y∫ → Set} {F₁ G₁ : Y₁ → Set} {F₂ G₂ : Y₂ → Set} (P∫ : F∫ ≡ᶠ G∫) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
           {RB : RelF Yᵣ G₁ G₂} {RA : RelF Yᵣ F₁ F₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
           {ΩB : PredF Yω G₂} {ΩA : PredF Yω F₂} (Pω : ΩA ≡ᶠ px P₂ ΩB)
           {BB : RelB Y𝔅 G∫ G₁ G₂ RB ΩB} {BA : RelB Y𝔅 F∫ F₁ F₂ RA ΩA} (P𝔅 : BA ≡ᶠ rxB P∫ P₁ P₂ Pᵣ Pω BB)
           (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → F₁ (s₁ x)) (λ x → F₂ (s₂ x))} (λ x₁ x₂ xᵣ → RA (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ))
                      (rx (apᶠ (λ K y' → K (s₁ y')) P₁) (apᶠ (λ K y' → K (s₂ y')) P₂) (λ x₁ x₂ xᵣ → RB (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ))))
           (Qω : _≡ᶠ_ {A = PredF Xω (λ x → F₂ (s₂ x))} (λ x w → ΩA (s₂ x) (sω x w))
                      (px (apᶠ (λ K y' → K (s₂ y')) P₂) (λ x w → ΩB (s₂ x) (sω x w))))
           (Q𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → F∫ (s∫ x)) (λ x → F₁ (s₁ x)) (λ x → F₂ (s₂ x))
                                (λ x₁ x₂ xᵣ → RA (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) (λ x w → ΩA (s₂ x) (sω x w))}
                      (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BA (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                      (rxB (apᶠ (λ K y' → K (s∫ y')) P∫) (apᶠ (λ K y' → K (s₁ y')) P₁) (apᶠ (λ K y' → K (s₂ y')) P₂) Qᵣ Qω
                           (λ x∫ x₁ x₂ xᵣ xω x𝔅 → BB (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
           {t∫ : (y : Y∫) → F∫ y} {t₁ : (y : Y₁) → F₁ y} {t₂ : (y : Y₂) → F₂ y} {tᵣ : TmR Yᵣ RA t₁ t₂} {tω : TmΩ Yω ΩA t₂}
           (t𝔅 : TmB Y𝔅 BA t∫ t₁ t₂ tᵣ tω)
           (W∫ : (λ x → coeᶠ (hap P∫ (s∫ x)) (t∫ (s∫ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s∫ y')) P∫) x) (t∫ (s∫ x))))
           (W₁ : (λ x → coeᶠ (hap P₁ (s₁ x)) (t₁ (s₁ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₁ y')) P₁) x) (t₁ (s₁ x))))
           (W₂ : (λ x → coeᶠ (hap P₂ (s₂ x)) (t₂ (s₂ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₂ y')) P₂) x) (t₂ (s₂ x))))
           (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RB (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)} W₁ W₂
                      (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (t₁ (s₁ x₁)) (t₂ (s₂ x₂))) (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)))
                 ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (t₁ (s₁ x₁)) (t₂ (s₂ x₂))) (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ))))
           (Wω : coeTΩ {Xω = Xω} {P = λ x w → ΩB (s₂ x) (sω x w)} W₂
                       (λ x w → coeᶠ (hapΩ Pω (s₂ x) (sω x w) (t₂ (s₂ x))) (tω (s₂ x) (sω x w)))
                 ≡ᶠ (λ x w → coeᶠ (hapΩ Qω x w (t₂ (s₂ x))) (tω (s₂ x) (sω x w))))
         → coeTB {X𝔅 = X𝔅} {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → BB (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                 W∫ W₁ W₂ Wᵣ Wω
                 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB P𝔅 (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
                                                    (t∫ (s∫ x∫)) (t₁ (s₁ x₁)) (t₂ (s₂ x₂)) (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) (tω (s₂ x₂) (sω x₂ xω)))
                                             (t𝔅 (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)))
           ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → coeᶠ (hapB Q𝔅 x∫ x₁ x₂ xᵣ xω x𝔅
                                                      (t∫ (s∫ x∫)) (t₁ (s₁ x₁)) (t₂ (s₂ x₂)) (tᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) (tω (s₂ x₂) (sω x₂ xω)))
                                               (t𝔅 (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)))
  coe[]B s∫ s₁ s₂ sᵣ sω s𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ t𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- Composition of substitutions (X: Θ, Y: Δ, Z: Γ).
module _ {X∫ X₁ X₂ Y∫ Y₁ Y₂ Z∫ Z₁ Z₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Yω : Y₂ → Set}
         {Zᵣ : Z₁ → Z₂ → Set} {Zω : Z₂ → Set}
         {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {Y𝔅 : B5 Y∫ Y₁ Y₂ Yᵣ Yω} {Z𝔅 : B5 Z∫ Z₁ Z₂ Zᵣ Zω} where

  ∘CB : {f∫ f∫' : Y∫ → Z∫} {f₁ f₁' : Y₁ → Z₁} {f₂ f₂' : Y₂ → Z₂} (P∫ : f∫ ≡ᶠ f∫') (P₁ : f₁ ≡ᶠ f₁') (P₂ : f₂ ≡ᶠ f₂')
        {σᵣ : SubR Yᵣ Zᵣ f₁ f₂} {σᵣ' : SubR Yᵣ Zᵣ f₁' f₂'} (Pᵣ : coeS {Xᵣ = Yᵣ} {Yᵣ = Zᵣ} P₁ P₂ σᵣ ≡ᶠ σᵣ')
        {σω : SubΩ Yω Zω f₂} {σω' : SubΩ Yω Zω f₂'} (Pω : coeSΩ {Xω = Yω} {Yω = Zω} P₂ σω ≡ᶠ σω')
        {σ𝔅 : SubB Y𝔅 Z𝔅 f∫ f₁ f₂ σᵣ σω} {σ𝔅' : SubB Y𝔅 Z𝔅 f∫' f₁' f₂' σᵣ' σω'}
        (P𝔅 : coeSB {X𝔅 = Y𝔅} {Y𝔅 = Z𝔅} P∫ P₁ P₂ Pᵣ Pω σ𝔅 ≡ᶠ σ𝔅')
        {g∫ g∫' : X∫ → Y∫} {g₁ g₁' : X₁ → Y₁} {g₂ g₂' : X₂ → Y₂} (Q∫ : g∫ ≡ᶠ g∫') (Q₁ : g₁ ≡ᶠ g₁') (Q₂ : g₂ ≡ᶠ g₂')
        {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} {τᵣ' : SubR Xᵣ Yᵣ g₁' g₂'} (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q₁ Q₂ τᵣ ≡ᶠ τᵣ')
        {τω : SubΩ Xω Yω g₂} {τω' : SubΩ Xω Yω g₂'} (Qω : coeSΩ {Xω = Xω} {Yω = Yω} Q₂ τω ≡ᶠ τω')
        {τ𝔅 : SubB X𝔅 Y𝔅 g∫ g₁ g₂ τᵣ τω} {τ𝔅' : SubB X𝔅 Y𝔅 g∫' g₁' g₂' τᵣ' τω'}
        (Q𝔅 : coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} Q∫ Q₁ Q₂ Qᵣ Qω τ𝔅 ≡ᶠ τ𝔅')
        (W∫ : (λ x → f∫ (g∫ x)) ≡ᶠ (λ x → f∫' (g∫' x))) (W₁ : (λ x → f₁ (g₁ x)) ≡ᶠ (λ x → f₁' (g₁' x)))
        (W₂ : (λ x → f₂ (g₂ x)) ≡ᶠ (λ x → f₂' (g₂' x)))
        (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Zᵣ} W₁ W₂ (λ x₁ x₂ xᵣ → σᵣ (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ))
              ≡ᶠ (λ x₁ x₂ xᵣ → σᵣ' (g₁' x₁) (g₂' x₂) (τᵣ' x₁ x₂ xᵣ)))
        (Wω : coeSΩ {Xω = Xω} {Yω = Zω} W₂ (λ x w → σω (g₂ x) (τω x w)) ≡ᶠ (λ x w → σω' (g₂' x) (τω' x w)))
      → coeSB {X𝔅 = X𝔅} {Y𝔅 = Z𝔅} W∫ W₁ W₂ Wᵣ Wω
              (λ x∫ x₁ x₂ xᵣ xω x𝔅 → σ𝔅 (g∫ x∫) (g₁ x₁) (g₂ x₂) (τᵣ x₁ x₂ xᵣ) (τω x₂ xω) (τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
        ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → σ𝔅' (g∫' x∫) (g₁' x₁) (g₂' x₂) (τᵣ' x₁ x₂ xᵣ) (τω' x₂ xω) (τ𝔅' x∫ x₁ x₂ xᵣ xω x𝔅))
  ∘CB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- reflV a is the pair (a , refl).
module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

  reflVB : {F∫ : X∫ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {ΩA : PredF Xω F₂}
           {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA}
           (a∫ : (x : X∫) → F∫ x) (a₁ : (x : X₁) → F₁ x) (a₂ : (x : X₂) → F₂ x) (aᵣ : TmR Xᵣ RA a₁ a₂) (aω : TmΩ Xω ΩA a₂)
           (a𝔅 : TmB X𝔅 BA a∫ a₁ a₂ aᵣ aω)
           (E∫ : (λ x → a∫ x ≡ a∫ x) ≡ᶠ (λ x → a∫ x ≡ a∫ x)) (E₁ : (λ x → a₁ x ≡ a₁ x) ≡ᶠ (λ x → a₁ x ≡ a₁ x))
           (E₂ : (λ x → a₂ x ≡ a₂ x) ≡ᶠ (λ x → a₂ x ≡ a₂ x))
           (Eᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → a₁ x ≡ a₁ x) (λ x → a₂ x ≡ a₂ x)}
                      (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA x₁ x₂ xᵣ) q₁ q₂ (aᵣ x₁ x₂ xᵣ) (aᵣ x₁ x₂ xᵣ))
                      (rx E₁ E₂ (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA x₁ x₂ xᵣ) q₁ q₂ (aᵣ x₁ x₂ xᵣ) (aᵣ x₁ x₂ xᵣ))))
           (Eω : _≡ᶠ_ {A = PredF Xω (λ x → a₂ x ≡ a₂ x)}
                      (λ x w q → PO (ΩA x w) q (aω x w) (aω x w)) (px E₂ (λ x w q → PO (ΩA x w) q (aω x w) (aω x w))))
           (E𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → a∫ x ≡ a∫ x) (λ x → a₁ x ≡ a₁ x) (λ x → a₂ x ≡ a₂ x)
                                (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA x₁ x₂ xᵣ) q₁ q₂ (aᵣ x₁ x₂ xᵣ) (aᵣ x₁ x₂ xᵣ))
                                (λ x w q → PO (ΩA x w) q (aω x w) (aω x w))}
                      (λ x∫ x₁ x₂ xᵣ xω x𝔅 q∫ q₁ q₂ qᵣ qω →
                         PO5 (BA x∫ x₁ x₂ xᵣ xω x𝔅) q∫ q₁ q₂ qᵣ qω (a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                      (rxB E∫ E₁ E₂ Eᵣ Eω
                           (λ x∫ x₁ x₂ xᵣ xω x𝔅 q∫ q₁ q₂ qᵣ qω →
                              PO5 (BA x∫ x₁ x₂ xᵣ xω x𝔅) q∫ q₁ q₂ qᵣ qω (a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
           (W∫ : _≡ᶠ_ {A = X∫ → Σ (Σ X∫ F∫) (λ p → a∫ (fst p) ≡ snd p)} (λ x → (x , a∫ x) , refl) (λ x → (x , a∫ x) , coeᶠ (hap E∫ x) refl))
           (W₁ : _≡ᶠ_ {A = X₁ → Σ (Σ X₁ F₁) (λ p → a₁ (fst p) ≡ snd p)} (λ x → (x , a₁ x) , refl) (λ x → (x , a₁ x) , coeᶠ (hap E₁ x) refl))
           (W₂ : _≡ᶠ_ {A = X₂ → Σ (Σ X₂ F₂) (λ p → a₂ (fst p) ≡ snd p)} (λ x → (x , a₂ x) , refl) (λ x → (x , a₂ x) , coeᶠ (hap E₂ x) refl))
           (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR (ΣR Xᵣ RA) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂
                                                                         (aᵣ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))}
                      W₁ W₂ (λ x₁ x₂ xᵣ → (xᵣ , aᵣ x₁ x₂ xᵣ) , refl)
                 ≡ᶠ (λ x₁ x₂ xᵣ → (xᵣ , aᵣ x₁ x₂ xᵣ) , coeᶠ (hap5 Eᵣ x₁ x₂ xᵣ refl refl) refl))
           (Wω : coeSΩ {Xω = Xω} {Yω = ΣΩ (ΣΩ Xω ΩA) (λ x w q → PO (ΩA (fst x) (fst w)) q (aω (fst x) (fst w)) (snd w))}
                       W₂ (λ x w → (w , aω x w) , refl)
                 ≡ᶠ (λ x w → (w , aω x w) , coeᶠ (hapΩ Eω x w refl) refl))
         → coeSB {X𝔅 = X𝔅}
                 {Y𝔅 = ΣB (ΣB X𝔅 BA) (λ y∫ y₁ y₂ yᵣ yω y𝔅 q∫ q₁ q₂ qᵣ qω →
                                        PO5 (BA (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅)) q∫ q₁ q₂ qᵣ qω
                                            (a𝔅 (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅)) (snd y𝔅))}
                 W∫ W₁ W₂ Wᵣ Wω (λ x∫ x₁ x₂ xᵣ xω x𝔅 → (x𝔅 , a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) , refl)
           ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → (x𝔅 , a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) , coeᶠ (hapB E𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 refl refl refl refl refl) refl)
  reflVB a∫ a₁ a₂ aᵣ aω a𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Objects.  An ∫-object is a source object with a world (its label);
-- it is related to the Cayley side's objects o₁ ≡ o₂ and world ô over o₂ by
-- o∫ ≡ (o₂ , ô).

module Obj5 {Ob : Set} (W : Ob → Set) where

  ∫Ob : Set
  ∫Ob = Σ Ob W

  BO : ∫Ob → (o₁ o₂ : Ob) → o₁ ≡ o₂ → W o₂ → Set
  BO o∫ o₁ o₂ oᵣ ô = _≡_ {A = ∫Ob} o∫ (o₂ , ô)

  -- The shapes of the Πo clauses.
  module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

    ΠoRᶠ : {G₁ : Σ X₁ (λ _ → Ob) → Set} {G₂ : Σ X₂ (λ _ → Ob) → Set} → RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂
         → RelF Xᵣ (λ x → (o : Ob) → G₁ (x , o)) (λ x → (o : Ob) → G₂ (x , o))
    ΠoRᶠ RB x₁ x₂ xᵣ f₁ f₂ = (o₁ o₂ : Ob) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)

  module _ {X : Set} {Xω : X → Set} where

    ΠoΩᶠ : {G : Σ X (λ _ → Ob) → Set} → PredF (ΣΩ Xω (λ _ _ o → W o)) G → PredF Xω (λ x → (o : Ob) → G (x , o))
    ΠoΩᶠ ΩB x w f = (o : Ob) (ô : W o) → ΩB (x , o) (w , ô) (f o)

  module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} where

    ObB : B5 X∫ X₁ X₂ Xᵣ Xω → (o∫ : X∫ → ∫Ob) (o₁ : X₁ → Ob) (o₂ : X₂ → Ob) → ObR {Xᵣ = Xᵣ} o₁ o₂ → ObΩ W {Xω = Xω} o₂ → Set
    ObB X𝔅 o∫ o₁ o₂ oᵣ oω =
      (x∫ : X∫) (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) → X𝔅 x∫ x₁ x₂ xᵣ xω
      → BO (o∫ x∫) (o₁ x₁) (o₂ x₂) (oᵣ x₁ x₂ xᵣ) (oω x₂ xω)

    coeOB : {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {f∫ g∫ : X∫ → ∫Ob} {f₁ g₁ : X₁ → Ob} {f₂ g₂ : X₂ → Ob}
            {fᵣ : ObR {Xᵣ = Xᵣ} f₁ f₂} {gᵣ : ObR {Xᵣ = Xᵣ} g₁ g₂} {fω : ObΩ W {Xω = Xω} f₂} {gω : ObΩ W {Xω = Xω} g₂}
            (P∫ : f∫ ≡ᶠ g∫) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (Pᵣ : coeO P₁ P₂ fᵣ ≡ᶠ gᵣ) (Pω : coeOΩ W P₂ fω ≡ᶠ gω)
          → ObB X𝔅 f∫ f₁ f₂ fᵣ fω → ObB X𝔅 g∫ g₁ g₂ gᵣ gω
    coeOB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

    -- Object extension.
    ΣBo : B5 X∫ X₁ X₂ Xᵣ Xω
        → B5 (Σ X∫ (λ _ → ∫Ob)) (Σ X₁ (λ _ → Ob)) (Σ X₂ (λ _ → Ob)) (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣΩ Xω (λ _ _ o → W o))
    ΣBo X𝔅 y∫ y₁ y₂ yᵣ yω =
      Σ (X𝔅 (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω)) (λ _ → BO (snd y∫) (snd y₁) (snd y₂) (snd yᵣ) (snd yω))

    ΠoBᶠ : {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω}
           {G∫ : Σ X∫ (λ _ → ∫Ob) → Set} {G₁ : Σ X₁ (λ _ → Ob) → Set} {G₂ : Σ X₂ (λ _ → Ob) → Set}
           {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂} {ΩB : PredF (ΣΩ Xω (λ _ _ o → W o)) G₂}
         → RelB (ΣBo X𝔅) G∫ G₁ G₂ RB ΩB
         → RelB X𝔅 (λ x → (o : ∫Ob) → G∫ (x , o)) (λ x → (o : Ob) → G₁ (x , o)) (λ x → (o : Ob) → G₂ (x , o))
                (ΠoRᶠ RB) (ΠoΩᶠ ΩB)
    ΠoBᶠ BB x∫ x₁ x₂ xᵣ xω x𝔅 f∫ f₁ f₂ fᵣ fω =
      (o∫ : ∫Ob) (o₁ o₂ : Ob) (oᵣ : o₁ ≡ o₂) (ô : W o₂) (ob : BO o∫ o₁ o₂ oᵣ ô)
      → BB (x∫ , o∫) (x₁ , o₁) (x₂ , o₂) (xᵣ , oᵣ) (xω , ô) (x𝔅 , ob) (f∫ o∫) (f₁ o₁) (f₂ o₂) (fᵣ o₁ o₂ oᵣ) (fω o₂ ô)

  module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

    ΠoCB : {G∫ G∫' : Σ X∫ (λ _ → ∫Ob) → Set} {G₁ G₁' : Σ X₁ (λ _ → Ob) → Set} {G₂ G₂' : Σ X₂ (λ _ → Ob) → Set}
           (E∫ : G∫ ≡ᶠ G∫') (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
           {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂} {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁' G₂'}
           (Eᵣ : RB ≡ᶠ rx E₁ E₂ RB')
           {ΩB : PredF (ΣΩ Xω (λ _ _ o → W o)) G₂} {ΩB' : PredF (ΣΩ Xω (λ _ _ o → W o)) G₂'} (Eω : ΩB ≡ᶠ px E₂ ΩB')
           {BB : RelB (ΣBo X𝔅) G∫ G₁ G₂ RB ΩB} {BB' : RelB (ΣBo X𝔅) G∫' G₁' G₂' RB' ΩB'}
           (E𝔅 : BB ≡ᶠ rxB E∫ E₁ E₂ Eᵣ Eω BB')
           (Qᵣ : ΠoRᶠ RB ≡ᶠ rx (apᶠ (λ K x → (o : Ob) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) (ΠoRᶠ RB'))
           (Qω : ΠoΩᶠ ΩB ≡ᶠ px (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) (ΠoΩᶠ ΩB'))
         → ΠoBᶠ {X𝔅 = X𝔅} BB ≡ᶠ rxB (apᶠ (λ K x → (o : ∫Ob) → K (x , o)) E∫) (apᶠ (λ K x → (o : Ob) → K (x , o)) E₁)
                                    (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) Qᵣ Qω (ΠoBᶠ BB')
    ΠoCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    lamoCB : {G∫ : Σ X∫ (λ _ → ∫Ob) → Set} {G₁ : Σ X₁ (λ _ → Ob) → Set} {G₂ : Σ X₂ (λ _ → Ob) → Set}
             {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂} {ΩB : PredF (ΣΩ Xω (λ _ _ o → W o)) G₂}
             {BB : RelB (ΣBo X𝔅) G∫ G₁ G₂ RB ΩB}
             {t∫ t∫' : (xo : Σ X∫ (λ _ → ∫Ob)) → G∫ xo} {t₁ t₁' : (xo : Σ X₁ (λ _ → Ob)) → G₁ xo}
             {t₂ t₂' : (xo : Σ X₂ (λ _ → Ob)) → G₂ xo}
             (T∫ : t∫ ≡ᶠ t∫') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
             {tᵣ : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) RB t₁ t₂} {tᵣ' : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) RB t₁' t₂'}
             (Tᵣ : coeT {R = RB} T₁ T₂ tᵣ ≡ᶠ tᵣ')
             {tω : TmΩ (ΣΩ Xω (λ _ _ o → W o)) ΩB t₂} {tω' : TmΩ (ΣΩ Xω (λ _ _ o → W o)) ΩB t₂'}
             (Tω : coeTΩ {P = ΩB} T₂ tω ≡ᶠ tω')
             (Qᵣ : coeT {Xᵣ = Xᵣ} {R = ΠoRᶠ RB} (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₂)
                        (λ x₁ x₂ xᵣ o₁ o₂ p → tᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , p))
                   ≡ᶠ (λ x₁ x₂ xᵣ o₁ o₂ p → tᵣ' (x₁ , o₁) (x₂ , o₂) (xᵣ , p)))
             (Qω : coeTΩ {Xω = Xω} {P = ΠoΩᶠ ΩB} (apᶠ (λ f γ o → f (γ , o)) T₂) (λ x w o ô → tω (x , o) (w , ô))
                   ≡ᶠ (λ x w o ô → tω' (x , o) (w , ô)))
             {t𝔅 : TmB (ΣBo X𝔅) BB t∫ t₁ t₂ tᵣ tω} {t𝔅' : TmB (ΣBo X𝔅) BB t∫' t₁' t₂' tᵣ' tω'}
           → coeTB {R = BB} T∫ T₁ T₂ Tᵣ Tω t𝔅 ≡ᶠ t𝔅'
           → coeTB {X𝔅 = X𝔅} {R = ΠoBᶠ BB} (apᶠ (λ f γ o → f (γ , o)) T∫) (apᶠ (λ f γ o → f (γ , o)) T₁)
                   (apᶠ (λ f γ o → f (γ , o)) T₂) Qᵣ Qω
                   (λ x∫ x₁ x₂ xᵣ xω x𝔅 o∫ o₁ o₂ oᵣ ô ob → t𝔅 (x∫ , o∫) (x₁ , o₁) (x₂ , o₂) (xᵣ , oᵣ) (xω , ô) (x𝔅 , ob))
             ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 o∫ o₁ o₂ oᵣ ô ob → t𝔅' (x∫ , o∫) (x₁ , o₁) (x₂ , o₂) (xᵣ , oᵣ) (xω , ô) (x𝔅 , ob))
    lamoCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    unlamoCB : {G∫ : Σ X∫ (λ _ → ∫Ob) → Set} {G₁ : Σ X₁ (λ _ → Ob) → Set} {G₂ : Σ X₂ (λ _ → Ob) → Set}
               {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂} {ΩB : PredF (ΣΩ Xω (λ _ _ o → W o)) G₂}
               {BB : RelB (ΣBo X𝔅) G∫ G₁ G₂ RB ΩB}
               {t∫ t∫' : (x : X∫) (o : ∫Ob) → G∫ (x , o)} {t₁ t₁' : (x : X₁) (o : Ob) → G₁ (x , o)}
               {t₂ t₂' : (x : X₂) (o : Ob) → G₂ (x , o)}
               (T∫ : t∫ ≡ᶠ t∫') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
               {tᵣ : TmR Xᵣ (ΠoRᶠ RB) t₁ t₂} {tᵣ' : TmR Xᵣ (ΠoRᶠ RB) t₁' t₂'} (Tᵣ : coeT {R = ΠoRᶠ RB} T₁ T₂ tᵣ ≡ᶠ tᵣ')
               {tω : TmΩ Xω (ΠoΩᶠ ΩB) t₂} {tω' : TmΩ Xω (ΠoΩᶠ ΩB) t₂'} (Tω : coeTΩ {P = ΠoΩᶠ ΩB} T₂ tω ≡ᶠ tω')
               (Qᵣ : coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁)
                          (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                          (λ xo₁ xo₂ xoᵣ → tᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
                     ≡ᶠ (λ xo₁ xo₂ xoᵣ → tᵣ' (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)))
               (Qω : coeTΩ {Xω = ΣΩ Xω (λ _ _ o → W o)} {P = ΩB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                           (λ xo w → tω (fst xo) (fst w) (snd xo) (snd w))
                     ≡ᶠ (λ xo w → tω' (fst xo) (fst w) (snd xo) (snd w)))
               {t𝔅 : TmB X𝔅 (ΠoBᶠ BB) t∫ t₁ t₂ tᵣ tω} {t𝔅' : TmB X𝔅 (ΠoBᶠ BB) t∫' t₁' t₂' tᵣ' tω'}
             → coeTB {R = ΠoBᶠ BB} T∫ T₁ T₂ Tᵣ Tω t𝔅 ≡ᶠ t𝔅'
             → coeTB {X𝔅 = ΣBo X𝔅} {R = BB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T∫) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁)
                     (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂) Qᵣ Qω
                     (λ xo∫ xo₁ xo₂ xoᵣ xoω xo𝔅 → t𝔅 (fst xo∫) (fst xo₁) (fst xo₂) (fst xoᵣ) (fst xoω) (fst xo𝔅)
                                                       (snd xo∫) (snd xo₁) (snd xo₂) (snd xoᵣ) (snd xoω) (snd xo𝔅))
               ≡ᶠ (λ xo∫ xo₁ xo₂ xoᵣ xoω xo𝔅 → t𝔅' (fst xo∫) (fst xo₁) (fst xo₂) (fst xoᵣ) (fst xoω) (fst xo𝔅)
                                                         (snd xo∫) (snd xo₁) (snd xo₂) (snd xoᵣ) (snd xoω) (snd xo𝔅))
    unlamoCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    -- unlamo along a Πo conversion (unlamo-ΠoC): Q is the coercion along
    -- ΠoC e in each model.
    unlamoΠoCB : {G∫ G∫' : Σ X∫ (λ _ → ∫Ob) → Set} {G₁ G₁' : Σ X₁ (λ _ → Ob) → Set} {G₂ G₂' : Σ X₂ (λ _ → Ob) → Set}
                 (E∫ : G∫ ≡ᶠ G∫') (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
                 {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁' G₂'} {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂}
                 (Eᵣ : RB ≡ᶠ rx E₁ E₂ RB')
                 {ΩB' : PredF (ΣΩ Xω (λ _ _ o → W o)) G₂'} {ΩB : PredF (ΣΩ Xω (λ _ _ o → W o)) G₂} (Eω : ΩB ≡ᶠ px E₂ ΩB')
                 {BB' : RelB (ΣBo X𝔅) G∫' G₁' G₂' RB' ΩB'} {BB : RelB (ΣBo X𝔅) G∫ G₁ G₂ RB ΩB}
                 (E𝔅 : BB ≡ᶠ rxB E∫ E₁ E₂ Eᵣ Eω BB')
                 (Qᵣ : ΠoRᶠ RB ≡ᶠ rx (apᶠ (λ K x → (o : Ob) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) (ΠoRᶠ RB'))
                 (Qω : ΠoΩᶠ ΩB ≡ᶠ px (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) (ΠoΩᶠ ΩB'))
                 (Q𝔅 : ΠoBᶠ {X𝔅 = X𝔅} BB ≡ᶠ rxB (apᶠ (λ K x → (o : ∫Ob) → K (x , o)) E∫) (apᶠ (λ K x → (o : Ob) → K (x , o)) E₁)
                                                 (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) Qᵣ Qω (ΠoBᶠ BB'))
                 {s∫ : (x : X∫) (o : ∫Ob) → G∫ (x , o)} {s₁ : (x : X₁) (o : Ob) → G₁ (x , o)} {s₂ : (x : X₂) (o : Ob) → G₂ (x , o)}
                 {sᵣ : TmR Xᵣ (ΠoRᶠ RB) s₁ s₂} {sω : TmΩ Xω (ΠoΩᶠ ΩB) s₂} (s𝔅 : TmB X𝔅 (ΠoBᶠ BB) s∫ s₁ s₂ sᵣ sω)
                 (W∫ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : ∫Ob) → K (x , o)) E∫) (fst xo)) (s∫ (fst xo)) (snd xo))
                       ≡ᶠ (λ xo → coeᶠ (hap E∫ xo) (s∫ (fst xo) (snd xo))))
                 (W₁ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob) → K (x , o)) E₁) (fst xo)) (s₁ (fst xo)) (snd xo))
                       ≡ᶠ (λ xo → coeᶠ (hap E₁ xo) (s₁ (fst xo) (snd xo))))
                 (W₂ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) (fst xo)) (s₂ (fst xo)) (snd xo))
                       ≡ᶠ (λ xo → coeᶠ (hap E₂ xo) (s₂ (fst xo) (snd xo))))
                 (Wᵣ : coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB'} W₁ W₂
                            (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 Qᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (s₁ (fst xo₁)) (s₂ (fst xo₂)))
                                                  (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ)) (snd xo₁) (snd xo₂) (snd xoᵣ))
                       ≡ᶠ (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 Eᵣ xo₁ xo₂ xoᵣ (s₁ (fst xo₁) (snd xo₁)) (s₂ (fst xo₂) (snd xo₂)))
                                                (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))))
                 (Wω : coeTΩ {Xω = ΣΩ Xω (λ _ _ o → W o)} {P = ΩB'} W₂
                             (λ xo w → coeᶠ (hapΩ Qω (fst xo) (fst w) (s₂ (fst xo))) (sω (fst xo) (fst w)) (snd xo) (snd w))
                       ≡ᶠ (λ xo w → coeᶠ (hapΩ Eω xo w (s₂ (fst xo) (snd xo))) (sω (fst xo) (fst w) (snd xo) (snd w))))
               → coeTB {X𝔅 = ΣBo X𝔅} {R = BB'} W∫ W₁ W₂ Wᵣ Wω
                       (λ xo∫ xo₁ xo₂ xoᵣ xoω xo𝔅 →
                          coeᶠ (hapB Q𝔅 (fst xo∫) (fst xo₁) (fst xo₂) (fst xoᵣ) (fst xoω) (fst xo𝔅)
                                     (s∫ (fst xo∫)) (s₁ (fst xo₁)) (s₂ (fst xo₂)) (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ)) (sω (fst xo₂) (fst xoω)))
                               (s𝔅 (fst xo∫) (fst xo₁) (fst xo₂) (fst xoᵣ) (fst xoω) (fst xo𝔅))
                               (snd xo∫) (snd xo₁) (snd xo₂) (snd xoᵣ) (snd xoω) (snd xo𝔅))
                 ≡ᶠ (λ xo∫ xo₁ xo₂ xoᵣ xoω xo𝔅 →
                       coeᶠ (hapB E𝔅 xo∫ xo₁ xo₂ xoᵣ xoω xo𝔅 (s∫ (fst xo∫) (snd xo∫)) (s₁ (fst xo₁) (snd xo₁)) (s₂ (fst xo₂) (snd xo₂))
                                  (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)) (sω (fst xo₂) (fst xoω) (snd xo₂) (snd xoω)))
                            (s𝔅 (fst xo∫) (fst xo₁) (fst xo₂) (fst xoᵣ) (fst xoω) (fst xo𝔅)
                                (snd xo∫) (snd xo₁) (snd xo₂) (snd xoᵣ) (snd xoω) (snd xo𝔅)))
    unlamoΠoCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ s𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Objects along a substitution (Y: the domain Δ, X: the codomain Γ).
  module _ {Y∫ Y₁ Y₂ X∫ X₁ X₂ : Set} {Yᵣ : Y₁ → Y₂ → Set} {Yω : Y₂ → Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set}
           {Y𝔅 : B5 Y∫ Y₁ Y₂ Yᵣ Yω} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

    oApB : (t∫ : Y∫ → X∫) (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂) (tω : SubΩ Yω Xω t₂)
           (t𝔅 : SubB Y𝔅 X𝔅 t∫ t₁ t₂ tᵣ tω)
           {f∫ g∫ : X∫ → ∫Ob} {f₁ g₁ : X₁ → Ob} {f₂ g₂ : X₂ → Ob} (p∫ : f∫ ≡ᶠ g∫) (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
           {uᵣ : ObR {Xᵣ = Xᵣ} f₁ f₂} {vᵣ : ObR {Xᵣ = Xᵣ} g₁ g₂} (pᵣ : coeO p₁ p₂ uᵣ ≡ᶠ vᵣ)
           (qᵣ : coeO {Xᵣ = Yᵣ} (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₂ y)) p₂) (λ y₁ y₂ yᵣ → uᵣ (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ))
                 ≡ᶠ (λ y₁ y₂ yᵣ → vᵣ (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)))
           {uω : ObΩ W {Xω = Xω} f₂} {vω : ObΩ W {Xω = Xω} g₂} (pω : coeOΩ W p₂ uω ≡ᶠ vω)
           (qω : coeOΩ W {Xω = Yω} (apᶠ (λ f y → f (t₂ y)) p₂) (λ y z → uω (t₂ y) (tω y z)) ≡ᶠ (λ y z → vω (t₂ y) (tω y z)))
           {u𝔅 : ObB X𝔅 f∫ f₁ f₂ uᵣ uω} {v𝔅 : ObB X𝔅 g∫ g₁ g₂ vᵣ vω}
         → coeOB {X𝔅 = X𝔅} p∫ p₁ p₂ pᵣ pω u𝔅 ≡ᶠ v𝔅
         → coeOB {X𝔅 = Y𝔅} (apᶠ (λ f y → f (t∫ y)) p∫) (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₂ y)) p₂) qᵣ qω
                 (λ y∫ y₁ y₂ yᵣ yω y𝔅 → u𝔅 (t∫ y∫) (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ) (tω y₂ yω) (t𝔅 y∫ y₁ y₂ yᵣ yω y𝔅))
           ≡ᶠ (λ y∫ y₁ y₂ yᵣ yω y𝔅 → v𝔅 (t∫ y∫) (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ) (tω y₂ yω) (t𝔅 y∫ y₁ y₂ yᵣ yω y𝔅))
    oApB t∫ t₁ t₂ tᵣ tω t𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    oTrB : (t∫ : Y∫ → X∫) (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂) (tω : SubΩ Yω Xω t₂)
           (t𝔅 : SubB Y𝔅 X𝔅 t∫ t₁ t₂ tᵣ tω)
           {f∫ g∫ : X∫ → ∫Ob} {f₁ g₁ : X₁ → Ob} {f₂ g₂ : X₂ → Ob} (p∫ : f∫ ≡ᶠ g∫) (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
           {h∫ : Y∫ → ∫Ob} {h₁ : Y₁ → Ob} {h₂ : Y₂ → Ob}
           (q∫ : (λ y → g∫ (t∫ y)) ≡ᶠ h∫) (q₁ : (λ y → g₁ (t₁ y)) ≡ᶠ h₁) (q₂ : (λ y → g₂ (t₂ y)) ≡ᶠ h₂)
           {uᵣ : ObR {Xᵣ = Xᵣ} f₁ f₂} {vᵣ : ObR {Xᵣ = Xᵣ} g₁ g₂} {wᵣ : ObR {Xᵣ = Yᵣ} h₁ h₂}
           (pᵣ : coeO p₁ p₂ uᵣ ≡ᶠ vᵣ) (qᵣ : coeO q₁ q₂ (λ y₁ y₂ yᵣ → vᵣ (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ wᵣ)
           (rᵣ : coeO (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁) (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂)
                      (λ y₁ y₂ yᵣ → uᵣ (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ wᵣ)
           {uω : ObΩ W {Xω = Xω} f₂} {vω : ObΩ W {Xω = Xω} g₂} {wω : ObΩ W {Xω = Yω} h₂}
           (pω : coeOΩ W p₂ uω ≡ᶠ vω) (qω : coeOΩ W q₂ (λ y z → vω (t₂ y) (tω y z)) ≡ᶠ wω)
           (rω : coeOΩ W (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂) (λ y z → uω (t₂ y) (tω y z)) ≡ᶠ wω)
           {u𝔅 : ObB X𝔅 f∫ f₁ f₂ uᵣ uω} {v𝔅 : ObB X𝔅 g∫ g₁ g₂ vᵣ vω} {w𝔅 : ObB Y𝔅 h∫ h₁ h₂ wᵣ wω}
         → coeOB {X𝔅 = X𝔅} p∫ p₁ p₂ pᵣ pω u𝔅 ≡ᶠ v𝔅
         → coeOB {X𝔅 = Y𝔅} q∫ q₁ q₂ qᵣ qω (λ y∫ y₁ y₂ yᵣ yω y𝔅 → v𝔅 (t∫ y∫) (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ) (tω y₂ yω) (t𝔅 y∫ y₁ y₂ yᵣ yω y𝔅)) ≡ᶠ w𝔅
         → coeOB {X𝔅 = Y𝔅} (trᶠ (apᶠ (λ f y → f (t∫ y)) p∫) q∫) (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁)
                 (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂) rᵣ rω
                 (λ y∫ y₁ y₂ yᵣ yω y𝔅 → u𝔅 (t∫ y∫) (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ) (tω y₂ yω) (t𝔅 y∫ y₁ y₂ yᵣ yω y𝔅)) ≡ᶠ w𝔅
    oTrB t∫ t₁ t₂ tᵣ tω t𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Object extensions of substitutions.
  module _ {X∫ X₁ X₂ Y∫ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Yω : Y₂ → Set}
           {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} {Y𝔅 : B5 Y∫ Y₁ Y₂ Yᵣ Yω} where

    ,oCB : {f∫ g∫ : X∫ → Y∫} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P∫ : f∫ ≡ᶠ g∫) (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
           {σᵣ : SubR Xᵣ Yᵣ f₁ f₂} {τᵣ : SubR Xᵣ Yᵣ g₁ g₂} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᵣ ≡ᶠ τᵣ)
           {σω : SubΩ Xω Yω f₂} {τω : SubΩ Xω Yω g₂} (Pω : coeSΩ {Xω = Xω} {Yω = Yω} P₂ σω ≡ᶠ τω)
           {σ𝔅 : SubB X𝔅 Y𝔅 f∫ f₁ f₂ σᵣ σω} {τ𝔅 : SubB X𝔅 Y𝔅 g∫ g₁ g₂ τᵣ τω}
           (P𝔅 : coeSB {X𝔅 = X𝔅} {Y𝔅 = Y𝔅} P∫ P₁ P₂ Pᵣ Pω σ𝔅 ≡ᶠ τ𝔅)
           {a∫ : X∫ → ∫Ob} {a₁ : X₁ → Ob} {a₂ : X₂ → Ob} (aᵣ : ObR {Xᵣ = Xᵣ} a₁ a₂) (aω : ObΩ W {Xω = Xω} a₂)
           (a𝔅 : ObB X𝔅 a∫ a₁ a₂ aᵣ aω)
           (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₂ γ) P₂)
                      (λ x₁ x₂ xᵣ → σᵣ x₁ x₂ xᵣ , aᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → τᵣ x₁ x₂ xᵣ , aᵣ x₁ x₂ xᵣ))
           (Qω : coeSΩ {Xω = Xω} {Yω = ΣΩ Yω (λ _ _ o → W o)} (apᶠ (λ f γ → f γ , a₂ γ) P₂)
                       (λ x w → σω x w , aω x w) ≡ᶠ (λ x w → τω x w , aω x w))
         → coeSB {X𝔅 = X𝔅} {Y𝔅 = ΣBo Y𝔅} (apᶠ (λ f γ → f γ , a∫ γ) P∫) (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₂ γ) P₂)
                 Qᵣ Qω (λ x∫ x₁ x₂ xᵣ xω x𝔅 → σ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 , a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
           ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → τ𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 , a𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
    ,oCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ aᵣ aω a𝔅 reflᶠ reflᶠ = reflᶠ

    ,o∘B : {u∫ v∫ : X∫ → ∫Ob} {u₁ v₁ : X₁ → Ob} {u₂ v₂ : X₂ → Ob}
           (h∫ : X∫ → Y∫) (h₁ : X₁ → Y₁) (h₂ : X₂ → Y₂) (hᵣ : SubR Xᵣ Yᵣ h₁ h₂) (hω : SubΩ Xω Yω h₂)
           (h𝔅 : SubB X𝔅 Y𝔅 h∫ h₁ h₂ hᵣ hω)
           (p∫ : u∫ ≡ᶠ v∫) (p₁ : u₁ ≡ᶠ v₁) (p₂ : u₂ ≡ᶠ v₂)
           {uᵣ : ObR {Xᵣ = Xᵣ} u₁ u₂} {vᵣ : ObR {Xᵣ = Xᵣ} v₁ v₂} (pᵣ : coeO p₁ p₂ uᵣ ≡ᶠ vᵣ)
           {uω : ObΩ W {Xω = Xω} u₂} {vω : ObΩ W {Xω = Xω} v₂} (pω : coeOΩ W p₂ uω ≡ᶠ vω)
           (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₂ γ , f γ) p₂)
                      (λ x₁ x₂ xᵣ → hᵣ x₁ x₂ xᵣ , uᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → hᵣ x₁ x₂ xᵣ , vᵣ x₁ x₂ xᵣ))
           (Qω : coeSΩ {Xω = Xω} {Yω = ΣΩ Yω (λ _ _ o → W o)} (apᶠ (λ f γ → h₂ γ , f γ) p₂)
                       (λ x w → hω x w , uω x w) ≡ᶠ (λ x w → hω x w , vω x w))
           {u𝔅 : ObB X𝔅 u∫ u₁ u₂ uᵣ uω} {v𝔅 : ObB X𝔅 v∫ v₁ v₂ vᵣ vω}
         → coeOB {X𝔅 = X𝔅} p∫ p₁ p₂ pᵣ pω u𝔅 ≡ᶠ v𝔅
         → coeSB {X𝔅 = X𝔅} {Y𝔅 = ΣBo Y𝔅} (apᶠ (λ f γ → h∫ γ , f γ) p∫) (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₂ γ , f γ) p₂)
                 Qᵣ Qω (λ x∫ x₁ x₂ xᵣ xω x𝔅 → h𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 , u𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
           ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → h𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 , v𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
    ,o∘B h∫ h₁ h₂ hᵣ hω h𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- unlam along a Π conversion (unlam-ΠC): SD and SD' are the coercions of
-- the bound variable along d and sym≈ d (at wk), E' the conversion e',
-- Q the coercion along ΠC d e, in each model.

module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

  unlamΠCB : {F∫ F∫' : X∫ → Set} {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set}
             (D∫ : F∫ ≡ᶠ F∫') (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂')
             {RA' : RelF Xᵣ F₁' F₂'} {RA : RelF Xᵣ F₁ F₂} (Dᵣ : RA ≡ᶠ rx D₁ D₂ RA')
             {ΩA' : PredF Xω F₂'} {ΩA : PredF Xω F₂} (Dω : ΩA ≡ᶠ px D₂ ΩA')
             {BA' : RelB X𝔅 F∫' F₁' F₂' RA' ΩA'} {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} (D𝔅 : BA ≡ᶠ rxB D∫ D₁ D₂ Dᵣ Dω BA')
             (SDᵣ : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))}
                         (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))
                         (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))))
             (SDω : _≡ᶠ_ {A = PredF (ΣΩ Xω ΩA) (λ y → F₂ (fst y))}
                         (λ y w → ΩA (fst y) (fst w)) (px (apᶠ (λ K ya → K (fst ya)) D₂) (λ y w → ΩA' (fst y) (fst w))))
             (SD𝔅 : _≡ᶠ_ {A = RelB (ΣB X𝔅 BA) (λ y → F∫ (fst y)) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))
                                   (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ)) (λ y w → ΩA (fst y) (fst w))}
                         (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅))
                         (rxB (apᶠ (λ K ya → K (fst ya)) D∫) (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) SDᵣ SDω
                              (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA' (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅))))
             (SD'ᵣ : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA') (λ y → F₁' (fst y)) (λ y → F₂' (fst y))}
                          (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))
                          (rx (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂))
                              (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))))
             (SD'ω : _≡ᶠ_ {A = PredF (ΣΩ Xω ΩA') (λ y → F₂' (fst y))}
                          (λ y w → ΩA' (fst y) (fst w)) (px (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) (λ y w → ΩA (fst y) (fst w))))
             (SD'𝔅 : _≡ᶠ_ {A = RelB (ΣB X𝔅 BA') (λ y → F∫' (fst y)) (λ y → F₁' (fst y)) (λ y → F₂' (fst y))
                                    (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ)) (λ y w → ΩA' (fst y) (fst w))}
                          (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA' (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅))
                          (rxB (apᶠ (λ K ya → K (fst ya)) (symᶠ D∫)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁))
                               (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) SD'ᵣ SD'ω
                               (λ y∫ y₁ y₂ yᵣ yω y𝔅 → BA (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅))))
             {G∫' : Σ X∫ F∫' → Set} {G₁' : Σ X₁ F₁' → Set} {G₂' : Σ X₂ F₂' → Set}
             {G∫ : Σ X∫ F∫ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
             (E∫ : G∫ ≡ᶠ (λ xa → G∫' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D∫) xa) (snd xa))))
             (E₁ : G₁ ≡ᶠ (λ xa → G₁' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))))
             (E₂ : G₂ ≡ᶠ (λ xa → G₂' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))))
             {RB' : RelF (ΣR Xᵣ RA') G₁' G₂'} {RB : RelF (ΣR Xᵣ RA) G₁ G₂}
             (Eᵣ : RB ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA} E₁ E₂ (λ xa₁ xa₂ xaᵣ → RB' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                                                      (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                                                      (fst xaᵣ , coeᶠ (hap5 SDᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))))
             {ΩB' : PredF (ΣΩ Xω ΩA') G₂'} {ΩB : PredF (ΣΩ Xω ΩA) G₂}
             (Eω : ΩB ≡ᶠ px {Xω = ΣΩ Xω ΩA} E₂ (λ xa w → ΩB' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))
                                                              (fst w , coeᶠ (hapΩ SDω xa w (snd xa)) (snd w))))
             {BB' : RelB (ΣB X𝔅 BA') G∫' G₁' G₂' RB' ΩB'} {BB : RelB (ΣB X𝔅 BA) G∫ G₁ G₂ RB ΩB}
             (E𝔅 : BB ≡ᶠ rxB {X𝔅 = ΣB X𝔅 BA} E∫ E₁ E₂ Eᵣ Eω
                             (λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 →
                                BB' (fst xa∫ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D∫) xa∫) (snd xa∫))
                                    (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                    (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                    (fst xaᵣ , coeᶠ (hap5 SDᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))
                                    (fst xaω , coeᶠ (hapΩ SDω xa₂ xaω (snd xa₂)) (snd xaω))
                                    (fst xa𝔅 , coeᶠ (hapB SD𝔅 xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 (snd xa∫) (snd xa₁) (snd xa₂) (snd xaᵣ) (snd xaω))
                                                    (snd xa𝔅))))
             (E'∫ : (λ xa → G∫ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D∫)) xa) (snd xa))) ≡ᶠ G∫')
             (E'₁ : (λ xa → G₁ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa) (snd xa))) ≡ᶠ G₁')
             (E'₂ : (λ xa → G₂ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa))) ≡ᶠ G₂')
             (E'ᵣ : (λ xa₁ xa₂ xaᵣ → RB (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                                        (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                                        (fst xaᵣ , coeᶠ (hap5 SD'ᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ)))
                    ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA'} E'₁ E'₂ RB')
             (E'ω : (λ xa w → ΩB (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa))
                                 (fst w , coeᶠ (hapΩ SD'ω xa w (snd xa)) (snd w)))
                    ≡ᶠ px {Xω = ΣΩ Xω ΩA'} E'₂ ΩB')
             (E'𝔅 : (λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 →
                        BB (fst xa∫ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D∫)) xa∫) (snd xa∫))
                           (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                           (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                           (fst xaᵣ , coeᶠ (hap5 SD'ᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))
                           (fst xaω , coeᶠ (hapΩ SD'ω xa₂ xaω (snd xa₂)) (snd xaω))
                           (fst xa𝔅 , coeᶠ (hapB SD'𝔅 xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 (snd xa∫) (snd xa₁) (snd xa₂) (snd xaᵣ) (snd xaω))
                                           (snd xa𝔅)))
                    ≡ᶠ rxB {X𝔅 = ΣB X𝔅 BA'} E'∫ E'₁ E'₂ E'ᵣ E'ω BB')
             (Q∫ : (λ x → (a : F∫ x) → G∫ (x , a)) ≡ᶠ (λ x → (a : F∫' x) → G∫' (x , a)))
             (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
             (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
             (Qᵣ : ΠRᶠ RA RB ≡ᶠ rx Q₁ Q₂ (ΠRᶠ RA' RB'))
             (Qω : ΠΩᶠ ΩA ΩB ≡ᶠ px Q₂ (ΠΩᶠ ΩA' ΩB'))
             (Q𝔅 : ΠBᶠ {X𝔅 = X𝔅} BA BB ≡ᶠ rxB Q∫ Q₁ Q₂ Qᵣ Qω (ΠBᶠ BA' BB'))
             {s∫ : (x : X∫) (a : F∫ x) → G∫ (x , a)} {s₁ : (x : X₁) (a : F₁ x) → G₁ (x , a)} {s₂ : (x : X₂) (a : F₂ x) → G₂ (x , a)}
             {sᵣ : TmR Xᵣ (ΠRᶠ RA RB) s₁ s₂} {sω : TmΩ Xω (ΠΩᶠ ΩA ΩB) s₂} (s𝔅 : TmB X𝔅 (ΠBᶠ BA BB) s∫ s₁ s₂ sᵣ sω)
             (W∫ : (λ xa → coeᶠ (hap Q∫ (fst xa)) (s∫ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'∫ xa) (s∫ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D∫)) xa) (snd xa)))))
             (W₁ : (λ xa → coeᶠ (hap Q₁ (fst xa)) (s₁ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'₁ xa) (s₁ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa) (snd xa)))))
             (W₂ : (λ xa → coeᶠ (hap Q₂ (fst xa)) (s₂ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'₂ xa) (s₂ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa)))))
             (Wᵣ : coeT {Xᵣ = ΣR Xᵣ RA'} {R = RB'} W₁ W₂
                        (λ xa₁ xa₂ xaᵣ → coeᶠ (hap5 Qᵣ (fst xa₁) (fst xa₂) (fst xaᵣ) (s₁ (fst xa₁)) (s₂ (fst xa₂)))
                                              (sᵣ (fst xa₁) (fst xa₂) (fst xaᵣ)) (snd xa₁) (snd xa₂) (snd xaᵣ))
                   ≡ᶠ (λ xa₁ xa₂ xaᵣ → coeᶠ (hap5 E'ᵣ xa₁ xa₂ xaᵣ
                                                  (s₁ (fst xa₁) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁)))
                                                  (s₂ (fst xa₂) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))))
                                            (sᵣ (fst xa₁) (fst xa₂) (fst xaᵣ)
                                                (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                                                (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                                                (coeᶠ (hap5 SD'ᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ)))))
             (Wω : coeTΩ {Xω = ΣΩ Xω ΩA'} {P = ΩB'} W₂
                         (λ xa w → coeᶠ (hapΩ Qω (fst xa) (fst w) (s₂ (fst xa))) (sω (fst xa) (fst w)) (snd xa) (snd w))
                   ≡ᶠ (λ xa w → coeᶠ (hapΩ E'ω xa w (s₂ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa))))
                                     (sω (fst xa) (fst w) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa))
                                         (coeᶠ (hapΩ SD'ω xa w (snd xa)) (snd w)))))
           → coeTB {X𝔅 = ΣB X𝔅 BA'} {R = BB'} W∫ W₁ W₂ Wᵣ Wω
                   (λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 →
                      coeᶠ (hapB Q𝔅 (fst xa∫) (fst xa₁) (fst xa₂) (fst xaᵣ) (fst xaω) (fst xa𝔅)
                                 (s∫ (fst xa∫)) (s₁ (fst xa₁)) (s₂ (fst xa₂)) (sᵣ (fst xa₁) (fst xa₂) (fst xaᵣ)) (sω (fst xa₂) (fst xaω)))
                           (s𝔅 (fst xa∫) (fst xa₁) (fst xa₂) (fst xaᵣ) (fst xaω) (fst xa𝔅))
                           (snd xa∫) (snd xa₁) (snd xa₂) (snd xaᵣ) (snd xaω) (snd xa𝔅))
             ≡ᶠ (λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 →
                   coeᶠ (hapB E'𝔅 xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅
                              (s∫ (fst xa∫) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D∫)) xa∫) (snd xa∫)))
                              (s₁ (fst xa₁) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁)))
                              (s₂ (fst xa₂) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂)))
                              (sᵣ (fst xa₁) (fst xa₂) (fst xaᵣ)
                                  (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                                  (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                                  (coeᶠ (hap5 SD'ᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ)))
                              (sω (fst xa₂) (fst xaω) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                                  (coeᶠ (hapΩ SD'ω xa₂ xaω (snd xa₂)) (snd xaω))))
                        (s𝔅 (fst xa∫) (fst xa₁) (fst xa₂) (fst xaᵣ) (fst xaω) (fst xa𝔅)
                            (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D∫)) xa∫) (snd xa∫))
                            (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                            (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                            (coeᶠ (hap5 SD'ᵣ xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))
                            (coeᶠ (hapΩ SD'ω xa₂ xaω (snd xa₂)) (snd xaω))
                            (coeᶠ (hapB SD'𝔅 xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 (snd xa∫) (snd xa₁) (snd xa₂) (snd xaᵣ) (snd xaω)) (snd xa𝔅))))
  unlamΠCB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
           reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ s𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
