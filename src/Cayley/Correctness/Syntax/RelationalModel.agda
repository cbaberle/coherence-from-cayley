{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The relational model of the outer language: along a map of graphs with a
-- functoriality witness, every type becomes a relation between its two
-- interpretations, and every term preserves it.
--
-- This is the relational translation of the paper.  Its values at the cell
-- types are the relational cells, such as the hexagon and the
-- multiplihedron.
--
-- For two graphs H and K over the same objects, with compositions m and n,
-- an identity-on-objects map F and a functoriality witness φ, every context,
-- type, object, substitution and term of Syntax.Base gets a relational
-- interpretation over its two interpretations (Interp H m, Interp K n):
--
--   ⟦ Γ ⟧Cᴿ γ₁ γ₂       relational points over two points;
--   ⟦ A ⟧Tᴿ γᵣ a₁ a₂    a relation between the two values of a type;
--   ⟦ x ⟧oᴿ γᵣ          a path between the two values of an object;
--   ⟦ σ ⟧Sᴿ, ⟦ t ⟧tᴿ     relational points, related values;
--   ⟦ e ⟧≈ᴿ, ⟦ e ⟧≈sᴿ, ⟦ e ⟧≈tᴿ   the conversions, over Interp's, as
--                       outer equalities of whole interpretations.
--
-- Clauses: hom relates u and u' by F u ≡ u' (at refl object paths); Id and
-- IdV are paths over a pair of paths; Π and Πo send related arguments
-- (objects: paths) to related results; s · t is φ pasted with the two
-- relations by ap₂ n; Jc is J on the two paths and the path over.
-- The signature's cells are context variables, so a relational point of
-- a signature context is relational data (ρ₃, …, ρ_k), and the
-- relational cell types are the relational interpretations of the cells.
--
-- Every conversion rule that Interp interprets by reflᶠ is interpreted by
-- reflᶠ here too; the others by generic lemmas over outer equalities,
-- matched on reflᶠ (outer K), with Interp's own equalities taken as
-- arguments and matched last.  IdC and ,C are lazy (lazyᶠ), as in Interp:
-- their generic lemmas match the relational interpretations of their
-- subderivations before Interp's lazy ones, so without the wrapper a
-- relational coercion along a closed IdC conversion is evaluated in full
-- wherever it is compared.
------------------------------------------------------------------------

module Cayley.Correctness.Syntax.RelationalModel where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base

------------------------------------------------------------------------
-- Generic notions.

-- Composition of paths and ap₂ are the development's own (Foundations.Prelude,
-- Level2.Base), so that the relational cells are the hand-written ones
-- (Hex', J₄) by computation.
open import Cayley.Foundations.Prelude using (_∙_)
import Cayley.LowLevels.Level2.Base

-- Paths over a pair of paths, in a relation.
PathOver2 : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ b₁ : A₁} {a₂ b₂ : A₂}
          → a₁ ≡ b₁ → a₂ ≡ b₂ → R a₁ a₂ → R b₁ b₂ → Set
PathOver2 R refl refl r s = r ≡ s

-- The Σ of a relation of points and a relation of values over it.
ΣR : {X₁ X₂ : Set} (Xᵣ : X₁ → X₂ → Set) {F₁ : X₁ → Set} {F₂ : X₂ → Set}
   → ((x₁ : X₁) (x₂ : X₂) → Xᵣ x₁ x₂ → F₁ x₁ → F₂ x₂ → Set)
   → Σ X₁ F₁ → Σ X₂ F₂ → Set
ΣR Xᵣ R x₁ x₂ = Σ (Xᵣ (fst x₁) (fst x₂)) (λ xᵣ → R (fst x₁) (fst x₂) xᵣ (snd x₁) (snd x₂))

-- Relational families of values over a relation of points, and their
-- reindexing along outer equalities of the two families.
RelF : {X₁ X₂ : Set} → (X₁ → X₂ → Set) → (X₁ → Set) → (X₂ → Set) → Set₁
RelF {X₁} {X₂} Xᵣ F₁ F₂ = (x₁ : X₁) (x₂ : X₂) → Xᵣ x₁ x₂ → F₁ x₁ → F₂ x₂ → Set

rx : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
   → F₁ ≡ᶠ G₁ → F₂ ≡ᶠ G₂ → RelF Xᵣ G₁ G₂ → RelF Xᵣ F₁ F₂
rx p₁ p₂ R x₁ x₂ xᵣ a₁ a₂ = R x₁ x₂ xᵣ (coeᶠ (hap p₁ x₁) a₁) (coeᶠ (hap p₂ x₂) a₂)

hap5 : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {R R' : RelF Xᵣ F₁ F₂}
     → R ≡ᶠ R' → (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (a₁ : F₁ x₁) (a₂ : F₂ x₂) → R x₁ x₂ xᵣ a₁ a₂ ≡ᶠ R' x₁ x₂ xᵣ a₁ a₂
hap5 reflᶠ x₁ x₂ xᵣ a₁ a₂ = reflᶠ

-- Relational maps of points, and their transport along outer equalities
-- of the two maps.
SubR : {X₁ X₂ Y₁ Y₂ : Set} (Xᵣ : X₁ → X₂ → Set) (Yᵣ : Y₁ → Y₂ → Set) → (X₁ → Y₁) → (X₂ → Y₂) → Set
SubR {X₁} {X₂} Xᵣ Yᵣ f₁ f₂ = (x₁ : X₁) (x₂ : X₂) → Xᵣ x₁ x₂ → Yᵣ (f₁ x₁) (f₂ x₂)

coeS : {X₁ X₂ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
     → f₁ ≡ᶠ g₁ → f₂ ≡ᶠ g₂ → SubR Xᵣ Yᵣ f₁ f₂ → SubR Xᵣ Yᵣ g₁ g₂
coeS reflᶠ reflᶠ h = h

-- Related values of a relational family, and their transport along outer
-- equalities of the two values.
TmR : {X₁ X₂ : Set} (Xᵣ : X₁ → X₂ → Set) {F₁ : X₁ → Set} {F₂ : X₂ → Set} → RelF Xᵣ F₁ F₂
    → ((x : X₁) → F₁ x) → ((x : X₂) → F₂ x) → Set
TmR {X₁} {X₂} Xᵣ R s₁ s₂ = (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) → R x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)

coeT : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {R : RelF Xᵣ F₁ F₂}
       {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
     → s₁ ≡ᶠ t₁ → s₂ ≡ᶠ t₂ → TmR Xᵣ R s₁ s₂ → TmR Xᵣ R t₁ t₂
coeT reflᶠ reflᶠ h = h

-- J for a relation: on the two paths and the path over.
JR : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ : A₁} {a₂ : A₂} (aᵣ : R a₁ a₂)
     (C₁ : (y : A₁) → a₁ ≡ y → Set) (C₂ : (y : A₂) → a₂ ≡ y → Set)
     (Cᵣ : (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂)
         → PathOver2 R q₁ q₂ aᵣ yᵣ → C₁ y₁ q₁ → C₂ y₂ q₂ → Set)
     {d₁ : C₁ a₁ refl} {d₂ : C₂ a₂ refl} (dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂)
     {y₁ : A₁} {y₂ : A₂} {yᵣ : R y₁ y₂} (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
   → Cᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ (Jstd C₁ d₁ q₁) (Jstd C₂ d₂ q₂)
JR R aᵣ C₁ C₂ Cᵣ dᵣ refl refl refl = dᵣ

------------------------------------------------------------------------
-- Generic lemmas for the conversions: each matches its outer equalities
-- on reflᶠ (outer K), Interp's own equalities last.

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  symR : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂)
         {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂}
       → RA ≡ᶠ rx p₁ p₂ RB → RB ≡ᶠ rx (symᶠ p₁) (symᶠ p₂) RA
  symR reflᶠ reflᶠ reflᶠ = reflᶠ

  trR : {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set} (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (q₁ : G₁ ≡ᶠ L₁) (q₂ : G₂ ≡ᶠ L₂)
        {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} {RC : RelF Xᵣ L₁ L₂}
      → RA ≡ᶠ rx p₁ p₂ RB → RB ≡ᶠ rx q₁ q₂ RC → RA ≡ᶠ rx (trᶠ p₁ q₁) (trᶠ p₂ q₂) RC
  trR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Families of related objects, and their transport.
  ObR : {O : Set} → (X₁ → O) → (X₂ → O) → Set
  ObR f₁ f₂ = (x₁ : X₁) (x₂ : X₂) → Xᵣ x₁ x₂ → f₁ x₁ ≡ f₂ x₂

  coeO : {O : Set} {f₁ g₁ : X₁ → O} {f₂ g₂ : X₂ → O} → f₁ ≡ᶠ g₁ → f₂ ≡ᶠ g₂ → ObR f₁ f₂ → ObR g₁ g₂
  coeO reflᶠ reflᶠ h = h

  IdCR : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
         {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
         {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x} {s₁' t₁' : (x : X₁) → G₁ x} {s₂' t₂' : (x : X₂) → G₂ x}
         {sᴿ : TmR Xᵣ RA s₁ s₂} {tᴿ : TmR Xᵣ RA t₁ t₂} {s'ᴿ : TmR Xᵣ RB s₁' s₂'} {t'ᴿ : TmR Xᵣ RB t₁' t₂'}
         (S₁ : (λ x → coeᶠ (hap P₁ x) (s₁ x)) ≡ᶠ s₁') (S₂ : (λ x → coeᶠ (hap P₂ x) (s₂ x)) ≡ᶠ s₂')
         (Sᵣ : coeT {R = RB} S₁ S₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᴿ x₁ x₂ xᵣ)) ≡ᶠ s'ᴿ)
         (T₁ : (λ x → coeᶠ (hap P₁ x) (t₁ x)) ≡ᶠ t₁') (T₂ : (λ x → coeᶠ (hap P₂ x) (t₂ x)) ≡ᶠ t₂')
         (Tᵣ : coeT {R = RB} T₁ T₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ)) ≡ᶠ t'ᴿ)
         (L₁ : (λ x → s₁ x ≡ t₁ x) ≡ᶠ (λ x → s₁' x ≡ t₁' x)) (L₂ : (λ x → s₂ x ≡ t₂ x) ≡ᶠ (λ x → s₂' x ≡ t₂' x))
       → _≡ᶠ_ {A = RelF Xᵣ (λ x → s₁ x ≡ t₁ x) (λ x → s₂ x ≡ t₂ x)}
              (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RA x₁ x₂ xᵣ) p₁ p₂ (sᴿ x₁ x₂ xᵣ) (tᴿ x₁ x₂ xᵣ))
              (rx L₁ L₂ (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (s'ᴿ x₁ x₂ xᵣ) (t'ᴿ x₁ x₂ xᵣ)))
  IdCR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ΠoCR : {O : Set} {G₁ G₁' : Σ X₁ (λ _ → O) → Set} {G₂ G₂' : Σ X₂ (λ _ → O) → Set} (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
         {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂} {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁' G₂'}
       → RB ≡ᶠ rx E₁ E₂ RB'
       → _≡ᶠ_ {A = RelF Xᵣ (λ x → (o : O) → G₁ (x , o)) (λ x → (o : O) → G₂ (x , o))}
              (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂))
              (rx (apᶠ (λ K x → (o : O) → K (x , o)) E₁) (apᶠ (λ K x → (o : O) → K (x , o)) E₂)
                  (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB' (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)))
  ΠoCR reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {Y₁ Y₂ X₁ X₂ : Set} {Yᵣ : Y₁ → Y₂ → Set} {Xᵣ : X₁ → X₂ → Set} where

  subR : (s₁ : Y₁ → X₁) (s₂ : Y₂ → X₂) (sᵣ : SubR Yᵣ Xᵣ s₁ s₂)
         {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂)
         {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂}
       → RA ≡ᶠ rx p₁ p₂ RB
       → _≡ᶠ_ {A = RelF Yᵣ (λ y → F₁ (s₁ y)) (λ y → F₂ (s₂ y))} (λ y₁ y₂ yᵣ → RA (s₁ y₁) (s₂ y₂) (sᵣ y₁ y₂ yᵣ))
              (rx (apᶠ (λ F y → F (s₁ y)) p₁) (apᶠ (λ F y → F (s₂ y)) p₂) (λ y₁ y₂ yᵣ → RB (s₁ y₁) (s₂ y₂) (sᵣ y₁ y₂ yᵣ)))
  subR s₁ s₂ sᵣ reflᶠ reflᶠ reflᶠ = reflᶠ

  sR : (FA₁ : X₁ → Set) (FA₂ : X₂ → Set) (RA : RelF Xᵣ FA₁ FA₂)
       {f₁ g₁ : Y₁ → X₁} {f₂ g₂ : Y₂ → X₂} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
       {σᴿ : SubR Yᵣ Xᵣ f₁ f₂} {τᴿ : SubR Yᵣ Xᵣ g₁ g₂}
     → coeS {Xᵣ = Yᵣ} {Yᵣ = Xᵣ} p₁ p₂ σᴿ ≡ᶠ τᴿ
     → _≡ᶠ_ {A = RelF Yᵣ (λ y → FA₁ (f₁ y)) (λ y → FA₂ (f₂ y))} (λ y₁ y₂ yᵣ → RA (f₁ y₁) (f₂ y₂) (σᴿ y₁ y₂ yᵣ))
            (rx (apᶠ (λ f γ → FA₁ (f γ)) p₁) (apᶠ (λ f γ → FA₂ (f γ)) p₂) (λ y₁ y₂ yᵣ → RA (g₁ y₁) (g₂ y₂) (τᴿ y₁ y₂ yᵣ)))
  sR FA₁ FA₂ RA {f₁ = f₁} {f₂ = f₂} reflᶠ reflᶠ E =
    apᶠ {A = SubR Yᵣ Xᵣ f₁ f₂} (λ h y₁ y₂ yᵣ → RA (f₁ y₁) (f₂ y₂) (h y₁ y₂ yᵣ)) E

  -- Object paths: reindexing, and composition along a substitution.
  oApR : {O : Set} (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂)
         {f₁ g₁ : X₁ → O} {f₂ g₂ : X₂ → O} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂) {u : ObR {Xᵣ = Xᵣ} f₁ f₂} {v : ObR {Xᵣ = Xᵣ} g₁ g₂}
       → coeO p₁ p₂ u ≡ᶠ v
       → coeO {Xᵣ = Yᵣ} (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₂ y)) p₂) (λ y₁ y₂ yᵣ → u (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ))
         ≡ᶠ (λ y₁ y₂ yᵣ → v (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ))
  oApR t₁ t₂ tᵣ reflᶠ reflᶠ reflᶠ = reflᶠ

  oTrR : {O : Set} (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂)
         {f₁ g₁ : X₁ → O} {f₂ g₂ : X₂ → O} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
         {h₁ : Y₁ → O} {h₂ : Y₂ → O} (q₁ : (λ y → g₁ (t₁ y)) ≡ᶠ h₁) (q₂ : (λ y → g₂ (t₂ y)) ≡ᶠ h₂)
         {u : ObR {Xᵣ = Xᵣ} f₁ f₂} {v : ObR {Xᵣ = Xᵣ} g₁ g₂} {w : ObR {Xᵣ = Yᵣ} h₁ h₂}
       → coeO p₁ p₂ u ≡ᶠ v → coeO q₁ q₂ (λ y₁ y₂ yᵣ → v (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ w
       → coeO (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁) (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂)
              (λ y₁ y₂ yᵣ → u (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ w
  oTrR t₁ t₂ tᵣ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  -- Π along a conversion of the domain and of the codomain over it.
  ΠCR : {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set} (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂')
        {RA : RelF Xᵣ F₁ F₂} {RA' : RelF Xᵣ F₁' F₂'} (Dᵣ : RA ≡ᶠ rx D₁ D₂ RA')
        -- the relational coercion of the bound variable (the model's ⟦ []≈ d ⟧≈ᴿ)
        (SD : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))}
                   (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))
                   (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂)
                       (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))))
        {G₁ : Σ X₁ F₁ → Set} {G₁' : Σ X₁ F₁' → Set} {G₂ : Σ X₂ F₂ → Set} {G₂' : Σ X₂ F₂' → Set}
        (E₁ : G₁ ≡ᶠ (λ xa → G₁' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))))
        (E₂ : G₂ ≡ᶠ (λ xa → G₂' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))))
        {RB : RelF (ΣR Xᵣ RA) G₁ G₂} {RB' : RelF (ΣR Xᵣ RA') G₁' G₂'}
        (Eᵣ : RB ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA} E₁ E₂ (λ xa₁ xa₂ xaᵣ → RB' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                               (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                               (fst xaᵣ , coeᶠ (hap5 SD xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))))
        (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
        (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
      → _≡ᶠ_ {A = RelF Xᵣ (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))}
             (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
             (rx Q₁ Q₂ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁' x₁) (a₂ : F₂' x₂) (aᵣ : RA' x₁ x₂ xᵣ a₁ a₂)
                                         → RB' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)))
  ΠCR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ Eᵣ reflᶠ reflᶠ =
    apᶠ (λ R x₁ x₂ xᵣ f₁ f₂ → (a₁ : _) (a₂ : _) (aᵣ : _) → R (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) Eᵣ

ap₂ᶠ' : {ℓ ℓ' ℓ'' : Level} {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (f : A → B → C)
        {x x' : A} {y y' : B} → x ≡ᶠ x' → y ≡ᶠ y' → f x y ≡ᶠ f x' y'
ap₂ᶠ' f reflᶠ reflᶠ = reflᶠ

-- Substitution conversions.
module _ {X₁ X₂ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} where

  symS : {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
         {σᴿ : SubR Xᵣ Yᵣ f₁ f₂} {τᴿ : SubR Xᵣ Yᵣ g₁ g₂}
       → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᴿ ≡ᶠ τᴿ → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} (symᶠ P₁) (symᶠ P₂) τᴿ ≡ᶠ σᴿ
  symS reflᶠ reflᶠ E = symᶠ E

  trS : {f₁ g₁ h₁ : X₁ → Y₁} {f₂ g₂ h₂ : X₂ → Y₂} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (Q₁ : g₁ ≡ᶠ h₁) (Q₂ : g₂ ≡ᶠ h₂)
        {σᴿ : SubR Xᵣ Yᵣ f₁ f₂} {τᴿ : SubR Xᵣ Yᵣ g₁ g₂} {ρᴿ : SubR Xᵣ Yᵣ h₁ h₂}
      → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᴿ ≡ᶠ τᴿ → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q₁ Q₂ τᴿ ≡ᶠ ρᴿ
      → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) σᴿ ≡ᶠ ρᴿ
  trS reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  ,oCR : {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
         {σᴿ : SubR Xᵣ Yᵣ f₁ f₂} {τᴿ : SubR Xᵣ Yᵣ g₁ g₂} → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᴿ ≡ᶠ τᴿ
       → {O : Set} {a₁ : X₁ → O} {a₂ : X₂ → O} (aᴿ : ObR {Xᵣ = Xᵣ} a₁ a₂)
       → coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₂ γ) P₂)
              (λ δ₁ δ₂ δᵣ → σᴿ δ₁ δ₂ δᵣ , aᴿ δ₁ δ₂ δᵣ) ≡ᶠ (λ δ₁ δ₂ δᵣ → τᴿ δ₁ δ₂ δᵣ , aᴿ δ₁ δ₂ δᵣ)
  ,oCR reflᶠ reflᶠ E aᴿ = apᶠ (λ h δ₁ δ₂ δᵣ → h δ₁ δ₂ δᵣ , aᴿ δ₁ δ₂ δᵣ) E

  ,o∘R : {O : Set} {u₁ v₁ : X₁ → O} {u₂ v₂ : X₂ → O} (h₁ : X₁ → Y₁) (h₂ : X₂ → Y₂) (hᵣ : SubR Xᵣ Yᵣ h₁ h₂)
         (p₁ : u₁ ≡ᶠ v₁) (p₂ : u₂ ≡ᶠ v₂) {uᴿ : ObR {Xᵣ = Xᵣ} u₁ u₂} {vᴿ : ObR {Xᵣ = Xᵣ} v₁ v₂}
       → coeO {Xᵣ = Xᵣ} p₁ p₂ uᴿ ≡ᶠ vᴿ
       → coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₂ γ , f γ) p₂)
              (λ δ₁ δ₂ δᵣ → hᵣ δ₁ δ₂ δᵣ , uᴿ δ₁ δ₂ δᵣ) ≡ᶠ (λ δ₁ δ₂ δᵣ → hᵣ δ₁ δ₂ δᵣ , vᴿ δ₁ δ₂ δᵣ)
  ,o∘R h₁ h₂ hᵣ reflᶠ reflᶠ U = apᶠ (λ w δ₁ δ₂ δᵣ → hᵣ δ₁ δ₂ δᵣ , w δ₁ δ₂ δᵣ) U

  ,CR : (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set) (RA : RelF Yᵣ FA₁ FA₂)
        {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
        {σᴿ : SubR Xᵣ Yᵣ f₁ f₂} {τᴿ : SubR Xᵣ Yᵣ g₁ g₂} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᴿ ≡ᶠ τᴿ)
        {t₁ : (x : X₁) → FA₁ (f₁ x)} {t₂ : (x : X₂) → FA₂ (f₂ x)} {t₁' : (x : X₁) → FA₁ (g₁ x)} {t₂' : (x : X₂) → FA₂ (g₂ x)}
        (T₁ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₁ (f γ)) P₁) x) (t₁ x)) ≡ᶠ t₁')
        (T₂ : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA₂ (f γ)) P₂) x) (t₂ x)) ≡ᶠ t₂')
        {tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → RA (f₁ x₁) (f₂ x₂) (σᴿ x₁ x₂ xᵣ)) t₁ t₂}
        {t'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → RA (g₁ x₁) (g₂ x₂) (τᴿ x₁ x₂ xᵣ)) t₁' t₂'}
        (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RA (g₁ x₁) (g₂ x₂) (τᴿ x₁ x₂ xᵣ)} T₁ T₂
                   (λ x₁ x₂ xᵣ → coeᶠ (hap5 (sR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} FA₁ FA₂ RA P₁ P₂ Pᵣ) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ))
              ≡ᶠ t'ᴿ)
        (L₁ : (λ x → f₁ x , t₁ x) ≡ᶠ (λ x → g₁ x , t₁' x)) (L₂ : (λ x → f₂ x , t₂ x) ≡ᶠ (λ x → g₂ x , t₂' x))
      → coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ RA} L₁ L₂ (λ x₁ x₂ xᵣ → σᴿ x₁ x₂ xᵣ , tᴿ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → τᴿ x₁ x₂ xᵣ , t'ᴿ x₁ x₂ xᵣ)
  ,CR FA₁ FA₂ RA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} {Zᵣ : Z₁ → Z₂ → Set} where

  -- Composition of substitutions (X: Θ, Y: Δ, Z: Γ).
  ∘CR : {f₁ f₁' : Y₁ → Z₁} {f₂ f₂' : Y₂ → Z₂} (P₁ : f₁ ≡ᶠ f₁') (P₂ : f₂ ≡ᶠ f₂')
        {σᴿ : SubR Yᵣ Zᵣ f₁ f₂} {σ'ᴿ : SubR Yᵣ Zᵣ f₁' f₂'} (Pᵣ : coeS {Xᵣ = Yᵣ} {Yᵣ = Zᵣ} P₁ P₂ σᴿ ≡ᶠ σ'ᴿ)
        {g₁ g₁' : X₁ → Y₁} {g₂ g₂' : X₂ → Y₂} (Q₁ : g₁ ≡ᶠ g₁') (Q₂ : g₂ ≡ᶠ g₂')
        {τᴿ : SubR Xᵣ Yᵣ g₁ g₂} {τ'ᴿ : SubR Xᵣ Yᵣ g₁' g₂'} (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q₁ Q₂ τᴿ ≡ᶠ τ'ᴿ)
        (W₁ : (λ x → f₁ (g₁ x)) ≡ᶠ (λ x → f₁' (g₁' x))) (W₂ : (λ x → f₂ (g₂ x)) ≡ᶠ (λ x → f₂' (g₂' x)))
      → coeS {Xᵣ = Xᵣ} {Yᵣ = Zᵣ} W₁ W₂ (λ x₁ x₂ xᵣ → σᴿ (g₁ x₁) (g₂ x₂) (τᴿ x₁ x₂ xᵣ))
        ≡ᶠ (λ x₁ x₂ xᵣ → σ'ᴿ (g₁' x₁) (g₂' x₂) (τ'ᴿ x₁ x₂ xᵣ))
  ∘CR reflᶠ reflᶠ Pᵣ {g₁ = g₁} {g₂ = g₂} reflᶠ reflᶠ Qᵣ reflᶠ reflᶠ =
    ap₂ᶠ' (λ s t x₁ x₂ xᵣ → s (g₁ x₁) (g₂ x₂) (t x₁ x₂ xᵣ)) Pᵣ Qᵣ

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  reflVR : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂}
           (a₁ : (x : X₁) → F₁ x) (a₂ : (x : X₂) → F₂ x) (aᴿ : TmR Xᵣ RA a₁ a₂)
           (E₁ : (λ x → a₁ x ≡ a₁ x) ≡ᶠ (λ x → a₁ x ≡ a₁ x)) (E₂ : (λ x → a₂ x ≡ a₂ x) ≡ᶠ (λ x → a₂ x ≡ a₂ x))
           (Eᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → a₁ x ≡ a₁ x) (λ x → a₂ x ≡ a₂ x)}
                      (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA x₁ x₂ xᵣ) q₁ q₂ (aᴿ x₁ x₂ xᵣ) (aᴿ x₁ x₂ xᵣ))
                      (rx E₁ E₂ (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA x₁ x₂ xᵣ) q₁ q₂ (aᴿ x₁ x₂ xᵣ) (aᴿ x₁ x₂ xᵣ))))
           (W₁ : _≡ᶠ_ {A = X₁ → Σ (Σ X₁ F₁) (λ p → a₁ (fst p) ≡ snd p)} (λ x → (x , a₁ x) , refl) (λ x → (x , a₁ x) , coeᶠ (hap E₁ x) refl))
           (W₂ : _≡ᶠ_ {A = X₂ → Σ (Σ X₂ F₂) (λ p → a₂ (fst p) ≡ snd p)} (λ x → (x , a₂ x) , refl) (λ x → (x , a₂ x) , coeᶠ (hap E₂ x) refl))
         → coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR (ΣR Xᵣ RA) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂
                                                                         (aᴿ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))}
                W₁ W₂ (λ x₁ x₂ xᵣ → (xᵣ , aᴿ x₁ x₂ xᵣ) , refl)
           ≡ᶠ (λ x₁ x₂ xᵣ → (xᵣ , aᴿ x₁ x₂ xᵣ) , coeᶠ (hap5 Eᵣ x₁ x₂ xᵣ refl refl) refl)
  reflVR a₁ a₂ aᴿ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- Term conversions.
module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  symT : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {R : RelF Xᵣ F₁ F₂} {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x}
         (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂) {sᴿ : TmR Xᵣ R s₁ s₂} {tᴿ : TmR Xᵣ R t₁ t₂}
       → coeT {Xᵣ = Xᵣ} {R = R} P₁ P₂ sᴿ ≡ᶠ tᴿ → coeT {Xᵣ = Xᵣ} {R = R} (symᶠ P₁) (symᶠ P₂) tᴿ ≡ᶠ sᴿ
  symT reflᶠ reflᶠ E = symᶠ E

  trT : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {R : RelF Xᵣ F₁ F₂} {s₁ t₁ u₁ : (x : X₁) → F₁ x} {s₂ t₂ u₂ : (x : X₂) → F₂ x}
        (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂) (Q₁ : t₁ ≡ᶠ u₁) (Q₂ : t₂ ≡ᶠ u₂)
        {sᴿ : TmR Xᵣ R s₁ s₂} {tᴿ : TmR Xᵣ R t₁ t₂} {uᴿ : TmR Xᵣ R u₁ u₂}
      → coeT {Xᵣ = Xᵣ} {R = R} P₁ P₂ sᴿ ≡ᶠ tᴿ → coeT {Xᵣ = Xᵣ} {R = R} Q₁ Q₂ tᴿ ≡ᶠ uᴿ
      → coeT {Xᵣ = Xᵣ} {R = R} (trᶠ P₁ Q₁) (trᶠ P₂ Q₂) sᴿ ≡ᶠ uᴿ
  trT reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  coeIrrR : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (p₁ q₁ : F₁ ≡ᶠ G₁) (p₂ q₂ : F₂ ≡ᶠ G₂)
            {RB : RelF Xᵣ G₁ G₂} {RA : RelF Xᵣ F₁ F₂} (Pᵣ : RA ≡ᶠ rx p₁ p₂ RB) (Qᵣ : RA ≡ᶠ rx q₁ q₂ RB)
            {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x} (tᴿ : TmR Xᵣ RA t₁ t₂)
            (W₁ : (λ x → coeᶠ (hap p₁ x) (t₁ x)) ≡ᶠ (λ x → coeᶠ (hap q₁ x) (t₁ x)))
            (W₂ : (λ x → coeᶠ (hap p₂ x) (t₂ x)) ≡ᶠ (λ x → coeᶠ (hap q₂ x) (t₂ x)))
          → coeT {Xᵣ = Xᵣ} {R = RB} W₁ W₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ))
            ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ))
  coeIrrR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tᴿ reflᶠ reflᶠ = reflᶠ

  coeCoeR : {F₁ G₁ L₁ : X₁ → Set} {F₂ G₂ L₂ : X₂ → Set} (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (q₁ : G₁ ≡ᶠ L₁) (q₂ : G₂ ≡ᶠ L₂)
            {RC : RelF Xᵣ L₁ L₂} {RB : RelF Xᵣ G₁ G₂} {RA : RelF Xᵣ F₁ F₂} (Pᵣ : RA ≡ᶠ rx p₁ p₂ RB) (Qᵣ : RB ≡ᶠ rx q₁ q₂ RC)
            {t₁ : (x : X₁) → F₁ x} {t₂ : (x : X₂) → F₂ x} (tᴿ : TmR Xᵣ RA t₁ t₂)
            (W₁ : (λ x → coeᶠ (hap q₁ x) (coeᶠ (hap p₁ x) (t₁ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₁ q₁) x) (t₁ x)))
            (W₂ : (λ x → coeᶠ (hap q₂ x) (coeᶠ (hap p₂ x) (t₂ x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p₂ q₂) x) (t₂ x)))
          → coeT {Xᵣ = Xᵣ} {R = RC} W₁ W₂
                 (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (coeᶠ (hap p₁ x₁) (t₁ x₁)) (coeᶠ (hap p₂ x₂) (t₂ x₂)))
                                    (coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ)))
            ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (trR p₁ p₂ q₁ q₂ {RA = RA} {RB = RB} {RC = RC} Pᵣ Qᵣ) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ))
  coeCoeR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tᴿ reflᶠ reflᶠ = reflᶠ

  coeCR : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
          {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
          {t₁ t₁' : (x : X₁) → F₁ x} {t₂ t₂' : (x : X₂) → F₂ x} (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {tᴿ : TmR Xᵣ RA t₁ t₂} {t'ᴿ : TmR Xᵣ RA t₁' t₂'} (Tᵣ : coeT {Xᵣ = Xᵣ} {R = RA} T₁ T₂ tᴿ ≡ᶠ t'ᴿ)
        → coeT {Xᵣ = Xᵣ} {R = RB} (apᶠ (λ f γ → coeᶠ (hap P₁ γ) (f γ)) T₁) (apᶠ (λ f γ → coeᶠ (hap P₂ γ) (f γ)) T₂)
               (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ))
          ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t₁' x₁) (t₂' x₂)) (t'ᴿ x₁ x₂ xᵣ))
  coeCR P₁ P₂ Pᵣ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Congruences under binders.
  lamCR : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
          {RB : RelF (ΣR Xᵣ RA) G₁ G₂} {t₁ t₁' : (xa : Σ X₁ F₁) → G₁ xa} {t₂ t₂' : (xa : Σ X₂ F₂) → G₂ xa}
          (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') {tᴿ : TmR (ΣR Xᵣ RA) RB t₁ t₂} {t'ᴿ : TmR (ΣR Xᵣ RA) RB t₁' t₂'}
        → coeT {Xᵣ = ΣR Xᵣ RA} {R = RB} T₁ T₂ tᴿ ≡ᶠ t'ᴿ
        → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂)
                                                → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)}
               (apᶠ (λ f γ a → f (γ , a)) T₁) (apᶠ (λ f γ a → f (γ , a)) T₂)
               (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → tᴿ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ))
          ≡ᶠ (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → t'ᴿ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ))
  lamCR reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamCR : {F₁ : X₁ → Set} {F₂ : X₂ → Set} {RA : RelF Xᵣ F₁ F₂} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
            {RB : RelF (ΣR Xᵣ RA) G₁ G₂} {t₁ t₁' : (x : X₁) (a : F₁ x) → G₁ (x , a)} {t₂ t₂' : (x : X₂) (a : F₂ x) → G₂ (x , a)}
            (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
            {tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂)
                                           → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) t₁ t₂}
            {t'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂)
                                            → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) t₁' t₂'}
          → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂)
                                                  → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)} T₁ T₂ tᴿ ≡ᶠ t'ᴿ
          → coeT {Xᵣ = ΣR Xᵣ RA} {R = RB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                 (λ xa₁ xa₂ xaᵣ → tᴿ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ))
            ≡ᶠ (λ xa₁ xa₂ xaᵣ → t'ᴿ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ))
  unlamCR reflᶠ reflᶠ reflᶠ = reflᶠ

  lamoCR : {O : Set} {G₁ : Σ X₁ (λ _ → O) → Set} {G₂ : Σ X₂ (λ _ → O) → Set}
           {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂} {t₁ t₁' : (xo : Σ X₁ (λ _ → O)) → G₁ xo} {t₂ t₂' : (xo : Σ X₂ (λ _ → O)) → G₂ xo}
           (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
           {tᴿ : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) RB t₁ t₂} {t'ᴿ : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) RB t₁' t₂'}
         → coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB} T₁ T₂ tᴿ ≡ᶠ t'ᴿ
         → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)}
                (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₂)
                (λ x₁ x₂ xᵣ o₁ o₂ p → tᴿ (x₁ , o₁) (x₂ , o₂) (xᵣ , p))
           ≡ᶠ (λ x₁ x₂ xᵣ o₁ o₂ p → t'ᴿ (x₁ , o₁) (x₂ , o₂) (xᵣ , p))
  lamoCR reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamoCR : {O : Set} {G₁ : Σ X₁ (λ _ → O) → Set} {G₂ : Σ X₂ (λ _ → O) → Set}
             {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂} {t₁ t₁' : (x : X₁) (o : O) → G₁ (x , o)} {t₂ t₂' : (x : X₂) (o : O) → G₂ (x , o)}
             (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
             {tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) t₁ t₂}
             {t'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) t₁' t₂'}
           → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)}
                  T₁ T₂ tᴿ ≡ᶠ t'ᴿ
           → coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                  (λ xo₁ xo₂ xoᵣ → tᴿ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
             ≡ᶠ (λ xo₁ xo₂ xoᵣ → t'ᴿ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
  unlamoCR reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (The relational IdC is lazy, as Interp's: unfolded only here.)
  opaque
     unfolding lazyᶠ
     rflCR : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
             {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
             {u₁ : (x : X₁) → F₁ x} {u₂ : (x : X₂) → F₂ x} {u₁' : (x : X₁) → G₁ x} {u₂' : (x : X₂) → G₂ x}
             {uᴿ : TmR Xᵣ RA u₁ u₂} {u'ᴿ : TmR Xᵣ RB u₁' u₂'}
             (S₁ : (λ x → coeᶠ (hap P₁ x) (u₁ x)) ≡ᶠ u₁') (S₂ : (λ x → coeᶠ (hap P₂ x) (u₂ x)) ≡ᶠ u₂')
             (Sᵣ : coeT {Xᵣ = Xᵣ} {R = RB} S₁ S₂ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (u₁ x₁) (u₂ x₂)) (uᴿ x₁ x₂ xᵣ)) ≡ᶠ u'ᴿ)
             (L₁ : (λ x → u₁ x ≡ u₁ x) ≡ᶠ (λ x → u₁' x ≡ u₁' x)) (L₂ : (λ x → u₂ x ≡ u₂ x) ≡ᶠ (λ x → u₂' x ≡ u₂' x))
             (W₁ : (λ x → coeᶠ (hap L₁ x) refl) ≡ᶠ (λ x → refl {x = u₁' x}))
             (W₂ : (λ x → coeᶠ (hap L₂ x) refl) ≡ᶠ (λ x → refl {x = u₂' x}))
           → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (u'ᴿ x₁ x₂ xᵣ) (u'ᴿ x₁ x₂ xᵣ)} W₁ W₂
                  (λ x₁ x₂ xᵣ → coeᶠ (hap5 (lazyᶠ (IdCR P₁ P₂ Pᵣ S₁ S₂ Sᵣ S₁ S₂ Sᵣ L₁ L₂)) x₁ x₂ xᵣ refl refl) refl)
             ≡ᶠ (λ x₁ x₂ xᵣ → refl)
     rflCR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X₁ X₂ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} where

  -- (X: the domain Δ of a substitution, Y: its codomain Γ.)
  []tCR : (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂) (sᵣ : SubR Xᵣ Yᵣ s₁ s₂) {F₁ : Y₁ → Set} {F₂ : Y₂ → Set} {R : RelF Yᵣ F₁ F₂}
          {t₁ t₁' : (y : Y₁) → F₁ y} {t₂ t₂' : (y : Y₂) → F₂ y} (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {tᴿ : TmR Yᵣ R t₁ t₂} {t'ᴿ : TmR Yᵣ R t₁' t₂'} → coeT {Xᵣ = Yᵣ} {R = R} T₁ T₂ tᴿ ≡ᶠ t'ᴿ
        → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → R (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)} (apᶠ (λ f γ → f (s₁ γ)) T₁) (apᶠ (λ f γ → f (s₂ γ)) T₂)
               (λ x₁ x₂ xᵣ → tᴿ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)) ≡ᶠ (λ x₁ x₂ xᵣ → t'ᴿ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ))
  []tCR s₁ s₂ sᵣ reflᶠ reflᶠ reflᶠ = reflᶠ

  subtR : (FA₁ : Y₁ → Set) (FA₂ : Y₂ → Set) (RA : RelF Yᵣ FA₁ FA₂)
          (t₁ : (y : Y₁) → FA₁ y) (t₂ : (y : Y₂) → FA₂ y) (tᴿ : TmR Yᵣ RA t₁ t₂)
          {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
          {σᴿ : SubR Xᵣ Yᵣ f₁ f₂} {τᴿ : SubR Xᵣ Yᵣ g₁ g₂} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᴿ ≡ᶠ τᴿ)
          (W₁ : (λ x → t₁ (f₁ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₁ (h y')) (symᶠ P₁)) x) (t₁ (g₁ x))))
          (W₂ : (λ x → t₂ (f₂ x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA₂ (h y')) (symᶠ P₂)) x) (t₂ (g₂ x))))
        → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RA (f₁ x₁) (f₂ x₂) (σᴿ x₁ x₂ xᵣ)} W₁ W₂
               (λ x₁ x₂ xᵣ → tᴿ (f₁ x₁) (f₂ x₂) (σᴿ x₁ x₂ xᵣ))
          ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (sR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} FA₁ FA₂ RA (symᶠ P₁) (symᶠ P₂) (symS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ Pᵣ))
                                           x₁ x₂ xᵣ (t₁ (g₁ x₁)) (t₂ (g₂ x₂)))
                                     (tᴿ (g₁ x₁) (g₂ x₂) (τᴿ x₁ x₂ xᵣ)))
  subtR FA₁ FA₂ RA t₁ t₂ tᴿ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coe[]R : (s₁ : X₁ → Y₁) (s₂ : X₂ → Y₂) (sᵣ : SubR Xᵣ Yᵣ s₁ s₂)
           {F₁ G₁ : Y₁ → Set} {F₂ G₂ : Y₂ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
           {RB : RelF Yᵣ G₁ G₂} {RA : RelF Yᵣ F₁ F₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
           {t₁ : (y : Y₁) → F₁ y} {t₂ : (y : Y₂) → F₂ y} (tᴿ : TmR Yᵣ RA t₁ t₂)
           (W₁ : (λ x → coeᶠ (hap P₁ (s₁ x)) (t₁ (s₁ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₁ y')) P₁) x) (t₁ (s₁ x))))
           (W₂ : (λ x → coeᶠ (hap P₂ (s₂ x)) (t₂ (s₂ x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s₂ y')) P₂) x) (t₂ (s₂ x))))
         → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RB (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)} W₁ W₂
                (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (t₁ (s₁ x₁)) (t₂ (s₂ x₂))) (tᴿ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)))
           ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (subR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} s₁ s₂ sᵣ P₁ P₂ {RA = RA} {RB = RB} Pᵣ) x₁ x₂ xᵣ (t₁ (s₁ x₁)) (t₂ (s₂ x₂)))
                                     (tᴿ (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ)))
  coe[]R s₁ s₂ sᵣ reflᶠ reflᶠ reflᶠ tᴿ reflᶠ reflᶠ = reflᶠ

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  unlamoΠoCR : {O : Set} {G₁ G₁' : Σ X₁ (λ _ → O) → Set} {G₂ G₂' : Σ X₂ (λ _ → O) → Set} (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
               {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁' G₂'} {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G₁ G₂}
               (Eᵣ : RB ≡ᶠ rx E₁ E₂ RB')
               {s₁ : (x : X₁) (o : O) → G₁ (x , o)} {s₂ : (x : X₂) (o : O) → G₂ (x , o)}
               (sᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) s₁ s₂)
               (W₁ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : O) → K (x , o)) E₁) (fst xo)) (s₁ (fst xo)) (snd xo))
                     ≡ᶠ (λ xo → coeᶠ (hap E₁ xo) (s₁ (fst xo) (snd xo))))
               (W₂ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : O) → K (x , o)) E₂) (fst xo)) (s₂ (fst xo)) (snd xo))
                     ≡ᶠ (λ xo → coeᶠ (hap E₂ xo) (s₂ (fst xo) (snd xo))))
             → coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB'} W₁ W₂
                    (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 (ΠoCR E₁ E₂ {RB = RB} {RB' = RB'} Eᵣ) (fst xo₁) (fst xo₂) (fst xoᵣ) (s₁ (fst xo₁)) (s₂ (fst xo₂)))
                                          (sᴿ (fst xo₁) (fst xo₂) (fst xoᵣ)) (snd xo₁) (snd xo₂) (snd xoᵣ))
               ≡ᶠ (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 Eᵣ xo₁ xo₂ xoᵣ (s₁ (fst xo₁) (snd xo₁)) (s₂ (fst xo₂) (snd xo₂)))
                                        (sᴿ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)))
  unlamoΠoCR reflᶠ reflᶠ reflᶠ sᴿ reflᶠ reflᶠ = reflᶠ

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  -- unlam along a Π conversion (unlam-ΠC).
  unlamΠCR : {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set} (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂')
             {RA' : RelF Xᵣ F₁' F₂'} {RA : RelF Xᵣ F₁ F₂} (Dᵣ : RA ≡ᶠ rx D₁ D₂ RA')
             (SD : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))}
                        (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))
                        (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))))
             (SD' : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA') (λ y → F₁' (fst y)) (λ y → F₂' (fst y))}
                         (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))
                         (rx (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂))
                             (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))))
             {G₁' : Σ X₁ F₁' → Set} {G₂' : Σ X₂ F₂' → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
             (E₁ : G₁ ≡ᶠ (λ xa → G₁' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))))
             (E₂ : G₂ ≡ᶠ (λ xa → G₂' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))))
             {RB' : RelF (ΣR Xᵣ RA') G₁' G₂'} {RB : RelF (ΣR Xᵣ RA) G₁ G₂}
             (Eᵣ : RB ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA} E₁ E₂ (λ xa₁ xa₂ xaᵣ → RB' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                                                    (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                                                    (fst xaᵣ , coeᶠ (hap5 SD xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))))
             (E'₁ : (λ xa → G₁ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa) (snd xa))) ≡ᶠ G₁')
             (E'₂ : (λ xa → G₂ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa))) ≡ᶠ G₂')
             (E'ᵣ : (λ xa₁ xa₂ xaᵣ → RB (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                                       (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                                       (fst xaᵣ , coeᶠ (hap5 SD' xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ)))
                    ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA'} E'₁ E'₂ RB')
             (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
             (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
             {s₁ : (x : X₁) (a : F₁ x) → G₁ (x , a)} {s₂ : (x : X₂) (a : F₂ x) → G₂ (x , a)}
             (sᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂)
                                             → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) s₁ s₂)
             (W₁ : (λ xa → coeᶠ (hap Q₁ (fst xa)) (s₁ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'₁ xa) (s₁ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa) (snd xa)))))
             (W₂ : (λ xa → coeᶠ (hap Q₂ (fst xa)) (s₂ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'₂ xa) (s₂ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa)))))
           → coeT {Xᵣ = ΣR Xᵣ RA'} {R = RB'} W₁ W₂
                  (λ xa₁ xa₂ xaᵣ → coeᶠ (hap5 (ΠCR D₁ D₂ {RA = RA} {RA' = RA'} Dᵣ SD E₁ E₂ {RB = RB} {RB' = RB'} Eᵣ Q₁ Q₂)
                                              (fst xa₁) (fst xa₂) (fst xaᵣ) (s₁ (fst xa₁)) (s₂ (fst xa₂)))
                                        (sᴿ (fst xa₁) (fst xa₂) (fst xaᵣ)) (snd xa₁) (snd xa₂) (snd xaᵣ))
             ≡ᶠ (λ xa₁ xa₂ xaᵣ → coeᶠ (hap5 E'ᵣ xa₁ xa₂ xaᵣ
                                            (s₁ (fst xa₁) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁)))
                                            (s₂ (fst xa₂) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))))
                                      (sᴿ (fst xa₁) (fst xa₂) (fst xaᵣ) _ _ (coeᶠ (hap5 SD' xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))))
  unlamΠCR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sᴿ reflᶠ reflᶠ = reflᶠ

-- J along a morphism of based path spaces (JN): Δ is the source of σ,
-- Γ its target; ρ ranges over Δ ▷ A' ▷ IdV A' a'.
module _ {Δ₁ Δ₂ Γ₁ Γ₂ : Set} {Δᵣ : Δ₁ → Δ₂ → Set} {Γᵣ : Γ₁ → Γ₂ → Set} where

  JNR : (s₁ : Δ₁ → Γ₁) (s₂ : Δ₂ → Γ₂) (sᵣ : SubR Δᵣ Γᵣ s₁ s₂)
        {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set} {RA : RelF Γᵣ FA₁ FA₂}
        {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ} (aᴿ : TmR Γᵣ RA a₁ a₂)
        {FC₁ : Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p) → Set} {FC₂ : Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set}
        {RC : RelF (ΣR (ΣR Γᵣ RA) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (aᴿ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ)))
                   FC₁ FC₂}
        {FD₁ : Γ₁ → Set} {FD₂ : Γ₂ → Set} {RD : RelF Γᵣ FD₁ FD₂}
        (e₀₁ : FD₁ ≡ᶠ (λ γ → FC₁ ((γ , a₁ γ) , refl))) (e₀₂ : FD₂ ≡ᶠ (λ γ → FC₂ ((γ , a₂ γ) , refl)))
        (e₀ᵣ : RD ≡ᶠ rx e₀₁ e₀₂ (λ γ₁ γ₂ γᵣ → RC ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γᵣ , aᴿ γ₁ γ₂ γᵣ) , refl)))
        {d₁ : (γ : Γ₁) → FD₁ γ} {d₂ : (γ : Γ₂) → FD₂ γ} (dᴿ : TmR Γᵣ RD d₁ d₂)
        {FA₁' : Δ₁ → Set} {FA₂' : Δ₂ → Set} {RA' : RelF Δᵣ FA₁' FA₂'}
        {a₁' : (δ : Δ₁) → FA₁' δ} {a₂' : (δ : Δ₂) → FA₂' δ} {a'ᴿ : TmR Δᵣ RA' a₁' a₂'}
        {FC₁' : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p) → Set} {FC₂' : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p) → Set}
        {RC' : RelF (ΣR (ΣR Δᵣ RA') (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA' (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (a'ᴿ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ)))
                    FC₁' FC₂'}
        {FD₁' : Δ₁ → Set} {FD₂' : Δ₂ → Set} {RD' : RelF Δᵣ FD₁' FD₂'}
        (e₀₁' : FD₁' ≡ᶠ (λ δ → FC₁' ((δ , a₁' δ) , refl))) (e₀₂' : FD₂' ≡ᶠ (λ δ → FC₂' ((δ , a₂' δ) , refl)))
        (e₀ᵣ' : RD' ≡ᶠ rx e₀₁' e₀₂' (λ δ₁ δ₂ δᵣ → RC' ((δ₁ , a₁' δ₁) , refl) ((δ₂ , a₂' δ₂) , refl) ((δᵣ , a'ᴿ δ₁ δ₂ δᵣ) , refl)))
        {d₁' : (δ : Δ₁) → FD₁' δ} {d₂' : (δ : Δ₂) → FD₂' δ} {d'ᴿ : TmR Δᵣ RD' d₁' d₂'}
        (eA₁ : FA₁' ≡ᶠ (λ δ → FA₁ (s₁ δ))) (eA₂ : FA₂' ≡ᶠ (λ δ → FA₂ (s₂ δ)))
        (eAᵣ : RA' ≡ᶠ rx eA₁ eA₂ (λ δ₁ δ₂ δᵣ → RA (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (ea₁ : (λ δ → coeᶠ (hap eA₁ δ) (a₁' δ)) ≡ᶠ (λ δ → a₁ (s₁ δ))) (ea₂ : (λ δ → coeᶠ (hap eA₂ δ) (a₂' δ)) ≡ᶠ (λ δ → a₂ (s₂ δ)))
        (eaᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RA (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)} ea₁ ea₂
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eAᵣ δ₁ δ₂ δᵣ (a₁' δ₁) (a₂' δ₂)) (a'ᴿ δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → aᴿ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (X₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → FA₁' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₁ (s₁ (fst (fst ρ)))))
        (X₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → FA₂' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₂ (s₂ (fst (fst ρ)))))
        (Xᵣ : _≡ᶠ_ {A = RelF (ΣR (ΣR Δᵣ RA') (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA' (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (a'ᴿ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ)))
                             (λ ρ → FA₁' (fst (fst ρ))) (λ ρ → FA₂' (fst (fst ρ)))}
                   (λ ρ₁ ρ₂ ρᵣ → RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                   (rx X₁ X₂ (λ ρ₁ ρ₂ ρᵣ → RA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))))
        (Y₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → a₁' (fst (fst ρ)) ≡ snd (fst ρ))
              ≡ᶠ (λ ρ → a₁ (s₁ (fst (fst ρ))) ≡ coeᶠ (hap X₁ ρ) (snd (fst ρ))))
        (Y₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → a₂' (fst (fst ρ)) ≡ snd (fst ρ))
              ≡ᶠ (λ ρ → a₂ (s₂ (fst (fst ρ))) ≡ coeᶠ (hap X₂ ρ) (snd (fst ρ))))
        (Yᵣ : _≡ᶠ_ {A = RelF (ΣR (ΣR Δᵣ RA') (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA' (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (a'ᴿ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ)))
                             (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ))}
                   (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) q₁ q₂
                                                 (a'ᴿ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (snd (fst ρᵣ)))
                   (rx Y₁ Y₂ (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))) q₁ q₂
                                                         (aᴿ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                                                         (coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ))))))
        (eC₁ : FC₁' ≡ᶠ (λ ρ → FC₁ ((s₁ (fst (fst ρ)) , coeᶠ (hap X₁ ρ) (snd (fst ρ))) , coeᶠ (hap Y₁ ρ) (snd ρ))))
        (eC₂ : FC₂' ≡ᶠ (λ ρ → FC₂ ((s₂ (fst (fst ρ)) , coeᶠ (hap X₂ ρ) (snd (fst ρ))) , coeᶠ (hap Y₂ ρ) (snd ρ))))
        (eCᵣ : RC' ≡ᶠ rx eC₁ eC₂ (λ ρ₁ ρ₂ ρᵣ → RC ((s₁ (fst (fst ρ₁)) , coeᶠ (hap X₁ ρ₁) (snd (fst ρ₁))) , coeᶠ (hap Y₁ ρ₁) (snd ρ₁))
                                                  ((s₂ (fst (fst ρ₂)) , coeᶠ (hap X₂ ρ₂) (snd (fst ρ₂))) , coeᶠ (hap Y₂ ρ₂) (snd ρ₂))
                                                  ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                                   , coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))))
        (eD₁ : FD₁' ≡ᶠ (λ δ → FD₁ (s₁ δ))) (eD₂ : FD₂' ≡ᶠ (λ δ → FD₂ (s₂ δ)))
        (eDᵣ : RD' ≡ᶠ rx eD₁ eD₂ (λ δ₁ δ₂ δᵣ → RD (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (ed₁ : (λ δ → coeᶠ (hap eD₁ δ) (d₁' δ)) ≡ᶠ (λ δ → d₁ (s₁ δ))) (ed₂ : (λ δ → coeᶠ (hap eD₂ δ) (d₂' δ)) ≡ᶠ (λ δ → d₂ (s₂ δ)))
        (edᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RD (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)} ed₁ ed₂
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eDᵣ δ₁ δ₂ δᵣ (d₁' δ₁) (d₂' δ₂)) (d'ᴿ δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → dᴿ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (W₁ : (λ ρ → coeᶠ (hap eC₁ ρ) (Jstd (λ z r → FC₁' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₁' (fst (fst ρ))) (d₁' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC₁ ((s₁ (fst (fst ρ)) , z) , r)) (coeᶠ (hap e₀₁ (s₁ (fst (fst ρ)))) (d₁ (s₁ (fst (fst ρ)))))
                             (coeᶠ (hap Y₁ ρ) (snd ρ))))
        (W₂ : (λ ρ → coeᶠ (hap eC₂ ρ) (Jstd (λ z r → FC₂' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₂' (fst (fst ρ))) (d₂' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC₂ ((s₂ (fst (fst ρ)) , z) , r)) (coeᶠ (hap e₀₂ (s₂ (fst (fst ρ)))) (d₂ (s₂ (fst (fst ρ)))))
                             (coeᶠ (hap Y₂ ρ) (snd ρ))))
      → coeT {Xᵣ = ΣR (ΣR Δᵣ RA') (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA' (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (a'ᴿ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))}
             {R = λ ρ₁ ρ₂ ρᵣ → RC ((s₁ (fst (fst ρ₁)) , coeᶠ (hap X₁ ρ₁) (snd (fst ρ₁))) , coeᶠ (hap Y₁ ρ₁) (snd ρ₁))
                                  ((s₂ (fst (fst ρ₂)) , coeᶠ (hap X₂ ρ₂) (snd (fst ρ₂))) , coeᶠ (hap Y₂ ρ₂) (snd ρ₂))
                                  ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                   , coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))}
             W₁ W₂
             (λ ρ₁ ρ₂ ρᵣ → coeᶠ (hap5 eCᵣ ρ₁ ρ₂ ρᵣ _ _)
                (JR (RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (a'ᴿ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                    (λ z r → FC₁' ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r))
                    (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC' ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρᵣ) , zᵣ) , rᵣ) c₁ c₂)
                    (coeᶠ (hap5 e₀ᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (d₁' (fst (fst ρ₁))) (d₂' (fst (fst ρ₂))))
                          (d'ᴿ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                    (snd ρ₁) (snd ρ₂) (snd ρᵣ)))
        ≡ᶠ (λ ρ₁ ρ₂ ρᵣ →
                JR (RA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                   (aᴿ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                   (λ z r → FC₁ ((s₁ (fst (fst ρ₁)) , z) , r)) (λ z r → FC₂ ((s₂ (fst (fst ρ₂)) , z) , r))
                   (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC ((s₁ (fst (fst ρ₁)) , z₁) , r₁) ((s₂ (fst (fst ρ₂)) , z₂) , r₂)
                                                    ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , zᵣ) , rᵣ) c₁ c₂)
                   (coeᶠ (hap5 e₀ᵣ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                               (d₁ (s₁ (fst (fst ρ₁)))) (d₂ (s₂ (fst (fst ρ₂)))))
                         (dᴿ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))))
                   (coeᶠ (hap Y₁ ρ₁) (snd ρ₁)) (coeᶠ (hap Y₂ ρ₂) (snd ρ₂)) (coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ)))
  JNR s₁ s₂ sᵣ aᴿ reflᶠ reflᶠ reflᶠ dᴿ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- The model.

module RelModel {Ob : Set} (H K : Ob → Ob → Set)
                (m : (a b c : Ob) → H b c → H a b → H a c) (n : (a b c : Ob) → K b c → K a b → K a c)
                (F : (a b : Ob) → H a b → K a b)
                (φ : (a b c : Ob) (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ n a b c (F b c g) (F a b f)) where

  open Syntax
  open Cayley.LowLevels.Level2.Base Ob using (ap₂)
  module I₁ = Interp H m
  module I₂ = Interp K n

  -- The graph relation of F, at a pair of object paths.
  homR : {x₁ x₂ y₁ y₂ : Ob} → x₁ ≡ x₂ → y₁ ≡ y₂ → H x₁ y₁ → K x₂ y₂ → Set
  homR {x} {_} {y} refl refl u u' = F x y u ≡ u'

  -- φ pasted with the relations of the two factors.
  compR : {a₁ a₂ b₁ b₂ c₁ c₂ : Ob} (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂) (pc : c₁ ≡ c₂)
          {s₁ : H b₁ c₁} {s₂ : K b₂ c₂} {t₁ : H a₁ b₁} {t₂ : K a₂ b₂}
        → homR pb pc s₁ s₂ → homR pa pb t₁ t₂ → homR pa pc (m a₁ b₁ c₁ s₁ t₁) (n a₂ b₂ c₂ s₂ t₂)
  compR {a} {_} {b} {_} {c} refl refl refl {s₁} {_} {t₁} sᵣ tᵣ = φ a b c s₁ t₁ ∙ ap₂ (n a b c) sᵣ tᵣ

  -- The hom relation along object substitution.
  hsR : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {fa₁ ga₁ fb₁ gb₁ : X₁ → Ob} {fa₂ ga₂ fb₂ gb₂ : X₂ → Ob}
        (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂)
        {ua : ObR {Xᵣ = Xᵣ} fa₁ fa₂} {va : ObR {Xᵣ = Xᵣ} ga₁ ga₂} {ub : ObR {Xᵣ = Xᵣ} fb₁ fb₂} {vb : ObR {Xᵣ = Xᵣ} gb₁ gb₂}
      → coeO pa₁ pa₂ ua ≡ᶠ va → coeO pb₁ pb₂ ub ≡ᶠ vb
      → (P₁ : (λ x → H (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gb₁ x))) (P₂ : (λ x → K (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → K (ga₂ x) (gb₂ x)))
      → _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fa₁ x) (fb₁ x)) (λ x → K (fa₂ x) (fb₂ x))}
             (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) (rx P₁ P₂ (λ x₁ x₂ xᵣ → homR (va x₁ x₂ xᵣ) (vb x₁ x₂ xᵣ)))
  hsR reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Composition, under a conversion of each factor, and under substitution.
  ·CR : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {fa₁ fb₁ fc₁ : X₁ → Ob} {fa₂ fb₂ fc₂ : X₂ → Ob}
        (ua : ObR {Xᵣ = Xᵣ} fa₁ fa₂) (ub : ObR {Xᵣ = Xᵣ} fb₁ fb₂) (uc : ObR {Xᵣ = Xᵣ} fc₁ fc₂)
        {s₁ s₁' : (x : X₁) → H (fb₁ x) (fc₁ x)} {s₂ s₂' : (x : X₂) → K (fb₂ x) (fc₂ x)} (S₁ : s₁ ≡ᶠ s₁') (S₂ : s₂ ≡ᶠ s₂')
        {sᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s₁ s₂}
        {s'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s₁' s₂'}
        (Sᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} S₁ S₂ sᴿ ≡ᶠ s'ᴿ)
        {t₁ t₁' : (x : X₁) → H (fa₁ x) (fb₁ x)} {t₂ t₂' : (x : X₂) → K (fa₂ x) (fb₂ x)} (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
        {tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t₁ t₂}
        {t'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t₁' t₂'}
        (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)} T₁ T₂ tᴿ ≡ᶠ t'ᴿ)
        (W₁ : (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ)) ≡ᶠ (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁' γ) (t₁' γ)))
        (W₂ : (λ γ → n (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ)) ≡ᶠ (λ γ → n (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂' γ) (t₂' γ)))
      → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} W₁ W₂
             (λ x₁ x₂ xᵣ → compR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (sᴿ x₁ x₂ xᵣ) (tᴿ x₁ x₂ xᵣ))
        ≡ᶠ (λ x₁ x₂ xᵣ → compR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (s'ᴿ x₁ x₂ xᵣ) (t'ᴿ x₁ x₂ xᵣ))
  ·CR ua ub uc reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ·[]R : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set}
         {fa₁ ga₁ fb₁ gb₁ fc₁ gc₁ : X₁ → Ob} {fa₂ ga₂ fb₂ gb₂ fc₂ gc₂ : X₂ → Ob}
         (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂) (pc₁ : fc₁ ≡ᶠ gc₁) (pc₂ : fc₂ ≡ᶠ gc₂)
         {ua : ObR {Xᵣ = Xᵣ} fa₁ fa₂} {va : ObR {Xᵣ = Xᵣ} ga₁ ga₂} {ub : ObR {Xᵣ = Xᵣ} fb₁ fb₂} {vb : ObR {Xᵣ = Xᵣ} gb₁ gb₂}
         {uc : ObR {Xᵣ = Xᵣ} fc₁ fc₂} {vc : ObR {Xᵣ = Xᵣ} gc₁ gc₂}
         (Ua : coeO pa₁ pa₂ ua ≡ᶠ va) (Ub : coeO pb₁ pb₂ ub ≡ᶠ vb) (Uc : coeO pc₁ pc₂ uc ≡ᶠ vc)
         (Hab₁ : (λ x → H (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gb₁ x))) (Hab₂ : (λ x → K (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → K (ga₂ x) (gb₂ x)))
         (Hbc₁ : (λ x → H (fb₁ x) (fc₁ x)) ≡ᶠ (λ x → H (gb₁ x) (gc₁ x))) (Hbc₂ : (λ x → K (fb₂ x) (fc₂ x)) ≡ᶠ (λ x → K (gb₂ x) (gc₂ x)))
         (Hac₁ : (λ x → H (fa₁ x) (fc₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gc₁ x))) (Hac₂ : (λ x → K (fa₂ x) (fc₂ x)) ≡ᶠ (λ x → K (ga₂ x) (gc₂ x)))
         {s₁ : (x : X₁) → H (fb₁ x) (fc₁ x)} {s₂ : (x : X₂) → K (fb₂ x) (fc₂ x)}
         (sᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s₁ s₂)
         {t₁ : (x : X₁) → H (fa₁ x) (fb₁ x)} {t₂ : (x : X₂) → K (fa₂ x) (fb₂ x)}
         (tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t₁ t₂)
         (W₁ : (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ))
               ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₁) γ) (m (ga₁ γ) (gb₁ γ) (gc₁ γ) (coeᶠ (hap Hbc₁ γ) (s₁ γ)) (coeᶠ (hap Hab₁ γ) (t₁ γ)))))
         (W₂ : (λ γ → n (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ))
               ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₂) γ) (n (ga₂ γ) (gb₂ γ) (gc₂ γ) (coeᶠ (hap Hbc₂ γ) (s₂ γ)) (coeᶠ (hap Hab₂ γ) (t₂ γ)))))
       → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} W₁ W₂
              (λ x₁ x₂ xᵣ → compR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (sᴿ x₁ x₂ xᵣ) (tᴿ x₁ x₂ xᵣ))
         ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (symR Hac₁ Hac₂ {RA = λ y₁ y₂ yᵣ → homR (ua y₁ y₂ yᵣ) (uc y₁ y₂ yᵣ)}
                                               {RB = λ y₁ y₂ yᵣ → homR (va y₁ y₂ yᵣ) (vc y₁ y₂ yᵣ)}
                                               (hsR pa₁ pa₂ pc₁ pc₂ Ua Uc Hac₁ Hac₂)) x₁ x₂ xᵣ
                                     (m (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁)))
                                     (n (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))))
                               (compR (va x₁ x₂ xᵣ) (vb x₁ x₂ xᵣ) (vc x₁ x₂ xᵣ)
                                      (coeᶠ (hap5 (hsR pb₁ pb₂ pc₁ pc₂ Ub Uc Hbc₁ Hbc₂) x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᴿ x₁ x₂ xᵣ))
                                      (coeᶠ (hap5 (hsR pa₁ pa₂ pb₁ pb₂ Ua Ub Hab₁ Hab₂) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ))))
  ·[]R reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sᴿ tᴿ reflᶠ reflᶠ = reflᶠ

  ⟦_⟧Cᴿ : (Γ : Con) → I₁.⟦ Γ ⟧C → I₂.⟦ Γ ⟧C → Set
  ⟦_⟧Tᴿ : {Γ : Con} (A : Ty Γ) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
        → ⟦ Γ ⟧Cᴿ γ₁ γ₂ → I₁.⟦ A ⟧T γ₁ → I₂.⟦ A ⟧T γ₂ → Set
  ⟦_⟧oᴿ : {Γ : Con} (x : Obj Γ) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
        → ⟦ Γ ⟧Cᴿ γ₁ γ₂ → I₁.⟦ x ⟧o γ₁ ≡ I₂.⟦ x ⟧o γ₂
  ⟦_⟧Sᴿ : {Δ Γ : Con} (σ : Sub Δ Γ) {δ₁ : I₁.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C}
        → ⟦ Δ ⟧Cᴿ δ₁ δ₂ → ⟦ Γ ⟧Cᴿ (I₁.⟦ σ ⟧S δ₁) (I₂.⟦ σ ⟧S δ₂)
  ⟦_⟧tᴿ : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
          (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) → ⟦ A ⟧Tᴿ γᵣ (I₁.⟦ t ⟧t γ₁) (I₂.⟦ t ⟧t γ₂)

  oLᴿ    : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ)
         → coeO {Xᵣ = ⟦ Δ ⟧Cᴿ} (I₁.oL x σ) (I₂.oL x σ) (λ δ₁ δ₂ δᵣ → ⟦ x ⟧oᴿ (⟦ σ ⟧Sᴿ δᵣ)) ≡ᶠ (λ δ₁ δ₂ δᵣ → ⟦ x [ σ ]o ⟧oᴿ δᵣ)
  ⟦_⟧≈ᴿ  : {Γ : Con} {A B : Ty Γ} (e : A ≈ B)
         → _≡ᶠ_ {A = RelF ⟦ Γ ⟧Cᴿ I₁.⟦ A ⟧T I₂.⟦ A ⟧T}
                (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) (rx I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ))
  ⟦_⟧≈sᴿ : {Δ Γ : Con} {σ τ : Sub Δ Γ} (e : σ ≈s τ)
         → coeS {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ)
           ≡ᶠ (λ δ₁ δ₂ δᵣ → ⟦ τ ⟧Sᴿ δᵣ)
  ⟦_⟧≈tᴿ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (e : s ≈t t)
         → coeT {Xᵣ = ⟦ Γ ⟧Cᴿ} {R = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t (λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴿ γᵣ)
           ≡ᶠ (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ)

  ⟦ ε ⟧Cᴿ γ₁ γ₂     = ⊤
  ⟦ Γ ▷ A ⟧Cᴿ γ₁ γ₂ = ΣR ⟦ Γ ⟧Cᴿ (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) γ₁ γ₂
  ⟦ Γ ▷o ⟧Cᴿ γ₁ γ₂  = ΣR ⟦ Γ ⟧Cᴿ (λ γ₁ γ₂ γᵣ o₁ o₂ → o₁ ≡ o₂) γ₁ γ₂

  ⟦ hom a b ⟧Tᴿ γᵣ u₁ u₂   = homR (⟦ a ⟧oᴿ γᵣ) (⟦ b ⟧oᴿ γᵣ) u₁ u₂
  ⟦ Id A s t ⟧Tᴿ γᵣ p₁ p₂  = PathOver2 (⟦ A ⟧Tᴿ γᵣ) p₁ p₂ (⟦ s ⟧tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ)
  ⟦ IdV A a ⟧Tᴿ γᵣ q₁ q₂   = PathOver2 (⟦ A ⟧Tᴿ (fst γᵣ)) q₁ q₂ (⟦ a ⟧tᴿ (fst γᵣ)) (snd γᵣ)
  ⟦ Π A B ⟧Tᴿ {γ₁} {γ₂} γᵣ f₁ f₂ =
    (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂) → ⟦ B ⟧Tᴿ {γ₁ , a₁} {γ₂ , a₂} (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)
  ⟦ Πo B ⟧Tᴿ {γ₁} {γ₂} γᵣ f₁ f₂ =
    (o₁ o₂ : Ob) (p : o₁ ≡ o₂) → ⟦ B ⟧Tᴿ {γ₁ , o₁} {γ₂ , o₂} (γᵣ , p) (f₁ o₁) (f₂ o₂)
  ⟦ A [ σ ]T ⟧Tᴿ γᵣ        = ⟦ A ⟧Tᴿ (⟦ σ ⟧Sᴿ γᵣ)

  ⟦ oz ⟧oᴿ γᵣ    = snd γᵣ
  ⟦ os x ⟧oᴿ γᵣ  = ⟦ x ⟧oᴿ (fst γᵣ)
  ⟦ oso x ⟧oᴿ γᵣ = ⟦ x ⟧oᴿ (fst γᵣ)

  ⟦ id ⟧Sᴿ δᵣ       = δᵣ
  ⟦ ε ⟧Sᴿ δᵣ        = tt
  ⟦ σ ∘ τ ⟧Sᴿ δᵣ    = ⟦ σ ⟧Sᴿ (⟦ τ ⟧Sᴿ δᵣ)
  ⟦ wk ⟧Sᴿ δᵣ       = fst δᵣ
  ⟦ wko ⟧Sᴿ δᵣ      = fst δᵣ
  ⟦ σ , t ⟧Sᴿ δᵣ    = ⟦ σ ⟧Sᴿ δᵣ , ⟦ t ⟧tᴿ δᵣ
  ⟦ σ ,o a ⟧Sᴿ δᵣ   = ⟦ σ ⟧Sᴿ δᵣ , ⟦ a ⟧oᴿ δᵣ
  ⟦ σ ↑ ⟧Sᴿ δᵣ      = ⟦ σ ⟧Sᴿ (fst δᵣ) , snd δᵣ
  ⟦ σ ↑o ⟧Sᴿ δᵣ     = ⟦ σ ⟧Sᴿ (fst δᵣ) , snd δᵣ
  ⟦ reflV a ⟧Sᴿ δᵣ  = (δᵣ , ⟦ a ⟧tᴿ δᵣ) , refl

  ⟦ vz ⟧tᴿ γᵣ         = snd γᵣ
  ⟦ t [ σ ]t ⟧tᴿ γᵣ   = ⟦ t ⟧tᴿ (⟦ σ ⟧Sᴿ γᵣ)
  ⟦ lam t ⟧tᴿ γᵣ      = λ a₁ a₂ aᵣ → ⟦ t ⟧tᴿ (γᵣ , aᵣ)
  ⟦ unlam t ⟧tᴿ γᵣ    = ⟦ t ⟧tᴿ (fst γᵣ) _ _ (snd γᵣ)
  ⟦ lamo t ⟧tᴿ γᵣ     = λ o₁ o₂ p → ⟦ t ⟧tᴿ (γᵣ , p)
  ⟦ unlamo t ⟧tᴿ γᵣ   = ⟦ t ⟧tᴿ (fst γᵣ) _ _ (snd γᵣ)
  ⟦ rfl a ⟧tᴿ γᵣ      = refl
  ⟦ Jc {A = A} {a = a} C {D} eD d ⟧tᴿ {γ₁} {γ₂} γᵣ =
    JR (⟦ A ⟧Tᴿ (fst (fst γᵣ))) (⟦ a ⟧tᴿ (fst (fst γᵣ)))
       (λ z r → I₁.⟦ C ⟧T ((fst (fst γ₁) , z) , r)) (λ z r → I₂.⟦ C ⟧T ((fst (fst γ₂) , z) , r))
       (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → ⟦ C ⟧Tᴿ {(fst (fst γ₁) , z₁) , r₁} {(fst (fst γ₂) , z₂) , r₂} ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁ c₂)
       -- the base case at C's own relation at reflV a, written reduced,
       -- so that the call is on C (as Interp's Jc clause does)
       (coeᶠ (hap5 {R = λ x₁ x₂ xᵣ → ⟦ D ⟧Tᴿ xᵣ}
                   {R' = rx I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈
                            (λ x₁ x₂ xᵣ → ⟦ C ⟧Tᴿ {(x₁ , I₁.⟦ a ⟧t x₁) , refl} {(x₂ , I₂.⟦ a ⟧t x₂) , refl}
                                                 ((xᵣ , ⟦ a ⟧tᴿ xᵣ) , refl))}
                   ⟦ eD ⟧≈ᴿ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)) (I₁.⟦ d ⟧t (fst (fst γ₁))) (I₂.⟦ d ⟧t (fst (fst γ₂))))
             (⟦ d ⟧tᴿ (fst (fst γᵣ))))
       (snd γ₁) (snd γ₂) (snd γᵣ)
  ⟦ coe e t ⟧tᴿ {γ₁} {γ₂} γᵣ = coeᶠ (hap5 ⟦ e ⟧≈ᴿ γ₁ γ₂ γᵣ (I₁.⟦ t ⟧t γ₁) (I₂.⟦ t ⟧t γ₂)) (⟦ t ⟧tᴿ γᵣ)
  ⟦ _·_ {a = a} {b} {c} s t ⟧tᴿ γᵣ = compR (⟦ a ⟧oᴿ γᵣ) (⟦ b ⟧oᴿ γᵣ) (⟦ c ⟧oᴿ γᵣ) (⟦ s ⟧tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ)

  oLᴿ x id                  = reflᶠ
  oLᴿ x (_∘_ {Δ = Δ} {Θ} σ τ) = oTrR {Yᵣ = ⟦ Θ ⟧Cᴿ} {Xᵣ = ⟦ Δ ⟧Cᴿ} I₁.⟦ τ ⟧S I₂.⟦ τ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ τ ⟧Sᴿ δᵣ) (I₁.oL x σ) (I₂.oL x σ)
                                   (I₁.oL (x [ σ ]o) τ) (I₂.oL (x [ σ ]o) τ) (oLᴿ x σ) (oLᴿ (x [ σ ]o) τ)
  oLᴿ x wk                  = reflᶠ
  oLᴿ x wko                 = reflᶠ
  oLᴿ (os x) (σ , t)        = oLᴿ x σ
  oLᴿ oz (σ ,o a)           = reflᶠ
  oLᴿ (oso x) (σ ,o a)      = oLᴿ x σ
  oLᴿ (os x) (_↑ {Δ = Δ} {A = A} σ) = oApR {Yᵣ = ⟦ Δ ▷ A [ σ ]T ⟧Cᴿ} {Xᵣ = ⟦ Δ ⟧Cᴿ} fst fst (λ _ _ yᵣ → fst yᵣ) (I₁.oL x σ) (I₂.oL x σ) (oLᴿ x σ)
  oLᴿ oz (σ ↑o)             = reflᶠ
  oLᴿ (oso x) (_↑o {Δ = Δ} σ) = oApR {Yᵣ = ⟦ Δ ▷o ⟧Cᴿ} {Xᵣ = ⟦ Δ ⟧Cᴿ} fst fst (λ _ _ yᵣ → fst yᵣ) (I₁.oL x σ) (I₂.oL x σ) (oLᴿ x σ)
  oLᴿ (os (os x)) (reflV a) = reflᶠ

  ⟦ refl≈ ⟧≈ᴿ          = reflᶠ
  ⟦ sym≈ e ⟧≈ᴿ         = symR I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ
  ⟦ tr≈ {A = A} {B} {C} e e' ⟧≈ᴿ =
    trR I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ}
        {RC = λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ
  ⟦ []≈ {A = A} {B} {σ} e ⟧≈ᴿ =
    subR I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ}
         {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
  ⟦ [≈s] {A = A} e ⟧≈ᴿ = sR I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ
  ⟦ [id] ⟧≈ᴿ           = reflᶠ
  ⟦ [∘] ⟧≈ᴿ            = reflᶠ
  ⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ =
    hsR (I₁.oL a σ) (I₂.oL a σ) (I₁.oL b σ) (I₂.oL b σ) (oLᴿ a σ) (oLᴿ b σ)
        (I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈)
  ⟦ Id[] ⟧≈ᴿ           = reflᶠ
  ⟦ IdV[] ⟧≈ᴿ          = reflᶠ
  ⟦ Π[] ⟧≈ᴿ            = reflᶠ
  ⟦ Πo[] ⟧≈ᴿ           = reflᶠ
  ⟦ IdV↑ ⟧≈ᴿ           = reflᶠ
  ⟦ IdC e es et ⟧≈ᴿ    = lazyᶠ (IdCR I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ I₁.⟦ es ⟧≈t I₂.⟦ es ⟧≈t ⟦ es ⟧≈tᴿ
                                     I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t ⟦ et ⟧≈tᴿ I₁.⟦ IdC e es et ⟧≈ I₂.⟦ IdC e es et ⟧≈)
  ⟦ ΠC {A = A} {A'} {B} {B'} d e ⟧≈ᴿ =
    ΠCR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RA' = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} ⟦ d ⟧≈ᴿ
        (subR I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ δᵣ) I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈
              {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} ⟦ d ⟧≈ᴿ)
        I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ} ⟦ e ⟧≈ᴿ
        I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈
  ⟦ ΠoC {B = B} {B'} e ⟧≈ᴿ =
    ΠoCR I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ} ⟦ e ⟧≈ᴿ
  ⟦ refl≈s ⟧≈sᴿ        = reflᶠ
  ⟦ sym≈s {Δ} {Γ} e ⟧≈sᴿ = symS {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ
  ⟦ tr≈s {Δ} {Γ} e e' ⟧≈sᴿ = trS {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s ⟦ e ⟧≈sᴿ ⟦ e' ⟧≈sᴿ
  ⟦ ∘C {Γ} {Δ} {Θ} e e' ⟧≈sᴿ = ∘CR {Xᵣ = ⟦ Θ ⟧Cᴿ} {Yᵣ = ⟦ Δ ⟧Cᴿ} {Zᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s ⟦ e' ⟧≈sᴿ
                              I₁.⟦ ∘C e e' ⟧≈s I₂.⟦ ∘C e e' ⟧≈s
  ⟦ id∘ ⟧≈sᴿ           = reflᶠ
  ⟦ ∘id ⟧≈sᴿ           = reflᶠ
  ⟦ ∘∘ ⟧≈sᴿ            = reflᶠ
  ⟦ wk∘, ⟧≈sᴿ          = reflᶠ
  ⟦ wko∘,o ⟧≈sᴿ        = reflᶠ
  ⟦ ,∘ ⟧≈sᴿ            = reflᶠ
  ⟦ ,o∘ {Γ} {Δ} {Θ} {σ = σ} {a} {τ} ⟧≈sᴿ =
    ,o∘R {Xᵣ = ⟦ Θ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} (λ γ → I₁.⟦ σ ⟧S (I₁.⟦ τ ⟧S γ)) (λ γ → I₂.⟦ σ ⟧S (I₂.⟦ τ ⟧S γ)) (λ θ₁ θ₂ θᵣ → ⟦ σ ⟧Sᴿ (⟦ τ ⟧Sᴿ θᵣ))
         (I₁.oL a τ) (I₂.oL a τ) (oLᴿ a τ)
  ⟦ η ⟧≈sᴿ             = reflᶠ
  ⟦ ηo ⟧≈sᴿ            = reflᶠ
  ⟦ εη ⟧≈sᴿ            = reflᶠ
  ⟦ ,C {Γ} {Δ} {A = A} e et ⟧≈sᴿ =
    lazyᶠ (,CR {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ
               I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t ⟦ et ⟧≈tᴿ I₁.⟦ ,C {A = A} e et ⟧≈s I₂.⟦ ,C {A = A} e et ⟧≈s)
  ⟦ ,oC {Γ} {Δ} {a = a} e ⟧≈sᴿ = ,oCR {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (λ δ₁ δ₂ δᵣ → ⟦ a ⟧oᴿ δᵣ)
  ⟦ ↑-def ⟧≈sᴿ         = reflᶠ
  ⟦ ↑o-def ⟧≈sᴿ        = reflᶠ
  ⟦ reflV≈ {Γ} {a = a} E ⟧≈sᴿ =
    reflVR {Xᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ a ⟧t I₂.⟦ a ⟧t (λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴿ γᵣ) I₁.⟦ E ⟧≈ I₂.⟦ E ⟧≈ ⟦ E ⟧≈ᴿ
           I₁.⟦ reflV≈ {a = a} E ⟧≈s I₂.⟦ reflV≈ {a = a} E ⟧≈s
  ⟦ refl≈t ⟧≈tᴿ        = reflᶠ
  ⟦ sym≈t {Γ} {A} e ⟧≈tᴿ = symT {Xᵣ = ⟦ Γ ⟧Cᴿ} {R = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ
  ⟦ tr≈t {Γ} {A} e e' ⟧≈tᴿ =
    trT {Xᵣ = ⟦ Γ ⟧Cᴿ} {R = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e ⟧≈tᴿ ⟦ e' ⟧≈tᴿ
  ⟦ coe-irr {Γ} {A} {B} e e' {t} ⟧≈tᴿ =
    coeIrrR {Xᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e ⟧≈ I₂.⟦ e' ⟧≈ {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ
            (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ) I₁.⟦ coe-irr e e' {t} ⟧≈t I₂.⟦ coe-irr e e' {t} ⟧≈t
  ⟦ coe-refl ⟧≈tᴿ      = reflᶠ
  ⟦ coe-coe {Γ} {A} {B} {C} {e} {e'} {t} ⟧≈tᴿ =
    coeCoeR {Xᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ {RC = (λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴿ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)}
            ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ)
            I₁.⟦ coe-coe {e = e} {e'} {t} ⟧≈t I₂.⟦ coe-coe {e = e} {e'} {t} ⟧≈t
  ⟦ coeC {Γ} {A} {B} {e} e' ⟧≈tᴿ =
    coeCR {Xᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ)} ⟦ e ⟧≈ᴿ I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴿ
  ⟦ []tC {Γ} {Δ} {A} {σ = σ} e ⟧≈tᴿ =
    []tCR {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) {R = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)}
          I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ
  ⟦ [≈s]t {Γ} {Δ} {A} {t} e ⟧≈tᴿ =
    subtR {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) I₁.⟦ t ⟧t I₂.⟦ t ⟧t (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ)
          I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ I₁.⟦ [≈s]t {A = A} {t} e ⟧≈t I₂.⟦ [≈s]t {A = A} {t} e ⟧≈t
  ⟦ [id]t ⟧≈tᴿ         = reflᶠ
  ⟦ [∘]t ⟧≈tᴿ          = reflᶠ
  ⟦ vz[,] ⟧≈tᴿ         = reflᶠ
  ⟦ coe[] {Γ} {Δ} {A} {B} {e} {t} {σ} ⟧≈tᴿ =
    coe[]R {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
           {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} ⟦ e ⟧≈ᴿ (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ)
           I₁.⟦ coe[] {e = e} {t} {σ} ⟧≈t I₂.⟦ coe[] {e = e} {t} {σ} ⟧≈t
  ⟦ ·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ} ⟧≈tᴿ =
    ·[]R {Xᵣ = ⟦ Δ ⟧Cᴿ} (I₁.oL a σ) (I₂.oL a σ) (I₁.oL b σ) (I₂.oL b σ) (I₁.oL c σ) (I₂.oL c σ) (oLᴿ a σ) (oLᴿ b σ) (oLᴿ c σ)
         I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₁.⟦ hom[] {a = b} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = b} {c} {σ} ⟧≈
         I₁.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {c} {σ} ⟧≈
         (λ δ₁ δ₂ δᵣ → ⟦ s ⟧tᴿ (⟦ σ ⟧Sᴿ δᵣ)) (λ δ₁ δ₂ δᵣ → ⟦ t ⟧tᴿ (⟦ σ ⟧Sᴿ δᵣ))
         I₁.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t I₂.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t
  ⟦ ·C {Γ} {a} {b} {c} e e' ⟧≈tᴿ =
    ·CR {Xᵣ = ⟦ Γ ⟧Cᴿ} (λ γ₁ γ₂ γᵣ → ⟦ a ⟧oᴿ γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ b ⟧oᴿ γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ c ⟧oᴿ γᵣ)
        I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴿ I₁.⟦ ·C e e' ⟧≈t I₂.⟦ ·C e e' ⟧≈t
  ⟦ rfl[] ⟧≈tᴿ         = reflᶠ
  ⟦ Jcβ ⟧≈tᴿ           = reflᶠ
  ⟦ JN {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed ⟧≈tᴿ =
    JNR {Δᵣ = ⟦ Δ ⟧Cᴿ} {Γᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ)
        {FA₁ = I₁.⟦ A ⟧T} {FA₂ = I₂.⟦ A ⟧T} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} (λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴿ γᵣ)
        {FC₁ = I₁.⟦ C ⟧T} {FC₂ = I₂.⟦ C ⟧T} {RC = λ ρ₁ ρ₂ ρᵣ → ⟦ C ⟧Tᴿ ρᵣ}
        {FD₁ = I₁.⟦ D ⟧T} {FD₂ = I₂.⟦ D ⟧T} {RD = λ γ₁ γ₂ γᵣ → ⟦ D ⟧Tᴿ γᵣ}
        I₁.⟦ e₀ ⟧≈ I₂.⟦ e₀ ⟧≈ ⟦ e₀ ⟧≈ᴿ (λ γ₁ γ₂ γᵣ → ⟦ d ⟧tᴿ γᵣ)
        {FA₁' = I₁.⟦ A' ⟧T} {FA₂' = I₂.⟦ A' ⟧T} {RA' = λ δ₁ δ₂ δᵣ → ⟦ A' ⟧Tᴿ δᵣ}
        {a₁' = I₁.⟦ a' ⟧t} {a₂' = I₂.⟦ a' ⟧t} {a'ᴿ = λ δ₁ δ₂ δᵣ → ⟦ a' ⟧tᴿ δᵣ}
        {FC₁' = I₁.⟦ C' ⟧T} {FC₂' = I₂.⟦ C' ⟧T} {RC' = λ ρ₁ ρ₂ ρᵣ → ⟦ C' ⟧Tᴿ ρᵣ}
        {FD₁' = I₁.⟦ D' ⟧T} {FD₂' = I₂.⟦ D' ⟧T} {RD' = λ δ₁ δ₂ δᵣ → ⟦ D' ⟧Tᴿ δᵣ}
        I₁.⟦ e₀' ⟧≈ I₂.⟦ e₀' ⟧≈ ⟦ e₀' ⟧≈ᴿ {d₁' = I₁.⟦ d' ⟧t} {d₂' = I₂.⟦ d' ⟧t} {d'ᴿ = λ δ₁ δ₂ δᵣ → ⟦ d' ⟧tᴿ δᵣ}
        I₁.⟦ eA ⟧≈ I₂.⟦ eA ⟧≈ ⟦ eA ⟧≈ᴿ I₁.⟦ ea ⟧≈t I₂.⟦ ea ⟧≈t ⟦ ea ⟧≈tᴿ
        I₁.⟦ X ⟧≈ I₂.⟦ X ⟧≈ ⟦ X ⟧≈ᴿ I₁.⟦ Y ⟧≈ I₂.⟦ Y ⟧≈ ⟦ Y ⟧≈ᴿ
        I₁.⟦ eC ⟧≈ I₂.⟦ eC ⟧≈ ⟦ eC ⟧≈ᴿ I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈ ⟦ eD ⟧≈ᴿ I₁.⟦ ed ⟧≈t I₂.⟦ ed ⟧≈t ⟦ ed ⟧≈tᴿ
        I₁.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
        I₂.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
  ⟦ rflC {Γ} {A} {B} e p ⟧≈tᴿ =
    rflCR {Xᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ)} ⟦ e ⟧≈ᴿ I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t ⟦ p ⟧≈tᴿ
          I₁.⟦ IdC e p p ⟧≈ I₂.⟦ IdC e p p ⟧≈ I₁.⟦ rflC e p ⟧≈t I₂.⟦ rflC e p ⟧≈t
  ⟦ unlam-lam ⟧≈tᴿ     = reflᶠ
  ⟦ lam-unlam ⟧≈tᴿ     = reflᶠ
  ⟦ unlamo-lamo ⟧≈tᴿ   = reflᶠ
  ⟦ lamo-unlamo ⟧≈tᴿ   = reflᶠ
  ⟦ lam[] ⟧≈tᴿ         = reflᶠ
  ⟦ lamo[] ⟧≈tᴿ        = reflᶠ
  ⟦ unlam[] ⟧≈tᴿ       = reflᶠ
  ⟦ unlamo[] ⟧≈tᴿ      = reflᶠ
  ⟦ unlam-ΠC {Γ} {A} {A'} {B} {B'} d e e' {s} ⟧≈tᴿ =
    unlamΠCR {Xᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA' = (λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} ⟦ d ⟧≈ᴿ
      (subR I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ δᵣ) I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈
            {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ)} ⟦ d ⟧≈ᴿ)
      (subR I₁.⟦ wk {A = A'} ⟧S I₂.⟦ wk {A = A'} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A'} ⟧Sᴿ δᵣ) I₁.⟦ sym≈ d ⟧≈ I₂.⟦ sym≈ d ⟧≈
            {RA = (λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} (symR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ))
      I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} ⟦ e ⟧≈ᴿ
      I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ ⟦ e' ⟧≈ᴿ I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈ (λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴿ γᵣ)
      I₁.⟦ unlam-ΠC d e e' {s} ⟧≈t I₂.⟦ unlam-ΠC d e e' {s} ⟧≈t
  ⟦ unlamo-ΠoC {Γ} {B} {B'} e {s} ⟧≈tᴿ =
    unlamoΠoCR {Xᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} ⟦ e ⟧≈ᴿ
               (λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴿ γᵣ) I₁.⟦ unlamo-ΠoC e {s} ⟧≈t I₂.⟦ unlamo-ΠoC e {s} ⟧≈t
  ⟦ lamC {Γ} {A} {B} e ⟧≈tᴿ =
    lamCR {Xᵣ = ⟦ Γ ⟧Cᴿ} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ
  ⟦ unlamC {Γ} {A} {B} e ⟧≈tᴿ =
    unlamCR {Xᵣ = ⟦ Γ ⟧Cᴿ} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ
  ⟦ lamoC {Γ} {B} e ⟧≈tᴿ =
    lamoCR {Xᵣ = ⟦ Γ ⟧Cᴿ} {RB = λ xo₁ xo₂ xoᵣ → ⟦ B ⟧Tᴿ xoᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ
  ⟦ unlamoC {Γ} {B} e ⟧≈tᴿ =
    unlamoCR {Xᵣ = ⟦ Γ ⟧Cᴿ} {RB = λ xo₁ xo₂ xoᵣ → ⟦ B ⟧Tᴿ xoᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ
