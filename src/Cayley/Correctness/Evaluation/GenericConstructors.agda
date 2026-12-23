{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The interpretation of every constructor of the translation other than J,
-- computed at generic arguments.
--
-- Every clause of 𝒞 is one application of a generic constructor
-- (Translation.Generic and Translation.Kernel); here each constructor is
-- computed as a semantic expression in the interpretations of its arguments:
--
--   * types, by reflᶠ: the translated Π-type at f is
--     (a : A) (â : ⟦TA⟧ (γ , a)) → ⟦TB⟧ (… , f a) (TΠ-β), the same over
--     objects with a world (TΠo-β), and the translated based path type
--     at q is â ≡ t transported back along q (IdVT-β);
--   * terms, up to _≅ᶠ_ (coercions removed by K): a variable is its
--     translation (vzG-β), substitution is evaluation at the translated
--     substitution (subG-β), a coercion is its argument (coeG-β), rfl is
--     refl (rflG-β), λ is λ over the argument and its translation
--     (lamG-β, lamoG-β, by reflexivity), and application applies the
--     translated function to both (unlamG-β, unlamoG-β).
--
-- The substitution constructors (SPairG, SPairoG, SLiftoG) are tuples by
-- definition, so their interpretations are tuples judgmentally, with
-- coercions in the components; they need no lemma.  The translation of J
-- (JG) is in Evaluation.GenericJ: its interpretation carries coercions along
-- generic conversions inside the motives of two nested J's, which K cannot
-- remove under a binder.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.GenericConstructors where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic

module EvG {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  ----------------------------------------------------------------------
  -- Types (homT-β and IdT-β are in Evaluation.Generic).

  opaque
    unfolding lazyᶠ
    TΠ-β : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (p : Sub X Γ)
           (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
           (γ : ⟦ X ⟧C) (f : ⟦ Π A B [ p ]T ⟧T γ)
         → ⟦ ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T ⟧T (γ , f)
           ≡ᶠ ((a : ⟦ A ⟧T (⟦ p ⟧S γ)) (â : ⟦ TA ⟧T (γ , a)) → ⟦ TB ⟧T (((γ , a) , â) , f a))
    TΠ-β p TA TB γ f = reflᶠ

    TΠo-β : {Γ X : Con} {B : Ty (Γ ▷o)} (p : Sub X Γ) (y : Obj X)
            (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
            (γ : ⟦ X ⟧C) (f : ⟦ Πo B [ p ]T ⟧T γ)
          → ⟦ ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T ⟧T (γ , f)
            ≡ᶠ ((o : Ob) (ô : H (⟦ y ⟧o γ) o) → ⟦ TB ⟧T (((γ , o) , ô) , f o))
    TΠo-β p y TB γ f = reflᶠ

  opaque
    unfolding IdTr.IdT lazyᶠ
    IdVT-β : {X : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T))
             (γ : ⟦ X ⟧C) (a : ⟦ A₀ ⟧T γ) (t : ⟦ T₀ ⟧T (γ , a)) (q : ⟦ a₀ ⟧t γ ≡ a)
           → ⟦ IdVTr.IdVT T₀ a₀ â ⟧T ((((γ , a) , t)) , q)
             ≡ᶠ (⟦ â ⟧t γ ≡ trJ (λ z → ⟦ T₀ ⟧T (γ , z)) (symJ q) t)
    IdVT-β T₀ a₀ â γ a t q = reflᶠ

  ----------------------------------------------------------------------
  -- Terms (compT-β is in Evaluation.Generic).

  opaque
    unfolding lazyᶠ
    vzG-β : {Γ X : Con} (A : Ty Γ) (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T))
            (e : A [ wk ]T [ p ↑ ∘ wk {A = T} ]T ≈ A [ p ]T [ wk ∘ wk {A = T} ]T)
            (γ : ⟦ X ⟧C) (a : ⟦ A ⟧T (⟦ p ⟧S γ)) (â : ⟦ T ⟧T (γ , a))
          → ⟦ vzG A p T e ⟧t ((γ , a) , â) ≅ᶠ â
    vzG-β A p T e γ a â = coe≅ᶠ _ _

    subG-β : {Γ Δ X Y : Con} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) (p : Sub X Γ) (p' : Sub Y Δ) (T : Ty (X ▷ A [ p ]T))
             (ρ : Sub Y X) (e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T) (nσ : p ∘ ρ ≈s σ ∘ p')
             (t̂ : Tm X (T [ ⟨ t [ p ]t ⟩ ]T)) (γ : ⟦ Y ⟧C)
           → ⟦ subG t σ p p' T ρ e nσ t̂ ⟧t γ ≅ᶠ ⟦ t̂ ⟧t (⟦ ρ ⟧S γ)
    subG-β t σ p p' T ρ e nσ t̂ γ = coe≅ᶠ _ _

    coeG-β : {Γ X : Con} {A B : Ty Γ} (e : A ≈ B) (t : Tm Γ A) (p : Sub X Γ)
             (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ B [ p ]T)) (Ê : TA ≈ TB [ cc ([]≈ e) ]T)
             (t̂ : Tm X (TA [ ⟨ t [ p ]t ⟩ ]T)) (γ : ⟦ X ⟧C)
           → ⟦ coeG e t p TA TB Ê t̂ ⟧t γ ≅ᶠ ⟦ t̂ ⟧t γ
    coeG-β e t p TA TB Ê t̂ γ = coe≅ᶠ _ _

    rflG-β : {Γ X : Con} {A : Ty Γ} (a : Tm Γ A) (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
             (γ : ⟦ X ⟧C)
           → ⟦ rflG a p T â ⟧t γ ≅ᶠ refl {x = ⟦ â ⟧t γ}
    rflG-β a p T â γ = coe≅ᶠ _ _

    lamG-β : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm (Γ ▷ A) B) (p : Sub X Γ)
             (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
             (t̂ : Tm (X ▷ A [ p ]T ▷ TA) (TB [ ⟨ t [ p ↑ ∘ wk ]t ⟩ ]T)) (γ : ⟦ X ⟧C)
           → ⟦ lamG t p TA TB t̂ ⟧t γ ≅ᶠ (λ (a : ⟦ A ⟧T (⟦ p ⟧S γ)) (â : ⟦ TA ⟧T (γ , a)) → ⟦ t̂ ⟧t ((γ , a) , â))
    lamG-β t p TA TB t̂ γ = hᶠ reflᶠ reflᶠ

    unlamG-β : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm Γ (Π A B)) (p : Sub X Γ)
               (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
               (t̂ : Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ t [ p ]t ⟩ ]T))
               (γ : ⟦ X ⟧C) (a : ⟦ A ⟧T (⟦ p ⟧S γ)) (â : ⟦ TA ⟧T (γ , a))
             → ⟦ unlamG t p TA TB t̂ ⟧t ((γ , a) , â) ≅ᶠ ⟦ t̂ ⟧t γ a â
    unlamG-β t p TA TB t̂ γ a â = coe≅ᶠ _ _

    lamoG-β : {Γ X : Con} {B : Ty (Γ ▷o)} (t : Tm (Γ ▷o) B) (p : Sub X Γ) (y : Obj X)
              (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
              (t̂ : Tm (X ▷o ▷ hom (oso y) oz) (TB [ ⟨ t [ p ↑o ∘ wk ]t ⟩ ]T)) (γ : ⟦ X ⟧C)
            → ⟦ lamoG t p y TB t̂ ⟧t γ ≅ᶠ (λ (o : Ob) (ô : H (⟦ y ⟧o γ) o) → ⟦ t̂ ⟧t ((γ , o) , ô))
    lamoG-β t p y TB t̂ γ = hᶠ reflᶠ reflᶠ

    unlamoG-β : {Γ X : Con} {B : Ty (Γ ▷o)} (t : Tm Γ (Πo B)) (p : Sub X Γ) (y : Obj X)
                (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
                (t̂ : Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ t [ p ]t ⟩ ]T))
                (γ : ⟦ X ⟧C) (o : Ob) (ô : H (⟦ y ⟧o γ) o)
              → ⟦ unlamoG t p y TB t̂ ⟧t ((γ , o) , ô) ≅ᶠ ⟦ t̂ ⟧t γ o ô
    unlamoG-β t p y TB t̂ γ o ô = coe≅ᶠ _ _
