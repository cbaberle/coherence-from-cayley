{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The interpretation of the translated J is a double J, on a path and on the
-- path over it that the translation adds.
--
--   JG-β : ⟦ JG C eD d p T â C' … d̂ ⟧t (pt z q t q̂)
--          ≅ᶠ DJ (λ z → ⟦ T ⟧T (γ , z)) (⟦ â ⟧t γ) Mot d₀ z q t q̂
--
-- for any base d₀ with d₀ ≅ᶠ ⟦ d̂ ⟧t γ: at a point of the translated based
-- path space (z, a path q from a, t over z, a path q̂ from â to t
-- transported back along q), the translated J is the semantic double J (DJ
-- in Evaluation.OuterFunext) with motive Mot, the interpretation of C' at
-- the point and at the value of the J being translated.
--
-- The proof needs function extensionality for outer equality
-- (Evaluation.OuterFunext), and works with the lazy coercions of Syntax.Base
-- unfolded: there the translated J is judgmentally Jstd M B q t q̂ with DJ's
-- motive, and only its base B differs from DJ's, by coercions under the two
-- binders of the inner J.  Those are removed pointwise (funext≅ᶠ₂, Jstd≅):
-- the coercion of JBase, peeled with its conversion found by unfolding JBase
-- syntactically (peelT, so spelled exactly), then that of coeG (coeG-β in
-- Evaluation.GenericConstructors).  The point and the motive are defined
-- inside the unfolding block, since Agda does not unfold in type signatures,
-- and the statement needs them only as names.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.GenericJ where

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
open import Cayley.Correctness.Evaluation.OuterFunext
open import Cayley.Correctness.Evaluation.GenericConstructors

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m using (coeG-β ; IdVT-β)

  -- A coercion of a term, peeled, with the conversion and the term found
  -- by unfolding the given term (so spelled exactly as it is).
  peelT : {Γ : Con} {A B : Ty Γ} (t : Tm Γ B) (E : A ≈ B) (x : Tm Γ A) → t ≡ˢ coe E x
        → (γ : ⟦ Γ ⟧C) → ⟦ t ⟧t γ ≅ᶠ ⟦ x ⟧t γ
  peelT .(coe E x) E x reflˢ γ = coe≅ᶠ (hap ⟦ E ⟧≈ γ) (⟦ x ⟧t γ)

  module JGB {Γ X : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ}
             (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
             (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
             (C' : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T
                       ▷ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T))
             (natR : (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) ∘ SReflG a p T â ≈s reflV a ∘ p)
             (eN : C [ reflV a ]T [ p ]T ≈ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T [ SReflG a p T â ]T)
             (TD : Ty (X ▷ D [ p ]T)) (ÊD : TD ≈ C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ cc ([]≈ eD) ]T)
             (d̂ : Tm X (TD [ ⟨ d [ p ]t ⟩ ]T)) (γ : ⟦ X ⟧C) where

    opaque
      unfolding IdTr.IdT IdTr.IdT-β lazyᶠ IdVT-β

      pt : (z : ⟦ A ⟧T (⟦ p ⟧S γ)) (q : ⟦ a ⟧t (⟦ p ⟧S γ) ≡ z) (t : ⟦ T ⟧T (γ , z))
              (q̂ : ⟦ â ⟧t γ ≡ trJ (λ z' → ⟦ T ⟧T (γ , z')) (symJ q) t)
            → ⟦ X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T ⟧C
      pt z q t q̂ = (((γ , z) , t) , q) , q̂

      Mot : (z : ⟦ A ⟧T (⟦ p ⟧S γ)) (q : ⟦ a ⟧t (⟦ p ⟧S γ) ≡ z) (t : ⟦ T ⟧T (γ , z))
          → ⟦ â ⟧t γ ≡ trJ (λ z' → ⟦ T ⟧T (γ , z')) (symJ q) t → Set
      Mot z q t q̂ = ⟦ C' ⟧T ((pt z q t q̂ , ⟦ Jc C eD d [ _↑ {A = IdV A a} (p ↑ ∘ wk {A = T}) ∘ wk {A = IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T} ]t ⟧t (pt z q t q̂)))

      JG-β : (d₀ : Mot (⟦ a ⟧t (⟦ p ⟧S γ)) refl (⟦ â ⟧t γ) refl) → d₀ ≅ᶠ ⟦ d̂ ⟧t γ
           → (z : ⟦ A ⟧T (⟦ p ⟧S γ)) (q : ⟦ a ⟧t (⟦ p ⟧S γ) ≡ z) (t : ⟦ T ⟧T (γ , z))
             (q̂ : ⟦ â ⟧t γ ≡ trJ (λ z' → ⟦ T ⟧T (γ , z')) (symJ q) t)
           → ⟦ JG C eD d p T â C' natR eN TD ÊD d̂ ⟧t (pt z q t q̂)
             ≅ᶠ DJ (λ z' → ⟦ T ⟧T (γ , z')) (⟦ â ⟧t γ) Mot d₀ z q t q̂
      JG-β d₀ e z q t q̂ =
        JΠ≅ (funext≅ᶠ₂ λ t' q̂' →
               Jstd≅ reflᶠ
                 (≅ᶠ-tr (peelT (JBase C eD d p (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) (SReflG a p T â) C' natR eN
                                      (coeG eD d p TD (C' [ (SReflG a p T â ↑) ∘ (wk , coe ([]≈ eN) vz) ]T) ÊD d̂))
                               _ _ reflˢ γ)
                        (≅ᶠ-tr (coeG-β eD d p TD (C' [ (SReflG a p T â ↑) ∘ (wk , coe ([]≈ eN) vz) ]T) ÊD d̂
                                       γ)
                               (≅ᶠ-sym e)))
                 q̂')
            q t q̂

      -- The same at a literal point, whose last component has the type
      -- the context gives it (with the lazy coercions), converted into
      -- DJ's by Evaluation.GenericConstructors.IdVT-β.
      JG-β' : (d₀ : Mot (⟦ a ⟧t (⟦ p ⟧S γ)) refl (⟦ â ⟧t γ) refl) → d₀ ≅ᶠ ⟦ d̂ ⟧t γ
            → (z : ⟦ A ⟧T (⟦ p ⟧S γ)) (q : ⟦ a ⟧t (⟦ p ⟧S γ) ≡ z) (t : ⟦ T ⟧T (γ , z))
              (q̂ : ⟦ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T ⟧T (((γ , z) , t) , q))
            → ⟦ JG C eD d p T â C' natR eN TD ÊD d̂ ⟧t ((((γ , z) , t) , q) , q̂)
              ≅ᶠ DJ (λ z' → ⟦ T ⟧T (γ , z')) (⟦ â ⟧t γ) Mot d₀ z q t (coeᶠ (IdVT-β T (a [ p ]t) â γ z t q) q̂)
      JG-β' d₀ e z q t q̂ = JG-β d₀ e z q t (coeᶠ (IdVT-β T (a [ p ]t) â γ z t q) q̂)

      -- The same for a term x syntactically equal to the translated J.
      JG-βᵛ : (d₀ : Mot (⟦ a ⟧t (⟦ p ⟧S γ)) refl (⟦ â ⟧t γ) refl) → d₀ ≅ᶠ ⟦ d̂ ⟧t γ
            → {U : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T)}
              (x : Tm (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T) U)
            → x ≅ᵗ JG C eD d p T â C' natR eN TD ÊD d̂
            → (z : ⟦ A ⟧T (⟦ p ⟧S γ)) (q : ⟦ a ⟧t (⟦ p ⟧S γ) ≡ z) (t : ⟦ T ⟧T (γ , z))
              (q̂ : ⟦ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T ⟧T (((γ , z) , t) , q))
            → ⟦ x ⟧t ((((γ , z) , t) , q) , q̂)
              ≅ᶠ DJ (λ z' → ⟦ T ⟧T (γ , z')) (⟦ â ⟧t γ) Mot d₀ z q t (coeᶠ (IdVT-β T (a [ p ]t) â γ z t q) q̂)
      JG-βᵛ d₀ e .(JG C eD d p T â C' natR eN TD ÊD d̂) reflᵗ z q t q̂ = JG-β' d₀ e z q t q̂
