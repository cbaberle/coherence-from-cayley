{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The computation rules of the interpreted translation, in a form that can
-- be chained along the syntax of a term.
--
-- A β-lemma says what the interpretation of one generic constructor is,
-- in terms of the interpretations of its arguments.  To compute the
-- interpretation of a translated term, the lemmas are chained along its
-- syntax; but the next lemma's syntactic arguments cannot be recovered
-- from the previous lemma's semantic result (⟦_⟧ is not injective).  So
-- each lemma here
--
--   * finds its syntactic arguments by matching the given term against
--     the constructor (_≅ᵗ_, heterogeneous in the term's type, so that
--     the caller's spelling of the type is kept), and
--   * hands the subterm to a continuation, as a variable with a syntactic
--     equation, which the next lemma matches.
--
-- The lemmas are coeGᵏ, subGᵏ (and subGᵛ, which hands over the substitution
-- too), vzGᵏ, rflGᵏ, and JGᵏ (the translated J at any point, by JG-β' in
-- Evaluation.GenericJ, with the base JGK.base₀ of the translated J itself);
-- stop ends a chain; and pairᵛ is a view of a translated pair (SPairG) whose
-- components are handed over as variables.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.Chaining where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.OuterFunext
open import Cayley.Correctness.Evaluation.GenericJ

module Chain {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m

  coeGᵏ : {Γ X : Con} {A B : Ty Γ} {e : A ≈ B} {t : Tm Γ A} {p : Sub X Γ}
          {TA : Ty (X ▷ A [ p ]T)} {TB : Ty (X ▷ B [ p ]T)} {Ê : TA ≈ TB [ cc ([]≈ e) ]T}
          {t̂ : Tm X (TA [ ⟨ t [ p ]t ⟩ ]T)} {U : Ty X} (u : Tm X U)
        → u ≅ᵗ coeG e t p TA TB Ê t̂ → (γ : ⟦ X ⟧C) {Z : Set} {z : Z}
        → ((x : Tm X (TA [ ⟨ t [ p ]t ⟩ ]T)) → x ≡ˢ t̂ → ⟦ x ⟧t γ ≅ᶠ z) → ⟦ u ⟧t γ ≅ᶠ z
  coeGᵏ {e = e} {t} {p} {TA} {TB} {Ê} {t̂} .(coeG e t p TA TB Ê t̂) reflᵗ γ k = ≅ᶠ-tr (coeG-β e t p TA TB Ê t̂ γ) (k t̂ reflˢ)

  subGᵏ : {Γ Δ X Y : Con} {A : Ty Γ} {t : Tm Γ A} {σ : Sub Δ Γ} {p : Sub X Γ} {p' : Sub Y Δ}
          {T : Ty (X ▷ A [ p ]T)} {ρ : Sub Y X} {e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T}
          {nσ : p ∘ ρ ≈s σ ∘ p'} {t̂ : Tm X (T [ ⟨ t [ p ]t ⟩ ]T)} {U : Ty Y} (u : Tm Y U)
        → u ≅ᵗ subG t σ p p' T ρ e nσ t̂ → (γ : ⟦ Y ⟧C) {Z : Set} {z : Z}
        → ((x : Tm X (T [ ⟨ t [ p ]t ⟩ ]T)) → x ≡ˢ t̂ → ⟦ x ⟧t (⟦ ρ ⟧S γ) ≅ᶠ z) → ⟦ u ⟧t γ ≅ᶠ z
  subGᵏ {t = t} {σ} {p} {p'} {T} {ρ} {e} {nσ} {t̂} .(subG t σ p p' T ρ e nσ t̂) reflᵗ γ k =
    ≅ᶠ-tr (subG-β t σ p p' T ρ e nσ t̂ γ) (k t̂ reflˢ)

  -- The same, handing over the substitution as well.
  subGᵛ : {Γ Δ X Y : Con} {A : Ty Γ} {t : Tm Γ A} {σ : Sub Δ Γ} {p : Sub X Γ} {p' : Sub Y Δ}
           {T : Ty (X ▷ A [ p ]T)} {ρ : Sub Y X} {e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T}
           {nσ : p ∘ ρ ≈s σ ∘ p'} {t̂ : Tm X (T [ ⟨ t [ p ]t ⟩ ]T)} {U : Ty Y} (u : Tm Y U)
         → u ≅ᵗ subG t σ p p' T ρ e nσ t̂ → (γ : ⟦ Y ⟧C) {Z : Set} {z : Z}
         → ((x : Tm X (T [ ⟨ t [ p ]t ⟩ ]T)) → x ≡ˢ t̂ → (ρ' : Sub Y X) → ρ' ≡ˢ ρ → ⟦ x ⟧t (⟦ ρ' ⟧S γ) ≅ᶠ z)
         → ⟦ u ⟧t γ ≅ᶠ z
  subGᵛ {t = t} {σ} {p} {p'} {T} {ρ} {e} {nσ} {t̂} .(subG t σ p p' T ρ e nσ t̂) reflᵗ γ k =
    ≅ᶠ-tr (subG-β t σ p p' T ρ e nσ t̂ γ) (k t̂ reflˢ ρ reflˢ)

  -- The base of the translated J, and its value.
  module JGK {Γ X : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ}
             (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
             (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
             (C' : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T
                       ▷ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T))
             (natR : (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) ∘ SReflG a p T â ≈s reflV a ∘ p)
             (eN : C [ reflV a ]T [ p ]T ≈ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T [ SReflG a p T â ]T)
             (TD : Ty (X ▷ D [ p ]T)) (ÊD : TD ≈ C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ cc ([]≈ eD) ]T)
             (d̂ : Tm X (TD [ ⟨ d [ p ]t ⟩ ]T)) (γ : ⟦ X ⟧C) where

    open JGB H m C eD d p T â C' natR eN TD ÊD d̂ γ

    opaque
      unfolding IdTr.IdT IdTr.IdT-β lazyᶠ IdVT-β Mot pt

      base₀ : Mot (⟦ a ⟧t (⟦ p ⟧S γ)) refl (⟦ â ⟧t γ) refl
      base₀ = ⟦ JBase C eD d p (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) (SReflG a p T â) C' natR eN
                      (coeG eD d p TD (C' [ (SReflG a p T â ↑) ∘ (wk , coe ([]≈ eN) vz) ]T) ÊD d̂) ⟧t γ

      base₀≅ : base₀ ≅ᶠ ⟦ d̂ ⟧t γ
      base₀≅ = ≅ᶠ-tr (peelT H m (JBase C eD d p (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) (SReflG a p T â) C' natR eN
                                      (coeG eD d p TD (C' [ (SReflG a p T â ↑) ∘ (wk , coe ([]≈ eN) vz) ]T) ÊD d̂))
                               _ _ reflˢ γ)
                     (coeG-β eD d p TD (C' [ (SReflG a p T â ↑) ∘ (wk , coe ([]≈ eN) vz) ]T) ÊD d̂ γ)

  -- The translated J at any point (matched as a tuple).
  JGᵏ : {Γ X : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)} {D : Ty Γ}
        {eD : D ≈ C [ reflV a ]T} {d : Tm Γ D}
        {p : Sub X Γ} {T : Ty (X ▷ A [ p ]T)} {â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T)}
        {C' : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T
                  ▷ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T)}
        {natR : (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) ∘ SReflG a p T â ≈s reflV a ∘ p}
        {eN : C [ reflV a ]T [ p ]T ≈ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T [ SReflG a p T â ]T}
        {TD : Ty (X ▷ D [ p ]T)} {ÊD : TD ≈ C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ cc ([]≈ eD) ]T}
        {d̂ : Tm X (TD [ ⟨ d [ p ]t ⟩ ]T)}
        {U : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T)}
        (u : Tm (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T) U)
      → u ≅ᵗ JG C eD d p T â C' natR eN TD ÊD d̂
      → (P : ⟦ X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T ⟧C)
      → ⟦ u ⟧t P
        ≅ᶠ DJ (λ z' → ⟦ T ⟧T (fst (fst (fst (fst P))) , z')) (⟦ â ⟧t (fst (fst (fst (fst P)))))
              (JGB.Mot H m C eD d p T â C' natR eN TD ÊD d̂ (fst (fst (fst (fst P)))))
              (JGK.base₀ C eD d p T â C' natR eN TD ÊD d̂ (fst (fst (fst (fst P)))))
              (snd (fst (fst (fst P)))) (snd (fst P)) (snd (fst (fst P)))
              (coeᶠ (IdVT-β T (a [ p ]t) â (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P)))
                    (snd P))
  JGᵏ {C = C} {eD = eD} {d} {p} {T} {â} {C'} {natR} {eN} {TD} {ÊD} {d̂} x e ((((γ , z) , t) , q) , q̂) =
    JGB.JG-βᵛ H m C eD d p T â C' natR eN TD ÊD d̂ γ
      (JGK.base₀ C eD d p T â C' natR eN TD ÊD d̂ γ) (JGK.base₀≅ C eD d p T â C' natR eN TD ÊD d̂ γ) x e z q t q̂

  -- rfl.
  rflGᵏ : {Γ X : Con} {A : Ty Γ} {a : Tm Γ A} {p : Sub X Γ} {T : Ty (X ▷ A [ p ]T)} {â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T)}
          {U : Ty X} (u : Tm X U) → u ≅ᵗ rflG a p T â → (γ : ⟦ X ⟧C) {Z : Set} {z : Z}
        → ((y : Tm X (T [ ⟨ a [ p ]t ⟩ ]T)) → y ≡ˢ â → refl {x = ⟦ y ⟧t γ} ≅ᶠ z) → ⟦ u ⟧t γ ≅ᶠ z
  rflGᵏ {a = a} {p} {T} {â} .(rflG a p T â) reflᵗ γ k = ≅ᶠ-tr (rflG-β a p T â γ) (k â reflˢ)

  -- The end of a chain.
  stop : {X : Con} {A : Ty X} {t̂ : Tm X A} (x : Tm X A) → x ≡ˢ t̂ → (γ : ⟦ X ⟧C) → ⟦ x ⟧t γ ≅ᶠ ⟦ t̂ ⟧t γ
  stop x reflˢ γ = ≡→≅ᶠ reflᶠ

  vzGᵏ : {Γ X : Con} {A : Ty Γ} {p : Sub X Γ} {T : Ty (X ▷ A [ p ]T)}
         {e : A [ wk ]T [ p ↑ ∘ wk {A = T} ]T ≈ A [ p ]T [ wk ∘ wk {A = T} ]T} {U : Ty (X ▷ A [ p ]T ▷ T)}
         (u : Tm (X ▷ A [ p ]T ▷ T) U) → u ≅ᵗ vzG A p T e → (P : ⟦ X ▷ A [ p ]T ▷ T ⟧C) → ⟦ u ⟧t P ≅ᶠ snd P
  vzGᵏ {A = A} {p} {T} {e} .(vzG A p T e) reflᵗ ((γ , a) , â) = vzG-β A p T e γ a â

  -- The components of a translated pair.
  SPairG-β₁ : {Y X : Con} {A₀ : Ty X} (T : Ty (X ▷ A₀)) (ρ : Sub Y X) {B : Ty Y} (e : B ≈ A₀ [ ρ ]T) (u : Tm Y B)
              (û : Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ u ⟩ ]T)) (γ : ⟦ Y ⟧C)
            → snd (fst (⟦ SPairG T ρ e u û ⟧S γ)) ≅ᶠ ⟦ u ⟧t γ
  SPairG-β₁ T ρ e u û γ = coe≅ᶠ (hap ⟦ e ⟧≈ γ) (⟦ u ⟧t γ)

  SPairG-β₂ : {Y X : Con} {A₀ : Ty X} (T : Ty (X ▷ A₀)) (ρ : Sub Y X) {B : Ty Y} (e : B ≈ A₀ [ ρ ]T) (u : Tm Y B)
              (û : Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ u ⟩ ]T)) (γ : ⟦ Y ⟧C)
            → snd (⟦ SPairG T ρ e u û ⟧S γ) ≅ᶠ ⟦ û ⟧t γ
  SPairG-β₂ T ρ e u û γ = coe≅ᶠ _ (⟦ û ⟧t γ)

  -- A view of a translated pair: its components as variables.
  pairᵛ : {Y X : Con} {A₀ : Ty X} {T : Ty (X ▷ A₀)} {ρ : Sub Y X} {B : Ty Y} {e : B ≈ A₀ [ ρ ]T} {u : Tm Y B}
          {û : Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ u ⟩ ]T)}
          (σ : Sub Y (X ▷ A₀ ▷ T)) → σ ≡ˢ SPairG T ρ e u û → (γ : ⟦ Y ⟧C) (R : ⟦ X ▷ A₀ ▷ T ⟧C → SSet₁)
        → ((ρ₁ : Sub Y X) → ρ₁ ≡ˢ ρ → (u₁ : Tm Y B) → u₁ ≡ˢ u
           → (û₁ : Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ u ⟩ ]T)) → û₁ ≡ˢ û
           → (a : ⟦ A₀ ⟧T (⟦ ρ₁ ⟧S γ)) → a ≅ᶠ ⟦ u₁ ⟧t γ → (â : ⟦ T ⟧T (⟦ ρ₁ ⟧S γ , a)) → â ≅ᶠ ⟦ û₁ ⟧t γ
           → R ((⟦ ρ₁ ⟧S γ , a) , â))
        → R (⟦ σ ⟧S γ)
  pairᵛ {T = T} {ρ} {e = e} {u} {û} .(SPairG T ρ e u û) reflˢ γ R k =
    k ρ reflˢ u reflˢ û reflˢ _ (SPairG-β₁ T ρ e u û γ) _ (SPairG-β₂ T ρ e u û γ)
