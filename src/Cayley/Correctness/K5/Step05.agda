{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The twice-translated identity type depends only on its data (the two ends,
-- the paths, and the values over them), up to equality.
--
--   BodyF, BodyF-cong  the shape of the right side of 𝒞IdT-β (K5.Step04)
--                      as a function of its data, and its congruence;
--   IdBc               ⟦ 𝒞T (IdTr.IdT T s t ŝ t̂) ⟧T at a point is BodyF at
--                      clean data, given the facts about the raw data (the
--                      clean e′ and q̂₀ with their relations to the raw
--                      ones; the values of ŝ and t̂ are hypotheses);
--   at…                facts at a point variable, moved to an equal point.
--
-- The translated hom family is stated through Â of K5.Step04, a name shared
-- by every module, not as a λ over ⟦ 𝒞T (A' …) ⟧T: two modules' copies of
-- Interp are compared by reducing both, and that family reduces into the
-- coercions along N₀ (𝒞p …).
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step05 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step04 using (symᵒ ; trᵒ ; module TrB ; module IdB)
open import Cayley.Correctness.Translation.Generic using (module IdTr)

-- Heterogeneous outer equality of families over index types, and of
-- families over two families.
data _≅ᶠ'_ {A : Set} (F : A → Set) : {A' : Set} → (A' → Set) → SSet₁ where
  reflᶠ' : F ≅ᶠ' F

data _≅ᶠ''_ {A : Set} {Â Pδ : A → Set} (P̂ : (z : A) → Â z → Pδ z → Set)
     : {A' : Set} {Â' Pδ' : A' → Set} → ((z : A') → Â' z → Pδ' z → Set) → SSet₁ where
  reflᶠ'' : P̂ ≅ᶠ'' P̂

-- The shape of the translated identity type at a point (IdB.𝒞IdT-β).
BodyF : {A₀ : Set} (Â Pδ : A₀ → Set) (P̂ : (z : A₀) → Â z → Pδ z → Set)
        (s₀ t₀ : A₀) (ŝ₀ : Â s₀) (t̂₀ : Â t₀) (ps : Pδ s₀) (pt : Pδ t₀)
        (q₀ : s₀ ≡ t₀) (e' : ps ≡ trJ Pδ (symJ q₀) pt) (q̂₀ : ŝ₀ ≡ trJ Â (symJ q₀) t̂₀)
        (ŝ̂ : P̂ s₀ ŝ₀ ps) (p̂ : P̂ t₀ t̂₀ pt) → Set
BodyF Â Pδ P̂ s₀ t₀ ŝ₀ t̂₀ ps pt q₀ e' q̂₀ ŝ̂ p̂ =
  ŝ̂ ≡ trJ (P̂ s₀ ŝ₀) (symJ e') (trᵒ Â Pδ P̂ p̂ s₀ (symJ q₀) ŝ₀ (symᵒ Â t₀ q₀ t̂₀ q̂₀))

-- Its congruence in all its data.
BodyF-cong : {A₀ A₀' : Set} (eA : A₀ ≡ᶠ A₀')
             {Â Pδ : A₀ → Set} {Â' Pδ' : A₀' → Set} → Â ≅ᶠ' Â' → Pδ ≅ᶠ' Pδ'
           → {P̂ : (z : A₀) → Â z → Pδ z → Set} {P̂' : (z : A₀') → Â' z → Pδ' z → Set} → P̂ ≅ᶠ'' P̂'
           → {s₀ t₀ : A₀} {s₀' t₀' : A₀'} → s₀ ≅ᶠ s₀' → t₀ ≅ᶠ t₀'
           → {ŝ₀ : Â s₀} {t̂₀ : Â t₀} {ŝ₀' : Â' s₀'} {t̂₀' : Â' t₀'} → ŝ₀ ≅ᶠ ŝ₀' → t̂₀ ≅ᶠ t̂₀'
           → {ps : Pδ s₀} {pt : Pδ t₀} {ps' : Pδ' s₀'} {pt' : Pδ' t₀'} → ps ≅ᶠ ps' → pt ≅ᶠ pt'
           → {q₀ : s₀ ≡ t₀} {q₀' : s₀' ≡ t₀'} → q₀ ≅ᶠ q₀'
           → {e' : ps ≡ trJ Pδ (symJ q₀) pt} {e'' : ps' ≡ trJ Pδ' (symJ q₀') pt'} → e' ≅ᶠ e''
           → {q̂₀ : ŝ₀ ≡ trJ Â (symJ q₀) t̂₀} {q̂₀' : ŝ₀' ≡ trJ Â' (symJ q₀') t̂₀'} → q̂₀ ≅ᶠ q̂₀'
           → {ŝ̂ : P̂ s₀ ŝ₀ ps} {ŝ̂' : P̂' s₀' ŝ₀' ps'} → ŝ̂ ≅ᶠ ŝ̂'
           → {p̂ : P̂ t₀ t̂₀ pt} {p̂' : P̂' t₀' t̂₀' pt'} → p̂ ≅ᶠ p̂'
           → BodyF Â Pδ P̂ s₀ t₀ ŝ₀ t̂₀ ps pt q₀ e' q̂₀ ŝ̂ p̂ ≡ᶠ BodyF Â' Pδ' P̂' s₀' t₀' ŝ₀' t̂₀' ps' pt' q₀' e'' q̂₀' ŝ̂' p̂'
BodyF-cong reflᶠ reflᶠ' reflᶠ' reflᶠ'' (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

-- A family over two families, at equal arguments.
app3≅ : {A A' : Set} {Â Pδ : A → Set} {Â' Pδ' : A' → Set}
        {P : (z : A) → Â z → Pδ z → Set} {P' : (z : A') → Â' z → Pδ' z → Set} → P ≅ᶠ'' P'
      → {x : A} {x' : A'} → x ≅ᶠ x' → {y : Â x} {y' : Â' x'} → y ≅ᶠ y' → {w : Pδ x} {w' : Pδ' x'} → w ≅ᶠ w'
      → P x y w ≡ᶠ P' x' y' w'
app3≅ reflᶠ'' (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

-- An identity type over a family, with a transported right side,
-- congruently.
IdOver-cong : {A A' : Set} (eA : A ≡ᶠ A') {T : A → Set} {T' : A' → Set} → T ≅ᶠ' T'
            → {s t : A} {s' t' : A'} → s ≅ᶠ s' → t ≅ᶠ t'
            → {ŝ : T s} {t̂ : T t} {ŝ' : T' s'} {t̂' : T' t'} → ŝ ≅ᶠ ŝ' → t̂ ≅ᶠ t̂'
            → {q : s ≡ t} {q' : s' ≡ t'} → q ≅ᶠ q'
            → (ŝ ≡ trJ T (symJ q) t̂) ≡ᶠ (ŝ' ≡ trJ T' (symJ q') t̂')
IdOver-cong reflᶠ reflᶠ' (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

-- The type path of a heterogeneous equation.
tyeqᶠ : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → A ≡ᶠ B
tyeqᶠ (hᶠ P _) = P

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  ----------------------------------------------------------------------
  -- The translated identity type at a point, as BodyF at clean data, at
  -- generic syntax.  The clean e′ and q̂₀ come with their relations to the
  -- raw ones (IdB's, without their IdT-β coercions); the hats are
  -- hypotheses.

  IdBc : {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
         (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀))
         (e : ⟦ IdTr.IdT T s t ŝ t̂ ⟧T (⟦ 𝒞p (IdTr.Y T s t ŝ t̂) ⟧S ((δ , q₀) , q̂')))
         {A₀' : Set} {Â' Pδ' : A₀' → Set} {P̂' : (z : A₀') → Â' z → Pδ' z → Set}
         {s₀' t₀' : A₀'} {ŝ₀' : Â' s₀'} {t̂₀' : Â' t₀'} {ps' : Pδ' s₀'} {pt' : Pδ' t₀'} {q₀' : s₀' ≡ t₀'}
         (hA : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ) ≡ᶠ A₀')
         (hÂ : TrB.Â H m T s t ŝ t̂ δ ≅ᶠ' Â')
         (hPδ : (λ (w : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ)) → ⟦ T ⟧T (⟦ 𝒞p X ⟧S δ , w)) ≅ᶠ' Pδ')
         (hP̂ : TrB.P̂ H m T s t ŝ t̂ δ ≅ᶠ'' P̂')
         (hs : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≅ᶠ s₀') (ht : ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ) ≅ᶠ t₀')
         (hŝ₀ : ⟦ 𝒞t s ⟧t δ ≅ᶠ ŝ₀') (ht̂₀ : ⟦ 𝒞t t ⟧t δ ≅ᶠ t̂₀')
         (hps : ⟦ ŝ ⟧t (⟦ 𝒞p X ⟧S δ) ≅ᶠ ps') (hpt : ⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S δ) ≅ᶠ pt')
         (hq₀ : q₀ ≅ᶠ q₀')
         {e'' : ps' ≡ trJ Pδ' (symJ q₀') pt'} → coeᶠ (IdT-β T s t ŝ t̂ (⟦ 𝒞p X ⟧S δ) q₀) e ≅ᶠ e''
       → {q̂'' : ŝ₀' ≡ trJ Â' (symJ q₀') t̂₀'}
       → coeᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂' ≅ᶠ q̂''
       → (ŝ̂' : P̂' s₀' ŝ₀' ps') → ŝ̂' ≅ᶠ ⟦ 𝒞t ŝ ⟧t δ
       → (p̂' : P̂' t₀' t̂₀' pt') → p̂' ≅ᶠ ⟦ 𝒞t t̂ ⟧t δ
       → ⟦ 𝒞T (IdTr.IdT T s t ŝ t̂) ⟧T (((δ , q₀) , q̂') , e) ≡ᶠ BodyF Â' Pδ' P̂' s₀' t₀' ŝ₀' t̂₀' ps' pt' q₀' e'' q̂'' ŝ̂' p̂'
  IdBc {X} {A'} T s t ŝ t̂ δ q₀ q̂' e hA hÂ hPδ hP̂ hs ht hŝ₀ ht̂₀ hps hpt hq₀ he hq̂ ŝ̂' hŝ p̂' hp =
    trᶠ (IdB.𝒞IdT-β H m T s t ŝ t̂ δ q₀ q̂' e {ŝ̂ = coeᶠ Ês ŝ̂'} (≅ᶠ-tr (coe≅ᶠ Ês ŝ̂') hŝ) {p̂ = coeᶠ Êt p̂'} (≅ᶠ-tr (coe≅ᶠ Êt p̂') hp))
        (BodyF-cong hA hÂ hPδ hP̂ hs ht hŝ₀ ht̂₀ hps hpt hq₀ he hq̂ (coe≅ᶠ Ês ŝ̂') (coe≅ᶠ Êt p̂'))
    where
      Ês = symᶠ (app3≅ hP̂ hs hŝ₀ hps)
      Êt = symᶠ (app3≅ hP̂ ht ht̂₀ hpt)

  ----------------------------------------------------------------------
  -- Facts at point variables, moved to an equal point (generic).

  atPt : {X : Con} {δ D̄ : ⟦ 𝒞C X ⟧C} → δ ≡ᶠ D̄ → {ῑ : ⟦ X ⟧C} → ⟦ 𝒞p X ⟧S D̄ ≡ᶠ ῑ → ⟦ 𝒞p X ⟧S δ ≡ᶠ ῑ
  atPt reflᶠ h = h

  atA : {X : Con} {A' : Ty X} {ρ ῑ : ⟦ X ⟧C} → ρ ≡ᶠ ῑ → {A₀' : Set} → ⟦ A' ⟧T ῑ ≡ᶠ A₀' → ⟦ A' ⟧T ρ ≡ᶠ A₀'
  atA reflᶠ h = h

  atTm : {X : Con} {A : Ty X} (t : Tm X A) {ρ ῑ : ⟦ X ⟧C} → ρ ≡ᶠ ῑ → {Z : Set} {z : Z} → ⟦ t ⟧t ῑ ≅ᶠ z → ⟦ t ⟧t ρ ≅ᶠ z
  atTm t reflᶠ h = h

  atTm' : {X : Con} {A : Ty X} (t : Tm X A) {ρ ῑ : ⟦ X ⟧C} → ρ ≡ᶠ ῑ → {Z : Set} {z : Z} → z ≅ᶠ ⟦ t ⟧t ῑ → z ≅ᶠ ⟦ t ⟧t ρ
  atTm' t reflᶠ h = h

  atÂλ : {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
         {δ D̄ : ⟦ 𝒞C X ⟧C} → δ ≡ᶠ D̄ → {A₀' : Set} {Â' : A₀' → Set}
       → (λ (w : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S D̄)) → ⟦ 𝒞T A' ⟧T (D̄ , w)) ≅ᶠ' Â' → TrB.Â H m T s t ŝ t̂ δ ≅ᶠ' Â'
  atÂλ T s t ŝ t̂ reflᶠ h = h

  atFamT : {X : Con} {A' : Ty X} {T : Ty (X ▷ A')} {ρ ῑ : ⟦ X ⟧C} → ρ ≡ᶠ ῑ → {A₀' : Set} {Pδ' : A₀' → Set}
         → (λ (w : ⟦ A' ⟧T ῑ) → ⟦ T ⟧T (ῑ , w)) ≅ᶠ' Pδ' → (λ (w : ⟦ A' ⟧T ρ) → ⟦ T ⟧T (ρ , w)) ≅ᶠ' Pδ'
  atFamT reflᶠ h = h

  atP̂ : {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
        {δ D̄ : ⟦ 𝒞C X ⟧C} → δ ≡ᶠ D̄
      → {A₀' : Set} {Â' Pδ' : A₀' → Set} {P̂' : (z : A₀') → Â' z → Pδ' z → Set}
      → TrB.P̂ H m T s t ŝ t̂ D̄ ≅ᶠ'' P̂' → TrB.P̂ H m T s t ŝ t̂ δ ≅ᶠ'' P̂'
  atP̂ T s t ŝ t̂ reflᶠ h = h
