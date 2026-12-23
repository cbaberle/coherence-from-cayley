{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The explicit form of the template respects equality in all its arguments,
-- and its letters and paths at an instance are those of the composite.
--
--   CV≅           CV of K5.Step11, congruent in all its arguments;
--   sndSc, midSc  the components of a translated pair with a coerced term,
--                 keyed on the pair;
--   T̂7            the template's last path, translated;
--   BrT           at the instance for a translated composite, the letters,
--                 the paths, and their translations are the values and
--                 translations of the instance's arguments;
--   AtCV          at a variable point of the template's context, its clean
--                 form at clean values, from facts about the point's named
--                 components (an instance only applies it);
--   DLvhᵏ, DLwkhᵏ  a letter translated twice is a component of the point
--                 (keyed on the letter's shape; the coercions, the
--                 substitution, and the variable are composed in one
--                 generic lemma, so that no junction compares two
--                 spellings of a term's type).
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step12 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh ; wkh)
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Generic using (homAtG)
open import Cayley.Correctness.K5.Step11 using (module Clean ; module AtC)
open import Cayley.Correctness.Translation.Composition using (module Inst ; U₆ ; T₇ ; U₇ ; t̂7)
open import Cayley.Correctness.K5.Step10 using (module At7)
open import Cayley.Correctness.Evaluation.Chaining using (module Chain)
open import Cayley.Correctness.Evaluation.GenericApplication using (module App)

module HatC {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m
  open Chain H m using (SPairG-β₁ ; SPairG-β₂)
  open App H m using (𝒞coeᵏ' ; stop𝒞 ; coeTm≅ ; 𝒞vz≅ ; 𝒞subᵏ')

  -- Clean.CV, congruent in everything.
  CV≅ : {α₀ α₀' : ⟦ Check.Assocᴸ ⟧T tt} → α₀ ≡ᶠ α₀' → {y₀ y₀' : Ob} → y₀ ≡ᶠ y₀'
      → {α α' : ⟦ Check.Assocᴸ ⟧T tt} → α ≡ᶠ α' → {y y' : Ob} → y ≡ᶠ y'
      → {ŷ : H y₀ y} {ŷ' : H y₀' y'} → ŷ ≅ᶠ ŷ'
      → {a a' : Ob} → a ≡ᶠ a' → {â : H y₀ a} {â' : H y₀' a'} → â ≅ᶠ â'
      → {b b' : Ob} → b ≡ᶠ b' → {b̂ : H y₀ b} {b̂' : H y₀' b'} → b̂ ≅ᶠ b̂'
      → {c c' : Ob} → c ≡ᶠ c' → {ĉ : H y₀ c} {ĉ' : H y₀' c'} → ĉ ≅ᶠ ĉ'
      → {wa : H y a} {wa' : H y' a'} → wa ≅ᶠ wa' → {ŵa : wa ⊙ ŷ ≡ â} {ŵa' : wa' ⊙ ŷ' ≡ â'} → ŵa ≅ᶠ ŵa'
      → {wb : H y b} {wb' : H y' b'} → wb ≅ᶠ wb' → {ŵb : wb ⊙ ŷ ≡ b̂} {ŵb' : wb' ⊙ ŷ' ≡ b̂'} → ŵb ≅ᶠ ŵb'
      → {wc : H y c} {wc' : H y' c'} → wc ≅ᶠ wc' → {ŵc : wc ⊙ ŷ ≡ ĉ} {ŵc' : wc' ⊙ ŷ' ≡ ĉ'} → ŵc ≅ᶠ ŵc'
      → {s : H b c} {s' : H b' c'} → s ≅ᶠ s' → {ŝl : s ⊙ b̂ ≡ ĉ} {ŝl' : s' ⊙ b̂' ≡ ĉ'} → ŝl ≅ᶠ ŝl'
      → {t : H a b} {t' : H a' b'} → t ≅ᶠ t' → {t̂l : t ⊙ â ≡ b̂} {t̂l' : t' ⊙ â' ≡ b̂'} → t̂l ≅ᶠ t̂l'
      → {ŝ : s ⊙ wb ≡ wc} {ŝ' : s' ⊙ wb' ≡ wc'} → ŝ ≅ᶠ ŝ'
      → {t̂ : t ⊙ wa ≡ wb} {t̂' : t' ⊙ wa' ≡ wb'} → t̂ ≅ᶠ t̂'
      → {Â : Clean.STw H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂
             ≡ trJ (Clean.T̂c H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂) (symJ (α a b c s t y wa))
                   (Clean.S-Tw H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂)}
        {Â' : Clean.STw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂'
              ≡ trJ (Clean.T̂c H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂')
                    (symJ (α' a' b' c' s' t' y' wa'))
                    (Clean.S-Tw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂')}
      → Â ≅ᶠ Â'
      → {t̂̂ : Clean.Tw H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂ ≡ trJ (λ z → z ⊙ ŷ ≡ b̂) (symJ t̂) ŵb}
        {t̂̂' : Clean.Tw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂'
               ≡ trJ (λ z → z ⊙ ŷ' ≡ b̂') (symJ t̂') ŵb'}
      → t̂̂ ≅ᶠ t̂̂'
      → {ŝ̂ : Clean.Sw H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂
             ≡ trJ (Clean.T̂c H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂) (symJ ŝ) ŵc}
        {ŝ̂' : Clean.Sw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂'
              ≡ trJ (Clean.T̂c H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') (symJ ŝ') ŵc'}
      → ŝ̂ ≅ᶠ ŝ̂'
      → Clean.CV H m α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂ Â t̂̂ ŝ̂
        ≅ᶠ Clean.CV H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂' Â' t̂̂' ŝ̂'
  CV≅ reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ)
      (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
      (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
      (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- The components of a translated pair whose term is coerced, keyed on
  -- the pair: the last is the translation of the term under the
  -- coercion, the middle one its value.

  sndSc : {Y X : Con} {A : Ty X} {ρ : Sub Y X} {B : Ty Y} {e : B ≈ A [ ρ ]T} {u : Tm Y B}
          (σ : Sub Y (X ▷ A)) → σ ≡ˢ (ρ , coe e u) → (γ : ⟦ 𝒞C Y ⟧C) → snd (⟦ 𝒞S σ ⟧S γ) ≅ᶠ ⟦ 𝒞t u ⟧t γ
  sndSc {Y} {X} {A} {ρ} {B} {e} {u} .(ρ , coe e u) reflˢ γ =
    ≅ᶠ-tr (SPairG-β₂ (𝒞T A) (𝒞S ρ) (N₀ ρ) (coe e u [ 𝒞p Y ]t) (𝒞t (coe e u)) γ)
          (𝒞coeᵏ' (coe e u) reflˢ γ (λ t' e' → stop𝒞 t' e' γ))

  midSc : {Y X : Con} {A : Ty X} {ρ : Sub Y X} {B : Ty Y} {e : B ≈ A [ ρ ]T} {u : Tm Y B}
          (σ : Sub Y (X ▷ A)) → σ ≡ˢ (ρ , coe e u) → (γ : ⟦ 𝒞C Y ⟧C) → snd (fst (⟦ 𝒞S σ ⟧S γ)) ≅ᶠ ⟦ u ⟧t (⟦ 𝒞p Y ⟧S γ)
  midSc {Y} {X} {A} {ρ} {B} {e} {u} .(ρ , coe e u) reflˢ γ =
    ≅ᶠ-tr (SPairG-β₁ (𝒞T A) (𝒞S ρ) (N₀ ρ) (coe e u [ 𝒞p Y ]t) (𝒞t (coe e u)) γ) (coeTm≅ e u (⟦ 𝒞p Y ⟧S γ))

  ----------------------------------------------------------------------
  -- Local copies (K5.Step08's are downstream of this module).

  ap≅ʰ : {X : Set} {B : X → Set} (f : (x : X) → B x) {x y : X} → x ≡ᶠ y → f x ≅ᶠ f y
  ap≅ʰ f reflᶠ = hᶠ reflᶠ reflᶠ

  coe≅ᵢ : {A B C : Set} {P : A ≡ᶠ B} {x : A} {z : C} → x ≅ᶠ z → coeᶠ P x ≅ᶠ z
  coe≅ᵢ {P = P} {x} h = ≅ᶠ-tr (coe≅ᶠ P x) h

  -- The template's last path, translated.
  T̂7 : (γ : ⟦ 𝒞C U₇ ⟧C) → ⟦ 𝒞t t̂7 ⟧t γ ≅ᶠ At7.t̂̂ H m γ
  T̂7 γ = ≅ᶠ-tr (𝒞coeᵏ' t̂7 reflˢ γ (λ t' e' → stop𝒞 t' e' γ)) (𝒞vz≅ {U₆} {T₇} γ)

  -- At the translation of 𝒞t's own composite instance (compT's
  -- arguments as 𝒞t (s · t) passes them, and the point as
  -- K5.Step11.𝒞compT-βᶜ spells it, inline: a local name for it would make
  -- the checker compare the template's components at the name with
  -- those at its unfolding by reducing both), generic in the context,
  -- the objects, the letters and the point: the components that come
  -- from the letters, in 𝒞t's own spelling of their translations.

  module BrT {Γ : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (γ : ⟦ 𝒞C (𝒞C Γ) ⟧C) where

    Bŝ̂ : At7.ŝ̂ H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ 𝒞t (𝒞t s) ⟧t γ
    Bŝ̂ = ≅ᶠ-tr (sndSc (Inst.ι₆ (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s))) reflˢ γ) (𝒞coeᵏ' (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) reflˢ γ (λ t' e' → stop𝒞 t' e' γ))

    Bt̂̂ : At7.t̂̂ H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ 𝒞t (𝒞t t) ⟧t γ
    Bt̂̂ = ≅ᶠ-tr (sndSc (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) reflˢ γ) (𝒞coeᵏ' (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t)) reflˢ γ (λ t' e' → stop𝒞 t' e' γ))

    Bŝ : At7.ŝ H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ 𝒞t s ⟧t (⟦ 𝒞p (𝒞C Γ) ⟧S γ)
    Bŝ = ≅ᶠ-tr (midSc (Inst.ι₆ (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s))) reflˢ γ) (coeTm≅ (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s) (⟦ 𝒞p (𝒞C Γ) ⟧S γ))

    Bt̂ : At7.t̂ H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ 𝒞t t ⟧t (⟦ 𝒞p (𝒞C Γ) ⟧S γ)
    Bt̂ = ≅ᶠ-tr (midSc (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) reflˢ γ) (coeTm≅ (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t) (⟦ 𝒞p (𝒞C Γ) ⟧S γ))

    Bŝl : At7.ŝl H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ 𝒞t (s [ 𝒞p Γ ]t) ⟧t γ
    Bŝl = ≅ᶠ-tr (sndSc (Inst.ι₄ (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t))) reflˢ γ) (𝒞coeᵏ' (coe hom[] (s [ 𝒞p Γ ]t)) reflˢ γ (λ t' e' → stop𝒞 t' e' γ))

    Bt̂l : At7.t̂l H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ 𝒞t (t [ 𝒞p Γ ]t) ⟧t γ
    Bt̂l = ≅ᶠ-tr (sndSc (Inst.ι₅ (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t))) reflˢ γ) (𝒞coeᵏ' (coe hom[] (t [ 𝒞p Γ ]t)) reflˢ γ (λ t' e' → stop𝒞 t' e' γ))

    Bs : At7.s H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ s [ 𝒞p Γ ]t ⟧t (⟦ 𝒞p (𝒞C Γ) ⟧S γ)
    Bs = ≅ᶠ-tr (midSc (Inst.ι₄ (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t))) reflˢ γ) (coeTm≅ hom[] (s [ 𝒞p Γ ]t) (⟦ 𝒞p (𝒞C Γ) ⟧S γ))

    Bt : At7.t H m (⟦ 𝒞S (Inst.ιC (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w b) (𝒞w c) (s [ 𝒞p Γ ]t)) (𝒞t s)) (coe (homAtG (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b) (t [ 𝒞p Γ ]t)) (𝒞t t))) ⟧S γ) ≅ᶠ ⟦ t [ 𝒞p Γ ]t ⟧t (⟦ 𝒞p (𝒞C Γ) ⟧S γ)
    Bt = ≅ᶠ-tr (midSc (Inst.ι₅ (𝒞b Γ) (𝒞y Γ) (a [ 𝒞p Γ ]o) (b [ 𝒞p Γ ]o) (c [ 𝒞p Γ ]o) (𝒞w a) (𝒞w b) (𝒞w c) (coe hom[] (s [ 𝒞p Γ ]t)) (coe hom[] (t [ 𝒞p Γ ]t))) reflˢ γ) (coeTm≅ hom[] (t [ 𝒞p Γ ]t) (⟦ 𝒞p (𝒞C Γ) ⟧S γ))

  -- The template's clean form at a variable point, congruently: given
  -- facts about the point's named components, AtC.tmplᶜ's right side is
  -- Clean.CV at clean values.  At a variable point the components' types
  -- are the point's projections, so this checks cheaply; an instance
  -- only applies it (the same statement at a non-variable point makes the
  -- checker compare each component's type with Clean's, through the
  -- translated substitution).

  AtCV : (γ : ⟦ 𝒞C U₇ ⟧C)
         {α₀' : ⟦ Check.Assocᴸ ⟧T tt} {y₀' : Ob} {α' : ⟦ Check.Assocᴸ ⟧T tt} {y' : Ob} {ŷ' : H y₀' y'}
         {a' : Ob} {â' : H y₀' a'} {b' : Ob} {b̂' : H y₀' b'} {c' : Ob} {ĉ' : H y₀' c'}
         {wa' : H y' a'} {ŵa' : wa' ⊙ ŷ' ≡ â'} {wb' : H y' b'} {ŵb' : wb' ⊙ ŷ' ≡ b̂'} {wc' : H y' c'} {ŵc' : wc' ⊙ ŷ' ≡ ĉ'}
         {s' : H b' c'} {ŝl' : s' ⊙ b̂' ≡ ĉ'} {t' : H a' b'} {t̂l' : t' ⊙ â' ≡ b̂'} {ŝ' : s' ⊙ wb' ≡ wc'} {t̂' : t' ⊙ wa' ≡ wb'}
         {Â' : (Clean.STw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (Clean.T̂c H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') (symJ (α' a' b' c' s' t' y' wa')) (Clean.S-Tw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂')}
         {t̂̂' : (Clean.Tw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (λ w → w ⊙ ŷ' ≡ b̂') (symJ t̂') ŵb'}
         {ŝ̂' : (Clean.Sw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (Clean.T̂c H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') (symJ ŝ') ŵc'}
       → (hα₀ : AtC.α₀ H m γ ≡ᶠ α₀') → (hy₀ : AtC.y₀ H m γ ≡ᶠ y₀') → (hα : At7.α H m γ ≡ᶠ α') → (hy : At7.y H m γ ≡ᶠ y') → (hŷ : At7.ŷ H m γ ≅ᶠ ŷ') → (ha : At7.a H m γ ≡ᶠ a') → (hâ : At7.â H m γ ≅ᶠ â') → (hb : At7.b H m γ ≡ᶠ b') → (hb̂ : At7.b̂ H m γ ≅ᶠ b̂') → (hc : At7.c H m γ ≡ᶠ c') → (hĉ : At7.ĉ H m γ ≅ᶠ ĉ') → (hwa : At7.wa H m γ ≅ᶠ wa') → (hŵa : At7.ŵa H m γ ≅ᶠ ŵa') → (hwb : At7.wb H m γ ≅ᶠ wb') → (hŵb : At7.ŵb H m γ ≅ᶠ ŵb') → (hwc : At7.wc H m γ ≅ᶠ wc') → (hŵc : At7.ŵc H m γ ≅ᶠ ŵc') → (hs : At7.s H m γ ≅ᶠ s') → (hŝl : At7.ŝl H m γ ≅ᶠ ŝl') → (ht : At7.t H m γ ≅ᶠ t') → (ht̂l : At7.t̂l H m γ ≅ᶠ t̂l') → (hŝ : At7.ŝ H m γ ≅ᶠ ŝ') → (ht̂ : At7.t̂ H m γ ≅ᶠ t̂') → (hÂ : AtC.Âᶜ H m γ ≅ᶠ Â') → (ht̂̂ : AtC.t̂̂ᶜ H m γ ≅ᶠ t̂̂') → (hŝ̂ : AtC.ŝ̂ᶜ H m γ ≅ᶠ ŝ̂')
       → Clean.CV H m (AtC.α₀ H m γ) (AtC.y₀ H m γ) (At7.α H m γ) (At7.y H m γ) (At7.ŷ H m γ) (At7.a H m γ) (At7.â H m γ) (At7.b H m γ) (At7.b̂ H m γ) (At7.c H m γ) (At7.ĉ H m γ) (At7.wa H m γ) (At7.ŵa H m γ) (At7.wb H m γ) (At7.ŵb H m γ) (At7.wc H m γ) (At7.ŵc H m γ) (At7.s H m γ) (At7.ŝl H m γ) (At7.t H m γ) (At7.t̂l H m γ) (At7.ŝ H m γ) (At7.t̂ H m γ) (AtC.Âᶜ H m γ) (AtC.t̂̂ᶜ H m γ) (AtC.ŝ̂ᶜ H m γ) ≅ᶠ Clean.CV H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂' Â' t̂̂' ŝ̂'
  AtCV γ hα₀ hy₀ hα hy hŷ ha hâ hb hb̂ hc hĉ hwa hŵa hwb hŵb hwc hŵc hs hŝl ht ht̂l hŝ ht̂ hÂ ht̂̂ hŝ̂ =
    CV≅ hα₀ hy₀ hα hy hŷ ha hâ hb hb̂ hc hĉ hwa hŵa hwb hŵb hwc hŵc hs hŝl ht ht̂l hŝ ht̂ hÂ ht̂̂ hŝ̂

  -- A twice-coerced substituted term, translated, keyed on its shape.
  coe²sub : {Y X : Con} {C : Ty X} {ρ : Sub Y X} {B₁ B : Ty Y} {e₁ : C [ ρ ]T ≈ B₁} {e : B₁ ≈ B} {w : Tm X C}
            (u : Tm Y B) → u ≡ˢ coe e (coe e₁ (w [ ρ ]t)) → (D : ⟦ 𝒞C Y ⟧C) → ⟦ 𝒞t u ⟧t D ≅ᶠ ⟦ 𝒞t w ⟧t (⟦ 𝒞S ρ ⟧S D)
  coe²sub {ρ = ρ} {e₁ = e₁} {e} {w} .(coe e (coe e₁ (w [ ρ ]t))) reflˢ D =
    𝒞coeᵏ' (coe e (coe e₁ (w [ ρ ]t))) reflˢ D λ t₁ e₁' →
    𝒞coeᵏ' t₁ e₁' D λ t₂ e₂ → 𝒞subᵏ' t₂ e₂ D

  -- The same at a translated context, spelled 𝒞C (Γ ▷ A), not reduced.
  coe²vz𝒞 : {Γ : Con} {A : Ty Γ} {B₁ B : Ty (𝒞C (Γ ▷ A))} {e₁ : 𝒞T A [ wk ]T ≈ B₁} {e : B₁ ≈ B}
            (u : Tm (𝒞C (Γ ▷ A)) B) → u ≡ˢ coe e (coe e₁ vz) → (P : ⟦ 𝒞C (𝒞C (Γ ▷ A)) ⟧C) → ⟦ 𝒞t u ⟧t P ≅ᶠ snd P
  coe²vz𝒞 {Γ} {A} {B₁} {B} {e₁} {e} .(coe e (coe e₁ vz)) reflˢ P =
    𝒞coeᵏ' (coe e (coe e₁ vz)) reflˢ P λ t₁ e₁' →
    𝒞coeᵏ' t₁ e₁' P λ t₂ e₂ → ≅ᶠ-tr (stop𝒞 t₂ e₂ P) (𝒞vz≅ {𝒞C Γ ▷ A [ 𝒞p Γ ]T} {𝒞T A} P)

  DLvh : {Γ : Con} {a b : Obj Γ} (P : ⟦ 𝒞C (𝒞C (Γ ▷ hom a b)) ⟧C) → ⟦ 𝒞t (𝒞t (vh {a = a} {b})) ⟧t P ≅ᶠ snd P
  DLvh {Γ} {a} {b} P = coe²vz𝒞 {Γ} {hom a b} (𝒞t (vh {a = a} {b})) reflˢ P

  -- A weakened last letter's double translation, as one generic lemma
  -- keyed on its shape: the junction between the substitution and the
  -- variable happens between terms typed by the same binder.
  coe²sub²vz : {Γ : Con} {A : Ty Γ} {Y : Con} {ρ : Sub Y (𝒞C (Γ ▷ A))} {B₃ C : Ty (𝒞C (Γ ▷ A))}
               {e₃ : 𝒞T A [ wk ]T ≈ B₃} {e₂ : B₃ ≈ C} {B₁ B : Ty Y} {e₁ : C [ ρ ]T ≈ B₁} {e : B₁ ≈ B}
               (u : Tm Y B) → u ≡ˢ coe e (coe e₁ ((coe e₂ (coe e₃ vz)) [ ρ ]t)) → (D : ⟦ 𝒞C Y ⟧C)
             → ⟦ 𝒞t u ⟧t D ≅ᶠ snd (⟦ 𝒞S ρ ⟧S D)
  coe²sub²vz {Γ} {A} {Y} {ρ} {B₃} {C} {e₃} {e₂} {B₁} {B} {e₁} {e} .(coe e (coe e₁ ((coe e₂ (coe e₃ vz)) [ ρ ]t))) reflˢ D =
    ≅ᶠ-tr (coe²sub {Y} {𝒞C (Γ ▷ A)} {C} {ρ} {B₁} {B} {e₁} {e} {coe e₂ (coe e₃ vz)} (coe e (coe e₁ ((coe e₂ (coe e₃ vz)) [ ρ ]t))) reflˢ D)
          (coe²vz𝒞 {Γ} {A} {B₃} {C} {e₃} {e₂} (coe e₂ (coe e₃ vz)) reflˢ (⟦ 𝒞S ρ ⟧S D))

  DLwkh : {Γ Δ : Con} {a b : Obj Γ} (σ : Sub Δ (Γ ▷ hom a b)) (D : ⟦ 𝒞C (𝒞C Δ) ⟧C)
        → ⟦ 𝒞t (𝒞t (wkh (vh {a = a} {b}) σ)) ⟧t D ≅ᶠ snd (⟦ 𝒞S (𝒞S σ) ⟧S D)
  DLwkh {Γ} {Δ} {a} {b} σ D = coe²sub²vz {Γ} {hom a b} (𝒞t (wkh (vh {a = a} {b}) σ)) reflˢ D

  -- The same, keyed on the letter, of any spelling of its type: an
  -- instance keeps the letter's own name and type (g₇ : hom b₇ c₇),
  -- and only the key compares it with its unfolding.
  DLvhᵏ : {Γ : Con} {a b : Obj Γ} {B : Ty (Γ ▷ hom a b)} (s : Tm (Γ ▷ hom a b) B) → s ≅ᵗ vh {a = a} {b}
        → (P : ⟦ 𝒞C (𝒞C (Γ ▷ hom a b)) ⟧C) → ⟦ 𝒞t (𝒞t s) ⟧t P ≅ᶠ snd P
  DLvhᵏ {Γ} {a} {b} .(vh {a = a} {b}) reflᵗ P = DLvh {Γ} {a} {b} P

  DLwkhᵏ : {Γ Δ : Con} {a b : Obj Γ} (σ : Sub Δ (Γ ▷ hom a b)) {B : Ty Δ} (s : Tm Δ B) → s ≅ᵗ wkh (vh {a = a} {b}) σ
         → (D : ⟦ 𝒞C (𝒞C Δ) ⟧C) → ⟦ 𝒞t (𝒞t s) ⟧t D ≅ᶠ snd (⟦ 𝒞S (𝒞S σ) ⟧S D)
  DLwkhᵏ {Γ} {Δ} {a} {b} σ .(wkh (vh {a = a} {b}) σ) reflᵗ D = DLwkh {Γ} {Δ} {a} {b} σ D
