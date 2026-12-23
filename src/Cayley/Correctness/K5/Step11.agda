{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translated template in explicit form: a function of the named
-- components of the point and of three paths over paths.
--
--   AtC.tmplᶜ : ⟦ 𝒞t Tmpl ⟧t γ ≅ᶠ Clean.CV … Âᶜ t̂̂ᶜ ŝ̂ᶜ
--
-- Clean.CV is the semantic template, a function of the point's named
-- components (the base associator α₀, the letters, their worlds and
-- translations) and of three paths over paths in clean types (the translated
-- associator Â, the translations of the word's paths t̂̂ and ŝ̂): (α ∙ ap (s
-- ·) t̂) ∙ ŝ over its translation, by compᵒ and apᵒ, the counterpart,
-- written with J, of CV in Cells.K4K5K6.  AtC computes each component of
-- tmpl7 in K5.Step10: the families and values by reflexivity (F1–F4, the
-- letters), the translated composites at the base associator by compT-β and
-- tmpl≅ of Evaluation.Generic (Cswb, Cst-wa, Cs-twa, …), the translated
-- function of the ap (Fz), the associator component in its clean type
-- through T-β of K5.K4 (Âᶜ: the body as Check and Translation.Words spell it
-- are equal syntactically, over their own spellings of the context,
-- AssocBody≡ with _≡ᵀ_), and the paths' clean types (t̂̂ᶜ, Pŝ); then the
-- congruences of compᵒ and apᵒ.
--
-- Terms of other modules are not restated where their translations would
-- have to be compared: coercions are matched by coe≅' with the coerced term
-- found by unification.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step11 where
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Generic using (vhom)
open import Cayley.Correctness.Translation.Composition
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step03
open import Cayley.Correctness.K5.Step10
open import Cayley.Correctness.Evaluation.OuterFunext
open import Cayley.Correctness.Evaluation.Chaining
open import Cayley.Correctness.K5.Step09 using (≅R)
open import Cayley.Correctness.K5.Step09 using ()
open import Cayley.Correctness.Translation.Words using (bodyα)
import Cayley.Correctness.K5.K4 as K4E
import Cayley.LowLevels.Level1 as L1

-- An identity type with a transported right side, congruently, the path
-- included.
Id≅' : {X : Set} (P : X → Set) {u v : X} {q q' : u ≡ v} {s s' : P u} {t t' : P v}
     → q ≡ᶠ q' → s ≡ᶠ s' → t ≡ᶠ t' → (s ≡ trJ P (symJ q) t) ≡ᶠ (s' ≡ trJ P (symJ q') t')
Id≅' P reflᶠ reflᶠ reflᶠ = reflᶠ

ap₂≡ : {A B C : Set} (f : A → B → C) {x x' : A} {y y' : B} → x ≡ᶠ x' → y ≡ᶠ y' → f x y ≡ᶠ f x' y'
ap₂≡ f reflᶠ reflᶠ = reflᶠ

-- A coercion against anything its argument equals; the coerced term is
-- found by unification, so that it is never restated.
coe≅' : {A B C : Set} (P : A ≡ᶠ B) {x : A} {z : C} → x ≅ᶠ z → coeᶠ P x ≅ᶠ z
coe≅' P {x} h = ≅ᶠ-tr (coe≅ᶠ P x) h

-- The type path of a heterogeneous equation.
tyeqᶠ : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → A ≡ᶠ B
tyeqᶠ (hᶠ P _) = P

-- apᵒ, congruent in all its arguments.
apᵒ≅ᵃ : {A B : Set} {TA TA' : A → Set} {TB TB' : B → Set} {f f' : A → B}
        {f̂ : (z : A) → TA z → TB (f z)} {f̂' : (z : A) → TA' z → TB' (f' z)}
        {x x' : A} {x̂ : TA x} {x̂' : TA' x'} {y y' : A} {q : x ≡ y} {q' : x' ≡ y'} {ŷ : TA y} {ŷ' : TA' y'}
        {q̂ : x̂ ≡ trJ TA (symJ q) ŷ} {q̂' : x̂' ≡ trJ TA' (symJ q') ŷ'}
      → TA ≡ᶠ TA' → TB ≡ᶠ TB' → f ≡ᶠ f' → f̂ ≅ᶠ f̂' → x ≡ᶠ x' → x̂ ≅ᶠ x̂' → y ≡ᶠ y' → q ≅ᶠ q' → ŷ ≅ᶠ ŷ' → q̂ ≅ᶠ q̂'
      → apᵒ TA TB f f̂ y q ŷ q̂ ≅ᶠ apᵒ TA' TB' f' f̂' y' q' ŷ' q̂'
apᵒ≅ᵃ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Syntactic equality of types, heterogeneous in their contexts.
data _≡ᵀ_ {Γ : Con} (A : Ty Γ) : {Γ' : Con} → Ty Γ' → SSet where
  reflᵀ : A ≡ᵀ A

-- The associator's body, as Check spells it and as Translation.Words does (and
-- over their spellings of its context).
AssocBody≡ : Check.AssocBody ≡ᵀ bodyα
AssocBody≡ = reflᵀ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m
  open Chain H m using (coeGᵏ ; stop)

  -- Along such an equation, a translated type at a point.
  castCᵀ : {Γ Γ' : Con} {A : Ty Γ} {B : Ty Γ'} → A ≡ᵀ B → ⟦ 𝒞C Γ ⟧C → ⟦ 𝒞C Γ' ⟧C
  castCᵀ reflᵀ P = P

  castEᵀ : {Γ Γ' : Con} {A : Ty Γ} {B : Ty Γ'} (eq : A ≡ᵀ B) (P : ⟦ 𝒞C Γ ⟧C) → ⟦ A [ 𝒞p Γ ]T ⟧T P → ⟦ B [ 𝒞p Γ' ]T ⟧T (castCᵀ eq P)
  castEᵀ reflᵀ P e = e

  TyCastᵀ : {Γ Γ' : Con} {A : Ty Γ} {B : Ty Γ'} (eq : A ≡ᵀ B) (P : ⟦ 𝒞C Γ ⟧C) (e : ⟦ A [ 𝒞p Γ ]T ⟧T P)
          → ⟦ 𝒞T A ⟧T (P , e) ≡ᶠ ⟦ 𝒞T B ⟧T (castCᵀ eq P , castEᵀ eq P e)
  TyCastᵀ reflᵀ P e = reflᶠ

  -- The translated template, clean: (α ∙ ap (s ·) t̂) ∙ ŝ over its
  -- translation, a composite of paths over paths (Cells.K4K5K6's CV in J-form).
  module Clean (α₀ : L1.Assoc Ob {H} m) (y₀ : Ob) (α : L1.Assoc Ob {H} m) (y : Ob) (ŷ : H y₀ y)
               (a : Ob) (â : H y₀ a) (b : Ob) (b̂ : H y₀ b) (c : Ob) (ĉ : H y₀ c)
               (wa : H y a) (ŵa : wa ⊙ ŷ ≡ â) (wb : H y b) (ŵb : wb ⊙ ŷ ≡ b̂) (wc : H y c) (ŵc : wc ⊙ ŷ ≡ ĉ)
               (s : H b c) (ŝl : s ⊙ b̂ ≡ ĉ) (t : H a b) (t̂l : t ⊙ â ≡ b̂) (ŝ : s ⊙ wb ≡ wc) (t̂ : t ⊙ wa ≡ wb) where

    T̂c : H y c → Set
    T̂c = λ z → z ⊙ ŷ ≡ ĉ

    -- The translated composites.
    Sw : (s ⊙ wb) ⊙ ŷ ≡ ĉ
    Sw = (α₀ y b c s wb y₀ ŷ ∙J apJ (s ⊙_) ŵb) ∙J ŝl
    Tw : (t ⊙ wa) ⊙ ŷ ≡ b̂
    Tw = (α₀ y a b t wa y₀ ŷ ∙J apJ (t ⊙_) ŵa) ∙J t̂l
    STw : ((s ⊙ t) ⊙ wa) ⊙ ŷ ≡ ĉ
    STw = (α₀ y a c (s ⊙ t) wa y₀ ŷ ∙J apJ ((s ⊙ t) ⊙_) ŵa) ∙J ((α₀ a b c s t y₀ â ∙J apJ (s ⊙_) t̂l) ∙J ŝl)
    S-Tw : (s ⊙ (t ⊙ wa)) ⊙ ŷ ≡ ĉ
    S-Tw = (α₀ y b c s (t ⊙ wa) y₀ ŷ ∙J apJ (s ⊙_) Tw) ∙J ŝl

    F̂ : (z : H y b) → z ⊙ ŷ ≡ b̂ → (s ⊙ z) ⊙ ŷ ≡ ĉ
    F̂ z ẑ = (α₀ y b c s z y₀ ŷ ∙J apJ (s ⊙_) ẑ) ∙J ŝl

    CV : (Â : STw ≡ trJ T̂c (symJ (α a b c s t y wa)) S-Tw) (t̂̂ : Tw ≡ trJ (λ z → z ⊙ ŷ ≡ b̂) (symJ t̂) ŵb)
         (ŝ̂ : Sw ≡ trJ T̂c (symJ ŝ) ŵc)
       → STw ≡ trJ T̂c (symJ ((α a b c s t y wa ∙J apJ (s ⊙_) t̂) ∙J ŝ)) ŵc
    CV Â t̂̂ ŝ̂ =
      compᵒ T̂c (α a b c s t y wa ∙J apJ (s ⊙_) t̂)
            (compᵒ T̂c (α a b c s t y wa) Â (s ⊙ wb) (apJ (s ⊙_) t̂) Sw
                   (apᵒ (λ z → z ⊙ ŷ ≡ b̂) T̂c (s ⊙_) F̂ wb t̂ ŵb t̂̂))
            wc ŝ ŵc ŝ̂

  -- At a generic point of the template's translated context.
  module AtC (γ : ⟦ 𝒞C U₇ ⟧C) where
    open At7 H m γ

    α₀ : ⟦ Check.Assocᴸ ⟧T tt
    α₀ = snd (fst gℬ)
    y₀ : Ob
    y₀ = snd gℬ

    opaque
      unfolding lazyᶠ assocApp
      F2 : ⟦ assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7 ⟧t (⟦ 𝒞p U₇ ⟧S γ) ≡ᶠ α a b c s t y wa
      F2 = reflᶠ
      F3 : ⟦ coe (IdC refl≈ (≅→≈t (≅coe ≅∙ TmplPF)) (≅→≈t (≅coe ≅∙ TmplPF))) (apᴸ TmplF t̂7) ⟧t (⟦ 𝒞p U₇ ⟧S γ) ≡ᶠ apJ (s ⊙_) t̂
      F3 = reflᶠ
      F4 : ⟦ s7 · wb7 ⟧t (⟦ 𝒞p U₇ ⟧S γ) ≡ᶠ (s ⊙ wb)
      F4 = reflᶠ
      F1 : CompB.T̂ H m ((s7 · t7) · wa7) (s7 · t7 · wa7) (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7) γ ≡ᶠ (λ z → z ⊙ ŷ ≡ ĉ)
      F1 = funextᶠ λ z → reflᶠ

      Ls : ⟦ vhom {a = o7 ob} {b = o7 oc} (𝒞p U₇) ⟧t (γ , ⟦ s7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)) ≡ᶠ s
      Ls = reflᶠ
      Lt : ⟦ vhom {a = o7 oa} {b = o7 ob} (𝒞p U₇) ⟧t (γ , ⟦ t7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)) ≡ᶠ t
      Lt = reflᶠ
      Lwa : ⟦ vhom {a = o7 oy} {b = o7 oa} (𝒞p U₇) ⟧t (γ , ⟦ wa7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)) ≡ᶠ wa
      Lwa = reflᶠ
      Lwb : ⟦ vhom {a = o7 oy} {b = o7 ob} (𝒞p U₇) ⟧t (γ , ⟦ wb7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)) ≡ᶠ wb
      Lwb = reflᶠ
      Lst : ⟦ vhom {a = o7 oa} {b = o7 oc} (𝒞p U₇) ⟧t (γ , ⟦ s7 · t7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)) ≡ᶠ (s ⊙ t)
      Lst = reflᶠ
      Ltwa : ⟦ vhom {a = o7 oy} {b = o7 ob} (𝒞p U₇) ⟧t (γ , ⟦ t7 · wa7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)) ≡ᶠ (t ⊙ wa)
      Ltwa = reflᶠ
      Lŝl : ⟦ 𝒞t s7 ⟧t γ ≅ᶠ ŝl
      Lŝl = hᶠ reflᶠ reflᶠ
      Lt̂l : ⟦ 𝒞t t7 ⟧t γ ≅ᶠ t̂l
      Lt̂l = hᶠ reflᶠ reflᶠ
      Lŵa : ⟦ 𝒞t wa7 ⟧t γ ≅ᶠ ŵa
      Lŵa = hᶠ reflᶠ reflᶠ
      Lŵb : ⟦ 𝒞t wb7 ⟧t γ ≅ᶠ ŵb
      Lŵb = hᶠ reflᶠ reflᶠ
      Lŵb' : ⟦ 𝒞t wb7 ⟧t γ ≡ᶠ ŵb
      Lŵb' = reflᶠ
      Lŵc : ⟦ 𝒞t wc7 ⟧t γ ≡ᶠ ŵc
      Lŵc = reflᶠ
      Lŝ : ⟦ ŝ7 ⟧t (⟦ 𝒞p U₇ ⟧S γ) ≡ᶠ ŝ
      Lŝ = reflᶠ
      Lt̂ : ⟦ t̂7 ⟧t (⟦ 𝒞p U₇ ⟧S γ) ≡ᶠ t̂
      Lt̂ = reflᶠ

    -- The translated composites of the template's letters (at the base
    -- associator α₀).
    Cswb : ⟦ 𝒞t (s7 · wb7) ⟧t γ ≅ᶠ ((α₀ y b c s wb y₀ ŷ ∙J apJ (s ⊙_) ŵb) ∙J ŝl)
    Cswb = ≅ᶠ-tr (compT-β s7 wb7 (𝒞p U₇) (𝒞y U₇) (𝒞b U₇) (𝒞w (o7 oy)) (𝒞w (o7 ob)) (𝒞w (o7 oc)) (𝒞t s7) (𝒞t wb7) γ)
                 (tmpl≅ α₀ y₀ y b c ŷ b̂ ĉ Ls Lwb Lŵb Lŝl)

    Cst : ⟦ 𝒞t (s7 · t7) ⟧t γ ≅ᶠ ((α₀ a b c s t y₀ â ∙J apJ (s ⊙_) t̂l) ∙J ŝl)
    Cst = ≅ᶠ-tr (compT-β s7 t7 (𝒞p U₇) (𝒞y U₇) (𝒞b U₇) (𝒞w (o7 oa)) (𝒞w (o7 ob)) (𝒞w (o7 oc)) (𝒞t s7) (𝒞t t7) γ)
                (tmpl≅ α₀ y₀ a b c â b̂ ĉ Ls Lt Lt̂l Lŝl)

    Ctwa : ⟦ 𝒞t (t7 · wa7) ⟧t γ ≅ᶠ ((α₀ y a b t wa y₀ ŷ ∙J apJ (t ⊙_) ŵa) ∙J t̂l)
    Ctwa = ≅ᶠ-tr (compT-β t7 wa7 (𝒞p U₇) (𝒞y U₇) (𝒞b U₇) (𝒞w (o7 oy)) (𝒞w (o7 oa)) (𝒞w (o7 ob)) (𝒞t t7) (𝒞t wa7) γ)
                 (tmpl≅ α₀ y₀ y a b ŷ â b̂ Lt Lwa Lŵa Lt̂l)

    Cst-wa : ⟦ 𝒞t ((s7 · t7) · wa7) ⟧t γ
             ≅ᶠ ((α₀ y a c (s ⊙ t) wa y₀ ŷ ∙J apJ ((s ⊙ t) ⊙_) ŵa) ∙J ((α₀ a b c s t y₀ â ∙J apJ (s ⊙_) t̂l) ∙J ŝl))
    Cst-wa = ≅ᶠ-tr (compT-β (s7 · t7) wa7 (𝒞p U₇) (𝒞y U₇) (𝒞b U₇) (𝒞w (o7 oy)) (𝒞w (o7 oa)) (𝒞w (o7 oc)) (𝒞t (s7 · t7)) (𝒞t wa7) γ)
                   (tmpl≅ α₀ y₀ y a c ŷ â ĉ Lst Lwa Lŵa Cst)

    Cs-twa : ⟦ 𝒞t (s7 · (t7 · wa7)) ⟧t γ
             ≅ᶠ ((α₀ y b c s (t ⊙ wa) y₀ ŷ ∙J apJ (s ⊙_) ((α₀ y a b t wa y₀ ŷ ∙J apJ (t ⊙_) ŵa) ∙J t̂l)) ∙J ŝl)
    Cs-twa = ≅ᶠ-tr (compT-β s7 (t7 · wa7) (𝒞p U₇) (𝒞y U₇) (𝒞b U₇) (𝒞w (o7 oy)) (𝒞w (o7 ob)) (𝒞w (o7 oc)) (𝒞t s7) (𝒞t (t7 · wa7)) γ)
                   (tmpl≅ α₀ y₀ y b c ŷ b̂ ĉ Ls Ltwa Ctwa Lŝl)

    -- The associator component, in its clean type.
    Â₀ : _
    Â₀ = ≅R (At7.assoc7 H m γ)

    Âᶜ : ((α₀ y a c (s ⊙ t) wa y₀ ŷ ∙J apJ ((s ⊙ t) ⊙_) ŵa) ∙J ((α₀ a b c s t y₀ â ∙J apJ (s ⊙_) t̂l) ∙J ŝl))
         ≡ trJ (λ w → w ⊙ ŷ ≡ ĉ) (symJ (α a b c s t y wa))
               ((α₀ y b c s (t ⊙ wa) y₀ ŷ ∙J apJ (s ⊙_) ((α₀ y a b t wa y₀ ŷ ∙J apJ (t ⊙_) ŵa) ∙J t̂l)) ∙J ŝl)
    Âᶜ = coeᶠ (trᶠ (TyCastᵀ AssocBody≡ (K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ s ŝl t t̂l y ŷ wa ŵa) (α a b c s t y wa))
                   (K4E.Pt.T-β H m α₀ y₀ a â b b̂ c ĉ s ŝl t t̂l y ŷ wa ŵa (α a b c s t y wa))) Â₀

    module C = Clean α₀ y₀ α y ŷ a â b b̂ c ĉ wa ŵa wb ŵb wc ŵc s ŝl t t̂l ŝ t̂

    -- The two paths of the word, with their translations in clean types.
    t̂̂ᶜ : C.Tw ≡ trJ (λ z → z ⊙ ŷ ≡ b̂) (symJ t̂) ŵb
    t̂̂ᶜ = coeᶠ (Id≅' (λ z → z ⊙ ŷ ≡ b̂) Lt̂ (≅→≡ᶠ Ctwa) Lŵb')
              (coeᶠ (Ev.IdT-β H m (𝒞T (hom (o7 oy) (o7 ob))) (t7 · wa7 [ 𝒞p U₇ ]t) (wb7 [ 𝒞p U₇ ]t) (𝒞t (t7 · wa7)) (𝒞t wb7) γ
                                  (⟦ t̂7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)))
                    (⟦ 𝒞t t̂7 ⟧t γ))

    Pŝ : _ ≡ᶠ (C.Sw ≡ trJ C.T̂c (symJ ŝ) ŵc)
    Pŝ = trᶠ (symᶠ (tyeqᶠ (At7.ŝ̂7 H m γ)))
             (trᶠ (Ev.IdT-β H m (𝒞T (hom (o7 oy) (o7 oc))) (s7 · wb7 [ 𝒞p U₇ ]t) (wc7 [ 𝒞p U₇ ]t) (𝒞t (s7 · wb7)) (𝒞t wc7) γ
                                (⟦ ŝ7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)))
                  (Id≅' C.T̂c Lŝ (≅→≡ᶠ Cswb) Lŵc))

    ŝ̂ᶜ : C.Sw ≡ trJ C.T̂c (symJ ŝ) ŵc
    ŝ̂ᶜ = coeᶠ Pŝ ŝ̂

    -- The translated function of the template's ap.
    opaque
      unfolding lazyᶠ
      LsF : (z : H y b) (ẑ : z ⊙ ŷ ≡ b̂)
          → ⟦ vhom {a = o7 ob [ wk {A = hom (o7 oy) (o7 ob)} ]o} {b = o7 oc [ wk {A = hom (o7 oy) (o7 ob)} ]o} (𝒞p (U₇ ▷ hom (o7 oy) (o7 ob))) ⟧t
              (((γ , z) , ẑ) , ⟦ wkh s7 (wk {A = hom (o7 oy) (o7 ob)}) ⟧t (⟦ 𝒞p (U₇ ▷ hom (o7 oy) (o7 ob)) ⟧S ((γ , z) , ẑ))) ≡ᶠ s
      LsF z ẑ = reflᶠ
      LzF : (z : H y b) (ẑ : z ⊙ ŷ ≡ b̂)
          → ⟦ vhom {a = o7 oy [ wk {A = hom (o7 oy) (o7 ob)} ]o} {b = o7 ob [ wk {A = hom (o7 oy) (o7 ob)} ]o} (𝒞p (U₇ ▷ hom (o7 oy) (o7 ob))) ⟧t
              (((γ , z) , ẑ) , ⟦ coe hom[] (vz {U₇} {hom (o7 oy) (o7 ob)}) ⟧t (⟦ 𝒞p (U₇ ▷ hom (o7 oy) (o7 ob)) ⟧S ((γ , z) , ẑ))) ≡ᶠ z
      LzF z ẑ = reflᶠ
      LẑF : (z : H y b) (ẑ : z ⊙ ŷ ≡ b̂) → ⟦ 𝒞t {U₇ ▷ hom (o7 oy) (o7 ob)} (coe hom[] (vz {U₇} {hom (o7 oy) (o7 ob)})) ⟧t ((γ , z) , ẑ) ≅ᶠ ẑ
      LẑF z ẑ = hᶠ reflᶠ reflᶠ
      LŝF : (z : H y b) (ẑ : z ⊙ ŷ ≡ b̂) → ⟦ 𝒞t {U₇ ▷ hom (o7 oy) (o7 ob)} (wkh s7 (wk {A = hom (o7 oy) (o7 ob)})) ⟧t ((γ , z) , ẑ) ≅ᶠ ŝl
      LŝF z ẑ = hᶠ reflᶠ reflᶠ

    Fz : (z : H y b) (ẑ : z ⊙ ŷ ≡ b̂) → ⟦ 𝒞t TmplF ⟧t ((γ , z) , ẑ) ≅ᶠ C.F̂ z ẑ
    Fz z ẑ =
      coeGᵏ (𝒞t TmplF) reflᵗ ((γ , z) , ẑ) λ x e →
        ≅ᶠ-tr (stop x e ((γ , z) , ẑ))
              (≅ᶠ-tr (compT-β (wkh s7 wk) (coe hom[] vz) (𝒞p (U₇ ▷ hom (o7 oy) (o7 ob))) (𝒞y (U₇ ▷ hom (o7 oy) (o7 ob)))
                              (𝒞b (U₇ ▷ hom (o7 oy) (o7 ob))) (𝒞w (o7 oy [ wk ]o)) (𝒞w (o7 ob [ wk ]o)) (𝒞w (o7 oc [ wk ]o))
                              (𝒞t (wkh s7 wk)) (𝒞t (coe hom[] vz)) ((γ , z) , ẑ))
                     (tmpl≅ α₀ y₀ y b c ŷ b̂ ĉ (LsF z ẑ) (LzF z ẑ) (LẑF z ẑ) (LŝF z ẑ)))

    -- The ap component, clean.
    ApEq : _ ≅ᶠ apᵒ (λ z → z ⊙ ŷ ≡ b̂) C.T̂c (s ⊙_) C.F̂ wb t̂ ŵb t̂̂ᶜ
    ApEq = ≅ᶠ-tr (At7.ap7 H m γ)
                 (apᵒ≅ᵃ (funextᶠ λ z → reflᶠ) (funextᶠ λ z → reflᶠ) (funextᶠ λ z → reflᶠ)
                        (≡→≅ᶠ (funextᶠ λ z → funextᶠ λ ẑ → ≅→≡ᶠ (Fz z ẑ)))
                        reflᶠ Ctwa reflᶠ (≡→≅ᶠ Lt̂) Lŵb
                        (≅ᶠ-sym (coe≅ᶠ (Id≅' (λ z → z ⊙ ŷ ≡ b̂) Lt̂ (≅→≡ᶠ Ctwa) Lŵb')
                                       (coeᶠ (Ev.IdT-β H m (𝒞T (hom (o7 oy) (o7 ob))) (t7 · wa7 [ 𝒞p U₇ ]t) (wb7 [ 𝒞p U₇ ]t)
                                                          (𝒞t (t7 · wa7)) (𝒞t wb7) γ (⟦ t̂7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)))
                                             (⟦ 𝒞t t̂7 ⟧t γ)))))

    -- The associator component, clean.
    QEq : CompB.q̂₀ H m ((s7 · t7) · wa7) (s7 · t7 · wa7) (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7) γ ≅ᶠ Âᶜ
    QEq = ≅ᶠ-tr (coe≅ᶠ (Ev.IdT-β H m (𝒞T (hom (o7 oy) (o7 oc))) ((s7 · t7) · wa7 [ 𝒞p U₇ ]t) (s7 · t7 · wa7 [ 𝒞p U₇ ]t)
                                    (𝒞t ((s7 · t7) · wa7)) (𝒞t (s7 · t7 · wa7)) γ (⟦ (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7) ⟧t (⟦ 𝒞p U₇ ⟧S γ)))
                       (⟦ 𝒞t (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7) ⟧t γ))
                (≅ᶠ-tr (At7.assoc7 H m γ)
                       (≅ᶠ-sym (coe≅ᶠ (trᶠ (TyCastᵀ AssocBody≡ (K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ s ŝl t t̂l y ŷ wa ŵa) (α a b c s t y wa))
                                           (K4E.Pt.T-β H m α₀ y₀ a â b b̂ c ĉ s ŝl t t̂l y ŷ wa ŵa (α a b c s t y wa))) Â₀)))

    -- The translated template, clean.
    tmplᶜ : ⟦ 𝒞t Tmpl ⟧t γ ≅ᶠ C.CV Âᶜ t̂̂ᶜ ŝ̂ᶜ
    tmplᶜ =
      ≅ᶠ-tr (At7.tmpl7 H m γ)
            (compᵒ≅ᵃ F1 reflᶠ F4 (≡→≅ᶠ (ap₂≡ _∙J_ F2 F3)) Cst-wa Cswb
                     (compᵒ≅ᵃ F1 reflᶠ reflᶠ (≡→≅ᶠ F2) Cst-wa Cs-twa QEq F4 (≡→≅ᶠ F3) Cswb
                              (coe≅' (Ev.IdT-β H m (𝒞T (hom (o7 oy) (o7 oc))) (s7 · t7 · wa7 [ 𝒞p U₇ ]t) (s7 · wb7 [ 𝒞p U₇ ]t)
                                                  (𝒞t (s7 · t7 · wa7)) (𝒞t (s7 · wb7)) γ (⟦ (coe (IdC refl≈ (≅→≈t (≅coe ≅∙ TmplPF)) (≅→≈t (≅coe ≅∙ TmplPF))) (apᴸ TmplF t̂7)) ⟧t (⟦ 𝒞p U₇ ⟧S γ)))
                                     ApEq))
                     reflᶠ (≡→≅ᶠ Lŝ) (≡→≅ᶠ Lŵc)
                     (coe≅' (Ev.IdT-β H m (𝒞T (hom (o7 oy) (o7 oc))) (s7 · wb7 [ 𝒞p U₇ ]t) (wc7 [ 𝒞p U₇ ]t) (𝒞t (s7 · wb7)) (𝒞t wc7) γ
                                         (⟦ ŝ7 ⟧t (⟦ 𝒞p U₇ ⟧S γ)))
                            (≅ᶠ-tr (At7.ŝ̂7 H m γ) (≅ᶠ-sym (coe≅ᶠ Pŝ ŝ̂)))))
