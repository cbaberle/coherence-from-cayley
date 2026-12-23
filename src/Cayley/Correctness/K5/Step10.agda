{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The template of a translated composite, translated once more, is a
-- composite of paths over a composite, at any point of its context.
--
-- The template is the term (α ∙ ap (s ·) t̂) ∙ ŝ of Translation.Composition,
-- of which every translated composite is an instance.
--
-- Generic, with all the syntax variable:
--
--   * ∙ᴿval: ⟦ q ∙ᴿ r ⟧ is the J-composite ⟦ q ⟧ ∙J ⟦ r ⟧ (with lazyᶠ
--     unfolded, by reflexivity: the coercions are structural);
--   * 𝒞∙ᴿᵛ: 𝒞∙ᴿ-β of K5.Step03, keyed on the untranslated syntax;
--   * tmplV: the template's shape, (q ∙ᴿ r) ∙ᴿ r', translated: the
--     composite of paths over paths (compᵒ) over the composite, by 𝒞∙ᴿᵛ
--     twice, ∙ᴿval and the congruence compᵒ≅ᵃ;
--   * tmplApV: the template's middle path, a coerced apᴸ, translated
--     (𝒞apᴸ-β in K5.Step03), keyed on the template, so that unification
--     finds the function, which is local to Translation.Composition.
--
-- At a generic point of 𝒞C U₇ (At7): tmpl7 (⟦ 𝒞t Tmpl ⟧ as the composite
-- over the composite of its three translated components), assoc7 (the first
-- component: the translated associator α̂ applied to the translated letters,
-- by K5.Step02), ap7 (the second: the translated ap), and ŝ̂7 (the third:
-- the last path's translation is the point's component), with the letters'
-- facts by short chains (eŝl, et̂l, eŵa).
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step10 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Composition
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ ; _∙J_)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.GenericJ
open import Cayley.Correctness.Evaluation.Chaining
open import Cayley.Correctness.K5.Step03
open import Cayley.Correctness.Evaluation.GenericApplication
open import Cayley.Correctness.K5.Step02

-- compᵒ, congruent in all its arguments.
compᵒ≅ᵃ : {A : Set} {T T' : A → Set} {u v u' v' : A} {q : u ≡ v} {q' : u' ≡ v'} {û : T u} {v̂ : T v} {û' : T' u'} {v̂' : T' v'}
          {q̂ : û ≡ trJ T (symJ q) v̂} {q̂' : û' ≡ trJ T' (symJ q') v̂'}
          {z z' : A} {r : v ≡ z} {r' : v' ≡ z'} {t : T z} {t' : T' z'}
          {r̂ : v̂ ≡ trJ T (symJ r) t} {r̂' : v̂' ≡ trJ T' (symJ r') t'}
        → T ≡ᶠ T' → u ≡ᶠ u' → v ≡ᶠ v' → q ≅ᶠ q' → û ≅ᶠ û' → v̂ ≅ᶠ v̂' → q̂ ≅ᶠ q̂'
        → z ≡ᶠ z' → r ≅ᶠ r' → t ≅ᶠ t' → r̂ ≅ᶠ r̂'
        → compᵒ T q q̂ z r t r̂ ≅ᶠ compᵒ T' q' q̂' z' r' t' r̂'
compᵒ≅ᵃ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
        reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- The template's body (Translation.Composition.Tmpl is opaque), for the keyed
-- instances in At7.
opaque
  unfolding Tmpl
  Tmpl-def : Tmpl ≡ˢ (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7
                      ∙ᴿ coe (IdC refl≈ (≅→≈t (≅coe ≅∙ TmplPF)) (≅→≈t (≅coe ≅∙ TmplPF))) (apᴸ TmplF t̂7))
                     ∙ᴿ ŝ7
  Tmpl-def = reflˢ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m
  open Ev H m using (IdT-β)
  open Chain H m
  open App H m

  -- The composite, untranslated: the J-composite of the interpretations
  -- (its coercions are structural, and compute with lazyᶠ unfolded).
  opaque
    unfolding lazyᶠ
    ∙ᴿval : {Γ : Con} {C : Ty Γ} {u v w : Tm Γ C} (p : Tm Γ (Id C u v)) (r : Tm Γ (Id C v w)) (ρ : ⟦ Γ ⟧C)
          → ⟦ p ∙ᴿ r ⟧t ρ ≅ᶠ (⟦ p ⟧t ρ ∙J ⟦ r ⟧t ρ)
    ∙ᴿval p r ρ = hᶠ reflᶠ reflᶠ

  -- The translated composite, keyed on the untranslated syntax.
  𝒞∙ᴿᵛ : {Γ : Con} {C : Ty Γ} {u v w : Tm Γ C} {q : Tm Γ (Id C u v)} {r : Tm Γ (Id C v w)}
         (s : Tm Γ (Id C u w)) → s ≡ˢ q ∙ᴿ r → (γ : ⟦ 𝒞C Γ ⟧C)
       → ⟦ 𝒞t s ⟧t γ
         ≅ᶠ compᵒ (CompB.T̂ H m u v q γ) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)) (CompB.q̂₀ H m u v q γ) (⟦ w ⟧t (⟦ 𝒞p Γ ⟧S γ))
                  (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t w ⟧t γ)
                  (coeᶠ (IdT-β (𝒞T C) (v [ 𝒞p Γ ]t) (w [ 𝒞p Γ ]t) (𝒞t v) (𝒞t w) γ (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t r ⟧t γ))
  𝒞∙ᴿᵛ {u = u} {v} {q = q} {r} .(q ∙ᴿ r) reflˢ γ = CompB.𝒞∙ᴿ-β H m u v q r (𝒞t (q ∙ᴿ r)) reflᵗ γ

  -- The template's shape, (q ∙ᴿ r) ∙ᴿ r', translated: the composite over
  -- the composite.
  tmplV : {Γ : Con} {A C : Ty Γ} {u v w w' : Tm Γ C} {q : Tm Γ (Id C u v)} {r : Tm Γ (Id C v w)} {r' : Tm Γ (Id C w w')}
          (s : Tm Γ A) → s ≅ᵗ ((q ∙ᴿ r) ∙ᴿ r') → (γ : ⟦ 𝒞C Γ ⟧C)
        → ⟦ 𝒞t s ⟧t γ
          ≅ᶠ compᵒ (CompB.T̂ H m u v q γ) ((⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)) ∙J (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ)))
                   (compᵒ (CompB.T̂ H m u v q γ) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)) (CompB.q̂₀ H m u v q γ) (⟦ w ⟧t (⟦ 𝒞p Γ ⟧S γ))
                          (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t w ⟧t γ)
                          (coeᶠ (IdT-β (𝒞T C) (v [ 𝒞p Γ ]t) (w [ 𝒞p Γ ]t) (𝒞t v) (𝒞t w) γ (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t r ⟧t γ)))
                   (⟦ w' ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ r' ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t w' ⟧t γ)
                   (coeᶠ (IdT-β (𝒞T C) (w [ 𝒞p Γ ]t) (w' [ 𝒞p Γ ]t) (𝒞t w) (𝒞t w') γ (⟦ r' ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t r' ⟧t γ))
  tmplV {Γ} {_} {C} {u} {v} {w} {w'} {q} {r} {r'} .((q ∙ᴿ r) ∙ᴿ r') reflᵗ γ =
    ≅ᶠ-tr (𝒞∙ᴿᵛ ((q ∙ᴿ r) ∙ᴿ r') reflˢ γ)
          (compᵒ≅ᵃ reflᶠ reflᶠ reflᶠ (∙ᴿval q r (⟦ 𝒞p Γ ⟧S γ)) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-tr (coe≅ᶠ (IdT-β (𝒞T C) (u [ 𝒞p Γ ]t) (w [ 𝒞p Γ ]t) (𝒞t u) (𝒞t w) γ (⟦ q ∙ᴿ r ⟧t (⟦ 𝒞p Γ ⟧S γ)))
                                   (⟦ 𝒞t (q ∙ᴿ r) ⟧t γ))
                          (𝒞∙ᴿᵛ (q ∙ᴿ r) reflˢ γ))
                   reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))

  -- The template's middle path, a coerced ap, translated (keyed on the
  -- template, which finds the function by unification).
  tmplApV : {Γ : Con} {C X : Ty Γ} {u v w w' : Tm Γ C} {q : Tm Γ (Id C u v)}
            {F : Tm (Γ ▷ X) (C [ wk ]T)} {x y : Tm Γ X} {p : Tm Γ (Id X x y)}
            {e : Id C (F ⟨ x ⟩C) (F ⟨ y ⟩C) ≈ Id C v w} {r' : Tm Γ (Id C w w')}
            (s : Tm Γ (Id C u w')) → s ≡ˢ (q ∙ᴿ coe e (apᴸ F p)) ∙ᴿ r' → (γ : ⟦ 𝒞C Γ ⟧C)
          → ⟦ 𝒞t (coe e (apᴸ F p)) ⟧t γ
            ≅ᶠ apᵒ (ApB.T̂X H m F x γ) (ApB.T̂C H m F x γ) (ApB.F₀ H m F x γ) (ApB.F̂ H m F x γ) (⟦ y ⟧t (⟦ 𝒞p Γ ⟧S γ))
                   (⟦ p ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t y ⟧t γ)
                   (coeᶠ (IdT-β (𝒞T X) (x [ 𝒞p Γ ]t) (y [ 𝒞p Γ ]t) (𝒞t x) (𝒞t y) γ (⟦ p ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t p ⟧t γ))
  tmplApV {Γ} {C} {X} {v = v} {w} {F = F} {x} {y} {p} {e} .(_ ∙ᴿ coe e (apᴸ F p) ∙ᴿ _) reflˢ γ =
    ≅ᶠ-tr (coeG-β e (apᴸ F p) (𝒞p Γ) (𝒞T (Id C (F ⟨ x ⟩C) (F ⟨ y ⟩C))) (𝒞T (Id C v w)) (𝒞≈ e) (𝒞t (apᴸ F p)) γ)
          (ApB.𝒞apᴸ-β H m F x p (𝒞t (apᴸ F p)) reflᵗ γ)

  ----------------------------------------------------------------------
  -- At a generic point γ of the template's translated context: its
  -- components (base, α α̂, objects with worlds, letters with
  -- translations, paths with translations), and the instances.

  module At7 (γ : ⟦ 𝒞C U₇ ⟧C) where

    g6 : _
    g6 = fst (fst γ)
    g5 : _
    g5 = fst (fst g6)
    g4 : _
    g4 = fst (fst g5)
    g3 : _
    g3 = fst (fst g4)
    g2 : _
    g2 = fst (fst g3)
    g1 : _
    g1 = fst (fst g2)
    g0 : _
    g0 = fst (fst g1)
    gc : _
    gc = fst (fst g0)
    gb : _
    gb = fst (fst gc)
    ga : _
    ga = fst (fst gb)
    gα : _
    gα = fst (fst ga)
    gℬ : _
    gℬ = fst (fst gα)

    α : _
    α = snd (fst gα)
    α̂ : _
    α̂ = snd gα
    y : _
    y = snd (fst ga)
    ŷ : _
    ŷ = snd ga
    a : _
    a = snd (fst gb)
    â : _
    â = snd gb
    b : _
    b = snd (fst gc)
    b̂ : _
    b̂ = snd gc
    c : _
    c = snd (fst g0)
    ĉ : _
    ĉ = snd g0
    wa : _
    wa = snd (fst g1)
    ŵa : _
    ŵa = snd g1
    s : _
    s = snd (fst g4)
    ŝl : _
    ŝl = snd g4
    t : _
    t = snd (fst g5)
    t̂l : _
    t̂l = snd g5
    wb : _
    wb = snd (fst g2)
    ŵb : _
    ŵb = snd g2
    wc : _
    wc = snd (fst g3)
    ŵc : _
    ŵc = snd g3
    ŝ : _
    ŝ = snd (fst g6)
    ŝ̂ : _
    ŝ̂ = snd g6
    t̂ : _
    t̂ = snd (fst γ)
    t̂̂ : _
    t̂̂ = snd γ

    -- The translated letters.
    eŝl : ŝl ≅ᶠ ⟦ 𝒞t s7 ⟧t γ
    eŝl = ≅ᶠ-sym (wkh𝒞 s7 reflˢ γ λ t₂ e₂ → wkh𝒞 t₂ e₂ g6 λ t₃ e₃ → wkh𝒞 t₃ e₃ g5 λ t₄ e₄ → vh𝒞 t₄ e₄ g4)

    et̂l : t̂l ≅ᶠ ⟦ 𝒞t t7 ⟧t γ
    et̂l = ≅ᶠ-sym (wkh𝒞 t7 reflˢ γ λ t₂ e₂ → wkh𝒞 t₂ e₂ g6 λ t₃ e₃ → vh𝒞 t₃ e₃ g5)

    eŵa : ŵa ≅ᶠ ⟦ 𝒞t wa7 ⟧t γ
    eŵa = ≅ᶠ-sym (wkh𝒞 wa7 reflˢ γ λ t₂ e₂ → wkh𝒞 t₂ e₂ g6 λ t₃ e₃ → wkh𝒞 t₃ e₃ g5 λ t₄ e₄ → wkh𝒞 t₄ e₄ g4 λ t₅ e₅ →
                   wkh𝒞 t₅ e₅ g3 λ t₆ e₆ → wkh𝒞 t₆ e₆ g2 λ t₇ e₇ → vh𝒞 t₇ e₇ g1)

    -- The translated associator, applied, at the template: an instance of
    -- the generic lemma (AssocG), never a chain at closed syntax.
    assoc7 : _
    assoc7 =
      AssocG.assoc-β H m α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7 γ gℬ α α̂ reflᶠ
        (λ t' et' → ≅ᶠ-sym (peelT H m t' _ _ et' (⟦ 𝒞p U₇ ⟧S γ)))
        (λ t' et' → ≅ᶠ-sym (𝒞coeᵏ' t' et' γ λ t₁ e₁ → subvz𝒞 t₁ e₁ γ))
        â (hᶠ reflᶠ reflᶠ) b̂ (hᶠ reflᶠ reflᶠ) ĉ (hᶠ reflᶠ reflᶠ)
        s (hᶠ reflᶠ reflᶠ) ŝl eŝl t (hᶠ reflᶠ reflᶠ) t̂l et̂l ŷ (hᶠ reflᶠ reflᶠ) wa (hᶠ reflᶠ reflᶠ) ŵa eŵa

    -- The template, translated: the composite over the composite, with
    -- its three translated components identified.
    -- (Tmpl is opaque: these are keyed on its body, Tmpl-def.)
    tmpl7 : _
    tmpl7 = tmplV Tmpl (≡→≅ᵗ Tmpl-def) γ

    ap7 : _
    ap7 = tmplApV Tmpl Tmpl-def γ

    ŝ̂7 : ⟦ 𝒞t ŝ7 ⟧t γ ≅ᶠ ŝ̂
    ŝ̂7 = 𝒞coeᵏ' ŝ7 reflˢ γ λ t₁ e₁ → subvz𝒞 t₁ e₁ γ
