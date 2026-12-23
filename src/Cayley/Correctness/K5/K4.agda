{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The tower's K₄, interpreted in a graph with a composition, is the K₄
-- computed directly from the clauses of the translation.
--
--   K₄≃ : ⟦ K₄ ⟧T (tt , α) ≃ Cells.K4K5K6.Cells.K₄ m α
--
-- for every graph with a composition and every associator α.  The
-- interpretation is not unfolded at a closed instance, which would be too
-- expensive; it is computed from the generic lemmas of Evaluation.Generic,
-- with small closed facts by reflᶠ:
--
--   * at a point of the translated word of the associator with named
--     components (Pt), the letters' values (Lg, …, Lĥ), the translated
--     composites by compT-β and tmpl≅ (Cgf, Cfh, Cgf-h, Cg-fh), and the
--     translated body by IdT-β (T-β);
--   * at a point of K₄'s word a b c g f x h z k (At), the canonical
--     substitution κ is the canonical lifts (worlds h ⊙ k, f ⊙ (h ⊙ k),
--     g ⊙ (f ⊙ (h ⊙ k)) and k, lifts refl) and the cell applied to its
--     word is α a b c g f x h, both by reflᶠ (κu-β); so the body of K₄ is
--     the translated body there, which computes to the body of K4N in
--     Evaluation.K4Template (B'-β);
--   * nine Π-binders (K₄≃K4N), then K4N≃ of Evaluation.K4Template.
--
-- The terms of bodyα are named as Translation.Words names them (AssocWord),
-- and its context is spelled as bodyα spells it: under another spelling, of
-- a term or of an implicit context, the conversion checker evaluates the
-- interpretations before comparing them.
------------------------------------------------------------------------

module Cayley.Correctness.K5.K4 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Foundations.Equivalences
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Generic using (vhom)
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ ; module K4Cmp)
open import Cayley.Correctness.Evaluation.Generic
import Cayley.LowLevels.Cells.K4K5K6 as M6

-- An identity type with a transported right side, congruently.
Id≅ : {X : Set} (P : X → Set) {u v : X} (q : u ≡ v) {s s' : P u} {t t' : P v}
    → s ≡ᶠ s' → t ≡ᶠ t' → (s ≡ trJ P (symJ q) t) ≡ᶠ (s' ≡ trJ P (symJ q) t')
Id≅ P q reflᶠ reflᶠ = reflᶠ

≡ᶠ→≃ : {A B : Set} → A ≡ᶠ B → A ≃ B
≡ᶠ→≃ reflᶠ = ≃-refl

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  ----------------------------------------------------------------------
  -- The translated body of the associator, at a point with named
  -- components.

  module Pt (α : ⟦ Assocᴸ ⟧T tt) (y a : Ob) (â : H y a) (b : Ob) (b̂ : H y b) (c : Ob) (ĉ : H y c)
            (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂) (x : Ob) (x̂ : H y x)
            (h : H x a) (ĥ : h ⊙ x̂ ≡ â) where

    δ : ⟦ 𝒞C (ε ▷W suc zero) ⟧C
    δ = (((((((((((((((tt , α) , y) , a) , â) , b) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂) , x) , x̂) , h) , ĥ

    opaque
      unfolding lazyᶠ

      -- The letters, read at their substituted objects, and their lifts.
      Lg : ⟦ vhom {a = b₇} {b = c₇} (𝒞p (ε ▷W suc zero)) ⟧t (δ , ⟦ g₇ ⟧t (⟦ 𝒞p (ε ▷W suc zero) ⟧S δ)) ≡ᶠ g
      Lg = reflᶠ
      Lf : ⟦ vhom {a = a₇} {b = b₇} (𝒞p (ε ▷W suc zero)) ⟧t (δ , ⟦ f₇ ⟧t (⟦ 𝒞p (ε ▷W suc zero) ⟧S δ)) ≡ᶠ f
      Lf = reflᶠ
      Lh : ⟦ vhom {a = x₇} {b = a₇} (𝒞p (ε ▷W suc zero)) ⟧t (δ , ⟦ h₇ ⟧t (⟦ 𝒞p (ε ▷W suc zero) ⟧S δ)) ≡ᶠ h
      Lh = reflᶠ
      Lgf : ⟦ vhom {a = a₇} {b = c₇} (𝒞p (ε ▷W suc zero)) ⟧t (δ , ⟦ g₇ · f₇ ⟧t (⟦ 𝒞p (ε ▷W suc zero) ⟧S δ)) ≡ᶠ (g ⊙ f)
      Lgf = reflᶠ
      Lfh : ⟦ vhom {a = x₇} {b = b₇} (𝒞p (ε ▷W suc zero)) ⟧t (δ , ⟦ f₇ · h₇ ⟧t (⟦ 𝒞p (ε ▷W suc zero) ⟧S δ)) ≡ᶠ (f ⊙ h)
      Lfh = reflᶠ

      Lĝ : ⟦ 𝒞t g₇ ⟧t δ ≅ᶠ ĝ
      Lĝ = hᶠ reflᶠ reflᶠ
      Lf̂ : ⟦ 𝒞t f₇ ⟧t δ ≅ᶠ f̂
      Lf̂ = hᶠ reflᶠ reflᶠ
      Lĥ : ⟦ 𝒞t h₇ ⟧t δ ≅ᶠ ĥ
      Lĥ = hᶠ reflᶠ reflᶠ

      -- The translated composites.
      Cgf : ⟦ 𝒞t (g₇ · f₇) ⟧t δ ≅ᶠ ((α a b c g f y â ∙J apJ (g ⊙_) f̂) ∙J ĝ)
      Cgf = ≅ᶠ-tr (compT-β g₇ f₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (𝒞w c₇) (𝒞t g₇) (𝒞t f₇) δ)
                  (tmpl≅ α y a b c â b̂ ĉ Lg Lf Lf̂ Lĝ)

      Cfh : ⟦ 𝒞t (f₇ · h₇) ⟧t δ ≅ᶠ ((α x a b f h y x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)
      Cfh = ≅ᶠ-tr (compT-β f₇ h₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (𝒞w b₇) (𝒞t f₇) (𝒞t h₇) δ)
                  (tmpl≅ α y x a b x̂ â b̂ Lf Lh Lĥ Lf̂)

      Cgf-h : ⟦ 𝒞t ((g₇ · f₇) · h₇) ⟧t δ
              ≅ᶠ ((α x a c (g ⊙ f) h y x̂ ∙J apJ ((g ⊙ f) ⊙_) ĥ) ∙J ((α a b c g f y â ∙J apJ (g ⊙_) f̂) ∙J ĝ))
      Cgf-h = ≅ᶠ-tr (compT-β (g₇ · f₇) h₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (𝒞w c₇) (𝒞t (g₇ · f₇)) (𝒞t h₇) δ)
                    (tmpl≅ α y x a c x̂ â ĉ Lgf Lh Lĥ Cgf)

      Cg-fh : ⟦ 𝒞t (g₇ · (f₇ · h₇)) ⟧t δ
              ≅ᶠ ((α x b c g (f ⊙ h) y x̂ ∙J apJ (g ⊙_) ((α x a b f h y x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)) ∙J ĝ)
      Cg-fh = ≅ᶠ-tr (compT-β g₇ (f₇ · h₇) (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w b₇) (𝒞w c₇) (𝒞t g₇) (𝒞t (f₇ · h₇)) δ)
                    (tmpl≅ α y x b c x̂ b̂ ĉ Lg Lfh Cfh Lĝ)

      -- The translated body.
      T-β : (p : (g ⊙ f) ⊙ h ≡ g ⊙ (f ⊙ h))
          → ⟦ 𝒞T bodyα ⟧T (δ , p)
            ≡ᶠ ((α x a c (g ⊙ f) h y x̂ ∙J apJ ((g ⊙ f) ⊙_) ĥ) ∙J ((α a b c g f y â ∙J apJ (g ⊙_) f̂) ∙J ĝ)
                ≡ trJ (λ w → w ⊙ x̂ ≡ ĉ) (symJ p)
                      ((α x b c g (f ⊙ h) y x̂ ∙J apJ (g ⊙_) ((α x a b f h y x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)) ∙J ĝ))
      T-β p = trᶠ (IdT-β _ _ _ _ _ δ p) (Id≅ _ p (≅→≡ᶠ Cgf-h) (≅→≡ᶠ Cg-fh))

  ----------------------------------------------------------------------
  -- The body of K₄, at a point of its word.

  module At (α : ⟦ Assocᴸ ⟧T tt) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x) where

    ω : ⟦ Next.Ξ L₃ ▷W suc (suc zero) ⟧C
    ω = (((((((((tt , α) , a) , b) , c) , g) , f) , x) , h) , z) , k

    opaque
      unfolding lazyᶠ

      -- The canonical lifts, and the cell at its word.
      κu-β : _≡ᶠ_ {A = ⟦ 𝒞C (ε ▷W suc zero) ▷ bodyα [ 𝒞p (ε ▷W suc zero) ]T ⟧C}
                  (⟦ Next.κ L₃ ⟧S ω , ⟦ Next.u L₃ ⟧t ω)
                  (Pt.δ α z a (h ⊙ k) b (f ⊙ (h ⊙ k)) c (g ⊙ (f ⊙ (h ⊙ k))) g refl f refl x k h refl , α a b c g f x h)
      κu-β = reflᶠ

      B'-β : ⟦ Next.B' L₃ ⟧T ω
             ≡ᶠ (α x a c (g ⊙ f) h z k ∙J α a b c g f z (h ⊙ k)
                 ≡ trJ (λ w → w ⊙ k ≡ g ⊙ (f ⊙ (h ⊙ k))) (symJ (α a b c g f x h))
                       (α x b c g (f ⊙ h) z k ∙J apJ (g ⊙_) (α x a b f h z k)))
      B'-β = trᶠ (apᶠ ⟦ 𝒞T bodyα ⟧T κu-β)
                 (Pt.T-β α z a (h ⊙ k) b (f ⊙ (h ⊙ k)) c (g ⊙ (f ⊙ (h ⊙ k))) g refl f refl x k h refl (α a b c g f x h))

  ----------------------------------------------------------------------
  -- K₄.

  opaque
    unfolding K4Cmp.K4N
    K₄≃K4N : (α : ⟦ Assocᴸ ⟧T tt) → ⟦ K₄ ⟧T (tt , α) ≃ K4Cmp.K4N H m α
    K₄≃K4N α =
      Π-fib λ a → Π-fib λ b → Π-fib λ c → Π-fib λ g → Π-fib λ f → Π-fib λ x → Π-fib λ h → Π-fib λ z → Π-fib λ k →
        ≡ᶠ→≃ (At.B'-β α a b c g f x h z k)

  K₄≃ : (α : ⟦ Assocᴸ ⟧T tt) → ⟦ K₄ ⟧T (tt , α) ≃ M6.Cells.K₄ Ob m α
  K₄≃ α = K₄≃K4N α ● K4Cmp.K4N≃ H m α
